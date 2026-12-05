import OMAStatements.S_oeis_a126692

-- Problem: A126692: Prime numbers p such that 1000-p is also a prime. All terms are shown.
-- A Boolean primality test by trial division by the primes up to 31 is proved correct up to
-- 1000, then every p up to 1000 is checked by evaluation; larger p give 1000 - p = 0.

open OMA.S_oeis_a126692

namespace OMA_A126692_Proof

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

def fastPrime (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => n == p || n % p != 0)

def fastIsTerm (p : ℕ) : Bool :=
  fastPrime p && fastPrime (1000 - p)

lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  decide

lemma prime_lt_37_mem_smallPrimes : ∀ p < 37, p.Prime → p ∈ smallPrimes := by
  decide

lemma fastPrime_iff {n : ℕ} (hn : n ≤ 1000) : fastPrime n = true ↔ n.Prime := by
  unfold fastPrime
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : n.minFac < 37 := by nlinarith
    have hmem : n.minFac ∈ smallPrimes :=
      prime_lt_37_mem_smallPrimes n.minFac hmf_lt hmf_prime
    have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases hall n.minFac hmem with heq | hne
    · rw [heq] at hnp
      exact hnp hmf_prime
    · exact hne hmod
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro q hq
    by_cases hmod : n % q = 0
    · left
      have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself
      · exact absurd h1 (smallPrimes_prime q hq).ne_one
      · exact hself.symm
    · right
      exact hmod

lemma fastIsTerm_iff {p : ℕ} (hp : p ≤ 1000) : fastIsTerm p = true ↔ IsTerm p := by
  unfold fastIsTerm IsTerm
  rw [Bool.and_eq_true, fastPrime_iff hp, fastPrime_iff (by omega)]

def checkRange : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, s => (fastIsTerm s == terms.contains s) && checkRange len (s + 1)

lemma checkRange_sound (len s : ℕ) (h : checkRange len s = true) :
    ∀ p, s ≤ p → p < s + len → (fastIsTerm p = true ↔ p ∈ terms) := by
  induction len generalizing s with
  | zero =>
    intro p h1 h2
    omega
  | succ len ih =>
    unfold checkRange at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro p h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rw [h.1]
      simp
    · exact ih (s + 1) h.2 p (by omega) (by omega)

set_option maxRecDepth 20000 in
lemma check_all : checkRange 1001 0 = true := by
  decide

lemma terms_le : ∀ x ∈ terms, x ≤ 997 := by
  decide

end OMA_A126692_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a126692.main := by
  intro p
  by_cases hp : p ≤ 1000
  · rw [← OMA_A126692_Proof.fastIsTerm_iff hp]
    exact OMA_A126692_Proof.checkRange_sound 1001 0 OMA_A126692_Proof.check_all p
      (by omega) (by omega)
  · constructor
    · intro h
      have := h.2.two_le
      omega
    · intro h
      have := OMA_A126692_Proof.terms_le p h
      omega
