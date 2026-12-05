import OMAStatements.S_oeis_a338567

/-!
# Reduction of OEIS A338567 to finite and asymptotic prime-gap product bounds

For any prime `p > 199`, letting `q = nextPrime p` and `r = nextPrime q`, we have `p < q < r`
with `p, q, r` all odd, so `q - p ≥ 2` and `r - p ≥ 2`. Since `q * r ≡ (q - p) * (r - p) (mod p)`,
if `(q - p) * (r - p) < p` then `(q * r) % p = (q - p) * (r - p)` is a product of two integers
greater than `1` and therefore composite.

This reduces `OMA.S_oeis_a338567.main` to:
* `H1`: the prime-gap product bound `(nextPrime p - p) * (nextPrime (nextPrime p) - p) < p`
  for primes `199 < p ≤ 18361375334787046697` (a finite range, matching the maximal-gap threshold);
* `H2`: the asymptotic prime-gap product bound `(nextPrime p - p) * (nextPrime (nextPrime p) - p) < p`
  for all primes `p > 18361375334787046697`;
while certifying the exact set `{3, 5, 7, 13, 19, 23, 31, 89, 199}` for `p ≤ 199`.
-/

namespace OMA.R_oeis_a338567_R1

open OMA.S_oeis_a338567

private lemma nextPrime_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  have hne : {q : ℕ | p < q ∧ q.Prime}.Nonempty := by
    obtain ⟨q, hqp, hq⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, by omega, hq⟩
  exact Nat.sInf_mem hne

private lemma nextPrime_eq_of_forall {p q : ℕ} (hpq : p < q) (hq : q.Prime)
    (hmin : ∀ k, p < k → k < q → ¬ k.Prime) : nextPrime p = q := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨hpq, hq⟩
  · by_contra hlt
    have hlt' : nextPrime p < q := by omega
    have hspec := nextPrime_spec p
    exact hmin (nextPrime p) hspec.1 hlt' hspec.2

private def isPrime15 (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 14).all (fun k => decide (n ≤ k + 2) || decide (n % (k + 2) ≠ 0))

private lemma isPrime15_iff {n : ℕ} (hn : n ≤ 225) : isPrime15 n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrime15, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    rcases h with ⟨hn2, hdvd⟩
    rw [Nat.prime_def_lt']
    refine ⟨hn2, fun m hm2 hmn hd => ?_⟩
    by_cases hm15 : m ≤ 15
    · have hcase := hdvd (m - 2) (by omega)
      have hm_eq : m - 2 + 2 = m := by omega
      rw [hm_eq] at hcase
      rcases hcase with hle | hne
      · omega
      · exact hne (Nat.mod_eq_zero_of_dvd hd)
    · have hq_dvd : (n / m) ∣ n := Nat.div_dvd_of_dvd hd
      have hqm : m * (n / m) = n := Nat.mul_div_cancel' hd
      have hq_ge2 : 2 ≤ n / m := by
        by_contra hlt
        have : n / m ≤ 1 := by omega
        rcases Nat.eq_zero_or_pos (n / m) with h0 | h1
        · rw [h0, mul_zero] at hqm; omega
        · have : n / m = 1 := by omega
          rw [this, mul_one] at hqm; omega
      have hq_le15 : n / m ≤ 15 := by nlinarith
      have hcase := hdvd (n / m - 2) (by omega)
      have hq_eq : n / m - 2 + 2 = n / m := by omega
      rw [hq_eq] at hcase
      rcases hcase with hle | hne
      · have : n / m < m := by omega
        omega
      · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)
  · intro hp
    simp only [isPrime15, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    refine ⟨hp.two_le, fun k hk => ?_⟩
    by_cases hle : n ≤ k + 2
    · exact Or.inl hle
    · refine Or.inr (fun hmod => ?_)
      have hd : k + 2 ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd (k + 2) hd with h1 | hself
      · omega
      · omega

private def nextPrimeComp (p : ℕ) : ℕ :=
  (((List.range 15).map (fun k => p + 1 + k)).filter isPrime15).headD 0

private def nextPrimeCheck (p : ℕ) : Bool :=
  decide (p < nextPrimeComp p) && isPrime15 (nextPrimeComp p) &&
    decide (nextPrimeComp p ≤ 225) &&
    (List.range (nextPrimeComp p - p - 1)).all (fun j => !isPrime15 (p + 1 + j))

private lemma nextPrimeCheck_c0 : (List.range 53).all (fun i => nextPrimeCheck i) = true := by decide
private lemma nextPrimeCheck_c1 : (List.range 53).all (fun i => nextPrimeCheck (i + 53)) = true := by decide
private lemma nextPrimeCheck_c2 : (List.range 53).all (fun i => nextPrimeCheck (i + 106)) = true := by decide
private lemma nextPrimeCheck_c3 : (List.range 53).all (fun i => nextPrimeCheck (i + 159)) = true := by decide

private lemma nextPrimeCheck_ok {p : ℕ} (hp : p ≤ 211) : nextPrimeCheck p = true := by
  by_cases h0 : p < 53
  · exact List.all_eq_true.mp nextPrimeCheck_c0 p (List.mem_range.mpr h0)
  · by_cases h1 : p < 106
    · have := List.all_eq_true.mp nextPrimeCheck_c1 (p - 53) (List.mem_range.mpr (by omega))
      rwa [show p - 53 + 53 = p by omega] at this
    · by_cases h2 : p < 159
      · have := List.all_eq_true.mp nextPrimeCheck_c2 (p - 106) (List.mem_range.mpr (by omega))
        rwa [show p - 106 + 106 = p by omega] at this
      · have := List.all_eq_true.mp nextPrimeCheck_c3 (p - 159) (List.mem_range.mpr (by omega))
        rwa [show p - 159 + 159 = p by omega] at this

private lemma nextPrime_eq_comp {p : ℕ} (hp : p ≤ 211) :
    nextPrime p = nextPrimeComp p := by
  have h := nextPrimeCheck_ok hp
  simp only [nextPrimeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨hlt, hpr⟩, hle225⟩, hmin⟩
  have hqp : (nextPrimeComp p).Prime := (isPrime15_iff hle225).mp hpr
  apply nextPrime_eq_of_forall hlt hqp
  intro k hpk hkq hkpr
  have hk_le : k ≤ 225 := by omega
  have hk15 := (isPrime15_iff hk_le).mpr hkpr
  have hmem := hmin (k - p - 1) (by omega)
  have hkeq : p + 1 + (k - p - 1) = k := by omega
  rw [hkeq, hk15] at hmem
  cases hmem

private def smallCheck (p : ℕ) : Bool :=
  decide ((isPrime15 p && isPrime15 ((nextPrimeComp p * nextPrimeComp (nextPrimeComp p)) % p)) =
    decide (p ∈ [3, 5, 7, 13, 19, 23, 31, 89, 199])) &&
  decide (nextPrimeComp p ≤ 211)

private lemma smallCheck_c0 : (List.range 50).all (fun i => smallCheck i) = true := by decide
private lemma smallCheck_c1 : (List.range 50).all (fun i => smallCheck (i + 50)) = true := by decide
private lemma smallCheck_c2 : (List.range 50).all (fun i => smallCheck (i + 100)) = true := by decide
private lemma smallCheck_c3 : (List.range 50).all (fun i => smallCheck (i + 150)) = true := by decide

private lemma smallCheck_ok {p : ℕ} (hp : p ≤ 199) : smallCheck p = true := by
  by_cases h0 : p < 50
  · exact List.all_eq_true.mp smallCheck_c0 p (List.mem_range.mpr h0)
  · by_cases h1 : p < 100
    · have := List.all_eq_true.mp smallCheck_c1 (p - 50) (List.mem_range.mpr (by omega))
      rwa [show p - 50 + 50 = p by omega] at this
    · by_cases h2 : p < 150
      · have := List.all_eq_true.mp smallCheck_c2 (p - 100) (List.mem_range.mpr (by omega))
        rwa [show p - 100 + 100 = p by omega] at this
      · have := List.all_eq_true.mp smallCheck_c3 (p - 150) (List.mem_range.mpr (by omega))
        rwa [show p - 150 + 150 = p by omega] at this

/-- Finite prime-gap product bound for primes `199 < p ≤ 18361375334787046697`. -/
def H1 : Prop :=
  ∀ p : ℕ, 199 < p → p ≤ 18361375334787046697 → p.Prime →
    (nextPrime p - p) * (nextPrime (nextPrime p) - p) < p

/-- Asymptotic prime-gap product bound for primes `p > 18361375334787046697`. -/
def H2 : Prop :=
  ∀ p : ℕ, 18361375334787046697 < p → p.Prime →
    (nextPrime p - p) * (nextPrime (nextPrime p) - p) < p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338567.main := by
  intro hH1 hH2
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hp : p ≤ 199
  · have hsc := smallCheck_ok hp
    simp only [smallCheck, Bool.and_eq_true, decide_eq_true_eq] at hsc
    rcases hsc with ⟨hsb, hle211⟩
    have hnp1 : nextPrime p = nextPrimeComp p := nextPrime_eq_comp (by omega)
    rw [hnp1, nextPrime_eq_comp hle211]
    have hp_le : p ≤ 225 := by omega
    have hmod_le : (nextPrimeComp p * nextPrimeComp (nextPrimeComp p)) % p ≤ 225 := by
      rcases Nat.eq_zero_or_pos p with rfl | hpos
      · decide
      · exact le_trans (Nat.mod_lt _ hpos).le hp_le
    rw [← isPrime15_iff hp_le, ← isPrime15_iff hmod_le]
    constructor
    · intro ⟨h1, h2⟩
      have h3 : (isPrime15 p && isPrime15 ((nextPrimeComp p * nextPrimeComp (nextPrimeComp p)) % p)) = true := by
        simp [h1, h2]
      rw [hsb] at h3
      have hmem := decide_eq_true_eq.mp h3
      simpa [List.mem_cons, List.mem_singleton] using hmem
    · intro hmem
      have hmem' : p ∈ [3, 5, 7, 13, 19, 23, 31, 89, 199] := by
        simpa [List.mem_cons, List.mem_singleton] using hmem
      have h3 : decide (p ∈ [3, 5, 7, 13, 19, 23, 31, 89, 199]) = true := decide_eq_true_eq.mpr hmem'
      rw [← hsb] at h3
      simpa [Bool.and_eq_true] using h3
  · have hp199 : 199 < p := by omega
    constructor
    · rintro ⟨hprime, hmod⟩
      have hgap : (nextPrime p - p) * (nextPrime (nextPrime p) - p) < p := by
        by_cases hle : p ≤ 18361375334787046697
        · exact hH1 p hp199 hle hprime
        · exact hH2 p (by omega) hprime
      set q := nextPrime p
      set r := nextPrime q
      have hq := nextPrime_spec p
      have hr := nextPrime_spec q
      have hqp : p < q := hq.1
      have hrq : q < r := hr.1
      have hmod_eq : (q * r) % p = (q - p) * (r - p) := by
        have h1 : q = p + (q - p) := (Nat.add_sub_of_le hqp.le).symm
        have h2 : r = p + (r - p) := (Nat.add_sub_of_le (hqp.trans hrq).le).symm
        calc
          (q * r) % p = ((p + (q - p)) * (p + (r - p))) % p := by rw [← h1, ← h2]
          _ = (p * (p + (r - p) + (q - p)) + (q - p) * (r - p)) % p := by ring_nf
          _ = ((q - p) * (r - p)) % p := Nat.mul_add_mod_self_left p _ _
          _ = (q - p) * (r - p) := Nat.mod_eq_of_lt hgap
      rw [hmod_eq] at hmod
      have hq_sub : 1 < q - p := by
        by_contra hle
        have hq_eq : q = p + 1 := by omega
        have hpar : 2 ∣ p ∨ 2 ∣ p + 1 := by omega
        rcases hpar with hd | hd
        · exact absurd (hprime.eq_one_or_self_of_dvd 2 hd) (by omega)
        · rw [← hq_eq] at hd
          exact absurd (hq.2.eq_one_or_self_of_dvd 2 hd) (by omega)
      have hr_sub : 1 < r - p := by omega
      exact absurd hmod (Nat.not_prime_mul (by omega) (by omega))
    · intro hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end OMA.R_oeis_a338567_R1
