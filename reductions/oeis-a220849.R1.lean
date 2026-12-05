import OMAStatements.S_oeis_a220849

/-!
# Injectivity of the product of initial divisor products

Source: https://oeis.org/A220849
Credit: @kelanok

A220849 preserves the set of prime divisors and strictly increases along proper
divisibility. In particular a prime power or a squarefree number cannot collide
with a different input. It suffices to separate incomparable nonsquarefree inputs
having the same two prime divisors, and those having three or more.
-/

namespace OMA.R_oeis_a220849_R1

open Finset OMA.S_oeis_a220849

/-- Incomparable inputs on the same pair of primes. -/
def H1 : Prop := ∀ m n : ℕ, 0 < m → m < n → ¬m ∣ n →
    m.primeFactors = n.primeFactors → m.primeFactors.card = 2 →
    ¬Squarefree m → ¬Squarefree n → a m ≠ a n

/-- Incomparable inputs on at least three common primes. -/
def H2 : Prop := ∀ m n : ℕ, 0 < m → m < n → ¬m ∣ n →
    m.primeFactors = n.primeFactors → 3 ≤ m.primeFactors.card →
    ¬Squarefree m → ¬Squarefree n → a m ≠ a n

lemma prefix_pos (n d : ℕ) : 0 < (∏ e ∈ n.divisors.filter (· ≤ d), e) :=
  prod_pos fun _ he => Nat.pos_of_mem_divisors (mem_filter.mp he).1

lemma value_pos (n : ℕ) : 0 < a n :=
  prod_pos fun d _ => prefix_pos n d

lemma self_dvd_prefix {n : ℕ} (hn : 0 < n) : n ∣ (∏ e ∈ n.divisors.filter (· ≤ n), e) :=
  dvd_prod_of_mem id (mem_filter.mpr ⟨Nat.mem_divisors_self n hn.ne', le_rfl⟩)

lemma support {n : ℕ} (hn : 0 < n) : (a n).primeFactors = n.primeFactors := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (value_pos n).ne', Nat.mem_primeFactors_of_ne_zero hn.ne']
  refine and_congr_right fun hp => ⟨fun hd => ?_, fun hd => ?_⟩
  · obtain ⟨d, _, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨e, he, hpe⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    exact hpe.trans (Nat.dvd_of_mem_divisors (mem_filter.mp he).1)
  · exact hd.trans ((self_dvd_prefix hn).trans
      (dvd_prod_of_mem (fun d => ∏ e ∈ n.divisors.filter (· ≤ d), e) (Nat.mem_divisors_self n hn.ne')))

lemma strict_of_dvd {m n : ℕ} (hm : 0 < m) (hlt : m < n) (hd : m ∣ n) : a m < a n := by
  let divisorPrefix (k d : ℕ) := ∏ e ∈ k.divisors.filter (· ≤ d), e
  have hn : 0 < n := by omega
  have incl := Nat.divisors_subset_of_dvd hn.ne' hd
  have hnot : n ∉ m.divisors := fun h => hlt.not_ge (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors h))
  have hpref (d : ℕ) : divisorPrefix m d ≤ divisorPrefix n d := by
    apply Nat.le_of_dvd (prefix_pos n d)
    exact prod_dvd_prod_of_subset _ _ id (filter_subset_filter _ incl)
  have compare : a m ≤ ∏ d ∈ m.divisors, divisorPrefix n d :=
    prod_le_prod' fun d _ => hpref d
  have add_last : divisorPrefix n n * (∏ d ∈ m.divisors, divisorPrefix n d) ≤ a n := by
    rw [← prod_insert hnot]
    apply Nat.le_of_dvd (value_pos n)
    exact prod_dvd_prod_of_subset _ _ (divisorPrefix n)
      (insert_subset (Nat.mem_divisors_self n hn.ne') incl)
  have hn_le := Nat.le_of_dvd (prefix_pos n n) (self_dvd_prefix hn)
  have hprod := (value_pos m).trans_le compare
  change n ≤ divisorPrefix n n at hn_le
  have hlarge : 1 < divisorPrefix n n := by omega
  exact (compare.trans_lt (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hlarge hprod)).trans_le add_last

lemma comparable_singleton {m n p : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs : m.primeFactors = {p}) (ht : n.primeFactors = {p}) : m ∣ n ∨ n ∣ m := by
  have power {k : ℕ} (hk : 0 < k) (h : k.primeFactors = {p}) :
      k = p ^ k.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hk.ne'
    intro d hd hdk
    have mem := hd.mem_primeFactors hdk hk.ne'
    simpa [h] using mem
  rcases le_total m.primeFactorsList.length n.primeFactorsList.length with hab | hba
  · exact Or.inl (by simpa only [← power hm hs, ← power hn ht] using pow_dvd_pow p hab)
  · exact Or.inr (by simpa only [← power hm hs, ← power hn ht] using pow_dvd_pow p hba)

lemma separate (h1 : H1) (h2 : H2) {m n : ℕ} (hm : 0 < m) (hlt : m < n) : a m ≠ a n := by
  intro eq
  have hn : 0 < n := by omega
  have hs : m.primeFactors = n.primeFactors := by rw [← support hm, eq, support hn]
  have hmn : ¬m ∣ n := fun hd => (strict_of_dvd hm hlt hd).ne eq
  have hnm : ¬n ∣ m := fun hd => hlt.not_ge (Nat.le_of_dvd hm hd)
  have nsm : ¬Squarefree m := fun h => hmn (by
    rw [← Nat.prod_primeFactors_of_squarefree h, hs]
    exact Nat.prod_primeFactors_dvd n)
  have nsn : ¬Squarefree n := fun h => hnm (by
    rw [← Nat.prod_primeFactors_of_squarefree h, ← hs]
    exact Nat.prod_primeFactors_dvd m)
  have atleast : 2 ≤ m.primeFactors.card := by
    by_contra! hc
    by_cases hz : m.primeFactors.card = 0
    · have h := Nat.primeFactors_eq_empty.mp (card_eq_zero.mp hz)
      rcases h with h | h
      · omega
      · exact nsm (h ▸ squarefree_one)
    · obtain ⟨p, hp⟩ := card_eq_one.mp (show m.primeFactors.card = 1 by omega)
      exact (comparable_singleton hm hn hp (hs ▸ hp)).elim hmn hnm
  by_cases hc : m.primeFactors.card = 2
  · exact h1 m n hm hlt hmn hs hc nsm nsn eq
  · exact h2 m n hm hlt hmn hs (by omega) nsm nsn eq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220849.main := by
  intro h1 h2 m n hm hn eq
  rcases lt_trichotomy m n with h | h | h
  · exact (separate h1 h2 hm h eq).elim
  · exact h
  · exact (separate h1 h2 hn h eq.symm).elim

end OMA.R_oeis_a220849_R1
