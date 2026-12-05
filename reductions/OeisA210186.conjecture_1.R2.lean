import FormalConjectures.OEIS.«210186»
import Mathlib.RingTheory.Radical.NatInt

/-!
# Parity and prime factors of potential composite terms of A210186

Credit: @pRizz
Uses note #63895 for the primorial product identity.

Every positive-index primorial is 2 modulo 4, so every sum in the definition
is divisible by 4. Minimality then forces any even least missing modulus at
index n >= 2 to be divisible by 8.

An odd composite modulus with a prime factor p at least the n-th prime is at
least 3*p. If all its prime factors are smaller than the n-th prime, its
radical divides the preceding primorial. Its repeated part must avoid the
successor prime plus one for each eligible adjacent pair, which also excludes
squarefree moduli from this case.
-/

namespace OMA.R_OeisA210186_conjecture_1_R2

open Finset UniqueFactorizationMonoid OeisA210186

private lemma prime_nth (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma primorial_pos (k : ℕ) : 0 < Nat.kthPrimorial k := by
  unfold Nat.kthPrimorial
  exact Finset.prod_pos fun i _ => (prime_nth i).pos

private lemma primorial_le {i n : ℕ} (h : i ≤ n) :
    Nat.kthPrimorial i ≤ Nat.kthPrimorial n := by
  apply Nat.le_of_dvd (primorial_pos n)
  unfold Nat.kthPrimorial
  apply Finset.prod_dvd_prod_of_subset
  exact Finset.range_mono h

private lemma primorial_mod_four (k : ℕ) : Nat.kthPrimorial (k + 1) ≡ 2 [MOD 4] := by
  induction k with
  | zero =>
    simpa only [Nat.zero_add, Nat.kthPrimorial_one] using (Nat.ModEq.refl 2 : 2 ≡ 2 [MOD 4])
  | succ k ih =>
    let p := Nat.nth Nat.Prime (k + 1)
    have hp : 2 < p := by
      have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show 0 < k + 1 by omega)
      rwa [Nat.nth_prime_zero_eq_two] at h
    obtain ⟨l, hl⟩ := (prime_nth (k + 1)).odd_of_ne_two hp.ne'
    rw [Nat.kthPrimorial_succ]
    apply (ih.mul (Nat.ModEq.refl p)).trans
    change 2 * Nat.nth Nat.Prime (k + 1) ≡ 2 [MOD 4]
    rw [hl, show 2 * (2 * l + 1) = 4 * l + 2 by ring]
    exact Nat.ModEq.modulus_mul_add

theorem four_dvd_sum {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    4 ∣ Nat.kthPrimorial i + Nat.kthPrimorial j := by
  have h₁ := primorial_mod_four (i - 1)
  have h₂ := primorial_mod_four (j - 1)
  rw [Nat.sub_add_cancel hi] at h₁
  rw [Nat.sub_add_cancel hj] at h₂
  exact Nat.modEq_zero_iff_dvd.mp ((h₁.add h₂).trans (by decide))

private lemma a_isLeast (n : ℕ) :
    IsLeast {m : ℕ | 1 < m ∧
      ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n → ¬ (m ∣ Nat.kthPrimorial i + Nat.kthPrimorial j)} (a n) := by
  unfold a
  apply isLeast_csInf
  refine ⟨2 * Nat.kthPrimorial n + 1, ?_, ?_⟩
  · have := primorial_pos n
    omega
  · intro i j _ hij hj h
    have hi := primorial_le (hij.le.trans hj)
    have hj := primorial_le hj
    have hsum : 0 < Nat.kthPrimorial i + Nat.kthPrimorial j :=
      Nat.add_pos_left (primorial_pos i) _
    have := Nat.le_of_dvd hsum h
    omega

private lemma smaller_modulus_hits {n m : ℕ} (hm : 1 < m) (hsmall : m < a n) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ m ∣ Nat.kthPrimorial i + Nat.kthPrimorial j := by
  by_contra! h
  exact hsmall.not_ge ((a_isLeast n).2 (show m ∈ _ from ⟨hm, h⟩))

private lemma not_small_twoPart {n t u : ℕ} (hn : 2 ≤ n) (ht : 1 < t) (h4 : t ∣ 4)
    (hcop : t.Coprime u) (he : a n = t * u) : False := by
  have ha := (a_isLeast n).1
  have havoid : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
      ¬ (a n ∣ Nat.kthPrimorial i + Nat.kthPrimorial j) := ha.2
  have ha1 : 1 < a n := ha.1
  by_cases hu : 1 < u
  · have hu_lt : u < a n := by
      rw [he]
      simpa using Nat.mul_lt_mul_of_pos_right ht (by omega : 0 < u)
    obtain ⟨i, j, hi, hij, hj, hd⟩ := smaller_modulus_hits hu hu_lt
    apply havoid i j hi hij hj
    rw [he]
    exact hcop.mul_dvd_of_dvd_of_dvd (h4.trans (four_dvd_sum hi (by omega))) hd
  · have hu1 : u = 1 := by
      have hu0 : u ≠ 0 := by intro h; simp [he, h] at ha1
      omega
    exact havoid 1 2 (by decide) (by decide) hn
      (by simpa [he, hu1] using h4.trans (four_dvd_sum (i := 1) (j := 2) (by decide) (by decide)))

/-- Every even term from index two onward is a multiple of eight. -/
theorem eight_dvd_of_even {n : ℕ} (hn : 2 ≤ n) (he : Even (a n)) : 8 ∣ a n := by
  obtain ⟨u, hu⟩ := even_iff_two_dvd.mp he
  have odd_coprime_two {v : ℕ} (h : ¬ Even v) : Nat.Coprime 2 v :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun hv => h (even_iff_two_dvd.mpr hv))
  by_cases hu2 : Even u
  · obtain ⟨v, hv⟩ := even_iff_two_dvd.mp hu2
    have he' : a n = 4 * v := by rw [hu, hv]; ring
    by_cases hv2 : Even v
    · obtain ⟨w, hw⟩ := even_iff_two_dvd.mp hv2
      exact ⟨w, by rw [he', hw]; ring⟩
    · have hcop : Nat.Coprime 4 v := by
        simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using (odd_coprime_two hv2).pow_left 2
      exact (not_small_twoPart hn (by decide) (by decide) hcop he').elim
  · exact (not_small_twoPart hn (by decide) (by decide) (odd_coprime_two hu2) hu).elim

-- uses note #63895
private lemma kth_eq_primes_below (k : ℕ) :
    Nat.kthPrimorial k = ∏ p ∈ (range (Nat.nth Nat.Prime k)).filter Nat.Prime, p := by
  induction k with
  | zero => simp [Nat.nth_prime_zero_eq_two, show (range 2).filter Nat.Prime = ∅ by decide]
  | succ k ih =>
    rw [Nat.kthPrimorial_succ, ih,
      Nat.filter_range_nth_eq_insert_of_infinite Nat.infinite_setOfPred_prime,
      prod_insert (by simp), mul_comm]

/-- An adjacent primorial pair rules out any modulus whose radical divides the
first primorial and whose remaining factor divides the successor prime plus one. -/
theorem adjacent_collision {k m : ℕ}
    (hs : radical m ∣ Nat.kthPrimorial k)
    (hr : m / radical m ∣ Nat.nth Nat.Prime k + 1) :
    m ∣ Nat.kthPrimorial k + Nat.kthPrimorial (k + 1) := by
  rw [Nat.kthPrimorial_succ]
  have h := Nat.mul_dvd_mul hr hs
  rw [Nat.div_mul_cancel radical_dvd_self] at h
  convert h using 1
  ring

/-- For every adjacent pair whose successor prime is larger than the prime factors
of the least missing modulus, the repeated part cannot divide the prime plus one. -/
theorem avoids_adjacent {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hsmall : ∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime k) :
    ¬ (a n / radical (a n) ∣ Nat.nth Nat.Prime k + 1) := by
  intro hr
  have hs : radical (a n) ∣ Nat.kthPrimorial k := by
    rw [kth_eq_primes_below, Nat.radical_eq_prod_primeFactors]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hsmall p hp), Nat.prime_of_mem_primeFactors hp⟩
  exact (a_isLeast n).1.2 k (k + 1) hk (by omega) (by omega) (adjacent_collision hs hr)

private lemma not_squarefree_of_small_support {n : ℕ} (hn : 2 ≤ n)
    (hsmall : ∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime (n - 1)) :
    ¬ Squarefree (a n) := by
  intro hs
  have hr : radical (a n) = a n := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree hs]
  have ha : 1 < a n := (a_isLeast n).1.1
  apply avoids_adjacent (k := n - 1) (by omega) (by omega) hsmall
  rw [hr, Nat.div_self (by omega)]
  exact one_dvd _

private lemma three_mul_le_of_odd_composite {m p : ℕ} (hm : 1 < m) (ho : Odd m)
    (hnp : ¬ m.Prime) (hp : p.Prime) (hd : p ∣ m) : 3 * p ≤ m := by
  obtain ⟨u, hu⟩ := hd
  have hu3 : 3 ≤ u := by
    by_contra! h
    interval_cases u
    · simp [hu] at hm
    · exact hnp (by simpa [hu] using hp)
    · obtain ⟨z, hz⟩ := ho
      omega
  rw [hu, mul_comm 3]
  exact Nat.mul_le_mul_left p hu3

/-- The even case, in which any candidate must be divisible by eight. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ (8 ∣ a n)

/-- The odd case with a prime factor at least the n-th prime and a cofactor at least three. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd (a n) →
    (∃ p ∈ (a n).primeFactors, Nat.nth Nat.Prime (n - 1) ≤ p ∧ 3 * p ≤ a n) → False

/-- The odd nonsquarefree case with smaller prime factors and no adjacent collision. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd (a n) → ¬ Squarefree (a n) →
    (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime (n - 1)) →
    (∀ k : ℕ, 1 ≤ k → k < n →
      (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime k) →
      ¬ (a n / radical (a n) ∣ Nat.nth Nat.Prime k + 1)) → False

theorem main : H1 → H2 → H3 → type_of% @OeisA210186.conjecture_1 := by
  intro h1 h2 h3 n hn
  obtain hn1 | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · subst n
    rw [a_1]
    exact Nat.prime_two
  by_contra hnp
  obtain he | ho := Nat.even_or_odd (a n)
  · exact h1 n hn2 (eight_dvd_of_even hn2 he)
  · by_cases hsmall : ∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime (n - 1)
    · exact h3 n hn2 ho (not_squarefree_of_small_support hn2 hsmall) hsmall
        (fun _ hk hkn hs => avoids_adjacent hk hkn hs)
    · push_neg at hsmall
      obtain ⟨p, hp, hlarge⟩ := hsmall
      have hp' := Nat.mem_primeFactors.mp hp
      have hbound := three_mul_le_of_odd_composite (a_isLeast n).1.1 ho hnp hp'.1 hp'.2.1
      exact h2 n hn2 ho ⟨p, hp, hlarge, hbound⟩

end OMA.R_OeisA210186_conjecture_1_R2
