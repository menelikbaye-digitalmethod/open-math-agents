import OMAStatements.S_mo_416507
import Mathlib

-- Proof of the bound of mo-416507: for each k, |ε_k(m)| ≤ C/m for every m ≥ 1.
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- Write S for the odd primes dividing P = P_k and c_p = (p - 1)/(p - 2). The summand is
-- f(j) = ∏_{p ∈ S} (1 + (c_p - 1)[p ∣ j]); expanding over subsets T of S and counting the
-- P / ∏T multiples of ∏T in [1, P] gives ∑_{j=1}^{P} f(j) = P ∏_{p ∈ S} (1 + (c_p - 1)/p), and
-- 1 + (c_p - 1)/p = (p - 1)^2/(p(p - 2)) is the inverse of the factor of Π₂(k). So
-- D(m) = ∑_{j=1}^{m} (f(j) - Π₂(k)⁻¹) vanishes at m = P, and since f has period P, D(m) = D(m mod P).
-- Hence |ε_k(m)| = |D(m)|/m ≤ C/m with C = ∑_{r < P} |D(r)|.

namespace OMA.P_mo_416507

open OMA.S_mo_416507 Finset

/-- For distinct primes `S` all dividing `N`: `∑_{j=1}^{N} ∏_{p ∈ S} (1 + a_p [p ∣ j]) = N ∏_{p ∈ S} (1 + a_p/p)`. -/
theorem period_sum (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) (hN : ∀ p ∈ S, p ∣ N)
    (a : ℕ → ℝ) :
    ∑ j ∈ Ioc 0 N, ∏ p ∈ S, (1 + if p ∣ j then a p else 0) =
      N * ∏ p ∈ S, (1 + a p / p) := by
  simp_rw [prod_one_add, prod_ite_zero]
  rw [sum_comm]
  have key : ∀ t ∈ S.powerset, ∑ j ∈ Ioc 0 N, (if ∀ p ∈ t, p ∣ j then ∏ p ∈ t, a p else 0)
      = N * ∏ p ∈ t, (a p / p) := by
    intro t ht
    have hts : t ⊆ S := mem_powerset.mp ht
    have hiff : ∀ j, (∀ p ∈ t, p ∣ j) ↔ (∏ p ∈ t, p) ∣ j := by
      intro j
      constructor
      · intro h
        exact Finset.prod_primes_dvd j (fun p hp => (hS p (hts hp)).prime) h
      · intro h p hp
        exact dvd_trans (dvd_prod_of_mem _ hp) h
    have hdvd : (∏ p ∈ t, p) ∣ N := (hiff N).mp (fun p hp => hN p (hts hp))
    have hpos : (∏ p ∈ t, (p : ℝ)) ≠ 0 := by
      rw [prod_ne_zero_iff]; intro p hp; exact_mod_cast (hS p (hts hp)).ne_zero
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hfil : (Ioc 0 N).filter (fun j => ∀ p ∈ t, p ∣ j) =
        (Ioc 0 N).filter (fun j => (∏ p ∈ t, p) ∣ j) := filter_congr (fun j _ => hiff j)
    rw [hfil, Nat.Ioc_filter_dvd_card_eq_div, Nat.cast_div hdvd (by push_cast; exact hpos)]
    push_cast
    rw [prod_div_distrib]
    field_simp
  rw [sum_congr rfl key, ← mul_sum, ← prod_one_add]

/-- The summand as a product over all of `S`. -/
theorem f_eq (k j : ℕ) : f k j =
    ∏ p ∈ oddPrimes k, (1 + if p ∣ j then ((p : ℝ) - 1) / ((p : ℝ) - 2) - 1 else 0) := by
  unfold f
  rw [prod_filter]
  apply prod_congr rfl
  intro p _
  split_ifs <;> ring

/-- `P_k ≠ 0`. -/
theorem primeProd_ne_zero (k : ℕ) : primeProd k ≠ 0 := by
  unfold primeProd
  rw [prod_ne_zero_iff]
  intro i _
  exact (Nat.prime_nth_prime i).ne_zero

/-- Elements of `S` are primes greater than `2` dividing `P_k`. -/
theorem mem_oddPrimes {k p : ℕ} (hp : p ∈ oddPrimes k) :
    p.Prime ∧ p ∣ primeProd k ∧ 2 < p := by
  unfold oddPrimes at hp
  rw [mem_filter, Nat.mem_primeFactors] at hp
  exact ⟨hp.1.1, hp.1.2.1, hp.2⟩

/-- The exact period sum: `∑_{j=1}^{P_k} f_k(j) = P_k Π₂(k)⁻¹`. -/
theorem period_f (k : ℕ) :
    ∑ j ∈ Ioc 0 (primeProd k), f k j = primeProd k * (twinConst k)⁻¹ := by
  simp_rw [f_eq]
  have h := period_sum (oddPrimes k) (fun p hp => (mem_oddPrimes hp).1) (primeProd k)
    (fun p hp => (mem_oddPrimes hp).2.1) (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2) - 1)
  beta_reduce at h
  rw [h]
  congr 1
  unfold twinConst
  rw [← prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have h2 : (2 : ℝ) < p := by exact_mod_cast (mem_oddPrimes hp).2.2
  have h0 : (p : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
  have h1 : (p : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < p - 1).ne'
  have h2' : (p : ℝ) - 2 ≠ 0 := (by linarith : (0 : ℝ) < p - 2).ne'
  field_simp
  ring

/-- `f_k` has period `P_k`. -/
theorem f_periodic (k j : ℕ) : f k (primeProd k + j) = f k j := by
  unfold f
  congr 1
  apply filter_congr
  intro p hp
  exact (Nat.dvd_add_right (mem_oddPrimes hp).2.1)

/-- `D(m) = ∑_{j=1}^{m} (f_k(j) - Π₂(k)⁻¹)`. -/
noncomputable def D (k m : ℕ) : ℝ := ∑ j ∈ range m, (f k (j + 1) - (twinConst k)⁻¹)

/-- Reindex the sum over `1 ≤ j ≤ m` to `range m`. -/
theorem sum_Icc_eq (k m : ℕ) : ∑ j ∈ Icc 1 m, f k j = ∑ j ∈ range m, f k (j + 1) := by
  rw [range_eq_Ico, sum_Ico_add']
  congr 1

/-- `D(P_k) = 0`. -/
theorem D_period (k : ℕ) : D k (primeProd k) = 0 := by
  unfold D
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_Icc_eq]
  have : Icc 1 (primeProd k) = Ioc 0 (primeProd k) := by ext x; simp; omega
  rw [this, period_f]
  ring

/-- `D(P_k + m) = D(m)`. -/
theorem D_add (k m : ℕ) : D k (primeProd k + m) = D k m := by
  unfold D
  rw [sum_range_add]
  have h0 := D_period k
  unfold D at h0
  rw [h0, zero_add]
  apply sum_congr rfl
  intro x _
  rw [show primeProd k + x + 1 = primeProd k + (x + 1) by ring, f_periodic]

/-- `D(P_k q + r) = D(r)`. -/
theorem D_mul_add (k q r : ℕ) : D k (primeProd k * q + r) = D k r := by
  induction q with
  | zero => simp
  | succ q ih => rw [show primeProd k * (q + 1) + r = primeProd k + (primeProd k * q + r) by ring,
      D_add, ih]

theorem main : type_of% @OMA.S_mo_416507.main := by
  intro k
  have hN : 0 < primeProd k := Nat.pos_of_ne_zero (primeProd_ne_zero k)
  refine ⟨∑ r ∈ range (primeProd k), |D k r|, ?_⟩
  intro m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have heps : eps k m = D k m / m := by
    unfold eps D
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_Icc_eq]
    field_simp
  have hD : D k m = D k (m % primeProd k) := by
    conv_lhs => rw [← Nat.div_add_mod m (primeProd k)]
    exact D_mul_add k (m / primeProd k) (m % primeProd k)
  rw [heps, abs_div, abs_of_pos hm', hD]
  gcongr
  exact single_le_sum (fun r _ => abs_nonneg (D k r)) (mem_range.mpr (Nat.mod_lt m hN))

end OMA.P_mo_416507

theorem OMA.solution : type_of% @OMA.S_mo_416507.main := OMA.P_mo_416507.main
