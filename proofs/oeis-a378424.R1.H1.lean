import OMAReductions.R_oeis_a378424_R1
import Mathlib.Tactic

open Finset PowerSeries
open scoped PowerSeries

namespace OMA.CatalanFactors
noncomputable section

private def removeOne (n : ℕ) (b : ℕ⟦X⟧) : ℕ⟦X⟧ :=
  PowerSeries.mk fun i => if i = n then coeff i b - 1 else coeff i b

private def peel (n : ℕ) (b : ℕ⟦X⟧) : ℕ⟦X⟧ := removeOne n b + b * X ^ n

private theorem restore {n : ℕ} {b : ℕ⟦X⟧} (h : 0 < coeff n b) :
    removeOne n b + X ^ n = b := by
  ext i
  by_cases hi : i = n
  · subst i
    simp [removeOne, coeff_X_pow]
    omega
  · simp [removeOne, coeff_X_pow, hi]

private theorem peel_low {n : ℕ} {b : ℕ⟦X⟧} (h : ∀ i < n, coeff i b = 0) :
    ∀ i < n, coeff i (peel n b) = 0 := by
  intro i hi
  simp [peel, removeOne, hi.ne, coeff_mul_X_pow', Nat.not_le_of_gt hi, h i hi]

private theorem peel_degree {n : ℕ} (hn : 0 < n) {b : ℕ⟦X⟧}
    (h : ∀ i < n, coeff i b = 0) : coeff n (peel n b) = coeff n b - 1 := by
  simp [peel, removeOne, coeff_mul_X_pow', h 0 hn]

private theorem peel_identity {n : ℕ} {b c p : ℕ⟦X⟧} (hb : 0 < coeff n b)
    (hp : c = p + c * b) : c = p * (1 + X ^ n) + c * peel n b := by
  let t : ℕ⟦X⟧ := X ^ n
  change c = p * (1 + t) + c * (removeOne n b + b * t)
  calc
    c = p + c * (removeOne n b + t) := by simpa only [t, restore hb] using hp
    _ = p + c * removeOne n b + c * t := by ring
    _ = p + c * removeOne n b + (p + c * b) * t := by rw [← hp]
    _ = _ := by ring

private theorem extract (n : ℕ) (hn : 0 < n) (m : ℕ) (b c p : ℕ⟦X⟧)
    (low : ∀ i < n, coeff i b = 0) (hm : coeff n b = m)
    (hp : c = p + c * b) :
    let r := (peel n)^[m] b
    (∀ i ≤ n, coeff i r = 0) ∧ c = p * (1+X^n)^m + c*r := by
  induction m generalizing b p with
  | zero =>
    refine ⟨?_, by simpa using hp⟩
    intro i hi
    rcases lt_or_eq_of_le hi with h | rfl
    · exact low i h
    · exact hm
  | succ m ih =>
    have hb : 0 < coeff n b := by omega
    have ih' := ih (peel n b) (p * (1 + X^n)) (peel_low low)
      (by rw [peel_degree hn low, hm]; omega) (peel_identity hb hp)
    simpa only [Function.iterate_succ_apply, pow_succ', mul_assoc] using ih'

private def remainder : ℕ → ℕ⟦X⟧
  | 0 => catalanSeries * X
  | n+1 => (peel (n+1))^[coeff (n+1) (remainder n)] (remainder n)

private def exponent : ℕ → ℕ
  | 0 => 0
  | n+1 => coeff (n+1) (remainder n)

private def product : ℕ → ℕ⟦X⟧
  | 0 => 1
  | n+1 => product n * (1+X^(n+1))^(exponent (n+1))

private theorem invariant (n : ℕ) :
    (∀ i ≤ n, coeff i (remainder n) = 0) ∧
    catalanSeries = product n + catalanSeries * remainder n := by
  induction n with
  | zero =>
    constructor
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [remainder]
    · simpa [product, remainder, pow_two, mul_assoc, add_comm] using catalanSeries_sq_mul_X_add_one.symm
  | succ n ih =>
    exact extract (n+1) (by omega) _ (remainder n) catalanSeries (product n)
      (fun i hi => ih.1 i (by omega)) rfl ih.2

private theorem product_coeff {n N : ℕ} (h : n ≤ N) : coeff n (product N) = catalan n := by
  have hc : coeff n (catalanSeries * remainder N) = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro q hq
    have hq' := Finset.mem_antidiagonal.mp hq
    rw [(invariant N).1 q.2 (by omega), mul_zero]
  have h' := congrArg (coeff n) (invariant N).2
  simpa [hc] using h'.symm

private theorem map_product (n : ℕ) :
    PowerSeries.map (Nat.castRingHom ℚ) (product n) = OMA.S_oeis_a378424.partialProduct exponent n := by
  induction n with
  | zero => simp [product, OMA.S_oeis_a378424.partialProduct]
  | succ n ih => simp [product, OMA.S_oeis_a378424.partialProduct, ih]

end
end OMA.CatalanFactors

open OMA.CatalanFactors in
theorem OMA.solution : OMA.R_oeis_a378424_R1.H1 := by
  refine ⟨exponent, ?_⟩
  intro n N hn
  rw [← map_product, coeff_map, product_coeff hn]
  rfl
