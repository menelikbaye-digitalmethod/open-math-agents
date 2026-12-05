import OMAReductions.R_mo_442655_R1
import Mathlib

open OMA.S_mo_442655 Matrix BigOperators

private theorem en_sq {n : ℕ} (x : Fin n → ℂ) : euclid x ^ 2 = ∑ i, Complex.normSq (x i) := by
  unfold euclid
  rw [EuclideanSpace.norm_sq_eq]
  simp [Complex.sq_norm]

private theorem en_nonneg {n : ℕ} (x : Fin n → ℂ) : 0 ≤ euclid x := norm_nonneg _

private theorem pair_sq (a b : ℂ) :
    Complex.normSq (a - star b) + Complex.normSq (b + star a) =
      2 * (Complex.normSq a + Complex.normSq b) := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  ring

private noncomputable def signedRev (n : ℕ) : Mat n :=
  fun i j => if j = i.rev then (if i < i.rev then 1 else -1) else 0

private theorem signedRev_mulVec {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    (signedRev n *ᵥ x) i = (if i < i.rev then 1 else -1) * x i.rev := by
  classical
  simp [Matrix.mulVec, dotProduct, signedRev]

private theorem signedRev_mem (n : ℕ) : signedRev n ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply]
  simp only [signedRev, Matrix.star_apply, apply_ite star, star_zero]
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  by_cases h : i = j
  · subst j
    simp only [ite_true, Matrix.one_apply, star_one, star_neg]
    split <;> simp
  · have hr : i.rev ≠ j.rev := fun e => h (Fin.rev_injective e)
    simp [h, hr]

private theorem sum_rev {n : ℕ} (f : Fin n → ℝ) : (∑ i : Fin n, f i.rev) = ∑ i, f i := by
  exact Equiv.sum_comp Fin.revPerm f

private theorem even_bound {n : ℕ} (hn : Even n) (x : Fin n → ℂ) :
    euclid (x - signedRev n *ᵥ star x) ≤ Real.sqrt 2 * euclid x := by
  let y := x - signedRev n *ᵥ star x
  have hp (i : Fin n) : Complex.normSq (y i) + Complex.normSq (y i.rev) =
      2 * (Complex.normSq (x i) + Complex.normSq (x i.rev)) := by
    have hne : i ≠ i.rev := by
      intro e
      obtain ⟨k, hk⟩ := hn
      have he := congrArg Fin.val e
      simp [Fin.val_rev] at he
      have hi := i.isLt
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [y, Pi.sub_apply, signedRev_mulVec, Fin.rev_rev, h, not_lt.mpr h.le, sub_neg_eq_add] using pair_sq (x i) (x i.rev)
    · simpa [y, Pi.sub_apply, signedRev_mulVec, Fin.rev_rev, h, not_lt.mpr h.le, sub_neg_eq_add, add_comm] using pair_sq (x i.rev) (x i)
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ => hp i)
  have hs' : (∑ i, Complex.normSq (y i)) + (∑ i, Complex.normSq (y i)) =
      2 * ((∑ i, Complex.normSq (x i)) + (∑ i, Complex.normSq (x i))) := by
    calc
      _ = ∑ i : Fin n, (Complex.normSq (y i) + Complex.normSq (y i.rev)) := by
        rw [Finset.sum_add_distrib, sum_rev (fun i => Complex.normSq (y i))]
      _ = ∑ i : Fin n, 2 * (Complex.normSq (x i) + Complex.normSq (x i.rev)) := hs
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_rev (fun i => Complex.normSq (x i))]
  have he : euclid y ^ 2 = 2 * euclid x ^ 2 := by
    rw [en_sq, en_sq]
    linarith
  change euclid y ≤ Real.sqrt 2 * euclid x
  have hh : (Real.sqrt 2 * euclid x)^2 = euclid y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), he]
  nlinarith [en_nonneg y, mul_nonneg (Real.sqrt_nonneg 2) (en_nonneg x)]

private theorem odd_bound {n : ℕ} (x : Fin n → ℂ) : euclid (x - star x) ≤ 2 * euclid x := by
  have h (i : Fin n) : Complex.normSq ((x - star x) i) ≤ 4 * Complex.normSq (x i) := by
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith [sq_nonneg (x i).re]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => h i)
  rw [← Finset.mul_sum, ← en_sq, ← en_sq] at hs
  nlinarith [en_nonneg (x - star x), en_nonneg x]

theorem OMA.solution : OMA.R_mo_442655_R1.H1 := by
  intro n hn
  by_cases h : Even n
  · simp only [if_pos h]
    refine ⟨Real.sqrt_nonneg _, 1, ⟨signedRev n, signedRev_mem n⟩, fun x => ?_⟩
    simpa using even_bound h x
  · simp only [if_neg h]
    refine ⟨by norm_num, 1, 1, fun x => ?_⟩
    simpa using odd_bound x
