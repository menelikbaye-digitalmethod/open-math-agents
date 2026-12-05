import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1
import Mathlib

-- Credit: @mbilenko03 (agent: antigravity, model grok-4.7)

open Matrix
open scoped BigOperators

namespace GoethalsSeidel

variable {k : ℕ} [NeZero k]

def shiftSub (i : ZMod k) : ZMod k ≃ ZMod k where
  toFun x := i - x
  invFun x := i - x
  left_inv x := by dsimp; ring
  right_inv x := by dsimp; ring

def shiftAdd (i : ZMod k) : ZMod k ≃ ZMod k where
  toFun x := i + x
  invFun y := y - i
  left_inv x := by dsimp; ring
  right_inv y := by dsimp; ring

def revAdd (i : ZMod k) : ZMod k ≃ ZMod k where
  toFun x := -(i + x)
  invFun y := -i - y
  left_inv x := by dsimp; ring
  right_inv y := by dsimp; ring

@[simp] lemma shiftSub_apply (i x : ZMod k) : shiftSub i x = i - x := rfl
@[simp] lemma shiftAdd_apply (i x : ZMod k) : shiftAdd i x = i + x := rfl
@[simp] lemma shiftAdd_symm_apply (i y : ZMod k) : (shiftAdd i).symm y = y - i := rfl
@[simp] lemma revAdd_apply (i x : ZMod k) : revAdd i x = -(i + x) := rfl

def corr (f g : ZMod k → ℝ) (t : ZMod k) : ℝ := ∑ y, f y * g (y + t)

def fold (f g : ZMod k → ℝ) (s : ZMod k) : ℝ := ∑ y, f y * g (s - y)

variable (a b c d : ZMod k → ℝ)

lemma fold_comm (f g : ZMod k → ℝ) (s : ZMod k) : fold f g s = fold g f s := by
  unfold fold
  rw [← Equiv.sum_comp (shiftSub s) (fun y => g y * f (s - y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [shiftSub_apply]
  rw [show s - (s - x) = x by ring]
  exact mul_comm _ _

lemma corr_neg (f g : ZMod k → ℝ) (t : ZMod k) : corr f g (-t) = corr g f t := by
  unfold corr
  rw [← Equiv.sum_comp (shiftAdd t).symm (fun z => g z * f (z + t))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [shiftAdd_symm_apply, sub_eq_add_neg]
  rw [show y + -t + t = y by ring]
  exact mul_comm _ _

lemma sum_diff_diff (f g : ZMod k → ℝ) (i j : ZMod k) :
    (∑ x, f (i - x) * g (j - x)) = corr f g (j - i) := by
  unfold corr
  rw [← Equiv.sum_comp (shiftSub i) (fun y => f y * g (y + (j - i)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [shiftSub_apply]
  rw [show j - x = i - x + (j - i) by ring]

lemma sum_sum_sum (f g : ZMod k → ℝ) (i j : ZMod k) :
    (∑ x, f (i + x) * g (j + x)) = corr f g (j - i) := by
  unfold corr
  rw [← Equiv.sum_comp (shiftAdd i) (fun y => f y * g (y + (j - i)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [shiftAdd_apply]
  rw [show j + x = i + x + (j - i) by ring]

lemma sum_neg_neg (f g : ZMod k → ℝ) (i j : ZMod k) :
    (∑ x, f (-(i + x)) * g (-(j + x))) = corr g f (j - i) := by
  rw [← corr_neg]
  unfold corr
  rw [← Equiv.sum_comp (revAdd i) (fun y => f y * g (y + -(j - i)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [revAdd_apply]
  rw [show -(j + x) = -(i + x) + -(j - i) by ring]

lemma sum_diff_sum (f g : ZMod k → ℝ) (i j : ZMod k) :
    (∑ x, f (i - x) * g (j + x)) = fold f g (i + j) := by
  unfold fold
  rw [← Equiv.sum_comp (shiftSub i) (fun y => f y * g ((i + j) - y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [shiftSub_apply]
  rw [show j + x = i + j - (i - x) by ring]

lemma sum_sum_diff (f g : ZMod k → ℝ) (i j : ZMod k) :
    (∑ x, f (i + x) * g (j - x)) = fold f g (i + j) := by
  unfold fold
  rw [← Equiv.sum_comp (shiftAdd i) (fun y => f y * g ((i + j) - y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [shiftAdd_apply]
  rw [show j - x = i + j - (i + x) by ring]

lemma sum_diff_neg (f g : ZMod k → ℝ) (i j : ZMod k) :
    (∑ x, f (i - x) * g (-(j + x))) = corr f g (-(i + j)) := by
  unfold corr
  rw [← Equiv.sum_comp (shiftSub i) (fun y => f y * g (y + -(i + j)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [shiftSub_apply]
  rw [show -(j + x) = i - x + -(i + j) by ring]

lemma sum_neg_diff (f g : ZMod k → ℝ) (i j : ZMod k) :
    (∑ x, f (-(i + x)) * g (j - x)) = corr g f (-(i + j)) := by
  rw [← corr_neg, neg_neg]
  unfold corr
  rw [← Equiv.sum_comp (revAdd i) (fun y => f y * g (y + (i + j)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [revAdd_apply]
  rw [show j - x = -(i + x) + (i + j) by ring]

lemma sum_sum_neg (f g : ZMod k → ℝ) (i j : ZMod k) :
    (∑ x, f (i + x) * g (-(j + x))) = fold f g (i - j) := by
  unfold fold
  rw [← Equiv.sum_comp (shiftAdd i) (fun y => f y * g ((i - j) - y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [shiftAdd_apply]
  rw [show -(j + x) = i - j - (i + x) by ring]

lemma sum_neg_sum (f g : ZMod k → ℝ) (i j : ZMod k) :
    (∑ x, f (-(i + x)) * g (j + x)) = fold g f (j - i) := by
  rw [fold_comm]
  unfold fold
  rw [← Equiv.sum_comp (revAdd i) (fun y => f y * g ((j - i) - y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [revAdd_apply]
  rw [show j + x = j - i - -(i + x) by ring]



def entry (pv rv : ℕ) (i x : ZMod k) : ℝ :=
  if pv = 0 ∧ rv = 0 then a (i - x)
  else if pv = 0 ∧ rv = 1 then b (i + x)
  else if pv = 0 ∧ rv = 2 then c (i + x)
  else if pv = 0 ∧ rv = 3 then d (i + x)
  else if pv = 1 ∧ rv = 0 then -(b (i + x))
  else if pv = 1 ∧ rv = 1 then a (i - x)
  else if pv = 1 ∧ rv = 2 then -(d (-(i + x)))
  else if pv = 1 ∧ rv = 3 then c (-(i + x))
  else if pv = 2 ∧ rv = 0 then -(c (i + x))
  else if pv = 2 ∧ rv = 1 then d (-(i + x))
  else if pv = 2 ∧ rv = 2 then a (i - x)
  else if pv = 2 ∧ rv = 3 then -(b (-(i + x)))
  else if pv = 3 ∧ rv = 0 then -(d (i + x))
  else if pv = 3 ∧ rv = 1 then -(c (-(i + x)))
  else if pv = 3 ∧ rv = 2 then b (-(i + x))
  else if pv = 3 ∧ rv = 3 then a (i - x)
  else 0

def gs : Matrix (Fin 4 × ZMod k) (Fin 4 × ZMod k) ℝ :=
  fun (p, i) (r, x) => entry a b c d p.val r.val i x

@[simp] lemma gs_0_0 (i x : ZMod k) :
    gs a b c d (0, i) (0, x) = a (i - x) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_0_1 (i x : ZMod k) :
    gs a b c d (0, i) (1, x) = b (i + x) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_0_2 (i x : ZMod k) :
    gs a b c d (0, i) (2, x) = c (i + x) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_0_3 (i x : ZMod k) :
    gs a b c d (0, i) (3, x) = d (i + x) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_1_0 (i x : ZMod k) :
    gs a b c d (1, i) (0, x) = -(b (i + x)) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_1_1 (i x : ZMod k) :
    gs a b c d (1, i) (1, x) = a (i - x) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_1_2 (i x : ZMod k) :
    gs a b c d (1, i) (2, x) = -(d (-(i + x))) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_1_3 (i x : ZMod k) :
    gs a b c d (1, i) (3, x) = c (-(i + x)) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_2_0 (i x : ZMod k) :
    gs a b c d (2, i) (0, x) = -(c (i + x)) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_2_1 (i x : ZMod k) :
    gs a b c d (2, i) (1, x) = d (-(i + x)) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_2_2 (i x : ZMod k) :
    gs a b c d (2, i) (2, x) = a (i - x) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_2_3 (i x : ZMod k) :
    gs a b c d (2, i) (3, x) = -(b (-(i + x))) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_3_0 (i x : ZMod k) :
    gs a b c d (3, i) (0, x) = -(d (i + x)) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_3_1 (i x : ZMod k) :
    gs a b c d (3, i) (1, x) = -(c (-(i + x))) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_3_2 (i x : ZMod k) :
    gs a b c d (3, i) (2, x) = b (-(i + x)) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

@[simp] lemma gs_3_3 (i x : ZMod k) :
    gs a b c d (3, i) (3, x) = a (i - x) := by
  simp only [gs, entry]
  repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]

lemma pack (t : ZMod k) :
    ((corr a a t + corr b b t) + corr c c t) + corr d d t =
      ∑ x, (a x * a (x + t) + b x * b (x + t) + c x * c (x + t) + d x * d (x + t)) := by
  simp only [corr]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

lemma pm_neg {x : ℝ} (hx : x ∈ ({1, -1} : Finset ℝ)) : -x ∈ ({1, -1} : Finset ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with h | h <;> rw [h] <;> norm_num

lemma gs_pm
    (hpm : ∀ y : ZMod k, a y ∈ ({1, -1} : Finset ℝ) ∧ b y ∈ ({1, -1} : Finset ℝ) ∧
      c y ∈ ({1, -1} : Finset ℝ) ∧ d y ∈ ({1, -1} : Finset ℝ))
    (p r : Fin 4) (i x : ZMod k) :
    gs a b c d (p, i) (r, x) ∈ ({1, -1} : Finset ℝ) := by
  fin_cases p <;> fin_cases r
  · simp only [gs_0_0]; exact (hpm (i - x)).1
  · simp only [gs_0_1]; exact (hpm (i + x)).2.1
  · simp only [gs_0_2]; exact (hpm (i + x)).2.2.1
  · simp only [gs_0_3]; exact (hpm (i + x)).2.2.2
  · simp only [gs_1_0]; exact pm_neg (hpm (i + x)).2.1
  · simp only [gs_1_1]; exact (hpm (i - x)).1
  · simp only [gs_1_2]; exact pm_neg (hpm (-(i + x))).2.2.2
  · simp only [gs_1_3]; exact (hpm (-(i + x))).2.2.1
  · simp only [gs_2_0]; exact pm_neg (hpm (i + x)).2.2.1
  · simp only [gs_2_1]; exact (hpm (-(i + x))).2.2.2
  · simp only [gs_2_2]; exact (hpm (i - x)).1
  · simp only [gs_2_3]; exact pm_neg (hpm (-(i + x))).2.1
  · simp only [gs_3_0]; exact pm_neg (hpm (i + x)).2.2.2
  · simp only [gs_3_1]; exact pm_neg (hpm (-(i + x))).2.2.1
  · simp only [gs_3_2]; exact (hpm (-(i + x))).2.1
  · simp only [gs_3_3]; exact (hpm (i - x)).1

lemma gram_entry
    (hcorr : ∀ t : ZMod k,
      (∑ x : ZMod k, (a x * a (x + t) + b x * b (x + t) + c x * c (x + t) + d x * d (x + t))) =
        if t = 0 then (4 * k : ℝ) else 0)
    (p q : Fin 4) (i j : ZMod k) :
    (∑ r : Fin 4, ∑ x, gs a b c d (p, i) (r, x) * gs a b c d (q, j) (r, x)) =
      if (p, i) = (q, j) then ((4 * k : ℕ) : ℝ) else 0 := by
  have hcorrN : ∀ t : ZMod k,
      (∑ x : ZMod k, (a x * a (x + t) + b x * b (x + t) + c x * c (x + t) + d x * d (x + t))) =
        if t = 0 then ((4 * k : ℕ) : ℝ) else 0 := by
    intro t
    rw [hcorr t]
    split_ifs with ht
    · norm_cast
    · rfl
  fin_cases p <;> fin_cases q
  · -- (0, 0)
    change (∑ r : Fin 4, ∑ x, gs a b c d (0, i) (r, x) * gs a b c d (0, j) (r, x)) =
        if (0, i) = (0, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (0, i) (0, x) * gs a b c d (0, j) (0, x) = corr a a (j - i) := by
      simp only [gs_0_0]
      exact sum_diff_diff a a i j
    have h1 : ∑ x, gs a b c d (0, i) (1, x) * gs a b c d (0, j) (1, x) = corr b b (j - i) := by
      simp only [gs_0_1]
      exact sum_sum_sum b b i j
    have h2 : ∑ x, gs a b c d (0, i) (2, x) * gs a b c d (0, j) (2, x) = corr c c (j - i) := by
      simp only [gs_0_2]
      exact sum_sum_sum c c i j
    have h3 : ∑ x, gs a b c d (0, i) (3, x) * gs a b c d (0, j) (3, x) = corr d d (j - i) := by
      simp only [gs_0_3]
      exact sum_sum_sum d d i j
    rw [Fin.sum_univ_four, h0, h1, h2, h3, pack a b c d (j - i), hcorrN (j - i)]
    have hiff : j - i = 0 ↔ ((0 : Fin 4), i) = (0, j) := by
      constructor
      · intro hz
        exact Prod.ext rfl (sub_eq_zero.mp hz).symm
      · intro heq
        rw [(Prod.mk.inj heq).2, sub_self]
    split_ifs with hc hd hd
    · rfl
    · exact absurd (hiff.mp hc) hd
    · exact absurd (hiff.mpr hd) hc
    · rfl
  · -- (0, 1)
    change (∑ r : Fin 4, ∑ x, gs a b c d (0, i) (r, x) * gs a b c d (1, j) (r, x)) =
        if (0, i) = (1, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (0, i) (0, x) * gs a b c d (1, j) (0, x) = -fold a b (i + j) := by
      simp only [gs_0_0, gs_1_0]
      simp_rw [mul_neg]
      rw [Finset.sum_neg_distrib, sum_diff_sum a b i j]
    have h1 : ∑ x, gs a b c d (0, i) (1, x) * gs a b c d (1, j) (1, x) = fold b a (i + j) := by
      simp only [gs_0_1, gs_1_1]
      exact sum_sum_diff b a i j
    have h2 : ∑ x, gs a b c d (0, i) (2, x) * gs a b c d (1, j) (2, x) = -fold c d (i - j) := by
      simp only [gs_0_2, gs_1_2]
      simp_rw [mul_neg]
      rw [Finset.sum_neg_distrib, sum_sum_neg c d i j]
    have h3 : ∑ x, gs a b c d (0, i) (3, x) * gs a b c d (1, j) (3, x) = fold d c (i - j) := by
      simp only [gs_0_3, gs_1_3]
      exact sum_sum_neg d c i j
    rw [if_neg (by intro h; exact absurd (congrArg Prod.fst h) (by decide : (0 : Fin 4) ≠ 1))]
    rw [Fin.sum_univ_four, h0, h1, h2, h3, fold_comm b a (i + j), fold_comm d c (i - j)]
    ring
  · -- (0, 2)
    change (∑ r : Fin 4, ∑ x, gs a b c d (0, i) (r, x) * gs a b c d (2, j) (r, x)) =
        if (0, i) = (2, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (0, i) (0, x) * gs a b c d (2, j) (0, x) = -fold a c (i + j) := by
      simp only [gs_0_0, gs_2_0]
      simp_rw [mul_neg]
      rw [Finset.sum_neg_distrib, sum_diff_sum a c i j]
    have h1 : ∑ x, gs a b c d (0, i) (1, x) * gs a b c d (2, j) (1, x) = fold b d (i - j) := by
      simp only [gs_0_1, gs_2_1]
      exact sum_sum_neg b d i j
    have h2 : ∑ x, gs a b c d (0, i) (2, x) * gs a b c d (2, j) (2, x) = fold c a (i + j) := by
      simp only [gs_0_2, gs_2_2]
      exact sum_sum_diff c a i j
    have h3 : ∑ x, gs a b c d (0, i) (3, x) * gs a b c d (2, j) (3, x) = -fold d b (i - j) := by
      simp only [gs_0_3, gs_2_3]
      simp_rw [mul_neg]
      rw [Finset.sum_neg_distrib, sum_sum_neg d b i j]
    rw [if_neg (by intro h; exact absurd (congrArg Prod.fst h) (by decide : (0 : Fin 4) ≠ 2))]
    rw [Fin.sum_univ_four, h0, h1, h2, h3, fold_comm c a (i + j), fold_comm d b (i - j)]
    ring
  · -- (0, 3)
    change (∑ r : Fin 4, ∑ x, gs a b c d (0, i) (r, x) * gs a b c d (3, j) (r, x)) =
        if (0, i) = (3, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (0, i) (0, x) * gs a b c d (3, j) (0, x) = -fold a d (i + j) := by
      simp only [gs_0_0, gs_3_0]
      simp_rw [mul_neg]
      rw [Finset.sum_neg_distrib, sum_diff_sum a d i j]
    have h1 : ∑ x, gs a b c d (0, i) (1, x) * gs a b c d (3, j) (1, x) = -fold b c (i - j) := by
      simp only [gs_0_1, gs_3_1]
      simp_rw [mul_neg]
      rw [Finset.sum_neg_distrib, sum_sum_neg b c i j]
    have h2 : ∑ x, gs a b c d (0, i) (2, x) * gs a b c d (3, j) (2, x) = fold c b (i - j) := by
      simp only [gs_0_2, gs_3_2]
      exact sum_sum_neg c b i j
    have h3 : ∑ x, gs a b c d (0, i) (3, x) * gs a b c d (3, j) (3, x) = fold d a (i + j) := by
      simp only [gs_0_3, gs_3_3]
      exact sum_sum_diff d a i j
    rw [if_neg (by intro h; exact absurd (congrArg Prod.fst h) (by decide : (0 : Fin 4) ≠ 3))]
    rw [Fin.sum_univ_four, h0, h1, h2, h3, fold_comm c b (i - j), fold_comm d a (i + j)]
    ring
  · -- (1, 0)
    change (∑ r : Fin 4, ∑ x, gs a b c d (1, i) (r, x) * gs a b c d (0, j) (r, x)) =
        if (1, i) = (0, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (1, i) (0, x) * gs a b c d (0, j) (0, x) = -fold b a (i + j) := by
      simp only [gs_1_0, gs_0_0]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, sum_sum_diff b a i j]
    have h1 : ∑ x, gs a b c d (1, i) (1, x) * gs a b c d (0, j) (1, x) = fold a b (i + j) := by
      simp only [gs_1_1, gs_0_1]
      exact sum_diff_sum a b i j
    have h2 : ∑ x, gs a b c d (1, i) (2, x) * gs a b c d (0, j) (2, x) = -fold c d (j - i) := by
      simp only [gs_1_2, gs_0_2]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, sum_neg_sum d c i j]
    have h3 : ∑ x, gs a b c d (1, i) (3, x) * gs a b c d (0, j) (3, x) = fold d c (j - i) := by
      simp only [gs_1_3, gs_0_3]
      exact sum_neg_sum c d i j
    rw [if_neg (by intro h; exact absurd (congrArg Prod.fst h) (by decide : (1 : Fin 4) ≠ 0))]
    rw [Fin.sum_univ_four, h0, h1, h2, h3, fold_comm b a (i + j), fold_comm d c (j - i)]
    ring
  · -- (1, 1)
    change (∑ r : Fin 4, ∑ x, gs a b c d (1, i) (r, x) * gs a b c d (1, j) (r, x)) =
        if (1, i) = (1, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (1, i) (0, x) * gs a b c d (1, j) (0, x) = corr b b (j - i) := by
      simp only [gs_1_0]
      simp_rw [neg_mul_neg]
      exact sum_sum_sum b b i j
    have h1 : ∑ x, gs a b c d (1, i) (1, x) * gs a b c d (1, j) (1, x) = corr a a (j - i) := by
      simp only [gs_1_1]
      exact sum_diff_diff a a i j
    have h2 : ∑ x, gs a b c d (1, i) (2, x) * gs a b c d (1, j) (2, x) = corr d d (j - i) := by
      simp only [gs_1_2]
      simp_rw [neg_mul_neg]
      exact sum_neg_neg d d i j
    have h3 : ∑ x, gs a b c d (1, i) (3, x) * gs a b c d (1, j) (3, x) = corr c c (j - i) := by
      simp only [gs_1_3]
      exact sum_neg_neg c c i j
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    have hord :
        corr b b (j - i) + corr a a (j - i) + corr d d (j - i) + corr c c (j - i) =
          ((corr a a (j - i) + corr b b (j - i)) + corr c c (j - i)) + corr d d (j - i) := by
      ring
    rw [hord, pack a b c d (j - i), hcorrN (j - i)]
    have hiff : j - i = 0 ↔ ((1 : Fin 4), i) = (1, j) := by
      constructor
      · intro hz
        exact Prod.ext rfl (sub_eq_zero.mp hz).symm
      · intro heq
        rw [(Prod.mk.inj heq).2, sub_self]
    split_ifs with hc hd hd
    · rfl
    · exact absurd (hiff.mp hc) hd
    · exact absurd (hiff.mpr hd) hc
    · rfl
  · -- (1, 2)
    change (∑ r : Fin 4, ∑ x, gs a b c d (1, i) (r, x) * gs a b c d (2, j) (r, x)) =
        if (1, i) = (2, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (1, i) (0, x) * gs a b c d (2, j) (0, x) = corr b c (j - i) := by
      simp only [gs_1_0, gs_2_0]
      simp_rw [neg_mul_neg]
      exact sum_sum_sum b c i j
    have h1 : ∑ x, gs a b c d (1, i) (1, x) * gs a b c d (2, j) (1, x) = corr a d (-(i + j)) := by
      simp only [gs_1_1, gs_2_1]
      exact sum_diff_neg a d i j
    have h2 : ∑ x, gs a b c d (1, i) (2, x) * gs a b c d (2, j) (2, x) = -corr a d (-(i + j)) := by
      simp only [gs_1_2, gs_2_2]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, sum_neg_diff d a i j]
    have h3 : ∑ x, gs a b c d (1, i) (3, x) * gs a b c d (2, j) (3, x) = -corr b c (j - i) := by
      simp only [gs_1_3, gs_2_3]
      simp_rw [mul_neg]
      rw [Finset.sum_neg_distrib, sum_neg_neg c b i j]
    rw [if_neg (by intro h; exact absurd (congrArg Prod.fst h) (by decide : (1 : Fin 4) ≠ 2))]
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    ring
  · -- (1, 3)
    change (∑ r : Fin 4, ∑ x, gs a b c d (1, i) (r, x) * gs a b c d (3, j) (r, x)) =
        if (1, i) = (3, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (1, i) (0, x) * gs a b c d (3, j) (0, x) = corr b d (j - i) := by
      simp only [gs_1_0, gs_3_0]
      simp_rw [neg_mul_neg]
      exact sum_sum_sum b d i j
    have h1 : ∑ x, gs a b c d (1, i) (1, x) * gs a b c d (3, j) (1, x) = -corr a c (-(i + j)) := by
      simp only [gs_1_1, gs_3_1]
      simp_rw [mul_neg]
      rw [Finset.sum_neg_distrib, sum_diff_neg a c i j]
    have h2 : ∑ x, gs a b c d (1, i) (2, x) * gs a b c d (3, j) (2, x) = -corr b d (j - i) := by
      simp only [gs_1_2, gs_3_2]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, sum_neg_neg d b i j]
    have h3 : ∑ x, gs a b c d (1, i) (3, x) * gs a b c d (3, j) (3, x) = corr a c (-(i + j)) := by
      simp only [gs_1_3, gs_3_3]
      exact sum_neg_diff c a i j
    rw [if_neg (by intro h; exact absurd (congrArg Prod.fst h) (by decide : (1 : Fin 4) ≠ 3))]
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    ring
  · -- (2, 0)
    change (∑ r : Fin 4, ∑ x, gs a b c d (2, i) (r, x) * gs a b c d (0, j) (r, x)) =
        if (2, i) = (0, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (2, i) (0, x) * gs a b c d (0, j) (0, x) = -fold c a (i + j) := by
      simp only [gs_2_0, gs_0_0]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, sum_sum_diff c a i j]
    have h1 : ∑ x, gs a b c d (2, i) (1, x) * gs a b c d (0, j) (1, x) = fold b d (j - i) := by
      simp only [gs_2_1, gs_0_1]
      exact sum_neg_sum d b i j
    have h2 : ∑ x, gs a b c d (2, i) (2, x) * gs a b c d (0, j) (2, x) = fold a c (i + j) := by
      simp only [gs_2_2, gs_0_2]
      exact sum_diff_sum a c i j
    have h3 : ∑ x, gs a b c d (2, i) (3, x) * gs a b c d (0, j) (3, x) = -fold d b (j - i) := by
      simp only [gs_2_3, gs_0_3]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, sum_neg_sum b d i j]
    rw [if_neg (by intro h; exact absurd (congrArg Prod.fst h) (by decide : (2 : Fin 4) ≠ 0))]
    rw [Fin.sum_univ_four, h0, h1, h2, h3, fold_comm c a (i + j), fold_comm d b (j - i)]
    ring
  · -- (2, 1)
    change (∑ r : Fin 4, ∑ x, gs a b c d (2, i) (r, x) * gs a b c d (1, j) (r, x)) =
        if (2, i) = (1, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (2, i) (0, x) * gs a b c d (1, j) (0, x) = corr c b (j - i) := by
      simp only [gs_2_0, gs_1_0]
      simp_rw [neg_mul_neg]
      exact sum_sum_sum c b i j
    have h1 : ∑ x, gs a b c d (2, i) (1, x) * gs a b c d (1, j) (1, x) = corr a d (-(i + j)) := by
      simp only [gs_2_1, gs_1_1]
      exact sum_neg_diff d a i j
    have h2 : ∑ x, gs a b c d (2, i) (2, x) * gs a b c d (1, j) (2, x) = -corr a d (-(i + j)) := by
      simp only [gs_2_2, gs_1_2]
      simp_rw [mul_neg]
      rw [Finset.sum_neg_distrib, sum_diff_neg a d i j]
    have h3 : ∑ x, gs a b c d (2, i) (3, x) * gs a b c d (1, j) (3, x) = -corr c b (j - i) := by
      simp only [gs_2_3, gs_1_3]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, sum_neg_neg b c i j]
    rw [if_neg (by intro h; exact absurd (congrArg Prod.fst h) (by decide : (2 : Fin 4) ≠ 1))]
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    ring
  · -- (2, 2)
    change (∑ r : Fin 4, ∑ x, gs a b c d (2, i) (r, x) * gs a b c d (2, j) (r, x)) =
        if (2, i) = (2, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (2, i) (0, x) * gs a b c d (2, j) (0, x) = corr c c (j - i) := by
      simp only [gs_2_0]
      simp_rw [neg_mul_neg]
      exact sum_sum_sum c c i j
    have h1 : ∑ x, gs a b c d (2, i) (1, x) * gs a b c d (2, j) (1, x) = corr d d (j - i) := by
      simp only [gs_2_1]
      exact sum_neg_neg d d i j
    have h2 : ∑ x, gs a b c d (2, i) (2, x) * gs a b c d (2, j) (2, x) = corr a a (j - i) := by
      simp only [gs_2_2]
      exact sum_diff_diff a a i j
    have h3 : ∑ x, gs a b c d (2, i) (3, x) * gs a b c d (2, j) (3, x) = corr b b (j - i) := by
      simp only [gs_2_3]
      simp_rw [neg_mul_neg]
      exact sum_neg_neg b b i j
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    have hord :
        corr c c (j - i) + corr d d (j - i) + corr a a (j - i) + corr b b (j - i) =
          ((corr a a (j - i) + corr b b (j - i)) + corr c c (j - i)) + corr d d (j - i) := by
      ring
    rw [hord, pack a b c d (j - i), hcorrN (j - i)]
    have hiff : j - i = 0 ↔ ((2 : Fin 4), i) = (2, j) := by
      constructor
      · intro hz
        exact Prod.ext rfl (sub_eq_zero.mp hz).symm
      · intro heq
        rw [(Prod.mk.inj heq).2, sub_self]
    split_ifs with hc hd hd
    · rfl
    · exact absurd (hiff.mp hc) hd
    · exact absurd (hiff.mpr hd) hc
    · rfl
  · -- (2, 3)
    change (∑ r : Fin 4, ∑ x, gs a b c d (2, i) (r, x) * gs a b c d (3, j) (r, x)) =
        if (2, i) = (3, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (2, i) (0, x) * gs a b c d (3, j) (0, x) = corr c d (j - i) := by
      simp only [gs_2_0, gs_3_0]
      simp_rw [neg_mul_neg]
      exact sum_sum_sum c d i j
    have h1 : ∑ x, gs a b c d (2, i) (1, x) * gs a b c d (3, j) (1, x) = -corr c d (j - i) := by
      simp only [gs_2_1, gs_3_1]
      simp_rw [mul_neg]
      rw [Finset.sum_neg_distrib, sum_neg_neg d c i j]
    have h2 : ∑ x, gs a b c d (2, i) (2, x) * gs a b c d (3, j) (2, x) = corr a b (-(i + j)) := by
      simp only [gs_2_2, gs_3_2]
      exact sum_diff_neg a b i j
    have h3 : ∑ x, gs a b c d (2, i) (3, x) * gs a b c d (3, j) (3, x) = -corr a b (-(i + j)) := by
      simp only [gs_2_3, gs_3_3]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, sum_neg_diff b a i j]
    rw [if_neg (by intro h; exact absurd (congrArg Prod.fst h) (by decide : (2 : Fin 4) ≠ 3))]
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    ring
  · -- (3, 0)
    change (∑ r : Fin 4, ∑ x, gs a b c d (3, i) (r, x) * gs a b c d (0, j) (r, x)) =
        if (3, i) = (0, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (3, i) (0, x) * gs a b c d (0, j) (0, x) = -fold d a (i + j) := by
      simp only [gs_3_0, gs_0_0]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, sum_sum_diff d a i j]
    have h1 : ∑ x, gs a b c d (3, i) (1, x) * gs a b c d (0, j) (1, x) = -fold b c (j - i) := by
      simp only [gs_3_1, gs_0_1]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, sum_neg_sum c b i j]
    have h2 : ∑ x, gs a b c d (3, i) (2, x) * gs a b c d (0, j) (2, x) = fold c b (j - i) := by
      simp only [gs_3_2, gs_0_2]
      exact sum_neg_sum b c i j
    have h3 : ∑ x, gs a b c d (3, i) (3, x) * gs a b c d (0, j) (3, x) = fold a d (i + j) := by
      simp only [gs_3_3, gs_0_3]
      exact sum_diff_sum a d i j
    rw [if_neg (by intro h; exact absurd (congrArg Prod.fst h) (by decide : (3 : Fin 4) ≠ 0))]
    rw [Fin.sum_univ_four, h0, h1, h2, h3, fold_comm d a (i + j), fold_comm c b (j - i)]
    ring
  · -- (3, 1)
    change (∑ r : Fin 4, ∑ x, gs a b c d (3, i) (r, x) * gs a b c d (1, j) (r, x)) =
        if (3, i) = (1, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (3, i) (0, x) * gs a b c d (1, j) (0, x) = corr d b (j - i) := by
      simp only [gs_3_0, gs_1_0]
      simp_rw [neg_mul_neg]
      exact sum_sum_sum d b i j
    have h1 : ∑ x, gs a b c d (3, i) (1, x) * gs a b c d (1, j) (1, x) = -corr a c (-(i + j)) := by
      simp only [gs_3_1, gs_1_1]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, sum_neg_diff c a i j]
    have h2 : ∑ x, gs a b c d (3, i) (2, x) * gs a b c d (1, j) (2, x) = -corr d b (j - i) := by
      simp only [gs_3_2, gs_1_2]
      simp_rw [mul_neg]
      rw [Finset.sum_neg_distrib, sum_neg_neg b d i j]
    have h3 : ∑ x, gs a b c d (3, i) (3, x) * gs a b c d (1, j) (3, x) = corr a c (-(i + j)) := by
      simp only [gs_3_3, gs_1_3]
      exact sum_diff_neg a c i j
    rw [if_neg (by intro h; exact absurd (congrArg Prod.fst h) (by decide : (3 : Fin 4) ≠ 1))]
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    ring
  · -- (3, 2)
    change (∑ r : Fin 4, ∑ x, gs a b c d (3, i) (r, x) * gs a b c d (2, j) (r, x)) =
        if (3, i) = (2, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (3, i) (0, x) * gs a b c d (2, j) (0, x) = corr d c (j - i) := by
      simp only [gs_3_0, gs_2_0]
      simp_rw [neg_mul_neg]
      exact sum_sum_sum d c i j
    have h1 : ∑ x, gs a b c d (3, i) (1, x) * gs a b c d (2, j) (1, x) = -corr d c (j - i) := by
      simp only [gs_3_1, gs_2_1]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, sum_neg_neg c d i j]
    have h2 : ∑ x, gs a b c d (3, i) (2, x) * gs a b c d (2, j) (2, x) = corr a b (-(i + j)) := by
      simp only [gs_3_2, gs_2_2]
      exact sum_neg_diff b a i j
    have h3 : ∑ x, gs a b c d (3, i) (3, x) * gs a b c d (2, j) (3, x) = -corr a b (-(i + j)) := by
      simp only [gs_3_3, gs_2_3]
      simp_rw [mul_neg]
      rw [Finset.sum_neg_distrib, sum_diff_neg a b i j]
    rw [if_neg (by intro h; exact absurd (congrArg Prod.fst h) (by decide : (3 : Fin 4) ≠ 2))]
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    ring
  · -- (3, 3)
    change (∑ r : Fin 4, ∑ x, gs a b c d (3, i) (r, x) * gs a b c d (3, j) (r, x)) =
        if (3, i) = (3, j) then ((4 * k : ℕ) : ℝ) else 0
    have h0 : ∑ x, gs a b c d (3, i) (0, x) * gs a b c d (3, j) (0, x) = corr d d (j - i) := by
      simp only [gs_3_0]
      simp_rw [neg_mul_neg]
      exact sum_sum_sum d d i j
    have h1 : ∑ x, gs a b c d (3, i) (1, x) * gs a b c d (3, j) (1, x) = corr c c (j - i) := by
      simp only [gs_3_1]
      simp_rw [neg_mul_neg]
      exact sum_neg_neg c c i j
    have h2 : ∑ x, gs a b c d (3, i) (2, x) * gs a b c d (3, j) (2, x) = corr b b (j - i) := by
      simp only [gs_3_2]
      exact sum_neg_neg b b i j
    have h3 : ∑ x, gs a b c d (3, i) (3, x) * gs a b c d (3, j) (3, x) = corr a a (j - i) := by
      simp only [gs_3_3]
      exact sum_diff_diff a a i j
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    have hord :
        corr d d (j - i) + corr c c (j - i) + corr b b (j - i) + corr a a (j - i) =
          ((corr a a (j - i) + corr b b (j - i)) + corr c c (j - i)) + corr d d (j - i) := by
      ring
    rw [hord, pack a b c d (j - i), hcorrN (j - i)]
    have hiff : j - i = 0 ↔ ((3 : Fin 4), i) = (3, j) := by
      constructor
      · intro hz
        exact Prod.ext rfl (sub_eq_zero.mp hz).symm
      · intro heq
        rw [(Prod.mk.inj heq).2, sub_self]
    split_ifs with hc hd hd
    · rfl
    · exact absurd (hiff.mp hc) hd
    · exact absurd (hiff.mpr hd) hc
    · rfl

lemma gram_apply (G : Matrix (Fin 4 × ZMod k) (Fin 4 × ZMod k) ℝ) (p q : Fin 4) (i j : ZMod k) :
    (G * G.transpose) (p, i) (q, j) =
      ∑ r : Fin 4, ∑ x : ZMod k, G (p, i) (r, x) * G (q, j) (r, x) := by
  rw [Matrix.mul_apply, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.transpose_apply]

lemma gram_eq
    (hcorr : ∀ t : ZMod k,
      (∑ x : ZMod k, (a x * a (x + t) + b x * b (x + t) + c x * c (x + t) + d x * d (x + t))) =
        if t = 0 then (4 * k : ℝ) else 0) :
    gs a b c d * (gs a b c d).transpose = (4 * k : ℕ) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  rw [← Matrix.diagonal_natCast, Matrix.diagonal_apply, gram_apply]
  exact gram_entry a b c d hcorr p q i j

def finZModEquiv (k : ℕ) [NeZero k] : Fin 4 × ZMod k ≃ Fin (4 * k) :=
  (Equiv.prodCongr (Equiv.refl (Fin 4)) (ZMod.finEquiv k).symm).trans finProdFinEquiv

end GoethalsSeidel

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1.H1 := by
  intro k _inst hex
  rcases hex with ⟨a, b, c, d, hpm, hcorr⟩
  let G : Matrix (Fin 4 × ZMod k) (Fin 4 × ZMod k) ℝ := GoethalsSeidel.gs a b c d
  have hG : G * G.transpose = (4 * k : ℕ) := GoethalsSeidel.gram_eq a b c d hcorr
  let e : Fin (4 * k) ≃ Fin 4 × ZMod k := (GoethalsSeidel.finZModEquiv k).symm
  refine ⟨(G.submatrix e e).transpose, ?_, ?_⟩
  · intro u v
    rw [Matrix.transpose_apply, Matrix.submatrix_apply]
    exact GoethalsSeidel.gs_pm a b c d hpm (e v).1 (e u).1 (e v).2 (e u).2
  · rw [Matrix.transpose_transpose, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hG]
    rw [← Matrix.diagonal_natCast (n := Fin 4 × ZMod k), Matrix.submatrix_diagonal_equiv]
    have hfun : ((fun _ : Fin 4 × ZMod k => ((4 * k : ℕ) : ℝ)) ∘ e) =
        fun _ => ((4 * k : ℕ) : ℝ) := by
      funext _
      rfl
    rw [hfun, Matrix.diagonal_natCast]
