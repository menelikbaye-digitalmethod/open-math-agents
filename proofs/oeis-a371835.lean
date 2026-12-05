import OMAStatements.S_oeis_a371835
import Mathlib

-- Credit: @jsnider3

namespace OMAproof

open Finset

def diff (g : ℤ → ℤ) (t : ℤ) := g t - g (t - 1)

def ends (k : ℕ) (g : ℤ → ℤ) (t : ℤ) :=
  g t + g (t - 1) - 2 * g (t - k - 1)

def slice (box : Finset ℤ) (k : ℕ) (f : ℤ → ℤ) (t : ℤ) :=
  ∑ i ∈ box, if (i.natAbs : ℤ) ≤ k then f (t - (i.natAbs : ℤ)) else 0

lemma full (k : ℕ) (g : ℤ → ℤ) (t : ℤ) :
    ∑ i ∈ Icc (-(k : ℤ)) k, diff g (t - |i|) = ends k g t := by
  induction k with
  | zero => simp [diff, ends]; ring
  | succ k ih =>
    have h : Icc (-((k+1 : ℕ) : ℤ)) ((k+1 : ℕ) : ℤ) =
        insert (-((k : ℤ)+1)) (insert ((k : ℤ)+1) (Icc (-(k : ℤ)) k)) := by
      ext x
      simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    rw [h, sum_insert, sum_insert, ih]
    · rw [abs_neg]
      simp [abs_of_nonneg (show 0 ≤ (k : ℤ)+1 by omega), diff, ends]
      ring_nf
    · simp
    · simp only [mem_insert, mem_Icc]; omega

lemma slice_diff (n k : ℕ) (hk : k ≤ n) (g : ℤ → ℤ) :
    slice (Icc (-(n : ℤ)) n) k (diff g) = ends k g := by
  funext t
  rw [← full]
  unfold slice
  simp only [Int.natCast_natAbs]
  rw [← sum_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_Icc, abs_le]
  omega

lemma ends_diff (k : ℕ) (g : ℤ → ℤ) : ends k (diff g) = diff (ends k g) := by
  funext t
  simp only [ends, diff]
  rw [show t - 1 - k - 1 = t - k - 1 - 1 by ring]
  ring

def base (t : ℤ) : ℤ := if 0 ≤ t then 6 else 0
def lin (t : ℤ) : ℤ := if 0 ≤ t then 6*(t+1) else 0
def quad (t : ℤ) : ℤ := if 0 ≤ t then 3*(t+1)*(t+2) else 0
def cubic (t : ℤ) : ℤ := if 0 ≤ t then (t+1)*(t+2)*(t+3) else 0

lemma dlin : diff lin = base := by
  funext t
  simp only [diff, lin, base]
  split_ifs <;> omega
lemma dquad : diff quad = lin := by
  funext t
  simp only [diff, quad, lin]
  by_cases hz : t = 0
  · subst t; decide
  · split_ifs <;> first | omega | ring
lemma dcubic : diff cubic = quad := by
  funext t
  simp only [diff, cubic, quad]
  by_cases hz : t = 0
  · subst t; decide
  · split_ifs <;> first | omega | ring

lemma count (n k : ℕ) :
    6 * (OMA.S_oeis_a371835.T n k : ℤ) =
    slice (Icc (-(n : ℤ)) n) k (slice (Icc (-(n : ℤ)) n) k (slice (Icc (-(n : ℤ)) n) k base)) n := by
  unfold OMA.S_oeis_a371835.T
  rw [← Finset.sum_boole]
  simp only [slice, Int.natCast_natAbs, Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h₁ : |x| ≤ k
  · simp only [h₁, if_true]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases h₂ : |y| ≤ k
    · simp only [h₂, if_true]
      apply Finset.sum_congr rfl
      intro z hz
      simp only [max_le_iff, h₁, h₂, true_and, base]
      split_ifs <;> omega
    · simp [h₂]
  · simp [h₁]

lemma formula (n k : ℕ) (h : k ≤ n) :
    6 * (OMA.S_oeis_a371835.T n k : ℤ) =
    ends k (ends k (ends k cubic)) n := by
  rw [count, ← dlin, slice_diff n k h, ← dquad, ends_diff, slice_diff n k h,
    ← dcubic, ends_diff, ends_diff, slice_diff n k h]

lemma cubic_poly (t : ℤ) (h : -3 ≤ t) : cubic t = (t+1)*(t+2)*(t+3) := by
  unfold cubic
  split_ifs with ht
  · rfl
  · interval_cases t <;> decide

lemma cubic_zero (t : ℤ) (h : t < 0) : cubic t = 0 := if_neg (by omega)

end OMAproof

open OMAproof in
theorem OMA.solution : type_of% @OMA.S_oeis_a371835.main := by
  constructor <;> intro n k h₁ h₂
  · have ha : (n : ℤ) - 2 ≤ 3 * k := by exact_mod_cast (show (n : ℚ) - 2 ≤ 3 * k by linarith)
    have hb : 2 * (k : ℤ) ≤ n := by exact_mod_cast (show 2 * (k : ℚ) ≤ n by linarith)
    have h := formula n k (by omega)
    simp only [ends] at h
    simp (disch := omega) only [cubic_zero, cubic_poly] at h
    linarith only [h]
  · have ha : (n : ℤ) - 1 ≤ 2 * k := by exact_mod_cast (show (n : ℚ) - 1 ≤ 2 * k by linarith)
    have h := formula n k h₂
    simp only [ends] at h
    simp (disch := omega) only [cubic_zero, cubic_poly] at h
    linarith only [h]
