import OMAReductions.R_oeis_a018888_R1
import Mathlib

namespace A018888H1
open scoped Pointwise
open Finset

def cubesL : List ℕ := [0, 1, 8, 27, 64, 125, 216, 343]

def stepM (R : ℕ) : ℕ := cubesL.foldr (fun c acc => acc ||| (R <<< c)) 0

def mask : ℕ → ℕ
  | 0 => 1
  | k + 1 => stepM (mask k)

lemma foldr_bit (R n : ℕ) (L : List ℕ) :
    (L.foldr (fun c acc => acc ||| (R <<< c)) 0).testBit n = true ↔
      ∃ c ∈ L, c ≤ n ∧ R.testBit (n - c) = true := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (⟨d, hd, h⟩ | ⟨h1, h2⟩)
      · exact ⟨d, Or.inr hd, h⟩
      · exact ⟨c, Or.inl rfl, h1, h2⟩
    · rintro ⟨d, (rfl | hd), h⟩
      · exact Or.inr h
      · exact Or.inl ⟨d, hd, h⟩

lemma mem_cubes (c : ℕ) : c ∈ (Finset.range 8).image (fun i : ℕ => i^3) ↔ c ∈ cubesL := by
  simp only [Finset.mem_image, Finset.mem_range, cubesL, List.mem_cons, List.mem_nil_iff,
    or_false]
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩,
      ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩]

lemma mem_mask (k n : ℕ) :
    n ∈ k • ((Finset.range 8).image (fun i : ℕ => i^3)) ↔ (mask k).testBit n = true := by
  induction k generalizing n with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero, mask, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ k ih =>
    rw [succ_nsmul, Finset.mem_add, mask, stepM, foldr_bit]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨y, (mem_cubes y).mp hy, by omega, ?_⟩
      rw [show x + y - y = x by omega]; exact (ih x).mp hx
    · rintro ⟨c, hc, hle, h⟩
      exact ⟨n - c, (ih _).mpr h, c, (mem_cubes c).mpr hc, by omega⟩

lemma table : ∀ n < 455, ((mask 7).testBit n = false ↔
    n ∈ ({15, 22, 23, 50, 114, 167, 175, 186, 212, 231, 238, 239, 303, 364, 420, 428, 454} :
      Finset ℕ)) := by
  decide +kernel

end A018888H1

open scoped Pointwise in
theorem OMA.solution : OMA.R_oeis_a018888_R1.H1 := by
  unfold OMA.R_oeis_a018888_R1.H1
  ext n
  rw [Finset.mem_sdiff, Finset.mem_range, A018888H1.mem_mask]
  by_cases hn : n < 455
  · rw [← A018888H1.table n hn]
    simp [hn]
  · simp only [hn, false_and, false_iff]
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
