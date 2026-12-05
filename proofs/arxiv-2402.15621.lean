import OMAStatements.S_arxiv_2402_15621
import Mathlib

/-!
# arxiv-2402.15621: difference of adjacent rows of a contracted Steiner distance tensor

Only the cut `e` separates `u` from `w`, so the two cut distances differ exactly in the term of `e`.
That term is `0` or `1` according to whether the whole tuple lies on the side of `v`, and exactly
one of `u`, `w` lies on that side. Summing over the tuples turns the indicator of the side of `v`
into the `k`-th power of the sum of the weights on that side.
-/

namespace Steiner

open OMA.S_arxiv_2402_15621

theorem cut_diff {E V K : Type} [Fintype E] [CommRing K] {k : ℕ} (c : E → V → Bool) (e : E)
    (u w v : V) (hdiff : c e u ≠ c e w) (heq : ∀ f : E, f ≠ e → c f u = c f w)
    (z : Fin k → V) :
    (cutDistance c u v z : K) - cutDistance c w v z =
      (if c e u = c e v then -1 else 1) *
        (∏ i, if c e (z i) = c e v then (1 : K) else 0) := by
  classical
  have hprod : (∏ i : Fin k, if c e (z i) = c e v then (1 : K) else 0) =
      if (∀ i, c e (z i) = c e v) then 1 else 0 := by
    rw [Finset.prod_ite_zero]
    simp
  rw [hprod]
  unfold cutDistance
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
  · by_cases hall : ∀ i, c e (z i) = c e v
    · by_cases hu : c e u = c e v
      · have hw : ¬ c e w = c e v := fun h => hdiff (hu.trans h.symm)
        simp [hall, hu, hw]
      · have hw : c e w = c e v := by
          cases h1 : c e u <;> cases h2 : c e w <;> cases h3 : c e v <;> simp_all
        simp [hall, hu, hw]
    · simp [hall]
  · intro f _ hf
    rw [heq f hf, sub_self]
  · intro h
    exact absurd (Finset.mem_univ e) h

end Steiner

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15621.main := by
  intro E V K _ _ _ k c x e u w hdiff heq v
  unfold OMA.S_arxiv_2402_15621.contracted
  rw [← Finset.sum_sub_distrib]
  have h : ∀ z : Fin k → V,
      OMA.S_arxiv_2402_15621.cutDistance c u v z * ∏ i, x (z i) -
        OMA.S_arxiv_2402_15621.cutDistance c w v z * ∏ i, x (z i) =
      (if c e u = c e v then -1 else 1) *
        ∏ i, (if c e (z i) = c e v then x (z i) else 0) := by
    intro z
    rw [← sub_mul, Steiner.cut_diff c e u w v hdiff heq z, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : c e (z i) = c e v
    · rw [if_pos hi, if_pos hi, one_mul]
    · rw [if_neg hi, if_neg hi, zero_mul]
  rw [Finset.sum_congr rfl (fun z _ => h z), ← Finset.mul_sum, Fintype.sum_pow]
