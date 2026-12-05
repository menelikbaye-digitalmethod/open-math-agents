import OMAStatements.S_mo_275129
import Mathlib

namespace OMA.S_mo_275129

private lemma weights (s : Finset ℝ) (f : ℝ → ℝ) : ∃ w : ℝ → ℝ, ∀ t ∈ s,
    (∑ x ∈ s, if x ≤ t then w x else 0) = f t := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨w,hw⟩ := ih
    have hn : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    let v := fun x => if x = a then f a - ∑ z ∈ s, w z else w x
    have hv : ∀ x ∈ s, v x = w x := fun x hx => if_neg (ha x hx).ne
    refine ⟨v, ?_⟩
    intro t ht
    rw [Finset.sum_insert hn]
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp only [le_refl, if_true]
      have hh : (∑ x ∈ s, if x ≤ t then v x else 0) = ∑ x ∈ s, w x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [if_pos (ha x hx).le,hv x hx]
      rw [hh]
      simp [v]
    · rw [if_neg (not_le.mpr (ha t ht)),zero_add,← hw t ht]
      exact Finset.sum_congr rfl fun x hx => by rw [hv x hx]

private lemma intervalWeights (s : Finset ℝ) (f : ℝ →ₗ[ℚ] ℝ) : ∃ w : ℝ → ℝ,
    ∀ l ∈ s, ∀ r ∈ s, l ≤ r → f (r-l) = ∑ x ∈ s, if l < x ∧ x ≤ r then w x else 0 := by
  obtain ⟨w,h⟩ := weights s f
  refine ⟨w, ?_⟩
  intro l hl r hr hle
  rw [map_sub, ← h r hr, ← h l hl, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp_all <;> linarith

private lemma grid (D : Finset Rect) (X Y : Finset ℝ) (w v : ℝ → ℝ) :
    (∑ c ∈ D, (∑ x ∈ X, if c.l < x ∧ x ≤ c.r then w x else 0) *
      (∑ y ∈ Y, if c.b < y ∧ y ≤ c.t then v y else 0)) =
    ∑ x ∈ X, ∑ y ∈ Y, (cover D x y : ℝ) * (w x * v y) := by
  classical
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  calc
    _ = ∑ c ∈ D, if c.contains x y then w x * v y else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      unfold Rect.contains
      split_ifs <;> simp_all
    _ = _ := by rw [← Finset.sum_filter]; simp [cover]

private lemma invariant (R S : Finset Rect) (h : ∀ x y, cover R x y = cover S x y)
    (f g : ℝ →ₗ[ℚ] ℝ) :
    (∑ c ∈ R, f (c.r-c.l) * g (c.t-c.b)) = ∑ c ∈ S, f (c.r-c.l) * g (c.t-c.b) := by
  classical
  let D := R ∪ S
  let X := D.image Rect.l ∪ D.image Rect.r
  let Y := D.image Rect.b ∪ D.image Rect.t
  obtain ⟨w,hw⟩ := intervalWeights X f
  obtain ⟨v,hv⟩ := intervalWeights Y g
  have key (T : Finset Rect) (ht : T ⊆ D) :
      (∑ c ∈ T, f (c.r-c.l) * g (c.t-c.b)) = ∑ x ∈ X, ∑ y ∈ Y, (cover T x y : ℝ) * (w x * v y) := by
    rw [← grid]
    apply Finset.sum_congr rfl
    intro c hc
    have hd := ht hc
    rw [hw c.l (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)) c.r (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)) c.lr.le,
        hv c.b (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)) c.t (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)) c.bt.le]
  rw [key R Finset.subset_union_left, key S Finset.subset_union_right]
  simp_rw [h]

end OMA.S_mo_275129

open OMA.S_mo_275129 in
theorem OMA.solution : type_of% @OMA.S_mo_275129.main := by
  intro R S h hs a b
  rw [Finset.sum_sub_distrib, invariant R S h a b, invariant R S h b a, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro c hc
  rw [hs c hc]
  ring
