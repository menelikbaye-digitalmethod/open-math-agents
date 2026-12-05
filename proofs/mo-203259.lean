import OMAStatements.S_mo_203259
import Mathlib

open OMA.S_mo_203259

theorem OMA.solution : type_of% @OMA.S_mo_203259.main := by
  classical
  intro N A _ _ K
  constructor
  · intro h
    let T := fun (s : SimpleGraph N × (N → A)) (g : SimpleGraph N) => ∑ a : N → A, K s (g,a)
    have ht : ∀ s, ProbRow (T s) := by
      intro s
      refine ⟨fun g => Finset.sum_nonneg (fun a _ => (h s).1 (g,a)), ?_⟩
      simpa only [T, ← Fintype.sum_prod_type] using (h s).2
    let L := fun (s : SimpleGraph N × (N → A)) (g : SimpleGraph N) (a : N → A) =>
      if T s g = 0 then (if a = s.2 then (1 : ℝ) else 0) else K s (g,a) / T s g
    refine ⟨T, L, ht, ?_, ?_⟩
    · intro s g
      by_cases e : T s g = 0
      · constructor
        · intro a
          simp [L,e]; split <;> norm_num
        · simp [L,e]
      · constructor
        · intro a
          simpa [L,e] using div_nonneg ((h s).1 (g,a)) ((ht s).1 g)
        · simpa only [L, if_neg e, ← Finset.sum_div] using div_self e
    · intro s g a
      by_cases e : T s g = 0
      · rw [e, zero_mul]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => (h s).1 (g,b))).mp e a (Finset.mem_univ a)
      · simp [L,e,mul_div_cancel₀ _ e]
  · rintro ⟨T,L,ht,hl,h⟩ s
    constructor
    · rintro ⟨g,a⟩
      rw [h]; exact mul_nonneg ((ht s).1 g) ((hl s g).1 a)
    · rw [Fintype.sum_prod_type]
      simp_rw [h, ← Finset.mul_sum, (hl s _).2, mul_one]
      exact (ht s).2
