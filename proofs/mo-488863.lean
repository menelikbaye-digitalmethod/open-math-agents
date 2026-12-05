import OMAStatements.S_mo_488863
import Mathlib
open OMA.S_mo_488863
theorem OMA.solution : type_of% @OMA.S_mo_488863.main := by
  intro G V A _ _ _ _ _ _ D w r skew _ closed sym ι b B hb
  let F := classes D w r
  have hz (x : G) : F x = 0 ↔ ∃ f : A, ∀ z, w (r x) z = -D z f := by
    change (LinearMap.range (differential D)).mkQ (w (r x)) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨f,h⟩
      exact ⟨-f, fun z => by simpa [differential] using (DFunLike.congr_fun h z).symm⟩
    · rintro ⟨f,h⟩
      exact ⟨-f, by ext z; simpa [differential] using (h z).symm⟩
  have inc : derived G ≤ LinearMap.ker F := by
    change (⁅(⊤ : LieIdeal ℝ G), ⊤⁆ : LieIdeal ℝ G).toSubmodule ≤ _
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    apply (hz _).2
    refine ⟨w (r x) (r y), fun z => ?_⟩
    rw [LieHom.map_lie]
    have h := closed (r x) (r y) z
    rw [sym x, sym y, skew (r y) ⁅r x,z⁆, skew (r x) ⁅r y,z⁆, ← lie_skew (r x) (r y), map_neg, LinearMap.neg_apply] at h
    apply eq_neg_of_add_eq_zero_left
    convert h using 1 <;> abel
    grind
  let T := (derived G).liftQ F inc
  have he : (fun i => classes D w r (b i)) = T ∘ B := by funext i; rw [Function.comp_apply, hb]; rfl
  rw [he]
  constructor
  · intro h
    apply (T.linearIndependent_iff _).2 B.linearIndependent
    apply LinearMap.ker_eq_bot'.2
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x => intro hx; rw [Submodule.Quotient.mk_eq_zero]; exact (h x).2 ((hz x).1 hx)
  · intro hi x
    rw [← hz]
    refine ⟨fun hx => inc hx, fun hx => ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero]
    let q := (derived G).mkQ x
    change q = 0
    apply B.repr.injective
    rw [map_zero]
    apply hi
    rw [map_zero]
    calc
      Finsupp.linearCombination ℝ (T ∘ B) (B.repr q) = T (Finsupp.linearCombination ℝ B (B.repr q)) := by simp [Finsupp.linearCombination_apply, Finsupp.sum]
      _ = 0 := by rw [B.linearCombination_repr]; exact hx
