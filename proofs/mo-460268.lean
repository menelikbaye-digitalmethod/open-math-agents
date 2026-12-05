import OMAStatements.S_mo_460268
import Mathlib

open SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_460268.main := by
  intro k G V _ _ _ _ ρ g φ D
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [commutatorElement_def, ← map_inv (inr (φ := φ)), ← inl_aut, ← map_inv (inl (φ := φ)),
      ← map_mul]
    congr 1
    change Multiplicative.ofAdd (ρ g v) * (Multiplicative.ofAdd v)⁻¹ = _
    rw [← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]
  · have h : (Set.range fun v : V => ρ g v - v) = (D.range : Set V) := by
      ext x; simp [D]
    rw [h, Submodule.span_eq]
  · intro v
    rw [Submodule.Quotient.eq]
    exact ⟨v, by simp [D]⟩
