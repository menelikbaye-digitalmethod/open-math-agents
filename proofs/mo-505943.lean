import OMAStatements.S_mo_505943
import Mathlib
open OMA.S_mo_505943 Set Filter Topology Bornology
theorem OMA.solution : type_of% @OMA.S_mo_505943.main := by
  intro K _ E _ _ _ _ _ _ _ _ _ _ D _ hd _ hu hc F _ _ _ f hf
  have hr : Continuous (f.comp D.subtype) := by
    apply hu
    intro B _ _ _ g
    exact hf B (D.subtypeL.comp g)
  let r : D →L[K] F := ⟨_, hr⟩
  have hi : IsUniformInducing D.subtypeL := ⟨rfl⟩
  letI : IsUniformAddGroup D := hi.isUniformAddGroup D.subtype.toAddMonoidHom
  have hd' : DenseRange D.subtypeL := by change Dense (Set.range ((↑) : D → E)); simpa using hd
  let t := r.extend D.subtypeL
  have ht (d : D) : t d = f d := by
    exact r.extend_eq hd' hi d
  suffices h : ∀ x, f x = t x by rw [show (⇑f) = ⇑t from funext h]; exact t.continuous
  intro x
  obtain ⟨B, i, j, k, g, b, rfl, hb⟩ := hc x
  have hs : g ⁻¹' (D : Set E) ⊆ {a : B | (f.comp g.toLinearMap) a = (t ∘ g) a} := by
    intro a ha
    exact (ht ⟨g a, ha⟩).symm
  exact (closure_minimal hs (isClosed_eq (hf B g) (t.continuous.comp g.continuous))) hb
