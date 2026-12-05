import Mathlib
/-! # Question about the precise statement of Leray spectral sequences and a simple example
https://mathoverflow.net/questions/269881 -/
namespace OMA.S_mo_269881
abbrev Sec (U : Set Circle) := LocallyConstant {z : Circle // z^2 ∈ U} ℂ
abbrev PairSec (U : Set Circle) := LocallyConstant U (ℂ × ℂ)
noncomputable def res {U V : Set Circle} (h : U ⊆ V) (s : Sec V) : Sec U :=
  s.comap ⟨fun z => ⟨z.1,h z.2⟩, continuous_subtype_val.subtype_mk _⟩
noncomputable def pres {U V : Set Circle} (h : U ⊆ V) (s : PairSec V) : PairSec U :=
  s.comap ⟨fun z => ⟨z.1,h z.2⟩, continuous_subtype_val.subtype_mk _⟩
/-- Sections of the sign local system: equivariant locally constant functions on the cover. -/
def Odd (U : Set Circle) (s : Sec U) : Prop := ∀ z : {z : Circle // z^2 ∈ U},
  ∀ h : (-z.1)^2 ∈ U, s ⟨-z.1,h⟩ = -s z
/-- For the proper map from the circle to a point, its zeroth direct image is evaluated by taking sections over inverse images. -/
theorem main :
    ((∀ (V : Set PUnit) (_ : IsOpen V) (s : Sec ((fun _ : Circle => PUnit.unit) ⁻¹' V)),
       Odd _ s → ∀ z, s z = 0) ∧
      ∃ (U : Set Circle) (_ : IsOpen U) (s : Sec U), Odd U s ∧ ∃ z, s z ≠ 0) ∧
    ¬ ∃ e : ∀ (U : Set Circle), IsOpen U → Sec U ≃ PairSec U,
      ∀ U V hU hV (h : U ⊆ V) s, e U hU (res h s) = pres h (e V hV s) := by sorry
end OMA.S_mo_269881
