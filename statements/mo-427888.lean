import Mathlib
/-! # When do geometric morphisms lead to periodic adjoints?
https://mathoverflow.net/questions/427888 -/
namespace OMA.S_mo_427888
open CategoryTheory CategoryTheory.Limits
/-- The full two-object diagram of pointed sets, of sizes one and two. -/
def pts (b : Bool) : Pointed := if b then ⟨Bool, false⟩ else ⟨Fin 1, 0⟩
abbrev Shape := InducedCategory Pointed pts
abbrev Psh := Shapeᵒᵖ ⥤ Type

theorem main : ∃ (e : Psh ⥤ Type) (d : Type ⥤ Psh),
    Nonempty (e ⊣ d) ∧ Nonempty (d ⊣ e) ∧ PreservesFiniteLimits d ∧
    d.Full ∧ d.Faithful ∧ ¬ d.EssSurj := by sorry
end OMA.S_mo_427888
