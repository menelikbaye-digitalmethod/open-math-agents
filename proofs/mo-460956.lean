import OMAStatements.S_mo_460956
import Mathlib

/-!
# Reflexivity and cut give monotonicity

If `Γ ⊆ Δ` then every `β ∈ Γ` is derivable from `Δ` by reflexivity, so cut turns a derivation of
`α` from `Γ` into one from `Δ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_460956.main := by
  intro L D hrefl hcut Γ Δ α h hsub
  exact hcut Γ Δ α h (fun β hβ => hrefl Δ β (hsub hβ))
