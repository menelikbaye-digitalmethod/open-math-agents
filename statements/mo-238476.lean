import Mathlib

namespace OMA.S_mo_238476

abbrev V := Fin 3 → ℂ

def incidence : Set (V × V × V) :=
  {p | p.1 2 = 0 ∧ p.2.1 2 = 0 ∧
    p.2.2 ∈ Submodule.span ℂ ({p.1, p.2.1} : Set V)}

/-- The linear-plane example underlying a caveat to the question's claim:
    for vectors in the proper plane z₂=0, even the closure of the secant
    incidence has third coordinate in that plane. The projectivization and
    scheme-theoretic incidence are not formalized here.
    Source: https://mathoverflow.net/questions/238476
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    (∀ p ∈ closure incidence, p.2.2 2 = 0) ∧
    (∃ z : V, z 2 ≠ 0) := by
  sorry

end OMA.S_mo_238476