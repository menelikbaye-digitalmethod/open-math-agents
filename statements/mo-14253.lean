import Mathlib

/-!
# monoid ring and some structure within it - how is it called?

Source: https://mathoverflow.net/questions/14253

Question (quoted, from the asker's final clarification): "I have finitely presented
noncommutative monoid with unity and two generators $g_1,g_2$: M = F/Rel where
$Rel = \{g_1^2 = e , g_2^2 = g_2 \}$, $e$ is unit element and $F$ is free monoid over two
generators. [...] Then I consider monoid ring over reals $R[M]$. [...] there is element $g_3$
in ring $R[M]$ ( but it is not monoid element!) which allows following decomposition: For every
$r \in R[M]$ we have $r= r_0 e + r_1 g_1 +r_2 g_2 +r_3 g_3$ [...] So I ask You if that structure
was described in literature? Is it special kind of some known structure? Where to find
something about it?"

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Model and reading choices:
* `M` is the presented monoid `FreeMonoid (Fin 2) / ⟨g₁g₁ = 1, g₂g₂ = g₂⟩` (Mathlib's
  `PresentedMonoid`, the relation given as a disjunction of the two pairs); generator `0` is
  `g₁` and generator `1` is `g₂`.
* `R[M]` is `MonoidAlgebra ℝ M`; the monoid elements `e, g₁, g₂` are viewed in it through
  `MonoidAlgebra.of` (so `e` is `1`).
* Following the MO answer, the coefficients `r₀, r₁, r₂, r₃` are real scalars (if they were
  allowed to be ring elements, the decomposition would be trivial).
* `main` states the asker's premise: some `g₃ ∈ R[M]` makes every element of `R[M]` a real
  linear combination of `1, g₁, g₂, g₃`. The asker's remark that after decomposing one "may
  only multiply such elements and not add them" is murky and not modelled; the structure
  constants `c_{ijk}` of the earlier version are a consequence of the decomposition and are not
  stated separately.
* The main ask (references, a name for such structures, computer algebra systems) is not a
  mathematical statement and is not formalized.
-/

namespace OMA.S_mo_14253

/-- The defining relations `g₁ * g₁ = 1` and `g₂ * g₂ = g₂` on the free monoid on `Fin 2`. -/
def rels (x y : FreeMonoid (Fin 2)) : Prop :=
  (x = FreeMonoid.of 0 * FreeMonoid.of 0 ∧ y = 1) ∨
    (x = FreeMonoid.of 1 * FreeMonoid.of 1 ∧ y = FreeMonoid.of 1)

/-- The asker's monoid `M = F / Rel`. -/
abbrev M : Type := PresentedMonoid rels

/-- The generator `g₁` (an involution). -/
abbrev g1 : M := PresentedMonoid.of rels 0

/-- The generator `g₂` (an idempotent). -/
abbrev g2 : M := PresentedMonoid.of rels 1

/-- The asker's premise: there is `g₃ ∈ ℝ[M]` such that every `r ∈ ℝ[M]` is
`r₀ e + r₁ g₁ + r₂ g₂ + r₃ g₃` with real `rᵢ`. -/
theorem main : ∃ g3 : MonoidAlgebra ℝ M, ∀ r : MonoidAlgebra ℝ M, ∃ a b c d : ℝ,
    r = a • (1 : MonoidAlgebra ℝ M) + b • MonoidAlgebra.of ℝ M g1 +
      c • MonoidAlgebra.of ℝ M g2 + d • g3 := by
  sorry

end OMA.S_mo_14253
