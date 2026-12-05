import FormalConjectures.ErdosProblems.«660»

/-!
# Erdős Problem 660 (Er75f): an integer core with `c = 1/m`

The target asks for a real `c > 0` such that, for all large `n`, the vertices of every convex
polyhedron with `n` vertices determine at least `c n` distinct distances. `H2` is the integer core with
`c = 1/m`: a natural `m ≥ 1` with `n ≤ m D` (all natural). `H1` is the bridge: dividing by `m`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos660_erdos_660_variants_Er75f_R1

open Filter Asymptotics EuclideanGeometry

/-- Bridge: the integer bound `n ≤ m D` gives `(1/m) n ≤ D`. -/
def H1 : Prop :=
  (∃ m : ℕ, 0 < m ∧ ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
      P.card = n → Erdos660.IsPolyhedronVertices P → n ≤ m * distinctDistances P) →
    ∃ c > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
      P.card = n → Erdos660.IsPolyhedronVertices P →
      c * n ≤ (distinctDistances P : ℝ)

/-- Integer core: some `m ≥ 1` with, eventually, `n ≤ m D` for the vertex set of every polyhedron. -/
def H2 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
      P.card = n → Erdos660.IsPolyhedronVertices P → n ≤ m * distinctDistances P

theorem main : H1 → H2 → type_of% @Erdos660.erdos_660.variants.Er75f := fun h1 h2 => h1 h2

end OMA.R_Erdos660_erdos_660_variants_Er75f_R1
