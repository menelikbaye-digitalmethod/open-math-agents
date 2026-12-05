import FormalConjectures.ErdosProblems.«78»

/-!
# Erdős Problem 78 (`Erdos78.erdos_78.variants.strongly_explicit`): an integer core for homogeneous sets of size `⌈c log n⌉`

The target asks for a real `c > 0` and a polynomial-time adjacency oracle whose graphs have no
homogeneous set of size `⌈c log n⌉` for all large `n`. `H2` is the integer core with the binary
logarithm: a natural `C ≥ 1` and a polynomial-time oracle whose graph on `n` vertices has no
homogeneous set of any size `m` with `log₂ n ≤ C m`, for all large `n`.
`H1` is the bridge: with `c = 1 / (C log 2)`, `C ⌈c log n⌉ ≥ log n / log 2 ≥ log₂ n`.
-/

-- Credit: @dogaozden

open Filter Real ComplexityTheory

namespace OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2

/-- Bridge: the `Nat.log 2` integer form gives the real `⌈c log n⌉` statement. -/
def H1 : Prop :=
  (∃ C : ℕ, 1 ≤ C ∧ ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      Nat.log 2 n ≤ C * m → Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n) m) →
    ∃ c > (0 : ℝ), ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ n in atTop, Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n) ⌈c * log n⌉₊

/-- Integer core: no homogeneous set of any size `m` with `log₂ n ≤ C m`, for large `n`. -/
def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
    Nat.log 2 n ≤ C * m → Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n) m

theorem main : H1 → H2 → type_of% @Erdos78.erdos_78.variants.strongly_explicit := fun h1 h2 => h1 h2

end OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2
