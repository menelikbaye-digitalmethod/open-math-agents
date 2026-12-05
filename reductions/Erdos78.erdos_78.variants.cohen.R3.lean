import FormalConjectures.ErdosProblems.«78»

/-!
# Erdős Problem 78 (Cohen form): an integer core with iterated base-3 logarithms

The target asks for a real `C > 0` with no homogeneous set of size `⌈2^((log log n)^C)⌉`. `H2` is
the integer core: a natural `C ≥ 1` and a polynomial-time `adj` with no homogeneous set of size
`2^((log₃ log₃ n)^C)` eventually, where `log₃ = Nat.log 3`. `H1` is the bridge: `log₃ m ≤ log m`
(from `3^(log₃ m) ≤ m` and `log 3 > 1`) applied twice gives `log₃ log₃ n ≤ log log n`, so
`2^((log₃ log₃ n)^C) ≤ ⌈2^((log log n)^C)⌉`, and having no clique or independent set of a size
rules out every larger size.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos78_erdos_78_variants_cohen_R3

open Filter Real ComplexityTheory

/-- Bridge: the iterated base-3 logarithm statement gives the real statement. -/
def H1 : Prop :=
  (∃ C : ℕ, 0 < C ∧ ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ n in atTop,
        Erdos78.NoHomogeneousSet (Erdos78.explicitGraph adj n) (2 ^ (Nat.log 3 (Nat.log 3 n) ^ C))) →
    ∃ C > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ n in atTop,
        Erdos78.NoHomogeneousSet (Erdos78.explicitGraph adj n) ⌈(2 : ℝ) ^ (log (log n)) ^ C⌉₊

/-- Integer core: no homogeneous set of size `2^((log₃ log₃ n)^C)` eventually. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
    ∀ᶠ n in atTop,
      Erdos78.NoHomogeneousSet (Erdos78.explicitGraph adj n) (2 ^ (Nat.log 3 (Nat.log 3 n) ^ C))

theorem main : H1 → H2 → type_of% @Erdos78.erdos_78.variants.cohen := fun h1 h2 => h1 h2

end OMA.R_Erdos78_erdos_78_variants_cohen_R3
