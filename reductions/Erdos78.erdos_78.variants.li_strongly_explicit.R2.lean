import FormalConjectures.ErdosProblems.«78»

/-!
# Erdős Problem 78 (erdos_78.variants.li_strongly_explicit): an integer core with base-3 logarithms

The target asks for a real `C > 0` with no homogeneous set of size `⌈(log n)^C⌉`. `H2` is the
integer core: a natural `C ≥ 1` and a polynomial-time `adj` with no homogeneous set of size
`(log₃ n)^C` eventually, where `log₃ = Nat.log 3`. `H1` is the bridge: `3^(log₃ n) ≤ n` and
`log 3 > 1` give `log₃ n ≤ log n`, so `(log₃ n)^C ≤ ⌈(log n)^C⌉`, and having no clique or
independent set of a size rules out every larger size.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2

open Filter Real ComplexityTheory

/-- Bridge: the base-3 logarithm statement gives the real `⌈(log n)^C⌉` statement. -/
def H1 : Prop :=
  (∃ C : ℕ, 0 < C ∧ ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ n in atTop, Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n) (Nat.log 3 n ^ C)) →
    ∃ C > (0 : ℝ), ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧
      ∀ᶠ n in atTop, Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n) ⌈(log n) ^ C⌉₊

/-- Integer core: no homogeneous set of size `(log₃ n)^C` eventually. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧
    ∀ᶠ n in atTop, Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n) (Nat.log 3 n ^ C)

theorem main : H1 → H2 → type_of% @Erdos78.erdos_78.variants.li_strongly_explicit := fun h1 h2 => h1 h2

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2
