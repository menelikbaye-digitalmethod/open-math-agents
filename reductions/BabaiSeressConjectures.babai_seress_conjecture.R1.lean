import FormalConjectures.Wikipedia.DiameterSimpleFiniteGroups

/-!
# Babai–Seress conjecture: an integer core with base-3 logarithms

The target bounds the diameter by `(log |G|)^C` with the natural logarithm. `H2` is the integer core:
a natural `C` with `diam(G) ≤ (log₃ |G|)^C` for every nonabelian finite simple group, where
`log₃ = Nat.log 3`. `H1` is the bridge: `3^(log₃ n) ≤ n` and `log 3 > 1` give `log₃ n ≤ log n`,
so `(log₃ n)^C ≤ (log n)^C`.
-/

-- Credit: @dogaozden

namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R1

/-- Bridge: the base-3 logarithm integer bound gives the real logarithm bound. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
      (∃ a b : G, a * b ≠ b * a) →
      BabaiSeressConjectures.groupDiam G ≤ Nat.log 3 (Fintype.card G) ^ C) →
    ∃ C : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ a b : G, a * b ≠ b * a) →
    (BabaiSeressConjectures.groupDiam G : ℝ) ≤ (Real.log (Fintype.card G : ℝ)) ^ C

/-- Integer core: `diam(G) ≤ (log₃ |G|)^C` for every nonabelian finite simple group. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ a b : G, a * b ≠ b * a) →
    BabaiSeressConjectures.groupDiam G ≤ Nat.log 3 (Fintype.card G) ^ C

theorem main : H1 → H2 → type_of% @BabaiSeressConjectures.babai_seress_conjecture :=
  fun h1 h2 => h1 h2

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R1
