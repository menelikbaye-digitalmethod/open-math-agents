import FormalConjectures.ErdosProblems.«90»

/-!
# Erdős Problem 90 (Sawin's explicit bound): an integer core for `n^{1.014114} ≤ u(n)` i.o.

The target compares a real power `n^{1.014114}` with the unit-distance count. `H2` is the
integer core: infinitely many `n` satisfy `n^{1014114} ≤ u(n)^{1000000}` in `ℕ`. `H1` is the
bridge: `1.014114 = 1014114/1000000`, so taking the real `10⁶`-th root of the integer inequality
(monotone on `[0, ∞)`) gives the real inequality; the core set is contained in the target set.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R2

/-- Bridge: the integer power inequality set is contained in the real power inequality set. -/
def H1 : Prop :=
  {n : ℕ | n ^ 1014114 ≤ Erdos90.maxUnitDistances n ^ 1000000}.Infinite →
    {n : ℕ | (n : ℝ) ^ (1.014114 : ℝ) ≤ (Erdos90.maxUnitDistances n : ℝ)}.Infinite

/-- Integer core: `n^{1014114} ≤ u(n)^{1000000}` for infinitely many `n`. -/
def H2 : Prop :=
  {n : ℕ | n ^ 1014114 ≤ Erdos90.maxUnitDistances n ^ 1000000}.Infinite

theorem main : H1 → H2 → type_of% @Erdos90.erdos_90.variants.sawin_explicit :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R2
