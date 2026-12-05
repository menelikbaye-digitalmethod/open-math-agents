import FormalConjectures.Paper.PartitionParity

/-!
# Frontier-reducer split of PartitionParity.ono.polynomial (template f)

Each H1/H2 is one conjunct of the target under the same quantifiers and hypotheses. The parts are proved independently (none mentions the target or another part); together they give the whole conjunction.
-/
namespace OMA.R_PartitionParity_ono_polynomial_R1

open Filter Asymptotics PartitionParity Pointwise
open Nat Real Filter Topology Asymptotics Polynomial


def H1 : Prop :=
  ∀ (g : ℚ[X]) (hg : 0 < g.natDegree) (hint : ∀ n : ℕ, ∃ k : ℤ, g.eval (n : ℚ) = k) (hpos : ∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)), ({n : ℕ | Even (partitionNumber ⌊g.eval (n : ℚ)⌋₊)}.Infinite)

def H2 : Prop :=
  ∀ (g : ℚ[X]) (hg : 0 < g.natDegree) (hint : ∀ n : ℕ, ∃ k : ℤ, g.eval (n : ℚ) = k) (hpos : ∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)), ({n : ℕ | Odd (partitionNumber ⌊g.eval (n : ℚ)⌋₊)}.Infinite)

theorem main : H1 → H2 → type_of% @PartitionParity.ono.polynomial := by
  intro h1 h2
  intros
  refine ⟨?_, ?_⟩ <;> (first | assumption | solve_by_elim)

end OMA.R_PartitionParity_ono_polynomial_R1
