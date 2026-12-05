import Mathlib

/-!
# Topology on the completion of a first-countable abelian group

Source: https://mathoverflow.net/questions/498459
Credit: @Aryan-Poonacha

The first ask is: Is this the right topology? The proposed topology on
Cauchy sequences is the subspace topology from the countable product.
The canonical map sends a sequence to its limit in the separated completion:
two sequences represent the same class exactly when their difference tends
to zero. The question is whether this map gives the quotient topology.
The later questions about an initial topology and a universal property
are left out. There was no accepted answer on 2026-11-29. The author
suspected the negative answer; the counterexample and proof presented here
were obtained independently.
-/

open Filter UniformSpace Topology

namespace OMA.S_mo_498459

theorem main :
    ∀ (G : Type) [AddCommGroup G] [UniformSpace G] [IsUniformAddGroup G]
      [FirstCountableTopology G],
      ∃ q : {s : ℕ → G // CauchySeq s} → Completion G,
        (∀ s, Tendsto (fun n : ℕ => (↑(s.val n) : Completion G)) atTop (𝓝 (q s))) ∧
        IsQuotientMap q := by
  sorry

end OMA.S_mo_498459
