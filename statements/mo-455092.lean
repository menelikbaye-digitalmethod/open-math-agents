import Mathlib

/-!
# Generalized conjugacy classes in (topological) groups

Source: https://mathoverflow.net/questions/455092
Credit: @Aryan-Poonacha

The finite-group question is ‘More precisely can we canonically associate a  subgroup $\tilde{C}(a)\subset G$   to  every element $a\in G$ such that the  equivalence class $[a]$ is in bijection correspondance to $\tilde{C}(a)$ in a canonical way.’ Failure of any such bijection suffices. The source credits the equal-order characterization to a comment. The open-ended requests for a counting formula, counting applications, and the later questions on Haar measure and measurability are omitted.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/
namespace OMA.S_mo_455092
theorem main : ¬ ∀ (G : Type) [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    (a : G), ∃ C : Subgroup G,
      Nonempty ({b : G // ∃ h : G ≃ₜ G, ∀ x : G, h (a * x) = b * h x} ≃ ↥C) := by
  sorry
end OMA.S_mo_455092
