import Mathlib

/-!
# Closed aspherical manifolds with infinite outer automorphism group

Source: Bruno Martelli, https://mathoverflow.net/questions/480047
Credit: @romechenko

Use topological manifolds without boundary and express asphericity by
triviality of every homotopy group in degree at least two.
-/

namespace OMA.S_mo_480047

/-- Classes of group automorphisms modulo inner automorphisms. -/
abbrev OuterAutomorphismClasses (G : Type*) [Group G] :=
  MulAut G ⧸ (MulAut.conj : G →* MulAut G).range

theorem main :
    ∃ n : ℕ, 3 ≤ n ∧
      ∃ (M : Type) (t : TopologicalSpace M),
        letI : TopologicalSpace M := t
        ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M,
          T2Space M ∧ SecondCountableTopology M ∧ CompactSpace M ∧ PathConnectedSpace M ∧
          ∃ x : M,
            (∀ k : ℕ, 2 ≤ k → Subsingleton (HomotopyGroup.Pi k M x)) ∧
            Infinite (OuterAutomorphismClasses (FundamentalGroup M x)) ∧
            ¬ ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M x, Function.Injective f := by
  sorry

end OMA.S_mo_480047
