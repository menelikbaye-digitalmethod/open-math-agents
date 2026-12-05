import Mathlib

/-!
# Dense subalgebras of von Neumann algebras and increasing nets

Source: https://mathoverflow.net/questions/103240

Let `N` be a von Neumann algebra and `A` be an ultraweakly dense `∗`-subalgebra of `N`
with `A'' = N`. Is it true that for any `x ∈ N⁺`, there exists an increasing net `(x_j)` in
`A⁺` converging to `x` in the ultraweak topology? The answer is no.
-/

namespace OMA.S_mo_103240

open scoped InnerProductSpace

theorem main :
    ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (N : VonNeumannAlgebra H) (A : StarSubalgebra ℂ (H →L[ℂ] H)),
      let uw : TopologicalSpace (H →L[ℂ] H) :=
        ⨅ p : { uv : (ℕ → H) × (ℕ → H) // Summable (fun k => ‖uv.1 k‖ * ‖uv.2 k‖) },
          TopologicalSpace.induced (fun T : H →L[ℂ] H => ∑' k, ⟪p.1.1 k, T (p.1.2 k)⟫_ℂ)
            inferInstance
      (A : Set (H →L[ℂ] H)) ⊆ (N : Set (H →L[ℂ] H)) →
      Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))) = (N : Set (H →L[ℂ] H)) →
      (N : Set (H →L[ℂ] H)) ⊆ @closure (H →L[ℂ] H) uw (A : Set (H →L[ℂ] H)) →
      ∀ x ∈ N, 0 ≤ x →
      ∃ (ι : Type) (_ : Nonempty ι) (hpo : Preorder ι) (_ : @IsDirectedOrder ι hpo.toLE)
        (net : ι → H →L[ℂ] H),
        @Monotone ι (H →L[ℂ] H) hpo _ net ∧
        (∀ j, net j ∈ A ∧ 0 ≤ net j) ∧
        @Filter.Tendsto ι (H →L[ℂ] H) net (@Filter.atTop ι hpo) (@nhds (H →L[ℂ] H) uw x) := by
  sorry

end OMA.S_mo_103240
