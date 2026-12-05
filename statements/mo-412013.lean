import Mathlib

/-! # A problem with the sextic Casimir of G₂
https://mathoverflow.net/questions/412013

Use the compact real form: the defining action of G₂ on the unit sphere
in the imaginary octonions is transitive (the sphere is G₂/SU(3)).
We isolate this geometric input as the sphere-orbit hypothesis below.
Unlike a degree-six invariant on the adjoint module, a symmetric invariant
on the defining module has diagonal polynomial proportional to the cube of
the metric quadratic. Thus it cannot supply the proposed primitive sextic.
-/
namespace OMA.S_mo_412013

abbrev V := EuclideanSpace ℝ (Fin 7)

theorem main :
    ∀ (G : Type) [Group G] (ρ : G →* (V ≃ₗᵢ[ℝ] V)),
      (∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 → ∃ g : G, ρ g x = y) →
      ∀ S : MultilinearMap ℝ (fun _ : Fin 6 => V) ℝ,
      (∀ (σ : Equiv.Perm (Fin 6)) v, S (v ∘ σ) = S v) →
      (∀ (g : G) v, S (fun i => ρ g (v i)) = S v) →
      ∃ c : ℝ, ∀ x : V, S (fun _ => x) = c * (‖x‖ ^ 2) ^ 3 := by sorry

end OMA.S_mo_412013
