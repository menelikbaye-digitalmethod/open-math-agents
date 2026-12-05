import Mathlib
namespace OMA.S_mo_497796
/-- When h_BC^{1,1}+2h^{0,2}=b²?
Source: https://mathoverflow.net/questions/497796
The representative-level obstruction term is W / range L: W is the space of
mixed degree-three forms and L is d on middle-type degree-two forms. P consists
of closed edge representatives, q takes edge cohomology classes, and D is their
remaining differential. The boundary condition makes the obstruction descend.
The image of i is the pure-type cohomology; its kernel measures failure of the
(1,1) ddbar lemma. `liftable` expresses closedness of a total representative. -/
theorem main : ∀ {K P M W H BC U V : Type*} [Field K]
    [AddCommGroup P] [Module K P] [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    [AddCommGroup BC] [Module K BC] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K H] [FiniteDimensional K BC]
    [FiniteDimensional K U] [FiniteDimensional K V]
    (conjDim : Module.finrank K U = Module.finrank K V)
    (q : P →ₗ[K] U × V) (hq : Function.Surjective q)
    (D : P →ₗ[K] W) (L : M →ₗ[K] W)
    (boundary : q.ker ≤ L.range.comap D)
    (i : BC →ₗ[K] H) (π : H →ₗ[K] U × V) (pure : i.range = π.ker)
    (liftable : ∀ y, y ∈ π.range ↔ ∃ p, q p = y ∧ D p ∈ L.range),
    (∃ δ : U × V →ₗ[K] W ⧸ L.range, (∀ p, δ (q p) = L.range.mkQ (D p)) ∧ δ.ker = π.range) ∧
    Module.finrank K H ≤ Module.finrank K π.ker + 2 * Module.finrank K V ∧
    (Module.finrank K π.ker + 2 * Module.finrank K V = Module.finrank K H ↔ D.range ≤ L.range) ∧
    Module.finrank K H ≤ Module.finrank K BC + 2 * Module.finrank K V ∧
    (Module.finrank K BC + 2 * Module.finrank K V = Module.finrank K H ↔
      Function.Injective i ∧ D.range ≤ L.range) := by sorry
end OMA.S_mo_497796
