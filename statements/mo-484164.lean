import Mathlib

/-! Source: https://mathoverflow.net/questions/484164 -/

namespace OMA.S_mo_484164

abbrev Laurent (K : Type) [Field K] := AddMonoidAlgebra K (ℤ × ℤ)

noncomputable def evaluate {K : Type} [Field K] (u : Kˣ × Kˣ) : Laurent K →ₐ[K] K :=
  AddMonoidAlgebra.lift K K (ℤ × ℤ)
    { toFun := fun m => (u.1 : K)^m.toAdd.1 * (u.2 : K)^m.toAdd.2
      map_one' := by change (u.1 : K)^(0 : ℤ) * (u.2 : K)^(0 : ℤ) = 1; simp
      map_mul' := by
        intro m n
        change (u.1 : K)^(m.toAdd.1+n.toAdd.1) * (u.2 : K)^(m.toAdd.2+n.toAdd.2) = _
        rw [zpow_add₀ u.1.ne_zero, zpow_add₀ u.2.ne_zero]
        ring }

noncomputable def point {K : Type} [Field K] (u : Kˣ × Kˣ) : Ideal (Laurent K) :=
  RingHom.ker (evaluate u).toRingHom

/-- Iterates of the fixed torus element acting by coordinate scaling. -/
noncomputable def orbit {K : Type} [Field K] (a u : Kˣ × Kˣ) : Set (Ideal (Laurent K)) :=
  Set.range (fun m : ℤ => point (a ^ m * u))

/-- Orbit of a point under all coordinate scalings. -/
def fullOrbit {K : Type} [Field K] (u : Kˣ × Kˣ) : Set (Ideal (Laurent K)) :=
  Set.range (fun a : Kˣ × Kˣ => point (a * u))

/-- The proposed finiteness of occurring orbits under the iterates of one
fixed multiplicatively independent scaling. -/
def FiniteFixedOrbits : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (a : Kˣ × Kˣ),
    (∀ m n : ℤ, (a.1 : K)^m * (a.2 : K)^n = 1 → m = 0 ∧ n = 0) →
    ∀ f g : Laurent K, 1 < f.coeff.support.card → 1 < g.coeff.support.card →
    {O | (∀ P ∈ O, Ideal.IsMaximal P) ∧
      ∃ u, O = orbit a u ∧ (∃ P ∈ O, f ∈ P) ∧ (∃ Q ∈ O, g ∈ Q)}.Finite

/-- For the whole coordinate torus there is just one orbit on maximal
ideals presented by their evaluation coordinates. For the cyclic action
of one scaling with independent multipliers, finiteness can already fail
in two variables. -/
theorem main : (∀ (K : Type) [Field K] [IsAlgClosed K] (u v : Kˣ × Kˣ),
    fullOrbit u = fullOrbit v) ∧ ¬ FiniteFixedOrbits := by sorry

end OMA.S_mo_484164
