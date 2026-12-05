import Mathlib

/-!
# Torus subgroups of the biholomorphic automorphism group of $\mathbb C^n$

Source: https://mathoverflow.net/questions/449928 (Adterram, 2023-07-01; CC BY-SA).
Credit: @Toolbloxindex

The source takes $T$ to be a finite-dimensional torus subgroup of the group of
all biholomorphic self-maps of $\mathbb C^n$. “Can we prove that $T$, up to a conjugation, is contained in $GL(n, \mathbb C)$?”

Conventions: The ambient dimension and the torus dimension are natural numbers,
including zero. Complex coordinate space is `Fin n → ℂ`. A `Subgroup` of
`Equiv.Perm` whose elements and their inverses are `Differentiable ℂ` represents
a subgroup of the biholomorphic automorphism group under composition. A torus subgroup admits a
multiplicative isomorphism from a finite product of Mathlib's unit `Circle`
with jointly continuous evaluation, expressing the usual compact-open topology
on the automorphism group. Conjugation is by a single biholomorphic permutation,
and `GL(n, ℂ)` consists of the underlying permutations of complex `LinearEquiv`s.

Not stated here: nothing.
-/

namespace OMA.S_mo_449928

/-- A permutation of complex coordinate space is biholomorphic if its forward and inverse
maps are complex differentiable everywhere. -/
def IsBiholomorphic {n : ℕ} (f : Equiv.Perm (Fin n → ℂ)) : Prop :=
  Differentiable ℂ (fun x => f x) ∧ Differentiable ℂ (fun x => f.symm x)

/-- A parametrization by a finite product of circles gives the subgroup its torus structure
when the resulting action on complex coordinate space is jointly continuous. -/
def IsTorusSubgroup {n : ℕ} (T : Subgroup (Equiv.Perm (Fin n → ℂ))) : Prop :=
  ∃ (k : ℕ) (e : (Fin k → Circle) ≃* T),
    Continuous (fun p : (Fin k → Circle) × (Fin n → ℂ) =>
      (e p.1 : Equiv.Perm (Fin n → ℂ)) p.2)

theorem main : ∀ (n : ℕ) (T : Subgroup (Equiv.Perm (Fin n → ℂ))),
    (((∀ t : T, IsBiholomorphic (t : Equiv.Perm (Fin n → ℂ))) ∧ IsTorusSubgroup T) →
      ∃ g : Equiv.Perm (Fin n → ℂ), IsBiholomorphic g ∧
        ∀ t : T, ∃ l : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
          (g * (t : Equiv.Perm (Fin n → ℂ)) * g⁻¹) = l.toEquiv) := by
  sorry

end OMA.S_mo_449928
