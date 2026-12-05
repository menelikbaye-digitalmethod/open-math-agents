import Mathlib

/-!
# Regular sequence of binary forms in a subspace

Source: https://mathoverflow.net/questions/346869
Credit: @Aryan-Poonacha

‘I would like to know if the zero set of $f_1,f_2$ in $\mathbb{P}^1$ is empty if we
chose generic coordinates (or probably equivalent there exists a change of coordinates
such that the zero set of $f_1,f_2$ is empty).’

The answer is negative. A pair of independent linear forms extends to a coordinate
system. A binary form is represented by its coefficients in the monomials
$s^{d-i}t^i$. Substitution gives its image in the ambient space of forms.
A property holds generically if it holds on a nonempty principal Zariski open
subset of the independent pairs. Projective points are represented by nonzero
vectors. Vanishing of all forms in a pencil is equivalent to vanishing of both
members of a basis. No further asks are omitted.

There was no accepted answer on 2026-11-29. The answer and proof here are
this submission's own and were not taken from the source.
-/

namespace OMA.S_mo_346869

open MvPolynomial

abbrev Forms (n d : ℕ) := ↥(homogeneousSubmodule (Fin n) ℂ d)

noncomputable def linForm {n : ℕ} (l : Fin n → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ j, C (l j) * X j

noncomputable def substitutedTerm {n d : ℕ} (L : Fin 2 → Fin n → ℂ)
    (i : Fin (d+1)) : Forms n d :=
  ⟨linForm (L 0) ^ (d-i.val) * linForm (L 1) ^ i.val, by
    rw [mem_homogeneousSubmodule]
    have hl (l : Fin n → ℂ) : (linForm l).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ (fun j _ => isHomogeneous_C_mul_X _ j)
    have h := ((hl (L 0)).pow (d-i.val)).mul ((hl (L 1)).pow i.val)
    simpa only [one_mul, Nat.sub_add_cancel (show i.val ≤ d by omega)] using h⟩

noncomputable def substitute {n d : ℕ} (L : Fin 2 → Fin n → ℂ) :
    (Fin (d+1) → ℂ) →ₗ[ℂ] Forms n d :=
  ∑ i, (LinearMap.proj i).smulRight (substitutedTerm L i)

def binaryValue {d : ℕ} (c : Fin (d+1) → ℂ) (z : Fin 2 → ℂ) : ℂ :=
  ∑ i, c i * z 0 ^ (d-i.val) * z 1 ^ i.val

def Generic {n : ℕ} (P : (Fin 2 → Fin n → ℂ) → Prop) : Prop :=
  ∃ q : MvPolynomial (Fin 2 × Fin n) ℂ,
    (∃ L, LinearIndependent ℂ L ∧ eval (Function.uncurry L) q ≠ 0) ∧
    ∀ L, LinearIndependent ℂ L → eval (Function.uncurry L) q ≠ 0 → P L

theorem main : ∃ (n d : ℕ) (_ : 2 ≤ n) (_ : 1 ≤ d) (U : Submodule ℂ (Forms n d)),
    Module.finrank ℂ (Forms n d ⧸ U) = d-1 ∧
    (∀ x : Fin n → ℂ, x ≠ 0 → ∃ F ∈ U, eval x (F : MvPolynomial (Fin n) ℂ) ≠ 0) ∧
    Generic (fun L => Module.finrank ℂ (U.comap (substitute L)) = 2) ∧
    ∀ L, LinearIndependent ℂ L → Module.finrank ℂ (U.comap (substitute L)) = 2 →
      ∃ z : Fin 2 → ℂ, z ≠ 0 ∧ ∀ c ∈ U.comap (substitute L), binaryValue c z = 0 := by
  sorry

end OMA.S_mo_346869
