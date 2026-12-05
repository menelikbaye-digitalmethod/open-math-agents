import Mathlib

/-!
# An integral Jacobson–Morozov theorem?

Source: https://mathoverflow.net/questions/360902
Problem posted on MathOverflow (CC BY-SA 4.0).

Given an integral unipotent matrix `m ∈ SL(n, ℤ)`, does there exist a principal congruence
subgroup `Γ(k) ⊆ SL(2, ℤ)` (for some `k ≥ 1`) and a group homomorphism `φ : Γ(k) → SL(n, ℤ)`
sending `![![1, k], ![0, 1]]` to `m`?

As pointed out in the comments on MathOverflow, `Γ(2)` is virtually free (its quotient by
`{±I}` is free on `T²` and `(Tᵀ)²`), so asking only for an abstract group homomorphism
`Γ(k) → SL(n, ℤ)` is trivial. The author clarified in the comments that the intended question
is whether `φ` arises as the restriction of an algebraic homomorphism `ρ : SL(2, ℂ) → SL(n, ℂ)`
(an integral version of Jacobson–Morozov). Over `ℂ`, an irreducible odd-dimensional
representation of `SL(2, ℂ)` (such as `Sym²` for a single `3 × 3` Jordan block) necessarily has
kernel `{±I}`, so `ρ` cannot in general be injective on all of `SL(2, ℂ)`, only have kernel
contained in `{±I}`; however, for `k ≥ 3` we have `-I ∉ Γ(k)`, so the restricted homomorphism
`φ : Γ(k) → SL(n, ℤ)` is injective whenever `m ≠ 1`.

In fact, the answer is yes (without replacing `m` by a power of `m`): for every unipotent
`m ∈ SL(n, ℤ)`, there exist `k > 0`, an algebraic (polynomial) group homomorphism
`ρ : SL(2, ℂ) →* SL(n, ℂ)`, and a group homomorphism `φ : Γ(k) →* SL(n, ℤ)` such that:
* `φ` is the restriction of `ρ` to `Γ(k)` (under `ℤ ↪ ℂ`);
* `φ` sends `T^k = ![![1, k], ![0, 1]] ∈ Γ(k)` to `m`;
* if `m ≠ 1`, then `ker ρ ⊆ {1, -1}` and `φ` is injective.
-/

open scoped MatrixGroups

namespace OMA.S_mo_360902

/-- An algebraic (polynomial) group homomorphism `SL(2, ℂ) →* SL(n, ℂ)`: each matrix entry is
given by a polynomial in the four entries of the input matrix. -/
def IsAlgebraicHom {n : ℕ} (ρ : SL(2, ℂ) →* SL(n, ℂ)) : Prop :=
  ∀ i j : Fin n, ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ,
    ∀ g : SL(2, ℂ), (ρ g).1 i j = MvPolynomial.eval (fun ab => g.1 ab.1 ab.2) p

/-- For every unipotent matrix `m ∈ SL(n, ℤ)`, there exist `k > 0`, an algebraic group
homomorphism `ρ : SL(2, ℂ) →* SL(n, ℂ)`, and a group homomorphism `φ : Γ(k) →* SL(n, ℤ)`
such that `φ` is the restriction of `ρ` to `Γ(k)`, `φ` maps `T^k = ![![1, k], ![0, 1]]` to `m`,
and if `m ≠ 1` then `ker ρ ⊆ {±1}` and `φ` is injective. -/
theorem main :
    ∀ (n : ℕ) (m : SL(n, ℤ)), IsNilpotent (m.1 - 1) →
      ∃ (k : ℕ) (_ : 0 < k) (ρ : SL(2, ℂ) →* SL(n, ℂ))
        (φ : CongruenceSubgroup.Gamma k →* SL(n, ℤ)),
        IsAlgebraicHom ρ ∧
        (∀ g : CongruenceSubgroup.Gamma k,
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (φ g) =
            ρ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) g.1)) ∧
        φ ⟨ModularGroup.T ^ (k : ℤ),
          by simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (k : ℤ) (k : ℤ) dvd_rfl⟩ =
            m ∧
        (m ≠ 1 → (∀ g : SL(2, ℂ), ρ g = 1 → g.1 = 1 ∨ g.1 = -1) ∧ Function.Injective φ) := by
  sorry

end OMA.S_mo_360902
