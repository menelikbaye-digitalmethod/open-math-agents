import Mathlib

/-!
# Base locus of divisors on blowings up of projective space

Source: https://mathoverflow.net/questions/40725
-- Credit: @max-otc

Let `X` be the blowing-up of `ℙⁿ` in `r` points in general position, with standard basis
`{H, E₁, ..., E_r}` of `Pic X`, and let `D = dH - ∑ mⱼ Eⱼ` (`mⱼ ∈ ℤ`) be an effective divisor.
The question asks: if `m₁ ≥ 0`, is it true that `E₁ ⊄ Bs |D|`?

Reading: sections of `O(D)` are the homogeneous polynomials of degree `d` in `n+1` variables
over `ℂ` vanishing to order `≥ mⱼ` at `pⱼ` (no condition when `mⱼ ≤ 0`). `D` is effective when
this space contains a nonzero polynomial. `E₁ ⊆ Bs |D|` means that every such polynomial
vanishes to order `≥ m₁ + 1` at `p₁`. So the claim is that some member of the system fails to
vanish to order `m₁ + 1` at `p₁`.

Conventions: the points are `pⱼ = [vⱼ]` with `vⱼ ∈ ℂ^{n+1}` nonzero. A polynomial `f` vanishes
to order `≥ m` at `[v]` iff the Taylor expansion `f(v + t)` has no monomial of total degree
`< m` in `t` (this is the multiplicity at the affine representative `v`, which agrees with the
projective one for homogeneous `f`). "General position" means: for each `n, r, d, m` there is a
nonzero polynomial `F` in the coordinates of the representatives such that the claim holds for
every configuration with `F ≠ 0`, i.e. on a nonempty Zariski open set. We take `n ≥ 1`, `r ≥ 1`,
and index `E₁` by `0 : Fin r`.
-/

namespace OMA.S_mo_40725

/-- `f` vanishes to order `≥ m` at the point with affine representative `v`: the Taylor
expansion of `f` at `v` has no monomials of total degree `< m` (vacuous for `m ≤ 0`). -/
def VanishesTo {n : ℕ} (v : Fin (n + 1) → ℂ) (m : ℤ)
    (f : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  ∀ α : Fin (n + 1) →₀ ℕ, ((α.sum fun _ e => e : ℕ) : ℤ) < m →
    MvPolynomial.coeff α
      (MvPolynomial.bind₁
        (fun i => (MvPolynomial.X i + MvPolynomial.C (v i) :
          MvPolynomial (Fin (n + 1)) ℂ)) f) = 0

/-- The linear system `|dH - ∑ mⱼ Eⱼ|`: homogeneous polynomials of degree `d` vanishing to
order `≥ mⱼ` at each point `[vⱼ]`. -/
def InSystem {n r : ℕ} (d : ℕ) (m : Fin r → ℤ) (v : Fin r → Fin (n + 1) → ℂ)
    (f : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  f.IsHomogeneous d ∧ ∀ j, VanishesTo (v j) (m j) f

theorem main : ∀ n r d : ℕ, 1 ≤ n → ∀ hr : 0 < r, ∀ m : Fin r → ℤ, 0 ≤ m ⟨0, hr⟩ →
    ∃ F : MvPolynomial (Fin r × Fin (n + 1)) ℂ, F ≠ 0 ∧
      ∀ v : Fin r → Fin (n + 1) → ℂ, (∀ j, v j ≠ 0) →
        MvPolynomial.eval (fun p : Fin r × Fin (n + 1) => v p.1 p.2) F ≠ 0 →
        (∃ f, InSystem d m v f ∧ f ≠ 0) →
        ∃ f, InSystem d m v f ∧ ¬ VanishesTo (v ⟨0, hr⟩) (m ⟨0, hr⟩ + 1) f := by
  sorry

end OMA.S_mo_40725
