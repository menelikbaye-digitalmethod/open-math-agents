import Mathlib

/-!
# Derived McKay correspondence for `ℤ/2` on `ℂ²`: the object mapping to `ℂ[x,y] ⊗ ρ₁`

Source: https://mathoverflow.net/questions/249374

`G = ℤ/2` acts on `ℂ²` by `-1`. Let `p : Z → ℂ²` be the blow-up of the origin, `f : Z → Y = Z/G`
the quotient (so `Y` is the blow-up of `ℂ²/G` at the singular point) and
`Φ = Rp_* ∘ f^* : D^b(Y) → D^b_G(ℂ²)` the Bridgeland–King–Reid equivalence (`f^*` carries the
trivial `G`-linearisation). The question asks for an explicit object `F ∈ D^b(Y)` with
`Φ(F) ≅ ℂ[x,y] ⊗ ρ₁` (for `ρ₀` one may take `F = 𝒪_Y`).

We state that `F = 𝒪_Y(-1)` works: the pullback of `𝒪_{ℙ¹}(-1)` along `Y = Tot 𝒪_{ℙ¹}(-2) → ℙ¹`,
that is the dual of the tautological line bundle `(f_* 𝒪_Z)^{ρ₁}`. Its image `Φ(𝒪_Y(-1))` is the
`G`-equivariant sheaf `ℂ[x,y] ⊗ ρ₁` placed in degree `0`.

## The model

`Z` is covered by the charts `U₁ = Spec ℂ[x, t]` (with `y = x t`) and `U₂ = Spec ℂ[s, y]` (with
`x = s y`), glued along `U₁ ∩ U₂ = Spec ℂ[x, t, t⁻¹]` by `s = t⁻¹`; `G` acts by `x ↦ -x`,
`y ↦ -y`, `t ↦ t`, `s ↦ s`. Accordingly `Y` is covered by `V₁ = U₁/G = Spec ℂ[x², t]` and
`V₂ = U₂/G = Spec ℂ[s, y²]`, glued along `V₁ ∩ V₂ = Spec ℂ[x², t, t⁻¹]`.

Elements of `ℂ[x, t, t⁻¹]` are elements of `R = AddMonoidAlgebra ℂ (ℕ × ℤ)`, the monomial
`x^i t^j` being `single (i, j) 1`. Inside `R`, `𝒪(U₁) = ℂ[x, t]` consists of the elements with no
monomial `x^i t^j`, `j < 0`, and `𝒪(U₂) = ℂ[t⁻¹, x t]` of those with no monomial `x^i t^j`, `j > i`
(as `s^a y^b = x^b t^(b-a)`).

The line bundle `𝒪_Y(-n)` has a frame `e₁` on `V₁` and a frame `e₂` on `V₂` with `e₁ = t^n e₂` on
`V₁ ∩ V₂`. Hence `f^* 𝒪_Y(-n)` has the pulled back frames `e₁` on `U₁` and `e₂` on `U₂`, with the
same transition function and fixed by `G`. Since `Z` is separated and `ℂ²` is affine,
`Rp_* f^* 𝒪_Y(-n)` is the `G`-equivariant `ℂ[x,y]`-module complex given by the Čech complex
`𝒪(U₁) e₁ ⊕ 𝒪(U₂) e₂ → 𝒪(U₁ ∩ U₂) e₁`, `(g₁ e₁, g₂ e₂) ↦ g₂ e₂ - g₁ e₁ = (t^(-n) g₂ - g₁) e₁`,
where `ℂ[x,y]` acts through `p^* : x ↦ x, y ↦ x t` and `G` acts on the coefficients.
Thus `H⁰ = {g e₁ | g ∈ 𝒪(U₁), t^n g ∈ 𝒪(U₂)}` and `H¹ = 𝒪(U₁ ∩ U₂) / (𝒪(U₁) + t^(-n) 𝒪(U₂))`.

`ℂ[x,y] ⊗ ρ₁` is `ℂ[x,y]` on which the generator of `G` acts by `P ↦ -P(-x, -y)`.
-/

namespace OMA.S_mo_249374

/-- `ℂ[x, t, t⁻¹]`, the coordinate ring of `U₁ ∩ U₂ ⊆ Z`; `x^i t^j` is `single (i, j) 1`. -/
abbrev R := AddMonoidAlgebra ℂ (ℕ × ℤ)

/-- The function `x`. -/
noncomputable def xx : R := AddMonoidAlgebra.single (1, 0) 1

/-- The function `t ^ n` for `n ∈ ℤ`. -/
noncomputable def tpow (n : ℤ) : R := AddMonoidAlgebra.single (0, n) 1

/-- `𝒪(U₁) = ℂ[x, t] ⊆ ℂ[x, t, t⁻¹]`: no monomial `x^i t^j` with `j < 0`. -/
def O₁ : Set R := {g | ∀ (i : ℕ) (j : ℤ), j < 0 → g.coeff (i, j) = 0}

/-- `𝒪(U₂) = ℂ[s, y] = ℂ[t⁻¹, x t] ⊆ ℂ[x, t, t⁻¹]`: no monomial `x^i t^j` with `j > i`. -/
def O₂ : Set R := {g | ∀ (i : ℕ) (j : ℤ), (i : ℤ) < j → g.coeff (i, j) = 0}

/-- The blow-down on functions, `p^* : ℂ[x, y] → ℂ[x, t, t⁻¹]`, `x ↦ x`, `y ↦ x t`. -/
noncomputable def pstar : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] R :=
  MvPolynomial.aeval ![xx, xx * tpow 1]

/-- The generator of `G` acting on `ℂ[x, t, t⁻¹]`: `x ↦ -x`, `t ↦ t`, i.e. the algebra map with
`x^i t^j ↦ (-1)^i x^i t^j`. -/
noncomputable def sigma : R →ₐ[ℂ] R :=
  AddMonoidAlgebra.lift ℂ R (ℕ × ℤ)
    { toFun := fun a =>
        AddMonoidAlgebra.single (Multiplicative.toAdd a) ((-1 : ℂ) ^ (Multiplicative.toAdd a).1)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by simp [AddMonoidAlgebra.single_mul_single, pow_add] }

/-- The generator of `G` acting on `ℂ[x,y] ⊗ ρ₁`: `P ↦ -P(-x, -y)`. -/
noncomputable def rho1 (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  -MvPolynomial.aeval (fun i => -MvPolynomial.X i) P

/-- `H⁰(Z, f^* 𝒪_Y(-n))`, written in the frame `e₁`: the `g ∈ 𝒪(U₁)` such that
`g e₁ = (t^n g) e₂` with `t^n g ∈ 𝒪(U₂)`. -/
def H0 (n : ℤ) : Set R := {g | g ∈ O₁ ∧ tpow n * g ∈ O₂}

/-- `H¹(Z, f^* 𝒪_Y(-n)) = 0`: the Čech differential `(g₁, g₂) ↦ t^(-n) g₂ - g₁` is onto. -/
def H1Vanishes (n : ℤ) : Prop :=
  ∀ h : R, ∃ g₁ ∈ O₁, ∃ g₂ ∈ O₂, h = tpow (-n) * g₂ - g₁

/-- MathOverflow 249374: `Φ(𝒪_Y(-1)) ≅ ℂ[x,y] ⊗ ρ₁`. Namely `H¹(Z, f^* 𝒪_Y(-1)) = 0`, and
`P ↦ x · p^*(P)` is a bijection from `ℂ[x,y]` onto `H⁰(Z, f^* 𝒪_Y(-1))` which is `ℂ[x,y]`-linear
and intertwines the `G`-action `P ↦ -P(-x, -y)` of `ℂ[x,y] ⊗ ρ₁` with the `G`-action on sections. -/
theorem main :
    H1Vanishes 1 ∧
    (∀ P : MvPolynomial (Fin 2) ℂ, xx * pstar P ∈ H0 1) ∧
    (∀ g ∈ H0 1, ∃! P : MvPolynomial (Fin 2) ℂ, xx * pstar P = g) ∧
    (∀ P Q : MvPolynomial (Fin 2) ℂ, xx * pstar (P * Q) = pstar P * (xx * pstar Q)) ∧
    (∀ P : MvPolynomial (Fin 2) ℂ, sigma (xx * pstar P) = xx * pstar (rho1 P)) := by
  sorry

end OMA.S_mo_249374
