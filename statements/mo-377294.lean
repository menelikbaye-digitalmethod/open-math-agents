import Mathlib

/-!
# Restricted tangent bundle of a general morphism `ℙ¹ → G/P`: the proposed formula fails

Source: https://mathoverflow.net/questions/377294

For `X = G/P` and a general morphism `f : ℙ¹ → X` of degree `d`, the question proposes
`f^* T_X ≅ ⊕_{α ∈ R⁻ \ R_P⁻} 𝒪(⟨d, α⟩)` (one summand for each root of `𝔤/𝔭`) and asks how to
prove it. The answer is no. Take `G = SL₃`, `X = ℙ² = G/P` (`P` the stabiliser of a line) and
`d = 2`. A general morphism of degree `2` is an isomorphism onto a smooth conic, and up to
automorphisms of `ℙ¹` and of `ℙ²` (which do not change the splitting type of `f^* T_{ℙ²}`) it is
the conic `f [s : t] = [s² : s t : t²]`. This is also the `SL₂(x)`-orbit of the base point for
the principal nilpotent `x = x_{α₁} + x_{α₂}`, as in the question. The roots of `𝔤/𝔭` are
`α₁` and `α₁ + α₂`. Pairing them with the conic class `2 α₁^∨`, or with `h = 2ρ^∨` from the
`𝔰𝔩₂`-triple of `x`, the formula predicts `𝒪(2) ⊕ 𝒪(4)`. We show that
`f^* T_{ℙ²} ≅ 𝒪(3) ⊕ 𝒪(3)`, and that `(3, 3)` is its only splitting type.

## The model

`ℙ¹` is covered by `U₀ = {s ≠ 0}` with coordinate `u = t/s` and `U_∞ = {t ≠ 0}` with coordinate
`u⁻¹ = s/t`, glued along `U₀ ∩ U_∞ = Spec ℂ[u, u⁻¹]`. Inside `ℂ[u, u⁻¹]`
(`LaurentPolynomial ℂ`, the monomial `u^n` being `T n`) the ring `𝒪(U₀) = ℂ[u]` consists of the
elements with no monomial `u^n`, `n < 0`, and `𝒪(U_∞) = ℂ[u⁻¹]` of those with no monomial `u^n`,
`n > 0`.

A rank `r` vector bundle `E` on `ℙ¹` with a frame `e⁰` on `U₀` and a frame `e^∞` on `U_∞` is
determined by its transition matrix `g` on `U₀ ∩ U_∞`, defined by `e⁰_j = ∑_i g i j • e^∞_i`:
a section `∑_j p_j e⁰_j` over `U₀` (`p_j ∈ ℂ[u]`) equals `∑_i q_i e^∞_i` with `q = g p`.
For `𝒪(a)` (sections are the forms of degree `a` in `s, t`) with frames `s^a` on `U₀` and `t^a`
on `U_∞` we have `s^a = u^(-a) t^a`, so the transition matrix is `T (-a)`, and its global
sections are the `p ∈ ℂ[u]` with `u^(-a) p ∈ ℂ[u⁻¹]`, i.e. the polynomials of degree at most
`a`. Changing the frames by
`A ∈ GL_r(ℂ[u])` on `U₀` and `B ∈ GL_r(ℂ[u⁻¹])` on `U_∞` changes `g` to `B g A`. Hence
`E ≅ 𝒪(a₁) ⊕ ... ⊕ 𝒪(a_r)` if and only if `g = B * diag(T (-a₁), ..., T (-a_r)) * A` with
`B ∈ GL_r(ℂ[u⁻¹])` and `A ∈ GL_r(ℂ[u])`. (For instance the tangent bundle of `ℙ¹`, with the
frames `∂/∂u` and `∂/∂(u⁻¹)`, has `g = d(u⁻¹)/du = -u⁻²`, which is the splitting type `(2)`.)

For `E = f^* T_{ℙ²}`: `f(U₀)` lies in the chart `{x₀ ≠ 0}` of `ℙ²` with coordinates
`(y₁, y₂) = (x₁/x₀, x₂/x₀)`, where `f` is `(y₁, y₂) = (u, u²)`; `f(U_∞)` lies in the chart
`{x₂ ≠ 0}` with coordinates `(z₀, z₁) = (x₀/x₂, x₁/x₂) = (1/y₂, y₁/y₂)`. We use the frames
`∂/∂y₁, ∂/∂y₂` on `U₀` and `∂/∂z₀, ∂/∂z₁` on `U_∞`. Since `∂/∂y_j = ∑_i (∂z_i/∂y_j) ∂/∂z_i`, the
transition matrix is the Jacobian `(∂z_i/∂y_j) = !![0, -1/y₂²; 1/y₂, -y₁/y₂²]` evaluated at
`(y₁, y₂) = (u, u²)`; this is `jac` below.
-/

namespace OMA.S_mo_377294

open LaurentPolynomial

/-- `ℂ[u, u⁻¹]`, the coordinate ring of `U₀ ∩ U_∞ ⊆ ℙ¹`; `u^n` is `T n`. -/
abbrev L := LaurentPolynomial ℂ

/-- `𝒪(U₀) = ℂ[u] ⊆ ℂ[u, u⁻¹]`: no monomial `u^n` with `n < 0`. -/
def PolU : Set L := {g | ∀ n : ℤ, n < 0 → g.coeff n = 0}

/-- `𝒪(U_∞) = ℂ[u⁻¹] ⊆ ℂ[u, u⁻¹]`: no monomial `u^n` with `n > 0`. -/
def PolUinv : Set L := {g | ∀ n : ℤ, 0 < n → g.coeff n = 0}

/-- `M` lies in `GL_r(S)`: its entries lie in `S` and it has a two-sided inverse whose entries
lie in `S`. -/
def IsInvertibleOver {r : ℕ} (S : Set L) (M : Matrix (Fin r) (Fin r) L) : Prop :=
  (∀ i j, M i j ∈ S) ∧
    ∃ N : Matrix (Fin r) (Fin r) L, (∀ i j, N i j ∈ S) ∧ M * N = 1 ∧ N * M = 1

/-- The vector bundle on `ℙ¹` with transition matrix `g` is isomorphic to
`𝒪(a 0) ⊕ ... ⊕ 𝒪(a (r - 1))`: `g = B * diag(u^(-a i)) * A` with `B ∈ GL_r(ℂ[u⁻¹])` and
`A ∈ GL_r(ℂ[u])`. -/
def IsSplitType {r : ℕ} (g : Matrix (Fin r) (Fin r) L) (a : Fin r → ℤ) : Prop :=
  ∃ B A : Matrix (Fin r) (Fin r) L, IsInvertibleOver PolUinv B ∧ IsInvertibleOver PolU A ∧
    g = B * Matrix.diagonal (fun i => T (-a i)) * A

/-- The transition matrix of `f^* T_{ℙ²}` for the conic `f [s : t] = [s² : s t : t²]`: the
Jacobian `!![0, -1/y₂²; 1/y₂, -y₁/y₂²]` of the chart change `(y₁, y₂) ↦ (1/y₂, y₁/y₂)`,
evaluated at `y₁ = u`, `y₂ = u²`. -/
noncomputable def jac : Matrix (Fin 2) (Fin 2) L :=
  let y₁ : L := T 1
  let y₂inv : L := T (-2)
  !![0, -y₂inv ^ 2; y₂inv, -y₁ * y₂inv ^ 2]

/-- For the general conic `f : ℙ¹ → ℙ²`, `f^* T_{ℙ²} ≅ 𝒪(3) ⊕ 𝒪(3)`, and this is its only
splitting type. In particular `f^* T_{ℙ²}` is not `𝒪(2) ⊕ 𝒪(4)` (in either order), which is what
the proposed formula `⊕_α 𝒪(⟨d, α⟩)` gives, so that formula is false. -/
theorem main : ∀ a : Fin 2 → ℤ, IsSplitType jac a ↔ a = ![3, 3] := by
  sorry

end OMA.S_mo_377294
