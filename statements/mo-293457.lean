import Mathlib

/-!
# Expectation of a function evaluated on a random walk in a group

Source: https://mathoverflow.net/questions/293457
Problem and answer (#293464) on MathOverflow (CC BY-SA 4.0).

Let `G` be a finite group, `Q : G → ℝ` a probability measure on `G` that is a class function
(`Q (h * g * h⁻¹) = Q g`), `Q^{*k}` the `k`-fold convolution of `Q` with itself (`Q^{*0} = δ₁`,
`Q^{*(k+1)}(x) = ∑ y, Q^{*k}(y) * Q(y⁻¹ * x)`), and `U(g) = 1 / |G|` the uniform probability
measure on `G`.

For any class function `f : G → ℂ` given as a finite linear combination of characters of
irreducible finite-dimensional complex representations `ρ_i` of `G`,
`f(g) = ∑ i, a_i * χ_{ρ_i}(g)`, we formalize the Berestycki–Kozma / MO #293464 results:
1. For every irreducible finite-dimensional complex representation `ρ`, the Fourier operator
   `A_{ρ,Q} = ∑ g, Q(g) • ρ(g)` is a scalar operator `λ_{ρ,Q} • id` with
   `λ_{ρ,Q} = (dim_ℂ V)⁻¹ * ∑ g, Q(g) * χ_ρ(g)`, convolution becomes operator power
   `A_{ρ,Q^{*k}} = λ_{ρ,Q}^k • id`, trivial representations cancel `Q^{*k} - U`, nontrivial
   representations have zero mean under `U`, and `‖λ_{ρ,Q}‖ ≤ 1`.
2. Exact Fourier/character expectation identity and sharp upper bound:
   `∑ g, f(g) * (Q^{*k}(g) - U(g)) = ∑_{i nontrivial} a_i * λ_{ρ_i, Q}^k * dim_ℂ V_i`,
   and
   `‖∑ g, f(g) * (Q^{*k}(g) - U(g))‖ ≤ ∑_{i nontrivial} ‖a_i‖ * ‖λ_{ρ_i, Q}‖^k * dim_ℂ V_i`.
3. Conjugacy-class specialization: when `Q` is the uniform probability measure supported on
   the conjugacy class of `c ∈ G`, `λ_{ρ,Q} = χ_ρ(c) / dim_ℂ V`.
-/

namespace OMA.S_mo_293457

open scoped Classical

/-- A real-valued function on a finite group is a probability measure if it is nonnegative
and sums to `1`. -/
def IsProbMeasure {G : Type} [Fintype G] (Q : G → ℝ) : Prop :=
  (∀ g : G, 0 ≤ Q g) ∧ ∑ g : G, Q g = 1

/-- A function on a group is a class function if it is invariant under conjugation. -/
def IsClassFunction {G : Type} [Group G] {α : Type*} (f : G → α) : Prop :=
  ∀ g h : G, f (h * g * h⁻¹) = f g

/-- Convolution of two real-valued functions on a finite group:
`(P * Q)(x) = ∑ y, P(y) * Q(y⁻¹ * x)`. -/
def conv {G : Type} [Group G] [Fintype G] (P Q : G → ℝ) (x : G) : ℝ :=
  ∑ y : G, P y * Q (y⁻¹ * x)

/-- The `k`-fold convolution power `Q^{*k}` on a finite group, with `Q^{*0} = δ₁`. -/
noncomputable def convPow {G : Type} [Group G] [Fintype G] (Q : G → ℝ) : ℕ → G → ℝ
  | 0, x => if x = 1 then 1 else 0
  | k + 1, x => conv (convPow Q k) Q x

/-- The uniform probability measure `U(g) = 1 / |G|` on a finite group `G`. -/
noncomputable def uniformMeasure (G : Type) [Fintype G] : G → ℝ :=
  fun _ => (Fintype.card G : ℝ)⁻¹

/-- A complex representation `ρ : G →* (V →ₗ[ℂ] V)` is irreducible if `V` is nontrivial and
the only `G`-invariant `ℂ`-submodules of `V` are `⊥` and `⊤`. -/
def IsIrreducible {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ g : G, W.map (ρ g) ≤ W) → W = ⊥ ∨ W = ⊤

/-- A representation `ρ` is trivial if every group element acts as the identity. -/
def IsTrivialRep {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) : Prop :=
  ∀ g : G, ρ g = LinearMap.id

/-- The character `χ_ρ(g) = Tr(ρ(g))` of a finite-dimensional complex representation. -/
noncomputable def character {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (g : G) : ℂ :=
  LinearMap.trace ℂ V (ρ g)

/-- The Fourier operator `A_{ρ,Q} = ∑ g, Q(g) • ρ(g)` of a measure `Q` at representation `ρ`. -/
noncomputable def fourierOp {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (Q : G → ℝ) : V →ₗ[ℂ] V :=
  ∑ g : G, (Q g : ℂ) • ρ g

/-- The scalar eigenvalue `λ_{ρ,Q} = (dim_ℂ V)⁻¹ * ∑ g, Q(g) * χ_ρ(g)`. -/
noncomputable def fourierEigenvalue {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (ρ : G →* (V →ₗ[ℂ] V)) (Q : G → ℝ) : ℂ :=
  (Module.finrank ℂ V : ℂ)⁻¹ * ∑ g : G, (Q g : ℂ) * character ρ g

/-- The conjugacy class of `c` in a finite group `G`. -/
noncomputable def conjClass {G : Type} [Group G] [Fintype G] (c : G) : Finset G :=
  Finset.univ.filter (fun g => ∃ h : G, h * c * h⁻¹ = g)

/-- The uniform probability measure supported on the conjugacy class of `c`. -/
noncomputable def conjClassMeasure {G : Type} [Group G] [Fintype G] (c : G) : G → ℝ :=
  fun g => if g ∈ conjClass c then ((conjClass c).card : ℝ)⁻¹ else 0

theorem main :
    ∀ (G : Type) [Group G] [Fintype G],
      (∀ (Q : G → ℝ), IsProbMeasure Q → IsClassFunction Q →
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (ρ : G →* (V →ₗ[ℂ] V)), IsIrreducible ρ →
          fourierOp ρ Q = fourierEigenvalue ρ Q • LinearMap.id ∧
          (∀ k : ℕ, fourierOp ρ (convPow Q k) = (fourierEigenvalue ρ Q) ^ k • LinearMap.id) ∧
          (∀ k : ℕ, ∑ g : G, character ρ g * (convPow Q k g : ℂ) =
            (fourierEigenvalue ρ Q) ^ k * (Module.finrank ℂ V : ℂ)) ∧
          (IsTrivialRep ρ → ∀ k : ℕ,
            ∑ g : G, character ρ g * ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ) = 0) ∧
          (¬ IsTrivialRep ρ →
            ∑ g : G, character ρ g * (uniformMeasure G g : ℂ) = 0) ∧
          ‖fourierEigenvalue ρ Q‖ ≤ 1) ∧
      (∀ (Q : G → ℝ), IsProbMeasure Q → IsClassFunction Q →
        ∀ (I : Type) [Fintype I]
          (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
          [∀ i, FiniteDimensional ℂ (V i)]
          (ρ : ∀ i, G →* (V i →ₗ[ℂ] V i)), (∀ i, IsIrreducible (ρ i)) →
        ∀ (a : I → ℂ) (f : G → ℂ),
          (∀ g : G, f g = ∑ i : I, a i * character (ρ i) g) →
        ∀ k : ℕ,
          (∑ g : G, f g * ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ) =
            ∑ i ∈ Finset.univ.filter (fun i => ¬ IsTrivialRep (ρ i)),
              a i * (fourierEigenvalue (ρ i) Q) ^ k * (Module.finrank ℂ (V i) : ℂ)) ∧
          (‖∑ g : G, f g * ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ)‖ ≤
            ∑ i ∈ Finset.univ.filter (fun i => ¬ IsTrivialRep (ρ i)),
              ‖a i‖ * ‖fourierEigenvalue (ρ i) Q‖ ^ k * (Module.finrank ℂ (V i) : ℝ))) ∧
      (∀ (c : G) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (ρ : G →* (V →ₗ[ℂ] V)), IsIrreducible ρ →
          IsProbMeasure (conjClassMeasure c) ∧
          IsClassFunction (conjClassMeasure c) ∧
          fourierEigenvalue ρ (conjClassMeasure c) =
            character ρ c / (Module.finrank ℂ V : ℂ)) := by
  sorry

end OMA.S_mo_293457
