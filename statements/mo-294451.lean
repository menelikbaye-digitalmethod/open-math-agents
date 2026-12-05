import Mathlib

/-!
# Truncating by the conductor along a Bernstein component of `PGL₂` (MathOverflow 294451)

Question 2 of the post: let `φ` be a function on the unitary dual of `PGL₂(F)`, `(M, δ)` a
Bernstein component, and assume that `φ_{M,δ} : χ ↦ φ(ind_M^G(δ ⊗ χ))` (on the unramified unitary
characters `χ` of `M`) is continuous outside a Plancherel-null set (property `(⋆)`). Let `φ^c`
be `φ` on the representations of conductor `c` and `0` elsewhere. Does `φ^c_{M,δ}` still
satisfy `(⋆)`?

Answer: yes. The local setting is a non-archimedean local field `F` (a completion of the number
field at a finite place) with uniformiser `ϖ`.

* For `PGL₂` the unramified characters of `M = G` form a finite group (`1` and the unramified
  quadratic character of the determinant), so on the components with `M = G` (twists of
  supercuspidals or of Steinberg) every function satisfies `(⋆)`. The only components with a
  continuous parameter are the principal series ones: `M = T`, the diagonal torus modulo the
  centre, identified with `Fˣ` by `diag(a, d) ↦ a / d`, and `δ = μ` a unitary character of `Fˣ`.
  That case is `main`.
* The unramified unitary characters of `T` are `x ↦ |x|^{i s}`, `s ∈ ℝ`. The map
  `s ↦ |·|^{i s}` is a covering of the circle of these characters, and the Plancherel measure of
  the component has a density that is positive outside finitely many points, so its null sets
  correspond to Lebesgue-null sets of `s`. Thus `(⋆)` reads `ContinuousOffNull` below.
* `Ind μ s` is the smooth normalised induction `ind_T^G(μ ⊗ |·|^{i s})`, realised as usual in
  functions `f : GL₂(F) → ℂ` with `f (b g) = μ(a/d) |a/d|^{1/2 + i s} f g` for upper triangular
  `b = (a, *; 0, d)`, which are right invariant under some neighbourhood of `1`; `G` acts by
  right translation. Its central character is trivial, so it is a representation of `PGL₂(F)`.
  The factor `|a/d|^{1/2}` is the square root of the modulus character for the normalised
  absolute value of `F`.
* `conductor ϖ V` is the conductor exponent `a(π)` (Casselman): the least `n` such that `V`
  has a nonzero vector fixed by `K₁(𝔭ⁿ) = {k ∈ GL₂(𝒪) : k₁₀ ≡ 0, k₁₁ ≡ 1 mod 𝔭ⁿ}`, acting
  by right translation.
* `φ` is allowed to be any function of the representation (here: of the subspace realising
  it); a function on the unitary dual gives such a `φ`, so this is at least as strong as the
  question asked.
-/

namespace OMA.S_mo_294451

open MeasureTheory

/-- `GL₂(F)`. -/
abbrev G (F : Type*) [NontriviallyNormedField F] : Type _ := GL (Fin 2) F

open Classical in
/-- The character `x ↦ μ(x) |x|^{1/2 + i s}` of `Fˣ` (extended by `0` at `0`); applied to `a / d`
it is the inducing character of the diagonal torus times the square root of the modulus
character of the Borel subgroup. -/
noncomputable def torusChar {F : Type*} [NontriviallyNormedField F] (μ : Fˣ →* ℂˣ) (s : ℝ)
    (x : F) : ℂ :=
  if h : x = 0 then 0 else
    ((μ (Units.mk0 x h) : ℂˣ) : ℂ) *
      Complex.exp (((1 : ℂ) / 2 + (s : ℂ) * Complex.I) * ((Real.log ‖x‖ : ℝ) : ℂ))

/-- A function on `GL₂(F)` is smooth if it is right invariant under a neighbourhood of `1`. -/
def IsSmooth {F : Type*} [NontriviallyNormedField F] (f : G F → ℂ) : Prop :=
  ∃ U : Set (G F), IsOpen U ∧ (1 : G F) ∈ U ∧ ∀ u ∈ U, ∀ g : G F, f (g * u) = f g

/-- The principal series `ind_T^G(μ ⊗ |·|^{i s})` of `PGL₂(F)` (smooth normalised induction from
the upper triangular Borel subgroup). -/
noncomputable def Ind {F : Type*} [NontriviallyNormedField F] (μ : Fˣ →* ℂˣ) (s : ℝ) :
    Submodule ℂ (G F → ℂ) where
  carrier := {f | IsSmooth f ∧ ∀ b g : G F, (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
      f (b * g) = torusChar μ s ((b : Matrix (Fin 2) (Fin 2) F) 0 0 /
        (b : Matrix (Fin 2) (Fin 2) F) 1 1) * f g}
  add_mem' := by
    rintro f₁ f₂ ⟨⟨U₁, hU₁, h1₁, hf₁⟩, hb₁⟩ ⟨⟨U₂, hU₂, h1₂, hf₂⟩, hb₂⟩
    refine ⟨⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨h1₁, h1₂⟩, fun u hu g => ?_⟩, fun b g hb => ?_⟩
    · simp [hf₁ u hu.1 g, hf₂ u hu.2 g]
    · simp [hb₁ b g hb, hb₂ b g hb, mul_add]
  zero_mem' := ⟨⟨Set.univ, isOpen_univ, trivial, fun _ _ _ => rfl⟩, fun _ _ _ => by simp⟩
  smul_mem' := by
    rintro c f ⟨⟨U, hU, h1, hf⟩, hb⟩
    refine ⟨⟨U, hU, h1, fun u hu g => ?_⟩, fun b g hbb => ?_⟩
    · simp [hf u hu g]
    · simp only [Pi.smul_apply, smul_eq_mul, hb b g hbb]
      ring

/-- `K₁(𝔭ⁿ) = {k ∈ GL₂(𝒪) : k₁₀ ∈ 𝔭ⁿ, k₁₁ - 1 ∈ 𝔭ⁿ}`, where `𝔭 = ϖ 𝒪`; membership in `GL₂(𝒪)`
means that `k` and `k⁻¹` have integral entries. -/
def K1 {F : Type*} [NontriviallyNormedField F] (ϖ : F) (n : ℕ) : Set (G F) :=
  {k | (∀ i j, ‖(k : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1) ∧
    (∀ i j, ‖((k⁻¹ : G F) : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1) ∧
    ‖(k : Matrix (Fin 2) (Fin 2) F) 1 0‖ ≤ ‖ϖ‖ ^ n ∧
    ‖(k : Matrix (Fin 2) (Fin 2) F) 1 1 - 1‖ ≤ ‖ϖ‖ ^ n}

/-- The conductor exponent of a representation realised in functions on `GL₂(F)` with right
translation: the least `n` with a nonzero `K₁(𝔭ⁿ)`-fixed vector. -/
noncomputable def conductor {F : Type*} [NontriviallyNormedField F] (ϖ : F)
    (V : Submodule ℂ (G F → ℂ)) : ℕ :=
  sInf {n : ℕ | ∃ f ∈ V, f ≠ 0 ∧ ∀ k ∈ K1 ϖ n, ∀ g : G F, f (g * k) = f g}

/-- `φ^c`: equal to `φ` on the representations of conductor `c`, and `0` elsewhere. -/
noncomputable def truncate {F : Type*} [NontriviallyNormedField F] (ϖ : F)
    (φ : Submodule ℂ (G F → ℂ) → ℂ) (c : ℕ) (V : Submodule ℂ (G F → ℂ)) : ℂ :=
  if conductor ϖ V = c then φ V else 0

/-- Property `(⋆)`: continuous outside a null set of the parameter `s`. -/
def ContinuousOffNull (h : ℝ → ℂ) : Prop :=
  ∃ N : Set ℝ, volume N = 0 ∧ ∀ s ∉ N, ContinuousAt h s

/-- Question 2, answered yes: if `φ_{T,μ} : s ↦ φ (ind(μ ⊗ |·|^{i s}))` is continuous outside a
null set, then so is `φ^c_{T,μ}` for every conductor `c`. -/
theorem main :
    ∀ (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F] (ϖ : F) (hϖ : 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1) (hdisc : ∀ x : F, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ‖ϖ‖ ^ m) (μ : Fˣ →* ℂˣ) (hμc : Continuous μ) (hμu : ∀ x, ‖((μ x : ℂˣ) : ℂ)‖ = 1) (φ : Submodule ℂ (G F → ℂ) → ℂ) (c : ℕ) (hφ : ContinuousOffNull (fun s => φ (Ind μ s))),
     
    ContinuousOffNull (fun s => truncate ϖ φ c (Ind μ s)) := by
  sorry

end OMA.S_mo_294451
