import Mathlib

/-!
# Infimum over all vector-valued L^2 spaces

Source: https://mathoverflow.net/questions/66904 (MathOverflow question 66904, CC BY-SA).

Given a real Hilbert space `H` of finite dimension `d` (modeled as `Fin d → ℝ` with the standard
Euclidean inner product), a real Banach space `E`, and an algebraic tensor `τ ∈ H ⊗ E`
(represented by its associated linear map `T : (Fin d → ℝ) →ₗ[ℝ] E`), Matthew Daws asks:
1. Is there an intrinsic characterization of the infimum `α(T)` of the Bochner `L²(μ; E)`-norm of
   `(θ ⊗ ι)(τ)` over all measure spaces `(Ω, μ)` and linear isometries `θ : H ↪ L²(μ)`?
2. Does `α` actually define a norm on `H ⊗ E` (in particular, does the triangle inequality hold)?
3. What happens when `E` is a Hilbert space versus a finite-dimensional `ℓ^∞` space?

Reading choices and formalization:
- A linear isometry `θ : ℝ^d ↪ L²(μ)` is specified by `F : Ω → Fin d → ℝ` (`F ω i = θ(e_i)(ω)`),
  requiring `MemLp (fun ω => F ω i) 2 μ` for every `i` and orthonormality
  `∫ ω, F ω i * F ω j ∂μ = if i = j then 1 else 0` (`IsL2Isometry`). Then
  `((θ ⊗ ι)τ)(ω) = ∑ i, F ω i • T (Pi.single i 1) = T (F ω)`.
- A finite Parseval frame `v : Fin N → Fin d → ℝ` (`IsParsevalFrame`) corresponds to an
  `L²`-isometry into `(Fin N, Measure.count)`. We define `infL2Sq T` as the infimum of
  `∑ k, ‖T (v k)‖ ^ 2` over all finite Parseval frames `v`, and `alpha T = Real.sqrt (infL2Sq T)`.
- The intrinsic dual characterization `dualSupSq T` is the supremum of `M.trace` over all
  symmetric `d × d` real matrices `M` whose quadratic form is majorized by `‖T w‖ ^ 2`:
  `∀ w, ∑ i, ∑ j, M i j * w i * w j ≤ ‖T w‖ ^ 2`.

All five main results are combined in `theorem main`:
1. Exact intrinsic characterization: strong duality `infL2Sq T = dualSupSq T`, universal lower
   bound `infL2Sq T ≤ ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ` over ALL measure-space `L²`-isometries `(Ω, μ, F)`,
   and attainment by a finite Parseval frame (which is a counting-measure `L²`-isometry).
2. Basic properties (`0 ≤ alpha T`, positive homogeneity `alpha (c • T) = |c| * alpha T`,
   injective-norm lower bound and Hilbert-Schmidt upper bound, definiteness `alpha T = 0 ↔ T = 0`)
   and Hilbert-space constancy (when `E` is an inner product space, `∫ ω, ‖T (F ω)‖ ^ 2 ∂μ` is
   independent of `(Ω, μ, F)` and equals `∑ i, ‖T (Pi.single i 1)‖ ^ 2`).
3. Exact attainment of the injective norm on `ℓ^∞_2`: for `T = id : ℝ² → ℓ^∞_2`, `alpha T = 1`.
4. Strict separation from the injective norm on `ℓ^∞_3`: for the Mercedes-Benz 3-frame map
   `mercedesBenzMap : ℝ² → ℓ^∞_3`, the operator/injective norm is `1`, yet
   `infL2Sq mercedesBenzMap = 3 / 2` and `1 < alpha mercedesBenzMap`.
5. Strict failure of the triangle inequality (answering the norm question in the negative):
   on `E = ℓ¹_4` (`WithLp 1 (Fin 4 → ℝ)`), explicit maps `counterexampleT1, counterexampleT2`
   satisfy `alpha counterexampleT1 ≤ √2`, `alpha counterexampleT2 ≤ √2`, and
   `√2 * (1 + √2) ≤ alpha (counterexampleT1 + counterexampleT2)`, hence
   `alpha counterexampleT1 + alpha counterexampleT2 < alpha (counterexampleT1 + counterexampleT2)`.
-/

namespace OMA.S_mo_66904

universe u v

/-- A finite Parseval frame of size `N` in `ℝ^d`: the columns of the `N × d` matrix `v`
are orthonormal in `L²(Fin N, Measure.count)`. -/
def IsParsevalFrame {d N : ℕ} (v : Fin N → Fin d → ℝ) : Prop :=
  ∀ i j : Fin d, ∑ k : Fin N, v k i * v k j = if i = j then 1 else 0

/-- A linear isometry `θ : ℝ^d ↪ L²(μ)` represented by `F ω i = θ(e_i)(ω)`. -/
def IsL2Isometry {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) (F : Ω → Fin d → ℝ) : Prop :=
  (∀ i : Fin d, MeasureTheory.MemLp (fun ω => F ω i) 2 μ) ∧
  (∀ i j : Fin d, ∫ ω, F ω i * F ω j ∂μ = if i = j then 1 else 0)

/-- The infimum of `∑ k, ‖T (v k)‖ ^ 2` over all finite Parseval frames `v` in `ℝ^d`. -/
noncomputable def infL2Sq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) : ℝ :=
  sInf {s : ℝ | ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
    IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖T (v k)‖ ^ 2}

/-- The infimum `α(T)` of the Bochner `L²(μ; E)` norm of `(θ ⊗ ι)τ`. -/
noncomputable def alpha {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) : ℝ :=
  Real.sqrt (infL2Sq T)

/-- Intrinsic quadratic-majorant / SDP dual characterization: the supremum of `tr(M)` over
symmetric `d × d` real matrices `M` with `wᵀ M w ≤ ‖T w‖ ^ 2` for all `w ∈ ℝ^d`. -/
noncomputable def dualSupSq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) : ℝ :=
  sSup {t : ℝ | ∃ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm ∧
    (∀ w : Fin d → ℝ, ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j ≤ ‖T w‖ ^ 2) ∧
    t = M.trace}

/-- The Mercedes-Benz 3-frame map `ℝ² → ℓ^∞_3`. -/
noncomputable def mercedesBenzMap : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun w := ![w 0, -(1 / 2) * w 0 + (Real.sqrt 3 / 2) * w 1,
    -(1 / 2) * w 0 - (Real.sqrt 3 / 2) * w 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- First summand in the `ℓ¹_4` counterexample to the triangle inequality for `alpha`. -/
noncomputable def counterexampleT1 : (Fin 2 → ℝ) →ₗ[ℝ] WithLp 1 (Fin 4 → ℝ) where
  toFun w := WithLp.toLp 1 ![w 0, w 1, 0, 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- Second summand in the `ℓ¹_4` counterexample to the triangle inequality for `alpha`. -/
noncomputable def counterexampleT2 : (Fin 2 → ℝ) →ₗ[ℝ] WithLp 1 (Fin 4 → ℝ) where
  toFun w := WithLp.toLp 1 ![0, 0, (w 0 + w 1) / Real.sqrt 2, (w 0 - w 1) / Real.sqrt 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

theorem main :
    (∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (T : (Fin d → ℝ) →ₗ[ℝ] E),
      infL2Sq T = dualSupSq T ∧
      (∀ {Ω : Type v} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        (F : Ω → Fin d → ℝ), IsL2Isometry μ F →
          infL2Sq T ≤ ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ) ∧
      (∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
        IsParsevalFrame v ∧
        IsL2Isometry MeasureTheory.Measure.count v ∧
        ∑ k : Fin N, ‖T (v k)‖ ^ 2 = infL2Sq T ∧
        ∫ k, ‖T (v k)‖ ^ 2 ∂MeasureTheory.Measure.count = infL2Sq T)) ∧
    (∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (T : (Fin d → ℝ) →ₗ[ℝ] E),
      0 ≤ alpha T ∧
      (∀ c : ℝ, alpha (c • T) = |c| * alpha T) ∧
      (∀ w : Fin d → ℝ, ‖T w‖ ≤ alpha T * Real.sqrt (∑ i : Fin d, (w i) ^ 2)) ∧
      alpha T ≤ Real.sqrt (∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2) ∧
      (alpha T = 0 ↔ T = 0)) ∧
    (∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (T : (Fin d → ℝ) →ₗ[ℝ] E),
      infL2Sq T = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2 ∧
      (∀ {Ω : Type v} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        (F : Ω → Fin d → ℝ), IsL2Isometry μ F →
          ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2)) ∧
    (alpha (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 1) ∧
    ((∀ w : Fin 2 → ℝ, ‖mercedesBenzMap w‖ ≤ Real.sqrt (w 0 ^ 2 + w 1 ^ 2)) ∧
      ‖mercedesBenzMap ![1, 0]‖ = 1 ∧
      infL2Sq mercedesBenzMap = 3 / 2 ∧
      1 < alpha mercedesBenzMap) ∧
    (alpha counterexampleT1 ≤ Real.sqrt 2 ∧
      alpha counterexampleT2 ≤ Real.sqrt 2 ∧
      Real.sqrt 2 * (1 + Real.sqrt 2) ≤ alpha (counterexampleT1 + counterexampleT2) ∧
      alpha counterexampleT1 + alpha counterexampleT2 <
        alpha (counterexampleT1 + counterexampleT2)) := by
  sorry

end OMA.S_mo_66904
