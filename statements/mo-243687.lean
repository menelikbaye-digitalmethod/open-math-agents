import Mathlib

/-!
# Uniform sampling from the ordered weighted simplex and marginal distribution of x₁

Source: https://mathoverflow.net/questions/243687

Given `D = n + 1 ≥ 2` and positive weights `a : Fin (n + 1) → ℝ`, consider the ordered
weighted simplex
  `X a = {x : Fin (n + 1) → ℝ | (∀ i, 0 ≤ x i) ∧ Antitone x ∧ ∑ i, a i * x i = 1}`.
Let `A_k = ∑_{i ≤ k} a_i` be the partial weight sums (`partialWeightSum a k`).

This theorem formalizes the complete constructive and distributional answer to MO 243687:
1. **Invertible linear bijection from the standard simplex (`sampleMap a : stdSimplex ≃ X a`):**
   The linear map `(sampleMap a z) i = ∑_{k ≥ i} z k / A_k` is a linear isomorphism of
   `ℝ^{n+1}` (with explicit linear inverse `invSampleMap a`), maps `stdSimplex (n + 1)`
   bijectively onto `X a` (so pushing forward the uniform distribution on the standard
   `n`-simplex yields the uniform distribution on `X a`), and `x₁ = (sampleMap a z) 0`
   ranges exactly over `[1 / A_n, 1 / A_0]` with both endpoints attained.
2. **Exact closed-form tail probability and CDF of `x₁` (Ali / divided-difference formula):**
   For any `n ≥ 1`, any injective `c : Fin (n + 1) → ℝ`, and any `t : ℝ`,
     `n! * vol({u ∈ Δ_n | t < ∑_{k<n} c_k u_k + c_n (1 - ∑ u)})`
     `= ∑_{k : Fin (n + 1)} (max (c_k - t) 0)^n / ∏_{j ≠ k} (c_k - c_j)`.
   Specializing to `c_k = A_k⁻¹` gives the exact CDF `ℙ(x₁ ≤ t)` on `X a`.
3. **Exact simplex volume and mean of `x₁`:**
   `vol(Δ_n) = 1 / n!` for all `n`, and the uniform expectation of `x₁` on `X a` is
   `𝔼[x₁] = (1 / (n + 1)) * ∑_k A_k⁻¹`.
-/

namespace OMA.S_mo_243687

/-- The ordered weighted simplex `X a` in `ℝ^D`. -/
def orderedWeightedSimplex {D : ℕ} (a : Fin D → ℝ) : Set (Fin D → ℝ) :=
  {x | (∀ i : Fin D, 0 ≤ x i) ∧ Antitone x ∧ ∑ i : Fin D, a i * x i = 1}

/-- The partial weight sum `A_k = ∑_{i ≤ k} a_i`. -/
def partialWeightSum {D : ℕ} (a : Fin D → ℝ) (k : Fin D) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin D => i ≤ k), a i

/-- The standard `(D - 1)`-simplex embedded in `ℝ^D`. -/
def stdSimplex (D : ℕ) : Set (Fin D → ℝ) :=
  {z | (∀ k : Fin D, 0 ≤ z k) ∧ ∑ k : Fin D, z k = 1}

/-- The standard `n`-dimensional Euclidean simplex `Δ_n ⊆ ℝ^n`. -/
def euclidSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {u | (∀ k : Fin n, 0 ≤ u k) ∧ ∑ k : Fin n, u k ≤ 1}

/-- The linear sampling map from the standard simplex onto the ordered weighted simplex. -/
noncomputable def sampleMap {D : ℕ} (a : Fin D → ℝ) : (Fin D → ℝ) →ₗ[ℝ] (Fin D → ℝ) where
  toFun z i := ∑ k ∈ Finset.univ.filter (fun k : Fin D => i ≤ k), z k / partialWeightSum a k
  map_add' z₁ z₂ := by
    ext i
    simp only [Pi.add_apply, add_div, Finset.sum_add_distrib]
  map_smul' c z := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc, Finset.mul_sum]

/-- The explicit linear inverse of `sampleMap a`. -/
def invSampleMap {D : ℕ} (a : Fin D → ℝ) : (Fin D → ℝ) →ₗ[ℝ] (Fin D → ℝ) where
  toFun x k := partialWeightSum a k * (if h : k.1 + 1 < D then x k - x ⟨k.1 + 1, h⟩ else x k)
  map_add' x₁ x₂ := by
    ext k
    dsimp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext k
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- A weighted linear combination `∑ c_k z_k` expressed in the `n`-dimensional simplex coordinates
`u ∈ Δ_n`, where `z_k = u_k` for `k < n` and `z_n = 1 - ∑ u`. -/
def simplexLinear {n : ℕ} (c : Fin (n + 1) → ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, c k.castSucc * u k + c (Fin.last n) * (1 - ∑ k : Fin n, u k)

theorem main :
    -- (1) Invertible linear bijection stdSimplex (n + 1) ≃ orderedWeightedSimplex a and range of x₁
    (∀ (n : ℕ), 1 ≤ n → ∀ (a : Fin (n + 1) → ℝ), (∀ i, 0 < a i) →
      (∀ z, invSampleMap a (sampleMap a z) = z) ∧
      (∀ x, sampleMap a (invSampleMap a x) = x) ∧
      Set.BijOn (sampleMap a) (stdSimplex (n + 1)) (orderedWeightedSimplex a) ∧
      (∀ z ∈ stdSimplex (n + 1),
        (partialWeightSum a (Fin.last n))⁻¹ ≤ sampleMap a z 0 ∧
        sampleMap a z 0 ≤ (partialWeightSum a 0)⁻¹) ∧
      (∃ z ∈ stdSimplex (n + 1), sampleMap a z 0 = (partialWeightSum a (Fin.last n))⁻¹) ∧
      (∃ z ∈ stdSimplex (n + 1), sampleMap a z 0 = (partialWeightSum a 0)⁻¹)) ∧
    -- (2a) General Ali / divided-difference tail formula for distinct-weighted sums on Δ_n
    (∀ (n : ℕ), 1 ≤ n → ∀ (c : Fin (n + 1) → ℝ), Function.Injective c → ∀ (t : ℝ),
      (n.factorial : ℝ) *
          (MeasureTheory.volume
            (euclidSimplex n ∩ {u : Fin n → ℝ | t < simplexLinear c u})).toReal =
        ∑ k : Fin (n + 1),
          (max (c k - t) 0) ^ n / ∏ j ∈ Finset.univ.erase k, (c k - c j)) ∧
    -- (2b) Exact CDF of x₁ on the ordered weighted simplex X a
    (∀ (n : ℕ), 1 ≤ n → ∀ (a : Fin (n + 1) → ℝ), (∀ i, 0 < a i) → ∀ (t : ℝ),
      (MeasureTheory.volume
          (euclidSimplex n ∩
            {u : Fin n → ℝ |
              simplexLinear (fun k => (partialWeightSum a k)⁻¹) u ≤ t})).toReal /
          (MeasureTheory.volume (euclidSimplex n)).toReal =
        1 - ∑ k : Fin (n + 1),
          (max ((partialWeightSum a k)⁻¹ - t) 0) ^ n /
            ∏ j ∈ Finset.univ.erase k,
              ((partialWeightSum a k)⁻¹ - (partialWeightSum a j)⁻¹)) ∧
    -- (3) Exact volume of Δ_n and exact uniform mean of x₁
    ((∀ n : ℕ, (MeasureTheory.volume (euclidSimplex n)).toReal = 1 / (n.factorial : ℝ)) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (a : Fin (n + 1) → ℝ), (∀ i, 0 < a i) →
        (n.factorial : ℝ) *
            ∫ u in euclidSimplex n,
              simplexLinear (fun k => (partialWeightSum a k)⁻¹) u =
          (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), (partialWeightSum a k)⁻¹)) := by
  sorry

end OMA.S_mo_243687
