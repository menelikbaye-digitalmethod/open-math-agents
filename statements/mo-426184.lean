import Mathlib

/-!
# Spectral norm and exact spectrum of the covariance matrix of randomly mixed Gaussians

Let `n >= 2` and `m >= 1` be integers, and let `x = (x_1, ..., x_n)` have independent `N(0, 1)`
coordinates. For each `k` in `{1, ..., m}`, independently of `x` and of all other coordinates,
sample a 2-element subset `{i_k, j_k}` of `{1, ..., n}` uniformly without replacement, sample
`t_k` uniformly from `[0, 1]` independently of everything else, and set
`x'_k = t_k x_{i_k} + (1 - t_k) x_{j_k}`.

Since `t_k` and `1 - t_k` have the same law `U([0, 1])`, ordering the sampled 2-element subset as
`i_k = min {i_k, j_k}` and `j_k = max {i_k, j_k}` gives the exact distribution of `x'`.
The covariance matrix `Sigma'` of `x'` is explicitly
`Sigma'_{k, l} = 2/3` for `k = l` and `Sigma'_{k, l} = 1/n` for `k != l`,
so its exact largest eigenvalue is `lambda_max(Sigma') = 2/3 + (m - 1)/n` for all `n >= 2, m >= 1`,
and its exact smallest eigenvalue for `m >= 2` is `lambda_min(Sigma') = 2/3 - 1/n`.

Source: https://mathoverflow.net/questions/426184
Credit: @CydeWeys
-/

namespace OMA.S_mo_426184

open MeasureTheory ProbabilityTheory Matrix

/-- The finite type of 2-element subsets of `Fin n`. -/
abbrev PairSubset (n : ℕ) := { s : Finset (Fin n) // s.card = 2 }

/-- The smaller element of a 2-element subset of `Fin n`. -/
def fstIdx {n : ℕ} (s : PairSubset n) : Fin n :=
  s.1.min' (Finset.card_pos.mp (by have := s.2; omega))

/-- The larger element of a 2-element subset of `Fin n`. -/
def sndIdx {n : ℕ} (s : PairSubset n) : Fin n :=
  s.1.max' (Finset.card_pos.mp (by have := s.2; omega))

/-- The uniform probability measure on 2-element subsets of `Fin n` (for `n >= 2`). -/
noncomputable def unifPairMeasure (n : ℕ) (hn : 2 ≤ n) : Measure (PairSubset n) :=
  (@PMF.uniformOfFintype (PairSubset n) _
    ⟨⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, Finset.card_pair (by simp [Fin.ext_iff])⟩⟩).toMeasure

/-- The uniform probability measure `U([0, 1])` on `ℝ`. -/
noncomputable def unifUnitMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The canonical product probability space supporting `x` and all `({i_k, j_k}, t_k)`. -/
abbrev SampleSpace (n m : ℕ) := (Fin n → ℝ) × (Fin m → PairSubset n × ℝ)

/-- The joint product probability measure: i.i.d. `N(0, 1)` vector `x` independent of `m` i.i.d.
pairs `({i_k, j_k}, t_k)` with `{i_k, j_k}` uniform on 2-element subsets and `t_k ~ U([0, 1])`. -/
noncomputable def probMeasure (n m : ℕ) (hn : 2 ≤ n) : Measure (SampleSpace n m) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin m => (unifPairMeasure n hn).prod unifUnitMeasure)

/-- The `k`-th coordinate `x'_k = t_k x_{i_k} + (1 - t_k) x_{j_k}` of the random vector `x'`. -/
def xPrime {n m : ℕ} (ω : SampleSpace n m) (k : Fin m) : ℝ :=
  (ω.2 k).2 * ω.1 (fstIdx (ω.2 k).1) + (1 - (ω.2 k).2) * ω.1 (sndIdx (ω.2 k).1)

/-- The `m x m` covariance matrix `Sigma'` of `x'`. -/
noncomputable def covMatrix (n m : ℕ) (hn : 2 ≤ n) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun k ℓ =>
    covariance (fun ω => xPrime ω k) (fun ω => xPrime ω ℓ) (probMeasure n m hn)

/-- The set of real eigenvalues of a real `m x m` matrix. -/
def eigenvalueSet {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Set ℝ :=
  { μ : ℝ | ∃ v : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v }

/-- Exact covariance entries and exact extremal eigenvalues `lambda_max(Sigma') = 2/3 + (m - 1)/n`
and `lambda_min(Sigma') = 2/3 - 1/n` (for `m >= 2`). -/
theorem main :
    ∀ (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m),
      let C := covMatrix n m hn
      (∀ k ℓ, C k ℓ = if k = ℓ then (2 : ℝ) / 3 else 1 / (n : ℝ)) ∧
      IsGreatest (eigenvalueSet C) ((2 : ℝ) / 3 + ((m : ℝ) - 1) / (n : ℝ)) ∧
      (2 ≤ m → IsLeast (eigenvalueSet C) ((2 : ℝ) / 3 - 1 / (n : ℝ))) ∧
      ∃ hC : C.IsHermitian,
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) hC.eigenvalues =
          (2 : ℝ) / 3 + ((m : ℝ) - 1) / (n : ℝ) ∧
        (2 ≤ m →
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) hC.eigenvalues =
            (2 : ℝ) / 3 - 1 / (n : ℝ)) := by
  sorry

end OMA.S_mo_426184
