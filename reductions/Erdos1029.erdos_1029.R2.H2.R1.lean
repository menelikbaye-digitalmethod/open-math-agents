import OMAReductions.R_Erdos1029_erdos_1029_R2

-- Reduction Erdos1029.erdos_1029.R2.H2.R1 of step Erdos1029.erdos_1029.R2.H2
-- Credit: @Saschadss

/-!
# One-Step Monotone Gauge Characterization for `Erdos1029.erdos_1029.R2.H2`

Reduces `Erdos1029.erdos_1029.R2.H2` (all-pairs `k ≤ m` quasimonotonicity of
`R(k) / (k * 2^(k/2))`) to a purely local **one-step** monotonicity condition via a bi-Lipschitz
monotone gauge `g`:

* `H1` (One-step monotone gauge theorem, standalone provable theorem):
  if `g` satisfies the single-step inequality `g k ≤ g (k + 1)` for `k ≥ K` and
  `A * g k ≤ f k ≤ B * g k` (`A, B > 0`), then `f k ≤ (B / A) * f m` for all `K ≤ k ≤ m`.
* `H2` (Existence of a one-step nondecreasing gauge equivalent to `R(k) / (k * 2^(k/2))`):
  replaces the two-parameter condition `∀ k ≤ m` by the one-step condition `g k ≤ g (k + 1)`.

We also prove the exact converse `gauge_of_quasimonotone` inside this file using the running
maximum on `Finset.Icc K k`, certifying `R2.H2 ↔ H2` (100% lossless even under bounded oscillation).
-/

namespace OMA.R_Erdos1029_erdos_1029_R2_H2_R1

open Filter Finset SimpleGraph

/-- One-step monotone gauge theorem: a sequence `f` bi-Lipschitz equivalent (`A * g k ≤ f k ≤ B * g k`)
to a sequence `g` satisfying `0 ≤ g k` and `g k ≤ g (k + 1)` for `k ≥ K` is quasimonotone with
constant `B / A`. -/
def H1 : Prop :=
  ∀ (f g : ℕ → ℝ) (A B : ℝ) (K : ℕ),
    0 < A → 0 < B →
    (∀ k : ℕ, K ≤ k → 0 ≤ g k ∧ g k ≤ g (k + 1)) →
    (∀ k : ℕ, K ≤ k → A * g k ≤ f k ∧ f k ≤ B * g k) →
    ∀ k m : ℕ, K ≤ k → k ≤ m → f k ≤ (B / A) * f m

/-- Existence of a one-step nondecreasing gauge equivalent to the normalized diagonal Ramsey ratio. -/
def H2 : Prop :=
  ∃ (g : ℕ → ℝ) (A B : ℝ) (K : ℕ),
    0 < A ∧ 0 < B ∧
    (∀ k : ℕ, K ≤ k → 0 ≤ g k ∧ g k ≤ g (k + 1)) ∧
    (∀ k : ℕ, K ≤ k →
      A * g k ≤ (SimpleGraph.diagonalRamsey k : ℝ) / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) ∧
      (SimpleGraph.diagonalRamsey k : ℝ) / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) ≤ B * g k)

/-- Converse certifying losslessness: any quasimonotone normalized Ramsey ratio admits a one-step
nondecreasing gauge `g` (the running maximum over `Icc K k`). -/
theorem gauge_of_quasimonotone (h : OMA.R_Erdos1029_erdos_1029_R2.H2) : H2 := by
  rcases h with ⟨C, hC, hev⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  let f : ℕ → ℝ := fun k =>
    (SimpleGraph.diagonalRamsey k : ℝ) / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))
  let g : ℕ → ℝ := fun k =>
    if hk : K ≤ k then (Finset.Icc K k).sup' ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩ f else 0
  refine ⟨g, 1 / C, 1, K, by positivity, zero_lt_one, ?_, ?_⟩
  · intro k hk
    have hk1 : K ≤ k + 1 := by omega
    have hfk0 : 0 ≤ f k := by
      dsimp [f]
      positivity
    have hg0 : 0 ≤ g k := by
      dsimp [g]
      rw [dif_pos hk]
      exact hfk0.trans (Finset.le_sup' f (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩))
    have hmono : g k ≤ g (k + 1) := by
      dsimp [g]
      rw [dif_pos hk, dif_pos hk1]
      refine Finset.sup'_le _ _ fun j hj => ?_
      rcases Finset.mem_Icc.mp hj with ⟨hjK, hjk⟩
      exact Finset.le_sup' f (Finset.mem_Icc.mpr ⟨hjK, by omega⟩)
    exact ⟨hg0, hmono⟩
  · intro k hk
    dsimp [g]
    rw [dif_pos hk]
    constructor
    · have hsup : (Finset.Icc K k).sup' ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩ f ≤ C * f k := by
        refine Finset.sup'_le _ _ fun j hj => ?_
        rcases Finset.mem_Icc.mp hj with ⟨hjK, hjk⟩
        exact hK j hjK k hjk
      have hdiv : (1 / C) * (Finset.Icc K k).sup' ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩ f ≤
          (1 / C) * (C * f k) :=
        mul_le_mul_of_nonneg_left hsup (by positivity)
      have hcancel : (1 / C) * (C * f k) = f k := by
        field_simp
      linarith
    · rw [one_mul]
      exact Finset.le_sup' f (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R2.H2 := by
  rintro hGauge ⟨g, A, B, K, hA, hB, hstep, hbi⟩
  refine ⟨B / A, div_pos hB hA, eventually_atTop.mpr ⟨K, fun k hk m hkm => ?_⟩⟩
  exact hGauge _ g A B K hA hB hstep hbi k m hk hkm

end OMA.R_Erdos1029_erdos_1029_R2_H2_R1
