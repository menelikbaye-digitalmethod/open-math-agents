import OMAStatements.S_arxiv_1804_09847
import Mathlib

/-!
# Extreme values of `L(1, χ_D)` over `𝔽_q[T]`: the two Ω-results and the two open bounds

Reduction of Lumley's Conjecture 1.5 (arXiv:1804.09847), formalized as
`OMA.S_arxiv_1804_09847.main`.

Each of the two equalities of the conjecture is a lower bound and an upper bound. The four
one-sided statements are the hypotheses.
* `H1`: some `D ∈ ℋ_n` has `L(1, χ_D) ≥ e^γ (log n + log_2 n) - C`. This is the first
  Ω-result of Lumley's Theorem 1.6 (there with `D` a monic irreducible of degree `n`).
* `H2`: some `D ∈ ℋ_n` has `L(1, χ_D) ≤ ζ_𝔸(2) e^{-γ} (log n + log_2 n - C)⁻¹`. This is the
  second Ω-result of Theorem 1.6. Only large `n` matter, where `log n + log_2 n - C > 0`.
* `H3`: every `D ∈ ℋ_n` has `L(1, χ_D) ≤ e^γ (log n + log_2 n) + C`. Open.
* `H4`: every `D ∈ ℋ_n` has `L(1, χ_D) ≥ ζ_𝔸(2) e^{-γ} (log n + log_2 n + C)⁻¹`. Open.

The constants may depend on `K`, as in the conjecture.

The proof of `main` from them.
* `ℋ_n` is finite: it lies in `monicOfDegree K n`, because a monic `D` of degree `n` is
  `X^n + ∑_{i<n} D_i X^i`. `H1` (or `H2`) puts a point in it, so for large `n` the maximum and
  the minimum of `L1` on `ℋ_n` exist and are attained.
* The maximum `L1 D₀` is at least the value `H1` provides and at most the bound of `H3`. So
  `|L1 D₀ - e^γ (log n + log_2 n)| ≤ max |C₁| |C₃|`.
* For the minimum `L1 D₀`, write `Z = ζ_𝔸(2) e^{-γ} > 0` and `ℓ = log n + log_2 n`. `H4` gives
  `L1 D₀ ≥ Z (ℓ + C₄)⁻¹ > 0` once `ℓ + C₄ > 0`. `H2` gives `L1 D₀ ≤ Z (ℓ - C₂)⁻¹` once
  `ℓ - C₂ > 0`. Put `c = Z / L1 D₀ - ℓ`. Then `L1 D₀ = Z (ℓ + c)⁻¹` exactly, and the two bounds
  say `-C₂ ≤ c ≤ C₄`. So `|c| ≤ max |C₂| |C₄|`.
-/

namespace OMA.R_arxiv_1804_09847_R1

open OMA.S_arxiv_1804_09847 Polynomial

open scoped Classical

/-- Lumley, Theorem 1.6, first part: `max_{D ∈ ℋ_n} L(1, χ_D) ≥ e^γ (log n + log_2 n) - C`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K % 4 = 1 →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ D : K[X], IsInH n D ∧
      Real.exp Real.eulerMascheroniConstant * logPlusLogLog K n - C ≤ L1 D

/-- Lumley, Theorem 1.6, second part:
`min_{D ∈ ℋ_n} L(1, χ_D) ≤ ζ_𝔸(2) e^{-γ} (log n + log_2 n - C)⁻¹`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K % 4 = 1 →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ D : K[X], IsInH n D ∧
      L1 D ≤ zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) * (logPlusLogLog K n - C)⁻¹

/-- The open upper bound: `max_{D ∈ ℋ_n} L(1, χ_D) ≤ e^γ (log n + log_2 n) + C`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K % 4 = 1 →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ D : K[X], IsInH n D →
      L1 D ≤ Real.exp Real.eulerMascheroniConstant * logPlusLogLog K n + C

/-- The open lower bound: `min_{D ∈ ℋ_n} L(1, χ_D) ≥ ζ_𝔸(2) e^{-γ} (log n + log_2 n + C)⁻¹`. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K % 4 = 1 →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ D : K[X], IsInH n D →
      zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) * (logPlusLogLog K n + C)⁻¹ ≤ L1 D

section

variable {K : Type} [Field K] [Fintype K]

lemma mem_monicOfDegree {n : ℕ} {D : K[X]} (hD : D.Monic) (hn : D.natDegree = n) :
    D ∈ monicOfDegree K n := by
  unfold monicOfDegree
  rw [Finset.mem_image]
  refine ⟨fun i => D.coeff i, Finset.mem_univ _, ?_⟩
  subst hn
  rw [Fin.sum_univ_eq_sum_range (fun i => C (D.coeff i) * X ^ i) D.natDegree]
  exact hD.as_sum.symm

lemma mem_hFinset {n : ℕ} {D : K[X]} :
    D ∈ (monicOfDegree K n).filter (IsInH n) ↔ IsInH n D := by
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_monicOfDegree h.1 h.2.2, h⟩⟩

lemma one_lt_card : (1 : ℝ) < Fintype.card K := by
  exact_mod_cast Fintype.one_lt_card

lemma logPlusLogLog_large (B : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → B < logPlusLogLog K n := by
  have hq := one_lt_card (K := K)
  have ht : Filter.Tendsto (fun n : ℕ => Real.logb (Fintype.card K) n) Filter.atTop
      Filter.atTop := (Real.tendsto_logb_atTop hq).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop (max B 1 + 1))
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 : 0 ≤ Real.logb (Fintype.card K) (Real.logb (Fintype.card K) n) :=
    Real.logb_nonneg hq (by linarith [le_max_right B 1])
  unfold logPlusLogLog
  linarith [le_max_left B 1]

lemma zetaA2_pos : 0 < zetaA2 K := by
  unfold zetaA2
  have hq := one_lt_card (K := K)
  have : (Fintype.card K : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  exact inv_pos.2 (by linarith)

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1804_09847.main := by
  intro h1 h2 h3 h4 K _ _ hq
  obtain ⟨C1, N1, hC1⟩ := h1 K hq
  obtain ⟨C2, N2, hC2⟩ := h2 K hq
  obtain ⟨C3, N3, hC3⟩ := h3 K hq
  obtain ⟨C4, N4, hC4⟩ := h4 K hq
  obtain ⟨N5, hN5⟩ := logPlusLogLog_large (K := K) (max C2 (-C4))
  refine ⟨max (max |C1| |C3|) (max |C2| |C4|), max (max N1 N2) (max (max N3 N4) N5),
    fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N3 ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hn
  have hn4 : N4 ≤ n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hn
  have hn5 : N5 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hl := hN5 n hn5
  have ha : 0 < logPlusLogLog K n - C2 := by linarith [le_max_left C2 (-C4)]
  have hb : 0 < logPlusLogLog K n + C4 := by linarith [le_max_right C2 (-C4)]
  constructor
  · obtain ⟨D1, hD1, hlow⟩ := hC1 n hn1
    obtain ⟨D0, hD0, hmax⟩ := ((monicOfDegree K n).filter (IsInH n)).exists_max_image L1
      ⟨D1, mem_hFinset.2 hD1⟩
    have hD0' := mem_hFinset.1 hD0
    refine ⟨D0, hD0', fun D hD => hmax D (mem_hFinset.2 hD), ?_⟩
    have hge : Real.exp Real.eulerMascheroniConstant * logPlusLogLog K n - C1 ≤ L1 D0 :=
      le_trans hlow (hmax D1 (mem_hFinset.2 hD1))
    have hle := hC3 n hn3 D0 hD0'
    rw [abs_le]
    constructor
    · linarith [le_abs_self C1, le_max_left |C1| |C3|,
        le_max_left (max |C1| |C3|) (max |C2| |C4|)]
    · linarith [le_abs_self C3, le_max_right |C1| |C3|,
        le_max_left (max |C1| |C3|) (max |C2| |C4|)]
  · obtain ⟨D2, hD2, hup⟩ := hC2 n hn2
    obtain ⟨D0, hD0, hmin⟩ := ((monicOfDegree K n).filter (IsInH n)).exists_min_image L1
      ⟨D2, mem_hFinset.2 hD2⟩
    have hD0' := mem_hFinset.1 hD0
    refine ⟨D0, hD0', fun D hD => hmin D (mem_hFinset.2 hD), ?_⟩
    set Z := zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) with hZ
    set l := logPlusLogLog K n with hl'
    have hZpos : 0 < Z := mul_pos zetaA2_pos (Real.exp_pos _)
    have hlo : Z * (l + C4)⁻¹ ≤ L1 D0 := hC4 n hn4 D0 hD0'
    have hhi : L1 D0 ≤ Z * (l - C2)⁻¹ := le_trans (hmin D2 (mem_hFinset.2 hD2)) hup
    have hLpos : 0 < L1 D0 := lt_of_lt_of_le (mul_pos hZpos (inv_pos.2 hb)) hlo
    have hc4 : Z / L1 D0 - l ≤ C4 := by
      have h' : Z ≤ (l + C4) * L1 D0 := by
        have := mul_le_mul_of_nonneg_left hlo hb.le
        rwa [← mul_assoc, mul_comm (l + C4) Z, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
          at this
      rw [sub_le_iff_le_add, div_le_iff₀ hLpos, add_comm C4 l]
      exact h'
    have hc2 : -C2 ≤ Z / L1 D0 - l := by
      have h' : (l - C2) * L1 D0 ≤ Z := by
        have := mul_le_mul_of_nonneg_left hhi ha.le
        rwa [← mul_assoc, mul_comm (l - C2) Z, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
          at this
      rw [le_sub_iff_add_le, le_div_iff₀ hLpos, show -C2 + l = l - C2 by ring]
      exact h'
    refine ⟨Z / L1 D0 - l, ?_, ?_⟩
    · rw [abs_le]
      constructor
      · linarith [le_abs_self C2, le_max_left |C2| |C4|,
          le_max_right (max |C1| |C3|) (max |C2| |C4|)]
      · linarith [le_abs_self C4, le_max_right |C2| |C4|,
          le_max_right (max |C1| |C3|) (max |C2| |C4|)]
    · rw [add_sub_cancel, inv_div]
      field_simp

end OMA.R_arxiv_1804_09847_R1
