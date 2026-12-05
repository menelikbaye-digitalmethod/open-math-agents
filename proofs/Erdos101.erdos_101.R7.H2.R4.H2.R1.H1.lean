import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4_H2_R1
import Mathlib
namespace OMAProof86809H1
open EuclideanGeometry
open scoped Classical
lemma shell {β : Type*} (τ : ℝ) (hτ : 0 < τ) (n : ℕ) (hN : 1 ≤ n) (W : Finset β) (deg : β → ℕ)
    (hW : τ * (n : ℝ) ≤ W.card) (hdeg : ∀ p ∈ W, τ * (n : ℝ) ≤ deg p ∧ 3 * deg p ≤ n - 1) :
    ∃ W' ⊆ W, ∃ D : ℕ, τ / (⌈1 / τ⌉₊ + 1 : ℕ) * (n : ℝ) ≤ W'.card ∧
      τ / (⌈1 / τ⌉₊ + 1 : ℕ) * (n : ℝ) ≤ D ∧ 3 * D ≤ n ∧
      ∀ p ∈ W', D ≤ deg p ∧ deg p < 2 * D := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈1 / τ⌉₊ + 1 := ⟨_, rfl⟩
  rw [← hM]
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < M := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hN
  have hτn : 0 < τ * n := by positivity
  obtain ⟨d0, hd0⟩ : ∃ d0 : ℕ, d0 = ⌈τ * (n : ℝ)⌉₊ := ⟨_, rfl⟩
  have hd0R : τ * (n : ℝ) ≤ d0 := by rw [hd0]; exact Nat.le_ceil _
  have hd0pos : 0 < d0 := by rw [hd0]; exact Nat.ceil_pos.mpr hτn
  have hd0posR : (0 : ℝ) < d0 := by exact_mod_cast hd0pos
  have hdeg_ge : ∀ p ∈ W, d0 ≤ deg p := by
    intro p hp
    rw [hd0]; exact Nat.ceil_le.mpr (hdeg p hp).1
  have hdeg_le : ∀ p ∈ W, 3 * deg p ≤ n - 1 := fun p hp => (hdeg p hp).2
  let f : β → ℕ := fun p => Nat.log 2 (deg p / d0)
  have hkne : ∀ p ∈ W, deg p / d0 ≠ 0 := by
    intro p hp
    exact (Nat.div_pos (hdeg_ge p hp) hd0pos).ne'
  have hmaps : ∀ p ∈ W, f p ∈ Finset.range M := by
    intro p hp
    rw [Finset.mem_range]
    have h1 : 2 ^ f p ≤ deg p / d0 := Nat.pow_log_le_self 2 (hkne p hp)
    have h2 : f p < 2 ^ f p := Nat.lt_two_pow_self
    have h3 : deg p / d0 ≤ ⌈1 / τ⌉₊ := by
      have hdn : deg p ≤ n := by have := hdeg_le p hp; omega
      have hdnR : (deg p : ℝ) ≤ n := by exact_mod_cast hdn
      have hc : ((deg p / d0 : ℕ) : ℝ) ≤ (deg p : ℝ) / d0 := Nat.cast_div_le
      have hc2 : (deg p : ℝ) / d0 ≤ 1 / τ := by
        rw [div_le_div_iff₀ hd0posR hτ]
        nlinarith
      have hc3 : 1 / τ ≤ (⌈1 / τ⌉₊ : ℝ) := Nat.le_ceil _
      exact_mod_cast hc.trans (hc2.trans hc3)
    omega
  have hne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hb : (Finset.range M).card • ((W.card : ℝ) / M) ≤ (W.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hMpos.ne']
  classical
  obtain ⟨j, -, hj⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hb
  have hcW : τ / M * (n : ℝ) ≤ (W.card : ℝ) / M := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hW hMpos.le
  have hWpos : (0 : ℝ) < τ / M * n := by positivity
  refine ⟨W.filter (fun p => f p = j), Finset.filter_subset _ _, d0 * 2 ^ j, hcW.trans hj, ?_, ?_, ?_⟩
  · have h1 : τ / M * (n : ℝ) ≤ τ * n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_self hτ.le hMR
    have h2 : (d0 : ℝ) ≤ ((d0 * 2 ^ j : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right d0 (by positivity)
    linarith
  · have hpos : 0 < (W.filter (fun p => f p = j)).card := by
      have : (0 : ℝ) < (W.filter (fun p => f p = j)).card := by linarith [hcW.trans hj]
      exact_mod_cast this
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    obtain ⟨hpW, hpj⟩ := Finset.mem_filter.mp hp
    have h1 : 2 ^ f p ≤ deg p / d0 := Nat.pow_log_le_self 2 (hkne p hpW)
    have h2 : d0 * (deg p / d0) ≤ deg p := Nat.mul_div_le _ _
    have h3 : d0 * 2 ^ j ≤ d0 * (deg p / d0) := by rw [← hpj]; exact Nat.mul_le_mul_left _ h1
    have h4 := hdeg_le p hpW
    omega
  · intro p hp
    obtain ⟨hpW, hpj⟩ := Finset.mem_filter.mp hp
    have h1 : 2 ^ f p ≤ deg p / d0 := Nat.pow_log_le_self 2 (hkne p hpW)
    have h1' : deg p / d0 < 2 ^ (f p).succ := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : d0 * (deg p / d0) ≤ deg p := Nat.mul_div_le _ _
    have h2' : deg p < d0 * (deg p / d0 + 1) := Nat.lt_mul_div_succ _ hd0pos
    rw [hpj] at h1 h1'
    have h3 : d0 * 2 ^ j ≤ d0 * (deg p / d0) := Nat.mul_le_mul_left _ h1
    have h3' : d0 * (deg p / d0 + 1) ≤ d0 * 2 ^ j.succ := Nat.mul_le_mul_left _ h1'
    rw [pow_succ] at h3'
    refine ⟨h3.trans h2, ?_⟩
    calc deg p < d0 * (deg p / d0 + 1) := h2'
      _ ≤ d0 * (2 ^ j * 2) := h3'
      _ = 2 * (d0 * 2 ^ j) := by ring

lemma gen84281 {X Y : Type*} (I : Y → X → Prop) [∀ m u, Decidable (I m u)] :
    ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (U : Finset X) (C : Finset Y), N ≤ U.card →
      (∀ m ∈ C, (U.filter (I m)).card = 4) →
      (∀ u ∈ U, 3 * (C.filter (fun m => I m u)).card ≤ U.card - 1) →
      ρ * (U.card : ℝ) ^ 2 ≤ C.card →
      ∃ W : Finset X, ∃ D : ℕ,
        W ⊆ U ∧ c * (U.card : ℝ) ≤ W.card ∧
        c * (U.card : ℝ) ≤ D ∧ 3 * D ≤ U.card ∧
        ∀ u ∈ W,
          D ≤ (C.filter (fun m => I m u)).card ∧
          (C.filter (fun m => I m u)).card < 2 * D := by
  intro ρ hρ
  refine ⟨ρ / (⌈1 / ρ⌉₊ + 1 : ℕ), by positivity, 1, ?_⟩
  intro U C hN hC hdeg hCcard
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = U.card := ⟨_, rfl⟩
  rw [← hn] at hN hdeg hCcard ⊢
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hN
  let deg : X → ℕ := fun u => (C.filter (fun m => I m u)).card
  -- double counting
  have hsum : ∑ u ∈ U, deg u = 4 * C.card := by
    calc ∑ u ∈ U, deg u = ∑ u ∈ U, ∑ m ∈ C, (if I m u then 1 else 0) := by
          apply Finset.sum_congr rfl; intro u _; simp only [deg, Finset.card_filter]
      _ = ∑ m ∈ C, ∑ u ∈ U, (if I m u then 1 else 0) := Finset.sum_comm
      _ = ∑ m ∈ C, 4 := by
          apply Finset.sum_congr rfl; intro m hm; rw [← Finset.card_filter]; exact hC m hm
      _ = 4 * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- heavy vertices
  let Hv := U.filter (fun u => ρ * (n : ℝ) ≤ deg u)
  have hsplit := Finset.sum_filter_add_sum_filter_not U (fun u => ρ * (n : ℝ) ≤ deg u)
    (fun u => (deg u : ℝ))
  have hlight : ∑ u ∈ U.filter (fun u => ¬ ρ * (n : ℝ) ≤ deg u), (deg u : ℝ) ≤
      (U.filter (fun u => ¬ ρ * (n : ℝ) ≤ deg u)).card * (ρ * n) := by
    have := Finset.sum_le_card_nsmul (U.filter (fun u => ¬ ρ * (n : ℝ) ≤ deg u))
      (fun u => (deg u : ℝ)) (ρ * n) (fun u hu => le_of_lt (not_le.mp (Finset.mem_filter.mp hu).2))
    rwa [nsmul_eq_mul] at this
  have hlightc : ((U.filter (fun u => ¬ ρ * (n : ℝ) ≤ deg u)).card : ℝ) ≤ n := by
    rw [hn]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hheavy : ∑ u ∈ Hv, (deg u : ℝ) ≤ Hv.card * n := by
    have := Finset.sum_le_card_nsmul Hv (fun u => (deg u : ℝ)) n (fun u hu => by
      have h3 : 3 * deg u ≤ n - 1 := hdeg u (Finset.mem_filter.mp hu).1
      have : deg u ≤ n := by omega
      exact_mod_cast this)
    rwa [nsmul_eq_mul] at this
  have hsumR : ∑ u ∈ U, (deg u : ℝ) = 4 * (C.card : ℝ) := by exact_mod_cast hsum
  have hHv : ρ * (n : ℝ) ≤ Hv.card := by
    have e1 : ((U.filter (fun u => ¬ ρ * (n : ℝ) ≤ deg u)).card : ℝ) * (ρ * n) ≤ n * (ρ * n) :=
      mul_le_mul_of_nonneg_right hlightc (by positivity)
    have e2 : 3 * ρ * (n : ℝ) ^ 2 ≤ Hv.card * n := by nlinarith
    have hnpos : (0 : ℝ) < n := by linarith
    have e3 : (n : ℝ) * (ρ * n) ≤ n * Hv.card := by nlinarith
    exact le_of_mul_le_mul_left e3 hnpos
  obtain ⟨W', hW'H, D, h1, h2, h3, h4⟩ := shell ρ hρ n hN Hv deg hHv (fun u hu =>
    ⟨(Finset.mem_filter.mp hu).2, hdeg u (Finset.mem_filter.mp hu).1⟩)
  exact ⟨W', D, hW'H.trans (Finset.filter_subset _ _), h1, h2, h3, h4⟩

theorem main : OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R1.H1 := by
  intro ρ hρ
  obtain ⟨c, hc, N, h⟩ := gen84281 (fun (F : Finset ℝ²) (p : ℝ²) => p ∈ F) ρ hρ
  refine ⟨c, hc, N, fun W Q hN hQ hdeg hQc => h W Q hN (fun F hF => ?_) hdeg hQc⟩
  have e : W.filter (fun p => p ∈ F) = F := by
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(hQ F hF).1 h, h⟩⟩
  rw [e]; exact (hQ F hF).2

end OMAProof86809H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R1.H1 := OMAProof86809H1.main
