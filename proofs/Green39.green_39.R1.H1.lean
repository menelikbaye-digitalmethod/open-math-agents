import OMAReductions.R_Green39_green_39_R1
import Mathlib

open Filter Topology
open scoped Pointwise

theorem OMA.solution : OMA.R_Green39_green_39_R1.H1 := by
  intro h2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨P, hP⟩ := h2 (m + 1) (Nat.succ_pos m)
  obtain ⟨p0, hp0P, hp0⟩ := Nat.exists_infinite_primes P
  filter_upwards [Filter.eventually_ge_atTop (⟨p0, hp0⟩ : {q : ℕ // q.Prime})] with n hn
  obtain ⟨p, hp⟩ := n
  have hpP : P ≤ p := le_trans hp0P hn
  have hb := hP p hp hpP
  haveI : NeZero p := ⟨hp.ne_zero⟩
  dsimp only
  have hkp : Nat.sqrt p ≤ p := Nat.sqrt_le_self p
  have hprop : Green39.proportionCoverable p (Nat.sqrt p) (100 * Nat.sqrt p) =
      (((Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p))).filter
        (fun A => ∃ T : Finset (ZMod p), T.card ≤ 100 * Nat.sqrt p ∧ A + T = Finset.univ)).card : ℚ)
        / ((Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p))).card : ℚ) := by
    unfold Green39.proportionCoverable
    rw [dif_neg hp.ne_zero, if_neg (not_lt.mpr hkp)]
  rw [hprop]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p)))
    (fun A => ∃ T : Finset (ZMod p), T.card ≤ 100 * Nat.sqrt p ∧ A + T = Finset.univ)
  have hS : (Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p))).card =
      p.choose (Nat.sqrt p) := by
    rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  rw [hS] at hsum
  rw [hS]
  generalize ((Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p))).filter
        (fun A => ∃ T : Finset (ZMod p), T.card ≤ 100 * Nat.sqrt p ∧ A + T = Finset.univ)).card = g
    at hsum ⊢
  generalize ((Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p))).filter
        (fun A => ¬ ∃ T : Finset (ZMod p), T.card ≤ 100 * Nat.sqrt p ∧ A + T = Finset.univ)).card = b
    at hsum hb
  have hC : 0 < p.choose (Nat.sqrt p) := Nat.choose_pos hkp
  have hCR : (0 : ℝ) < (p.choose (Nat.sqrt p) : ℝ) := by exact_mod_cast hC
  have hsumR : (g : ℝ) + b = p.choose (Nat.sqrt p) := by exact_mod_cast hsum
  have hbR : ((m : ℝ) + 1) * b ≤ p.choose (Nat.sqrt p) := by exact_mod_cast hb
  push_cast
  rw [Real.dist_eq]
  have hval : (g : ℝ) / (p.choose (Nat.sqrt p) : ℝ) - 1 = -((b : ℝ) / (p.choose (Nat.sqrt p) : ℝ)) := by
    field_simp
    linarith
  rw [hval, abs_neg, abs_of_nonneg (by positivity)]
  calc (b : ℝ) / (p.choose (Nat.sqrt p) : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
        rw [div_le_div_iff₀ hCR (by positivity)]
        linarith
    _ < ε := hm
