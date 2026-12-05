import OMAReductions.R_Erdos1035_erdos_1035_R1

/-!
# Erdős 1035, step `R1.H1`: from the eventual `ℕ` core to a constant `c > 0`

Given `K ≥ 1` and `N` from the hypothesis, take `c = 1 / (2 K 2 ^ N)`.
* For `n < N`, `c 2 ^ n ≤ 1 / 2`, so the premise `deg v > (1 - c) 2 ^ n` would force
  `deg v > 2 ^ n - 1`, impossible on `2 ^ n` vertices: the statement is vacuous.
* For `n ≥ N`, `2 ^ n - deg v < c 2 ^ n`, so `K (2 ^ n - deg v) < K c 2 ^ n ≤ 2 ^ n / 2`,
  which is the `ℕ` premise of the core.
-/

namespace OMA.E1035R1H1

open scoped Classical

theorem bridge
    (h : ∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
      ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
        (∀ v, K * (2 ^ n - G.degree v) < 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
      (SimpleGraph.hypercube n).IsContained G := by
  obtain ⟨K, N, hK, hcore⟩ := h
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hpN : (0 : ℝ) < 2 ^ N := by positivity
  refine ⟨1 / (2 * K * 2 ^ N), by positivity, ?_⟩
  intro n G _ hdeg
  set c : ℝ := 1 / (2 * K * 2 ^ N) with hc
  have hdlt : ∀ v, G.degree v < 2 ^ n := fun v => by
    have := G.degree_lt_card_verts v
    simpa using this
  by_cases hn : N ≤ n
  · refine hcore n hn G (fun v => ?_)
    have hd := hdeg v
    have hle : G.degree v ≤ 2 ^ n := (hdlt v).le
    have hcK : (K : ℝ) * c ≤ 1 / 2 := by
      rw [hc]; field_simp
      have : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
      nlinarith
    have hpn : (0 : ℝ) < 2 ^ n := by positivity
    have key : ((K * (2 ^ n - G.degree v) : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hle]
      have h1 : (2 : ℝ) ^ n - G.degree v < c * 2 ^ n := by linarith
      have h2 : (K : ℝ) * ((2 : ℝ) ^ n - G.degree v) ≤ K * (c * 2 ^ n) :=
        mul_le_mul_of_nonneg_left h1.le (by linarith)
      nlinarith
    exact_mod_cast key
  · exfalso
    push Not at hn
    obtain v : Fin (2 ^ n) := ⟨0, by positivity⟩
    have hd := hdeg v
    have hdl : ((G.degree v : ℕ) : ℝ) + 1 ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hdlt v
    push_cast at hdl
    have hpow : (2 : ℝ) ^ n ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hn.le
    have hc2 : c * 2 ^ n ≤ 1 / 2 := by
      rw [hc, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith

end OMA.E1035R1H1

theorem OMA.solution : OMA.R_Erdos1035_erdos_1035_R1.H1 := OMA.E1035R1H1.bridge
