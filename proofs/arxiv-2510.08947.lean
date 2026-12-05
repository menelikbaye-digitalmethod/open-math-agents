import OMAStatements.S_arxiv_2510_08947
import Mathlib

-- Lemma 4.4 of arXiv:2510.08947. The first step c = τ 1 - τ 0 = (d - α) - q (d - 2) is positive and
-- the steps are τ (j+1) - τ j = q^j c, so τ is strictly increasing. If q ≥ 1 then τ j ≥ τ 0 + j c is
-- unbounded. If q < 1 then L - τ j = q^j (L - τ 0) with L = (2 - α)/(1 - q), which tends to 0. In
-- both cases some τ j reaches the level t; the least such j is positive and works.

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_08947.main := by
  intro d α q τ hd hα hq hqlt h0 hrec
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hc : 0 < ((d : ℝ) - α) - q * ((d : ℝ) - 2) := by
    have := (lt_div_iff₀ hd2).mp hqlt
    linarith
  have hstep : ∀ j : ℕ, τ (j + 1) - τ j = q ^ j * (((d : ℝ) - α) - q * ((d : ℝ) - 2)) := by
    intro j
    induction j with
    | zero => rw [hrec 0, h0]; ring
    | succ n ih =>
      have e : τ (n + 1 + 1) - τ (n + 1) = q * (τ (n + 1) - τ n) := by
        rw [hrec (n + 1), hrec n]; ring
      rw [e, ih]; ring
  have hmono : StrictMono τ := by
    apply strictMono_nat_of_lt_succ
    intro n
    have := hstep n
    have hp : 0 < q ^ n * (((d : ℝ) - α) - q * ((d : ℝ) - 2)) := mul_pos (pow_pos hq n) hc
    linarith
  refine ⟨hmono, ?_⟩
  intro t ht hcase
  have hex : ∃ j : ℕ, t ≤ τ j := by
    by_cases hq1 : q < 1
    · have h1q : 0 < 1 - q := by linarith
      have htL := hcase hq1
      set L : ℝ := (2 - α) / (1 - q) with hL
      have hLeq : L = L * q + 2 - α := by
        rw [hL]; field_simp; ring
      have hcl : ∀ j : ℕ, L - τ j = q ^ j * (L - τ 0) := by
        intro j
        induction j with
        | zero => simp
        | succ n ih =>
          have e : L - τ (n + 1) = q * (L - τ n) := by
            rw [hrec n]; linarith [hLeq]
          rw [e, ih]; ring
      have hL0 : 0 < L - τ 0 := by linarith
      have hLt : 0 < L - t := by linarith
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hLt hL0) hq1
      refine ⟨n, ?_⟩
      have h1 := (lt_div_iff₀ hL0).mp hn
      have h2 := hcl n
      linarith
    · have hq1' : 1 ≤ q := not_lt.mp hq1
      have hlin : ∀ j : ℕ, τ 0 + j * (((d : ℝ) - α) - q * ((d : ℝ) - 2)) ≤ τ j := by
        intro j
        induction j with
        | zero => simp
        | succ n ih =>
          have h1 := hstep n
          have h2 : (1 : ℝ) ≤ q ^ n := one_le_pow₀ hq1'
          have h3 : ((d : ℝ) - α) - q * ((d : ℝ) - 2) ≤
              q ^ n * (((d : ℝ) - α) - q * ((d : ℝ) - 2)) := by
            nlinarith
          push_cast
          linarith
      obtain ⟨n, hn⟩ := exists_nat_gt ((t - τ 0) / (((d : ℝ) - α) - q * ((d : ℝ) - 2)))
      refine ⟨n, ?_⟩
      have h1 := (div_lt_iff₀ hc).mp hn
      have h2 := hlin n
      linarith
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with e | e
    · have := Nat.find_spec hex
      rw [e] at this
      linarith
    · exact e
  · have hpos : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with e | e
      · have := Nat.find_spec hex
        rw [e] at this
        linarith
      · exact e
    have := Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos)
    exact not_le.mp this
