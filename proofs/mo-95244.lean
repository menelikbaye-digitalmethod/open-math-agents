import OMAStatements.S_mo_95244
import Mathlib

namespace OMA.Helpers

open Finset

/-- Gap sizes: the factorial of the 2-adic valuation of `t + 1`. -/
noncomputable def mo95244Gap (t : ℕ) : ℝ := ((padicValNat 2 (t + 1)).factorial : ℝ)

/-- The counterexample sequence: partial sums of the gaps, shifted by one. -/
noncomputable def mo95244Seq (n : ℕ) : ℝ := 1 + ∑ t ∈ range n, mo95244Gap t

lemma mo95244Gap_ge_one (t : ℕ) : 1 ≤ mo95244Gap t := by
  unfold mo95244Gap
  exact_mod_cast Nat.factorial_pos _

lemma mo95244Seq_diff {a b : ℕ} (h : a ≤ b) :
    mo95244Seq b - mo95244Seq a = ∑ t ∈ Ico a b, mo95244Gap t := by
  unfold mo95244Seq; rw [sum_Ico_eq_sub _ h]; ring

lemma mo95244_high {T t : ℕ} (h : 2 ^ T ∣ t + 1) : (T.factorial : ℝ) ≤ mo95244Gap t := by
  unfold mo95244Gap
  have : T ≤ padicValNat 2 (t + 1) :=
    (padicValNat_dvd_iff_le_of_ne_one (by norm_num) (by omega)).mp h
  exact_mod_cast Nat.factorial_le this

lemma mo95244_low {F t : ℕ} (h : ¬ 2 ^ (F + 1) ∣ t + 1) : mo95244Gap t ≤ (F.factorial : ℝ) := by
  unfold mo95244Gap
  have : padicValNat 2 (t + 1) < F + 1 := by
    by_contra hc; rw [not_lt] at hc
    exact h ((padicValNat_dvd_iff_le_of_ne_one (by norm_num) (by omega)).mpr hc)
  exact_mod_cast Nat.factorial_le (by omega)

/-- Every position between the first and the `n`-th index lies in one of the first `n` blocks. -/
lemma mo95244_block (i : ℕ → ℕ) (p : ℕ) (h0 : i 0 ≤ p) :
    ∀ n, p < i n → ∃ j < n, i j ≤ p ∧ p < i (j + 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    by_cases hn : p < i n
    · obtain ⟨j, hj, h1, h2⟩ := ih hn; exact ⟨j, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, h⟩

lemma mo95244_smono : StrictMono mo95244Seq := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold mo95244Seq
  rw [sum_range_succ]
  have := mo95244Gap_ge_one n
  linarith

lemma mo95244_ge (n : ℕ) : 1 + (n : ℝ) ≤ mo95244Seq n := by
  unfold mo95244Seq
  have : (n : ℝ) ≤ ∑ t ∈ range n, mo95244Gap t := by
    have := card_nsmul_le_sum (range n) mo95244Gap 1 (fun t _ => mo95244Gap_ge_one t)
    simpa using this
  linarith

end OMA.Helpers

open Finset OMA.Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95244.main) := by
  intro H
  obtain ⟨M, N, hM, hN, hall⟩ := H mo95244Seq mo95244_smono
    (fun n => by have := mo95244_ge n; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    (fun B => ⟨⌈B⌉₊, by have := mo95244_ge ⌈B⌉₊; have := Nat.le_ceil B; linarith⟩)
  set F := N * M + 2 * M with hF
  set P := 2 ^ (F + 1) with hP
  have hFP : F + 1 < P := Nat.lt_two_pow_self
  obtain ⟨i, hi, hjump, hcond⟩ := hall (2 * P + 3)
  set s := i 0 with hs
  have hge : ∀ j, s + j ≤ i j := by
    intro j
    induction j with
    | zero => simp [hs]
    | succ j ih => have := hi (show j < j + 1 by omega); omega
  have hstep : ∀ j, j + 1 < 2 * P + 3 → i (j + 1) ≤ i j + M := by
    intro j hj; have := hjump j hj; have := hi (show j < j + 1 by omega); omega
  have hPpos : 0 < P := by positivity
  set h1 := P * (s / P + 1) - 1 with hh1
  have hmod := Nat.div_add_mod s P
  have hmodlt := Nat.mod_lt s hPpos
  have hPq : P * (s / P + 1) = P * (s / P) + P := by ring
  have hh1s : s ≤ h1 := by omega
  have hh1lt : h1 < s + P := by omega
  have hdiv1 : 2 ^ (F + 1) ∣ h1 + 1 := by
    have : h1 + 1 = P * (s / P + 1) := by omega
    rw [this]; exact Dvd.intro _ rfl
  obtain ⟨j1, hj1, hj1a, hj1b⟩ :=
    mo95244_block i h1 (by omega) P (lt_of_lt_of_le hh1lt (hge P))
  have e1 : i (j1 + 1) ≤ h1 + M := by have := hstep j1 (by omega); omega
  have e2 : i (j1 + 2) ≤ h1 + 2 * M := by
    have : i (j1 + 2) ≤ i (j1 + 1) + M := hstep (j1 + 1) (by omega)
    omega
  have e12 : i (j1 + 1) < i (j1 + 2) := hi (by omega)
  have hMP : 2 * M < P := by
    have : 2 * M ≤ F := by rw [hF]; omega
    omega
  -- the block j1 + 1 has only small gaps
  have lowpos : ∀ t ∈ Ico (i (j1 + 1)) (i (j1 + 2)), ¬ 2 ^ (F + 1) ∣ t + 1 := by
    intro t ht hdt
    rw [mem_Ico] at ht
    have hd : P ∣ (t + 1) - (h1 + 1) := Nat.dvd_sub hdt hdiv1
    have hpos : 0 < (t + 1) - (h1 + 1) := by omega
    have := Nat.le_of_dvd hpos hd
    omega
  have Glow : mo95244Seq (i (j1 + 2)) - mo95244Seq (i (j1 + 1)) ≤ (M : ℝ) * F.factorial := by
    rw [mo95244Seq_diff e12.le]
    have := sum_le_card_nsmul (Ico (i (j1 + 1)) (i (j1 + 2))) mo95244Gap (F.factorial : ℝ)
      (fun t ht => mo95244_low (lowpos t ht))
    rw [nsmul_eq_mul, Nat.card_Ico] at this
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : i (j1 + 2) - i (j1 + 1) ≤ M := hjump (j1 + 1) (by omega)
    exact_mod_cast this
  have Glowpos : 0 < mo95244Seq (i (j1 + 2)) - mo95244Seq (i (j1 + 1)) := by
    have := mo95244_smono e12; linarith
  have Ghigh : ∀ j p, i j ≤ p → p < i (j + 1) → 2 ^ (F + 1) ∣ p + 1 →
      ((F + 1).factorial : ℝ) ≤ mo95244Seq (i (j + 1)) - mo95244Seq (i j) := by
    intro j p hp1 hp2 hpd
    rw [mo95244Seq_diff (by omega)]
    refine (mo95244_high hpd).trans ?_
    exact single_le_sum (fun t _ => by have := mo95244Gap_ge_one t; linarith)
      (mem_Ico.mpr ⟨hp1, hp2⟩)
  have hdiv2 : 2 ^ (F + 1) ∣ (h1 + P) + 1 := by
    have : h1 + P + 1 = (h1 + 1) + P := by omega
    rw [this]; exact Nat.dvd_add hdiv1 (dvd_refl _)
  obtain ⟨j2, hj2, hj2a, hj2b⟩ :=
    mo95244_block i (h1 + P) (by omega) (2 * P) (by have := hge (2 * P); omega)
  have hj2ge : j1 + 2 ≤ j2 := by
    by_contra hc
    have : i (j2 + 1) ≤ i (j1 + 2) := hi.monotone (by omega)
    omega
  have hfac : ((F + 1).factorial : ℝ) = ((F : ℝ) + 1) * F.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hFpos : (0 : ℝ) < F.factorial := by exact_mod_cast Nat.factorial_pos F
  have hFval : (F : ℝ) = N * M + 2 * M := by rw [hF]; push_cast; ring
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have key : ∀ G : ℝ, ((F + 1).factorial : ℝ) ≤ G →
      G / (mo95244Seq (i (j1 + 2)) - mo95244Seq (i (j1 + 1))) ≤ (N : ℝ) → False := by
    intro G hG hrat
    rw [div_le_iff₀ Glowpos] at hrat
    have h3 : ((F : ℝ) + 1) * F.factorial ≤ N * (M * F.factorial) := by
      rw [← hfac]
      exact hG.trans (hrat.trans (mul_le_mul_of_nonneg_left Glow (by positivity)))
    have h4 : (F : ℝ) + 1 ≤ N * M := by
      have : ((F : ℝ) + 1) * F.factorial ≤ (N * M) * F.factorial := by linarith
      exact le_of_mul_le_mul_right this hFpos
    rw [hFval] at h4
    nlinarith
  rcases hcond with hD | hI
  · exact key _ (Ghigh j2 (h1 + P) hj2a hj2b hdiv2) (hD (j1 + 1) j2 (by omega) (by omega))
  · exact key _ (Ghigh j1 h1 hj1a hj1b hdiv1) (hI j1 (j1 + 1) (by omega) (by omega))
-- Re-run after the statement or reduction merged upstream.
