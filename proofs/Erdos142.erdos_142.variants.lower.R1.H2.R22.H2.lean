import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22
import Mathlib
/-!
Erdős 142, step lower.R1.H2.R22.H2: interval regularization.

Write `B = (log M) ^ C` and `c(t, L) = |S ∩ (t, t + L]|`. We prove, by strong induction on the
length `L`, that every window `(t, t + L] ⊆ [1, M]` at stage `i`, meaning
`2 ^ i |S| L ≤ c(t, L) M` and `M ≤ L B ^ i`, contains a regular window with the required
properties. If `(t, t + L]` is regular we stop: since `c(t, L) ≤ L` we get `2 ^ i |S| ≤ M`, so
`2 ^ i ≤ (log M) ^ 2`, and then `B ^ (2 i) ≤ M` for large `M` (because
`(log log M) ^ 2 = o (log M)`), which turns `M ≤ L B ^ i` into `M ≤ L ^ 2`. Otherwise a
subwindow of length `J ≥ L / (log L) ^ C` has more than twice the density; it is shorter, it is
at stage `i + 1` (density doubles, and `L ≤ J (log L) ^ C ≤ J B`), and we recurse. The start is
the window `(0, M]` at stage `0`.
-/

namespace OMA.Erdos142_R1_H2_R22_H2

open Filter Real Asymptotics

/-- The analytic input: `B ^ i * B ^ i ≤ M` whenever `2 ^ i ≤ (log M) ^ 2`, for large `M`. -/
lemma analytic (C : ℝ) (hC : 0 < C) : ∀ᶠ M : ℕ in atTop, 1 ≤ log (M : ℝ) ∧
    ∀ i : ℕ, (2 : ℝ) ^ i ≤ log (M : ℝ) ^ 2 →
      (log (M : ℝ) ^ C) ^ i * (log (M : ℝ) ^ C) ^ i ≤ (M : ℝ) := by
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hc : 0 < log 2 / (4 * C) := by positivity
  have ho := (isLittleO_pow_log_id_atTop (n := 2)).bound hc
  have hx : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 4 * C * log x ^ 2 ≤ log 2 * x := by
    filter_upwards [ho, eventually_ge_atTop 1] with x hx h1
    refine ⟨h1, ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by simp only [id]; linarith)] at hx
    simp only [id] at hx
    have h4 : log 2 / (4 * C) * x * (4 * C) = log 2 * x := by
      field_simp
    have h5 : log x ^ 2 * (4 * C) ≤ log 2 / (4 * C) * x * (4 * C) :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    linarith
  filter_upwards [hLog.eventually hx, eventually_ge_atTop 1] with M hM hM1
  obtain ⟨hlM1, hbound⟩ := hM
  refine ⟨hlM1, fun i hi => ?_⟩
  set x := log (M : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  have hlx : 0 ≤ log x := log_nonneg hlM1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB : 0 < x ^ C := rpow_pos_of_pos hx0 C
  have hi' : (i : ℝ) * log 2 ≤ 2 * log x := by
    have := log_le_log (by positivity) hi
    rwa [log_pow, log_pow, Nat.cast_ofNat] at this
  have hlogprod : log ((x ^ C) ^ i * (x ^ C) ^ i) = 2 * i * C * log x := by
    rw [log_mul (by positivity) (by positivity), log_pow, log_rpow hx0]
    ring
  have key : 2 * i * C * log x ≤ x := by
    have h3 : (i : ℝ) * log 2 * (2 * C * log x) ≤ 2 * log x * (2 * C * log x) :=
      mul_le_mul_of_nonneg_right hi' (by positivity)
    have h5 : (2 * i * C * log x) * log 2 ≤ x * log 2 := by nlinarith
    exact le_of_mul_le_mul_right h5 hl2
  rw [← log_le_log_iff (by positivity) hMpos, hlogprod]
  exact key

/-- The regularization iteration, by strong induction on the window length. -/
lemma iterate (C : ℝ) (hC : 0 < C) (M : ℕ) (S : Finset ℕ) (hL1 : 1 ≤ log (M : ℝ))
    (han : ∀ i : ℕ, (2 : ℝ) ^ i ≤ log (M : ℝ) ^ 2 →
      (log (M : ℝ) ^ C) ^ i * (log (M : ℝ) ^ C) ^ i ≤ (M : ℝ))
    (hdense : (M : ℝ) ≤ log (M : ℝ) ^ 2 * (S.card : ℝ)) :
    ∀ L t i : ℕ, t + L ≤ M → 2 ^ i * S.card * L ≤ (S ∩ Finset.Ioc t (t + L)).card * M →
      (M : ℝ) ≤ (L : ℝ) * (log (M : ℝ) ^ C) ^ i →
      ∃ t L : ℕ, t + L ≤ M ∧ M ≤ L ^ 2 ∧
        S.card * L ≤ (S ∩ Finset.Ioc t (t + L)).card * M ∧
        ∀ u J : ℕ, u + J ≤ L → (L : ℝ) / Real.log (L : ℝ) ^ C ≤ (J : ℝ) →
          (S ∩ Finset.Ioc (t + u) (t + u + J)).card * L ≤
            2 * (S ∩ Finset.Ioc t (t + L)).card * J := by
  have hlM0 : 0 < log (M : ℝ) := by linarith
  have hMpos' : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, Nat.cast_zero, log_zero] at hL1
      linarith
    · exact h
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos'
  have hB0 : 0 ≤ log (M : ℝ) ^ C := (rpow_pos_of_pos hlM0 C).le
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro t i htL hden hlen
  have hBi0 : 0 ≤ (log (M : ℝ) ^ C) ^ i := pow_nonneg hB0 i
  have hLpos : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hlen
      linarith
    · exact h
  have hcL : (S ∩ Finset.Ioc t (t + L)).card ≤ L := by
    calc (S ∩ Finset.Ioc t (t + L)).card ≤ (Finset.Ioc t (t + L)).card :=
          Finset.card_le_card Finset.inter_subset_right
      _ = L := by simp
  by_cases hreg : ∀ u J : ℕ, u + J ≤ L → (L : ℝ) / Real.log (L : ℝ) ^ C ≤ (J : ℝ) →
      (S ∩ Finset.Ioc (t + u) (t + u + J)).card * L ≤
        2 * (S ∩ Finset.Ioc t (t + L)).card * J
  · refine ⟨t, L, htL, ?_, ?_, hreg⟩
    · have h2S : 2 ^ i * S.card ≤ M := by
        apply Nat.le_of_mul_le_mul_right _ hLpos
        calc 2 ^ i * S.card * L ≤ (S ∩ Finset.Ioc t (t + L)).card * M := hden
          _ ≤ L * M := Nat.mul_le_mul_right _ hcL
          _ = M * L := Nat.mul_comm _ _
      have h2SR : (2 : ℝ) ^ i * (S.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2S
      have hSpos : (0 : ℝ) < (S.card : ℝ) := by
        by_contra! h
        have h0 : (S.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
        rw [h0, mul_zero] at hdense
        linarith
      have h2i : (2 : ℝ) ^ i ≤ log (M : ℝ) ^ 2 := by
        have h1 : (2 : ℝ) ^ i * (S.card : ℝ) ≤ log (M : ℝ) ^ 2 * (S.card : ℝ) :=
          h2SR.trans hdense
        exact le_of_mul_le_mul_right h1 hSpos
      have hBB := han i h2i
      have hsq : (M : ℝ) * (M : ℝ) ≤ (L : ℝ) ^ 2 * (M : ℝ) := by
        calc (M : ℝ) * (M : ℝ) ≤ ((L : ℝ) * (log (M : ℝ) ^ C) ^ i) *
              ((L : ℝ) * (log (M : ℝ) ^ C) ^ i) :=
              mul_le_mul hlen hlen hMpos.le (by positivity)
          _ = (L : ℝ) ^ 2 * ((log (M : ℝ) ^ C) ^ i * (log (M : ℝ) ^ C) ^ i) := by ring
          _ ≤ (L : ℝ) ^ 2 * (M : ℝ) := mul_le_mul_of_nonneg_left hBB (by positivity)
      have hML : (M : ℝ) ≤ (L : ℝ) ^ 2 := le_of_mul_le_mul_right hsq hMpos
      exact_mod_cast hML
    · calc S.card * L = 1 * S.card * L := by ring
        _ ≤ 2 ^ i * S.card * L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Nat.one_le_two_pow)
        _ ≤ (S ∩ Finset.Ioc t (t + L)).card * M := hden
  · push_neg at hreg
    obtain ⟨u, J, huJ, hJ, hlt⟩ := hreg
    have hJ0 : J ≠ 0 := by
      rintro rfl
      simp at hlt
    have hJL : J < L := by
      by_contra h
      have hJeq : J = L := by omega
      have hu : u = 0 := by omega
      rw [hu, add_zero, hJeq] at hlt
      nlinarith [Nat.zero_le ((S ∩ Finset.Ioc t (t + L)).card * L)]
    have hlogL : 0 < log (L : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < L))
    have hLM : L ≤ M := by omega
    have hlogLM : log (L : ℝ) ≤ log (M : ℝ) :=
      log_le_log (by exact_mod_cast hLpos) (by exact_mod_cast hLM)
    have hrpow : log (L : ℝ) ^ C ≤ log (M : ℝ) ^ C := rpow_le_rpow hlogL.le hlogLM hC.le
    have hLJ : (L : ℝ) ≤ (J : ℝ) * log (L : ℝ) ^ C :=
      (div_le_iff₀ (rpow_pos_of_pos hlogL C)).mp hJ
    have hlen' : (M : ℝ) ≤ (J : ℝ) * (log (M : ℝ) ^ C) ^ (i + 1) := by
      calc (M : ℝ) ≤ (L : ℝ) * (log (M : ℝ) ^ C) ^ i := hlen
        _ ≤ ((J : ℝ) * log (L : ℝ) ^ C) * (log (M : ℝ) ^ C) ^ i :=
          mul_le_mul_of_nonneg_right hLJ hBi0
        _ ≤ ((J : ℝ) * log (M : ℝ) ^ C) * (log (M : ℝ) ^ C) ^ i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _)) hBi0
        _ = (J : ℝ) * (log (M : ℝ) ^ C) ^ (i + 1) := by rw [pow_succ]; ring
    have hden' : 2 ^ (i + 1) * S.card * J ≤ (S ∩ Finset.Ioc (t + u) (t + u + J)).card * M := by
      apply Nat.le_of_mul_le_mul_right _ hLpos
      calc 2 ^ (i + 1) * S.card * J * L = 2 * J * (2 ^ i * S.card * L) := by ring
        _ ≤ 2 * J * ((S ∩ Finset.Ioc t (t + L)).card * M) := Nat.mul_le_mul_left _ hden
        _ = (2 * (S ∩ Finset.Ioc t (t + L)).card * J) * M := by ring
        _ ≤ ((S ∩ Finset.Ioc (t + u) (t + u + J)).card * L) * M :=
          Nat.mul_le_mul_right _ hlt.le
        _ = (S ∩ Finset.Ioc (t + u) (t + u + J)).card * M * L := by ring
    exact ih J hJL (t + u) (i + 1) (by omega) hden' hlen'

end OMA.Erdos142_R1_H2_R22_H2

open OMA.Erdos142_R1_H2_R22_H2 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22.H2 := by
  intro C hC
  filter_upwards [analytic C hC] with M hM S hS hdense
  obtain ⟨hL1, han⟩ := hM
  have hS0 : S ∩ Finset.Ioc 0 (0 + M) = S := by
    apply Finset.inter_eq_left.mpr
    intro x hx
    have h := hS hx
    simp only [Finset.mem_Icc] at h
    simp only [Finset.mem_Ioc]
    omega
  apply iterate C hC M S hL1 han hdense M 0 0 (by omega)
  · rw [hS0]
    simp
  · simp
