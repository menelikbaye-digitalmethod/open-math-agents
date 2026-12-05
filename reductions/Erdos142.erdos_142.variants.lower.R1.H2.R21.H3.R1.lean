import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21

/-!
Count pairs in the original set by their midpoint. Their positive radii form
a set in which an odd-multiple pattern of half the requested length suffices.
The original discrepancy bound passes to progressions spanned by these radii,
with a square-root loss in density. A fifth power of the logarithm pays for
the loss from pair counting and gives a square-logarithmic saving for the target.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1

open Filter Real

/-- Count distinct pairs of the same parity by their integer midpoint. At least
half of all ordered pairs have the same parity. Removing the diagonal and
forgetting the order leaves at least a quarter of the square minus half the
cardinality. For four or more points this is at least an eighth of the square. -/
def H1 : Prop :=
  ∀ (N : ℕ) (T : Finset ℕ), T ⊆ Finset.Icc 1 N → 4 ≤ T.card →
    ∃ (c : ℕ) (R : Finset ℕ), R ⊆ Finset.Icc 1 N ∧
      T.card ^ 2 ≤ 8 * N * R.card ∧
      ∀ r ∈ R, (∃ b ∈ T, b + r = c) ∧ c + r ∈ T

/-- One-sided radius problem. The second alternative only asks for half as
many points as the first and fixes their shape up to dilation. The ordinary
quasipolynomial progression bound of Quasipolynomial Bounds for Arithmetic
Progressions, Theorem 1.1, suffices even for the first alternative alone. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ᶠ N : ℕ in atTop, ∀ R : Finset ℕ,
    R ⊆ Finset.Icc 1 N → (N : ℝ) < (R.card : ℝ) * log (N : ℝ) ^ 5 →
    (∀ a q M : ℕ, 1 ≤ q → q ≤ ⌊log (N : ℝ)⌋₊ → N ≤ ⌊log (N : ℝ)⌋₊ * M →
      a ∈ R → a + (M - 1) * q ∈ R →
      N * ((Finset.range M).filter (fun i ↦ a + i * q ∈ R)).card ^ 2 ≤
        32 * M ^ 2 * R.card) →
      (∃ a d : ℕ, 0 < d ∧ ∀ i < 2 * m, a + i * d ∈ R) ∨
      (∃ d : ℕ, 0 < d ∧ ∀ j < m, (2 * j + 1) * d ∈ R)

/-- Reflect the odd multiples across the common midpoint. The gap between
the two innermost points is the same as each gap on either side. -/
lemma reflect_odd_multiples {T R : Finset ℕ} {c m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hpairs : ∀ r ∈ R, (∃ b ∈ T, b + r = c) ∧ c + r ∈ T)
    (hr : ∀ j < m, (2 * j + 1) * d ∈ R) :
    ∃ a q : ℕ, 0 < q ∧ ∀ i < 2 * m, a + i * q ∈ T := by
  obtain ⟨a, _, ha⟩ := (hpairs _ (hr (m - 1) (by omega))).1
  refine ⟨a, 2 * d, by omega, ?_⟩
  intro i hi
  by_cases h : i < m
  · let j := m - 1 - i
    have hj : j < m := by dsimp [j]; omega
    obtain ⟨b, hb, he⟩ := (hpairs _ (hr j hj)).1
    have hidx : i * 2 + (2 * j + 1) = 2 * (m - 1) + 1 := by dsimp [j]; omega
    have heq : a + i * (2 * d) + (2 * j + 1) * d = b + (2 * j + 1) * d := by
      calc a + i * (2 * d) + (2 * j + 1) * d
          = a + (i * 2 + (2 * j + 1)) * d := by ring
        _ = c := by rw [hidx, ha]
        _ = _ := he.symm
    rwa [Nat.add_right_cancel heq]
  · let j := i - m
    have hj : j < m := by dsimp [j]; omega
    have hidx : i * 2 = (2 * (m - 1) + 1) + (2 * j + 1) := by dsimp [j]; omega
    rw [← Nat.mul_assoc, hidx, Nat.add_mul, ← Nat.add_assoc, ha]
    exact (hpairs _ (hr j hj)).2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21.H3 := by
  intro hmid hradii k hk
  let m := (k + 1) / 2
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hkm : k ≤ 2 * m := by dsimp [m]; omega
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ N : ℕ in atTop, 4 * log (N : ℝ) ^ 2 ≤ (N : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) zero_lt_one).def
      (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
    have hbound : log (N : ℝ) ^ (2 : ℕ) ≤ 1 / 4 * (N : ℝ) := by
      simpa [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
        using hN
    linarith
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [hradii m hm, hlog.eventually_ge_atTop 8, hsmall,
    eventually_ge_atTop 1] with N htest hL hsmallN hN
  intro T hT hfree hreg
  have hLpos : 0 < log (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, le_div_iff₀ (by positivity)]
  by_contra! hlarge
  have hfour : 4 ≤ T.card := by
    by_contra! h
    have ht : (T.card : ℝ) < 4 := by exact_mod_cast h
    nlinarith [mul_lt_mul_of_pos_right ht (sq_pos_of_pos hLpos)]
  obtain ⟨c, R, hR, hsize, hpairs⟩ := hmid N T hT hfour
  have hsize' : (T.card : ℝ) ^ 2 ≤ 8 * (N : ℝ) * (R.card : ℝ) := by exact_mod_cast hsize
  have hsq := pow_lt_pow_left₀ hlarge hNpos.le (by decide : (2 : ℕ) ≠ 0)
  have hprod : (N : ℝ) ^ 2 < N * ((R.card : ℝ) * log (N : ℝ) ^ 5) := calc
    _ < ((T.card : ℝ) * log (N : ℝ) ^ 2) ^ 2 := hsq
    _ = (T.card : ℝ) ^ 2 * log (N : ℝ) ^ 4 := by ring
    _ ≤ (8 * (N : ℝ) * R.card) * log (N : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right hsize' (by positivity)
    _ ≤ (log (N : ℝ) * N * R.card) * log (N : ℝ) ^ 4 := by gcongr
    _ = _ := by ring
  rw [sq] at hprod
  have hpattern := htest R hR ((mul_lt_mul_iff_right₀ hNpos).mp hprod)
  obtain h | ⟨d, hd, hr⟩ := hpattern (by
    intro a q M hq hqmax hlen hfirst hlast
    have hlo := (Finset.mem_Icc.mp (hT (hpairs _ hfirst).2)).1
    have hhi := (Finset.mem_Icc.mp (hT (hpairs _ hlast).2)).2
    have hwindow := hreg (c + a) q M hq hqmax hlen (by
      intro i hi
      apply Finset.mem_Icc.mpr
      refine ⟨by omega, ?_⟩
      rw [← Nat.add_assoc] at hhi
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right q (show i ≤ M - 1 by omega)) _).trans hhi)
    let hits := ((Finset.range M).filter (fun i ↦ a + i * q ∈ R)).card
    have hcount : N * hits ≤ 2 * M * T.card := by
      apply le_trans (Nat.mul_le_mul_left N (Finset.card_le_card ?_)) hwindow
      intro i hi
      obtain ⟨hiM, hir⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hiM, by simpa [Nat.add_assoc] using (hpairs _ hir).2⟩
    change N * hits ^ 2 ≤ 32 * M ^ 2 * R.card
    apply Nat.le_of_mul_le_mul_left _ hN
    calc N * (N * hits ^ 2) = (N * hits) ^ 2 := by ring
      _ ≤ (2 * M * T.card) ^ 2 := Nat.pow_le_pow_left hcount 2
      _ = (2 * M) ^ 2 * T.card ^ 2 := by ring
      _ ≤ (2 * M) ^ 2 * (8 * N * R.card) := Nat.mul_le_mul_left _ hsize
      _ = N * (32 * M ^ 2 * R.card) := by ring)
  · obtain ⟨a, d, hd, hterms⟩ := h
    apply hfree
    refine ⟨c + a, d, hd, fun i hi ↦ ?_⟩
    simpa only [Nat.add_assoc] using (hpairs _ (hterms i (hi.trans_le hkm))).2
  · obtain ⟨a, q, hq, hterms⟩ := reflect_odd_multiples (by omega) hd hpairs hr
    exact hfree ⟨a, q, hq, fun i hi ↦ hterms i (hi.trans_le hkm)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1
