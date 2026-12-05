import OMAStatements.S_mo_389354
import Mathlib

namespace OMA.P_mo_389354

/-- The wiggle: square root of t times sin of 1/t (zero for t at most 0). -/
noncomputable def g (t : ℝ) : ℝ := Real.sqrt t * Real.sin t⁻¹

/-- The curve t to (t, g t) in the plane with the max metric. -/
noncomputable def c (t : ℝ) : ℝ × ℝ := (t, g t)

theorem g_bound (t : ℝ) : |g t| ≤ 1 := by
  unfold g
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
  rcases le_or_gt t 1 with h | h
  · have h1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr h
    have h2 := Real.abs_sin_le_one t⁻¹
    nlinarith [Real.sqrt_nonneg t, abs_nonneg (Real.sin t⁻¹)]
  · have h2 : |Real.sin t⁻¹| ≤ t⁻¹ := by
      have := @Real.abs_sin_le_abs t⁻¹
      rwa [abs_of_pos (inv_pos.mpr (show (0 : ℝ) < t by linarith))] at this
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ t by linarith)
    have hs0 := Real.sqrt_nonneg t
    have hs1 : Real.sqrt t ≤ t := by nlinarith
    have : Real.sqrt t * t⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by linarith)]
      exact hs1
    calc Real.sqrt t * |Real.sin t⁻¹| ≤ Real.sqrt t * t⁻¹ :=
          mul_le_mul_of_nonneg_left h2 hs0
      _ ≤ 1 := this

theorem g_cont : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · have hg0 : g 0 = 0 := by simp [g]
    rw [ContinuousAt, hg0]
    refine squeeze_zero_norm (a := fun t => Real.sqrt t) (fun t => ?_) ?_
    · rw [Real.norm_eq_abs]
      unfold g
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
      have := Real.abs_sin_le_one t⁻¹
      nlinarith [Real.sqrt_nonneg t]
    · simpa using (Real.continuous_sqrt.tendsto 0)
  · unfold g
    exact (Real.continuous_sqrt.continuousAt).mul
      (Real.continuous_sin.continuousAt.comp (continuousAt_inv₀ ht))

theorem c_cont : Continuous c := continuous_id.prodMk g_cont

theorem c_bh : OMA.S_mo_389354.IsBHQuasiGeodesic 1 2 c := by
  intro t t'
  have h1 := g_bound t
  have h2 := g_bound t'
  have hd : dist (c t) (c t') = max (dist t t') (dist (g t) (g t')) := Prod.dist_eq
  have hg : dist (g t) (g t') ≤ 2 := by
    rw [Real.dist_eq]
    have := abs_sub (g t) (g t')
    linarith
  rw [hd]
  constructor
  · have := le_max_left (dist t t') (dist (g t) (g t'))
    linarith
  · have := dist_nonneg (x := t) (y := t')
    rw [max_le_iff]
    constructor <;> linarith

/-- The points where sin of 1/t is plus or minus one. -/
noncomputable def s (m : ℕ) : ℝ := 2 / ((2 * m + 1) * Real.pi)

theorem s_pos (m : ℕ) : 0 < s m := by
  unfold s; have := Real.pi_pos; positivity

theorem s_anti : Antitone s := by
  intro m n hmn
  unfold s
  have := Real.pi_pos
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith

theorem s_le_one (m : ℕ) : s m ≤ 1 := by
  have h := s_anti (Nat.zero_le m)
  have h0 : s 0 ≤ 1 := by
    unfold s
    have := Real.pi_gt_three
    rw [div_le_one (by positivity)]
    push_cast
    linarith
  linarith

theorem g_s (m : ℕ) : g (s m) = Real.sqrt (s m) * (-1) ^ m := by
  unfold g
  congr 1
  have : (s m)⁻¹ = (m : ℝ) * Real.pi + Real.pi / 2 := by
    unfold s
    rw [inv_div]
    ring
  rw [this, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

theorem g_jump (m : ℕ) : Real.sqrt (s (m + 1)) ≤ |g (s m) - g (s (m + 1))| := by
  rw [g_s, g_s, pow_succ]
  have e : Real.sqrt (s m) * (-1) ^ m - Real.sqrt (s (m + 1)) * ((-1) ^ m * -1)
      = (-1) ^ m * (Real.sqrt (s m) + Real.sqrt (s (m + 1))) := by ring
  rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity)]
  linarith [Real.sqrt_nonneg (s m)]

theorem var_lower (N : ℕ) :
    ENNReal.ofReal (N * Real.sqrt (s N)) ≤ eVariationOn c (Set.Icc 0 1) := by
  have hmono : Monotone (fun i : ℕ => s (N - i)) := by
    intro i j hij
    exact s_anti (Nat.sub_le_sub_left hij N)
  have hmem : ∀ i, (fun i : ℕ => s (N - i)) i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i => ⟨(s_pos _).le, s_le_one _⟩
  refine le_trans ?_ (eVariationOn.sum_le (f := c) (n := N) hmono hmem)
  have key : ∀ i ∈ Finset.range N, ENNReal.ofReal (Real.sqrt (s N)) ≤
      edist (c (s (N - (i + 1)))) (c (s (N - i))) := by
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hN : N - i = (N - (i + 1)) + 1 := by omega
    rw [Prod.edist_eq]
    refine le_trans ?_ (le_max_right _ _)
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    have h1 := g_jump (N - (i + 1))
    rw [← hN] at h1
    have h2 : Real.sqrt (s N) ≤ Real.sqrt (s (N - i)) :=
      Real.sqrt_le_sqrt (s_anti (Nat.sub_le N i))
    show Real.sqrt (s N) ≤ |g (s (N - (i + 1))) - g (s (N - i))|
    linarith
  refine le_trans ?_ (Finset.sum_le_sum key)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

theorem c_not_cdp (lam k : ℝ) (hl : 1 ≤ lam) (hk : 0 ≤ k) :
    ¬ OMA.S_mo_389354.IsCDPQuasiGeodesic lam k c := by
  intro h
  have h01 := h 0 1 zero_le_one
  set K := lam * dist (c 0) (c 1) + k with hK
  have K0 : 0 ≤ K := by
    have := dist_nonneg (x := c 0) (y := c 1)
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * K ^ 2)
  have hle := (var_lower N).trans h01
  rw [ENNReal.ofReal_le_ofReal_iff K0] at hle
  have hN1 : (1 : ℝ) ≤ N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    have : 0 < N := by exact_mod_cast this
    exact_mod_cast this
  have hsq := Real.sq_sqrt (s_pos N).le
  have hs0 := Real.sqrt_nonneg (s N)
  have hsq2 : (N : ℝ) ^ 2 * s N ≤ K ^ 2 := by
    have : ((N : ℝ) * Real.sqrt (s N)) ^ 2 ≤ K ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    nlinarith
  have hpi := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  have hsN : (N : ℝ) ^ 2 * s N = 2 * N ^ 2 / ((2 * N + 1) * Real.pi) := by
    unfold s; ring
  have hlow : (N : ℝ) / 6 ≤ (N : ℝ) ^ 2 * s N := by
    rw [hsN, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

end OMA.P_mo_389354

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389354.main) := by
  intro h
  have := (h (ℝ × ℝ) OMA.P_mo_389354.c OMA.P_mo_389354.c_cont).2
    ⟨1, 2, le_refl _, by norm_num, OMA.P_mo_389354.c_bh⟩
  obtain ⟨lam, k, hl, hk, hc⟩ := this
  exact OMA.P_mo_389354.c_not_cdp lam k hl hk hc
