import OMAStatements.S_oeis_a034950

-- Problem: A034950: Expansion of eta(8z)*eta(16z)*theta_3(2z).
-- Upstream: formal-conjectures statements/oeis-a034950.lean:0 (declaration OMA.S_oeis_a034950.main)
-- Credit: @yyymess (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
The coefficients a(k) of f = eta(8z) eta(16z) theta(2z) (Tunnell's weight 3/2 cusp form) have mean square c n^(3/2).
1. F = y^(3/2)|f|^2 is bounded and Gamma0(16)-invariant (the eta factors by Mathlib's discriminant, the theta
   factor because the three theta functions are permuted by SL2(Z) through SL2(F2)).
2. The mean of a bounded continuous Gamma0(16)-invariant function over a low horocycle converges: partition by
   E(z) = sum over coprime (c,d) of w(y/|cz+d|^2), unfold, and count primitive lattice points (Moebius + dominated
   convergence). No Eisenstein continuation is used.
3. Parseval and Karamata's Tauberian theorem.
-/


namespace Tun
open Finset Filter MeasureTheory Topology

/-- a Riemann sum is the integral of a step function -/
lemma step (φ : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    δ * ∑ k ∈ range K, φ k = ∫ x in (0 : ℝ)..(K * δ), φ ⌊x / δ⌋₊ := by
  have hk : ∀ k : ℕ, (∫ x in ((k : ℕ) * δ)..(((k + 1 : ℕ) : ℝ) * δ), φ ⌊x / δ⌋₊) = δ * φ k ∧
      IntervalIntegrable (fun x => φ ⌊x / δ⌋₊) volume ((k : ℕ) * δ) (((k + 1 : ℕ) : ℝ) * δ) := by
    intro k
    have hle : (k : ℝ) * δ ≤ ((k + 1 : ℕ) : ℝ) * δ := by
      push_cast; nlinarith
    have hae : ∀ x ∈ Set.Ioo ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ), φ ⌊x / δ⌋₊ = φ k := by
      intro x hx
      congr 1
      rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) hx.1.le) hδ.le)]
      refine ⟨(le_div_iff₀ hδ).2 hx.1.le, (div_lt_iff₀ hδ).2 ?_⟩
      have := hx.2
      push_cast at this
      exact this
    constructor
    · rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo hae, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, smul_eq_mul]
      push_cast; ring
    · have : IntervalIntegrable (fun _ : ℝ => φ k) volume ((k : ℕ) * δ) (((k + 1 : ℕ) : ℝ) * δ) :=
        intervalIntegrable_const
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle] at this ⊢
      exact this.congr_fun (fun x hx => (hae x hx).symm) measurableSet_Ioo
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun k : ℕ => (k : ℝ) * δ) (n := K) (f := fun x => φ ⌊x / δ⌋₊) (fun k _ => (hk k).2)
  simp only [Nat.cast_zero, zero_mul] at this
  rw [← this, mul_sum]
  exact sum_congr rfl fun k _ => (hk k).1.symm

/-- rounding -/
lemma floor_near {x δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    x - δ ≤ δ * ⌊x / δ⌋₊ ∧ δ * ⌊x / δ⌋₊ ≤ x := by
  have h1 := Nat.floor_le (div_nonneg hx hδ.le)
  have h2 := Nat.lt_floor_add_one (x / δ)
  rw [div_lt_iff₀ hδ] at h2
  rw [le_div_iff₀ hδ] at h1
  constructor <;> nlinarith

lemma floor_tendsto {ι : Type*} {l : Filter ι} {δ : ι → ℝ} (hδ : ∀ᶠ n in l, 0 < δ n)
    (h0 : Tendsto δ l (𝓝 0)) {x : ℝ} (hx : 0 ≤ x) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun n => δ n * ⌊x / δ n⌋₊ + r n) l (𝓝 x) := by
  have : Tendsto (fun n => δ n * (⌊x / δ n⌋₊ : ℝ)) l (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => x - δ n) (h := fun _ => x)
      (by simpa using tendsto_const_nhds.sub h0) tendsto_const_nhds ?_ ?_
    · filter_upwards [hδ] with n hn using (floor_near hn hx).1
    · filter_upwards [hδ] with n hn using (floor_near hn hx).2
  simpa using this.add hr

/-- The inner sum over a residue class mod 16. -/
lemma inner {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Φ : ℝ → ℝ → ℝ} {B : ℝ}
    (hB : ∀ s q, |Φ s q| ≤ B)
    (hc : ∀ s q, 0 < q → ContinuousAt (fun p : ℝ × ℝ => Φ p.1 p.2) (s, q))
    (v : ℕ) (c : ι → ℕ) (hcl : Tendsto c l atTop) (q : ι → ℝ) {q0 : ℝ} (hq0 : 0 < q0)
    (hq : Tendsto q l (𝓝 q0)) :
    Tendsto (fun n => (1 / (c n : ℝ)) * ∑ j ∈ range (c n), Φ ((16 * j + v : ℕ) / (c n : ℝ)) (q n)) l
      (𝓝 ((1 / 16) * ∫ s in (0 : ℝ)..16, Φ s q0)) := by
  have hpos : ∀ᶠ n in l, 0 < c n := (hcl.eventually_gt_atTop 0)
  have hcr : Tendsto (fun n => (c n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hcl
  have key : ∀ᶠ n in l, (1 / (c n : ℝ)) * ∑ j ∈ range (c n), Φ ((16 * j + v : ℕ) / (c n : ℝ)) (q n)
      = (1 / 16) * ∫ x in (0 : ℝ)..16, Φ ((16 * ⌊x / (16 / (c n : ℝ))⌋₊ + v : ℕ) / (c n : ℝ)) (q n) := by
    filter_upwards [hpos] with n hn
    have hn' : (0 : ℝ) < c n := by exact_mod_cast hn
    have := step (fun j => Φ ((16 * j + v : ℕ) / (c n : ℝ)) (q n)) (δ := 16 / (c n : ℝ))
      (by positivity) (c n)
    rw [mul_div_cancel₀ _ hn'.ne'] at this
    rw [← this]
    ring
  refine Tendsto.congr' (EventuallyEq.symm key) (Tendsto.const_mul _ ?_)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
    exact (measurable_from_nat (f := fun j : ℕ => Φ ((16 * j + v : ℕ) / (c n : ℝ)) (q n))).comp
      (Nat.measurable_floor.comp (measurable_id.div_const _))
  · exact Eventually.of_forall fun n => ae_of_all _ fun x _ => hB _ _
  · refine ae_of_all _ fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hcont := hc x q0 hq0
    refine hcont.tendsto.comp (Tendsto.prodMk_nhds ?_ hq)
    have hd : Tendsto (fun n => 16 / (c n : ℝ)) l (𝓝 0) := tendsto_const_nhds.div_atTop hcr
    have := floor_tendsto (δ := fun n => 16 / (c n : ℝ))
      (hpos.mono fun n hn => div_pos (by norm_num) (by exact_mod_cast hn)) hd hx.1.le
      (fun n => (v : ℝ) / (c n : ℝ)) (tendsto_const_nhds.div_atTop hcr)
    refine this.congr fun n => ?_
    push_cast; ring

/-- The sum over a residue class mod 16 in both variables. -/
lemma outer {Φ : ℝ → ℝ → ℝ} {B : ℝ} (hB : ∀ s q, |Φ s q| ≤ B)
    (hc : ∀ s q, 0 < q → ContinuousAt (fun p : ℝ × ℝ => Φ p.1 p.2) (s, q))
    (h0 : ∀ s q, 2 < q → Φ s q = 0) (v1 v2 : ℕ) (hv2 : 1 ≤ v2)
    (K : ℝ → ℕ) (hK : ∀ ε, 0 < ε → 2 < 16 * ε * K ε) :
    Tendsto (fun ε : ℝ => ε * ∑ k ∈ range (K ε), (1 / ((16 * k + v2 : ℕ) : ℝ)) *
      ∑ j ∈ range (16 * k + v2), Φ ((16 * j + v1 : ℕ) / ((16 * k + v2 : ℕ) : ℝ))
        (((16 * k + v2 : ℕ) : ℝ) * ε)) (𝓝[>] 0)
      (𝓝 ((1 / 256) * ∫ q in (0 : ℝ)..3, ∫ s in (0 : ℝ)..16, Φ s q)) := by
  set g : ℝ → ℕ → ℝ := fun ε c => (1 / (c : ℝ)) *
      ∑ j ∈ range c, Φ ((16 * j + v1 : ℕ) / (c : ℝ)) ((c : ℝ) * ε) with hg
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 0)
  have gB : ∀ ε c, |g ε c| ≤ B := by
    intro ε c
    rcases Nat.eq_zero_or_pos c with rfl | hcp
    · simpa [hg] using hB0
    have hc' : (0 : ℝ) < c := by exact_mod_cast hcp
    simp only [hg]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / c), one_div, inv_mul_le_iff₀ hc']
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hB _ _).trans ?_)
    simp
  have g0 : ∀ ε (c : ℕ), 2 < (c : ℝ) * ε → g ε c = 0 := by
    intro ε c h
    simp only [hg]
    rw [sum_eq_zero fun j _ => h0 _ _ h, mul_zero]
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
  have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / 16 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num))
  have hlim0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have key : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * ∑ k ∈ range (K ε), (1 / ((16 * k + v2 : ℕ) : ℝ)) *
      ∑ j ∈ range (16 * k + v2), Φ ((16 * j + v1 : ℕ) / ((16 * k + v2 : ℕ) : ℝ))
        (((16 * k + v2 : ℕ) : ℝ) * ε) =
      (1 / 16) * ∫ x in (0 : ℝ)..3, g ε (16 * ⌊x / (16 * ε)⌋₊ + v2) := by
    filter_upwards [hev, hev2] with ε hε hε2
    have h16 : 0 < 16 * ε := by positivity
    -- enlarge K to K' = max
    set K' := max (K ε) ⌈3 / (16 * ε)⌉₊ with hK'
    have hs : ∑ k ∈ range (K ε), g ε (16 * k + v2) = ∑ k ∈ range K', g ε (16 * k + v2) := by
      refine sum_subset (range_mono (le_max_left _ _)) fun k _ hk => ?_
      rw [mem_range, not_lt] at hk
      refine g0 _ _ ?_
      have h1 := hK ε hε
      have h2 : (K ε : ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      have h3 : 16 * ε * K ε ≤ 16 * ε * k := by gcongr
      nlinarith [(Nat.cast_nonneg v2 : (0 : ℝ) ≤ v2)]
    have hst := step (fun k => g ε (16 * k + v2)) h16 K'
    have h3 : (3 : ℝ) ≤ K' * (16 * ε) := by
      have : (3 / (16 * ε) : ℝ) ≤ K' := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
      rwa [div_le_iff₀ h16] at this
    have hvan : ∀ x : ℝ, 3 < x → g ε (16 * ⌊x / (16 * ε)⌋₊ + v2) = 0 := by
      intro x hx
      refine g0 _ _ ?_
      have := (floor_near h16 (by linarith : 0 ≤ x)).1
      push_cast
      nlinarith [(Nat.cast_nonneg v2 : (0 : ℝ) ≤ v2)]
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => g ε (16 * ⌊x / (16 * ε)⌋₊ + v2)) volume a b := by
      intro a b
      refine (intervalIntegrable_const (c := B)).mono_fun ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        exact (measurable_from_nat (f := fun j : ℕ => g ε (16 * j + v2))).comp
          (Nat.measurable_floor.comp (measurable_id.div_const _))
      · refine ae_of_all _ fun x => ?_
        have := (gB ε (16 * ⌊x / (16 * ε)⌋₊ + v2)).trans (le_abs_self B)
        simpa only [Real.norm_eq_abs] using this
    have hsplit : (∫ x in (0 : ℝ)..(K' * (16 * ε)), g ε (16 * ⌊x / (16 * ε)⌋₊ + v2)) =
        ∫ x in (0 : ℝ)..3, g ε (16 * ⌊x / (16 * ε)⌋₊ + v2) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 3) (hint 3 _)]
      have : (∫ x in (3 : ℝ)..(K' * (16 * ε)), g ε (16 * ⌊x / (16 * ε)⌋₊ + v2)) = 0 := by
        rw [intervalIntegral.integral_of_le h3]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => hvan x hx.1
      rw [this, add_zero]
    have : ε * ∑ k ∈ range (K ε), g ε (16 * k + v2) =
      (1 / 16) * ∫ x in (0 : ℝ)..3, g ε (16 * ⌊x / (16 * ε)⌋₊ + v2) := by
      rw [← hsplit, ← hst, hs]; ring
    exact this
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have hfin : (1 / 256 : ℝ) * ∫ q in (0 : ℝ)..3, ∫ s in (0 : ℝ)..16, Φ s q =
      (1 / 16) * ∫ q in (0 : ℝ)..3, (1 / 16) * ∫ s in (0 : ℝ)..16, Φ s q := by
    rw [intervalIntegral.integral_const_mul]; ring
  rw [hfin]
  refine Tendsto.const_mul _ ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun ε => Measurable.aestronglyMeasurable ?_
    exact (measurable_from_nat (f := fun j : ℕ => g ε (16 * j + v2))).comp
      (Nat.measurable_floor.comp (measurable_id.div_const _))
  · exact Eventually.of_forall fun n => ae_of_all _ fun x _ => gB _ _
  · refine ae_of_all _ fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hqq : Tendsto (fun ε : ℝ => ((16 * ⌊x / (16 * ε)⌋₊ + v2 : ℕ) : ℝ) * ε) (𝓝[>] 0) (𝓝 x) := by
      have := floor_tendsto (l := 𝓝[>] (0 : ℝ)) (δ := fun ε => 16 * ε)
        (hev.mono fun ε hε => by positivity) (by simpa using hlim0.const_mul 16) hx.1.le
        (fun ε => (v2 : ℝ) * ε) (by simpa using hlim0.const_mul (v2 : ℝ))
      refine this.congr fun ε => ?_
      push_cast; ring
    refine inner hB hc v1 (fun ε => 16 * ⌊x / (16 * ε)⌋₊ + v2) ?_ _ hx.1 hqq
    have hinv : Tendsto (fun ε : ℝ => x / (16 * ε)) (𝓝[>] 0) atTop := by
      have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (show 0 < x / 16 by linarith [hx.1])
      refine this.congr fun ε => ?_
      rw [div_mul_eq_div_div, div_eq_mul_inv (x / 16)]
    have h1 : Tendsto (fun ε : ℝ => ⌊x / (16 * ε)⌋₊) (𝓝[>] 0) atTop :=
      tendsto_nat_floor_atTop.comp hinv
    refine tendsto_atTop_mono (fun ε => ?_) h1
    omega

end Tun

namespace Tun
open Finset Filter MeasureTheory Topology
open ArithmeticFunction (moebius)

lemma blk (f : ℕ → ℝ) (K : ℕ) : ∑ n ∈ range (16 * K), f n =
    ∑ v ∈ range 16, ∑ k ∈ range K, f (16 * k + v) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [mul_add, mul_one, sum_range_add, ih]
    simp only [sum_range_succ (n := K), sum_add_distrib]

lemma zsum (f : ZMod 16 → ℝ) : ∑ v ∈ range 16, f (v : ZMod 16) = ∑ x : ZMod 16, f x := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact ZMod.natCast_zmod_val (n := 16) i

/-- the full sum -/
noncomputable def T (Φ : ZMod 16 → ZMod 16 → ℝ → ℝ → ℝ) (ε : ℝ) (C : ℕ) : ℝ :=
  ∑ c ∈ Icc 1 C, (ε / (c : ℝ)) * ∑ a ∈ range (16 * c), Φ a c ((a : ℝ) / c) (c * ε)

noncomputable def I2 (f : ℝ → ℝ → ℝ) : ℝ := ∫ q in (0 : ℝ)..3, ∫ s in (0 : ℝ)..16, f s q

structure Good (Φ : ZMod 16 → ZMod 16 → ℝ → ℝ → ℝ) (B : ℝ) : Prop where
  bd : ∀ v w s q, |Φ v w s q| ≤ B
  ct : ∀ v w s q, 0 < q → ContinuousAt (fun p : ℝ × ℝ => Φ v w p.1 p.2) (s, q)
  z : ∀ v w s q, 2 < q → Φ v w s q = 0

variable {Φ : ZMod 16 → ZMod 16 → ℝ → ℝ → ℝ} {B : ℝ}

lemma T_cut (h : Good Φ B) {ε : ℝ} (hε : 0 < ε) {C C' : ℕ} (hC : 2 < ((C : ℝ) + 1) * ε)
    (hCC : C ≤ C') : T Φ ε C = T Φ ε C' := by
  unfold T
  refine sum_subset (Icc_subset_Icc_right hCC) fun c hc hc' => ?_
  have hcC : C + 1 ≤ c := by
    simp only [mem_Icc] at hc hc'; omega
  have : (C : ℝ) + 1 ≤ c := by exact_mod_cast hcC
  rw [sum_eq_zero fun a _ => h.z _ _ _ _ (by nlinarith), mul_zero]

lemma T_bd (h : Good Φ B) {ε : ℝ} (hε : 0 < ε) (C : ℕ) : |T Φ ε C| ≤ 32 * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (h.bd 0 0 0 0)
  unfold T
  have h1 : ∀ c ∈ Icc 1 C, |(ε / (c : ℝ)) * ∑ a ∈ range (16 * c), Φ a c ((a : ℝ) / c) (c * ε)| ≤
      if (c : ℝ) * ε ≤ 2 then 16 * B * ε else 0 := by
    intro c hc
    have hc1 : (0 : ℝ) < c := by exact_mod_cast (mem_Icc.1 hc).1
    split_ifs with h2
    · rw [abs_mul, abs_of_pos (by positivity)]
      have : |∑ a ∈ range (16 * c), Φ a c ((a : ℝ) / c) (c * ε)| ≤ 16 * c * B := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => h.bd _ _ _ _).trans ?_)
        simp
      calc _ ≤ (ε / c) * (16 * c * B) := by gcongr
        _ = 16 * B * ε := by field_simp
    · rw [sum_eq_zero fun a _ => h.z _ _ _ _ (not_le.1 h2), mul_zero, abs_zero]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : ((filter (fun c : ℕ => (c : ℝ) * ε ≤ 2) (Icc 1 C)).card : ℝ) ≤ 2 / ε := by
    have : filter (fun c : ℕ => (c : ℝ) * ε ≤ 2) (Icc 1 C) ⊆ Icc 1 ⌊2 / ε⌋₊ := by
      intro c hc
      simp only [mem_filter, mem_Icc] at hc ⊢
      exact ⟨hc.1.1, Nat.le_floor ((le_div_iff₀ hε).2 hc.2)⟩
    have h3 := card_le_card this
    rw [Nat.card_Icc] at h3
    calc _ ≤ ((⌊2 / ε⌋₊ : ℕ) : ℝ) := by exact_mod_cast h3
      _ ≤ _ := Nat.floor_le (by positivity)
  calc _ ≤ (2 / ε) * (16 * B * ε) := by gcongr
    _ = 32 * B := by field_simp; ring

lemma T_tendsto (h : Good Φ B) (C : ℝ → ℕ) (hC : ∀ ε, 0 < ε → 2 < ((C ε : ℝ) + 1) * ε) :
    Tendsto (fun ε => T Φ ε (C ε)) (𝓝[>] 0)
      (𝓝 ((1 / 256) * ∑ v : ZMod 16, ∑ w : ZMod 16, I2 (Φ v w))) := by
  set K : ℝ → ℕ := fun ε => ⌈1 / ε⌉₊ with hKdef
  have hK : ∀ ε, 0 < ε → 2 < 16 * ε * K ε := by
    intro ε hε
    have : 1 / ε ≤ K ε := Nat.le_ceil _
    rw [div_le_iff₀ hε] at this
    nlinarith
  have key : ∀ᶠ ε : ℝ in 𝓝[>] 0, T Φ ε (C ε) = ∑ w ∈ range 16, ∑ v ∈ range 16,
      ε * ∑ k ∈ range (K ε), (1 / ((16 * k + (w + 1) : ℕ) : ℝ)) *
      ∑ j ∈ range (16 * k + (w + 1)), Φ (v : ZMod 16) ((w : ZMod 16) + 1) ((16 * j + v : ℕ) / ((16 * k + (w + 1) : ℕ) : ℝ))
        (((16 * k + (w + 1) : ℕ) : ℝ) * ε) := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε (hε : 0 < ε)
    have e1 : T Φ ε (C ε) = T Φ ε (16 * K ε) := by
      rcases le_total (C ε) (16 * K ε) with hh | hh
      · exact T_cut h hε (hC ε hε) hh
      · refine (T_cut h hε ?_ hh).symm
        have := hK ε hε
        push_cast; nlinarith
    rw [e1]
    unfold T
    have e2 : ∀ f : ℕ → ℝ, ∑ c ∈ Icc 1 (16 * K ε), f c = ∑ n ∈ range (16 * K ε), f (n + 1) := by
      intro f
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 (16 * K ε) 1]
      rfl
    rw [e2, blk]
    refine sum_congr rfl fun w _ => ?_
    simp only [mul_sum (s := range (K ε))]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [blk, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have c16 : (16 : ZMod 16) = 0 := by decide
    have hz : ∀ j v : ℕ, ((16 * j + v : ℕ) : ZMod 16) = v := by
      intro j v; push_cast; rw [c16]; ring
    have hz' : (((16 * k + w + 1 : ℕ)) : ZMod 16) = (w : ZMod 16) + 1 := by
      push_cast; rw [c16]; ring
    simp only [hz, hz', ← add_assoc]
    ring
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have e3 : (1 / 256) * ∑ v : ZMod 16, ∑ w : ZMod 16, I2 (Φ v w) =
      ∑ w ∈ range 16, ∑ v ∈ range 16, (1 / 256) * I2 (Φ (v : ZMod 16) ((w : ZMod 16) + 1)) := by
    rw [zsum (fun w => ∑ v ∈ range 16, (1 / 256) * I2 (Φ (v : ZMod 16) (w + 1)))]
    have e4 := Equiv.sum_comp (Equiv.addRight (1 : ZMod 16)) (fun w => ∑ v ∈ range 16, (1 / 256) * I2 (Φ (v : ZMod 16) w))
    simp only [Equiv.coe_addRight] at e4
    rw [e4]
    simp_rw [← mul_sum]
    rw [sum_comm]
    congr 1
  rw [e3]
  refine tendsto_finsetSum _ fun w _ => tendsto_finsetSum _ fun v _ => ?_
  exact outer (h.bd _ _) (h.ct _ _) (h.z _ _) v (w + 1) (by omega) K hK

/-- the sum over coprime pairs -/
noncomputable def M (Φ : ZMod 16 → ZMod 16 → ℝ → ℝ → ℝ) (ε : ℝ) (C : ℕ) : ℝ :=
  ∑ c ∈ Icc 1 C, (ε / (c : ℝ)) * ∑ a ∈ range (16 * c),
    if a.Coprime c then Φ a c ((a : ℝ) / c) (c * ε) else 0

def tw (Φ : ZMod 16 → ZMod 16 → ℝ → ℝ → ℝ) (g : ℕ) : ZMod 16 → ZMod 16 → ℝ → ℝ → ℝ :=
  fun v w => Φ (g * v) (g * w)

lemma tw_good (h : Good Φ B) (g : ℕ) : Good (tw Φ g) B :=
  ⟨fun _ _ => h.bd _ _, fun _ _ => h.ct _ _, fun _ _ => h.z _ _⟩

lemma sum_mult (f : ℕ → ℝ) (g N : ℕ) (hg : 1 ≤ g) :
    ∑ a ∈ range (g * N), (if g ∣ a then f a else 0) = ∑ b ∈ range N, f (g * b) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun b _ => g * b) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_range] at hb ⊢
    exact ⟨Nat.mul_lt_mul_of_pos_left hb hg, dvd_mul_right _ _⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hg hab
  · intro a ha
    simp only [mem_filter, mem_range] at ha
    obtain ⟨b, rfl⟩ := ha.2
    exact ⟨b, mem_range.2 (Nat.lt_of_mul_lt_mul_left ha.1), rfl⟩
  · intros; rfl

lemma sum_mult' (f : ℕ → ℝ) (g C : ℕ) (hg : 1 ≤ g) :
    ∑ c ∈ Icc 1 C, (if g ∣ c then f c else 0) = ∑ b ∈ Icc 1 (C / g), f (g * b) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun b _ => g * b) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_Icc] at hb ⊢
    refine ⟨⟨Nat.mul_pos hg hb.1, ?_⟩, dvd_mul_right _ _⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg).1 hb.2
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hg hab
  · intro a ha
    simp only [mem_filter, mem_Icc] at ha
    obtain ⟨b, rfl⟩ := ha.2
    refine ⟨b, mem_Icc.2 ⟨Nat.pos_of_mul_pos_left ha.1.1, ?_⟩, rfl⟩
    rw [Nat.le_div_iff_mul_le hg, mul_comm]; exact ha.1.2
  · intros; rfl

lemma cop_moebius (a c C : ℕ) (hc : 1 ≤ c) (hcC : c ≤ C) :
    (if a.Coprime c then (1 : ℝ) else 0) =
      ∑ g ∈ Icc 1 C, if g ∣ a ∧ g ∣ c then (moebius g : ℝ) else 0 := by
  have h1 : ∑ g ∈ (a.gcd c).divisors, (moebius g : ℤ) = if a.gcd c = 1 then 1 else 0 :=
    by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply]
  have hg0 : a.gcd c ≠ 0 := by
    intro h; rw [Nat.gcd_eq_zero_iff] at h; omega
  rw [← sum_filter]
  have : filter (fun g => g ∣ a ∧ g ∣ c) (Icc 1 C) = (a.gcd c).divisors := by
    ext g
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, hg0⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.2 hc, (Nat.le_of_dvd hc h.2).trans hcC⟩, h⟩
  rw [this]
  have h2 : ((∑ g ∈ (a.gcd c).divisors, (moebius g : ℤ) : ℤ) : ℝ) = if a.gcd c = 1 then 1 else 0 := by
    rw [h1]; split_ifs <;> simp
  rw [Int.cast_sum] at h2
  rw [h2]

lemma M_eq (ε : ℝ) (C : ℕ) : M Φ ε C =
    ∑ g ∈ Icc 1 C, (moebius g : ℝ) / (g : ℝ) ^ 2 * T (tw Φ g) (g * ε) (C / g) := by
  have e1 : M Φ ε C = ∑ c ∈ Icc 1 C, ∑ g ∈ Icc 1 C, ∑ a ∈ range (16 * c),
      (if g ∣ a ∧ g ∣ c then (moebius g : ℝ) else 0) * ((ε / (c : ℝ)) * Φ a c ((a : ℝ) / c) (c * ε)) := by
    unfold M
    refine sum_congr rfl fun c hc => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul, ← cop_moebius a c C (mem_Icc.1 hc).1 (mem_Icc.1 hc).2]
    split_ifs <;> simp
  rw [e1, sum_comm]
  refine sum_congr rfl fun g hg => ?_
  have hg1 : 1 ≤ g := (mem_Icc.1 hg).1
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg1
  have e2 : ∀ c, ∑ a ∈ range (16 * c), (if g ∣ a ∧ g ∣ c then (moebius g : ℝ) else 0) *
      ((ε / (c : ℝ)) * Φ a c ((a : ℝ) / c) (c * ε)) = if g ∣ c then
      ∑ a ∈ range (16 * c), (if g ∣ a then (moebius g : ℝ) * ((ε / (c : ℝ)) * Φ a c ((a : ℝ) / c) (c * ε)) else 0)
      else 0 := by
    intro c
    by_cases h : g ∣ c
    · simp only [h, and_true, if_true]
      refine sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    · simp [h]
  simp_rw [e2]
  rw [sum_mult' _ g C hg1]
  unfold T
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb' : (0 : ℝ) < b := by exact_mod_cast (mem_Icc.1 hb).1
  rw [show 16 * (g * b) = g * (16 * b) by ring, sum_mult _ g _ hg1, mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold tw
  push_cast
  rw [mul_div_mul_left _ _ hg'.ne', show (g : ℝ) * b * ε = b * (g * ε) by ring]
  field_simp

lemma sq_summable : Summable fun g : ℕ => 1 / (g : ℝ) ^ 2 := by
  simp

lemma M_tendsto (h : Good Φ B) (C : ℝ → ℕ) (hC : ∀ ε, 0 < ε → 2 < ((C ε : ℝ) + 1) * ε) :
    Tendsto (fun ε => M Φ ε (C ε)) (𝓝[>] 0)
      (𝓝 (∑' g : ℕ, (moebius g : ℝ) / (g : ℝ) ^ 2 *
        ((1 / 256) * ∑ v : ZMod 16, ∑ w : ZMod 16, I2 (tw Φ g v w)))) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (h.bd 0 0 0 0)
  have e : ∀ ε, M Φ ε (C ε) = ∑' g : ℕ, if g ∈ Icc 1 (C ε) then
      (moebius g : ℝ) / (g : ℝ) ^ 2 * T (tw Φ g) (g * ε) (C ε / g) else 0 := by
    intro ε
    rw [M_eq, tsum_eq_sum (s := Icc 1 (C ε)) (fun g hg => if_neg hg)]
    exact sum_congr rfl fun g hg => (if_pos hg).symm
  simp_rw [e]
  have hmu : ∀ g : ℕ, |(moebius g : ℝ)| ≤ 1 := by
    intro g
    have := ArithmeticFunction.abs_moebius_le_one (n := g)
    exact_mod_cast this
  refine tendsto_tsum_of_dominated_convergence (bound := fun g : ℕ => 32 * B * (1 / (g : ℝ) ^ 2))
    (sq_summable.mul_left _) ?_ ?_
  · intro g
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    have hT := T_tendsto (tw_good h g) (fun δ => C (δ / g) / g) (by
      intro δ hδ
      have h1 := hC (δ / g) (by positivity)
      have h2 : C (δ / g) + 1 ≤ (C (δ / g) / g + 1) * g := by
        have := Nat.lt_div_mul_add (a := C (δ / g)) hg
        rw [add_mul, one_mul]; omega
      have h3 : (C (δ / g) : ℝ) + 1 ≤ (((C (δ / g) / g : ℕ) : ℝ) + 1) * g := by exact_mod_cast h2
      calc (2 : ℝ) < ((C (δ / g) : ℝ) + 1) * (δ / g) := h1
        _ ≤ (((C (δ / g) / g : ℕ) : ℝ) + 1) * g * (δ / g) := by gcongr
        _ = _ := by field_simp)
    have hlin : Tendsto (fun ε : ℝ => (g : ℝ) * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun ε : ℝ => (g : ℝ) * ε) (𝓝 0) (𝓝 (g * 0)) := tendsto_id.const_mul _
        rw [mul_zero] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε (hε : 0 < ε)
        exact mul_pos hg' hε
    refine Tendsto.congr' ?_ ((hT.comp hlin).const_mul _)
    have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / (g : ℝ) :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity))
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), hb] with ε (hε : 0 < ε) hε2
    have hgC : g ∈ Icc 1 (C ε) := by
      rw [mem_Icc]
      refine ⟨hg, ?_⟩
      have h1 := hC ε hε
      rw [lt_div_iff₀ hg'] at hε2
      have h3 : (g : ℝ) < (C ε : ℝ) + 1 := by
        by_contra hh
        rw [not_lt] at hh
        nlinarith
      have : g < C ε + 1 := by exact_mod_cast h3
      omega
    rw [if_pos hgC]
    simp only [Function.comp]
    rw [mul_div_cancel_left₀ _ hg'.ne']
  · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε (hε : 0 < ε)
    intro g
    split_ifs with hg
    · have hg' : (0 : ℝ) < g := by exact_mod_cast (mem_Icc.1 hg).1
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (g : ℝ) ^ 2)]
      have := T_bd (tw_good h g) (ε := g * ε) (by positivity) (C ε / g)
      calc _ ≤ 1 / (g : ℝ) ^ 2 * (32 * B) := by gcongr; exact hmu g
        _ = _ := by ring
    · simp only [norm_zero]; positivity

noncomputable def tl (g : ℕ) : ℝ := if 2 ≤ g ∧ Odd g then 1 / (g : ℝ) ^ 2 else 0

lemma tl_nonneg (g : ℕ) : 0 ≤ tl g := by
  unfold tl; split_ifs <;> positivity

lemma odd_tail : ∑' g : ℕ, tl g ≤ 1 / 4 := by
  refine Real.tsum_le_of_sum_range_le tl_nonneg fun n => ?_
  have : ∀ k : ℕ, ∑ g ∈ range (2 * k + 2), tl g ≤ 1 / 4 - 1 / (4 * (k + 1 : ℝ)) := by
    intro k
    induction k with
    | zero => simp [sum_range_succ, tl]
    | succ k ih =>
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by ring, sum_range_succ, sum_range_succ]
      have z1 : tl (2 * k + 2) = 0 := if_neg (by
        rintro ⟨_, h⟩
        exact (Nat.not_odd_iff_even.2 ⟨k + 1, by ring⟩) h)
      have z2 : tl (2 * k + 2 + 1) = 1 / (2 * (k : ℝ) + 3) ^ 2 := by
        unfold tl
        rw [if_pos ⟨by omega, ⟨k + 1, by ring⟩⟩]
        push_cast; ring
      rw [z1, z2, add_zero]
      have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      have h1 : 1 / (2 * (k : ℝ) + 3) ^ 2 ≤ 1 / (4 * (((k : ℝ) + 1) * (k + 1 + 1))) := by
        apply one_div_le_one_div_of_le (by positivity); nlinarith
      have h2 : 1 / (4 * (((k : ℝ) + 1) * (k + 1 + 1))) = 1 / (4 * (k + 1 : ℝ)) - 1 / (4 * (k + 1 + 1 : ℝ)) := by
        field_simp; ring
      linarith
  have h1 : ∑ g ∈ range n, tl g ≤ ∑ g ∈ range (2 * n + 2), tl g :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun g _ _ => tl_nonneg g
  have h2 : 0 ≤ 1 / (4 * (n + 1 : ℝ)) := by positivity
  linarith [this n]

lemma tw_odd (g : ℕ) (hg : Odd g) : ∑ v : ZMod 16, ∑ w : ZMod 16, I2 (tw Φ g v w) =
    ∑ v : ZMod 16, ∑ w : ZMod 16, I2 (Φ v w) := by
  have hc : g.Coprime 16 := by
    rw [show 16 = 2 ^ 4 by norm_num]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hg)
  set u := ZMod.unitOfCoprime g hc
  have hu : (u : ZMod 16) = g := ZMod.coe_unitOfCoprime g hc
  rw [← Equiv.sum_comp (Units.mulLeft u) (fun v => ∑ w : ZMod 16, I2 (Φ v w))]
  refine sum_congr rfl fun v _ => ?_
  rw [← Equiv.sum_comp (Units.mulLeft u) (fun w => I2 (Φ _ w))]
  refine sum_congr rfl fun w _ => ?_
  simp [tw, hu]

/-- positive limit -/
lemma M_pos (h : Good Φ B) (C : ℝ → ℕ) (hC : ∀ ε, 0 < ε → 2 < ((C ε : ℝ) + 1) * ε)
    (hnn : ∀ v w s q, 0 ≤ Φ v w s q) (hprim : ∀ v w : ZMod 16, 8 * v = 0 → 8 * w = 0 → ∀ s q, Φ v w s q = 0)
    (v0 w0 : ZMod 16) (hpos : 0 < I2 (Φ v0 w0)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun ε => M Φ ε (C ε)) (𝓝[>] 0) (𝓝 L) := by
  refine ⟨_, ?_, M_tendsto h C hC⟩
  set L := (1 / 256) * ∑ v : ZMod 16, ∑ w : ZMod 16, I2 (Φ v w) with hL
  have hI : ∀ v w, 0 ≤ I2 (Φ v w) := by
    intro v w
    unfold I2
    refine intervalIntegral.integral_nonneg (by norm_num) fun q _ => ?_
    exact intervalIntegral.integral_nonneg (by norm_num) fun s _ => hnn _ _ _ _
  have hLpos : 0 < L := by
    refine mul_pos (by norm_num) (sum_pos' (fun v _ => sum_nonneg fun w _ => hI v w) ⟨v0, mem_univ _, ?_⟩)
    exact sum_pos' (fun w _ => hI v0 w) ⟨w0, mem_univ _, hpos⟩
  have hterm : ∀ g : ℕ, (moebius g : ℝ) / (g : ℝ) ^ 2 *
        ((1 / 256) * ∑ v : ZMod 16, ∑ w : ZMod 16, I2 (tw Φ g v w)) =
        if Odd g then (moebius g : ℝ) / (g : ℝ) ^ 2 * L else 0 := by
    intro g
    split_ifs with hg
    · rw [tw_odd g hg]
    · rw [Nat.not_odd_iff_even] at hg
      obtain ⟨k, rfl⟩ := hg
      have : ∀ v w, I2 (tw Φ (k + k) v w) = 0 := by
        intro v w
        have hz : ∀ x : ZMod 16, 8 * (((k + k : ℕ) : ZMod 16) * x) = 0 := by
          intro x
          have c16 : (16 : ZMod 16) = 0 := by decide
          push_cast
          calc (8 : ZMod 16) * (((k : ZMod 16) + k) * x) = 16 * (k * x) := by ring
            _ = 0 := by rw [c16, zero_mul]
        unfold I2 tw
        simp only [hprim _ _ (hz v) (hz w)]
        simp
      simp [this]
  simp_rw [hterm]
  have hmu : ∀ g : ℕ, |(moebius g : ℝ)| ≤ 1 := by
    intro g
    have := ArithmeticFunction.abs_moebius_le_one (n := g)
    exact_mod_cast this
  have hsum : Summable fun g : ℕ => if Odd g then (moebius g : ℝ) / (g : ℝ) ^ 2 * L else 0 := by
    refine Summable.of_norm_bounded (sq_summable.mul_left L) fun g => ?_
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hLpos, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (g : ℝ) ^ 2),
        mul_comm]
      gcongr; exact hmu g
    · simp only [norm_zero]; positivity
  have htl : Summable tl := by
    refine Summable.of_nonneg_of_le tl_nonneg (fun g => ?_) sq_summable
    unfold tl; split_ifs
    · exact le_rfl
    · positivity
  have hlow : ∀ g : ℕ, (if g = 1 then L else 0) - L * tl g ≤
      if Odd g then (moebius g : ℝ) / (g : ℝ) ^ 2 * L else 0 := by
    intro g
    rcases eq_or_ne g 1 with rfl | h1
    · simp [tl]
    rw [if_neg h1, zero_sub]
    unfold tl
    by_cases ho : Odd g
    · have h2 : 2 ≤ g := by rcases ho with ⟨k, rfl⟩; omega
      rw [if_pos ho, if_pos ⟨h2, ho⟩]
      have := (abs_le.1 (hmu g)).1
      have hgp : (0 : ℝ) ≤ 1 / (g : ℝ) ^ 2 := by positivity
      have h3 : (moebius g : ℝ) / (g : ℝ) ^ 2 * L - -(L * (1 / (g : ℝ) ^ 2)) =
        (1 / (g : ℝ) ^ 2) * L * ((moebius g : ℝ) + 1) := by ring
      have h4 : 0 ≤ (1 / (g : ℝ) ^ 2) * L * ((moebius g : ℝ) + 1) :=
        mul_nonneg (mul_nonneg hgp hLpos.le) (by linarith)
      linarith
    · rw [if_neg ho, if_neg (fun h => ho h.2)]; simp
  have hs1 : Summable fun g : ℕ => if g = 1 then L else 0 := (hasSum_ite_eq 1 L).summable
  have := (hs1.sub (htl.mul_left L)).tsum_le_tsum hlow hsum
  rw [(hs1.tsum_sub (htl.mul_left L)), tsum_ite_eq, tsum_mul_left] at this
  have h5 := mul_le_mul_of_nonneg_left odd_tail hLpos.le
  linarith

end Tun

namespace Tun
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

noncomputable def w (t : ℝ) : ℝ := max 0 (min 1 (4 * t - 1))

lemma w_cont : Continuous w := by unfold w; fun_prop
lemma w_nonneg (t : ℝ) : 0 ≤ w t := le_max_left _ _
lemma w_le (t : ℝ) : w t ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma w_zero {t : ℝ} (h : t ≤ 1 / 4) : w t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))
lemma w_one {t : ℝ} (h : 1 / 2 ≤ t) : w t = 1 := by
  unfold w
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- the term of the partition sum -/
noncomputable def e (p : ℤ × ℤ) (z : ℍ) : ℝ :=
  if IsCoprime p.1 p.2 then w (z.im / ((p.1 * z.re + p.2) ^ 2 + (p.1 * z.im) ^ 2)) else 0

lemma e_nonneg (p : ℤ × ℤ) (z : ℍ) : 0 ≤ e p z := by
  unfold e; split_ifs
  · exact w_nonneg _
  · exact le_rfl

lemma den_pos {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) (z : ℍ) :
    0 < (p.1 * z.re + p.2) ^ 2 + (p.1 * z.im) ^ 2 := by
  by_cases h1 : p.1 = 0
  · have : p.2 ≠ 0 := by
      intro h2; rw [h1, h2] at h; exact not_isCoprime_zero_zero h
    have h3 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast this
    rw [h1]; simp; positivity
  · have h3 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast h1
    have := z.im_pos
    positivity

lemma e_cont (p : ℤ × ℤ) : Continuous (e p) := by
  unfold e
  split_ifs with h
  · refine w_cont.comp ?_
    have h1 : Continuous fun z : ℍ => z.im := UpperHalfPlane.continuous_im
    have h2 : Continuous fun z : ℍ => z.re := UpperHalfPlane.continuous_re
    exact h1.div (by fun_prop) fun z => (den_pos h z).ne'
  · exact continuous_const

/-- locally only finitely many terms -/
lemma loc (A B Y : ℝ) (hB : 0 < B) : ∃ S : Finset (ℤ × ℤ), ∀ z : ℍ, |z.re| ≤ A → B ≤ z.im →
    z.im ≤ Y → ∀ p ∉ S, e p z = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * Y / B ^ 2)
  obtain ⟨m, hm⟩ := exists_nat_gt (n * A + 4 * Y + 1)
  refine ⟨Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(m : ℤ)) m, fun z h1 h2 h3 p hp => ?_⟩
  unfold e
  split_ifs with hc
  · refine w_zero ?_
    have hd := den_pos hc z
    rw [div_le_iff₀ hd]
    by_contra hlt
    push Not at hlt
    apply hp
    have hp1 : |p.1| ≤ (n : ℤ) := by
      have e1 : ((p.1 : ℝ) * z.im) ^ 2 < 4 * Y := by nlinarith [sq_nonneg ((p.1 : ℝ) * z.re + p.2)]
      have e2 : (p.1 : ℝ) ^ 2 * B ^ 2 ≤ ((p.1 : ℝ) * z.im) ^ 2 := by
        rw [mul_pow]; gcongr
      have e3 : (p.1 : ℝ) ^ 2 < n := by
        refine lt_trans ?_ hn
        rw [lt_div_iff₀ (by positivity)]; linarith
      have e4 : p.1 ^ 2 < (n : ℤ) := by exact_mod_cast e3
      have e5 : |p.1| ≤ p.1 ^ 2 := by
        rw [← sq_abs]
        have := abs_nonneg p.1
        rcases this.eq_or_lt with h | h
        · rw [← h]; norm_num
        · nlinarith
      omega
    have hp2 : |p.2| ≤ (m : ℤ) := by
      have e1 : ((p.1 : ℝ) * z.re + p.2) ^ 2 < 4 * Y := by nlinarith [sq_nonneg ((p.1 : ℝ) * z.im)]
      have e2 : |(p.1 : ℝ) * z.re + p.2| ≤ 4 * Y + 1 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg ((p.1 : ℝ) * z.re + p.2 + 1), sq_nonneg ((p.1 : ℝ) * z.re + p.2 - 1)]
      have e3 : |(p.1 : ℝ) * z.re| ≤ n * A := by
        rw [abs_mul]
        have : |(p.1 : ℝ)| ≤ n := by exact_mod_cast hp1
        gcongr
      have e4 : |(p.2 : ℝ)| ≤ m := by
        have : (p.2 : ℝ) = ((p.1 : ℝ) * z.re + p.2) - (p.1 : ℝ) * z.re := by ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        linarith
      exact_mod_cast e4
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, ← abs_le, ← abs_le]
    exact ⟨hp1, hp2⟩
  · rfl

noncomputable def E (z : ℍ) : ℝ := ∑' p, e p z

lemma e_summable (z : ℍ) : Summable fun p => e p z := by
  obtain ⟨S, hS⟩ := loc |z.re| z.im z.im z.im_pos
  exact summable_of_ne_finset_zero (s := S) fun p hp => hS z le_rfl le_rfl le_rfl p hp

lemma E_cont : Continuous E := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨S, hS⟩ := loc (|z.re| + 1) (z.im / 2) (2 * z.im) (by have := z.im_pos; positivity)
  have hz := z.im_pos
  have ev : E =ᶠ[𝓝 z] fun z => ∑ p ∈ S, e p z := by
    have h1 : ∀ᶠ z' : ℍ in 𝓝 z, |z'.re| < |z.re| + 1 :=
      ((UpperHalfPlane.continuous_re.abs).tendsto z).eventually (eventually_lt_nhds (by linarith))
    have h2 : ∀ᶠ z' : ℍ in 𝓝 z, z.im / 2 < z'.im :=
      (UpperHalfPlane.continuous_im.tendsto z).eventually (eventually_gt_nhds (by linarith))
    have h3 : ∀ᶠ z' : ℍ in 𝓝 z, z'.im < 2 * z.im :=
      (UpperHalfPlane.continuous_im.tendsto z).eventually (eventually_lt_nhds (by linarith))
    filter_upwards [h1, h2, h3] with z' a b c
    exact tsum_eq_sum fun p hp => hS z' a.le b.le c.le p hp
  refine ContinuousAt.congr ?_ ev.symm
  exact (continuous_finsetSum _ fun p _ => e_cont p).continuousAt

lemma coe_smul' (g : SL(2, ℤ)) (z : ℍ) : ((g • z : ℍ) : ℂ) =
    (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) / (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) := by
  rw [coe_specialLinearGroup_apply]
  simp

lemma det' (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

lemma denom_ne (g : SL(2, ℤ)) (z : ℍ) : ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp at h1 h2
  rcases h1 with h1 | h1
  · rw [h1] at h2
    simp at h2
    have := det' g
    rw [h1, h2] at this; simp at this
  · exact z.im_pos.ne' h1

lemma im_smul' (g : SL(2, ℤ)) (z : ℍ) : (g • z).im =
    z.im / ((((g 1 0 : ℤ) : ℝ) * z.re + (g 1 1 : ℤ)) ^ 2 + (((g 1 0 : ℤ) : ℝ) * z.im) ^ 2) := by
  have := ModularGroup.im_smul_eq_div_normSq g z
  rw [this]
  congr 1
  rw [ModularGroup.denom_apply, Complex.normSq_apply]
  simp
  ring

/-- action on rows -/
def ra (g : SL(2, ℤ)) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * g 0 0 + p.2 * g 1 0, p.1 * g 0 1 + p.2 * g 1 1)

lemma ra_mul (g h : SL(2, ℤ)) (p : ℤ × ℤ) : ra h (ra g p) = ra (g * h) p := by
  unfold ra
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> ring

lemma ra_one (p : ℤ × ℤ) : ra 1 p = p := by
  unfold ra; simp

def raEquiv (g : SL(2, ℤ)) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun := ra g
  invFun := ra g⁻¹
  left_inv p := by rw [ra_mul, mul_inv_cancel, ra_one]
  right_inv p := by rw [ra_mul, inv_mul_cancel, ra_one]

lemma ra_coprime (g : SL(2, ℤ)) (p : ℤ × ℤ) (h : IsCoprime p.1 p.2) :
    IsCoprime (ra g p).1 (ra g p).2 := by
  obtain ⟨a, b, hab⟩ := h
  have hd := det' g
  refine ⟨a * g 1 1 - b * g 0 1, b * g 0 0 - a * g 1 0, ?_⟩
  unfold ra
  linear_combination (a * p.1 + b * p.2) * hd + hab

lemma ra_coprime_iff (g : SL(2, ℤ)) (p : ℤ × ℤ) :
    IsCoprime (ra g p).1 (ra g p).2 ↔ IsCoprime p.1 p.2 := by
  refine ⟨fun h => ?_, ra_coprime g p⟩
  have := ra_coprime g⁻¹ _ h
  rwa [ra_mul, mul_inv_cancel, ra_one] at this

lemma e_smul (g : SL(2, ℤ)) (p : ℤ × ℤ) (z : ℍ) : e p (g • z) = e (ra g p) z := by
  unfold e
  by_cases h : IsCoprime p.1 p.2
  · rw [if_pos h, if_pos (ra_coprime g p h)]
    congr 1
    have hr : ∀ (q : ℤ × ℤ) (z : ℍ), ((q.1 : ℝ) * z.re + q.2) ^ 2 + (q.1 * z.im) ^ 2 =
        Complex.normSq ((q.1 : ℂ) * z + q.2) := by
      intro q z
      rw [Complex.normSq_apply]; simp; ring
    rw [hr, hr, im_smul']
    have hr' := hr (g 1 0, g 1 1) z
    simp only at hr'
    rw [hr']
    rw [div_div, ← Complex.normSq_mul]
    congr 2
    rw [coe_smul']
    have hne := denom_ne g z
    unfold ra
    push_cast
    field_simp
    ring
  · rw [if_neg h, if_neg (fun h' => h ((ra_coprime_iff g p).1 h'))]

lemma E_smul (g : SL(2, ℤ)) (z : ℍ) : E (g • z) = E z := by
  unfold E
  simp_rw [e_smul]
  exact (raEquiv g).tsum_eq (fun p => e p z)

lemma one_le_E (z : ℍ) : 1 ≤ E z := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_one_half_le_im_smul z
  have h1 : e (g 1 0, g 1 1) z = 1 := by
    unfold e
    have hc : IsCoprime (g 1 0) (g 1 1) := by
      refine ⟨-g 0 1, g 0 0, ?_⟩
      linear_combination det' g
    rw [if_pos hc, ← im_smul']
    exact w_one hg
  rw [← h1]
  exact (e_summable z).le_tsum _ fun p _ => e_nonneg p z

/-- data -/
structure Dat (F : ℍ → ℝ) (M : ℝ) : Prop where
  ct : Continuous F
  nn : ∀ z, 0 ≤ F z
  bd : ∀ z, F z ≤ M
  inv : ∀ g : SL(2, ℤ), (16 : ℤ) ∣ g 1 0 → ∀ z, F (g • z) = F z

variable {F : ℍ → ℝ} {M₀ : ℝ}

lemma Dat.div (h : Dat F M₀) : Dat (fun z => F z / E z) M₀ where
  ct := h.ct.div E_cont fun z => (zero_lt_one.trans_le (one_le_E z)).ne'
  nn z := div_nonneg (h.nn z) (zero_le_one.trans (one_le_E z))
  bd z := (div_le_self (h.nn z) (one_le_E z)).trans (h.bd z)
  inv g hg z := by simp only [h.inv g hg z, E_smul]

/-- the point -/
noncomputable def pt (s q t : ℝ) : ℍ := ofComplex ((s : ℂ) - 1 / ((q : ℂ) * (t + q * I)))

lemma im_aux (s A B : ℝ) : ((s : ℂ) - ((A : ℂ) - (B : ℂ) * I)).im = B := by simp

lemma smul_cont (g : SL(2, ℤ)) : Continuous fun z : ℍ => g • z := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have : (UpperHalfPlane.coe ∘ fun z : ℍ => g • z) = fun z : ℍ =>
    (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) / (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) :=
    funext fun z => coe_smul' g z
  rw [this]
  have hc := UpperHalfPlane.continuous_coe
  exact Continuous.div (by fun_prop) (by fun_prop) (denom_ne g)

lemma pt_im {s q t : ℝ} (hq : 0 < q) : 0 < ((s : ℂ) - 1 / ((q : ℂ) * (t + q * I))).im := by
  have hne : (t : ℂ) + q * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hq.ne' this
  have : (1 : ℂ) / ((q : ℂ) * (t + q * I)) = (t - q * I) / (q * ((t : ℂ) ^ 2 + (q : ℂ) ^ 2)) := by
    have h2 : (t : ℂ) ^ 2 + (q : ℂ) ^ 2 = (t + q * I) * (t - q * I) := by
      linear_combination (q : ℂ) ^ 2 * Complex.I_sq
    have hne' : (t : ℂ) - q * I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      exact hq.ne' this
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [h2]; field_simp
  rw [this]
  have h3 : ((t : ℂ) - q * I) / (q * ((t : ℂ) ^ 2 + (q : ℂ) ^ 2)) =
      ((t / (q * (t ^ 2 + q ^ 2)) : ℝ) : ℂ) - ((1 / (t ^ 2 + q ^ 2) : ℝ) : ℂ) * I := by
    have hne2 : ((t : ℂ) ^ 2 + (q : ℂ) ^ 2) ≠ 0 := by
      have : (0 : ℝ) < t ^ 2 + q ^ 2 := by positivity
      exact_mod_cast this.ne'
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast; field_simp
  rw [h3, im_aux]
  positivity

lemma pt_coe {s q t : ℝ} (hq : 0 < q) : ((pt s q t : ℍ) : ℂ) = (s : ℂ) - 1 / ((q : ℂ) * (t + q * I)) := by
  unfold pt
  rw [ofComplex_apply_of_im_pos (pt_im hq)]

lemma ofComplex_contAt {z : ℂ} (hz : 0 < z.im) : ContinuousAt ofComplex z :=
  (contMDiffAt_ofComplex (n := 0) hz).continuousAt

lemma pt_cont {s q t : ℝ} (hq : 0 < q) : ContinuousAt (fun p : ℝ × ℝ => pt p.1 p.2 t) (s, q) := by
  unfold pt
  refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.1 : ℂ) - 1 / ((p.2 : ℂ) * (t + p.2 * I)))
    (x := (s, q)) (ofComplex_contAt (pt_im hq)) ?_
  have hne : (t : ℂ) + q * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hq.ne' this
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ContinuousAt.sub (by fun_prop) (ContinuousAt.div continuousAt_const (by fun_prop) ?_)
  exact mul_ne_zero hq' hne

lemma pt_cont_t {s q : ℝ} (hq : 0 < q) : Continuous fun t => pt s q t := by
  rw [continuous_iff_continuousAt]
  intro t
  unfold pt
  refine ContinuousAt.comp (f := fun t : ℝ => (s : ℂ) - 1 / ((q : ℂ) * (t + q * I)))
    (ofComplex_contAt (pt_im hq)) ?_
  have hne : (t : ℂ) + q * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hq.ne' this
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ContinuousAt.sub (by fun_prop) (ContinuousAt.div continuousAt_const (by fun_prop) ?_)
  exact mul_ne_zero hq' hne

/-- one coset -/
noncomputable def Ψ (F : ℍ → ℝ) (g : SL(2, ℤ)) (s q : ℝ) : ℝ :=
  ∫ t in (-2 : ℝ)..2, F (g⁻¹ • pt s q t) * w (1 / (t ^ 2 + q ^ 2))

open Classical in
noncomputable def Φ (F : ℍ → ℝ) (v u : ZMod 16) (s q : ℝ) : ℝ :=
  if h : 0 < q ∧ ∃ g : SL(2, ℤ), ((g 0 0 : ℤ) : ZMod 16) = v ∧ ((g 1 0 : ℤ) : ZMod 16) = u then
    Ψ F h.2.choose s q else 0

lemma Ψ_wd (h : Dat F M₀) (g g' : SL(2, ℤ)) (h0 : ((g 0 0 : ℤ) : ZMod 16) = (g' 0 0 : ℤ))
    (h1 : ((g 1 0 : ℤ) : ZMod 16) = (g' 1 0 : ℤ)) (s q : ℝ) : Ψ F g s q = Ψ F g' s q := by
  unfold Ψ
  congr 1
  ext t
  congr 1
  have : g'⁻¹ • pt s q t = (g'⁻¹ * g) • (g⁻¹ • pt s q t) := by
    rw [← mul_smul]; congr 1; group
  rw [this]
  refine (h.inv _ ?_ _).symm
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 ?_
  have e1 : (g'⁻¹ * g) 1 0 = -(g' 1 0) * g 0 0 + g' 0 0 * g 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp
  rw [e1]
  push_cast
  rw [h0, h1]
  ring

lemma Φ_eq (h : Dat F M₀) (g : SL(2, ℤ)) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    Φ F (g 0 0 : ℤ) (g 1 0 : ℤ) s q = Ψ F g s q := by
  unfold Φ
  have hex : ∃ g' : SL(2, ℤ), ((g' 0 0 : ℤ) : ZMod 16) = (g 0 0 : ℤ) ∧
      ((g' 1 0 : ℤ) : ZMod 16) = (g 1 0 : ℤ) := ⟨g, rfl, rfl⟩
  rw [dif_pos ⟨hq, hex⟩]
  exact Ψ_wd h _ _ hex.choose_spec.1 hex.choose_spec.2 s q

lemma Ψ_bd (h : Dat F M₀) (g : SL(2, ℤ)) (s q : ℝ) : |Ψ F g s q| ≤ 4 * M₀ := by
  unfold Ψ
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-2 : ℝ)) (b := 2) (C := M₀)
    (f := fun t => F (g⁻¹ • pt s q t) * w (1 / (t ^ 2 + q ^ 2))) (by
      intro t _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nn _) (w_nonneg _))]
      have h1 := h.bd (g⁻¹ • pt s q t)
      have h2 := h.nn (g⁻¹ • pt s q t)
      have h3 := w_le (1 / (t ^ 2 + q ^ 2))
      have h4 := w_nonneg (1 / (t ^ 2 + q ^ 2))
      nlinarith)
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [show (2 : ℝ) - -2 = 4 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  ring

lemma Ψ_cont (h : Dat F M₀) (g : SL(2, ℤ)) {s q : ℝ} (hq : 0 < q) :
    ContinuousAt (fun p : ℝ × ℝ => Ψ F g p.1 p.2) (s, q) := by
  unfold Ψ
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, q), 0 < p.2 :=
    (continuous_snd.tendsto (s, q)).eventually (eventually_gt_nhds hq)
  have hne : ∀ (q t : ℝ), 0 < q → t ^ 2 + q ^ 2 ≠ 0 := fun q t hq => by positivity
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M₀) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hev] with p hp
    refine Continuous.aestronglyMeasurable ?_
    refine (h.ct.comp ((smul_cont g⁻¹).comp (pt_cont_t hp))).mul (w_cont.comp ?_)
    exact continuous_const.div (by fun_prop) fun t => hne p.2 t hp
  · refine Eventually.of_forall fun p => ae_of_all _ fun t _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nn _) (w_nonneg _))]
    have h1 := h.bd (g⁻¹ • pt p.1 p.2 t)
    have h2 := h.nn (g⁻¹ • pt p.1 p.2 t)
    have h3 := w_le (1 / (t ^ 2 + p.2 ^ 2))
    have h4 := w_nonneg (1 / (t ^ 2 + p.2 ^ 2))
    nlinarith
  · refine ae_of_all _ fun t _ => ?_
    refine ContinuousAt.mul ?_ ?_
    · exact ContinuousAt.comp (f := fun p : ℝ × ℝ => pt p.1 p.2 t)
        (g := fun z => F (g⁻¹ • z)) (h.ct.comp (smul_cont g⁻¹)).continuousAt (pt_cont hq)
    · refine ContinuousAt.comp (f := fun p : ℝ × ℝ => 1 / (t ^ 2 + p.2 ^ 2)) (g := w)
        w_cont.continuousAt ?_
      exact ContinuousAt.div continuousAt_const (by fun_prop) (hne q t hq)

lemma Ψ_zero (g : SL(2, ℤ)) (s : ℝ) {q : ℝ} (hq : 2 < q) : Ψ F g s q = 0 := by
  unfold Ψ
  have : ∀ t : ℝ, w (1 / (t ^ 2 + q ^ 2)) = 0 := by
    intro t
    refine w_zero ?_
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [sq_nonneg t]
  simp only [this, mul_zero, intervalIntegral.integral_zero]

lemma Φ_good (h : Dat F M₀) : Good (Φ F) (4 * M₀) where
  bd v u s q := by
    unfold Φ
    split_ifs with hh
    · exact Ψ_bd h _ _ _
    · have : 0 ≤ M₀ := (h.nn UpperHalfPlane.I).trans (h.bd _)
      simpa using this
  ct v u s q hq := by
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, q), 0 < p.2 :=
      (continuous_snd.tendsto (s, q)).eventually (eventually_gt_nhds hq)
    by_cases hh : ∃ g : SL(2, ℤ), ((g 0 0 : ℤ) : ZMod 16) = v ∧ ((g 1 0 : ℤ) : ZMod 16) = u
    · obtain ⟨g, rfl, rfl⟩ := hh
      refine (Ψ_cont h g hq).congr ?_
      filter_upwards [hev] with p hp
      exact (Φ_eq h g p.1 hp).symm
    · refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
      refine Eventually.of_forall fun p => ?_
      have hn : ¬ (0 < p.2 ∧ ∃ g : SL(2, ℤ), ((g 0 0 : ℤ) : ZMod 16) = v ∧ ((g 1 0 : ℤ) : ZMod 16) = u) :=
        fun h' => hh h'.2
      change 0 = Φ F v u p.1 p.2
      unfold Φ
      rw [dif_neg hn]
  z v u s q hq := by
    unfold Φ
    split_ifs with hh
    · exact Ψ_zero _ _ hq
    · rfl

lemma Φ_nonneg (h : Dat F M₀) (v u : ZMod 16) (s q : ℝ) : 0 ≤ Φ F v u s q := by
  unfold Φ
  split_ifs with hh
  · unfold Ψ
    exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => mul_nonneg (h.nn _) (w_nonneg _)
  · exact le_rfl

lemma Φ_prim (v u : ZMod 16) (hv : 8 * v = 0) (hu : 8 * u = 0) (s q : ℝ) : Φ F v u s q = 0 := by
  unfold Φ
  refine dif_neg ?_
  rintro ⟨_, g, rfl, rfl⟩
  have hd := congrArg (fun x : ℤ => (x : ZMod 16)) (det' g)
  push_cast at hd
  have : (8 : ZMod 16) = 0 := by
    calc (8 : ZMod 16) = 8 * (((g 0 0 : ℤ) : ZMod 16) * (g 1 1 : ℤ) - (g 0 1 : ℤ) * (g 1 0 : ℤ)) := by
          rw [hd, mul_one]
      _ = (8 * ((g 0 0 : ℤ) : ZMod 16)) * (g 1 1 : ℤ) - (g 0 1 : ℤ) * (8 * ((g 1 0 : ℤ) : ZMod 16)) := by ring
      _ = 0 := by rw [hv, hu]; ring
  exact absurd this (by decide)

end Tun

namespace Tun
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

variable {F G : ℍ → ℝ} {M₀ : ℝ}

/-- the point on the horocycle -/
noncomputable def zz (x y : ℝ) : ℍ := ofComplex ((x : ℂ) + y * I)

lemma zz_im_pos (x : ℝ) {y : ℝ} (hy : 0 < y) : 0 < ((x : ℂ) + y * I).im := by simpa using hy

lemma zz_coe (x : ℝ) {y : ℝ} (hy : 0 < y) : ((zz x y : ℍ) : ℂ) = (x : ℂ) + y * I := by
  unfold zz
  rw [ofComplex_apply_of_im_pos (zz_im_pos x hy)]

lemma zz_re (x : ℝ) {y : ℝ} (hy : 0 < y) : (zz x y).re = x := by
  rw [← UpperHalfPlane.coe_re, zz_coe x hy]; simp

lemma zz_im (x : ℝ) {y : ℝ} (hy : 0 < y) : (zz x y).im = y := by
  rw [← UpperHalfPlane.coe_im, zz_coe x hy]; simp

lemma zz_cont {y : ℝ} (hy : 0 < y) : Continuous fun x => zz x y := by
  rw [continuous_iff_continuousAt]
  intro x
  unfold zz
  exact ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + y * I) (ofComplex_contAt (zz_im_pos x hy))
    (by fun_prop)

lemma G_per (h : Dat G M₀) (x : ℝ) {y : ℝ} (hy : 0 < y) (n : ℤ) : G (zz (x + n) y) = G (zz x y) := by
  have : zz (x + n) y = (ModularGroup.T ^ n) • zz x y := by
    ext
    rw [ModularGroup.coe_T_zpow_smul_eq, zz_coe _ hy, zz_coe _ hy]
    push_cast; ring
  rw [this, h.inv]
  rw [ModularGroup.coe_T_zpow]
  simp

noncomputable def hh (G : ℍ → ℝ) (c d : ℤ) (y x : ℝ) : ℝ :=
  G (zz x y) * w (y / ((c * x + d) ^ 2 + (c * y) ^ 2))

lemma hh_shift (h : Dat G M₀) (c d k : ℤ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    hh G c (d + c * k) y x = hh G c d y (x + k) := by
  unfold hh
  rw [G_per h x hy]
  congr 3
  push_cast; ring

lemma hh_cont (h : Dat G M₀) (c d : ℤ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    Continuous (hh G c d y) := by
  unfold hh
  refine (h.ct.comp (zz_cont hy)).mul (w_cont.comp (continuous_const.div (by fun_prop) fun x => ?_))
  have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  positivity

lemma hh_zero (c d : ℤ) {y x : ℝ} (hy : 0 < y) (hc : c ≠ 0)
    (hx : 4 * y ≤ (c * x + d) ^ 2 + (c * y) ^ 2) : hh G c d y x = 0 := by
  unfold hh
  rw [w_zero, mul_zero]
  have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma hh_int (h : Dat G M₀) (c d : ℤ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    Integrable (hh G c d y) := by
  refine (hh_cont h c d hc hy).integrable_of_hasCompactSupport ?_
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  refine HasCompactSupport.intro (K := Set.Icc (-((4 * y + 1 + |(d : ℝ)|))) (4 * y + 1 + |(d : ℝ)|)) isCompact_Icc fun x hx => ?_
  refine hh_zero c d hy hc ?_
  by_contra hlt
  push Not at hlt
  apply hx
  have h1 : ((c : ℝ) * x + d) ^ 2 < 4 * y := by nlinarith [sq_nonneg ((c : ℝ) * y)]
  have h2 : |(c : ℝ) * x + d| ≤ 4 * y + 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((c : ℝ) * x + d + 1), sq_nonneg ((c : ℝ) * x + d - 1)]
  have h3 : |(c : ℝ) * x| ≤ 4 * y + 1 + |(d : ℝ)| := by
    have : (c : ℝ) * x = (c * x + d) - d := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith)
  have h4 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  rw [abs_mul] at h3
  rw [Set.mem_Icc, ← abs_le]
  nlinarith [abs_nonneg x]

noncomputable def II (G : ℍ → ℝ) (c d : ℤ) (y : ℝ) : ℝ := ∫ x : ℝ, hh G c d y x

lemma II_eq (h : Dat G M₀) (g : SL(2, ℤ)) (hc : 0 < g 1 0) {ε : ℝ} (hε : 0 < ε) :
    II G (g 1 0) (g 1 1) (ε ^ 2) = (ε / (g 1 0 : ℤ)) *
      Ψ G g (((g 0 0 : ℤ) : ℝ) / (g 1 0 : ℤ)) ((g 1 0 : ℤ) * ε) := by
  set c := g 1 0 with hcdef
  set d := g 1 1 with hddef
  set a := g 0 0 with hadef
  have hc' : (0 : ℝ) < (c : ℤ) := by exact_mod_cast hc
  have hy : 0 < ε ^ 2 := by positivity
  set q : ℝ := (c : ℤ) * ε with hq
  have hq0 : 0 < q := by positivity
  have key : ∀ t : ℝ, hh G c d (ε ^ 2) ((ε / c) * t + -(d / c)) =
      G (g⁻¹ • pt ((a : ℝ) / c) q t) * w (1 / (t ^ 2 + q ^ 2)) := by
    intro t
    unfold hh
    congr 1
    · congr 1
      rw [eq_inv_smul_iff]
      ext
      rw [coe_smul', zz_coe _ hy, pt_coe hq0]
      have hne : (t : ℂ) + q * I ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp at this
        exact hq0.ne' this
      have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have hεε : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
      have e1 : (c : ℂ) * (((ε / c) * t + -(d / c) : ℝ) + ((ε ^ 2 : ℝ) : ℂ) * I) + (d : ℂ) =
          ε * (t + q * I) := by
        rw [hq]; push_cast; field_simp; ring
      have e2 : (a : ℂ) * (((ε / c) * t + -(d / c) : ℝ) + ((ε ^ 2 : ℝ) : ℂ) * I) + (g 0 1 : ℤ) =
          (a * (ε * (t + q * I)) - 1) / c := by
        have hd := congrArg (fun x : ℤ => (x : ℂ)) (det' g)
        push_cast at hd
        rw [eq_div_iff hcc, ← e1]
        linear_combination (-1 : ℂ) * hd
      rw [← hcdef, ← hadef, ← hddef, e1, e2]
      have hqc : (q : ℂ) = c * ε := by rw [hq]; push_cast; ring
      push_cast
      generalize (t : ℂ) + q * I = X at hne ⊢
      rw [hqc]
      field_simp
    · congr 1
      rw [hq]
      field_simp
      ring
  unfold II Ψ
  have s1 : ∫ x : ℝ, hh G c d (ε ^ 2) x = ∫ x : ℝ, hh G c d (ε ^ 2) (x + -(d / c)) :=
    (integral_add_right_eq_self (fun x => hh G c d (ε ^ 2) x) (-((d : ℝ) / c))).symm
  have s2 : ∫ t : ℝ, hh G c d (ε ^ 2) ((ε / c) * t + -(d / c)) =
      |(ε / c)⁻¹| * ∫ x : ℝ, hh G c d (ε ^ 2) (x + -(d / c)) := by
    have := Measure.integral_comp_mul_left (fun x => hh G c d (ε ^ 2) (x + -((d : ℝ) / c))) (ε / c)
    simpa using this
  have hpos : 0 < ε / (c : ℝ) := by positivity
  rw [abs_of_pos (inv_pos.2 hpos)] at s2
  have s3 : ∫ x : ℝ, hh G c d (ε ^ 2) (x + -(d / c)) =
      (ε / c) * ∫ t : ℝ, hh G c d (ε ^ 2) ((ε / c) * t + -(d / c)) := by
    rw [s2, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [s1, s3]
  congr 1
  simp_rw [key]
  rw [intervalIntegral.integral_of_le (by norm_num)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  rw [w_zero, mul_zero]
  apply one_div_le_one_div_of_le (by norm_num)
  have : 4 ≤ t ^ 2 := by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht <;> nlinarith
  nlinarith [sq_nonneg q]

/-- the sum over residues -/
noncomputable def DD (G : ℍ → ℝ) (y : ℝ) (c : ℕ) : ℝ :=
  ∑ d ∈ range c, if d.Coprime c then II G c d y else 0

lemma II_per (h : Dat G M₀) (c d k : ℤ) {y : ℝ} (hy : 0 < y) : II G c (d + c * k) y = II G c d y := by
  unfold II
  simp_rw [hh_shift h c d k hy]
  exact integral_add_right_eq_self (fun x => hh G c d y x) (k : ℝ)

lemma Phi_II (h : Dat G M₀) {a c : ℕ} (hc : 0 < c) (hac : a.Coprime c) {ε : ℝ} (hε : 0 < ε) :
    (ε / c) * Φ G a c ((a : ℝ) / c) (c * ε) = II G c (((a : ZMod c)⁻¹).val : ℕ) (ε ^ 2) := by
  set d := ((a : ZMod c)⁻¹).val with hd
  haveI : NeZero c := ⟨hc.ne'⟩
  have h1 : ((a * d : ℕ) : ZMod c) = 1 := by
    push_cast
    rw [hd, ZMod.natCast_zmod_val, ZMod.mul_inv_eq_gcd, ZMod.val_natCast,
      Nat.gcd_comm]
    have : Nat.gcd c (a % c) = 1 := by
      rw [Nat.gcd_comm, ← Nat.gcd_rec]
      exact hac.symm
    rw [this]; simp
  have h2 : (c : ℤ) ∣ (a * d : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    push_cast at h1
    rw [h1, sub_self]
  obtain ⟨b, hb⟩ := h2
  let g : SL(2, ℤ) := ⟨!![(a : ℤ), b; (c : ℤ), (d : ℤ)], by
    rw [Matrix.det_fin_two_of]; linarith⟩
  have g00 : g 0 0 = a := rfl
  have g10 : g 1 0 = c := rfl
  have g11 : g 1 1 = d := rfl
  have := II_eq h g (by rw [g10]; exact_mod_cast hc) hε
  rw [← Φ_eq h g _ (by rw [g10]; push_cast; positivity)] at this
  rw [g00, g10, g11] at this
  push_cast at this
  exact this.symm

lemma per_sum (f : ℕ → ℝ) (c n : ℕ) (hf : ∀ a, f (a + c) = f a) :
    ∑ a ∈ range (n * c), f a = n * ∑ a ∈ range c, f a := by
  have hf' : ∀ n a, f (a + n * c) = f a := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih => rw [add_mul, one_mul, ← add_assoc, hf, ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add_mul, one_mul, sum_range_add, ih]
    have : ∀ x, f (n * c + x) = f x := fun x => by rw [add_comm, hf']
    simp only [this]
    push_cast; ring

lemma M_DD (h : Dat G M₀) {ε : ℝ} (hε : 0 < ε) (C : ℕ) :
    M (Φ G) ε C = 16 * ∑ c ∈ Icc 1 C, DD G (ε ^ 2) c := by
  unfold M
  rw [mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hc1 : 0 < c := (mem_Icc.1 hc).1
  haveI : NeZero c := ⟨hc1.ne'⟩
  set J : ℕ → ℝ := fun a => if a.Coprime c then II G c (((a : ZMod c)⁻¹).val : ℕ) (ε ^ 2) else 0 with hJ
  have e1 : (ε / (c : ℝ)) * ∑ a ∈ range (16 * c),
      (if a.Coprime c then Φ G a c ((a : ℝ) / c) (c * ε) else 0) = ∑ a ∈ range (16 * c), J a := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [hJ]
    split_ifs with hac
    · exact Phi_II h hc1 hac hε
    · simp
  rw [e1, per_sum J c 16 (fun a => by simp [hJ])]
  push_cast
  congr 1
  unfold DD
  simp only [hJ]
  rw [← sum_filter, ← sum_filter]
  have hinv : ∀ a : ℕ, a ∈ filter (fun a : ℕ => a.Coprime c) (range c) →
      (((a : ZMod c)⁻¹).val) ∈ filter (fun a : ℕ => a.Coprime c) (range c) ∧
      ((((((a : ZMod c)⁻¹).val : ℕ) : ZMod c))⁻¹).val = a := by
    intro a ha
    rw [mem_filter, mem_range] at ha
    set u := ZMod.unitOfCoprime a ha.2 with hu
    have hua : (u : ZMod c) = a := ZMod.coe_unitOfCoprime a ha.2
    rw [← hua, ZMod.natCast_zmod_val, ZMod.inv_coe_unit, ZMod.inv_coe_unit, inv_inv, hua,
      ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, mem_filter, mem_range]
    exact ⟨⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime _⟩, rfl⟩
  refine sum_nbij' (fun a => ((a : ZMod c)⁻¹).val) (fun a => ((a : ZMod c)⁻¹).val) ?_ ?_ ?_ ?_ ?_
  · exact fun a ha => (hinv a ha).1
  · exact fun a ha => (hinv a ha).1
  · exact fun a ha => (hinv a ha).2
  · exact fun a ha => (hinv a ha).2
  · exact fun a _ => rfl

/-- the integral of one term -/
noncomputable def HH (G : ℍ → ℝ) (y : ℝ) (p : ℤ × ℤ) : ℝ := ∫ x in (0 : ℝ)..1, G (zz x y) * e p (zz x y)

lemma Ge (p : ℤ × ℤ) {y : ℝ} (hy : 0 < y) (x : ℝ) : G (zz x y) * e p (zz x y) =
    if IsCoprime p.1 p.2 then hh G p.1 p.2 y x else 0 := by
  unfold e hh
  rw [zz_re x hy, zz_im x hy]
  split_ifs <;> simp

lemma HH_neg (y : ℝ) (p : ℤ × ℤ) : HH G y (-p.1, -p.2) = HH G y p := by
  unfold HH
  congr 1
  ext x
  congr 1
  unfold e
  simp only [IsCoprime.neg_neg_iff]
  congr 2
  push_cast; ring

lemma HH_zero (d : ℤ) {y : ℝ} (hy : 0 < y) (hy4 : y < 1 / 4) : HH G y (0, d) = 0 := by
  unfold HH
  simp_rw [Ge _ hy]
  by_cases hc : IsCoprime (0 : ℤ) d
  · simp only [hc, if_true]
    have hd : (d : ℝ) ^ 2 = 1 := by
      rw [isCoprime_zero_left] at hc
      rcases Int.isUnit_iff.1 hc with rfl | rfl <;> simp
    have : ∀ x, hh G 0 d y x = 0 := by
      intro x
      unfold hh
      rw [w_zero, mul_zero]
      simp [hd]
      linarith
    simp [this]
  · simp [hc]

lemma HH_fib (h : Dat G M₀) {y : ℝ} (hy : 0 < y) (n : ℕ) (hn : 0 < n) :
    HasSum (fun d : ℤ => HH G y ((n : ℤ), d)) (DD G y n) := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : (fun d : ℤ => HH G y ((n : ℤ), d)) = fun d : ℤ => ∑ r ∈ range n,
      if d % n = (r : ℤ) then HH G y ((n : ℤ), d) else 0 := by
    ext d
    have h1 := Int.emod_nonneg d hn'
    have h2 := Int.emod_lt_of_pos d (by exact_mod_cast hn : (0 : ℤ) < n)
    rw [sum_eq_single (d % n).toNat]
    · rw [if_pos]; omega
    · intro b _ hb
      rw [if_neg]; omega
    · intro hb
      rw [mem_range] at hb; omega
  rw [e1]
  refine hasSum_sum fun r hr => ?_
  rw [mem_range] at hr
  have hinj : Function.Injective fun k : ℤ => (r : ℤ) + n * k := by
    intro a b hab
    have h' : (r : ℤ) + n * a = r + n * b := hab
    exact mul_left_cancel₀ hn' (by linarith)
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro d hd
    rw [if_neg]
    intro hdr
    apply hd
    refine ⟨d / n, ?_⟩
    simp only
    rw [← hdr]
    exact Int.emod_add_mul_ediv d n
  · have e2 : ((fun d : ℤ => if d % n = (r : ℤ) then HH G y ((n : ℤ), d) else 0) ∘
        fun k : ℤ => (r : ℤ) + n * k) = fun k : ℤ => if r.Coprime n then
          ∫ x in (0 : ℝ)..1, hh G n r y (x + k) else 0 := by
      ext k
      simp only [Function.comp]
      have hm : ((r : ℤ) + n * k) % n = r := by
        rw [Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)
      rw [if_pos hm]
      unfold HH
      simp_rw [Ge _ hy]
      have hco : IsCoprime (n : ℤ) ((r : ℤ) + n * k) ↔ r.Coprime n := by
        rw [IsCoprime.add_mul_left_right_iff, isCoprime_comm, Nat.isCoprime_iff_coprime]
      simp only [hco]
      split_ifs with hrn
      · simp_rw [hh_shift h _ _ _ hy]
      · simp
    rw [e2]
    split_ifs with hrn
    · exact (hh_int h n r hn' hy).hasSum_intervalIntegral_comp_add_int
    · exact hasSum_zero

lemma DD_zero {y : ℝ} (hy : 0 < y) (n : ℕ) (hn : 4 ≤ (n : ℝ) ^ 2 * y) : DD G y n = 0 := by
  unfold DD
  refine sum_eq_zero fun d _ => ?_
  split_ifs
  · unfold II
    have hn0 : (n : ℤ) ≠ 0 := by
      intro h0
      have : (n : ℝ) = 0 := by exact_mod_cast h0
      rw [this] at hn; norm_num at hn
    have : ∀ x, hh G n d y x = 0 := by
      intro x
      refine hh_zero _ _ hy hn0 ?_
      push_cast
      have : 4 * y ≤ ((n : ℝ) * y) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((n : ℝ) * x + d)]
    simp [this]
  · rfl

lemma unfold_int (h : Dat G M₀) {y : ℝ} (hy : 0 < y) (hy4 : y < 1 / 4) (C : ℕ)
    (hC : 4 ≤ ((C : ℝ) + 1) ^ 2 * y) :
    ∫ x in (0 : ℝ)..1, G (zz x y) * E (zz x y) = 2 * ∑ c ∈ Icc 1 C, DD G y c := by
  obtain ⟨S, hS⟩ := loc 1 y y hy
  have e1 : ∫ x in (0 : ℝ)..1, G (zz x y) * E (zz x y) = ∑ p ∈ S, HH G y p := by
    unfold HH
    rw [← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      change G (zz x y) * E (zz x y) = ∑ p ∈ S, G (zz x y) * e p (zz x y)
      rw [← mul_sum]
      congr 1
      refine tsum_eq_sum fun p hp => hS _ ?_ ?_ ?_ p hp
      · rw [zz_re x hy, abs_le]; constructor <;> linarith [hx.1, hx.2]
      · rw [zz_im x hy]
      · rw [zz_im x hy]
    · intro p _
      exact ((h.ct.comp (zz_cont hy)).mul ((e_cont p).comp (zz_cont hy))).intervalIntegrable _ _
  have hz : ∀ p ∉ S, HH G y p = 0 := by
    intro p hp
    unfold HH
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      simp only
      rw [hS _ _ _ _ p hp, mul_zero]
      · rw [zz_re x hy, abs_le]; constructor <;> linarith [hx.1, hx.2]
      · rw [zz_im x hy]
      · rw [zz_im x hy]
  have hs : HasSum (HH G y) (∑ p ∈ S, HH G y p) := hasSum_sum_of_ne_finset_zero hz
  have hfib : ∀ c : ℤ, HasSum (fun d : ℤ => HH G y (c, d)) (DD G y c.natAbs) := by
    intro c
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = -n := ⟨c.natAbs, by omega⟩
      have hn : 0 < n := by omega
      have h1 := HH_fib h hy n hn
      rw [← (Equiv.neg ℤ).hasSum_iff] at h1
      rw [Int.natAbs_neg, Int.natAbs_natCast]
      convert h1 using 1
      ext d
      simp only [Function.comp, Equiv.neg_apply]
      rw [← HH_neg y ((n : ℤ), -d)]
      simp
    · have : (fun d : ℤ => HH G y (0, d)) = fun _ => 0 := funext fun d => HH_zero d hy hy4
      rw [this]
      simp [DD]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = n := ⟨c.natAbs, by omega⟩
      rw [Int.natAbs_natCast]
      exact HH_fib h hy n (by omega)
  have hA := hs.prod_fiberwise hfib
  have hNat : HasSum (fun n : ℕ => DD G y n) (∑ c ∈ Icc 1 C, DD G y c) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [DD]
    · refine DD_zero hy n (hC.trans ?_)
      rw [mem_Icc, not_and] at hn
      have h1 : C + 1 ≤ n := by have := hn hn0; omega
      have : (C : ℝ) + 1 ≤ n := by exact_mod_cast h1
      gcongr
  have hB : HasSum (fun c : ℤ => DD G y c.natAbs) (∑ c ∈ Icc 1 C, DD G y c + ∑ c ∈ Icc 1 C, DD G y c - DD G y (0 : ℤ).natAbs) := by
    refine HasSum.of_nat_of_neg (f := fun c : ℤ => DD G y c.natAbs) ?_ ?_
    · simpa using hNat
    · simpa using hNat
  have := hA.unique hB
  rw [e1, this]
  simp [DD]
  ring

theorem equi (h : Dat F M₀) (hpos : 0 < F UpperHalfPlane.I) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun y : ℝ => ∫ x in (0 : ℝ)..1, F (zz x y)) (𝓝[>] 0) (𝓝 L) := by
  set G : ℍ → ℝ := fun z => F z / E z with hG
  have hD : Dat G M₀ := h.div
  have hEpos : ∀ z, 0 < E z := fun z => zero_lt_one.trans_le (one_le_E z)
  have hGpos : 0 < G UpperHalfPlane.I := div_pos hpos (hEpos _)
  set C : ℝ → ℕ := fun ε => ⌈2 / ε⌉₊ with hCdef
  have hC : ∀ ε, 0 < ε → 2 < ((C ε : ℝ) + 1) * ε := by
    intro ε hε
    have : 2 / ε ≤ C ε := Nat.le_ceil _
    rw [div_le_iff₀ hε] at this
    nlinarith
  -- positivity
  have hI2 : 0 < I2 (Φ G ((1 : SL(2, ℤ)) 0 0 : ℤ) ((1 : SL(2, ℤ)) 1 0 : ℤ)) := by
    set f := Φ G ((1 : SL(2, ℤ)) 0 0 : ℤ) ((1 : SL(2, ℤ)) 1 0 : ℤ) with hf
    have hgood := Φ_good hD
    have fct : ∀ s q, 0 < q → ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) (s, q) := hgood.ct _ _
    have fbd : ∀ s q, |f s q| ≤ 4 * M₀ := hgood.bd _ _
    have fnn : ∀ s q, 0 ≤ f s q := Φ_nonneg hD _ _
    have f11 : 0 < f 1 1 := by
      rw [hf, Φ_eq hD 1 1 zero_lt_one]
      unfold Ψ
      refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ⟨0, by norm_num, ?_⟩
      · refine Continuous.continuousOn ?_
        refine (hD.ct.comp ((smul_cont _).comp (pt_cont_t zero_lt_one))).mul (w_cont.comp ?_)
        exact continuous_const.div (by fun_prop) fun t => by positivity
      · exact fun t _ => mul_nonneg (hD.nn _) (w_nonneg _)
      · rw [w_one (by norm_num), mul_one, hD.inv _ (by simp)]
        have : pt 1 1 0 = ModularGroup.T ^ (1 : ℤ) • UpperHalfPlane.I := by
          ext
          rw [ModularGroup.coe_T_zpow_smul_eq, pt_coe zero_lt_one]
          simp
          ring
        rw [this, hD.inv _ (by rw [ModularGroup.coe_T_zpow]; simp)]
        exact hGpos
    have M0 : 0 ≤ 4 * M₀ := (abs_nonneg _).trans (fbd 0 0)
    have fs : ∀ q, 0 < q → Continuous fun s => f s q := by
      intro q hq
      rw [continuous_iff_continuousAt]
      intro s
      exact ContinuousAt.comp (f := fun s : ℝ => (s, q)) (g := fun p : ℝ × ℝ => f p.1 p.2) (fct s q hq) (by fun_prop)
    have Jct : ∀ q, 0 < q → ContinuousAt (fun q => ∫ s in (0 : ℝ)..16, f s q) q := by
      intro q hq
      refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => 4 * M₀) ?_ ?_
        intervalIntegrable_const ?_
      · filter_upwards [eventually_gt_nhds hq] with q hq
        exact (fs q hq).aestronglyMeasurable
      · exact Eventually.of_forall fun q => ae_of_all _ fun s _ => fbd s q
      · refine ae_of_all _ fun s _ => ?_
        exact ContinuousAt.comp (f := fun q : ℝ => (s, q)) (g := fun p : ℝ × ℝ => f p.1 p.2) (fct s q hq) (by fun_prop)
    have Jnn : ∀ q, 0 ≤ ∫ s in (0 : ℝ)..16, f s q := fun q =>
      intervalIntegral.integral_nonneg (by norm_num) fun s _ => fnn _ _
    unfold I2
    have hJint : IntervalIntegrable (fun q => ∫ s in (0 : ℝ)..16, f s q) volume 0 3 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      refine IntegrableOn.of_bound (by simp) ?_ (4 * M₀ * 16) ?_
      · refine ContinuousOn.aestronglyMeasurable (fun q hq => (Jct q hq.1).continuousWithinAt) measurableSet_Ioc
      · refine ae_of_all _ fun q => ?_
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 16) (C := 4 * M₀)
          (f := fun s => f s q) fun s _ => fbd s q
        simpa using this
    have h1 : (∫ q in (1 / 2 : ℝ)..(3 / 2), ∫ s in (0 : ℝ)..16, f s q) ≤
        ∫ q in (0 : ℝ)..3, ∫ s in (0 : ℝ)..16, f s q :=
      intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
        (ae_of_all _ Jnn) hJint
    refine lt_of_lt_of_le ?_ h1
    refine intervalIntegral.integral_pos (by norm_num) ?_ (fun q _ => Jnn q) ⟨1, by norm_num, ?_⟩
    · exact fun q hq => (Jct q (by linarith [hq.1])).continuousWithinAt
    · exact intervalIntegral.integral_pos (by norm_num) (fs 1 zero_lt_one).continuousOn
        (fun s _ => fnn _ _) ⟨1, by norm_num, f11⟩
  obtain ⟨L, hL, hlim⟩ := M_pos (Φ_good hD) C hC (Φ_nonneg hD) (fun v u hv hu => Φ_prim v u hv hu) _ _ hI2
  refine ⟨L / 8, by positivity, ?_⟩
  have hsq : Tendsto (fun y : ℝ => Real.sqrt y) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := Real.continuous_sqrt.tendsto 0
      rw [Real.sqrt_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with y (hy : 0 < y)
      exact Real.sqrt_pos.2 hy
  refine Tendsto.congr' ?_ ((hlim.comp hsq).div_const 8)
  have hb : ∀ᶠ y : ℝ in 𝓝[>] 0, y < 1 / 4 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), hb] with y (hy : 0 < y) hy4
  have hε : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  simp only [Function.comp]
  rw [M_DD hD hε, Real.sq_sqrt hy.le]
  have hu := unfold_int hD hy hy4 (C (Real.sqrt y)) (by
    have h1 := hC _ hε
    have h2 : (2 : ℝ) ^ 2 ≤ (((C (Real.sqrt y) : ℝ) + 1) * Real.sqrt y) ^ 2 := by gcongr
    rw [mul_pow, Real.sq_sqrt hy.le] at h2
    linarith)
  have : ∫ x in (0 : ℝ)..1, F (zz x y) = ∫ x in (0 : ℝ)..1, G (zz x y) * E (zz x y) := by
    congr 1
    ext x
    rw [hG]
    simp only
    rw [div_mul_cancel₀ _ (hEpos _).ne']
  rw [this, hu]
  ring

end Tun

namespace Tun
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

/-- `|Δ| y^6` -/
noncomputable def A (z : ℍ) : ℝ := ‖ModularForm.discriminant z‖ * z.im ^ 6

lemma A_nonneg (z : ℍ) : 0 ≤ A z := by
  have := z.im_pos
  unfold A; positivity

lemma A_pos (z : ℍ) : 0 < A z := by
  have := z.im_pos
  have h2 := ModularForm.discriminant_ne_zero z
  unfold A; positivity

lemma A_sq (z : ℍ) : A z ^ 2 = ‖petersson 12 CuspForm.discriminant CuspForm.discriminant z‖ := by
  unfold petersson A
  rw [norm_mul, norm_mul, RCLike.norm_conj, CuspForm.coe_discriminant]
  rw [norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z.im_pos]
  have : z.im ^ (12 : ℤ) = z.im ^ (12 : ℕ) := by norm_cast
  rw [this]
  ring

lemma A_smul (g : SL(2, ℤ)) (z : ℍ) : A (g • z) = A z := by
  refine (sq_eq_sq₀ (A_nonneg _) (A_nonneg _)).1 ?_
  rw [A_sq, A_sq]
  exact SlashInvariantFormClass.norm_petersson_smul (Γ := 𝒮ℒ) (g := Matrix.SpecialLinearGroup.mapGL ℝ g) ⟨g, rfl⟩

lemma A_cont : Continuous A := by
  unfold A
  have h1 : Continuous ModularForm.discriminant := by
    have := (CuspFormClass.holo CuspForm.discriminant).continuous
    exact this
  exact h1.norm.mul (UpperHalfPlane.continuous_im.pow 6)

lemma A_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, A z ≤ B := by
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left 12 𝒮ℒ CuspForm.discriminant CuspForm.discriminant
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun z => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [A_sq]; exact hC z

lemma A_dec : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℍ, A z * z.im ^ 30 ≤ K := by
  obtain ⟨B, hB0, hB⟩ := A_bd
  have h1 := CuspFormClass.exp_decay_atImInfty (h := 1) CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  obtain ⟨c, hc⟩ := h1.bound
  rw [UpperHalfPlane.atImInfty, eventually_comap] at hc
  obtain ⟨Y0, hY⟩ := eventually_atTop.1 hc
  refine ⟨max (B * (max Y0 0) ^ 30) (|c| * (Nat.factorial 36 : ℕ)), le_max_of_le_right (by positivity), fun z => ?_⟩
  have hz := z.im_pos
  rcases le_total z.im Y0 with h | h
  · refine le_max_of_le_left ?_
    have := hB z
    have h3 : z.im ≤ max Y0 0 := le_max_of_le_left h
    gcongr
  · refine le_max_of_le_right ?_
    have h2 := hY z.im h z rfl
    rw [CuspForm.coe_discriminant] at h2
    unfold A
    have h4 : z.im ^ 36 ≤ (Nat.factorial 36 : ℕ) * Real.exp z.im := by
      have := Real.pow_div_factorial_le_exp z.im hz.le 36
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have h5 : ‖ModularForm.discriminant z‖ ≤ |c| * Real.exp (-z.im) := by
      refine h2.trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (le_abs_self c) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
      have := Real.pi_gt_three
      have : z.im * 1 ≤ z.im * (2 * Real.pi) := by gcongr; linarith
      rw [div_one]
      nlinarith
    calc ‖ModularForm.discriminant z‖ * z.im ^ 6 * z.im ^ 30 = ‖ModularForm.discriminant z‖ * z.im ^ 36 := by ring
      _ ≤ (|c| * Real.exp (-z.im)) * ((Nat.factorial 36 : ℕ) * Real.exp z.im) := by gcongr
      _ = |c| * (Nat.factorial 36 : ℕ) * (Real.exp (-z.im) * Real.exp z.im) := by ring
      _ = _ := by rw [← Real.exp_add]; simp

/-- `|θ|^4 y` -/
noncomputable def U (z : ℍ) : ℝ := ‖jacobiTheta z‖ ^ 4 * z.im

lemma U_nonneg (z : ℍ) : 0 ≤ U z := by
  have := z.im_pos
  unfold U; positivity

lemma U_cont : Continuous U := by
  unfold U
  have h1 : Continuous fun z : ℍ => jacobiTheta z := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ContinuousAt.comp (f := fun z : ℍ => (z : ℂ)) (continuousAt_jacobiTheta z.im_pos)
      UpperHalfPlane.continuous_coe.continuousAt
  exact (h1.norm.pow 4).mul UpperHalfPlane.continuous_im

lemma U_S (z : ℍ) : U (ModularGroup.S • z) = U z := by
  unfold U
  rw [jacobiTheta_S_smul, im_smul']
  have e1 : ModularGroup.S 1 0 = 1 := rfl
  have e2 : ModularGroup.S 1 1 = 0 := rfl
  rw [e1, e2, norm_mul]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h1 : ‖(-I * (z : ℂ)) ^ (1 / 2 : ℂ)‖ ^ 4 = ‖(z : ℂ)‖ ^ 2 := by
    have h2 : ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -I * (z : ℂ) := by
      rw [← Complex.cpow_mul_nat]
      norm_num
    calc _ = ‖((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 2‖ ^ 2 := by rw [norm_pow]; ring
      _ = _ := by rw [h2]; simp
  have h3 : ‖(z : ℂ)‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [mul_pow, h1, h3]
  have := z.im_pos
  have : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  push_cast
  simp only [one_mul, add_zero]
  field_simp

lemma U_T2 (z : ℍ) : U (ModularGroup.T • ModularGroup.T • z) = U z := by
  unfold U
  rw [← mul_smul, ← pow_two, jacobiTheta_T_sq_smul, pow_two, mul_smul,
    ModularGroup.im_T_smul, ModularGroup.im_T_smul]

lemma U_T2' (z : ℍ) : U (ModularGroup.T⁻¹ • z) = U (ModularGroup.T • z) := by
  rw [← U_T2 (ModularGroup.T⁻¹ • z), smul_inv_smul]

/-- the three theta functions -/
noncomputable def Uf (v : ZMod 2 × ZMod 2) (z : ℍ) : ℝ :=
  if v = (1, 1) then U z else if v = (1, 0) then U (ModularGroup.T • z)
  else if v = (0, 1) then U (ModularGroup.T • ModularGroup.S • z) else 0

def rb (g : SL(2, ℤ)) (v : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (v.1 * (g 0 0 : ℤ) + v.2 * (g 1 0 : ℤ), v.1 * (g 0 1 : ℤ) + v.2 * (g 1 1 : ℤ))

lemma rb_mul (g h : SL(2, ℤ)) (v : ZMod 2 × ZMod 2) : rb h (rb g v) = rb (g * h) v := by
  unfold rb
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> ring

lemma rb_one (v : ZMod 2 × ZMod 2) : rb 1 v = v := by
  unfold rb; simp

lemma TST (z : ℍ) : ModularGroup.T • ModularGroup.S • ModularGroup.T • z =
    ModularGroup.S • ModularGroup.T⁻¹ • ModularGroup.S • z := by
  rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← ModularGroup.SL_neg_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.coe_S, ModularGroup.coe_T, ModularGroup.coe_T_inv, Matrix.mul_apply, Fin.sum_univ_two]

lemma SS (z : ℍ) : ModularGroup.S • ModularGroup.S • z = z := by
  have : ModularGroup.S * ModularGroup.S = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← mul_smul, this, ModularGroup.SL_neg_smul, one_smul]

lemma Uf00 (z : ℍ) : Uf (0, 0) z = 0 := by
  unfold Uf
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
lemma Uf01 (z : ℍ) : Uf (0, 1) z = U (ModularGroup.T • ModularGroup.S • z) := by
  unfold Uf
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
lemma Uf10 (z : ℍ) : Uf (1, 0) z = U (ModularGroup.T • z) := by
  unfold Uf
  rw [if_neg (by decide), if_pos (by decide)]
lemma Uf11 (z : ℍ) : Uf (1, 1) z = U z := by
  unfold Uf
  rw [if_pos (by decide)]

lemma cases4 (v : ZMod 2 × ZMod 2) : v = (0, 0) ∨ v = (0, 1) ∨ v = (1, 0) ∨ v = (1, 1) := by
  revert v; decide

lemma Uf_S (v : ZMod 2 × ZMod 2) (z : ℍ) : Uf v (ModularGroup.S • z) = Uf (rb ModularGroup.S v) z := by
  have e0 : ModularGroup.S 0 0 = 0 := rfl
  have e1 : ModularGroup.S 0 1 = -1 := rfl
  have e2 : ModularGroup.S 1 0 = 1 := rfl
  have e3 : ModularGroup.S 1 1 = 0 := rfl
  have : rb ModularGroup.S v = (v.2, v.1) := by
    unfold rb
    rw [e0, e1, e2, e3]
    simp [ZMod.neg_eq_self_mod_two]
  rw [this]
  rcases cases4 v with rfl | rfl | rfl | rfl <;> simp only [Uf00, Uf01, Uf10, Uf11, U_S, SS]

lemma Uf_T (v : ZMod 2 × ZMod 2) (z : ℍ) : Uf v (ModularGroup.T • z) = Uf (rb ModularGroup.T v) z := by
  have e0 : ModularGroup.T 0 0 = 1 := rfl
  have e1 : ModularGroup.T 0 1 = 1 := rfl
  have e2 : ModularGroup.T 1 0 = 0 := rfl
  have e3 : ModularGroup.T 1 1 = 1 := rfl
  have : rb ModularGroup.T v = (v.1, v.1 + v.2) := by
    unfold rb
    rw [e0, e1, e2, e3]
    simp
  rw [this]
  have hT : U (ModularGroup.T • ModularGroup.S • ModularGroup.T • z) =
      U (ModularGroup.T • ModularGroup.S • z) := by
    rw [TST, U_S, U_T2']
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases cases4 v with rfl | rfl | rfl | rfl <;>
    simp only [add_zero, zero_add, h11, Uf00, Uf01, Uf10, Uf11, U_T2, hT]

lemma gen {p : SL(2, ℤ) → Prop} (hS : p ModularGroup.S) (hT : p ModularGroup.T) (h1 : p 1)
    (hm : ∀ a b, p a → p b → p (a * b)) (hi : ∀ a, p a → p a⁻¹) (g : SL(2, ℤ)) : p g := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl <;> assumption
  | one => exact h1
  | mul x y _ _ hx hy => exact hm x y hx hy
  | inv x _ hx => exact hi x hx

lemma Uf_smul (g : SL(2, ℤ)) : ∀ v z, Uf v (g • z) = Uf (rb g v) z := by
  refine gen (p := fun g => ∀ v z, Uf v (g • z) = Uf (rb g v) z) Uf_S Uf_T ?_ ?_ ?_ g
  · intro v z; rw [rb_one, one_smul]
  · intro a b ha hb v z
    rw [mul_smul, ha, hb, rb_mul]
  · intro a ha v z
    have := ha (rb a⁻¹ v) (a⁻¹ • z)
    rw [smul_inv_smul, rb_mul, inv_mul_cancel, rb_one] at this
    exact this.symm

lemma theta_bd (z : ℍ) : U z ≤ z.im * (1 + 1 / z.im) ^ 4 := by
  have hz := z.im_pos
  unfold U
  rw [mul_comm]
  have h1 := norm_jacobiTheta_sub_one_le (τ := z) z.im_pos
  have h2 : 2 / (1 - Real.exp (-Real.pi * z.im)) * Real.exp (-Real.pi * z.im) ≤ 1 / z.im := by
    have hx : 0 < Real.pi * z.im := by positivity
    have e1 : Real.exp (-Real.pi * z.im) = (Real.exp (Real.pi * z.im))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    have e2 := Real.add_one_le_exp (Real.pi * z.im)
    have e3 : 1 < Real.exp (Real.pi * z.im) := by linarith
    rw [e1]
    have e4 : 2 / (1 - (Real.exp (Real.pi * z.im))⁻¹) * (Real.exp (Real.pi * z.im))⁻¹ =
        2 / (Real.exp (Real.pi * z.im) - 1) := by
      have : Real.exp (Real.pi * z.im) - 1 ≠ 0 := by linarith
      have h0 : Real.exp (Real.pi * z.im) ≠ 0 := by positivity
      field_simp
    rw [e4, div_le_div_iff₀ (by linarith) hz]
    have := Real.pi_gt_three
    nlinarith
  have h3 : ‖jacobiTheta z‖ ≤ 1 + 1 / z.im := by
    have : jacobiTheta z = 1 + (jacobiTheta z - 1) := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    exact add_le_add le_rfl (h1.trans h2)
  gcongr

lemma fd_im {z : ℍ} (hz : z ∈ ModularGroup.fd) : 4 / 5 ≤ z.im := by
  have := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  have := z.im_pos
  nlinarith

lemma theta_bd' (z : ℍ) (Y : ℝ) (hY : 4 / 5 ≤ Y) (h1 : z.im ≤ Y) (h2 : 1 / z.im ≤ 2 * Y) :
    U z ≤ 256 * Y ^ 5 := by
  have hz := z.im_pos
  refine (theta_bd z).trans ?_
  calc z.im * (1 + 1 / z.im) ^ 4 ≤ Y * (2 * Y + 2 * Y) ^ 4 := by
        gcongr
        linarith
    _ = 256 * Y ^ 5 := by ring

lemma Uf_fd (v : ZMod 2 × ZMod 2) {z : ℍ} (hz : z ∈ ModularGroup.fd) : Uf v z ≤ 256 * z.im ^ 5 := by
  have hY := fd_im hz
  have hinv : 1 / z.im ≤ 2 * z.im := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  unfold Uf
  split_ifs
  · exact theta_bd' z _ hY le_rfl hinv
  · refine theta_bd' _ _ hY ?_ ?_
    · rw [ModularGroup.im_T_smul]
    · rw [ModularGroup.im_T_smul]; exact hinv
  · have e1 : ModularGroup.S 1 0 = 1 := rfl
    have e2 : ModularGroup.S 1 1 = 0 := rfl
    have him : (ModularGroup.T • ModularGroup.S • z).im = z.im / (z.re ^ 2 + z.im ^ 2) := by
      rw [ModularGroup.im_T_smul, im_smul', e1, e2]
      push_cast
      simp only [one_mul, add_zero]
    have hn : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
      have := hz.1
      rw [Complex.normSq_apply] at this
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at this
      nlinarith
    have hre : z.re ^ 2 ≤ 1 / 4 := by
      have := hz.2
      rw [abs_le] at this
      nlinarith [this.1, this.2]
    have hzp := z.im_pos
    refine theta_bd' _ _ hY ?_ ?_
    · rw [him]; exact div_le_self hzp.le hn
    · rw [him, one_div_div, div_le_iff₀ hzp]
      nlinarith
  · have := z.im_pos; positivity

/-- affine maps -/
noncomputable def af (a b : ℝ) (z : ℍ) : ℍ := ofComplex ((a : ℂ) * z + b)

lemma af_pos {a : ℝ} (b : ℝ) (ha : 0 < a) (z : ℍ) : 0 < ((a : ℂ) * z + b).im := by
  have := z.im_pos
  simp; positivity

lemma af_coe {a : ℝ} (b : ℝ) (ha : 0 < a) (z : ℍ) : ((af a b z : ℍ) : ℂ) = (a : ℂ) * z + b := by
  unfold af
  rw [ofComplex_apply_of_im_pos (af_pos b ha z)]

lemma af_im {a : ℝ} (b : ℝ) (ha : 0 < a) (z : ℍ) : (af a b z).im = a * z.im := by
  rw [← UpperHalfPlane.coe_im, af_coe b ha]; simp

lemma af_cont {a : ℝ} (b : ℝ) (ha : 0 < a) : Continuous (af a b) := by
  rw [continuous_iff_continuousAt]
  intro z
  unfold af
  have hc := UpperHalfPlane.continuous_coe
  exact ContinuousAt.comp (f := fun z : ℍ => (a : ℂ) * z + b) (ofComplex_contAt (af_pos b ha z))
    (by fun_prop)

lemma af_smul (m : ℕ) (hm : 0 < m) (g : SL(2, ℤ)) (hg : (m : ℤ) ∣ g 1 0) :
    ∃ g' : SL(2, ℤ), g' 0 0 = g 0 0 ∧ g' 0 1 = m * g 0 1 ∧ m * g' 1 0 = g 1 0 ∧ g' 1 1 = g 1 1 ∧
      ∀ z, af m 0 (g • z) = g' • af m 0 z := by
  obtain ⟨c, hc⟩ := hg
  let g' : SL(2, ℤ) := ⟨!![g 0 0, m * g 0 1; c, g 1 1], by
    rw [Matrix.det_fin_two_of]
    have := det' g
    rw [hc] at this
    linarith⟩
  have e00 : g' 0 0 = g 0 0 := rfl
  have e01 : g' 0 1 = m * g 0 1 := rfl
  have e10 : g' 1 0 = c := rfl
  have e11 : g' 1 1 = g 1 1 := rfl
  refine ⟨g', e00, e01, by rw [e10, hc], e11, fun z => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  ext
  rw [af_coe 0 hm', coe_smul', coe_smul', af_coe 0 hm', e00, e01, e10, e11, hc]
  have hne := denom_ne g z
  rw [hc] at hne
  push_cast at hne ⊢
  have e : (c : ℂ) * ((m : ℂ) * z + 0) + (g 1 1 : ℤ) = m * c * z + (g 1 1 : ℤ) := by ring
  rw [e]
  field_simp
  ring

/-- the Hecke orbit sum -/
noncomputable def L (z : ℍ) : ℝ := A (af 2 0 z) + A (af (1 / 2) 0 z) + A (af (1 / 2) (1 / 2) z)

lemma A_eq {x y : ℍ} (g : SL(2, ℤ)) (h : (x : ℂ) = (((g 0 0 : ℤ) : ℂ) * y + ((g 0 1 : ℤ) : ℂ)) /
    (((g 1 0 : ℤ) : ℂ) * y + ((g 1 1 : ℤ) : ℂ))) : A x = A y := by
  have : x = g • y := by
    ext; rw [h, coe_smul']
  rw [this, A_smul]

lemma L_T (z : ℍ) : L (ModularGroup.T • z) = L z := by
  have hT : ((ModularGroup.T • z : ℍ) : ℂ) = z + 1 := by
    have := ModularGroup.coe_T_zpow_smul_eq (z := z) (n := 1)
    simpa using this
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have e1 : A (af 2 0 (ModularGroup.T • z)) = A (af 2 0 z) := by
    refine A_eq ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two_of]⟩ ?_
    rw [af_coe 0 h2, af_coe 0 h2, hT]; simp; ring
  have e2 : A (af (1 / 2) 0 (ModularGroup.T • z)) = A (af (1 / 2) (1 / 2) z) := by
    refine A_eq 1 ?_
    rw [af_coe _ h12, af_coe _ h12, hT]; simp; ring
  have e3 : A (af (1 / 2) (1 / 2) (ModularGroup.T • z)) = A (af (1 / 2) 0 z) := by
    refine A_eq ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩ ?_
    rw [af_coe _ h12, af_coe _ h12, hT]; simp; ring
  unfold L
  rw [e1, e2, e3]; ring

lemma L_S (z : ℍ) : L (ModularGroup.S • z) = L z := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hS : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / z := by
    rw [coe_smul']
    have e0 : ModularGroup.S 0 0 = 0 := rfl
    have e1 : ModularGroup.S 0 1 = -1 := rfl
    have e2 : ModularGroup.S 1 0 = 1 := rfl
    have e3 : ModularGroup.S 1 1 = 0 := rfl
    rw [e0, e1, e2, e3]; simp
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have e1 : A (af 2 0 (ModularGroup.S • z)) = A (af (1 / 2) 0 z) := by
    refine A_eq ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩ ?_
    rw [af_coe _ h2, af_coe _ h12, hS]; simp; field_simp
  have e2 : A (af (1 / 2) 0 (ModularGroup.S • z)) = A (af 2 0 z) := by
    refine A_eq ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩ ?_
    rw [af_coe _ h2, af_coe _ h12, hS]; simp; field_simp
  have e3 : A (af (1 / 2) (1 / 2) (ModularGroup.S • z)) = A (af (1 / 2) (1 / 2) z) := by
    refine A_eq ⟨!![1, -1; 2, -1], by simp [Matrix.det_fin_two_of]⟩ ?_
    rw [af_coe _ h12, af_coe _ h12, hS]; simp; field_simp; ring_nf; field_simp
  unfold L
  rw [e1, e2, e3]; ring

lemma L_smul (g : SL(2, ℤ)) : ∀ z, L (g • z) = L z := by
  refine gen (p := fun g => ∀ z, L (g • z) = L z) L_S L_T ?_ ?_ ?_ g
  · intro z; rw [one_smul]
  · intro a b ha hb z
    rw [mul_smul, ha, hb]
  · intro a ha z
    rw [← ha (a⁻¹ • z), smul_inv_smul]

noncomputable def P (z : ℍ) : ℝ := A (af (8 : ℕ) 0 z) * A (af (16 : ℕ) 0 z) * U (af (4 : ℕ) 0 z) ^ 6

lemma P_nonneg (z : ℍ) : 0 ≤ P z :=
  mul_nonneg (mul_nonneg (A_nonneg _) (A_nonneg _)) (pow_nonneg (U_nonneg _) _)

lemma P_cont : Continuous P := by
  unfold P
  have h8 := af_cont (a := (8 : ℕ)) 0 (by norm_num)
  have h16 := af_cont (a := (16 : ℕ)) 0 (by norm_num)
  have h4 := af_cont (a := (4 : ℕ)) 0 (by norm_num)
  exact ((A_cont.comp h8).mul (A_cont.comp h16)).mul ((U_cont.comp h4).pow 6)

lemma P_inv (g : SL(2, ℤ)) (hg : (16 : ℤ) ∣ g 1 0) (z : ℍ) : P (g • z) = P z := by
  obtain ⟨g8, _, _, _, _, h8⟩ := af_smul 8 (by norm_num) g (dvd_trans (by norm_num) hg)
  obtain ⟨g16, _, _, _, _, h16⟩ := af_smul 16 (by norm_num) g hg
  obtain ⟨g4, a1, a2, a3, a4, h4⟩ := af_smul 4 (by norm_num) g (dvd_trans (by norm_num) hg)
  unfold P
  rw [h8, h16, h4, A_smul, A_smul]
  congr 2
  have hu : ∀ z, U z = Uf (1, 1) z := fun z => (Uf11 z).symm
  rw [hu, hu, Uf_smul]
  congr 1
  unfold rb
  obtain ⟨k, hk⟩ := hg
  have hc : g4 1 0 = 4 * k := by
    rw [hk] at a3; push_cast at a3; linarith
  have hd := det' g
  rw [hk] at hd
  have two : (2 : ZMod 2) = 0 := by decide
  have hprod : ((g 0 0 : ℤ) : ZMod 2) * ((g 1 1 : ℤ) : ZMod 2) = 1 := by
    have := congrArg (fun x : ℤ => (x : ZMod 2)) hd
    push_cast at this
    have h16 : (16 : ZMod 2) = 0 := by decide
    rw [h16] at this
    simpa using this
  have hunit : ∀ a b : ZMod 2, a * b = 1 → a = 1 ∧ b = 1 := by decide
  obtain ⟨ha, hdd⟩ := hunit _ _ hprod
  have h4z : (4 : ZMod 2) = 0 := by decide
  rw [a1, a2, hc, a4]
  push_cast
  rw [ha, hdd, h4z]
  simp

lemma arith_aux {a b u l y B D : ℝ} (h1 : a ≤ l) (hb : 0 ≤ b) (h2 : b ≤ B) (hu : 0 ≤ u)
    (h3 : u ≤ 256 * y ^ 5) (h4 : l * y ^ 30 ≤ D) (hl : 0 ≤ l) (hB : 0 ≤ B) (hy : 0 ≤ y) :
    a * b * u ^ 6 ≤ B * D * 256 ^ 6 := by
  have e1 : u ^ 6 ≤ (256 * y ^ 5) ^ 6 := pow_le_pow_left₀ hu h3 6
  have e2 : (256 * y ^ 5) ^ 6 = 256 ^ 6 * y ^ 30 := by rw [mul_pow, ← pow_mul]
  rw [e2] at e1
  have hc : (0 : ℝ) ≤ 256 ^ 6 := by norm_num
  generalize (256 : ℝ) ^ 6 = c at *
  calc a * b * u ^ 6 ≤ l * B * (c * y ^ 30) :=
        mul_le_mul (mul_le_mul h1 h2 hb hl) e1 (pow_nonneg hu _) (mul_nonneg hl hB)
    _ = B * (l * y ^ 30) * c := by ring
    _ ≤ B * D * c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hB) hc

lemma P_bd : ∃ B : ℝ, ∀ z, P z ≤ B := by
  obtain ⟨B, hB0, hB⟩ := A_bd
  obtain ⟨K, hK0, hK⟩ := A_dec
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℝ, 1 ≤ N ∧ (1 / 2 : ℝ) ^ 30 * N = 1 := ⟨2 ^ 30, by norm_num, by norm_num⟩
  refine ⟨B * (3 * N * K) * 256 ^ 6, fun z => ?_⟩
  set τ := af (4 : ℕ) 0 z with hτ
  have h4 : (0 : ℝ) < (4 : ℕ) := by norm_num
  have h8 : (0 : ℝ) < (8 : ℕ) := by norm_num
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  set σ := g • τ with hσ
  have hτσ : τ = g⁻¹ • σ := by rw [hσ, inv_smul_smul]
  have hY := σ.im_pos
  have hU : U τ ≤ 256 * σ.im ^ 5 := by
    have : U τ = Uf (1, 1) τ := (Uf11 τ).symm
    rw [this, hτσ, Uf_smul]
    exact Uf_fd _ hg
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hA : A (af (8 : ℕ) 0 z) ≤ L σ := by
    have e1 : af (8 : ℕ) 0 z = af 2 0 τ := by
      ext
      rw [af_coe _ h8, af_coe _ h2, hτ, af_coe _ h4]
      push_cast; ring
    rw [e1, hσ, L_smul]
    unfold L
    have := A_nonneg (af (1 / 2) 0 τ)
    have := A_nonneg (af (1 / 2) (1 / 2) τ)
    linarith
  have hL : L σ * σ.im ^ 30 ≤ 3 * N * K := by
    unfold L
    have k1 := hK (af 2 0 σ)
    have k2 := hK (af (1 / 2) 0 σ)
    have k3 := hK (af (1 / 2) (1 / 2) σ)
    rw [af_im _ h2, mul_pow] at k1
    rw [af_im _ h12, mul_pow] at k2 k3
    have n1 := A_nonneg (af 2 0 σ)
    have n2 := A_nonneg (af (1 / 2) 0 σ)
    have n3 := A_nonneg (af (1 / 2) (1 / 2) σ)
    have hp : 0 < σ.im ^ 30 := by positivity
    have h230 : (1 : ℝ) ≤ 2 ^ 30 := by norm_num
    generalize (2 : ℝ) ^ 30 = N2 at k1 h230
    generalize (1 / 2 : ℝ) ^ 30 = N3 at k2 k3 hN
    generalize A (af 2 0 σ) = a1 at *
    generalize A (af (1 / 2) 0 σ) = a2 at *
    generalize A (af (1 / 2) (1 / 2) σ) = a3 at *
    generalize σ.im ^ 30 = y30 at *
    have q1 : a1 * y30 ≤ N * K := by
      have e1 : a1 * y30 ≤ a1 * (N2 * y30) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le h230) n1
      exact (e1.trans k1).trans (le_mul_of_one_le_left hK0 hN1)
    have q2 : a2 * y30 ≤ N * K := by
      have : a2 * y30 = N * (a2 * (N3 * y30)) := by linear_combination (-(a2 * y30)) * hN
      rw [this]
      exact mul_le_mul_of_nonneg_left k2 (by linarith)
    have q3 : a3 * y30 ≤ N * K := by
      have : a3 * y30 = N * (a3 * (N3 * y30)) := by linear_combination (-(a3 * y30)) * hN
      rw [this]
      exact mul_le_mul_of_nonneg_left k3 (by linarith)
    linarith
  have hL0 : 0 ≤ L σ := by
    exact add_nonneg (add_nonneg (A_nonneg _) (A_nonneg _)) (A_nonneg _)
  unfold P
  rw [← hτ]
  have hU0 := U_nonneg τ
  have hA16 := A_nonneg (af (16 : ℕ) 0 z)
  exact arith_aux hA hA16 (hB _) hU0 hU hL hL0 hB0 hY.le

noncomputable def FF (z : ℍ) : ℝ := P z ^ (1 / 12 : ℝ)

lemma FF_dat : ∃ M₀, Dat FF M₀ := by
  obtain ⟨B, hB⟩ := P_bd
  refine ⟨B ^ (1 / 12 : ℝ), ?_, ?_, ?_, ?_⟩
  · exact P_cont.rpow_const fun _ => Or.inr (by norm_num)
  · exact fun z => Real.rpow_nonneg (P_nonneg z) _
  · exact fun z => Real.rpow_le_rpow (P_nonneg z) (hB z) (by norm_num)
  · intro g hg z
    unfold FF
    rw [P_inv g hg]

lemma FF_pos : 0 < FF UpperHalfPlane.I := by
  unfold FF
  refine Real.rpow_pos_of_pos ?_ _
  unfold P
  refine mul_pos (mul_pos (A_pos _) (A_pos _)) (pow_pos ?_ _)
  set τ := af (4 : ℕ) 0 UpperHalfPlane.I with hτ
  have him : τ.im = 4 := by
    rw [hτ, af_im _ (by norm_num)]; simp
  unfold U
  have h1 := norm_jacobiTheta_sub_one_le (τ := τ) τ.im_pos
  have hne : jacobiTheta τ ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one, UpperHalfPlane.coe_im, him] at h1
    have e1 : Real.exp (-Real.pi * 4) ≤ 1 / 4 := by
      rw [neg_mul, Real.exp_neg, one_div]
      apply inv_anti₀ (by norm_num)
      have := Real.add_one_le_exp (Real.pi * 4)
      have := Real.pi_gt_three
      linarith
    have e0 := Real.exp_pos (-Real.pi * 4)
    have e2 : 2 / (1 - Real.exp (-Real.pi * 4)) ≤ 8 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have e3 : 2 / (1 - Real.exp (-Real.pi * 4)) * Real.exp (-Real.pi * 4) ≤ 8 / 3 * (1 / 4) :=
      mul_le_mul e2 e1 e0.le (by norm_num)
    linarith
  have := τ.im_pos
  positivity

end Tun

namespace Tun
open Finset Filter MeasureTheory Topology

section Karamata

variable {b : ℕ → ℝ}

noncomputable def Lam (b : ℕ → ℝ) (g : ℝ → ℝ) (σ : ℝ) : ℝ :=
  σ ^ (3 / 2 : ℝ) * ∑' k : ℕ, b k * Real.exp (-(k * σ)) * g (Real.exp (-(k * σ)))

noncomputable def Ig (g : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * g (Real.exp (-t)) * t ^ (1 / 2 : ℝ)

lemma gam (r : ℝ) (hr : 0 < r) : ∫ t in Set.Ioi (0 : ℝ), t ^ (1 / 2 : ℝ) * Real.exp (-(r * t)) =
    (1 / r) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2) := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (by norm_num) hr
  norm_num at this ⊢
  exact this

lemma gam_int : IntegrableOn (fun t : ℝ => t ^ (1 / 2 : ℝ) * Real.exp (-t)) (Set.Ioi 0) := by
  have := Real.GammaIntegral_convergent (s := 3 / 2) (by norm_num)
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  rw [mul_comm]; norm_num

lemma exp_mem {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩

lemma bdd (g : ℝ → ℝ) (hg : Continuous g) : ∃ K, 0 ≤ K ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hg.continuousOn
  exact ⟨K, (norm_nonneg _).trans (hK 0 (by simp)), hK⟩

lemma Ig_int (g : ℝ → ℝ) (hg : Continuous g) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * g (Real.exp (-t)) * t ^ (1 / 2 : ℝ)) (Set.Ioi 0) := by
  obtain ⟨K, hK0, hK⟩ := bdd g hg
  refine Integrable.mono' (gam_int.const_mul K) ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have : Continuous fun t : ℝ => t ^ (1 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
    fun_prop
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun t (ht : 0 < t) => ?_
    have := hK _ (exp_mem ht.le)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    have h1 := Real.exp_pos (-t)
    have h2 := Real.rpow_nonneg ht.le (1 / 2)
    calc Real.exp (-t) * |g (Real.exp (-t))| * t ^ (1 / 2 : ℝ) ≤ Real.exp (-t) * K * t ^ (1 / 2 : ℝ) := by gcongr
      _ = K * (t ^ (1 / 2 : ℝ) * Real.exp (-t)) := by ring

lemma Lam_sum (hb : ∀ k, 0 ≤ b k) (hs : ∀ σ, 0 < σ → Summable fun k : ℕ => b k * Real.exp (-(k * σ)))
    (g : ℝ → ℝ) (hg : Continuous g) {σ : ℝ} (hσ : 0 < σ) :
    Summable fun k : ℕ => b k * Real.exp (-(k * σ)) * g (Real.exp (-(k * σ))) := by
  obtain ⟨K, hK0, hK⟩ := bdd g hg
  refine Summable.of_norm_bounded ((hs σ hσ).mul_right K) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hb k) (Real.exp_pos _).le)]
  have h1 : 0 ≤ (k : ℝ) * σ := by positivity
  exact mul_le_mul_of_nonneg_left (hK _ (exp_mem h1)) (mul_nonneg (hb k) (Real.exp_pos _).le)

variable (hb : ∀ k, 0 ≤ b k) (hs : ∀ σ, 0 < σ → Summable fun k : ℕ => b k * Real.exp (-(k * σ)))
  {C : ℝ} (hC : Tendsto (fun σ : ℝ => σ ^ (3 / 2 : ℝ) * ∑' k : ℕ, b k * Real.exp (-(k * σ)))
    (𝓝[>] 0) (𝓝 C))

include hb hs hC

lemma Lam_poly (p : Polynomial ℝ) : Tendsto (Lam b fun x => p.eval x) (𝓝[>] 0)
    (𝓝 (C / Real.Gamma (3 / 2) * Ig fun x => p.eval x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e1 : Ig (fun x => (p + q).eval x) = Ig (fun x => p.eval x) + Ig (fun x => q.eval x) := by
      unfold Ig
      rw [← integral_add (Ig_int _ p.continuous) (Ig_int _ q.continuous)]
      congr 1; ext t
      simp only [Polynomial.eval_add]; ring
    rw [e1, mul_add]
    refine (hp.add hq).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with σ (hσ : 0 < σ)
    unfold Lam
    rw [← mul_add, ← (Lam_sum hb hs _ p.continuous hσ).tsum_add (Lam_sum hb hs _ q.continuous hσ)]
    congr 2; ext k
    simp only [Polynomial.eval_add]; ring
  | monomial n a =>
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hG : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have e1 : Ig (fun x => (Polynomial.monomial n a).eval x) =
        a * ((1 / ((n : ℝ) + 1)) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2)) := by
      rw [← gam _ hn, ← integral_const_mul]
      unfold Ig
      congr 1; ext t
      simp only [Polynomial.eval_monomial]
      rw [← Real.exp_nat_mul]
      rw [show Real.exp (-t) * (a * Real.exp (n * -t)) * t ^ (1 / 2 : ℝ) =
        a * (t ^ (1 / 2 : ℝ) * (Real.exp (-t) * Real.exp (n * -t))) by ring, ← Real.exp_add]
      congr 4; ring
    have e2 : C / Real.Gamma (3 / 2) * Ig (fun x => (Polynomial.monomial n a).eval x) =
        (a * (1 / ((n : ℝ) + 1)) ^ (3 / 2 : ℝ)) * C := by
      rw [e1]; field_simp
    rw [e2]
    have hlin : Tendsto (fun ε : ℝ => ((n : ℝ) + 1) * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun ε : ℝ => ((n : ℝ) + 1) * ε) (𝓝 0) (𝓝 (((n : ℝ) + 1) * 0)) := tendsto_id.const_mul _
        rw [mul_zero] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε (hε : 0 < ε)
        exact mul_pos hn hε
    refine Tendsto.congr' ?_ ((hC.comp hlin).const_mul (a * (1 / ((n : ℝ) + 1)) ^ (3 / 2 : ℝ)))
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with σ (hσ : 0 < σ)
    simp only [Function.comp]
    unfold Lam
    rw [Real.mul_rpow hn.le hσ.le, one_div, Real.inv_rpow hn.le]
    have hne : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
    have e3 : ∑' k : ℕ, b k * Real.exp (-(k * σ)) * (Polynomial.monomial n a).eval (Real.exp (-(k * σ))) =
        a * ∑' k : ℕ, b k * Real.exp (-(k * (((n : ℝ) + 1) * σ))) := by
      rw [← tsum_mul_left]
      congr 1; ext k
      simp only [Polynomial.eval_monomial]
      rw [← Real.exp_nat_mul]
      rw [show b k * Real.exp (-(k * σ)) * (a * Real.exp (n * -(k * σ))) =
        a * (b k * (Real.exp (-(k * σ)) * Real.exp (n * -(k * σ)))) by ring, ← Real.exp_add]
      congr 3; ring_nf
    rw [e3]
    generalize (∑' k : ℕ, b k * Real.exp (-(k * (((n : ℝ) + 1) * σ)))) = S
    field_simp

lemma Lam_cont (g : ℝ → ℝ) (hg : Continuous g) : Tendsto (Lam b g) (𝓝[>] 0)
    (𝓝 (C / Real.Gamma (3 / 2) * Ig g)) := by
  have hG : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hC0 : 0 ≤ C := by
    refine ge_of_tendsto hC ?_
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with σ (hσ : 0 < σ)
    exact mul_nonneg (Real.rpow_nonneg hσ.le _) (tsum_nonneg fun k => mul_nonneg (hb k) (Real.exp_pos _).le)
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ := η / (4 * (C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn δ hδ0
  have h1 := Lam_poly hb hs hC p
  rw [Metric.tendsto_nhds] at h1
  have h2 : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ ^ (3 / 2 : ℝ) * ∑' k : ℕ, b k * Real.exp (-(k * σ)) < C + 1 :=
    hC.eventually (eventually_lt_nhds (by linarith))
  have h3 : |Ig (fun x => p.eval x) - Ig g| ≤ δ * Real.Gamma (3 / 2) := by
    have e1 : δ * Real.Gamma (3 / 2) = ∫ t in Set.Ioi (0 : ℝ), δ * (t ^ (1 / 2 : ℝ) * Real.exp (-t)) := by
      rw [integral_const_mul]
      have := gam 1 one_pos
      simp only [one_mul, div_one, Real.one_rpow] at this
      rw [this]
    rw [e1]
    unfold Ig
    rw [← integral_sub (Ig_int _ p.continuous) (Ig_int _ hg)]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (gam_int.const_mul δ) ?_)
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun t (ht : 0 < t) => ?_
    have := (hp _ (exp_mem ht.le)).le
    rw [← sub_mul, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    have h1 := Real.exp_pos (-t)
    have h2 := Real.rpow_nonneg ht.le (1 / 2)
    calc _ ≤ Real.exp (-t) * δ * t ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by ring
  filter_upwards [h1 (η / 4) (by positivity), h2, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)]
    with σ k1 k2 (hσ : 0 < σ)
  have h4 : |Lam b g σ - Lam b (fun x => p.eval x) σ| ≤ δ * (C + 1) := by
    unfold Lam
    rw [← mul_sub, ← (Lam_sum hb hs _ hg hσ).tsum_sub (Lam_sum hb hs _ p.continuous hσ), abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hσ.le _)]
    have e2 : |∑' k : ℕ, (b k * Real.exp (-(k * σ)) * g (Real.exp (-(k * σ))) -
        b k * Real.exp (-(k * σ)) * p.eval (Real.exp (-(k * σ))))| ≤ ∑' k : ℕ, δ * (b k * Real.exp (-(k * σ))) := by
      rw [← Real.norm_eq_abs]
      refine tsum_of_norm_bounded ((hs σ hσ).mul_left δ).hasSum fun k => ?_
      have hk : 0 ≤ (k : ℝ) * σ := by positivity
      have := (hp _ (exp_mem hk)).le
      rw [abs_sub_comm] at this
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hb k) (Real.exp_pos _).le), mul_comm]
      exact mul_le_mul_of_nonneg_right this (mul_nonneg (hb k) (Real.exp_pos _).le)
    rw [tsum_mul_left] at e2
    calc _ ≤ σ ^ (3 / 2 : ℝ) * (δ * ∑' k : ℕ, b k * Real.exp (-(k * σ))) :=
          mul_le_mul_of_nonneg_left e2 (Real.rpow_nonneg hσ.le _)
      _ = δ * (σ ^ (3 / 2 : ℝ) * ∑' k : ℕ, b k * Real.exp (-(k * σ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k2.le hδ0.le
  have h5 : δ * (C + 1) = η / 4 := by rw [hδ]; field_simp
  have h6 : |C / Real.Gamma (3 / 2) * Ig (fun x => p.eval x) - C / Real.Gamma (3 / 2) * Ig g| ≤ η / 4 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ C / Real.Gamma (3 / 2) * (δ * Real.Gamma (3 / 2)) := by gcongr
      _ = C * δ := by field_simp
      _ ≤ δ * (C + 1) := by nlinarith
      _ = _ := h5
  rw [Real.dist_eq] at k1 ⊢
  have e : Lam b g σ - C / Real.Gamma (3 / 2) * Ig g = (Lam b g σ - Lam b (fun x => p.eval x) σ) +
    (Lam b (fun x => p.eval x) σ - C / Real.Gamma (3 / 2) * Ig (fun x => p.eval x)) +
    (C / Real.Gamma (3 / 2) * Ig (fun x => p.eval x) - C / Real.Gamma (3 / 2) * Ig g) := by ring
  rw [e]
  have := abs_add_three (Lam b g σ - Lam b (fun x => p.eval x) σ)
    (Lam b (fun x => p.eval x) σ - C / Real.Gamma (3 / 2) * Ig (fun x => p.eval x))
    (C / Real.Gamma (3 / 2) * Ig (fun x => p.eval x) - C / Real.Gamma (3 / 2) * Ig g)
  linarith

omit hb hs hC in
/-- ramp -/
lemma sqrt_int (u : ℝ) (hu : 0 ≤ u) : ∫ t in Set.Ioc (0 : ℝ) u, t ^ (1 / 2 : ℝ) = 2 / 3 * u ^ (3 / 2 : ℝ) := by
  rw [← intervalIntegral.integral_of_le hu, integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

omit hb hs hC in
lemma sqrt_on (u : ℝ) : IntegrableOn (fun t : ℝ => t ^ (1 / 2 : ℝ)) (Set.Ioc 0 u) := by
  have : Continuous fun t : ℝ => t ^ (1 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  exact (this.integrableOn_Icc (a := 0) (b := u)).mono_set Set.Ioc_subset_Icc_self

noncomputable def rmp (c δ t : ℝ) : ℝ := max 0 (min 1 ((c - t) / δ))

noncomputable def gr (c δ x : ℝ) : ℝ :=
  rmp c δ (-Real.log (max x (Real.exp (-3)))) / max x (Real.exp (-3))

omit hb hs hC in
lemma gr_cont (c δ : ℝ) : Continuous (gr c δ) := by
  unfold gr rmp
  have h1 : ∀ x : ℝ, max x (Real.exp (-3)) ≠ 0 := fun x => (lt_max_of_lt_right (Real.exp_pos _)).ne'
  have h2 : Continuous fun x : ℝ => max x (Real.exp (-3)) := by fun_prop
  have h3 : Continuous fun x : ℝ => Real.log (max x (Real.exp (-3))) := h2.log h1
  exact Continuous.div (by fun_prop) h2 h1

omit hb hs hC in
lemma rmp_nonneg (c δ t : ℝ) : 0 ≤ rmp c δ t := le_max_left _ _

omit hb hs hC in
lemma rmp_le (c δ t : ℝ) : rmp c δ t ≤ 1 := max_le zero_le_one (min_le_left _ _)

omit hb hs hC in
lemma rmp_zero {c δ t : ℝ} (hδ : 0 < δ) (h : c ≤ t) : rmp c δ t = 0 := by
  unfold rmp
  refine max_eq_left ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

omit hb hs hC in
lemma rmp_one {c δ t : ℝ} (hδ : 0 < δ) (h : t ≤ c - δ) : rmp c δ t = 1 := by
  unfold rmp
  rw [min_eq_left, max_eq_right zero_le_one]
  rw [le_div_iff₀ hδ]; linarith

omit hb hs hC in
lemma gr_exp {c δ : ℝ} (hδ : 0 < δ) (hc : c ≤ 3) (t : ℝ) :
    Real.exp (-t) * gr c δ (Real.exp (-t)) = rmp c δ t := by
  unfold gr
  rcases le_total t 3 with h | h
  · rw [max_eq_left (Real.exp_le_exp.2 (by linarith)), Real.log_exp, neg_neg]
    have := (Real.exp_pos (-t)).ne'
    field_simp
  · rw [max_eq_right (Real.exp_le_exp.2 (by linarith)), Real.log_exp, neg_neg,
      rmp_zero hδ hc, rmp_zero hδ (hc.trans h)]
    simp

omit hb hs hC in
lemma Ig_le {c δ : ℝ} (hδ : 0 < δ) (hc : c ≤ 3) (hc0 : 0 ≤ c) : Ig (gr c δ) ≤ 2 / 3 * c ^ (3 / 2 : ℝ) := by
  have h1 : Ig (gr c δ) = ∫ t in Set.Ioc (0 : ℝ) c, rmp c δ t * t ^ (1 / 2 : ℝ) := by
    unfold Ig
    simp_rw [gr_exp hδ hc]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun t ht => ht.1) fun t ht => ?_
    have : c ≤ t := by
      by_contra hh
      exact ht.2 ⟨ht.1, (not_le.1 hh).le⟩
    rw [rmp_zero hδ this, zero_mul]
  rw [h1, ← sqrt_int c hc0]
  refine setIntegral_mono_on ?_ (sqrt_on c) measurableSet_Ioc fun t ht => ?_
  · have h2 := (Ig_int (gr c δ) (gr_cont c δ)).mono_set (fun t (ht : t ∈ Set.Ioc (0 : ℝ) c) => ht.1)
    simpa only [gr_exp hδ hc] using h2
  · have := rmp_le c δ t
    have h3 := Real.rpow_nonneg ht.1.le (1 / 2)
    nlinarith

omit hb hs hC in
lemma le_Ig {c δ : ℝ} (hδ : 0 < δ) (hc : c ≤ 3) (hc0 : 0 ≤ c - δ) : 2 / 3 * (c - δ) ^ (3 / 2 : ℝ) ≤ Ig (gr c δ) := by
  rw [← sqrt_int (c - δ) hc0]
  have h2 := Ig_int (gr c δ) (gr_cont c δ)
  unfold Ig
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set h2 ?_ (Eventually.of_forall
    (fun t (ht : t ∈ Set.Ioc (0 : ℝ) (c - δ)) => ht.1)))
  · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [gr_exp hδ hc, rmp_one hδ ht.2, one_mul]
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun t (ht : 0 < t) => ?_
    rw [gr_exp hδ hc]
    exact mul_nonneg (rmp_nonneg _ _ _) (Real.rpow_nonneg ht.le _)

theorem karamata : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, b k) / (n : ℝ) ^ (3 / 2 : ℝ)) atTop
    (𝓝 (C / Real.Gamma (3 / 2) * (2 / 3))) := by
  have hG : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hC0 : 0 ≤ C := by
    refine ge_of_tendsto hC ?_
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with σ (hσ : 0 < σ)
    exact mul_nonneg (Real.rpow_nonneg hσ.le _) (tsum_nonneg fun k => mul_nonneg (hb k) (Real.exp_pos _).le)
  set D := C / Real.Gamma (3 / 2) with hD
  have hD0 : 0 ≤ D := by positivity
  -- pass to range (n+1)
  have hsig : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos one_pos this
  have hpow : ∀ n : ℕ, 0 < n → (1 / (n : ℝ)) ^ (3 / 2 : ℝ) = 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
    intro n _
    rw [Real.div_rpow zero_le_one (Nat.cast_nonneg n), Real.one_rpow]
  have hLamr : ∀ (c δ : ℝ), 0 < δ → c ≤ 3 → ∀ n : ℕ, 0 < n → Lam b (gr c δ) (1 / n) =
      (1 / (n : ℝ) ^ (3 / 2 : ℝ)) * ∑' k : ℕ, b k * rmp c δ (k / n) := by
    intro c δ hδ hc n hn
    unfold Lam
    rw [hpow n hn]
    congr 2; ext k
    rw [mul_assoc, gr_exp hδ hc, mul_one_div]
  have hsr : ∀ (c δ : ℝ), 0 < δ → c ≤ 3 → ∀ n : ℕ, 0 < n → Summable fun k : ℕ => b k * rmp c δ (k / n) := by
    intro c δ hδ hc n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := Lam_sum hb hs (gr c δ) (gr_cont c δ) (σ := 1 / n) (by positivity)
    refine this.congr fun k => ?_
    rw [mul_assoc, gr_exp hδ hc, mul_one_div]
  -- upper
  have hup : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ n : ℕ, 0 < n →
      (∑ k ∈ Icc 1 n, b k) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ Lam b (gr (1 + δ) δ) (1 / n) := by
    intro δ hδ hδ1 n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hLamr _ _ hδ (by linarith) n hn, div_eq_mul_one_div, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e1 : ∑ k ∈ Icc 1 n, b k = ∑ k ∈ Icc 1 n, b k * rmp (1 + δ) δ (k / n) := by
      refine sum_congr rfl fun k hk => ?_
      rw [rmp_one hδ, mul_one]
      have : (k : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hk).2
      have : (k : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact this
      linarith
    rw [e1]
    exact (hsr _ _ hδ (by linarith) n hn).sum_le_tsum _ fun k _ => mul_nonneg (hb k) (rmp_nonneg _ _ _)
  -- lower
  have hlo : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ n : ℕ, 0 < n →
      Lam b (gr 1 δ) (1 / n) ≤ (b 0 + ∑ k ∈ Icc 1 n, b k) / (n : ℝ) ^ (3 / 2 : ℝ) := by
    intro δ hδ hδ1 n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hLamr _ _ hδ (by linarith) n hn, div_eq_mul_one_div (b 0 + ∑ k ∈ Icc 1 n, b k),
      mul_comm (1 / (n : ℝ) ^ (3 / 2 : ℝ))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have e2 : ∑' k : ℕ, b k * rmp 1 δ (k / n) = ∑ k ∈ Icc 0 n, b k * rmp 1 δ (k / n) := by
      refine tsum_eq_sum fun k hk => ?_
      have : n < k := by simpa using hk
      have : (n : ℝ) ≤ k := by exact_mod_cast this.le
      rw [rmp_zero hδ, mul_zero]
      rw [le_div_iff₀ hn']; linarith
    rw [e2]
    have e3 : Icc 0 n = insert 0 (Icc 1 n) := by
      ext k; simp only [mem_insert, mem_Icc]; omega
    rw [e3, sum_insert (by simp)]
    refine add_le_add ?_ (sum_le_sum fun k _ => ?_)
    · exact mul_le_of_le_one_right (hb 0) (rmp_le _ _ _)
    · exact mul_le_of_le_one_right (hb k) (rmp_le _ _ _)
  have hb0 : Tendsto (fun n : ℕ => b 0 / (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro η hη
  -- choose δ
  have hrp : Continuous fun δ : ℝ => D * (2 / 3 * (1 + δ) ^ (3 / 2 : ℝ)) := by
    have : Continuous fun t : ℝ => t ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
    have h2 : Continuous fun δ : ℝ => (1 + δ) ^ (3 / 2 : ℝ) := this.comp (by fun_prop)
    fun_prop
  have hrm : Continuous fun δ : ℝ => D * (2 / 3 * (1 - δ) ^ (3 / 2 : ℝ)) := by
    have : Continuous fun t : ℝ => t ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
    have h2 : Continuous fun δ : ℝ => (1 - δ) ^ (3 / 2 : ℝ) := this.comp (by fun_prop)
    fun_prop
  have l1 := hrp.tendsto 0
  have l2 := hrm.tendsto 0
  simp only [add_zero, sub_zero, Real.one_rpow, mul_one] at l1 l2
  have hne : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
  have hex : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 ∧ D * (2 / 3 * (1 + δ) ^ (3 / 2 : ℝ)) < D * (2 / 3) + η / 2 ∧
      D * (2 / 3) - η / 2 < D * (2 / 3 * (1 - δ) ^ (3 / 2 : ℝ)) := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)),
      eventually_nhdsWithin_of_eventually_nhds (l1.eventually (eventually_lt_nhds (show D * (2 / 3) < D * (2 / 3) + η / 2 by linarith))),
      eventually_nhdsWithin_of_eventually_nhds (l2.eventually (eventually_gt_nhds (show D * (2 / 3) - η / 2 < D * (2 / 3) by linarith)))]
      with δ d1 d2 d3 d4
    exact ⟨d1, d2.le, d3, d4⟩
  obtain ⟨δ, hδ0, hδ1, hδu, hδl⟩ := hex.exists
  have tu := (Lam_cont hb hs hC _ (gr_cont (1 + δ) δ)).comp hsig
  have tl := (Lam_cont hb hs hC _ (gr_cont 1 δ)).comp hsig
  have u1 : D * Ig (gr (1 + δ) δ) < D * (2 / 3) + η / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Ig_le hδ0 (by linarith) (by linarith)) hD0) hδu
  have u2 : D * (2 / 3) - η / 2 < D * Ig (gr 1 δ) :=
    lt_of_lt_of_le hδl (mul_le_mul_of_nonneg_left (le_Ig hδ0 (by linarith) (by linarith)) hD0)
  filter_upwards [tu.eventually (eventually_lt_nhds u1), tl.eventually (eventually_gt_nhds u2),
    hb0.eventually (eventually_lt_nhds (show (0 : ℝ) < η / 2 by positivity)), eventually_gt_atTop 0]
    with n n1 n2 n3 hn
  simp only [Function.comp] at n1 n2
  have a1 := hup δ hδ0 hδ1 n hn
  have a2 := hlo δ hδ0 hδ1 n hn
  rw [add_div] at a2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Karamata

end Tun

namespace Tun
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open Polynomial (X)

noncomputable def etaP (N : ℕ) : Polynomial ℤ := ∏ m ∈ Icc 1 N, (1 - X ^ (8 * m)) * (1 - X ^ (16 * m))
noncomputable def thP (N : ℕ) : Polynomial ℤ := 1 + 2 * ∑ m ∈ Icc 1 N, X ^ (2 * m ^ 2)
noncomputable def PN (N : ℕ) : Polynomial ℤ := X * etaP N * thP N

noncomputable abbrev a (n : ℕ) : ℤ := OMA.S_oeis_a034950.a n

lemma a_def (n : ℕ) : a n = (PN n).coeff n := rfl

lemma PN_succ (N : ℕ) : (X : Polynomial ℤ) ^ (N + 1) ∣ PN (N + 1) - PN N := by
  set Y : Polynomial ℤ := X ^ (N + 1) with hY
  have e1 : etaP (N + 1) = etaP N * ((1 - Y ^ 8) * (1 - Y ^ 16)) := by
    unfold etaP
    rw [prod_Icc_succ_top (by omega), hY, ← pow_mul, ← pow_mul, mul_comm (N + 1) 8, mul_comm (N + 1) 16]
  have e2 : thP (N + 1) = thP N + 2 * (Y * Y ^ (2 * N + 1)) := by
    unfold thP
    rw [sum_Icc_succ_top (by omega), hY, ← pow_succ', ← pow_mul, mul_add, ← add_assoc]
    congr 3
    ring
  unfold PN
  rw [e1, e2]
  generalize Y ^ (2 * N + 1) = Z
  refine ⟨X * etaP N * (2 * Z + (Y ^ 23 - Y ^ 7 - Y ^ 15) * (thP N + 2 * (Y * Z))), ?_⟩
  ring

lemma PN_stable (n : ℕ) : ∀ j, (PN (n + j)).coeff n = a n := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := Polynomial.X_pow_dvd_iff.1 (PN_succ (n + j)) n (by omega)
    rw [Polynomial.coeff_sub, sub_eq_zero] at h
    rw [← add_assoc, h, ih]

/-- majorants -/
def Maj (p : Polynomial ℤ) (q : Polynomial ℝ) : Prop := ∀ k, |((p.coeff k : ℤ) : ℝ)| ≤ q.coeff k

lemma Maj.mul {p p' : Polynomial ℤ} {q q' : Polynomial ℝ} (h : Maj p q) (h' : Maj p' q') :
    Maj (p * p') (q * q') := by
  intro k
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  push_cast
  rw [abs_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

lemma Maj.add {p p' : Polynomial ℤ} {q q' : Polynomial ℝ} (h : Maj p q) (h' : Maj p' q') :
    Maj (p + p') (q + q') := by
  intro k
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  push_cast
  exact (abs_add_le _ _).trans (add_le_add (h k) (h' k))

lemma Maj.pow_X (n : ℕ) : Maj (X ^ n) (X ^ n) := by
  intro k
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  split_ifs <;> simp

lemma Maj.one : Maj 1 1 := by simpa using Maj.pow_X 0

lemma Maj.one_sub (n : ℕ) : Maj (1 - X ^ n) (1 + X ^ n) := by
  intro k
  rw [Polynomial.coeff_sub, Polynomial.coeff_add]
  have h1 := Maj.one k
  have h2 := Maj.pow_X n k
  push_cast
  exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma Maj.prod (N : ℕ) : Maj (etaP N) (∏ m ∈ Icc 1 N, (1 + X ^ (8 * m)) * (1 + X ^ (16 * m))) := by
  unfold etaP
  induction N with
  | zero => simpa using Maj.one
  | succ N ih =>
    rw [prod_Icc_succ_top (by omega), prod_Icc_succ_top (by omega)]
    exact ih.mul ((Maj.one_sub _).mul (Maj.one_sub _))

lemma Maj.zero : Maj 0 0 := by intro k; simp

lemma Maj.sum (N : ℕ) : Maj (∑ m ∈ Icc 1 N, X ^ (2 * m ^ 2)) (∑ m ∈ Icc 1 N, X ^ (2 * m ^ 2)) := by
  induction N with
  | zero => simpa using Maj.zero
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    exact ih.add (Maj.pow_X _)

noncomputable def QN (N : ℕ) : Polynomial ℝ := X * (∏ m ∈ Icc 1 N, (1 + X ^ (8 * m)) * (1 + X ^ (16 * m))) *
  (1 + (∑ m ∈ Icc 1 N, X ^ (2 * m ^ 2) + ∑ m ∈ Icc 1 N, X ^ (2 * m ^ 2)))

lemma Maj_PN (N : ℕ) : Maj (PN N) (QN N) := by
  unfold PN QN thP
  have h1 : Maj X X := by simpa using Maj.pow_X 1
  rw [two_mul]
  exact (h1.mul (Maj.prod N)).mul (Maj.one.add ((Maj.sum N).add (Maj.sum N)))

lemma geo_le {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (N : ℕ) : ∑ m ∈ Icc 1 N, r ^ m ≤ 1 / (1 - r) := by
  have hs := (summable_geometric_of_lt_one h0.le h1)
  have := hs.sum_le_tsum (Icc 1 N) fun k _ => by positivity
  rwa [tsum_geometric_of_lt_one h0.le h1, ← one_div] at this

lemma QN_bd {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ∃ B : ℝ, ∀ N, (QN N).eval r ≤ B := by
  set D := 1 / (1 - r) with hD
  have hD0 : 0 < D := by rw [hD]; exact div_pos one_pos (by linarith)
  refine ⟨1 * Real.exp (2 * D) * (1 + (D + D)), fun N => ?_⟩
  unfold QN
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_finsetSum]
  have hg := geo_le h0 h1 N
  have e1 : ∏ m ∈ Icc 1 N, (1 + r ^ (8 * m)) * (1 + r ^ (16 * m)) ≤ Real.exp (2 * D) := by
    calc ∏ m ∈ Icc 1 N, (1 + r ^ (8 * m)) * (1 + r ^ (16 * m)) ≤ ∏ m ∈ Icc 1 N, Real.exp (2 * r ^ m) := by
          refine prod_le_prod (fun m _ => by positivity) fun m _ => ?_
          rw [two_mul, Real.exp_add]
          have h8 : r ^ (8 * m) ≤ r ^ m := pow_le_pow_of_le_one h0.le h1.le (by omega)
          have h16 : r ^ (16 * m) ≤ r ^ m := pow_le_pow_of_le_one h0.le h1.le (by omega)
          have hx := Real.add_one_le_exp (r ^ m)
          refine mul_le_mul (by linarith) (by linarith) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (2 * ∑ m ∈ Icc 1 N, r ^ m) := by rw [← Real.exp_sum, mul_sum]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have e2 : ∑ m ∈ Icc 1 N, r ^ (2 * m ^ 2) ≤ D := by
    refine (sum_le_sum fun m hm => ?_).trans hg
    refine pow_le_pow_of_le_one h0.le h1.le ?_
    nlinarith [(mem_Icc.1 hm).1]
  have e3 : 0 ≤ ∏ m ∈ Icc 1 N, (1 + r ^ (8 * m)) * (1 + r ^ (16 * m)) := prod_nonneg fun m _ => by positivity
  have e4 : 0 ≤ ∑ m ∈ Icc 1 N, r ^ (2 * m ^ 2) := sum_nonneg fun m _ => by positivity
  refine mul_le_mul (mul_le_mul h1.le e1 e3 zero_le_one) (by linarith) (by linarith) (by positivity)

lemma coeff_bd {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ∃ B : ℝ, 0 ≤ B ∧ ∀ N k, |(((PN N).coeff k : ℤ) : ℝ)| ≤ B / r ^ k := by
  obtain ⟨B, hB⟩ := QN_bd h0 h1
  have key : ∀ N k, |(((PN N).coeff k : ℤ) : ℝ)| ≤ B / r ^ k := by
    intro N k
    have hm := Maj_PN N
    refine (hm k).trans ?_
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (hB N)
    have hnn : ∀ j, 0 ≤ (QN N).coeff j := fun j => (abs_nonneg _).trans (hm j)
    rw [Polynomial.eval_eq_sum_range' (n := max (QN N).natDegree k + 1) (by omega)]
    exact single_le_sum (f := fun j => (QN N).coeff j * r ^ j) (fun j _ => mul_nonneg (hnn j) (by positivity))
      (mem_range.2 (by omega))
  refine ⟨B, ?_, key⟩
  have := (abs_nonneg _).trans (key 0 0)
  simpa using this

lemma a_bd {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k, |((a k : ℤ) : ℝ)| ≤ B / r ^ k := by
  obtain ⟨B, hB0, hB⟩ := coeff_bd h0 h1
  exact ⟨B, hB0, fun k => hB k k⟩

/-- the generating function -/
lemma gen_lim {q : ℂ} (hq : ‖q‖ < 1) : Summable (fun n : ℕ => ((a n : ℤ) : ℂ) * q ^ n) ∧
    Summable (fun n : ℕ => ‖((a n : ℤ) : ℂ) * q ^ n‖) ∧
    Tendsto (fun N => (PN N).eval₂ (Int.castRingHom ℂ) q) atTop (𝓝 (∑' n : ℕ, ((a n : ℤ) : ℂ) * q ^ n)) := by
  set r := (1 + ‖q‖) / 2 with hr
  have hq0 := norm_nonneg q
  have r0 : 0 < r := by rw [hr]; linarith
  have r1 : r < 1 := by rw [hr]; linarith
  have hqr : ‖q‖ / r < 1 := by rw [div_lt_one r0, hr]; linarith
  obtain ⟨B, hB0, hB⟩ := coeff_bd r0 r1
  have hgeo : Summable fun n : ℕ => B * (‖q‖ / r) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hqr).mul_left B
  have hterm : ∀ N n : ℕ, ‖(((PN N).coeff n : ℤ) : ℂ) * q ^ n‖ ≤ B * (‖q‖ / r) ^ n := by
    intro N n
    rw [norm_mul, norm_pow, Complex.norm_intCast, div_pow]
    calc _ ≤ B / r ^ n * ‖q‖ ^ n := by gcongr; exact hB N n
      _ = _ := by ring
  have hn : Summable (fun n : ℕ => ‖((a n : ℤ) : ℂ) * q ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm n n) hgeo
  refine ⟨hn.of_norm, hn, ?_⟩
  have e : ∀ N, (PN N).eval₂ (Int.castRingHom ℂ) q = ∑' n : ℕ, (((PN N).coeff n : ℤ) : ℂ) * q ^ n := by
    intro N
    rw [Polynomial.eval₂_eq_sum_range, tsum_eq_sum (s := range ((PN N).natDegree + 1))]
    · rfl
    · intro n hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn)]
      simp
  simp_rw [e]
  refine tendsto_tsum_of_dominated_convergence hgeo (fun n => ?_) (Eventually.of_forall fun N n => hterm N n)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [PN_stable]

/-- value -/
lemma gen_val (z : ℍ) : ∑' n : ℕ, ((a n : ℤ) : ℂ) * Complex.exp (2 * Real.pi * I * z) ^ n =
    ModularForm.eta (8 * (z : ℂ)) * ModularForm.eta (16 * (z : ℂ)) * jacobiTheta (4 * (z : ℂ)) := by
  set q := Complex.exp (2 * Real.pi * I * z) with hq
  have hq1 : ‖q‖ < 1 := by
    rw [hq]; exact UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hlim := (gen_lim hq1).2.2
  refine tendsto_nhds_unique hlim ?_
  have hz := z.im_pos
  have hprod : ∀ m : ℕ, 0 < m → Tendsto (fun N : ℕ => ∏ k ∈ Icc 1 N, (1 - q ^ (m * k))) atTop
      (𝓝 (∏' n, (1 - ModularForm.eta_q n ((m : ℂ) * z)))) := by
    intro m hm
    have hqm : ‖q ^ m‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq1 hm.ne'
    have h1 := (ModularForm.multipliable_one_sub_pow hqm).hasProd.tendsto_prod_nat
    have e1 : ∀ n, 1 - ModularForm.eta_q n ((m : ℂ) * z) = 1 - (q ^ m) ^ (n + 1) := by
      intro n
      have : Complex.exp (2 * Real.pi * I * ((m : ℂ) * z)) = q ^ m := by
        rw [hq, ← Complex.exp_nat_mul]; congr 1; ring
      rw [ModularForm.eta_q_eq_pow, this]
    simp_rw [e1]
    refine h1.congr fun N => ?_
    have e2 : Icc 1 N = (range N).image (· + 1) := by
      ext k; simp only [mem_Icc, mem_image, mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [e2, prod_image (by intro x _ y _ h; simpa using h)]
    refine prod_congr rfl fun n _ => ?_
    rw [pow_mul]
  have hth : Tendsto (fun N : ℕ => 1 + 2 * ∑ k ∈ Icc 1 N, q ^ (2 * k ^ 2)) atTop (𝓝 (jacobiTheta (4 * (z : ℂ)))) := by
    have h4 : 0 < (4 * (z : ℂ)).im := by simpa using hz
    have h1 := (hasSum_nat_jacobiTheta h4).tendsto_sum_nat
    have h2 := (h1.const_mul 2).const_add 1
    rw [mul_div_cancel₀ _ (two_ne_zero' ℂ), add_sub_cancel] at h2
    refine h2.congr fun N => ?_
    have e2 : Icc 1 N = (range N).image (· + 1) := by
      ext k; simp only [mem_Icc, mem_image, mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [e2, sum_image (by intro x _ y _ h; simpa using h)]
    congr 2
    refine sum_congr rfl fun n _ => ?_
    rw [hq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hall := ((hprod 8 (by norm_num)).mul (hprod 16 (by norm_num))).const_mul q |>.mul hth
  have e0 : ModularForm.eta (8 * (z : ℂ)) * ModularForm.eta (16 * (z : ℂ)) * jacobiTheta (4 * (z : ℂ)) =
      q * ((∏' n, (1 - ModularForm.eta_q n (((8 : ℕ) : ℂ) * z))) *
        (∏' n, (1 - ModularForm.eta_q n (((16 : ℕ) : ℂ) * z)))) * jacobiTheta (4 * (z : ℂ)) := by
    unfold ModularForm.eta
    have : q = Function.Periodic.qParam 24 (8 * (z : ℂ)) * Function.Periodic.qParam 24 (16 * (z : ℂ)) := by
      unfold Function.Periodic.qParam
      rw [← Complex.exp_add, hq]
      congr 1
      push_cast
      ring
    rw [this]
    push_cast
    ring
  rw [e0]
  refine hall.congr fun N => ?_
  unfold PN etaP thP
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_finsetProd, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_ofNat, prod_mul_distrib]

/-- Parseval -/
lemma parseval (c : ℕ → ℂ) (hc : Summable fun n => ‖c n‖) :
    ∫ x in (0 : ℝ)..1, ‖∑' n : ℕ, c n * Complex.exp (2 * Real.pi * I * x) ^ n‖ ^ 2 = ∑' n : ℕ, ‖c n‖ ^ 2 := by
  set E : ℕ → ℝ → ℂ := fun n x => Complex.exp (2 * Real.pi * I * x) ^ n with hE
  have hEn : ∀ n x, ‖E n x‖ = 1 := by
    intro n x
    rw [hE, norm_pow]
    have : (2 * Real.pi * I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hEc : ∀ n, Continuous (E n) := by intro n; rw [hE]; fun_prop
  have horth : ∀ n m, ∫ x in (0 : ℝ)..1, E n x * (starRingEnd ℂ) (E m x) = if n = m then 1 else 0 := by
    intro n m
    have e1 : ∀ x : ℝ, E n x * (starRingEnd ℂ) (E m x) = Complex.exp ((2 * Real.pi * I * ((n : ℂ) - m)) * x) := by
      intro x
      simp only [hE]
      rw [map_pow, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp
      rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
      ring
    simp_rw [e1]
    split_ifs with h
    · subst h; simp
    · have hne : (2 * Real.pi * I * ((n : ℂ) - m)) ≠ 0 := by
        refine mul_ne_zero Complex.two_pi_I_ne_zero ?_
        rw [sub_ne_zero]; exact_mod_cast h
      rw [integral_exp_mul_complex hne]
      have : Complex.exp (2 * Real.pi * I * ((n : ℂ) - m) * ((1 : ℝ) : ℂ)) = 1 := by
        rw [Complex.exp_eq_one_iff]
        exact ⟨(n : ℤ) - m, by push_cast; ring⟩
      rw [this]; simp
  have hcE : ∀ x, Summable fun n => ‖c n * E n x‖ := by
    intro x
    simp_rw [norm_mul, hEn, mul_one]; exact hc
  set f : ℝ → ℂ := fun x => ∑' n, c n * E n x with hf
  have hfc : Continuous f := by
    refine continuous_tsum (u := fun n => ‖c n‖) (fun n => continuous_const.mul (hEc n)) hc fun n x => ?_
    rw [norm_mul, hEn, mul_one]
  -- inner
  have hin : ∀ m, ∫ x in (0 : ℝ)..1, f x * (starRingEnd ℂ) (E m x) = c m := by
    intro m
    have h1 := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := 1)
      (f := fun n => (⟨fun x => c n * E n x * (starRingEnd ℂ) (E m x), by
        have := hEc n; have := hEc m; fun_prop⟩ : C(ℝ, ℂ))) ?_
    · have e2 : ∀ x, ∑' n, c n * E n x * (starRingEnd ℂ) (E m x) = f x * (starRingEnd ℂ) (E m x) := by
        intro x; rw [tsum_mul_right]
      simp only [ContinuousMap.coe_mk] at h1
      simp_rw [e2] at h1
      rw [← h1.tsum_eq]
      have e3 : ∀ n, ∫ x in (0 : ℝ)..1, c n * E n x * (starRingEnd ℂ) (E m x) = if n = m then c n else 0 := by
        intro n
        simp_rw [mul_assoc]
        rw [intervalIntegral.integral_const_mul, horth]
        split_ifs <;> simp
      simp_rw [e3]
      rw [tsum_ite_eq]
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hc
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_
      simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk]
      rw [norm_mul, norm_mul, hEn, RCLike.norm_conj, hEn, mul_one, mul_one]
  have hfb : ∀ x, ‖f x‖ ≤ ∑' n, ‖c n‖ := by
    intro x
    refine (norm_tsum_le_tsum_norm (hcE x)).trans (le_of_eq ?_)
    simp_rw [norm_mul, hEn, mul_one]
  have h2 := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := 1)
      (f := fun n => (⟨fun x => (starRingEnd ℂ) (c n) * (f x * (starRingEnd ℂ) (E n x)), by
        have := hEc n; fun_prop⟩ : C(ℝ, ℂ))) (by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hc.mul_right (∑' n, ‖c n‖))
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk]
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, hEn, mul_one]
    exact mul_le_mul_of_nonneg_left (hfb _) (norm_nonneg _))
  simp only [ContinuousMap.coe_mk] at h2
  have e4 : ∀ x, ∑' n, (starRingEnd ℂ) (c n) * (f x * (starRingEnd ℂ) (E n x)) = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    have : ∀ n, (starRingEnd ℂ) (c n) * (f x * (starRingEnd ℂ) (E n x)) = f x * (starRingEnd ℂ) (c n * E n x) := by
      intro n; rw [map_mul]; ring
    simp_rw [this]
    rw [tsum_mul_left, ← Complex.conj_tsum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e5 : ∀ n, ∫ x in (0 : ℝ)..1, (starRingEnd ℂ) (c n) * (f x * (starRingEnd ℂ) (E n x)) = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    rw [intervalIntegral.integral_const_mul, hin, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [e4, e5] at h2
  rw [intervalIntegral.integral_ofReal] at h2
  have h3 := (Complex.hasSum_ofReal).1 h2
  exact h3.tsum_eq.symm

noncomputable def bb (n : ℕ) : ℝ := ((a n : ℤ) : ℝ) ^ 2

lemma FF_eq {x y : ℝ} (hy : 0 < y) : FF (zz x y) = Real.sqrt 512 * y ^ (3 / 2 : ℝ) *
    ‖∑' n : ℕ, ((a n : ℤ) : ℂ) * Complex.exp (2 * Real.pi * I * (zz x y)) ^ n‖ ^ 2 := by
  rw [gen_val]
  set z := zz x y with hz
  have him : z.im = y := zz_im x hy
  set X0 := Real.sqrt 512 * y ^ (3 / 2 : ℝ) *
    ‖ModularForm.eta (8 * (z : ℂ)) * ModularForm.eta (16 * (z : ℂ)) * jacobiTheta (4 * (z : ℂ))‖ ^ 2 with hX
  have hX0 : 0 ≤ X0 := by positivity
  have hP : P z = X0 ^ 12 := by
    unfold P A U
    rw [af_im _ (by norm_num), af_im _ (by norm_num), af_im _ (by norm_num), him]
    unfold ModularForm.discriminant
    rw [af_coe _ (by norm_num), af_coe _ (by norm_num), af_coe _ (by norm_num)]
    push_cast
    simp only [add_zero]
    rw [hX, norm_mul, norm_mul, norm_pow, norm_pow]
    generalize ‖ModularForm.eta (8 * (z : ℂ))‖ = e1
    generalize ‖ModularForm.eta (16 * (z : ℂ))‖ = e2
    generalize ‖jacobiTheta (4 * (z : ℂ))‖ = e3
    have s1 : Real.sqrt 512 ^ 12 = 512 ^ 6 := by
      rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
    have s2 : (y ^ (3 / 2 : ℝ)) ^ 12 = y ^ 18 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_natCast]
      norm_num
    generalize Real.sqrt 512 = s at s1
    generalize y ^ (3 / 2 : ℝ) = t at s2
    have : (s * t * (e1 * e2 * e3) ^ 2) ^ 12 = s ^ 12 * t ^ 12 * (e1 * e2 * e3) ^ 24 := by ring
    rw [this, s1, s2]
    ring
  unfold FF
  rw [hP]
  have := Real.pow_rpow_inv_natCast hX0 (n := 12) (by norm_num)
  push_cast at this
  rw [one_div]
  exact this

lemma bb_summable (σ : ℝ) (hσ : 0 < σ) : Summable fun k : ℕ => bb k * Real.exp (-(k * σ)) := by
  set r := Real.exp (-(σ / 4)) with hr
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith
  obtain ⟨B, hB0, hB⟩ := a_bd r0 r1
  have hg : Summable fun k : ℕ => B ^ 2 * (r ^ 2) ^ k :=
    (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (fun k => ?_) hg
  unfold bb
  have h1 : ((a k : ℤ) : ℝ) ^ 2 ≤ (B / r ^ k) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB k) 2
  have h2 : Real.exp (-(k * σ)) = (r ^ k) ^ 4 := by
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [h2]
  have hrk : 0 < r ^ k := by positivity
  calc ((a k : ℤ) : ℝ) ^ 2 * (r ^ k) ^ 4 ≤ (B / r ^ k) ^ 2 * (r ^ k) ^ 4 := by gcongr
    _ = B ^ 2 * (r ^ k) ^ 2 := by field_simp
    _ = B ^ 2 * (r ^ 2) ^ k := by rw [← pow_mul r k 2, ← pow_mul r 2 k, mul_comm k 2]

lemma int_FF {y : ℝ} (hy : 0 < y) : ∫ x in (0 : ℝ)..1, FF (zz x y) =
    Real.sqrt 512 * y ^ (3 / 2 : ℝ) * ∑' k : ℕ, bb k * Real.exp (-(k * (4 * Real.pi * y))) := by
  set ρ := Real.exp (-(2 * Real.pi * y)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ‖(ρ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0, hρ, Real.exp_lt_one_iff]
    have := Real.pi_pos
    have : 0 < 2 * Real.pi * y := by positivity
    linarith
  have hs := (gen_lim hρ1).2.1
  have hpv := parseval (fun n => ((a n : ℤ) : ℂ) * (ρ : ℂ) ^ n) hs
  simp_rw [FF_eq hy]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have e1 : ∀ x : ℝ, ∑' n : ℕ, ((a n : ℤ) : ℂ) * Complex.exp (2 * Real.pi * I * (zz x y)) ^ n =
      ∑' n : ℕ, ((a n : ℤ) : ℂ) * (ρ : ℂ) ^ n * Complex.exp (2 * Real.pi * I * x) ^ n := by
    intro x
    congr 1; ext n
    rw [mul_assoc ((a n : ℤ) : ℂ), ← mul_pow]
    congr 2
    rw [hρ, Complex.ofReal_exp, ← Complex.exp_add, zz_coe x hy]
    congr 1
    push_cast
    linear_combination (2 * Real.pi * y : ℂ) * Complex.I_sq
  simp_rw [e1]
  rw [hpv]
  congr 1; ext n
  rw [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0, mul_pow, sq_abs]
  unfold bb
  congr 1
  rw [hρ, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast; ring

lemma final : ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, bb k) / (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 c) := by
  obtain ⟨M₀, hD⟩ := FF_dat
  obtain ⟨Λ, hΛ, hlim⟩ := equi hD FF_pos
  have hpi := Real.pi_pos
  have h4 : 0 < 4 * Real.pi := by positivity
  have hsq : 0 < Real.sqrt 512 := Real.sqrt_pos.2 (by norm_num)
  set K := (4 * Real.pi) ^ (3 / 2 : ℝ) / Real.sqrt 512 with hK
  have hK0 : 0 < K := div_pos (Real.rpow_pos_of_pos h4 _) hsq
  have hlin : Tendsto (fun σ : ℝ => σ / (4 * Real.pi)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun σ : ℝ => σ / (4 * Real.pi)) (𝓝 0) (𝓝 (0 / (4 * Real.pi))) := tendsto_id.div_const _
      rw [zero_div] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε (hε : 0 < ε)
      exact div_pos hε h4
  have hC : Tendsto (fun σ : ℝ => σ ^ (3 / 2 : ℝ) * ∑' k : ℕ, bb k * Real.exp (-(k * σ))) (𝓝[>] 0) (𝓝 (K * Λ)) := by
    refine Tendsto.congr' ?_ ((hlim.comp hlin).const_mul K)
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with σ (hσ : 0 < σ)
    simp only [Function.comp]
    rw [int_FF (div_pos hσ h4), mul_div_cancel₀ _ h4.ne', Real.div_rpow hσ.le h4.le, hK]
    have : (4 * Real.pi) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h4 _).ne'
    generalize (∑' k : ℕ, bb k * Real.exp (-(k * σ))) = S
    field_simp
  have hkar := karamata (b := bb) (fun k => sq_nonneg _) bb_summable hC
  refine ⟨_, ?_, hkar⟩
  have hG : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  positivity

end Tun

theorem OMA.solution : type_of% @OMA.S_oeis_a034950.main := by
  obtain ⟨c, hc, h⟩ := Tun.final
  exact ⟨c, hc, h⟩
