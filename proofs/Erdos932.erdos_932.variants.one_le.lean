import FormalConjectures.ErdosProblems.«932»
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

namespace OMA.S

open Asymptotics Filter Finset
open scoped Topology

private abbrev p (n : ℕ) := n.nth Nat.Prime
private abbrev g (r : ℕ) := p (r + 1) - p r
private def exc (r : ℕ) := ∃ m, p r < m ∧ m < p (r + 1) ∧ m.maxPrimeFac < g r
private lemma pm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma lg (N B : ℕ) : (B : ℝ) * (((range N).filter (B ≤ g ·)).card : ℝ) ≤ p N := calc
  _ = ∑ _ ∈ (range N).filter (B ≤ g ·), (B : ℝ) := by simp [mul_comm]
  _ ≤ ∑ r ∈ (range N).filter (B ≤ g ·), (g r : ℝ) := sum_le_sum fun _ h => Nat.cast_le.2 (mem_filter.1 h).2
  _ ≤ ∑ r ∈ range N, (g r : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  _ = (p N : ℝ) - p 0 := by simp_rw [Nat.cast_sub (pm.monotone (Nat.le_succ _))]; exact sum_range_sub (fun i => (p i : ℝ)) N
  _ ≤ p N := sub_le_self _ (Nat.cast_nonneg _)

private lemma ec (N B : ℕ) : open scoped Classical in
    ((range N).filter exc).card ≤ ((range N).filter (B ≤ g ·)).card + (Nat.smoothNumbersUpTo (p N) B).card := by
  classical
  let E := (range N).filter exc; let S := E.filter (¬ B ≤ g ·)
  have hL : (E.filter (B ≤ g ·)).card ≤ ((range N).filter (B ≤ g ·)).card :=
    card_le_card fun r hr => by simp_all [E]
  let m r := if h : exc r then h.choose else 0
  have hd {r} (hr : r ∈ S) : r < N ∧ g r < B ∧ p r < m r ∧ m r < p (r + 1) ∧ (m r).maxPrimeFac < g r := by
    simp only [S, E, mem_filter, mem_range, not_le] at hr
    exact ⟨hr.1.1, hr.2, by simpa [m, hr.1.2] using hr.1.2.choose_spec⟩
  have hS : S.card ≤ (Nat.smoothNumbersUpTo (p N) B).card := card_le_card_of_injOn m
    (fun r hr => by
      obtain ⟨_, _, _, hu, _⟩ := hd hr
      exact Nat.mem_smoothNumbersUpTo.2 ⟨hu.le.trans (pm.monotone (by omega)),
        Nat.mem_smoothNumbers'.2 fun q hq hdvd => lt_of_le_of_lt (Nat.le_maxPrimeFac (by omega) hq hdvd) (by omega)⟩)
    (fun r hr s hs heq => by
      obtain ⟨_, _, _, _, _⟩ := hd hr; obtain ⟨_, _, _, _, _⟩ := hd hs
      rcases lt_trichotomy r s with h | h | h
      · have := pm.monotone (show r + 1 ≤ s by omega); omega
      · exact h
      · have := pm.monotone (show s + 1 ≤ r by omega); omega)
  calc E.card = (E.filter (B ≤ g ·) ∪ S).card := by
        congr 1; ext r; by_cases h : B ≤ g r
        · simp [S, h]
        · simp [S, h, Nat.lt_of_not_ge h]
    _ ≤ _ := (card_union_le ..).trans (add_le_add hL hS)

private abbrev cut (C : ℝ) (N : ℕ) := ⌈C * Real.log ((N : ℝ) + 1)⌉₊
private lemma t1 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
private lemma tl : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1)) atTop atTop :=
  Real.tendsto_log_atTop.comp t1
private lemma lb (c : ℝ) (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hc, eventually_ge_atTop 0] with x hx hx0
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hx0] at hx
  exact (le_abs_self _).trans hx

private lemma pb : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 16 * n * Real.log ((n : ℝ) + 1) := by
  let X (n : ℕ) : ℝ := n + 1; let Y n := 8 * X n * Real.log (X n)
  have hY : Tendsto Y atTop atTop := tendsto_atTop_mono' atTop (by
    filter_upwards [tl.eventually_ge_atTop 1] with n h
    nlinarith [mul_nonneg (show 0 ≤ X n by positivity) (sub_nonneg.2 h)]) t1
  filter_upwards [hY.eventually_ge_atTop 4,
    (tendsto_atTop_add_const_right _ 2 hY).eventually (lb (1 / 16) (by norm_num)),
    t1.eventually (lb (1 / 8) (by norm_num)), eventually_ge_atTop 1] with n hy hylog hxlog hn
  have hx : 0 < X n := by positivity
  have hsq : Y n ≤ X n ^ 2 := by nlinarith [mul_nonneg hx.le (sub_nonneg.2 hxlog)]
  have hlogY : Real.log (Y n) ≤ 2 * Real.log (X n) := by
    simpa [Real.log_pow] using Real.log_le_log (by linarith) hsq
  have hnum : Y n / 4 ≤ (Y n - 1) * Real.log 2 - Real.log (Y n + 2) := by
    have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (by linarith : 0 ≤ Y n - 1)
    linarith
  have hcnt : n + 1 ≤ Nat.primeCounting ⌊Y n⌋₊ := by
    have hcount : X n ≤ Nat.primeCounting ⌊Y n⌋₊ := le_trans ((le_div_iff₀ (Real.log_pos (by linarith))).2
      ((mul_le_mul_of_nonneg_left hlogY hx.le).trans (by dsimp [Y]; linarith))) (Chebyshev.pi_ge' (by linarith))
    dsimp [X] at hcount; exact_mod_cast hcount
  have hnth : p n ≤ ⌊Y n⌋₊ := Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime) (Nat.lt_of_succ_le hcnt))
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (p n : ℝ) ≤ ⌊Y n⌋₊ := by exact_mod_cast hnth
    _ ≤ Y n := Nat.floor_le (by linarith)
    _ ≤ 16 * n * Real.log ((n : ℝ) + 1) := by
      nlinarith [Real.log_nonneg (show 1 ≤ X n by dsimp [X]; linarith)]

private lemma sp (e : ℝ) (he : 0 < e) : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ e * n := by
  have hX : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hX
  filter_upwards [hX.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)),
    hl.eventually_ge_atTop ((Real.log 4 + 1) / e), hl.eventually_ge_atTop 1] with n hn h₁ h₂
  rw [Nat.floor_natCast] at hn
  dsimp at h₁ h₂
  refine hn.trans ((div_le_iff₀ (by linarith)).2 ?_)
  have := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).1 h₁) (Nat.cast_nonneg n)
  linarith

private lemma sb (C : ℝ) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ((Nat.smoothNumbersUpTo (p N) (cut C N)).card : ℝ) ≤ ((N : ℝ) + 1) ^ (7 / 8 : ℝ) := by
  let δ := (4 * (C + 1) * Real.log 2)⁻¹
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < δ := by positivity
  have hcut : Tendsto (cut C) atTop atTop := tendsto_nat_ceil_atTop.comp ((tendsto_const_mul_atTop_of_pos hC).2 tl)
  filter_upwards [pb, hcut.eventually (sp δ hδ), tl.eventually_ge_atTop 1,
    t1.eventually ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound (show (0 : ℝ) < 1 / 16 by norm_num))] with N hp hs hL hlg
  let x := (N : ℝ) + 1; have hx : 0 < x := by positivity
  have hK : (cut C N : ℝ) ≤ (C + 1) * Real.log x := by
    have := Nat.ceil_lt_add_one (mul_nonneg hC.le (by linarith : 0 ≤ Real.log x)); linarith
  have hpc : (Nat.primeCounting' (cut C N) : ℝ) * Real.log 2 ≤ (1 / 4 : ℝ) * Real.log x := by
    have h1 := (Nat.cast_le.2 (Nat.monotone_primeCounting' (Nat.le_succ (cut C N)))).trans
      (hs.trans (mul_le_mul_of_nonneg_left hK hδ.le))
    have := mul_le_mul_of_nonneg_right h1 hl2.le
    have hC1 : C + 1 ≠ 0 := by linarith
    calc _ ≤ _ := this
      _ = _ := by dsimp [δ]; field_simp [hC1, hl2.ne']
  have hpow : (2 : ℝ) ^ (cut C N).primesBelow.card ≤ x ^ (1 / 4 : ℝ) := by
    rw [Nat.primesBelow_card_eq_primeCounting', ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hx]
    exact Real.exp_le_exp.2 (by linarith)
  have hlogx : 16 * Real.log x ≤ x ^ (1 / 4 : ℝ) := by
    change ‖Real.log x‖ ≤ (1 / 16 : ℝ) * ‖x ^ (1 / 4 : ℝ)‖ at hlg
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hlg
    linarith
  have hroot : ((p N).sqrt : ℝ) ≤ x ^ (5 / 8 : ℝ) := by
    have hP : (p N : ℝ) ≤ x ^ (5 / 4 : ℝ) := calc
      _ ≤ 16 * x * Real.log x := hp.trans (by nlinarith)
      _ ≤ x * x ^ (1 / 4 : ℝ) := by nlinarith
      _ = _ := by rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hx, Real.rpow_one]
    refine Real.nat_sqrt_le_real_sqrt.trans ((Real.sqrt_le_sqrt hP).trans_eq ?_)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; norm_num
  calc _ ≤ (2 : ℝ) ^ (cut C N).primesBelow.card * ((p N).sqrt : ℝ) := by exact_mod_cast Nat.smoothNumbersUpTo_card_le (p N) (cut C N)
    _ ≤ x ^ (1 / 4 : ℝ) * x ^ (5 / 8 : ℝ) := mul_le_mul hpow hroot (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; norm_num [x]

private lemma spl (e : ℝ) (he : 0 < e) : ∀ᶠ N : ℕ in atTop, ((N : ℝ) + 1) ^ (7 / 8 : ℝ) ≤ (e / 4) * N := by
  filter_upwards [t1.eventually ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).eventually (gt_mem_nhds (show (0 : ℝ) < e / 8 by positivity))),
    eventually_ge_atTop 1] with N hN hn
  let x := (N : ℝ) + 1; have hx : 0 < x := by positivity
  have hnR : (1 : ℝ) ≤ N := by exact_mod_cast hn
  calc x ^ (7 / 8 : ℝ) = x * x ^ (-(1 / 8 : ℝ)) := by rw [show (7 / 8 : ℝ) = 1 + -(1 / 8) by norm_num, Real.rpow_add hx, Real.rpow_one]
    _ ≤ x * (e / 8) := mul_le_mul_of_nonneg_left hN.le hx.le
    _ ≤ _ := by dsimp [x]; nlinarith

end OMA.S

theorem OMA.solution : type_of% @Erdos932.erdos_932.variants.one_le := by
  classical
  open Filter Finset OMA.S in
  have heq : { r : ℕ | 1 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
      (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card } = {r | exc r} := by
    ext r
    change 0 < ((Finset.Ioo (p r) (p (r + 1))).filter (fun m => m.maxPrimeFac < g r)).card ↔ exc r
    rw [Finset.card_pos]; simp [Finset.Nonempty, exc, and_assoc]
  rw [heq, Set.HasDensity, Metric.tendsto_nhds]
  intro e he
  let C := 64 / e; have hC : 0 < C := by positivity
  filter_upwards [pb, sb C hC, spl e he, tl.eventually_ge_atTop 1, eventually_ge_atTop 1] with N hp hs hg hlog hN
  let B := cut C N; let L := (range N).filter (B ≤ g ·)
  have hLp : C * (L.card : ℝ) ≤ 16 * N := (mul_le_mul_iff_of_pos_right (by linarith : 0 < Real.log ((N : ℝ) + 1))).1 (by
    have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (C * Real.log ((N : ℝ) + 1))) (Nat.cast_nonneg L.card)
    have h2 := (lg N B).trans hp; linarith)
  have hLc : (L.card : ℝ) ≤ (e / 4) * N := (mul_le_mul_iff_of_pos_left hC).1 (by
    have : (e / 4) * C = 16 := by dsimp [C]; field_simp; norm_num
    nlinarith)
  have hnum : (({r | exc r} ∩ Set.univ) ∩ Set.Iio N).ncard = ((range N).filter exc).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext r; simp [and_comm]
  have hden : (Set.univ ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter, show Set.Iio N = ((range N : Finset ℕ) : Set ℕ) by ext; simp]; simp
  have hcount' : (((range N).filter exc).card : ℝ) ≤ (e / 2) * N :=
    (Nat.cast_le.2 (ec N B)).trans (by push_cast; linarith [hLc, hs.trans hg])
  rw [Real.dist_eq, sub_zero, Set.partialDensity, hnum, hden, abs_of_nonneg (by positivity)]
  have hNZ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact (div_lt_iff₀ hNZ).2 (hcount'.trans_lt (mul_lt_mul_of_pos_right (by linarith) hNZ))
