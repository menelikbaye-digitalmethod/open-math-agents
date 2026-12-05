import OMAStatements.S_mo_134579
import Mathlib
open OMA.S_mo_134579 Filter Topology
noncomputable section
private def k (n : ℕ) : ℝ := n + 1
private def a (x : ℝ) := 3 + Real.sin x
private def b (n : ℕ) (x : ℝ) := a x - Real.sin (k n * x) / k n
private lemma hk (n : ℕ) : 1 ≤ k n := by unfold k; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
private lemma ha : regular a := by
  refine ⟨by unfold a; fun_prop, fun x => ?_⟩
  unfold a
  constructor <;> linarith [Real.neg_one_le_sin x, Real.sin_le_one x]
private lemma err (n : ℕ) (x : ℝ) : |b n x - a x| ≤ 1 / k n := by
  have h : 0 < k n := by linarith [hk n]
  simp only [b, sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos h]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) h.le
private lemma hb (n : ℕ) : regular (b n) := by
  refine ⟨by unfold b a; fun_prop, fun x => ?_⟩
  have h := abs_le.mp (err n x)
  have hh : 1 / k n ≤ 1 := (div_le_one (by linarith [hk n])).2 (hk n)
  unfold a at h
  constructor <;> linarith [Real.neg_one_le_sin x, Real.sin_le_one x]
private lemma da : HasDerivAt a 1 0 := by
  unfold a
  simpa only [Real.cos_zero] using (Real.hasDerivAt_sin (0:ℝ)).const_add (3:ℝ)
private lemma db (n : ℕ) : deriv (b n) 0 = 0 := by
  have hn : k n ≠ 0 := by linarith [hk n]
  have h := da.sub (((Real.hasDerivAt_sin (k n * 0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul (k n))).div_const (k n))
  change deriv (a - fun x => Real.sin (k n * x) / k n) 0 = 0
  simpa [hn] using h.deriv

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134579.main) := by
  intro H
  have hu : TendstoUniformly (fun n x => (b n x)^2) (fun x => (a x)^2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε he
    obtain ⟨N, hN⟩ := exists_nat_gt (10 / ε)
    filter_upwards [eventually_ge_atTop N] with n hn x
    have hkn : 0 < k n := by linarith [hk n]
    have hlarge : 10 / ε < k n := by
      have hle : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      apply hN.trans_le
      unfold k
      linarith
    have he' : 10 / k n < ε := (div_lt_iff₀ hkn).2 (by linarith [(div_lt_iff₀ he).1 hlarge, mul_comm ε (k n)])
    rw [Real.dist_eq, abs_sub_comm]
    calc
      |b n x ^ 2 - a x ^ 2| = |b n x - a x| * |b n x + a x| := by rw [← abs_mul]; congr 1; ring
      _ ≤ (1 / k n) * 10 := by
        apply mul_le_mul (err n x) _ (abs_nonneg _) (by positivity)
        rw [abs_le]; constructor <;> linarith [(hb n).2 x, ha.2 x]
      _ = 10 / k n := by ring
      _ < ε := he'
  obtain ⟨U,V,hR,hlim⟩ := H a b (fun _ _ => 0) (fun _ t => t) ha hb hu (by
    intro n
    have hi : ContDiff ℝ 2 (fun t : ℝ => t) := contDiff_id
    simp [ray, db, contDiff_const, hi, deriv_id'', deriv_const])
  have hU : U = fun _ => 0 := funext fun t => tendsto_nhds_unique (hlim t).1 tendsto_const_nhds
  have hV : V = fun t => t := funext fun t => tendsto_nhds_unique (hlim t).2 tendsto_const_nhds
  subst U; subst V
  have h := hR.2.2.2.2.2.2.1 0
  norm_num [deriv_const, deriv_id'', da.deriv, a] at h
