import FormalConjectures.ErdosProblems.«252»
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Real.Irrational

/-!
Streamlined version of the dilation-grid proof of Erdős Problem 252
(adapted from github.com/tokengr1nder/Erdos252, GPL-3.0).
This derivative work is distributed under the GNU General Public License, version 3 or later.
-/

namespace Erdos252Short

open Filter
open scoped Nat BigOperators Topology ArithmeticFunction.sigma

noncomputable section

private lemma summable_sigma (k : ℕ) : Summable (fun n : ℕ => (σ k n : ℝ) / (n ! : ℝ)) := by
  refine .of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ (k + 1)))
  gcongr
  exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ k n).trans
    ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le (k + 1)).trans_eq (pow_right_comm 2 n (k + 1)))

private lemma sigma_le_sqrt (k n : ℕ) (hn : 0 < n) : (σ k n : ℝ) ≤ 2 * (n : ℝ) ^ k * √(n : ℝ) := by
  let S := Finset.Icc 1 (Nat.sqrt n)
  have hcov : n.divisors ⊆ S ∪ S.image (n / ·) := fun d hd => by
    have hdvd := Nat.dvd_of_mem_divisors hd
    rcases Nat.le_sqrt_of_eq_mul (Nat.mul_div_cancel' hdvd).symm with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n / d,
        Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd), h⟩,
        Nat.div_div_self hdvd hn.ne'⟩)
  have hdiv : n.divisors.card ≤ 2 * Nat.sqrt n :=
    (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (by simpa [S, two_mul] using Finset.card_image_le (s := S) (f := (n / ·))))
  have hnat : σ k n ≤ n.divisors.card * n ^ k := by
    simpa only [ArithmeticFunction.sigma_apply, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using
      Finset.sum_le_sum (s := n.divisors) fun d hd => Nat.pow_le_pow_left (Nat.divisor_le hd) k
  have hcard : (n.divisors.card : ℝ) ≤ 2 * √(n : ℝ) :=
    (by exact_mod_cast hdiv : (n.divisors.card : ℝ) ≤ 2 * Nat.sqrt n).trans
      (by linarith [Real.nat_sqrt_le_real_sqrt (a := n)])
  calc (σ k n : ℝ) ≤ n.divisors.card * (n : ℝ) ^ k := by exact_mod_cast hnat
    _ ≤ 2 * (n : ℝ) ^ k * √(n : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right hcard (pow_nonneg (Nat.cast_nonneg n) k)]

private def descRecip (h : ℕ) (x : ℝ) : ℝ := 1 / ∏ j ∈ Finset.range h, (x - (j : ℝ))
private def stirlingPoly (j L : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range L, (Nat.stirlingSecond i j : ℝ) / x ^ (i + 1)
private def stirlingErr (j L : ℕ) (x : ℝ) : ℝ := descRecip (j + 1) x - stirlingPoly j L x

private lemma stirlingErr_bounds (H L : ℕ) (x : ℝ) (hx : (H : ℝ) ≤ x) (j : ℕ) (hH : j + 1 ≤ H) :
    0 ≤ stirlingErr j L x ∧ stirlingErr j L x ≤ (H : ℝ) ^ L / x ^ (L + 1) := by
  have hxpos : 0 < x := lt_of_lt_of_le (by exact_mod_cast (show 0 < H by omega)) hx
  have hdesc : ∀ h, 1 ≤ h → h ≤ H → 0 < descRecip h x ∧ descRecip h x ≤ 1 / x := by
    intro h hh; induction h, hh using Nat.le_induction with
    | base => intro _; simp only [descRecip, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, sub_zero]
              exact ⟨one_div_pos.mpr hxpos, le_rfl⟩
    | succ h hh ih =>
      intro hH'
      have hdiff : (1 : ℝ) ≤ x - h := by linarith [(by exact_mod_cast hH' : (h : ℝ) + 1 ≤ H)]
      have hb := ih (by omega)
      have hstep : descRecip (h + 1) x = descRecip h x / (x - (h : ℝ)) := by
        simp only [descRecip, Finset.prod_range_succ, div_div]
      rw [hstep]; exact ⟨div_pos hb.1 (by linarith), (div_le_self hb.1.le hdiff).trans hb.2⟩
  induction L generalizing j with
  | zero =>
    have h := hdesc (j + 1) j.succ_pos hH
    simpa [stirlingErr, stirlingPoly] using And.intro h.1.le h.2
  | succ L ih =>
    obtain _ | j := j
    · simp [stirlingErr, descRecip, stirlingPoly, Finset.sum_range_succ', Nat.stirlingSecond]; positivity
    have hjR : (j : ℝ) + 2 ≤ H := by exact_mod_cast hH
    have hprev := ih j (by omega); have hcurr := ih (j + 1) hH
    have hpoly : stirlingPoly (j + 1) (L + 1) x =
        (stirlingPoly j L x + ((j : ℝ) + 1) * stirlingPoly (j + 1) L x) / x := by
      simp only [stirlingPoly, Finset.sum_range_succ', Nat.stirlingSecond_zero_succ, Nat.cast_zero,
        zero_div, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by push_cast [Nat.stirlingSecond_succ_succ]; ring
    have herr : stirlingErr (j + 1) (L + 1) x =
        (stirlingErr j L x + ((j : ℝ) + 1) * stirlingErr (j + 1) L x) / x := by
      have hds : descRecip (j + 2) x = descRecip (j + 1) x / (x - ((j : ℝ) + 1)) := by
        simp only [descRecip, Finset.prod_range_succ, div_div, Nat.cast_succ]
      simp only [stirlingErr, hpoly, hds]
      have : x - ((j : ℝ) + 1) ≠ 0 := by linarith
      field_simp [hxpos.ne', this]; ring
    rw [herr]
    refine ⟨div_nonneg (add_nonneg hprev.1 (mul_nonneg (by positivity) hcurr.1)) hxpos.le, ?_⟩
    rw [div_le_iff₀ hxpos, show (H : ℝ) ^ (L + 1) / x ^ (L + 1 + 1) * x = H * (H ^ L / x ^ (L + 1))
      by field_simp; ring]
    nlinarith [hprev.2, mul_le_mul_of_nonneg_left hcurr.2 (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1),
      mul_le_mul_of_nonneg_right hjR (by positivity : 0 ≤ (H : ℝ) ^ L / x ^ (L + 1))]

private def scaledTail (k n : ℕ) : ℝ :=
  ((n - 1).factorial : ℝ) * (Erdos252.erdos_252_sum k - ∑ m ∈ Finset.range n, (σ k m : ℝ) / (m ! : ℝ))

private def tailMain (k n : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1),
  (σ k (n + (j + 1)) : ℝ) * stirlingPoly j (k + 1) ((n + (j + 1) : ℕ) : ℝ)

private def tailErr (k n : ℕ) : ℝ := scaledTail k (n + 1) - tailMain k n

private lemma eventually_scaledTail_int (k : ℕ) (hx : ¬ Irrational (Erdos252.erdos_252_sum k)) :
    ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, scaledTail k n = z := by
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hx
  filter_upwards [eventually_ge_atTop (r.den + 1)] with n hn
  obtain ⟨c, hc⟩ := Nat.dvd_factorial r.pos (by omega : r.den ≤ n - 1)
  have hpre : ∃ zp : ℤ, ((n - 1).factorial : ℝ) * (∑ m ∈ Finset.range n, (σ k m : ℝ) / (m ! : ℝ)) = zp := by
    refine ⟨((∑ m ∈ Finset.range n, ((n - 1).factorial / m !) * σ k m : ℕ) : ℤ), ?_⟩
    push_cast [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    push_cast [Nat.factorial_dvd_factorial (Nat.le_sub_one_of_lt (Finset.mem_range.mp hm))]
    field
  obtain ⟨zp, hzp⟩ := hpre
  refine ⟨(c : ℤ) * r.num - zp, ?_⟩
  rw [scaledTail, mul_sub, hzp, hr, Rat.cast_def, hc]; push_cast; field_simp

private lemma tendsto_tailErr_mul (k : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * tailErr k n) atTop (𝓝 0) := by
  let blk (n j : ℕ) : ℝ := (σ k (n + j) : ℝ) / (n.ascFactorial (j + 1) : ℝ)
  have hblk (n : ℕ) (hn : 0 < n) : HasSum (blk n) (scaledTail k n) := by
    rw [scaledTail, Erdos252.erdos_252_sum, ← (summable_sigma k).sum_add_tsum_nat_add n, add_sub_cancel_left]
    refine (((summable_nat_add_iff n).2 (summable_sigma k)).hasSum.mul_left _).congr_fun fun j => ?_
    dsimp only [blk]
    rw [Nat.add_comm j n, mul_div_left_comm, show n + j = n + (j + 1) - 1 by omega,
      ← Nat.factorial_mul_ascFactorial' n (j + 1) hn, Nat.cast_mul, div_mul_eq_div_div,
      div_self (by positivity), mul_one_div]
  have hdc (n h : ℕ) : descRecip h ((n + h : ℕ) : ℝ) = 1 / ((n + 1).ascFactorial h : ℝ) := by
    rw [descRecip, ← Nat.add_descFactorial_eq_ascFactorial, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact congrArg (1 / ·) (Finset.prod_congr rfl fun j hj =>
      (Nat.cast_sub (by have := Finset.mem_range.mp hj; omega)).symm)
  have herr_eq (n : ℕ) : tailErr k n = (∑' r : ℕ, blk (n + 1) (r + (k + 1))) +
      ∑ j ∈ Finset.range (k + 1), (σ k (n + (j + 1)) : ℝ) * stirlingErr j (k + 1) ((n + (j + 1) : ℕ) : ℝ) := by
    unfold tailErr tailMain stirlingErr
    rw [← (hblk (n + 1) (by omega)).tsum_eq, ← (hblk (n + 1) (by omega)).summable.sum_add_tsum_nat_add (k + 1)]
    simp_rw [hdc, mul_sub, Finset.sum_sub_distrib]
    simp only [blk, Nat.add_right_comm n 1, Nat.add_assoc, mul_one_div]; ring
  have hsig {n m : ℕ} (hnm : n + 1 ≤ m) : (σ k m : ℝ) ≤ (2 / √((n : ℝ) + 1)) * (m : ℝ) ^ (k + 1) := by
    rw [div_mul_eq_mul_div]
    calc (σ k m : ℝ) ≤ 2 * (m : ℝ) ^ k * √(m : ℝ) := sigma_le_sqrt k m (by omega)
      _ = 2 * (m : ℝ) ^ (k + 1) / √(m : ℝ) := by simp only [pow_succ, mul_assoc, mul_div_assoc, Real.div_sqrt]
      _ ≤ 2 * (m : ℝ) ^ (k + 1) / √((n : ℝ) + 1) := by gcongr; exact_mod_cast hnm
  have hlim (C : ℝ) : Tendsto (fun n : ℕ => C / √((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ => √(n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_div_self, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_apply, Real.sqrt_div_self', mul_one_div, mul_zero] using
      (hsq.comp (tendsto_add_atTop_nat 1)).const_mul C
  have hf : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (k + 1),
      ((n : ℝ) + 1) * (σ k (n + (j + 1)) : ℝ) * stirlingErr j (k + 1) ((n + (j + 1) : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hterm_j (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
        Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (σ k (n + (j + 1)) : ℝ) *
          stirlingErr j (k + 1) ((n + (j + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
      squeeze_zero_norm' ((eventually_ge_atTop (k + 1)).mono fun n hn => by
        have hx : (0 : ℝ) < ((n + (j + 1) : ℕ) : ℝ) := by positivity
        have he := stirlingErr_bounds (k + 1) (k + 1) ((n + (j + 1) : ℕ) : ℝ)
          (by exact_mod_cast (show k + 1 ≤ n + (j + 1) by omega)) j (by have := Finset.mem_range.mp hj; omega)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) he.1)]
        calc ((n : ℝ) + 1) * (σ k (n + (j + 1)) : ℝ) * stirlingErr j (k + 1) ((n + (j + 1) : ℕ) : ℝ)
            ≤ ((n + (j + 1) : ℕ) : ℝ) * ((2 / √((n : ℝ) + 1)) * ((n + (j + 1) : ℕ) : ℝ) ^ (k + 1)) *
              (((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((n + (j + 1) : ℕ) : ℝ) ^ (k + 1 + 1)) :=
              mul_le_mul (mul_le_mul (by norm_cast; omega) (hsig (by omega)) (by positivity) hx.le) he.2 he.1 (by positivity)
          _ = (2 * ((k : ℝ) + 1) ^ (k + 1)) / √((n : ℝ) + 1) := by push_cast; field_simp; ring) (hlim _)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range (k + 1)) hterm_j
  have ho : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ∑' r : ℕ, blk (n + 1) (r + (k + 1))) atTop (𝓝 0) :=
    squeeze_zero'
      (Eventually.of_forall fun n : ℕ => mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1)
        (tsum_nonneg fun r => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      ((eventually_ge_atTop 1).mono fun n hn => by
        have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hterm (r : ℕ) : blk (n + 1) (r + (k + 1)) ≤
            ((2 / √((n : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) / ((n : ℝ) + 1) ^ (r + 1) := by
          dsimp only [blk]
          have hlin : n + 1 + (r + (k + 1)) ≤ (k + 1) * (n + 1 + (r + 1)) := by
            nlinarith [Nat.mul_le_mul_right (n + r + 1) (show 0 < k + 1 by omega)]
          have hasc : (n + 1 + (r + (k + 1))) ^ (k + 1) * (n + 1) ^ (r + 1) ≤
              (k + 1) ^ (k + 1) * (n + 1).ascFactorial (r + (k + 1) + 1) := by
            calc _ ≤ ((k + 1) ^ (k + 1) * (n + 1 + (r + 1)).ascFactorial (k + 1)) * (n + 1).ascFactorial (r + 1) :=
                  Nat.mul_le_mul ((Nat.pow_le_pow_left hlin _).trans ((Nat.mul_pow ..).le.trans
                    (Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial ..)))) (Nat.pow_succ_le_ascFactorial ..)
              _ = _ := by rw [mul_assoc, Nat.mul_comm ((n + 1 + (r + 1)).ascFactorial _),
                    Nat.ascFactorial_mul_ascFactorial, Nat.add_right_comm r 1 (k + 1)]
          have hpb : ((n + 1 + (r + (k + 1)) : ℕ) : ℝ) ^ (k + 1) / ((n + 1).ascFactorial (r + (k + 1) + 1) : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((n : ℝ) + 1) ^ (r + 1) := by
            rw [div_le_div_iff₀ (by exact_mod_cast Nat.ascFactorial_pos n (r + (k + 1) + 1)) (by positivity)]
            exact_mod_cast hasc
          refine (div_le_div_of_nonneg_right (hsig (n := n) (m := n + 1 + (r + (k + 1))) (by omega)) (Nat.cast_nonneg _)).trans ?_
          simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hpb (by positivity)
        have hgeo : HasSum (fun r : ℕ => ((2 / √((n : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) / ((n : ℝ) + 1) ^ (r + 1))
            (((2 / √((n : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) / (n : ℝ)) := by
          have hq : (1 : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          convert! HasSum.mul_left (((2 / √((n : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) / ((n : ℝ) + 1))
            (hasSum_geometric_of_lt_one (by positivity) hq) using 1
          · ext r; simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]; ring
          · field_simp [hnR.ne']; ring
        have hts : (∑' r : ℕ, blk (n + 1) (r + (k + 1))) ≤
            ((2 / √((n : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) / (n : ℝ) := by
          have hs := (summable_nat_add_iff (k + 1)).2 (hblk (n + 1) (by omega)).summable
          simpa only [hgeo.tsum_eq] using hs.tsum_le_tsum hterm hgeo.summable
        have hrat : ((n : ℝ) + 1) / (n : ℝ) ≤ 2 := (div_le_iff₀ hnR).mpr (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
        refine (mul_le_mul_of_nonneg_left hts (by positivity)).trans ?_
        rw [← mul_div_assoc, mul_div_right_comm, show (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) / √((n : ℝ) + 1) =
          2 * ((2 / √((n : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) by ring]
        exact mul_le_mul_of_nonneg_right hrat (by positivity)) (hlim _)
  simpa only [herr_eq, Finset.mul_sum, mul_add, mul_assoc, add_zero] using ho.add hf

/- ### 2. Divisor-phase Cesàro means and fresh-prime refinement -/

private def phase (k n : ℕ) : ℝ := (σ k n : ℝ) / (n : ℝ) ^ k
private def meanTerm (k Q A d : ℕ) : ℝ := if Nat.gcd d Q ∣ A then (Nat.gcd d Q : ℝ) / (d : ℝ) ^ (k + 1) else 0
private def progMean (k Q A : ℕ) : ℝ := ∑' d : ℕ, meanTerm k Q A d

private lemma affine_exists_residue {d Q A : ℕ} (hd : 0 < d) (hcop : Nat.Coprime Q d) :
    ∃ v < d, d ∣ Q * v + A := by
  let _ : NeZero d := ⟨hd.ne'⟩
  refine ⟨(-(A : ZMod d) * (Q : ZMod d)⁻¹).val, ZMod.val_lt _, (ZMod.natCast_eq_zero_iff _ d).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, mul_left_comm, ZMod.coe_mul_inv_eq_one Q hcop, mul_one, neg_add_cancel]

private lemma summable_meanTerm {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q) (A : ℕ) : Summable (meanTerm k Q A) := by
  refine .of_nonneg_of_le (fun d => by unfold meanTerm; split_ifs <;> positivity) (fun d => ?_)
    (by simpa only [mul_one_div] using (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k + 1)).mul_left (Q : ℝ))
  unfold meanTerm; split_ifs
  · gcongr; exact_mod_cast Nat.gcd_le_right d hQ
  · positivity

private lemma tendsto_progMean {k Q A : ℕ} (hk : 0 < k) (hQ : 0 < Q) (hA : 0 < A) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, phase k (Q * n + A)) / (N : ℝ)) atTop (𝓝 (progMean k Q A)) := by
  let dt (d n : ℕ) : ℝ := if d ∣ n then 1 / (d : ℝ) ^ k else 0
  have hdt_sum {n : ℕ} (hn : 0 < n) : HasSum (fun d => dt d n) (phase k n) := by
    have hsum : phase k n = ∑ d ∈ n.divisors, dt d n := by
      rw [phase, ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd => ?_
      dsimp only [dt]
      rw [if_pos (Nat.dvd_of_mem_divisors hd), Nat.cast_pow, Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd),
        div_pow, div_right_comm, div_self (by positivity : (n : ℝ) ^ k ≠ 0)]
    rw [hsum]; exact hasSum_sum_of_ne_finset_zero fun d hd => if_neg fun h => hd (Nat.mem_divisors.mpr ⟨h, hn.ne'⟩)
  have hdt_cnt (d N : ℕ) : (∑ n ∈ Finset.range N, dt d (Q * n + A)) / (N : ℝ) =
      (((Finset.range N).filter fun n => d ∣ Q * n + A).card : ℝ) / (N : ℝ) / (d : ℝ) ^ k := by
    simp only [dt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  have hces (d : ℕ) : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, dt d (Q * n + A)) / (N : ℝ)) atTop
      (𝓝 (meanTerm k Q A d)) := by
    simp_rw [hdt_cnt, meanTerm]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow hk.ne', zero_pow (Nat.succ_ne_zero k)]
    by_cases hc : Nat.gcd d Q ∣ A
    · have hg : 0 < Nat.gcd d Q := Nat.gcd_pos_of_pos_left Q hd
      have hgd : Nat.gcd d Q ∣ d := Nat.gcd_dvd_left d Q
      have hr : 0 < d / Nat.gcd d Q := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
      have hcop : Nat.Coprime (Q / Nat.gcd d Q) (d / Nat.gcd d Q) := (Nat.coprime_div_gcd_div_gcd hg).symm
      obtain ⟨v, -, hv⟩ := affine_exists_residue (A := A / Nat.gcd d Q) hr hcop
      have hiff (j : ℕ) : d ∣ Q * j + A ↔ j ≡ v [MOD d / Nat.gcd d Q] := by
        have hmod : d / Nat.gcd d Q ∣ Q / Nat.gcd d Q * j + A / Nat.gcd d Q ↔ j ≡ v [MOD d / Nat.gcd d Q] :=
          ⟨fun hj => Nat.ModEq.cancel_left_of_coprime hcop.symm.gcd_eq_one
              (Nat.ModEq.add_right_cancel' _ (hj.modEq_zero_nat.trans hv.modEq_zero_nat.symm)),
            fun hj => Nat.modEq_zero_iff_dvd.mp (((hj.mul_left _).add_right _).trans hv.modEq_zero_nat)⟩
        rw [← hmod, Nat.div_dvd_iff_dvd_mul hgd hg, Nat.mul_add, ← Nat.mul_assoc,
          Nat.mul_div_cancel' (Nat.gcd_dvd_right d Q), Nat.mul_div_cancel' hc]
      simp_rw [hiff, ← Nat.count_eq_card_filter_range, if_pos hc]
      have hcnt : Tendsto (fun N : ℕ => (Nat.count (· ≡ v [MOD d / Nat.gcd d Q]) N : ℝ) / (N : ℝ))
          atTop (𝓝 (1 / ((d / Nat.gcd d Q : ℕ) : ℝ))) := by
        have hε : Tendsto (fun N : ℕ => (if v % (d / Nat.gcd d Q) < N % (d / Nat.gcd d Q) then (1 : ℝ) else 0) / (N : ℝ))
            atTop (𝓝 0) := squeeze_zero (fun _ => by positivity) (fun _ => by gcongr; split_ifs <;> norm_num)
            (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        have key (N : ℕ) : (Nat.count (· ≡ v [MOD d / Nat.gcd d Q]) N : ℝ) / (N : ℝ) =
            ((N / (d / Nat.gcd d Q) : ℕ) : ℝ) / (N : ℝ) +
            (if v % (d / Nat.gcd d Q) < N % (d / Nat.gcd d Q) then (1 : ℝ) else 0) / (N : ℝ) := by
          rw [Nat.count_modEq_card N hr v]; split_ifs <;> push_cast <;> ring
        simpa only [key, add_zero, Function.comp_def, one_div_mul_eq_div, Nat.floor_div_eq_div] using
          ((tendsto_nat_floor_mul_div_atTop (a := (1 : ℝ) / ((d / Nat.gcd d Q : ℕ) : ℝ))
            (by positivity)).comp tendsto_natCast_atTop_atTop).add hε
      convert hcnt.div_const ((d : ℝ) ^ k) using 2
      rw [Nat.cast_div hgd (Nat.cast_ne_zero.mpr hg.ne'), one_div_div, div_div, pow_succ, mul_comm ((d : ℝ) ^ k)]
    · have h0 (n : ℕ) : ¬ d ∣ Q * n + A := fun h => hc
        ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d Q) n)).mpr ((Nat.gcd_dvd_left d Q).trans h))
      simp [h0, hc]
  have hbnd (N d : ℕ) : ‖(∑ n ∈ Finset.range N, dt d (Q * n + A)) / (N : ℝ)‖ ≤
      ((Q + A : ℕ) : ℝ) / (d : ℝ) ^ (k + 1) := by
    rw [hdt_cnt]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.cast_zero, div_zero, zero_div, norm_zero]; positivity
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow hk.ne', zero_pow (Nat.succ_ne_zero k)]
    have hcard : ((Finset.range N).filter fun n => d ∣ Q * n + A).card ≤ (Q * N + A) / d := by
      rw [← Nat.Ioc_filter_dvd_card_eq_div]
      refine Finset.card_le_card_of_injOn (fun n => Q * n + A) (fun n hn => ?_)
        (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hQ (Nat.add_right_cancel h))
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hn ⊢
      exact ⟨⟨by omega, Nat.add_le_add_right (Nat.mul_le_mul_left Q hn.1.le) A⟩, hn.2⟩
    have hmul : (((Finset.range N).filter fun n => d ∣ Q * n + A).card : ℝ) * d ≤ ((Q + A : ℕ) : ℝ) * N := by
      exact_mod_cast (Nat.mul_le_mul_right d hcard).trans ((Nat.div_mul_le_self _ _).trans (by nlinarith))
    rw [div_div, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_succ,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hmul (pow_nonneg (Nat.cast_nonneg d) k)]
  have hs : Summable (fun d : ℕ => ((Q + A : ℕ) : ℝ) / (d : ℝ) ^ (k + 1)) := by
    simpa only [mul_one_div] using (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k + 1)).mul_left ((Q + A : ℕ) : ℝ)
  refine (tendsto_tsum_of_dominated_convergence hs hces (Eventually.of_forall hbnd)).congr'
    (Eventually.of_forall fun N => ?_)
  rw [tsum_div_const, (hasSum_sum fun n _ => hdt_sum (by omega : 0 < Q * n + A)).tsum_eq]

private lemma isolated_shift_not_tendsto_zero {k : ℕ} (hk : 0 < k)
    {ι : Type*} [Fintype ι] (r : ι → ℕ) (c : ι → ℝ) (i₀ : ι) (Q A : ℕ)
    (hQ : 0 < Q) (hrpos : ∀ i, 0 < r i) (hunique : ∀ i, r i = r i₀ → i = i₀) (hc : c i₀ ≠ 0) :
    ¬ Tendsto (fun n : ℕ => ∑ i, c i * phase k (Q * n + A + r i)) atTop (𝓝 0) := by
  classical
  obtain ⟨L, hbound, hp⟩ := Nat.exists_infinite_primes (Q + Finset.univ.sup r + 1)
  have hrL (i : ι) : r i < L := by have := Finset.le_sup (f := r) (Finset.mem_univ i); omega
  have hcop : Q.Coprime L := (Nat.coprime_of_lt_prime hQ.ne' (by omega) hp).symm
  obtain ⟨v₀, -, hv₀⟩ := affine_exists_residue (A := A) hp.pos hcop
  obtain ⟨v₁, -, hv₁⟩ := affine_exists_residue (A := A + r i₀) hp.pos hcop
  rw [← Nat.add_assoc] at hv₁
  have hmiss (i : ι) : ¬ L ∣ Q * v₀ + A + r i := fun hi =>
    Nat.not_dvd_of_pos_of_lt (hrpos i) (hrL i) ((Nat.dvd_add_iff_right hv₀).mpr hi)
  have hhit (i : ι) : L ∣ Q * v₁ + A + r i ↔ i = i₀ :=
    ⟨fun hi => hunique i ((Nat.ModEq.add_left_cancel' _
      (hi.modEq_zero_nat.trans hv₁.modEq_zero_nat.symm)).eq_of_lt_of_lt (hrL i) (hrL i₀)),
     fun h => by rwa [h]⟩
  have hrefine {B A' : ℕ} (hBA : B ≡ A' [MOD Q]) : progMean k (Q * L) B = progMean k Q A' *
      (1 - 1 / (L : ℝ) ^ (k + 1) + if L ∣ B then 1 / (L : ℝ) ^ k else 0) := by
    have hs := summable_meanTerm hk hQ B
    have hm : Summable (fun d => if L ∣ d then meanTerm k Q B d else 0) :=
      hs.summable_of_eq_zero_or_self fun d => by by_cases h : L ∣ d <;> simp [h]
    have hmul : (∑' d : ℕ, if L ∣ d then meanTerm k Q B d else 0) = progMean k Q B / (L : ℝ) ^ (k + 1) := by
      have hsup : Function.support (fun d => if L ∣ d then meanTerm k Q B d else 0) ⊆ Set.range (L * ·) := by
        simp [Set.mem_range, dvd_def, eq_comm]
      simpa [meanTerm, hcop.symm.gcd_mul_left_cancel, mul_pow, ite_div, div_div, mul_comm, progMean,
        ← tsum_div_const] using ((mul_right_injective₀ hp.pos.ne').tsum_eq hsup).symm
    have hmt (d : ℕ) : meanTerm k (Q * L) B d = meanTerm k Q B d +
        (if L ∣ B then (L : ℝ) - 1 else -1) * (if L ∣ d then meanTerm k Q B d else 0) := by
      have hgcd : Nat.gcd d L = if L ∣ d then L else 1 := by
        by_cases h : L ∣ d
        · simp [h, Nat.gcd_eq_right h]
        · simpa [h] using (hp.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one
      have hprod : Nat.gcd d Q * L ∣ B ↔ Nat.gcd d Q ∣ B ∧ L ∣ B :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
          fun h => (hcop.gcd_left d).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [meanTerm, hcop.gcd_mul, hgcd]; split_ifs <;> simp_all; ring
    rw [← (show progMean k Q B = progMean k Q A' from
      tsum_congr fun d => by simp only [meanTerm, hBA.dvd_iff (Nat.gcd_dvd_right d Q)])]
    change (∑' d, meanTerm k (Q * L) B d) = _
    simp_rw [hmt]; rw [hs.tsum_add (hm.mul_left _), tsum_mul_left, hmul]
    change progMean k Q B + _ = _
    have hL : (L : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    split_ifs <;> simp only [pow_succ] <;> field_simp <;> ring
  intro hz
  have hmean (v : ℕ) (i : ι) : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, phase k (Q * (L * n + v) + A + r i)) / (N : ℝ)) atTop
      (𝓝 (progMean k Q (A + r i) *
        (1 - 1 / (L : ℝ) ^ (k + 1) + if L ∣ Q * v + A + r i then 1 / (L : ℝ) ^ k else 0))) := by
    have hh := tendsto_progMean hk (Nat.mul_pos hQ hp.pos) (by have := hrpos i; omega : 0 < Q * v + (A + r i))
    rw [hrefine (A' := A + r i) (by simp [Nat.ModEq])] at hh
    simpa only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using hh
  have hwc (v : ℕ) : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, ∑ i, c i * phase k (Q * (L * n + v) + A + r i)) / (N : ℝ))
      atTop (𝓝 (∑ i, c i * (progMean k Q (A + r i) *
        (1 - 1 / (L : ℝ) ^ (k + 1) + if L ∣ Q * v + A + r i then 1 / (L : ℝ) ^ k else 0)))) := by
    simpa only [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul, ← Finset.mul_sum, mul_assoc] using
      tendsto_finsetSum Finset.univ fun i _ => (hmean v i).const_mul (c i)
  have heq (v : ℕ) := tendsto_nhds_unique (hwc v)
    (by simpa only [div_eq_mul_inv, mul_comm, Function.comp_def, id_eq] using
      (hz.comp ((tendsto_add_atTop_nat v).comp (tendsto_id.const_mul_atTop' hp.pos))).cesaro)
  have h₀ := heq v₀; have h₁ := heq v₁
  simp only [hmiss, hhit, ↓reduceIte, add_zero] at h₀ h₁
  simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, h₀] at h₁
  have hdiff : c i₀ * progMean k Q (A + r i₀) * (1 / (L : ℝ) ^ k) = 0 := by simpa [mul_assoc] using h₁
  have hLR : (0 : ℝ) < L := by exact_mod_cast hp.pos
  refine (mul_ne_zero (mul_ne_zero hc (lt_of_lt_of_le one_pos ?_).ne') (by positivity)) hdiff
  simpa [progMean, meanTerm] using
    (summable_meanTerm hk hQ (A + r i₀)).le_tsum 1 fun d _ => by unfold meanTerm; split_ifs <;> positivity

/- ### 3. Dilation grid, cancellation, and irrationality for every `k > 0` -/

private def diffWeight (order : ℕ) (i : Fin (order + 1)) : ℤ :=
  (-1) ^ (order - (i : ℕ)) * Nat.choose order (i : ℕ)

private def cubeWeight (order : ℕ) {n : ℕ} (e : Fin n → Fin (order + 1)) : ℤ :=
  ∏ j : Fin n, diffWeight order (e j)

private lemma cube_core {order ell : ℕ} (hell : ell < order) {n : ℕ}
    (d c : Fin n → ℝ) (i : Fin n) (hc : c i = 0) (g : ℝ → ℝ) (p q : ℝ) :
    (∑ e : Fin n → Fin (order + 1), (cubeWeight order e : ℝ) *
      ((p + ∑ a, d a * (e a : ℕ)) ^ ell * g (q + ∑ a, c a * (e a : ℕ)))) = 0 := by
  have hmom (z δ : ℝ) : (∑ j : Fin (order + 1), (diffWeight order j : ℝ) * (z + δ * (j : ℕ)) ^ ell) = 0 := by
    have hh := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
      (P := (Polynomial.C δ * Polynomial.X + Polynomial.C z) ^ ell) (n := order)
      ((Polynomial.natDegree_pow_le_of_le ell Polynomial.natDegree_linear_le).trans_lt (by omega))) 0
    rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range] at hh; simpa [diffWeight, add_comm] using hh
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [← (Fin.insertNthEquiv (fun _ : Fin (n + 1) => Fin (order + 1)) i).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.insertNthEquiv, Equiv.coe_fn_mk, cubeWeight,
      Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Int.cast_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hm := congrArg (· * ((cubeWeight order e : ℝ) * g (q + ∑ b : Fin n, c (i.succAbove b) * (e b : ℕ))))
      (hmom (p + ∑ b : Fin n, d (i.succAbove b) * (e b : ℕ)) (d i))
    simp only [hc, zero_mul, zero_add, Finset.sum_mul, cubeWeight] at hm ⊢
    exact (Finset.sum_congr rfl fun _ _ => by ring).trans hm

theorem irrational_pos {k : ℕ} (hk : 0 < k) : Irrational (Erdos252.erdos_252_sum k) := by
  classical
  by_contra hx
  let V := Fin k → Fin (k + 2)
  let B := (k + 2) ^ k - 1
  let D := B.factorial
  let base := 1 + k * D * B
  let idx (e : V) : ℕ := ∑ j : Fin k, (e j).val * (k + 2) ^ j.val
  let widx (e : V) : ℕ := ∑ j : Fin k, (j.val + 1) * (e j).val * (k + 2) ^ j.val
  let mult (e : V) : ℕ := base + D * idx e
  let off (e : V) : ℕ := D * widx e
  let sh (e : V) (j : ℕ) : ℕ := (j + 1) * mult e - off e
  let v0 : V := fun _ => 0
  let M : ℕ := ∏ e : V, mult e ^ 2
  let wt (e : V) : ℤ := cubeWeight (k + 1) e
  let coeff (e : V) (j : ℕ) : ℝ := (wt e : ℝ) * (mult e : ℝ) ^ (k + 1) * (Nat.stirlingSecond k j : ℝ)
  have hidx_le (e : V) : idx e ≤ B := Nat.le_sub_one_of_lt (finFunctionFinEquiv e).isLt
  have hidx_inj : Function.Injective idx := fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)
  have hwidx_le (e : V) : widx e ≤ k * idx e := by
    simp only [widx, idx, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by simpa only [mul_assoc] using Nat.mul_le_mul_right ((e j).val * (k + 2) ^ j.val) j.isLt
  have hmult_pos (e : V) : 0 < mult e := Nat.add_pos_left (Nat.add_pos_left Nat.one_pos _) _
  have hM_pos : 0 < M := Finset.prod_pos fun e _ => pow_pos (hmult_pos e) 2
  have hcopD (e : V) : Nat.Coprime (mult e) D := by
    simp only [mult, base, Nat.coprime_add_mul_left_left, Nat.coprime_add_mul_right_left,
      Nat.mul_right_comm k D B, Nat.coprime_one_left_eq_true]
  have hcop_pair : Pairwise fun e f : V => Nat.Coprime (mult e) (mult f) := by
    have hlt {e f : V} (hef : idx e < idx f) : Nat.Coprime (mult e) (mult f) := by
      refine Nat.coprime_of_dvd fun l hl hle hlf => ?_
      have hlD := (hcopD e).coprime_dvd_left hle
      have hd := Nat.dvd_sub hlf hle
      simp only [mult, Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib] at hd
      have hdiff : l ∣ idx f - idx e := hlD.dvd_mul_left.mp hd
      have hlB : l ≤ B := (Nat.le_of_dvd (Nat.sub_pos_of_lt hef) hdiff).trans ((Nat.sub_le _ _).trans (hidx_le f))
      exact (hl.coprime_iff_not_dvd.mp hlD) (Nat.dvd_factorial hl.pos hlB)
    exact fun _ _ hef => (lt_or_gt_of_ne fun h => hef (hidx_inj h)).elim hlt fun h => (hlt h).symm
  have hoff_lt (e : V) : off e < base := by
    have := Nat.mul_le_mul_left D (hwidx_le e); have := Nat.mul_le_mul_left (D * k) (hidx_le e)
    dsimp only [off, base]; nlinarith
  have hsh_pos (e : V) (j : ℕ) : 0 < sh e j :=
    Nat.sub_pos_of_lt ((hoff_lt e).trans_le ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ j.succ_pos)))
  have hsh_add (e : V) (j : ℕ) : sh e j + off e = (j + 1) * mult e :=
    Nat.sub_add_cancel (Nat.lt_of_sub_pos (hsh_pos e j)).le
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ e : V, A ≡ off e [MOD mult e ^ 2] := ⟨_, fun e =>
    (Nat.chineseRemainderOfFinset off (fun e => mult e ^ 2) Finset.univ
      (fun e _ => (pow_pos (hmult_pos e) 2).ne')
      (fun _ _ _ _ hef => ((hcop_pair hef).pow_left 2).pow_right 2)).2 e (Finset.mem_univ e)⟩
  let tidx (N : ℕ) (e : V) : ℕ := (N - off e) / mult e
  let sMain (N : ℕ) : ℝ := ∑ e : V, ∑ j ∈ Finset.range (k + 1), coeff e j * phase k (N + sh e j) / ((N + sh e j : ℕ) : ℝ)
  let surv (N : ℕ) : ℝ := ∑ e : V, ∑ j ∈ Finset.range (k + 1), coeff e j * phase k (N + sh e j)
  let wTail (N : ℕ) : ℝ := ∑ e : V, (wt e : ℝ) * (σ k (mult e) : ℝ) * scaledTail k (tidx N e + 1)
  let wMain (N : ℕ) : ℝ := ∑ e : V, (wt e : ℝ) * (σ k (mult e) : ℝ) * tailMain k (tidx N e)
  let wErr (N : ℕ) : ℝ := ∑ e : V, (wt e : ℝ) * (σ k (mult e) : ℝ) * tailErr k (tidx N e)
  have hwsplit (N : ℕ) : wTail N = wMain N + wErr N := by
    simp only [wTail, wMain, wErr, tailErr, ← Finset.sum_add_distrib, ← mul_add, add_sub_cancel]
  have hP : Tendsto (fun t : ℕ => A + M * t) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) (tendsto_id.const_mul_atTop' hM_pos)
  have htidx (e : V) : Tendsto (fun t : ℕ => tidx (A + M * t) e) atTop atTop :=
    (Nat.tendsto_div_const_atTop (hmult_pos e).ne').comp ((tendsto_sub_atTop_nat (off e)).comp hP)
  have hcong (t : ℕ) (e : V) : A + M * t ≡ off e [MOD mult e ^ 2] := by
    simpa only [Nat.add_zero] using (hA e).add
      ((dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun f : V => mult f ^ 2) (Finset.mem_univ e)) t).modEq_zero_nat)
  have hfac {N : ℕ} (e : V) (hN : off e ≤ N) (hc : N ≡ off e [MOD mult e ^ 2]) (j : ℕ) :
      mult e * (tidx N e + (j + 1)) = N + sh e j := by
    have hi : mult e * tidx N e + off e = N := by
      rw [Nat.mul_comm, Nat.div_mul_cancel ((dvd_pow_self _ two_ne_zero).trans hc.symm.dvd'), Nat.sub_add_cancel hN]
    linarith [hsh_add e j]
  have hcancel {j ell : ℕ} (hj : j < k) (hell : ell ≤ k) (g : ℕ → ℝ) :
      (∑ e : V, (wt e : ℝ) * ((mult e : ℝ) ^ ell * g (sh e j))) = 0 := by
    have hmR (e : V) : (mult e : ℝ) = (base : ℝ) + ∑ i : Fin k, (D : ℝ) * ((k : ℝ) + 2) ^ i.val * (e i).val := by
      simp only [mult, idx, Finset.mul_sum, mul_comm]; push_cast
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    have hshR (e : V) : (sh e j : ℝ) = ((j : ℝ) + 1) * base + ∑ i : Fin k, ((j : ℝ) - i.val) *
        ((D : ℝ) * ((k : ℝ) + 2) ^ i.val) * (e i).val := by
      rw [show (sh e j : ℝ) = ((j : ℝ) + 1) * mult e - off e from eq_sub_of_add_eq (by exact_mod_cast hsh_add e j), hmR]
      simp only [off, widx]; push_cast; simp only [mul_add, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    simpa only [← hmR, ← hshR, Nat.floor_natCast, wt] using
      cube_core (Nat.lt_succ_of_le hell) (fun i : Fin k => (D : ℝ) * ((k : ℝ) + 2) ^ i.val)
        (fun i : Fin k => ((j : ℝ) - i.val) * ((D : ℝ) * ((k : ℝ) + 2) ^ i.val))
        ⟨j, hj⟩ (by simp) (fun z => g ⌊z⌋₊) base (((j : ℝ) + 1) * base)
  have hwMain_eq (N : ℕ) (hN : base ≤ N) (hc : ∀ e : V, N ≡ off e [MOD mult e ^ 2]) : wMain N = sMain N := by
    have hexp : wMain N = ∑ e : V, (wt e : ℝ) * ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
        (Nat.stirlingSecond i j : ℝ) * (mult e : ℝ) ^ (i + 1) * (σ k (N + sh e j) : ℝ) / ((N + sh e j : ℕ) : ℝ) ^ (i + 1) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [mul_assoc]; congr 1
      simp only [tailMain, stirlingPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i _ => ?_
      have hcop : Nat.Coprime (mult e) (tidx N e + (j + 1)) := by
        rw [Nat.coprime_add_iff_right (Nat.dvd_div_of_mul_dvd (by simpa only [pow_two] using (hc e).symm.dvd'))]
        exact (hcopD e).coprime_dvd_right (Nat.dvd_factorial j.succ_pos
          ((by have := Finset.mem_range.mp hj; omega : j + 1 ≤ k + 1).trans
            (Nat.le_sub_one_of_lt (le_self_pow (by omega : 1 ≤ k + 2) (by omega : k ≠ 0)))))
      have hres : (σ k (mult e) : ℝ) * ((σ k (tidx N e + (j + 1)) : ℝ) / ((tidx N e + (j + 1) : ℕ) : ℝ) ^ (i + 1)) =
          (mult e : ℝ) ^ (i + 1) * (σ k (N + sh e j) : ℝ) / ((N + sh e j : ℕ) : ℝ) ^ (i + 1) := by
        have hp : (mult e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hmult_pos e).ne'
        rw [← hfac e ((hoff_lt e).le.trans hN) (hc e) j,
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
        push_cast; rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero (i + 1) hp), mul_div_assoc]
      have hres' := congrArg ((Nat.stirlingSecond i j : ℝ) * ·) hres
      linarith [show (σ k (mult e) : ℝ) * ((σ k (tidx N e + (j + 1)) : ℝ) *
          ((Nat.stirlingSecond i j : ℝ) / ((tidx N e + (j + 1) : ℕ) : ℝ) ^ (i + 1))) =
          (Nat.stirlingSecond i j : ℝ) * ((σ k (mult e) : ℝ) * ((σ k (tidx N e + (j + 1)) : ℝ) /
          ((tidx N e + (j + 1) : ℕ) : ℝ) ^ (i + 1))) by ring,
        show (Nat.stirlingSecond i j : ℝ) * ((mult e : ℝ) ^ (i + 1) * (σ k (N + sh e j) : ℝ) /
          ((N + sh e j : ℕ) : ℝ) ^ (i + 1)) = (Nat.stirlingSecond i j : ℝ) * (mult e : ℝ) ^ (i + 1) *
          (σ k (N + sh e j) : ℝ) / ((N + sh e j : ℕ) : ℝ) ^ (i + 1) by ring]
    rw [hexp]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k (by simp)]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [coeff, phase]; rw [pow_succ]; ring
    · intro i hi hne; refine Finset.sum_eq_zero fun j hj => ?_
      have hik := Finset.mem_range.mp hi; have hjk := Finset.mem_range.mp hj
      by_cases hlt : j < k
      · have hc := congrArg ((Nat.stirlingSecond i j : ℝ) * ·)
          (hcancel hlt (by omega : i + 1 ≤ k) fun s => (σ k (N + s) : ℝ) / ((N + s : ℕ) : ℝ) ^ (i + 1))
        rw [mul_zero, Finset.mul_sum] at hc
        rw [← hc]; exact Finset.sum_congr rfl fun e _ => by ring
      · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : i < j)]
  have hphase_div : Tendsto (fun n : ℕ => phase k n / (n : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ => √(n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_div_self, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ => by unfold phase; positivity) ?_
      (by simpa only [mul_zero] using hsq.const_mul (2 : ℝ))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : (σ k n : ℝ) / (n : ℝ) ^ k ≤ 2 * √(n : ℝ) := (div_le_iff₀ (by positivity)).mpr
      (by simpa only [mul_assoc, mul_comm, mul_left_comm] using sigma_le_sqrt k n (by omega))
    simpa only [phase, mul_div_assoc] using div_le_div_of_nonneg_right hs (Nat.cast_nonneg n)
  have hterm0 (e : V) (h : ℕ) : Tendsto (fun N : ℕ => coeff e h * phase k (N + sh e h) / ((N + sh e h : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc, Function.comp_apply] using
      (hphase_div.comp (tendsto_add_atTop_nat (sh e h))).const_mul (coeff e h)
  have hsMain0 : Tendsto sMain atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun e _ => tendsto_finsetSum (Finset.range (k + 1)) fun h _ => hterm0 e h
  have hterr0 : Tendsto (tailErr k) atTop (𝓝 0) := by
    simpa only [mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero (R := ℝ) _)] using
      (tendsto_tailErr_mul k).div_atTop (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  have heq : ∀ᶠ t : ℕ in atTop, wMain (A + M * t) = sMain (A + M * t) :=
    (hP.eventually (eventually_ge_atTop base)).mono fun t ht => hwMain_eq _ ht (hcong t)
  have hwTail0 : Tendsto (fun t => wTail (A + M * t)) atTop (𝓝 0) := by
    have hE : Tendsto (fun t => wErr (A + M * t)) atTop (𝓝 0) := by
      simpa only [wErr, Function.comp_apply, mul_zero, Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ fun e _ => (hterr0.comp (htidx e)).const_mul ((wt e : ℝ) * (σ k (mult e) : ℝ))
    simpa only [← hwsplit, add_zero] using ((hsMain0.comp hP).congr' (EventuallyEq.symm heq)).add hE
  have hwTail_int : ∀ᶠ t : ℕ in atTop, ∃ z : ℤ, wTail (A + M * t) = z := by
    have hint := eventually_all.mpr fun e : V =>
      ((tendsto_add_atTop_nat 1).comp (htidx e)).eventually (eventually_scaledTail_int k hx)
    filter_upwards [hint] with t ht
    choose z hz using ht; simp only [Function.comp_apply] at hz
    exact ⟨∑ e : V, wt e * (σ k (mult e) : ℤ) * z e, by simp only [wTail, hz, Int.cast_sum, Int.cast_mul, Int.cast_natCast]⟩
  have hwTail_zero : ∀ᶠ t : ℕ in atTop, wTail (A + M * t) = 0 := by
    filter_upwards [hwTail_int, hwTail0.eventually (Metric.ball_mem_nhds 0 one_pos)] with t ⟨z, hz⟩ hs
    rw [hz, dist_zero_right, Real.norm_eq_abs] at hs
    simp [hz, Int.abs_lt_one_iff.mp (by exact_mod_cast hs)]
  have hwErr_mul : Tendsto (fun t : ℕ => ((A + M * t : ℕ) : ℝ) * wErr (A + M * t)) atTop (𝓝 0) := by
    have hv (e : V) : Tendsto (fun t : ℕ => ((A + M * t : ℕ) : ℝ) * tailErr k (tidx (A + M * t) e)) atTop (𝓝 0) := by
      have hlim := (((tendsto_tailErr_mul k).comp (htidx e)).const_mul (mult e : ℝ)).sub
        ((hterr0.comp (htidx e)).const_mul (sh e 0 : ℝ))
      simp only [mul_zero, sub_zero, Function.comp_apply] at hlim
      refine hlim.congr' ((hP.eventually (eventually_ge_atTop (off e))).mono fun t hN => ?_)
      have h : (mult e : ℝ) * ((tidx (A + M * t) e : ℝ) + 1) = ((A + M * t : ℕ) : ℝ) + sh e 0 := by
        exact_mod_cast hfac e hN (hcong t e) 0
      rw [← mul_assoc, h]; ring
    have hsum := tendsto_finsetSum Finset.univ fun e : V => fun _ =>
      (hv e).const_mul ((wt e : ℝ) * (σ k (mult e) : ℝ))
    simp only [mul_zero, Finset.sum_const_zero] at hsum
    refine hsum.congr fun t => ?_
    simp only [wErr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hmain_mul : Tendsto (fun t : ℕ => ((A + M * t : ℕ) : ℝ) * sMain (A + M * t)) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine hwErr_mul.neg.congr' ?_
    filter_upwards [hwTail_zero, heq] with t ht heq'
    rw [← heq', eq_neg_of_add_eq_zero_left ((hwsplit _).symm.trans ht), mul_neg]
  have hresc : Tendsto (fun N : ℕ => (N : ℝ) * sMain N - surv N) atTop (𝓝 0) := by
    have hh := tendsto_finsetSum Finset.univ fun e : V => fun _ =>
      tendsto_finsetSum (Finset.range (k + 1)) fun h _ => (hterm0 e h).neg.mul_const (sh e h : ℝ)
    simp only [neg_zero, zero_mul, Finset.sum_const_zero] at hh
    refine hh.congr fun N => ?_
    simp only [sMain, surv, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun h _ => ?_
    have : ((N + sh e h : ℕ) : ℝ) ≠ 0 := by have := hsh_pos e h; positivity
    field_simp; push_cast; ring
  have hsurv0 : Tendsto (fun t : ℕ => surv (M * t + A)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm, Function.comp_apply, sub_sub_cancel, sub_zero] using hmain_mul.sub (hresc.comp hP)
  let i₀ : V × Fin (k + 1) := (v0, Fin.last k)
  have hunique (i : V × Fin (k + 1)) (hi : sh i.1 i.2 = sh i₀.1 i₀.2) : i = i₀ := by
    have hi0 : sh i₀.1 i₀.2 = (k + 1) * base := by simp [i₀, sh, mult, off, idx, widx, v0]
    have hs := hsh_add i.1 i.2; rw [hi, hi0] at hs
    have hW := Nat.mul_le_mul_left D (hwidx_le i.1); have hI := Nat.mul_le_mul_left (D * k) (hidx_le i.1)
    have hjk : (i.2 : ℕ) = k := by
      by_contra hne
      dsimp only [off, mult, base] at hs
      nlinarith [Nat.mul_le_mul_right (1 + k * D * B + D * idx i.1) (by have := i.2.isLt; omega : (i.2 : ℕ) + 1 ≤ k)]
    rw [hjk] at hs
    have hiz : idx i.1 = 0 := (Nat.mul_eq_zero.mp (by dsimp only [off, mult, base] at hs; nlinarith : D * idx i.1 = 0)).resolve_left
      (Nat.factorial_ne_zero _)
    exact Prod.ext (hidx_inj (hiz.trans (by simp [i₀, idx, v0]))) (Fin.ext hjk)
  exact isolated_shift_not_tendsto_zero hk (fun i : V × Fin (k + 1) => sh i.1 i.2)
    (fun i : V × Fin (k + 1) => coeff i.1 i.2) i₀ M A hM_pos (fun i => hsh_pos i.1 i.2) hunique
    (by simp [i₀, coeff, wt, v0, cubeWeight, diffWeight, Nat.stirlingSecond_self, (hmult_pos v0).ne'])
    (by simpa only [Fintype.sum_prod_type, surv, ← Fin.sum_univ_eq_sum_range] using hsurv0)

theorem irrational_zero : Irrational (Erdos252.erdos_252_sum 0) := by
  by_contra hx
  have hmain : Tendsto (tailMain 0) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by simp [tailMain, stirlingPoly]; positivity) (fun n => ?_)
      (by simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))).const_mul (2 : ℝ)))
    have hs := sigma_le_sqrt 0 (n + 1) (Nat.succ_pos n)
    simp only [tailMain, Finset.range_one, Finset.sum_singleton, stirlingPoly, Nat.stirlingSecond_self,
      Nat.cast_one, pow_zero, pow_one, mul_one, zero_add, one_div, ← div_eq_mul_inv] at hs ⊢
    calc (σ 0 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)
        ≤ 2 * √((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by gcongr
      _ = 2 / √((n + 1 : ℕ) : ℝ) := by rw [mul_div_assoc, Real.sqrt_div_self', mul_one_div]
  have herr : Tendsto (tailErr 0) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹ * (((n : ℝ) + 1) * tailErr 0 n))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul
          (tendsto_tailErr_mul 0)
    exact h0.congr fun n => by push_cast; field_simp
  have hst : Tendsto (fun n : ℕ => scaledTail 0 (n + 1)) atTop (𝓝 0) :=
    (show Tendsto (fun n => tailMain 0 n + tailErr 0 n) atTop (𝓝 0) by simpa only [add_zero] using hmain.add herr).congr fun n => by simp only [tailErr, add_sub_cancel]
  have hint := (tendsto_add_atTop_nat 1).eventually (eventually_scaledTail_int 0 hx)
  obtain ⟨n, ⟨z, hz⟩, hlt⟩ := (hint.and (hst.eventually (Iio_mem_nhds one_pos))).exists
  have hpos : 0 < scaledTail 0 (n + 1) := by
    rw [scaledTail, Erdos252.erdos_252_sum, ← (summable_sigma 0).sum_add_tsum_nat_add (n + 1), add_sub_cancel_left]
    refine mul_pos (by positivity) ?_
    rw [((summable_nat_add_iff (n + 1)).2 (summable_sigma 0)).tsum_eq_zero_add]
    have h0 : 0 < (σ 0 (0 + (n + 1)) : ℝ) / ((0 + (n + 1)) ! : ℝ) := by
      refine div_pos ?_ (by positivity)
      rw [zero_add, ArithmeticFunction.sigma_zero_apply]
      exact_mod_cast Finset.card_pos.2 (Nat.nonempty_divisors.2 (Nat.succ_ne_zero n))
    have hnn : (0 : ℝ) ≤ ∑' r : ℕ, (σ 0 (r + 1 + (n + 1)) : ℝ) / ((r + 1 + (n + 1)) ! : ℝ) := tsum_nonneg fun r => by positivity
    linarith
  rw [hz] at hpos hlt
  have h1 : (0 : ℤ) < z := by exact_mod_cast hpos
  have h2 : z < 1 := by exact_mod_cast hlt
  omega

end

end Erdos252Short

theorem OMA.solution : type_of% @Erdos252.erdos_252.variants.schinzel :=
  fun _ k => (Nat.eq_zero_or_pos k).elim (fun h => h ▸ Erdos252Short.irrational_zero) Erdos252Short.irrational_pos
