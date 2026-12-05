import OMAStatements.S_oeis_a338857

/-!
A counterexample to the plus-sign ceiling formula in OEIS A338857.
The witness is n = 541727237873320516868722558441138350267 and
k = 4002852950964714093701063853934751122172.

Gerhard Kirchner already derived the minus-sign asymptotic correction in
https://oeis.org/A338857/a338857.pdf and explained that rounding an approximation
need not preserve the exact threshold. The explicit witness below refutes the
plus-sign formula displayed in the OEIS entry and formalized by @JeremyDevs
in PR #38296. We make no minimality claim for the witness.

Finite Taylor bounds certify exp 2. Two logarithmic inequalities telescope
across the harmonic sum, so the proof never enumerates its enormous interval.
-/

namespace ExpCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem exp_two_bounds :
    (73890560989306502272304274605750078131803155705518473240871278225225737960790577633843124850791217947 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ Real.exp 2 ∧
    Real.exp 2 ≤ (73890560989306502272304274605750078131803155705518473240871278225225737960790577633843124850791217948 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hs : (∑ m ∈ Finset.range 80, (1 : ℝ) ^ m / m.factorial) =
      (121591221600961917079113151566402382019639932466795925373769421634624590974853324115765933468285575682817074478242087 : ℝ) / 44730910653914876434257208576991582603490410838978595360693403161391899534675093026668090542050508800000000000000000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h := Real.exp_bound (x := 1) (by norm_num) (n := 80) (by norm_num)
  rw [hs] at h
  norm_num [Nat.factorial] at h
  have hb : (420639901754679064489904956770256889149024631236483201293040161330593179588681769914001067133528478037853663059864517187 : ℝ) / 154744771991921734691484397239322231709372232091601627193750151477247652444281402903067988902228787200000000000000000000 ≤ Real.exp 1 ∧
      Real.exp 1 ≤ (37684446404172216431298991284502433168314555340798737161846213000561616573320158563724066547071558565134589668801421637 : ℝ) / 13863333084022044028050660285363008651929231446463099772805703643240104456267341180178003848383692800000000000000000000 := by
    rcases abs_sub_le_iff.mp h with ⟨hu, hl⟩
    constructor <;> linarith
  have hlo : ((420639901754679064489904956770256889149024631236483201293040161330593179588681769914001067133528478037853663059864517187 : ℝ) / 154744771991921734691484397239322231709372232091601627193750151477247652444281402903067988902228787200000000000000000000) ^ 2 ≤ (Real.exp 1) ^ 2 := by
    nlinarith [hb.1, Real.exp_pos 1]
  have hhi : (Real.exp 1) ^ 2 ≤ ((37684446404172216431298991284502433168314555340798737161846213000561616573320158563724066547071558565134589668801421637 : ℝ) / 13863333084022044028050660285363008651929231446463099772805703643240104456267341180178003848383692800000000000000000000) ^ 2 := by
    nlinarith [hb.2, Real.exp_pos 1]
  have he : Real.exp 2 = (Real.exp 1)^2 := by
    simpa using Real.exp_nat_mul (1 : ℝ) 2
  rw [he]
  constructor
  · exact (by norm_num : (73890560989306502272304274605750078131803155705518473240871278225225737960790577633843124850791217947 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ ((420639901754679064489904956770256889149024631236483201293040161330593179588681769914001067133528478037853663059864517187 : ℝ) / 154744771991921734691484397239322231709372232091601627193750151477247652444281402903067988902228787200000000000000000000)^2).trans hlo
  · exact hhi.trans (by norm_num : ((37684446404172216431298991284502433168314555340798737161846213000561616573320158563724066547071558565134589668801421637 : ℝ) / 13863333084022044028050660285363008651929231446463099772805703643240104456267341180178003848383692800000000000000000000)^2 ≤ (73890560989306502272304274605750078131803155705518473240871278225225737960790577633843124850791217948 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

end ExpCertificate

namespace A338857Arithmetic

def N : ℕ := 541727237873320516868722558441138350267
def M : ℕ := 4002852950964714093701063853934751122173

noncomputable def L : ℝ :=
  73890560989306502272304274605750078131803155705518473240871278225225737960790577633843124850791217947 /
  10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

noncomputable def U : ℝ :=
  73890560989306502272304274605750078131803155705518473240871278225225737960790577633843124850791217948 /
  10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem previous : (M : ℝ) - 1 < L * N := by
  norm_num [N, M, L]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem correction :
    0 < (1 - U * N / M) / 2 +
      1 / (48 * (M : ℝ)^2) - 1 / (48 * (N : ℝ)^2) := by
  norm_num [N, M, U]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prediction : (M : ℝ) < (N : ℝ) * L + (L + 1 / U) / (24 * N) := by
  norm_num [N, M, L, U]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prediction_upper :
    (N : ℝ) * U + (U + 1 / L) / (24 * N) < (M : ℝ) + 1 := by
  norm_num [N, M, L, U]

end A338857Arithmetic

/-! A rational upper bound for the logarithm, with a fourth-order derivative
remainder. This is a supporting inequality for A338857, not its final theorem. -/

namespace A338857Log

noncomputable def remainder (t : ℝ) : ℝ :=
  2 * (t - 1) / (t + 1) + (t - 1) ^ 3 * (t + 1) / (24 * t ^ 2) - Real.log t

theorem hasDerivAt_remainder (t : ℝ) (ht : 0 < t) :
    HasDerivAt remainder
      ((t - 1) ^ 4 * (t ^ 2 + 5 * t + 1) / (12 * t ^ 3 * (t + 1) ^ 2)) t := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hp0 : t + 1 ≠ 0 := by positivity
  have hd :=
    (((((hasDerivAt_id t).sub_const 1).const_mul 2).div
        ((hasDerivAt_id t).add_const 1) hp0).add
      (((((hasDerivAt_id t).sub_const 1).pow 3).mul
          ((hasDerivAt_id t).add_const 1)).div
        (((hasDerivAt_id t).pow 2).const_mul 24) (by change (24 : ℝ) * t ^ 2 ≠ 0; positivity))).sub
      (Real.hasDerivAt_log ht0)
  convert hd using 1 <;> first | rfl | (dsimp; field_simp; ring)

theorem log_upper (t : ℝ) (ht : 1 ≤ t) :
    Real.log t ≤ 2 * (t - 1) / (t + 1) + (t - 1) ^ 3 * (t + 1) / (24 * t ^ 2) := by
  have mono : MonotoneOn remainder (Set.Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
    · intro x hx
      exact (hasDerivAt_remainder x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact (hasDerivAt_remainder x (lt_of_lt_of_le zero_lt_one (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one (interior_subset hx)
      positivity
  have h := mono (by simp : (1 : ℝ) ∈ Set.Ici 1) ht ht
  have hzero : remainder 1 = 0 := by norm_num [remainder]
  rw [hzero] at h
  dsimp [remainder] at h
  linarith

theorem log_step (x : ℝ) (hx : 0 < x) :
    (Real.log (x + 1) - Real.log x) / 2 +
      (1 / (48 * (x + 1) ^ 2) - 1 / (48 * x ^ 2)) ≤ 1 / (2 * x + 1) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hx1 : x + 1 ≠ 0 := by positivity
  have hden : 2 * x + 1 ≠ 0 := by positivity
  have ht : 1 ≤ (x + 1) / x := (le_div_iff₀ hx).2 (by linarith)
  have h := log_upper ((x + 1) / x) ht
  rw [Real.log_div hx1 hx0] at h
  calc
    (Real.log (x + 1) - Real.log x) / 2 +
        (1 / (48 * (x + 1) ^ 2) - 1 / (48 * x ^ 2)) ≤
        (2 * ((x + 1) / x - 1) / ((x + 1) / x + 1) +
          ((x + 1) / x - 1) ^ 3 * ((x + 1) / x + 1) / (24 * ((x + 1) / x) ^ 2)) / 2 +
          (1 / (48 * (x + 1) ^ 2) - 1 / (48 * x ^ 2)) := by linarith
    _ = 1 / (2 * x + 1) := by field_simp; ring

end A338857Log

open scoped BigOperators
open Finset

namespace A338857Check

open OMA.S_oeis_a338857

noncomputable def G (x : ℝ) : ℝ := Real.log x / 2 + 1 / (48 * x ^ 2)

lemma reciprocal_le_log (x : ℝ) (hx : 0 < x) :
    1 / (2 * x + 1) ≤ (Real.log (x + 1) - Real.log x) / 2 := by
  have h := Real.le_log_one_add_of_nonneg (le_of_lt (inv_pos.mpr hx))
  have he : 1 + x⁻¹ = (x + 1) / x := by field_simp
  rw [he, Real.log_div (by positivity) hx.ne'] at h
  have hr : 2 * x⁻¹ / (x⁻¹ + 2) = 2 / (2 * x + 1) := by
    field_simp
    ring
  rw [hr] at h
  calc
    1 / (2 * x + 1) = (2 / (2 * x + 1)) / 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)

lemma lower_sum (hstep : ∀ x : ℝ, 0 < x → G (x + 1) - G x ≤ 1 / (2 * x + 1))
    (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m) :
    G m - G n ≤ ∑ j ∈ Ico n m, 1 / (2 * (j : ℝ) + 1) := by
  calc
    G m - G n = ∑ j ∈ Ico n m, (G (j + 1) - G j) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Finset.sum_Ico_sub (f := fun j : ℕ => G j) hnm).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      apply hstep
      exact_mod_cast (lt_of_lt_of_le hn (Finset.mem_Ico.mp hj).1)

lemma upper_sum (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m) :
    (∑ j ∈ Ico n m, 1 / (2 * (j : ℝ) + 1)) ≤ (Real.log m - Real.log n) / 2 := by
  calc
    _ ≤ ∑ j ∈ Ico n m, (Real.log ((j : ℝ) + 1) / 2 - Real.log j / 2) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjpos : 0 < (j : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le hn (Finset.mem_Ico.mp hj).1)
      simpa only [sub_div] using reciprocal_le_log j hjpos
    _ = _ := by
      simpa only [Nat.cast_add, Nat.cast_one, sub_div] using
        (Finset.sum_Ico_sub (f := fun j : ℕ => Real.log j / 2) hnm)

lemma cast_S (n k : ℕ) :
    (S n k : ℝ) = ∑ j ∈ Ico n (k + 1), 1 / (2 * (j : ℝ) + 1) := by
  simp [S, Finset.Ico_add_one_right_eq_Icc]

lemma cast_S_Ico (n m : ℕ) (hm : 0 < m) :
    (S n (m - 1) : ℝ) = ∑ j ∈ Ico n m, 1 / (2 * (j : ℝ) + 1) := by
  rw [cast_S, Nat.sub_add_cancel hm]

lemma disproof_of_bounds
    (hstep : ∀ x : ℝ, 0 < x → G (x + 1) - G x ≤ 1 / (2 * x + 1))
    (N M : ℕ) (hn : 0 < N) (hm : 1 < M) (hnm : N ≤ M - 1)
    (L U : ℝ) (heL : L ≤ Real.exp 2) (heU : Real.exp 2 ≤ U)
    (hprev : (M : ℝ) - 1 < L * N)
    (hcorr : 0 < (1 - U * N / M) / 2 + 1 / (48 * (M : ℝ) ^ 2) -
      1 / (48 * (N : ℝ) ^ 2))
    (hpred : (M : ℝ) < (N : ℝ) * L + (L + 1 / U) / (24 * N)) :
    ¬ (∀ n k : ℕ, 0 < n → S n (k - 1) < 1 → 1 ≤ S n k →
      (k : ℤ) + 1 = ⌈(n : ℝ) * Real.exp 2 +
        (Real.exp 2 + Real.exp (-2)) / (24 * n)⌉) := by
  have hnR : (0 : ℝ) < N := by exact_mod_cast hn
  have hmR : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hm1 : (1 : ℝ) < M := by exact_mod_cast hm
  have hm1R : (0 : ℝ) < M - 1 := by linarith
  have hepos : 0 < Real.exp 2 := Real.exp_pos 2
  have hprevE : (M : ℝ) - 1 < Real.exp 2 * N :=
    hprev.trans_le (mul_le_mul_of_nonneg_right heL hnR.le)
  have hlogprev := Real.log_lt_log hm1R hprevE
  rw [Real.log_mul hepos.ne' hnR.ne', Real.log_exp] at hlogprev
  have hupper := upper_sum N (M - 1) hn hnm
  rw [← cast_S_Ico N (M - 1) (by omega)] at hupper
  have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M)]
    norm_num
  rw [hcast] at hupper
  have hprevious : S N (M - 1 - 1) < 1 := by
    have : (S N (M - 1 - 1) : ℝ) < 1 := by linarith
    exact_mod_cast this
  have hlog := Real.one_sub_inv_le_log_of_pos
    (div_pos hmR (mul_pos hepos hnR))
  rw [Real.log_div hmR.ne' (mul_ne_zero hepos.ne' hnR.ne'),
    Real.log_mul hepos.ne' hnR.ne', Real.log_exp, inv_div] at hlog
  have hprod : Real.exp 2 * N / M ≤ U * N / M :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right heU hnR.le) hmR.le
  have hG : 1 < G M - G N := by
    unfold G
    linarith
  have hlower := lower_sum hstep N M hn (by omega)
  rw [← cast_S_Ico N M (by omega)] at hlower
  have hcurrent : 1 ≤ S N (M - 1) := by
    have : (1 : ℝ) ≤ (S N (M - 1) : ℝ) := by linarith
    exact_mod_cast this
  have hinv : 1 / U ≤ Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hepos heU
  have harg : (M : ℝ) < (N : ℝ) * Real.exp 2 +
      (Real.exp 2 + Real.exp (-2)) / (24 * N) := by
    apply hpred.trans_le
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left heL hnR.le
    · exact div_le_div_of_nonneg_right (add_le_add heL hinv) (by positivity)
  have hceil : (M : ℤ) < ⌈(N : ℝ) * Real.exp 2 +
      (Real.exp 2 + Real.exp (-2)) / (24 * N)⌉ := by
    apply Int.lt_ceil.mpr
    exact_mod_cast harg
  intro h
  have hh := h N (M - 1) hn hprevious hcurrent
  have hM : ((M - 1 : ℕ) : ℤ) + 1 = (M : ℤ) := by omega
  rw [hM] at hh
  omega

end A338857Check

open A338857Arithmetic in
set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a338857.main) := by
  refine A338857Check.disproof_of_bounds ?_ N M
    (by norm_num [N]) (by norm_num [M]) (by norm_num [N, M]) L U
    ExpCertificate.exp_two_bounds.1 ExpCertificate.exp_two_bounds.2
    previous correction prediction
  intro x hx
  have h := A338857Log.log_step x hx
  dsimp [A338857Check.G]
  linarith
