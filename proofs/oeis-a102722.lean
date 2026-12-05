import OMAStatements.S_oeis_a102722
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The fractional parts sum to the harmonic sum times n minus the
divisor summatory function. Dirichlet's hyperbola estimate then leaves
the coefficient 1 minus Euler's constant, and the final floor only
changes the sum by less than one.

The internal hyperbola estimate adapts the checked proof in
Open Math Agents PR 408.
-/

namespace OMA.A102722

open Finset Filter Asymptotics Real
open scoped Topology

private noncomputable def divisorSummatory (x : ℝ) : ℝ :=
  ∑ a ∈ Icc 1 ⌊x⌋₊, ((⌊x⌋₊ / a : ℕ) : ℝ)

private noncomputable def divisorError (x : ℝ) : ℝ :=
  divisorSummatory x - x * Real.log x - (2 * eulerMascheroniConstant - 1) * x

/-- For `1 ≤ a`, the number of `b ∈ [1, N]` with `a b ≤ N` is `⌊N / a⌋`. -/
private theorem count_mul_le (N a : ℕ) (ha : 1 ≤ a) :
    ∑ b ∈ Icc 1 N, (if a * b ≤ N then 1 else 0) = N / a := by
  rw [← card_filter]
  have : (Icc 1 N).filter (fun b => a * b ≤ N) = Icc 1 (N / a) := by
    ext b
    simp only [mem_filter, mem_Icc]
    rw [Nat.le_div_iff_mul_le (by omega)]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      exact ⟨h1, by linarith [mul_comm a b]⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, by linarith [mul_comm a b]⟩
      nlinarith
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

/-- Dirichlet's hyperbola identity: `D(N) + y² = 2 ∑_{a ≤ y} ⌊N / a⌋` with `y = ⌊√N⌋`. -/
private theorem hyperbola (N : ℕ) :
    ∑ a ∈ Icc 1 N, N / a + N.sqrt * N.sqrt = 2 * ∑ a ∈ Icc 1 N.sqrt, N / a := by
  set y := N.sqrt with hy
  have hy1 : y * y ≤ N := Nat.sqrt_le N
  have hy2 : N < (y + 1) * (y + 1) := Nat.lt_succ_sqrt N
  have hyN : y ≤ N := Nat.sqrt_le_self N
  -- Pointwise inclusion-exclusion on the pairs `(a, b)`.
  have key : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N,
      (if a * b ≤ N then 1 else 0) + (if a ≤ y ∧ b ≤ y then 1 else 0) =
        (if a * b ≤ N ∧ a ≤ y then 1 else 0) + (if a * b ≤ N ∧ b ≤ y then 1 else 0) := by
    intro a _ b _
    by_cases hP : a * b ≤ N <;> by_cases hA : a ≤ y <;> by_cases hB : b ≤ y <;>
      simp only [hP, hA, hB, and_self, and_true, and_false, if_true,
        if_false] <;> first
      | rfl
      | (exfalso; have := Nat.mul_le_mul hA hB; omega)
      | (exfalso; have := Nat.mul_le_mul (Nat.not_le.mp hA) (Nat.not_le.mp hB); nlinarith)
  have hsum := sum_congr rfl fun a ha => sum_congr rfl (key a ha)
  simp only [sum_add_distrib] at hsum
  -- Identify each of the four double sums.
  have e1 : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, (if a * b ≤ N then 1 else 0) = ∑ a ∈ Icc 1 N, N / a :=
    sum_congr rfl fun a ha => count_mul_le N a (mem_Icc.mp ha).1
  have c1 : ∑ a ∈ Icc 1 N, (if a ≤ y then 1 else 0) = y := by
    rw [← card_filter]
    have : (Icc 1 N).filter (· ≤ y) = Icc 1 y := by
      ext a; simp only [mem_filter, mem_Icc]; omega
    rw [this, Nat.card_Icc, Nat.add_sub_cancel]
  have e2 : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, (if a ≤ y ∧ b ≤ y then 1 else 0) = y * y := by
    have : ∀ a b : ℕ, (if a ≤ y ∧ b ≤ y then 1 else 0 : ℕ) =
        (if a ≤ y then 1 else 0) * (if b ≤ y then 1 else 0) := by
      intro a b
      by_cases ha : a ≤ y <;> by_cases hb : b ≤ y <;> simp [ha, hb]
    simp_rw [this]
    rw [← sum_mul_sum, c1]
  have row : ∀ a ∈ Icc 1 N,
      ∑ b ∈ Icc 1 N, (if a * b ≤ N ∧ a ≤ y then 1 else 0) = if a ≤ y then N / a else 0 := by
    intro a ha
    split_ifs with hA
    · simp only [hA, and_true]; exact count_mul_le N a (mem_Icc.mp ha).1
    · simp [hA]
  have e3 : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, (if a * b ≤ N ∧ a ≤ y then 1 else 0) =
      ∑ a ∈ Icc 1 y, N / a := by
    rw [sum_congr rfl row, ← sum_filter]
    congr 1
    ext a; simp only [mem_filter, mem_Icc]; omega
  have e4 : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, (if a * b ≤ N ∧ b ≤ y then 1 else 0) =
      ∑ a ∈ Icc 1 y, N / a := by
    rw [sum_comm, ← e3]
    simp_rw [mul_comm]
  rw [e1, e2, e3, e4] at hsum
  omega

set_option maxHeartbeats 1000000 in
private theorem divisor_error_bound : divisorError =O[atTop] fun x => Real.sqrt x := by
  apply Asymptotics.IsBigO.of_bound 13
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with x hx
  set N := ⌊x⌋₊ with hN
  set y := N.sqrt with hy
  have hx0 : 0 ≤ x := by linarith
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hN4 : 4 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hy2 : 2 ≤ y := by rw [hy, Nat.le_sqrt]; omega
  have hyy : y * y ≤ N := Nat.sqrt_le N
  have hyy' : N < (y + 1) * (y + 1) := Nat.lt_succ_sqrt N
  have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hy2
  have hyyR : (y : ℝ) * y ≤ x := by
    have : ((y * y : ℕ) : ℝ) ≤ N := by exact_mod_cast hyy
    push_cast at this; linarith
  have hxy1 : x < ((y : ℝ) + 1) * ((y : ℝ) + 1) := by
    have : (N : ℝ) + 1 ≤ (((y + 1) * (y + 1) : ℕ) : ℝ) := by exact_mod_cast hyy'
    push_cast at this; linarith
  set s := Real.sqrt x with hs
  have hss : s * s = x := Real.mul_self_sqrt hx0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg x
  have hys : (y : ℝ) ≤ s := by nlinarith
  have hsy : s < y + 1 := by nlinarith
  have hspos : 0 < s := by linarith
  -- `D(x) = 2 S - y²` with `S = ∑_{a ≤ y} ⌊N / a⌋`.
  set S : ℕ := ∑ a ∈ Icc 1 y, N / a with hSdef
  have hD : divisorSummatory x = 2 * (S : ℝ) - (y : ℝ) * y := by
    unfold divisorSummatory
    rw [← hN, ← Nat.cast_sum]
    have h := hyperbola N
    rw [← hy] at h
    have h' : ((∑ a ∈ Icc 1 N, N / a : ℕ) : ℝ) + (y : ℝ) * y = 2 * (S : ℝ) := by
      rw [hSdef]; exact_mod_cast h
    linarith
  -- `S = x H - E` with `0 ≤ E ≤ y`, where `H = ∑_{a ≤ y} 1 / a`.
  set H : ℝ := ∑ a ∈ Icc 1 y, (1 / (a : ℝ)) with hHdef
  have hterm : ∀ a ∈ Icc 1 y, ((N / a : ℕ) : ℝ) ≤ x * (1 / (a : ℝ)) ∧
      x * (1 / (a : ℝ)) - 1 < ((N / a : ℕ) : ℝ) := by
    intro a ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (mem_Icc.mp ha).1
    have hfl : ⌊x / a⌋₊ = N / a := Nat.floor_div_natCast x a
    rw [← hfl, mul_one_div]
    exact ⟨Nat.floor_le (by positivity), by linarith [Nat.lt_floor_add_one (x / a)]⟩
  have hS1 : (S : ℝ) ≤ x * H := by
    rw [hSdef, Nat.cast_sum, hHdef, mul_sum]
    exact sum_le_sum fun a ha => (hterm a ha).1
  have hS2 : x * H - y ≤ (S : ℝ) := by
    rw [hSdef, Nat.cast_sum, hHdef, mul_sum]
    have : ∑ a ∈ Icc 1 y, (x * (1 / (a : ℝ)) - 1) ≤ ∑ a ∈ Icc 1 y, ((N / a : ℕ) : ℝ) :=
      sum_le_sum fun a ha => (hterm a ha).2.le
    rw [sum_sub_distrib] at this
    simpa using this
  -- Euler-Mascheroni: `H - log (y+1) < γ < H - log y`.
  have hH : H = (harmonic y : ℝ) := by
    rw [hHdef, harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  have hg1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant y
  have hg2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' y
  unfold Real.eulerMascheroniSeq at hg1
  unfold Real.eulerMascheroniSeq' at hg2
  rw [if_neg (by omega)] at hg2
  rw [← hH] at hg1 hg2
  -- Logarithms.
  set u : ℝ := 1 / (y : ℝ) with hu
  have hyu : u * y = 1 := by rw [hu]; field_simp
  have hu0 : 0 ≤ u := by positivity
  have hlogy : Real.log ((y : ℝ) + 1) - Real.log y ≤ u := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < ((y : ℝ) + 1) / y by positivity)
    have e : ((y : ℝ) + 1) / y - 1 = 1 / y := by field_simp; ring
    rw [hu]; linarith
  have hL0 : Real.log y ≤ Real.log s := Real.log_le_log (by positivity) hys
  have hL1 : Real.log s ≤ Real.log ((y : ℝ) + 1) := Real.log_le_log hspos hsy.le
  have hlogx : Real.log x = 2 * Real.log s := by
    rw [← hss, Real.log_mul hspos.ne' hspos.ne']; ring
  -- Assemble `Δ = 2 x r - 2 x L - 2 E + (x - y²)`.
  set r := H - Real.log y - Real.eulerMascheroniConstant with hr
  set L := Real.log s - Real.log y with hL
  set E := x * H - S with hE
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hr1 : r ≤ u := by rw [hr]; linarith
  have hL0' : 0 ≤ L := by rw [hL]; linarith
  have hL1' : L ≤ u := by rw [hL]; linarith
  have hxr : x * r ≤ x * u := mul_le_mul_of_nonneg_left hr1 hx0
  have hxL : x * L ≤ x * u := mul_le_mul_of_nonneg_left hL1' hx0
  have hxr0 : 0 ≤ x * r := mul_nonneg hx0 hr0
  have hxL0 : 0 ≤ x * L := mul_nonneg hx0 hL0'
  have hxu : x * u ≤ 2 * s := by
    have h2y : s ≤ 2 * y := by linarith
    have hsu : s * u ≤ 2 := by
      calc s * u ≤ (2 * y) * u := mul_le_mul_of_nonneg_right h2y hu0
        _ = 2 * (u * y) := by ring
        _ = 2 := by rw [hyu, mul_one]
    calc x * u = s * (s * u) := by rw [← hss]; ring
      _ ≤ s * 2 := mul_le_mul_of_nonneg_left hsu hs0
      _ = 2 * s := by ring
  have hid : divisorError x =
      2 * (x * r) - 2 * (x * L) - 2 * E + (x - (y : ℝ) * y) := by
    unfold divisorError
    rw [hD, hlogx, hr, hL, hE]
    ring
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  have hE1 : E ≤ y := by rw [hE]; linarith
  have hx2 : x - (y : ℝ) * y ≤ 2 * y + 1 := by nlinarith [hxy1]
  have hx3 : 0 ≤ x - (y : ℝ) * y := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs0, hid, abs_le]
  constructor <;> linarith


private noncomputable def fractionalSum (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, Int.fract ((n : ℝ) / (k : ℝ))

private theorem fractionalSum_eq (n : ℕ) :
    fractionalSum n = (n : ℝ) * (harmonic n : ℝ) - divisorSummatory n := by
  unfold fractionalSum divisorSummatory
  simp only [Nat.floor_natCast, Int.fract, sum_sub_distrib]
  congr 1
  · rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro k hk
    push_cast
    ring
  · apply sum_congr rfl
    intro k hk
    rw [← natCast_floor_eq_intCast_floor (by positivity : 0 ≤ (n : ℝ) / (k : ℝ)),
      Nat.floor_div_natCast, Nat.floor_natCast]

private theorem error_ratio :
    Tendsto (fun n : ℕ => divisorError n / (n : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Real.sqrt =o[atTop] (id : ℝ → ℝ) := by
    apply (Asymptotics.isLittleO_iff_tendsto (fun x (hx : id x = 0) => by
      change x = 0 at hx
      simp [hx])).2
    apply Real.tendsto_sqrt_atTop.inv_tendsto_atTop.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change (Real.sqrt x)⁻¹ = Real.sqrt x / x
    have hs := (Real.sqrt_pos.2 hx).ne'
    field_simp [hx.ne', hs]
    nlinarith [Real.sq_sqrt hx.le]
  exact ((divisor_error_bound.trans_isLittleO hsqrt).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).tendsto_div_nhds_zero

private theorem fractional_ratio :
    Tendsto (fun n : ℕ => fractionalSum n / (n : ℝ)) atTop
      (𝓝 (1 - eulerMascheroniConstant)) := by
  have h := (Real.tendsto_harmonic_sub_log.sub
    (tendsto_const_nhds (x := 2 * eulerMascheroniConstant - 1))).sub error_ratio
  rw [show eulerMascheroniConstant - (2 * eulerMascheroniConstant - 1) - 0 =
    1 - eulerMascheroniConstant by ring] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [fractionalSum_eq, divisorError]
  field_simp [hnR]
  ring

theorem exact_asymptotic :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (OMA.S_oeis_a102722.a n : ℝ))
      (fun n : ℕ => (1 - eulerMascheroniConstant) * (n : ℝ)) := by
  let a := OMA.S_oeis_a102722.a
  let c := 1 - eulerMascheroniConstant
  have hc : c ≠ 0 := by
    dsimp [c]
    linarith [eulerMascheroniConstant_lt_two_thirds]
  have hround :
      (fun n : ℕ => (a n : ℝ) - fractionalSum n) =O[atTop] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [] with n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, one_mul, abs_le]
    change -1 ≤ ((⌊fractionalSum n⌋ : ℤ) : ℝ) - fractionalSum n ∧
      ((⌊fractionalSum n⌋ : ℤ) : ℝ) - fractionalSum n ≤ 1
    constructor
    · linarith [Int.lt_floor_add_one (fractionalSum n)]
    · linarith [Int.floor_le (fractionalSum n)]
  have hsmall := (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hratio :
      Tendsto (fun n : ℕ => ((a n : ℝ) - fractionalSum n) / (n : ℝ)) atTop (𝓝 0) :=
    (hround.trans_isLittleO hsmall).tendsto_div_nhds_zero
  have ha : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
    have h := fractional_ratio.add hratio
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [] with n
    rw [← add_div]
    ring
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hfinal := ha.div_const c
  rw [div_self hc] at hfinal
  apply hfinal.congr'
  filter_upwards [] with n
  simp only [Pi.div_apply, div_div]
  rw [mul_comm]

end OMA.A102722

theorem OMA.solution : type_of% @OMA.S_oeis_a102722.main := by
  exact OMA.A102722.exact_asymptotic
