import OMAStatements.S_oeis_a292824
import Mathlib
-- oeis-a292824: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

-- Problem: A292824: Decimal expansion of Product_{k>=1} (1 - exp(-Pi*(2*k-1))).
-- Upstream: formal-conjectures statements/oeis-a292824.lean:0 (declaration OMA.S_oeis_a292824.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! With q = exp(-Pi): the series is Product_{n>=1} 1/(1 + q^n) (`series_product`), and Euler's
splitting E(q) = (Product_k (1 - q^(2k+1))) * E(q^2), where E(q) = Product_{n>=1} (1 - q^n), together
with E(q) = (Product_{n>=1} 1/(1 + q^n)) * E(q^2) and E(q^2) ≠ 0, gives
Product_{n>=1} 1/(1 + q^n) = Product_k (1 - q^(2k+1)).
The namespaces A081362Proof and A081362Work below are reused from the merged proof
proofs/oeis-a081362.lean on main (by Shiva Pochampally), with the statement name of A081362
replaced by the definition of this statement; only its first part (up to `euler_plus_real`) is used. -/

open Filter Topology
namespace A081362Proof

noncomputable def fac (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun j => if m ∣ j then (-1 : ℤ) ^ (j / m) else 0)

noncomputable def partialSeries (N : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.Icc 1 N, fac m

noncomputable def c (N k : ℕ) : ℝ := (PowerSeries.coeff k (partialSeries N) : ℤ)

lemma fac_cancel {m : ℕ} (hm : 0 < m) : fac m * (1 + PowerSeries.X ^ m) = 1 := by
  ext k
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  simp only [fac, PowerSeries.coeff_mk]
  by_cases h : m ≤ k
  · rw [if_pos h, if_neg (by omega : k ≠ 0)]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_sub_cancel_left, Nat.dvd_add_right (dvd_refl m)]
    by_cases hd : m ∣ l
    · simp [hd, Nat.add_comm m l, Nat.add_div_right _ hm, pow_succ]
    · simp [hd]
  · rw [if_neg h, add_zero]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, Nat.not_dvd_of_pos_of_lt (by omega : 0 < k) (by omega : k < m)]

lemma partial_cancel (N : ℕ) :
    partialSeries (N+1) * (1 + PowerSeries.X ^ (N+1)) = partialSeries N := by
  have e : Finset.Icc 1 (N+1) = insert (N+1) (Finset.Icc 1 N) :=
    (Finset.insert_Icc_right_eq_Icc_succ (by omega : 1 ≤ N+1)).symm
  rw [partialSeries, e, Finset.prod_insert (by simp), mul_comm (fac _), mul_assoc,
    fac_cancel (by omega), mul_one]
  rfl

lemma recurr (N k : ℕ) : c (N+1) k + (if N+1 ≤ k then c (N+1) (k-(N+1)) else 0) = c N k := by
  have h := congrArg (PowerSeries.coeff k) (partial_cancel N)
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow'] at h
  unfold c
  split_ifs at * <;> exact_mod_cast h

lemma stab {k N : ℕ} (h : k ≤ N) : c N k = c k k := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N h ih => have e := recurr N k
                   rw [if_neg (by omega), add_zero, ih] at e
                   exact e

lemma c_zero (k : ℕ) : c 0 k = if k = 0 then 1 else 0 := by
  simp [c, partialSeries, PowerSeries.coeff_one, apply_ite]

lemma boundAux (N k : ℕ) : |c N k| ≤ (2:ℝ)^(N+k) := by
  induction N generalizing k with
  | zero =>
    rw [c_zero]
    split_ifs with h
    · simp [h]
    · simp
  | succ N outer =>
    induction k using Nat.strong_induction_on with
    | h k inner =>
      have e := recurr N k
      have hpow : (2:ℝ)^(N+1+k) = 2^(N+k)*2 := by
        rw [show N+1+k = N+k+1 by omega, pow_succ]
      rw [hpow]
      by_cases hk : N+1 ≤ k
      · rw [if_pos hk] at e
        have d : k - (N+1) < k := by omega
        have hsmall := inner _ d
        have hp : (2:ℝ)^(N+1+(k-(N+1))) ≤ 2^(N+k) := by
          apply pow_le_pow_right₀ (by norm_num)
          omega
        rw [show c (N+1) k = c N k - c (N+1) (k-(N+1)) by linarith [e]]
        linarith [abs_sub (c N k) (c (N+1) (k-(N+1))), outer k]
      · rw [if_neg hk, add_zero] at e
        rw [e]
        linarith [outer k, pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (N+k)]

lemma bound (N k : ℕ) : |c N k| ≤ (4:ℝ)^k := by
  have hh : (4:ℝ)^k = (2:ℝ)^(k+k) := by rw [pow_add, ← mul_pow]; norm_num
  rw [hh]
  by_cases hk : k ≤ N
  · rw [stab hk]
    exact boundAux k k
  · exact (boundAux N k).trans (pow_le_pow_right₀ (by norm_num) (by omega))

lemma summ (N : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h4 : 4*q < 1) :
    Summable (fun k => c N k * q^k) := by
  apply (summable_geometric_of_lt_one (by positivity : 0 ≤ 4*q) h4).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _), mul_pow]
  exact mul_le_mul_of_nonneg_right (bound N k) (pow_nonneg h0 _)

lemma sum_recurr (N : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h4 : 4*q < 1) :
    (∑' k, c (N+1) k * q^k) * (1 + q^(N+1)) = ∑' k, c N k * q^k := by
  let m := N+1
  let f (k : ℕ) := (if m ≤ k then c m (k-m) else 0) * q^k
  have hi : Function.Injective (fun k : ℕ => k+m) := by intro i j h; exact Nat.add_right_cancel h
  have hs : HasSum f ((∑' k, c m k * q^k) * q^m) := by
    apply (hi.hasSum_iff (fun k hk => ?_)).mp
    · simpa [Function.comp_def, f, pow_add, ← mul_assoc] using ((summ m h0 h4).hasSum.mul_right (q^m))
    · have h : ¬ m ≤ k := by
        intro h
        exact hk ⟨k-m, by dsimp; omega⟩
      simp [f, h]
  rw [mul_add, mul_one, ← hs.tsum_eq, ← (summ m h0 h4).tsum_add hs.summable]
  apply tsum_congr
  intro k
  simpa only [f, m, ← add_mul] using congrArg (fun t : ℝ => t * q^k) (recurr N k)

lemma sum_formula (N : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h4 : 4*q < 1) :
    (∑' k, c N k * q^k) = ∏ n ∈ Finset.range N, (1+q^(n+1))⁻¹ := by
  induction N with
  | zero => simp [c_zero, ite_mul]
  | succ N ih =>
    have e := sum_recurr N h0 h4
    rw [ih] at e
    rw [Finset.prod_range_succ, ← div_eq_mul_inv]
    exact (eq_div_iff (by positivity)).mpr e

lemma transfer {q : ℝ} (h0 : 0 ≤ q) (h4 : 4*q < 1) :
    (∑' k, c k k * q^k) = ∏' n : ℕ, (1+q^(n+1))⁻¹ := by
  have hp : Summable (fun n : ℕ => q^(n+1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one h0 (by linarith : q < 1)).mul_right q
  have hl := Real.hasProd_of_hasSum_log (f := fun n : ℕ => 1+q^(n+1))
    (fun n => by positivity) (Real.summable_log_one_add_of_summable hp).hasSum
  have ht := (hl.inv₀ (Real.exp_pos _).ne').multipliable.hasProd.tendsto_prod_nat
  have hlim : Tendsto (fun N => ∑' k, c N k * q^k) atTop (𝓝 (∑' k, c k k * q^k)) := by
    apply tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one (by positivity : 0 ≤ 4*q) h4)
    · intro k
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with N hN using by rw [stab hN]
    · apply Eventually.of_forall
      intro N k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _), mul_pow]
      exact mul_le_mul_of_nonneg_right (bound N k) (pow_nonneg h0 _)
  simpa only [sum_formula _ h0 h4] using tendsto_nhds_unique (by simpa only [sum_formula _ h0 h4] using hlim) ht

lemma series_product :
    (∑' k : ℕ, (OMA.S_oeis_a292824.A081362 k : ℝ) / Real.exp ((k:ℝ)*Real.pi)) =
    ∏' n : ℕ, (1+Real.exp (-Real.pi)^(n+1))⁻¹ := by
  have h4 : 4 * Real.exp (-Real.pi) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_lt_exp (ne_of_gt Real.pi_pos), Real.pi_gt_three]
  convert transfer (Real.exp_pos (-Real.pi)).le h4 using 1
  apply tsum_congr
  intro k
  simp only [c, partialSeries, fac, OMA.S_oeis_a292824.A081362, Real.exp_neg, Real.exp_nat_mul,
    div_eq_mul_inv, inv_pow]

end A081362Proof

namespace A081362Work

noncomputable def eulerF (q : ℂ) := ∏' n : ℕ, (1 - q ^ (n+1))

private lemma subprod {q : ℂ} (hq : ‖q‖ < 1) (i : ℕ → ℕ) (hi : Function.Injective i) :
    Multipliable fun k => 1 - q ^ (i k + 1) := by
  apply multipliable_one_add_of_summable (f := fun k => -q ^ (i k + 1))
  have h := ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)).comp_injective hi
  simpa [Function.comp_def] using h

private lemma euler_split (q : ℂ) (hq : ‖q‖ < 1) :
    (∏' k : ℕ, (1 - q ^ (2*k+1))) * eulerF (q^2) = eulerF q := by
  have he := subprod hq (fun k => 2*k) (by intro a b h; dsimp at h; omega)
  have ho := subprod hq (fun k => 2*k+1) (by intro a b h; dsimp at h; omega)
  have h := tprod_even_mul_odd (f := fun n : ℕ => 1 - q ^ (n+1)) he ho
  simpa only [eulerF, ← pow_mul, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using h

end A081362Work

namespace A081362Work

lemma realEulerProd (q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) :
    HasProd (fun n : ℕ => 1 - q^(n+1)) ‖eulerF (q:ℂ)‖ := by
  have hp : Summable (fun n : ℕ => q^(n+1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hq0 hq).mul_right q
  have hpos : ∀ n : ℕ, 0 < 1-q^(n+1) := fun n => sub_pos.mpr (pow_lt_one₀ hq0 hq (by omega))
  have hl : Summable (fun n : ℕ => Real.log (1-q^(n+1))) := by
    simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hp.neg
  have hr := Real.hasProd_of_hasSum_log hpos hl.hasSum
  have hc := hr.map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal
  have he : eulerF (q:ℂ) = (Real.exp (∑' n : ℕ, Real.log (1-q^(n+1))) : ℂ) := by
    simpa [eulerF, Function.comp_def] using hc.tprod_eq
  simpa [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hr

lemma euler_plus_real (q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) :
    ‖eulerF (q:ℂ)‖ = (∏' n : ℕ, (1 + q ^ (n+1))⁻¹) * ‖eulerF ((q:ℂ)^2)‖ := by
  have hp : Summable (fun n : ℕ => q^(n+1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hq0 hq).mul_right q
  have hl := Real.hasProd_of_hasSum_log (f := fun n : ℕ => 1+q^(n+1))
    (fun n => by positivity) (Real.summable_log_one_add_of_summable hp).hasSum
  have hi := (hl.inv₀ (Real.exp_pos _).ne').multipliable.hasProd
  have hb := hi.mul (realEulerProd (q^2) (sq_nonneg q) (pow_lt_one₀ hq0 hq (by decide)))
  rw [Complex.ofReal_pow] at hb
  apply (realEulerProd q hq0 hq).unique
  apply hb.congr_fun
  intro n
  have hn : 1+q^(n+1) ≠ 0 := by positivity
  rw [← pow_mul, mul_comm 2 (n+1), pow_mul]
  field_simp
  ring
end A081362Work


namespace A292824Work

open A081362Work

lemma odd_hasProd (q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) :
    HasProd (fun k : ℕ => 1 - q ^ (2 * k + 1))
      (Real.exp (∑' k : ℕ, Real.log (1 - q ^ (2 * k + 1)))) := by
  have hp : Summable (fun k : ℕ => q ^ (2 * k + 1)) := by
    have h := (summable_geometric_of_lt_one (by positivity : 0 ≤ q ^ 2)
      (pow_lt_one₀ hq0 hq (by decide))).mul_left q
    refine h.congr (fun k => ?_)
    ring
  have hpos : ∀ k : ℕ, 0 < 1 - q ^ (2 * k + 1) :=
    fun k => sub_pos.mpr (pow_lt_one₀ hq0 hq (by omega))
  have hl : Summable (fun k : ℕ => Real.log (1 - q ^ (2 * k + 1))) := by
    simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hp.neg
  exact Real.hasProd_of_hasSum_log hpos hl.hasSum

lemma eulerF_norm_pos (q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) : 0 < ‖eulerF (q : ℂ)‖ := by
  have hp : Summable (fun n : ℕ => q ^ (n + 1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hq0 hq).mul_right q
  have hpos : ∀ n : ℕ, 0 < 1 - q ^ (n + 1) := fun n => sub_pos.mpr (pow_lt_one₀ hq0 hq (by omega))
  have hl : Summable (fun n : ℕ => Real.log (1 - q ^ (n + 1))) := by
    simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hp.neg
  have hr := Real.hasProd_of_hasSum_log hpos hl.hasSum
  rw [(realEulerProd q hq0 hq).unique hr]
  exact Real.exp_pos _

lemma key (q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) :
    Real.exp (∑' k : ℕ, Real.log (1 - q ^ (2 * k + 1))) = ∏' n : ℕ, (1 + q ^ (n + 1))⁻¹ := by
  set L := ∑' k : ℕ, Real.log (1 - q ^ (2 * k + 1))
  have hc := (odd_hasProd q hq0 hq).map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal
  have he : ∏' k : ℕ, (1 - (q : ℂ) ^ (2 * k + 1)) = ((Real.exp L : ℝ) : ℂ) := by
    simpa [Function.comp_def] using hc.tprod_eq
  have hqn : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq
  have hs := euler_split (q : ℂ) hqn
  rw [he] at hs
  have hn := congrArg norm hs
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    euler_plus_real q hq0 hq] at hn
  have hpos : 0 < ‖eulerF ((q : ℂ) ^ 2)‖ := by
    have h := eulerF_norm_pos (q ^ 2) (sq_nonneg q) (pow_lt_one₀ hq0 hq (by decide))
    rwa [Complex.ofReal_pow] at h
  exact mul_right_cancel₀ hpos.ne' hn

end A292824Work

open A292824Work in
theorem OMA.solution : type_of% @OMA.S_oeis_a292824.main := by
  have hq0 : 0 ≤ Real.exp (-Real.pi) := (Real.exp_pos _).le
  have hq1 : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  rw [A081362Proof.series_product, ← key _ hq0 hq1, ← (odd_hasProd _ hq0 hq1).tprod_eq]
  apply tprod_congr
  intro k
  rw [← Real.exp_nat_mul]
  congr 2
  push_cast
  ring
