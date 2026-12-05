import OMAStatements.S_arxiv_2008_08020

open Filter OMA.S_arxiv_2008_08020
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08020.main := by
  intro F hF p q hp hpq hd
  have rp : ∀ q p : ℕ, 0 < p → p < q → ∃ ds, cf ds 0 = (p : ℝ) / q := fun q => by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro p hp hpq
      let a := q / p; let r := q % p
      have ha : 1 ≤ a := Nat.div_pos hpq.le hp
      have hrp : r < p := Nat.mod_lt _ hp
      have hq : (q : ℝ) = a * p + r := by exact_mod_cast (by simpa [a, r, mul_comm, add_comm] using (Nat.mod_add_div q p).symm : q = a * p + r)
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      by_cases hr : r = 0
      · have ha2 : 2 ≤ a := by by_contra! h; have : q = a * p + r := (by simpa [a, r, mul_comm, add_comm] using (Nat.mod_add_div q p).symm); nlinarith
        refine ⟨[(a - 2, 0)], ?_⟩
        simp only [cf, Nat.cast_sub ha2, Nat.cast_ofNat, Nat.cast_zero, zero_add, add_zero, div_one]
        rw [show (a : ℝ) - 2 + 1 + 1 = a by ring]; have haR : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
        have hz : (r : ℝ) = 0 := by exact_mod_cast hr
        field_simp; linarith
      · let b := p / r; let s := p % r
        have hr0 : 0 < r := Nat.pos_of_ne_zero hr
        have hb : 1 ≤ b := Nat.div_pos hrp.le hr0
        have hp' : (p : ℝ) = b * r + s := by exact_mod_cast (by simpa [b, s, mul_comm, add_comm] using (Nat.mod_add_div p r).symm : p = b * r + s)
        have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
        have ⟨ds, hds⟩ : ∃ ds, cf ds 0 = (s : ℝ) / r :=
          if hs : s = 0 then ⟨[], by simp [cf, hs]⟩ else ih r (hrp.trans hpq) s (Nat.pos_of_ne_zero hs) (Nat.mod_lt _ hr0)
        refine ⟨(a - 1, b - 1) :: ds, ?_⟩
        simp only [cf, Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_one, sub_add_cancel, hds]
        have hi : (b : ℝ) + s / r = p / r := by field_simp; linarith
        rw [hi, one_div_div]; field_simp; linarith
  have pd (ds) : DifferentiableAt ℝ (cf ds) 0 ∧ 0 ≤ cf ds 0 := by
    induction ds with
    | nil => exact ⟨differentiableAt_id, le_rfl⟩
    | cons x ds ih =>
      have hb : 0 < (x.2 : ℝ) + 1 + cf ds 0 := by linarith [ih.2, Nat.cast_nonneg (α := ℝ) x.2]
      have ha : 0 < (x.1 : ℝ) + 1 + 1 / ((x.2 : ℝ) + 1 + cf ds 0) := by positivity
      exact ⟨(differentiableAt_const 1).div ((differentiableAt_const _).add ((differentiableAt_const 1).div ((differentiableAt_const _).add ih.1) hb.ne')) ha.ne', one_div_nonneg.2 ha.le⟩
  have cfa (ds es x) : cf (ds ++ es) x = cf ds (cf es x) := by induction ds <;> simp [cf, *]
  have cda (ds es x) : code (ds ++ es) x = code ds (code es x) := by induction ds <;> simp [code, *]
  have cl (ds) : ∃ c : ℝ, 0 < c ∧ ∀ y, code ds y - code ds 0 = c * y := by
    induction ds with
    | nil => exact ⟨1, one_pos, fun y => by simp [code]⟩
    | cons x ds ih =>
      have ⟨c, hc, h⟩ := ih
      refine ⟨c / denom (x.2 + 1) / denom (x.1 + 1), by
        have h1 : (0 : ℝ) < denom (x.2 + 1) := by unfold denom; positivity
        have h2 : (0 : ℝ) < denom (x.1 + 1) := by unfold denom; positivity
        positivity, fun y => ?_⟩
      simp only [code]; rw [← sub_div, add_sub_add_left_eq_sub, ← sub_div, add_sub_add_left_eq_sub, h]; ring
  have ⟨ds, hds⟩ := rp q p hp hpq
  have hcomp : DifferentiableAt ℝ (F ∘ cf ds) 0 := (hds ▸ hd).comp 0 (pd ds).1
  have ⟨c, hc, hlin⟩ := cl ds
  have sl (u : ℕ) (hu : u = 2 ∨ u = 3) :
      Tendsto (fun k : ℕ => slope (F ∘ cf ds) 0 (1 / ((u : ℝ) * 2 ^ k + 1))) atTop (𝓝 (c * (u * (6 - u) / 8))) := by
    have hp2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hi := hp2.inv_tendsto_atTop
    refine Tendsto.congr (fun k => ?_) (by simpa only [add_zero, sub_zero] using
      (((tendsto_const_nhds.add hi).mul (tendsto_const_nhds.sub hi)).div_const (8 : ℝ)).const_mul c)
    let d := u * 2 ^ k
    have hd1 : 1 ≤ d := Nat.succ_le_of_lt (by rcases hu with rfl | rfl <;> dsimp [d] <;> positivity)
    have hlog : Nat.log 2 d = k + 1 := Nat.log_eq_of_pow_le_of_lt_pow (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega))
      (by dsimp [d]; rw [pow_succ', pow_succ']; have : 0 < 2 ^ k := (by positivity); rcases hu with rfl | rfl <;> omega)
    have h1 : cf [(d - 1, 0)] 0 = 1 / ((d : ℝ) + 1) := by simp [cf, Nat.cast_sub hd1]
    have h2 : code [(d - 1, 0)] 0 = (bitsI d : ℝ) / denom d := by have : bitsII 1 = 0 := (by decide); simp [code, Nat.sub_add_cancel hd1, this]
    have hsub : d ≤ 3 * 2 ^ (k + 1) - 1 := by dsimp [d]; rw [pow_succ']; have : 0 < 2 ^ k := (by positivity); rcases hu with rfl | rfl <;> omega
    have h3 : ((d : ℝ) + 1) * (bitsI d / denom d) = ((u + ((2 : ℝ) ^ k)⁻¹) * (6 - u - ((2 : ℝ) ^ k)⁻¹)) / 8 := by
      unfold bitsI denom
      rw [hlog, Nat.cast_sub hsub, Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < 3 * 2 ^ (k + 1)))]
      push_cast [d]
      rw [show (2 : ℝ) ^ (2 * (k + 1) + 1) = ((2 : ℝ) ^ k) ^ 2 * 8 by rw [show 2 * (k + 1) + 1 = k * 2 + 3 by omega, pow_add, pow_mul]; norm_num, pow_succ']
      field_simp; ring
    have hcast : (d : ℝ) = u * 2 ^ k := by simp [d]
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, sub_zero, ← hcast, ← h1, ← cfa, hF, hF, cda, hlin, h2, h1]
    simp only [one_div, div_inv_eq_mul, Pi.inv_apply]; rw [← h3]; ring
  have tt (u : ℕ) (hu : 0 < u) : Tendsto (fun k : ℕ => 1 / ((u : ℝ) * 2 ^ k + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [one_div, Function.comp_def] using
      (tendsto_mul_add_inv_atTop_nhds_zero (u : ℝ) 1 (by exact_mod_cast hu.ne')).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)),
      Eventually.of_forall fun _ => by simp; positivity⟩
  have h2 := tendsto_nhds_unique (hcomp.hasDerivAt.tendsto_slope.comp (tt 2 (by decide))) (sl 2 (Or.inl rfl))
  have h3 := tendsto_nhds_unique (hcomp.hasDerivAt.tendsto_slope.comp (tt 3 (by decide))) (sl 3 (Or.inr rfl))
  norm_num at h2 h3; linarith
