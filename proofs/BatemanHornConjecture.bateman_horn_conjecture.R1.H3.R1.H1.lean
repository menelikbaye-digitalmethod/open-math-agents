import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1

-- Credit: @Oceanswave

/-!
# Proof of `BatemanHornConjecture.bateman_horn_conjecture.R1.H3.R1.H1`

We prove:
1. Every `f` satisfying `BunyakovskyCondition f` has `0 < f.natDegree`, so `DegreesProduct polys > 0`.
2. If `polys` is nonempty and not a single linear polynomial, then either `2 ≤ polys.card` or
   `polys = {f}` with `2 ≤ f.natDegree` and `f.coeff 0 ≠ 0` (if `f.coeff 0 = 0`, `X ∣ f` forces
   `f.natDegree = 1` by irreducibility).
3. As `x : ℝ → ∞`, `(⌊x⌋₊ : ℝ) ~ x` and `Real.log (⌊x⌋₊ : ℝ) ~ Real.log x`, transferring the
   discrete `N : ℕ` asymptotic to `CountSimultaneousPrimes polys x` via `IsEquivalent.comp_tendsto`.
-/

open Polynomial Asymptotics Filter Topology BatemanHornConjecture

private lemma natDegree_pos_of_bunyakovsky {f : ℤ[X]} (hf : BunyakovskyCondition f) :
    0 < f.natDegree :=
  Polynomial.natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num) hf.1)

private lemma coeff_zero_ne_zero_of_irreducible_deg_ge_two {f : ℤ[X]}
    (hirr : Irreducible f) (hdeg : 2 ≤ f.natDegree) : f.coeff 0 ≠ 0 := by
  intro h0
  have hdvd : (Polynomial.X : ℤ[X]) ∣ f := Polynomial.X_dvd_iff.mpr h0
  obtain ⟨g, hg⟩ := hdvd
  rcases hirr.isUnit_or_isUnit hg with hX | hgU
  · exact Polynomial.not_isUnit_X hX
  · have hg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hgU
    have hX0 : (Polynomial.X : ℤ[X]) ≠ 0 := Polynomial.X_ne_zero
    have hgne : g ≠ 0 := hgU.ne_zero
    have hdeg' : f.natDegree = 1 := by
      rw [hg, Polynomial.natDegree_mul hX0 hgne, Polynomial.natDegree_X, hg0]
    omega

private lemma floor_isEquivalent_id :
    (fun x : ℝ => (⌊x⌋₊ : ℝ)) ~[atTop] (fun x : ℝ => x) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hlo : Tendsto (fun x : ℝ => 1 - 1 / x) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id)
    rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlt : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    show 1 - 1 / x ≤ (⌊x⌋₊ : ℝ) / x
    rw [show 1 - 1 / x = (x - 1) / x by field_simp]
    exact div_le_div_of_nonneg_right hlt.le hx0.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    show (⌊x⌋₊ : ℝ) / x ≤ 1
    exact (div_le_one hx0).mpr (Nat.floor_le hx0.le)

private lemma log_floor_isEquivalent_log :
    (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ)) ~[atTop] (fun x : ℝ => Real.log x) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hlo : Tendsto (fun x : ℝ => 1 - Real.log 2 / Real.log x) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub
      (tendsto_const_nhds (x := Real.log 2).div_atTop Real.tendsto_log_atTop)
    simpa only [sub_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hfl_ge : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
      have h1 : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      linarith
    have hlog_le : Real.log (x / 2) ≤ Real.log (⌊x⌋₊ : ℝ) :=
      Real.log_le_log (by positivity) hfl_ge
    rw [Real.log_div hx0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlog_le
    show 1 - Real.log 2 / Real.log x ≤ Real.log (⌊x⌋₊ : ℝ) / Real.log x
    rw [show 1 - Real.log 2 / Real.log x = (Real.log x - Real.log 2) / Real.log x by field_simp]
    exact div_le_div_of_nonneg_right hlog_le hlogx.le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hfl_pos : 0 < (⌊x⌋₊ : ℝ) := by
      have h1 : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      linarith
    show Real.log (⌊x⌋₊ : ℝ) / Real.log x ≤ 1
    exact (div_le_one hlogx).mpr (Real.log_le_log hfl_pos (Nat.floor_le hx0.le))

theorem OMA.solution : OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1.H1 := by
  intro polys hne hb hnotlin
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold DegreesProduct
    exact Finset.prod_pos fun f hf => natDegree_pos_of_bunyakovsky (hb f hf)
  · rcases lt_or_ge polys.card 2 with hcard | hcard
    · right
      have h1 : polys.card = 1 := by
        have hpos : 0 < polys.card := Finset.card_pos.mpr hne
        omega
      obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp h1
      have hbf := hb f (Finset.mem_singleton_self f)
      have hdeg_pos := natDegree_pos_of_bunyakovsky hbf
      have hdeg_ne1 : f.natDegree ≠ 1 := fun hd => hnotlin ⟨f, rfl, hd⟩
      have hdeg2 : 2 ≤ f.natDegree := by omega
      exact ⟨f, rfl, hdeg2, coeff_zero_ne_zero_of_irreducible_deg_ge_two hbf.2.1 hdeg2⟩
    · exact Or.inl hcard
  · intro C _ hdisc
    have hcomp := hdisc.comp_tendsto (tendsto_nat_floor_atTop (α := ℝ))
    have hnum : (fun x : ℝ => C / (DegreesProduct polys : ℝ) * (⌊x⌋₊ : ℝ)) ~[atTop]
        (fun x : ℝ => C / (DegreesProduct polys : ℝ) * x) :=
      (IsEquivalent.refl (u := fun _ : ℝ => C / (DegreesProduct polys : ℝ))).mul floor_isEquivalent_id
    have hden : (fun x : ℝ => (Real.log (⌊x⌋₊ : ℝ)) ^ polys.card) ~[atTop]
        (fun x : ℝ => (Real.log x) ^ polys.card) :=
      log_floor_isEquivalent_log.pow polys.card
    have hrhs := hnum.div hden
    unfold CountSimultaneousPrimes
    exact hcomp.trans hrhs
