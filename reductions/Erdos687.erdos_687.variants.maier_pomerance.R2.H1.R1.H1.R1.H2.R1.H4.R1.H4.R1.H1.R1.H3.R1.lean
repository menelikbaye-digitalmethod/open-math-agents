import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @carterleffen

/-!
# Mean discrepancy on moving short intervals

The interval form of the Bombieri–Vinogradov estimate and a lower bound for
prime counts in intervals of logarithmic relative length supply the sieve level.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∀ A : ℝ, 0 < A → ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
  ∀ V : ℝ, 0 ≤ V → V ≤ R →
  let J := Nat.primesLE ⌊R + V⌋₊ \ Nat.primesLE ⌊R⌋₊
  let L := ⌊R ^ ((1 : ℝ) / 4)⌋₊
  ∃ M : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 L, ∀ u : ℕ, u < q → u.Coprime q →
    |((J.filter fun p => p % q = u).card : ℝ) - (J.card : ℝ) / q.totient| ≤ M q) ∧
    (∑ q ∈ Finset.Icc 1 L, M q) ≤ c * R / (Real.log R) ^ A

def H2 : Prop := ∀ A : ℝ, 0 < A → ∀ᶠ R : ℝ in atTop,
  ∀ V : ℝ, R / (Real.log R) ^ A ≤ V → V ≤ R →
  V / (4 * Real.log R) ≤ ((Nat.primesLE ⌊R + V⌋₊ \ Nat.primesLE ⌊R⌋₊).card : ℝ)

private lemma level_bound {C K : ℝ} (hK : 0 < K) :
    ∀ᶠ w : ℝ in atTop, ∀ (R : ℝ) (Q m : ℕ), 0 < Q → 0 < m →
    (Q : ℝ) ≤ w^(2*C) → (m : ℝ) ≤ exp (K*(log w)^3) →
    exp (w^((1:ℝ)/4)*log w) ≤ R → Q*m^480024 ≤ ⌊R^((1:ℝ)/4)⌋₊ := by
  have hpoly := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : 0 < (1:ℝ)/4)).bound
    (by positivity : 0 < 1/(8*480024*K))
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/4)).eventually (eventually_ge_atTop (16*C))
  filter_upwards [hpoly,ht,eventually_ge_atTop (3:ℝ)] with w he ht hw
  intro R Q m hQ hm hq hm' hR
  have hw0 : 0 < w := by linarith
  have hl : 0 < log w := Real.log_pos (by linarith)
  have hw' : 0 < w^((1:ℝ)/4) := Real.rpow_pos_of_pos hw0 _
  simp only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (log w)), abs_of_pos hw'] at he
  have ha : (log w)^2 * (8*480024*K) ≤ w^((1:ℝ)/4) := by
    apply (le_div_iff₀ (by positivity : 0 < 8*480024*K)).1
    linarith only [show (1/(8*480024*K))*(w^((1:ℝ)/4)) = w^((1:ℝ)/4)/(8*480024*K) by ring,he]
  have ht' : 2*C+480024*K*(log w)^2 ≤ w^((1:ℝ)/4)/4 := by linarith
  have hRp : 0 < R := (Real.exp_pos _).trans_le hR
  have hq' := Real.log_le_log (by exact_mod_cast hQ : 0 < (Q:ℝ)) hq
  have hm'' := Real.log_le_log (by exact_mod_cast hm : 0 < (m:ℝ)) hm'
  have hR' := Real.log_le_log (Real.exp_pos _) hR
  rw [Real.log_rpow hw0] at hq'
  rw [Real.log_exp] at hm'' hR'
  apply (Nat.le_floor_iff (Real.rpow_nonneg hRp.le _)).2
  apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hRp _)).1
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hRp]
  push_cast
  calc
    _ ≤ (2*C + 480024*K*(log w)^2) * log w := by linarith only [hq',hm'']
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right ht' hl.le,hR']

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 C K x hC hK hx
  let a : ℝ := 8*C+41
  let b : ℝ := 16*C+51
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  obtain ⟨c,hc,hbv⟩ := h1 b hb
  have hh := h2 a ha
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (hbv.and hh)
  have hthreshold : ∀ᶠ w : ℝ in atTop, 3 ≤ w ∧ R₀ ≤ w ∧ 1 ≤ log w ∧
      K ≤ log w ∧ 16/x ≤ log w ∧ 4000*c ≤ log w := by
    filter_upwards [eventually_ge_atTop (3:ℝ),eventually_ge_atTop R₀,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop K),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16/x)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4000*c))] with w h1 h2 h3 h4 h5 h6
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  obtain ⟨W,hW⟩ := eventually_atTop.mp (hthreshold.and (level_bound (C:=C) hK))
  refine ⟨max 3 W, le_max_left _ _, ?_⟩
  intro w hw m R V hm hm' hR hV hV' Q hQ hQ'
  obtain ⟨⟨hw3,hwR,hlw,hKlog,hxlog,hclog⟩,hlevel⟩ := hW w ((le_max_right _ _).trans hw)
  have hw0 : 0 < w := by linarith
  have hRp : 0 < R := (Real.exp_pos _).trans_le hR
  have hlogR := Real.log_le_log (Real.exp_pos _) hR
  rw [Real.log_exp] at hlogR
  have hquart : 1 ≤ w^((1:ℝ)/4) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlog : log w ≤ log R := by nlinarith only [hlogR,mul_le_mul_of_nonneg_right hquart (by linarith : 0 ≤ log w)]
  have hquart' : w^((1:ℝ)/4) ≤ log R := by nlinarith only [hlogR,mul_le_mul_of_nonneg_left hlw (by positivity : 0 ≤ w^((1:ℝ)/4))]
  have hRw : w ≤ R := (Real.log_le_log_iff hw0 hRp).1 hlog
  have hL1 := hlw.trans hlog
  have hL : 0 < log R := by linarith
  have hpow (u : ℝ) (hu : 0 ≤ u) : w^u ≤ (log R)^(4*u) := by
    calc
      w^u = (w^((1:ℝ)/4))^(4*u) := by rw [← Real.rpow_mul hw0.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hquart' (by linarith)
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 := Real.log_le_log hmpos hm'
  rw [Real.log_exp] at hm1
  have hm2 : log m ≤ (log R)^4 := by
    calc
      _ ≤ K*(log w)^3 := hm1
      _ ≤ (log R)*(log R)^3 := mul_le_mul (hKlog.trans hlog) (by gcongr) (by positivity) hL.le
      _ = _ := by ring
  have hm3 : (log m)^2 ≤ (log R)^(8:ℝ) := by
    calc
      (log m)^2 ≤ ((log R)^4)^2 := by
        gcongr
      _ = _ := by norm_num [← pow_mul]
  have qbd : (Q:ℝ) ≤ (log R)^(8*C) := by
    rw [show 8*C = 4*(2*C) by ring]
    exact hQ'.trans (hpow (2*C) (by linarith))
  have dlt : 16/x*w^(2*C+10) ≤ (log R)^a := by
    calc
      _ ≤ log R*(log R)^(4*(2*C+10)) := mul_le_mul (hxlog.trans hlog)
        (hpow _ (by linarith)) (by positivity) hL.le
      _ = _ := by
        conv_lhs => lhs; rw [← Real.rpow_one (log R)]
        rw [← Real.rpow_add hL]
        congr 1
        dsimp [a]
        ring
  have hLen : R/(log R)^a ≤ V := by
    have hp : 0 < w^(2*C+10) := by positivity
    have hv := (le_div_iff₀ hRp).1 hV
    calc
      _ ≤ R/(16/x*w^(2*C+10)) := div_le_div_of_nonneg_left hRp.le (by positivity) dlt
      _ = (x/(16*w^(2*C+10)))*R := by field_simp
      _ ≤ V := hv
  have hVp : 0 < V := (div_pos hRp (Real.rpow_pos_of_pos hL _)).trans_le hLen
  have hvu : V ≤ R := by
    have hh := (div_le_iff₀ hRp).1 hV'
    have hd := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ w) (by linarith : -(2*C+10) ≤ 0)
    linarith only [hh,mul_le_mul_of_nonneg_right hd hRp.le]
  obtain ⟨hvmajor,hvcount⟩ := hR₀ R (hwR.trans hRw)
  obtain ⟨M,hM,hB⟩ := hvmajor V hVp.le hvu
  have hN := hvcount V hLen hvu
  let J := Nat.primesLE ⌊R+V⌋₊ \ Nat.primesLE ⌊R⌋₊
  refine ⟨⌊R^((1:ℝ)/4)⌋₊, M, hlevel R Q m hQ (by omega) hQ' hm' hR, hM, hB.trans ?_⟩
  have hlm : 0 < log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hqpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  apply (le_div_iff₀ (by positivity : 0 < 1000*(log m)^2)).2
  apply (le_div_iff₀ hqpos).2
  apply le_trans _ hN
  apply (le_div_iff₀ (by positivity : 0 < 4*log R)).2
  apply le_trans _ hLen
  have hkey : (4000*c) * ((Q:ℝ)*(log m)^2) * log R * (log R)^a ≤ (log R)^b := by
    calc
      _ ≤ (log R)*((log R)^(8*C)*(log R)^(8:ℝ)) * log R * (log R)^a := by
        gcongr
        exact hclog.trans hlog
      _ = _ := by
        conv_lhs => lhs; lhs; lhs; rw [← Real.rpow_one (log R)]
        conv_lhs => lhs; rhs; rw [← Real.rpow_one (log R)]
        simp only [← Real.rpow_add hL]
        congr 1
        dsimp [a,b]
        ring
  have ha' := Real.rpow_pos_of_pos hL a
  have hb' := Real.rpow_pos_of_pos hL b
  apply (le_div_iff₀ ha').2
  field_simp
  linarith only [hkey]

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
