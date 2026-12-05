import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1 of step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2
-- Credit: @carterleffen

/-!
# Geometric regularity and local inverse-variance box bounds

Split the compact exceptional set into a non-regular geometric defect of arbitrarily small
B-squared reciprocal mass and a regular part whose bin-multiplicity boxes lie inside the
enlarged compact envelope and satisfy the local inverse-variance rational covering bound.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∀ k δ : ℝ, 3≤k → 0<δ →
 ∃ c α x₁ : ℝ, 1≤c ∧ 0<α ∧ α≤1/400 ∧ 0<x₁ ∧ x₁≤1 ∧ 800*c*x₁≤1 ∧
 ∀ L0 : ℝ, 0≤L0 → ∀ x : ℝ, 0<x → x≤x₁ → ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2; let B := L/log w
  let Q := Nat.primesLE ⌊w⌋₊; let P := Nat.primesLE ⌊z⌋₊ \ Q
  let D := fun s : Finset ℕ => ∏ p∈s,(p:ℝ)
  let g := fun s => log (Y/D s)/log w+2-1/100; let e := fun p : ℕ => log p/log w
  let T := P.powerset.filter fun s => ∀ p∈s, Even (s.filter (p≤·)).card →
    max (2*e p) (e p+2)≤g (s.filter (p≤·))
  let M := ⌈log (z/w)/log (1+x)⌉₊; let δl := log (z/w)/(M:ℝ)
  let lab := fun p : ℕ => min (M-1) (⌈log ((p:ℝ)/w)/δl⌉₊-1)
  let Reg := T.filter fun u => g u≤k ∧ (u.card:ℝ)≤c*log B ∧
    (∀ p∈u, Even (u.filter (p≤·)).card → max (2*e p) (e p+2)+20*c*x<g (u.filter (p≤·))) ∧
    (∃ p∈u, z^α≤w*exp ((lab p:ℝ)*δl) ∧ w*exp ((lab p:ℝ)*δl)≤z^((1:ℝ)/100)) ∧
    (∀ p∈u, (w^((1:ℝ)/4)≤e p ∨ (e p≤L0 ∧ g (u.filter (p<·))≤L0+2)) →
      (u.filter (fun q => lab q=lab p)).card=1)
  B^2*(∑ u∈(T.filter (fun u => g u≤k))\Reg,(D u)⁻¹)≤δ

def H2 : Prop := ∀ k ε τ c α : ℝ, 3≤k → 0<ε → 0<τ → 1≤c → 0<α → α≤1/400 →
 ∃ L0 C : ℝ, 0≤L0 ∧ 0≤C ∧ ∃ N : ℕ, ∃ x₂ : ℝ, 0<x₂ ∧ x₂≤1 ∧
 ∀ x : ℝ, 0<x → x≤x₂ → 800*c*x≤1 → ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2; let B := L/log w
  let Q := Nat.primesLE ⌊w⌋₊; let P := Nat.primesLE ⌊z⌋₊ \ Q
  let μ := Y*(∏ p∈Q,(1-(p:ℝ)⁻¹)); let D := fun s : Finset ℕ => ∏ p∈s,(p:ℝ)
  let g := fun s => log (Y/D s)/log w+2-1/100; let e := fun p : ℕ => log p/log w
  let T := P.powerset.filter fun s => ∀ p∈s, Even (s.filter (p≤·)).card →
    max (2*e p) (e p+2)≤g (s.filter (p≤·))
  let M := ⌈log (z/w)/log (1+x)⌉₊; let δl := log (z/w)/(M:ℝ)
  let lab := fun p : ℕ => min (M-1) (⌈log ((p:ℝ)/w)/δl⌉₊-1)
  let Reg := T.filter fun u => g u≤k ∧ (u.card:ℝ)≤c*log B ∧
    (∀ p∈u, Even (u.filter (p≤·)).card → max (2*e p) (e p+2)+20*c*x<g (u.filter (p≤·))) ∧
    (∃ p∈u, z^α≤w*exp ((lab p:ℝ)*δl) ∧ w*exp ((lab p:ℝ)*δl)≤z^((1:ℝ)/100)) ∧
    (∀ p∈u, (w^((1:ℝ)/4)≤e p ∨ (e p≤L0 ∧ g (u.filter (p<·))≤L0+2)) →
      (u.filter (fun q => lab q=lab p)).card=1)
  ∀ a : ℕ → ℕ,
  let al := fun (r : ℚ) (p : ℕ) => (r.den:ZMod p)*(a p:ZMod p)=(r.num:ZMod p)
  let ht := fun (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2)
  let err := fun u : Finset ℕ => ε < |(((Icc 1 Y).filter fun n =>
    (∀ p∈u,n≡a p [MOD p]) ∧ ∀ p∈Q,¬n≡a p [MOD p]).card:ℝ)/(μ/D u)-1|
  ∀ t : Multiset ℕ, (∃ u∈Reg, u.val.map lab=t) →
  ∃ Vt : Finset ℚ, Vt.card≤N ∧ (∀ r∈Vt, ht r) ∧
    (∑ u∈Reg.filter (fun u => u.val.map lab=t ∧
        ¬(∃ r∈Vt, ∀ p∈u, C<e p → al r p) ∧ err u),(D u)⁻¹) ≤
      τ*(∑ v∈P.powerset.filter (fun v => v.val.map lab=t),(D v)⁻¹)

lemma log_le_rpow_div_self {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    Real.log L ≤ L ^ p / p := by
  have h1 : Real.log (L ^ p) ≤ L ^ p - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL p)
  rw [Real.log_rpow hL] at h1
  rw [le_div_iff₀ hp]
  linarith

lemma eventual_scale :
    ∀ᶠ z : ℝ in atTop,
      let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2; let B := L/log w
      1 < w ∧ w < z ∧ 0 < Y ∧ 1 ≤ log w ∧ log B ≤ 2 * log w := by
  let L₀ : ℝ := max (max 16 ((64 : ℝ) ^ 4)) ((64 * Real.exp 4) ^ 2)
  rw [Filter.eventually_atTop]
  refine ⟨Real.exp L₀, fun z hz => ?_⟩
  dsimp only
  set L : ℝ := log z
  set Y : ℕ := ⌊z^2/L^2⌋₊
  set w : ℝ := L/(log L)^2
  set B : ℝ := L/log w
  have hL_ge : L₀ ≤ L := by
    have h1 := log_le_log (exp_pos L₀) hz
    rwa [log_exp] at h1
  have hL16 : 16 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
  have hL64 : (64 : ℝ)^4 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
  have hLW : (64 * exp 4)^2 ≤ L := (le_max_right _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hz_pos : 0 < z := lt_of_lt_of_le (exp_pos L₀) hz
  have hz_ge : 2 * L^2 ≤ z := by
    have hsum := sum_le_exp_of_nonneg hL_pos.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [exp_log hz_pos] at hsum
    have hL3 : 2 * L^2 ≤ L^3 / 6 := by nlinarith
    have hnn : 0 ≤ 1 + L + L^2 / 2 := by positivity
    linarith
  have hlogL1 : 1 ≤ log L := by
    have h1 : exp 1 ≤ L := by linarith [exp_one_lt_d9]
    simpa [log_exp] using log_le_log (exp_pos 1) h1
  have hlogL_pos : 0 < log L := by linarith
  have hlogL8 : log L ≤ 8 * L^((1:ℝ)/8) := by
    have h := log_le_rpow_div_self hL_pos (by norm_num : (0:ℝ) < 1/8)
    linarith [show L^((1:ℝ)/8) / ((1:ℝ)/8) = 8 * L^((1:ℝ)/8) by ring]
  have hw_ge_rpow : L^((3:ℝ)/4) / 64 ≤ w := by
    dsimp [w]
    have hsq : (log L)^2 ≤ 64 * L^((1:ℝ)/4) := by
      have h1 := pow_le_pow_left₀ hlogL_pos.le hlogL8 2
      have h2 : (8 * L^((1:ℝ)/8))^2 = 64 * (L^((1:ℝ)/8))^2 := by ring
      have h3 : (L^((1:ℝ)/8))^2 = L^((1:ℝ)/4) := by
        rw [← rpow_natCast, ← rpow_mul hL_pos.le]; congr 1; norm_num
      linarith
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hlogL_pos)]
    have hmul : L^((3:ℝ)/4) * L^((1:ℝ)/4) = L := by rw [← rpow_add hL_pos]; norm_num
    have hstep := mul_le_mul_of_nonneg_left hsq (rpow_pos_of_pos hL_pos ((3:ℝ)/4)).le
    nlinarith
  have hw_ge_e4 : exp 4 ≤ w := by
    have h1 : 64 * exp 4 ≤ L^((1:ℝ)/2) := by
      rw [← sqrt_eq_rpow]
      calc 64 * exp 4 = sqrt ((64 * exp 4)^2) := (sqrt_sq (by positivity)).symm
        _ ≤ sqrt L := sqrt_le_sqrt hLW
    have h2 : L^((1:ℝ)/2) ≤ L^((3:ℝ)/4) := rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  have hw1 : 1 < w := by
    have : (1:ℝ) < exp 4 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by norm_num)
    linarith
  have hw_le_L : w ≤ L := div_le_self hL_pos.le (by nlinarith)
  have hw_lt_z : w < z := by nlinarith
  have hY_pos : 0 < Y := by
    have h1 : 1 ≤ z^2 / L^2 := by
      rw [one_le_div (sq_pos_of_pos hL_pos)]
      nlinarith
    exact Nat.floor_pos.mpr h1
  have hlw4 : 4 ≤ log w := by
    simpa [log_exp] using log_le_log (exp_pos 4) hw_ge_e4
  have hlw1 : 1 ≤ log w := by linarith
  have hlw_pos : 0 < log w := by linarith
  have hhalf_logL : (1/2 : ℝ) * log L ≤ log w := by
    have h1 : log (L^((3:ℝ)/4) / 64) ≤ log w := log_le_log (by positivity) hw_ge_rpow
    rw [log_div (by positivity) (by norm_num), log_rpow hL_pos] at h1
    have h2 : 4 * log 64 ≤ log L := by
      have := log_le_log (by positivity) hL64
      rw [log_pow] at this; push_cast at this; linarith
    linarith
  have hB_pos : 0 < B := div_pos hL_pos hlw_pos
  have hB_le_L : B ≤ L := div_le_self hL_pos.le hlw1
  have hlogB : log B ≤ 2 * log w := by
    have h1 : log B ≤ log L := log_le_log hB_pos hB_le_L
    linarith
  exact ⟨hw1, hw_lt_z, hY_pos, hlw1, hlogB⟩

lemma lab_mono_and_bound {w z x : ℝ} (hw : 1 < w) (hwz : w < z) (hx : 0 < x) :
    let M := ⌈log (z/w)/log (1+x)⌉₊
    let δl := log (z/w)/(M:ℝ)
    let lab := fun p : ℕ => min (M-1) (⌈log ((p:ℝ)/w)/δl⌉₊-1)
    let P := Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊
    0 < δl ∧ δl ≤ x ∧
    (∀ p∈P, ∀ q∈P, p ≤ q → lab p ≤ lab q) ∧
    (∀ p∈P, ∀ q∈P, lab p = lab q → |log (p:ℝ) - log (q:ℝ)| ≤ δl) := by
  intro M δl lab P
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hzw1 : 1 < z / w := (one_lt_div hw0).mpr hwz
  have hlogzw : 0 < log (z / w) := log_pos hzw1
  have hlog1x : 0 < log (1 + x) := log_pos (by linarith)
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (div_pos hlogzw hlog1x)
  have hMr_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hδl_pos : 0 < δl := div_pos hlogzw hMr_pos
  have hδl_le_log : δl ≤ log (1 + x) := by
    dsimp [δl]
    rw [div_le_iff₀ hMr_pos]
    have h1 := Nat.le_ceil (log (z / w) / log (1 + x))
    rw [div_le_iff₀ hlog1x] at h1
    linarith
  have hδl_le_x : δl ≤ x := hδl_le_log.trans (by linarith [log_le_sub_one_of_pos (show 0 < 1 + x by linarith)])
  have hP_bounds : ∀ p ∈ P, w < (p : ℝ) ∧ (p : ℝ) ≤ z := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
    have hpp := (Nat.mem_primesLE.mp hp1).2
    have hple : p ≤ ⌊z⌋₊ := (Nat.mem_primesLE.mp hp1).1
    have hpgt : ¬ p ≤ ⌊w⌋₊ := fun h => hp2 (Nat.mem_primesLE.mpr ⟨h, hpp⟩)
    have hlt : ⌊w⌋₊ < p := by omega
    refine ⟨?_, (Nat.le_floor_iff hz0.le).mp hple⟩
    have h1 : (⌊w⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlt
    have h2 : w < (⌊w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one w
    linarith
  have hmono : ∀ p ∈ P, ∀ q ∈ P, p ≤ q → lab p ≤ lab q := by
    intro p hp q hq hpq
    have hp0 : (0 : ℝ) < p := hw0.trans (hP_bounds p hp).1
    have hdiv : (p : ℝ) / w ≤ (q : ℝ) / w := div_le_div_of_nonneg_right (by exact_mod_cast hpq) hw0.le
    have hlog : log ((p : ℝ) / w) ≤ log ((q : ℝ) / w) := log_le_log (div_pos hp0 hw0) hdiv
    have hq' : log ((p : ℝ) / w) / δl ≤ log ((q : ℝ) / w) / δl := div_le_div_of_nonneg_right hlog hδl_pos.le
    exact min_le_min_left (M - 1) (Nat.sub_le_sub_right (Nat.ceil_mono hq') 1)
  have hinterval : ∀ p ∈ P, (lab p : ℝ) * δl < log ((p : ℝ) / w) ∧ log ((p : ℝ) / w) ≤ ((lab p : ℝ) + 1) * δl := by
    intro p hp
    obtain ⟨hwp, hpz⟩ := hP_bounds p hp
    have h1 : 1 < (p : ℝ) / w := (one_lt_div hw0).mpr hwp
    have h2 : (p : ℝ) / w ≤ z / w := div_le_div_of_nonneg_right hpz hw0.le
    have hlp : 0 < log ((p : ℝ) / w) := log_pos h1
    have hlp_le : log ((p : ℝ) / w) ≤ log (z / w) := log_le_log (by linarith) h2
    have hratio_pos : 0 < log ((p : ℝ) / w) / δl := div_pos hlp hδl_pos
    have hratio_le : log ((p : ℝ) / w) / δl ≤ (M : ℝ) := by
      rw [div_le_iff₀ hδl_pos]
      have hMδ : (M : ℝ) * δl = log (z / w) := by dsimp [δl]; field_simp [hMr_pos.ne']
      linarith
    set c : ℕ := ⌈log ((p : ℝ) / w) / δl⌉₊
    have hc_pos : 1 ≤ c := Nat.ceil_pos.mpr hratio_pos
    have hc_le : c ≤ M := Nat.ceil_le.mpr hratio_le
    have hlab_eq : lab p = c - 1 := Nat.min_eq_right (by omega)
    have hlo : (c - 1 : ℝ) < log ((p : ℝ) / w) / δl := by
      have := Nat.ceil_lt_add_one hratio_pos.le
      dsimp only [c]
      linarith
    have hhi : log ((p : ℝ) / w) / δl ≤ (c : ℝ) := Nat.le_ceil _
    have hcast : ((lab p : ℝ)) = (c : ℝ) - 1 := by
      rw [hlab_eq, Nat.cast_sub hc_pos, Nat.cast_one]
    rw [hcast]
    constructor
    · exact (lt_div_iff₀ hδl_pos).mp hlo
    · have : (c : ℝ) - 1 + 1 = (c : ℝ) := by ring
      rw [this]
      exact (div_le_iff₀ hδl_pos).mp hhi
  have hdiff : ∀ p ∈ P, ∀ q ∈ P, lab p = lab q → |log (p : ℝ) - log (q : ℝ)| ≤ δl := by
    intro p hp q hq heq
    have hp0 : (0 : ℝ) < p := hw0.trans (hP_bounds p hp).1
    have hq0 : (0 : ℝ) < q := hw0.trans (hP_bounds q hq).1
    have h1 := hinterval p hp
    have h2 := hinterval q hq
    rw [heq] at h1
    have hsub : log (p : ℝ) - log (q : ℝ) = log ((p : ℝ) / w) - log ((q : ℝ) / w) := by
      rw [log_div hp0.ne' hw0.ne', log_div hq0.ne' hw0.ne']; ring
    rw [hsub, abs_le]
    constructor <;> linarith
  exact ⟨hδl_pos, hδl_le_x, hmono, hdiff⟩

lemma sorted_map_eq_of_multiset_eq {u v : Finset ℕ} {lab : ℕ → ℕ}
    (hP_mono : ∀ p ∈ u ∪ v, ∀ q ∈ u ∪ v, p ≤ q → lab p ≤ lab q)
    (ht : u.val.map lab = v.val.map lab) :
    (u.sort (· ≥ ·)).map lab = (v.sort (· ≥ ·)).map lab := by
  set lu := u.sort (· ≥ ·)
  set lv := v.sort (· ≥ ·)
  have hpu' : (lu.map lab).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    have ha : lu[i] ∈ u := (Finset.mem_sort (r := (· ≥ ·))).mp (List.getElem_mem hi)
    have hb : lu[j] ∈ u := (Finset.mem_sort (r := (· ≥ ·))).mp (List.getElem_mem hj)
    have hge : lu[i] ≥ lu[j] := (List.pairwise_iff_getElem.mp (u.pairwise_sort (· ≥ ·))) i j hi hj hij
    exact hP_mono _ (mem_union_left _ hb) _ (mem_union_left _ ha) hge
  have hpv' : (lv.map lab).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    have ha : lv[i] ∈ v := (Finset.mem_sort (r := (· ≥ ·))).mp (List.getElem_mem hi)
    have hb : lv[j] ∈ v := (Finset.mem_sort (r := (· ≥ ·))).mp (List.getElem_mem hj)
    have hge : lv[i] ≥ lv[j] := (List.pairwise_iff_getElem.mp (v.pairwise_sort (· ≥ ·))) i j hi hj hij
    exact hP_mono _ (mem_union_right _ hb) _ (mem_union_right _ ha) hge
  have hperm : (lu.map lab).Perm (lv.map lab) := by
    rw [← Multiset.coe_eq_coe]
    have hcu : (lu : Multiset ℕ) = u.val := Finset.sort_eq u (· ≥ ·)
    have hcv : (lv : Multiset ℕ) = v.val := Finset.sort_eq v (· ≥ ·)
    calc ((lu.map lab : List ℕ) : Multiset ℕ) = (lu : Multiset ℕ).map lab := by simp
      _ = u.val.map lab := by rw [hcu]
      _ = v.val.map lab := ht
      _ = (lv : Multiset ℕ).map lab := by rw [hcv]
      _ = ((lv.map lab : List ℕ) : Multiset ℕ) := by simp
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hpu' hpv'

lemma sort_filter_ge_eq_take {s : Finset ℕ} {i : ℕ}
    (hi : i < (s.sort (· ≥ ·)).length) :
    (s.filter ((s.sort (· ≥ ·))[i] ≤ ·)).val = ((s.sort (· ≥ ·)).take (i + 1) : Multiset ℕ) := by
  set l := s.sort (· ≥ ·)
  have hnd : l.Nodup := s.sort_nodup (· ≥ ·)
  have hpw : l.Pairwise (· ≥ ·) := s.pairwise_sort (· ≥ ·)
  have hlt : l.Pairwise (· > ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have hge := (List.pairwise_iff_getElem.mp hpw) a b ha hb hab
    have hne : l[a] ≠ l[b] := fun h => by
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hfin : (⟨a, ha⟩ : Fin l.length) = ⟨b, hb⟩ := hinj h
      simp at hfin; omega
    omega
  have hnd_take : (l.take (i + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
  have hnd_filt : (s.filter (l[i] ≤ ·)).val.Nodup := (s.filter _).nodup
  rw [Multiset.ext]
  intro x
  have hiff : x ∈ (s.filter (l[i] ≤ ·)).val ↔ x ∈ ((l.take (i + 1) : List ℕ) : Multiset ℕ) := by
    simp only [Finset.mem_val, Finset.mem_filter, Multiset.mem_coe, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨hxs, hle⟩
      have hxl : x ∈ l := (Finset.mem_sort (r := (· ≥ ·))).mpr hxs
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxl
      refine ⟨j, ?_, rfl⟩
      by_contra hnot
      have hij : i < j := by omega
      have hgt : l[i] > l[j] := (List.pairwise_iff_getElem.mp hlt) i j hi hj hij
      omega
    · rintro ⟨j, hj, rfl⟩
      have hj' : j < l.length := by omega
      refine ⟨(Finset.mem_sort (r := (· ≥ ·))).mp (List.getElem_mem hj'), ?_⟩
      by_cases hji : j = i
      · subst hji; exact le_refl _
      · have hlt' : j < i := by omega
        exact le_of_lt ((List.pairwise_iff_getElem.mp hlt) j i hj' hi hlt')
  by_cases hx : x ∈ (s.filter (l[i] ≤ ·)).val
  · have hx2 : x ∈ ((l.take (i + 1) : List ℕ) : Multiset ℕ) := hiff.mp hx
    rw [Multiset.count_eq_one_of_mem hnd_filt hx,
        Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr hnd_take) hx2]
  · have hx2 : x ∉ ((l.take (i + 1) : List ℕ) : Multiset ℕ) := fun h => hx (hiff.mpr h)
    rw [Multiset.count_eq_zero.mpr hx, Multiset.count_eq_zero.mpr hx2]

lemma box_subset_Z {k c x z : ℝ} (hc : 1 ≤ c) (hx : 0 < x) (h800 : 800 * c * x ≤ 1)
    (hw : 1 < log z / (log (log z))^2)
    (hwz : log z / (log (log z))^2 < z)
    (hY : 0 < ⌊z^2 / (log z)^2⌋₊)
    (hlw1 : 1 ≤ log (log z / (log (log z))^2))
    (hlogB : log (log z / log (log z / (log (log z))^2)) ≤ 2 * log (log z / (log (log z))^2)) :
    let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2; let B := L/log w
    let Q := Nat.primesLE ⌊w⌋₊; let P := Nat.primesLE ⌊z⌋₊ \ Q
    let D := fun s : Finset ℕ => ∏ p∈s,(p:ℝ)
    let g := fun s => log (Y/D s)/log w+2-1/100; let e := fun p : ℕ => log p/log w
    let T := P.powerset.filter fun s => ∀ p∈s, Even (s.filter (p≤·)).card →
      max (2*e p) (e p+2)≤g (s.filter (p≤·))
    let M := ⌈log (z/w)/log (1+x)⌉₊; let δl := log (z/w)/(M:ℝ)
    let lab := fun p : ℕ => min (M-1) (⌈log ((p:ℝ)/w)/δl⌉₊-1)
    ∀ u ∈ T, g u ≤ k → (u.card : ℝ) ≤ c * log B →
      (∀ p ∈ u, Even (u.filter (p ≤ ·)).card → max (2*e p) (e p + 2) + 20*c*x < g (u.filter (p ≤ ·))) →
      ∀ v ∈ P.powerset, v.val.map lab = u.val.map lab →
      v ∈ T.filter (fun s => g s ≤ k + 1) := by
  intro L Y w B Q P D g e T M δl lab u hu hgk hucard hclear v hvP hvt
  have hlw : 0 < log w := by linarith
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY
  have huP : u ⊆ P := mem_powerset.mp (mem_filter.mp hu).1
  have hvP' : v ⊆ P := mem_powerset.mp hvP
  obtain ⟨hδl_pos, hδl_le_x, hmono, hdiff⟩ := lab_mono_and_bound hw hwz hx
  have hP_pos : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) := by
    intro p hp
    have hpp := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
    exact_mod_cast hpp.pos
  have hlab_eq : (u.sort (· ≥ ·)).map lab = (v.sort (· ≥ ·)).map lab := by
    refine sorted_map_eq_of_multiset_eq ?_ hvt.symm
    intro p hp q hq hpq
    have hpP : p ∈ P := by rcases mem_union.mp hp with h | h; exact huP h; exact hvP' h
    have hqP : q ∈ P := by rcases mem_union.mp hq with h | h; exact huP h; exact hvP' h
    exact hmono p hpP q hqP hpq
  set lu := u.sort (· ≥ ·)
  set lv := v.sort (· ≥ ·)
  have hlen : lu.length = lv.length := by
    have := congrArg List.length hlab_eq
    simpa only [List.length_map] using this
  have hlu_len : lu.length = u.card := Finset.length_sort (· ≥ ·)
  have hstep_e : ∀ j : ℕ, (hj : j < lu.length) →
      |e (lu[j]) - e (lv[j]'(hlen ▸ hj))| ≤ δl / log w := by
    intro j hj
    have hpu : lu[j] ∈ P := huP ((Finset.mem_sort (r := (· ≥ ·))).mp (List.getElem_mem hj))
    have hpv : lv[j]'(hlen ▸ hj) ∈ P := hvP' ((Finset.mem_sort (r := (· ≥ ·))).mp (List.getElem_mem (hlen ▸ hj)))
    have hlj : lab (lu[j]) = lab (lv[j]'(hlen ▸ hj)) := by
      have := congrArg (fun l => l[j]?) hlab_eq
      simp [hj, hlen ▸ hj] at this
      exact this
    have hd := hdiff _ hpu _ hpv hlj
    dsimp [e]
    rw [← sub_div, abs_div, abs_of_pos hlw]
    exact div_le_div_of_nonneg_right hd hlw.le
  have hg_eq : ∀ s ⊆ P, g s = log (Y : ℝ) / log w + 2 - 1/100 - ∑ p ∈ s, e p := by
    intro s hs
    have hD_pos : 0 < D s := Finset.prod_pos fun p hp => hP_pos p (hs hp)
    have hlogD : log (D s) = ∑ p ∈ s, log (p : ℝ) := by
      dsimp [D]; exact log_prod fun p hp => (hP_pos p (hs hp)).ne'
    dsimp [g, e]
    rw [log_div hY_pos.ne' hD_pos.ne', hlogD, sub_div, Finset.sum_div]
    ring
  have hpref_diff : ∀ m : ℕ, m ≤ lu.length →
      |(∑ p ∈ (lu.take m).toFinset, e p) - (∑ p ∈ (lv.take m).toFinset, e p)| ≤ (m : ℝ) * (δl / log w) := by
    intro m hm
    have hndu : (lu.take m).Nodup := (u.sort_nodup (· ≥ ·)).sublist (List.take_sublist _ _)
    have hndv : (lv.take m).Nodup := (v.sort_nodup (· ≥ ·)).sublist (List.take_sublist _ _)
    have hsu : ∑ p ∈ (lu.take m).toFinset, e p = ((lu.take m).map e).sum := by
      rw [List.sum_toFinset _ hndu]
    have hsv : ∑ p ∈ (lv.take m).toFinset, e p = ((lv.take m).map e).sum := by
      rw [List.sum_toFinset _ hndv]
    rw [hsu, hsv]
    have hmain : ∀ m' : ℕ, m' ≤ lu.length →
        |((lu.take m').map e).sum - ((lv.take m').map e).sum| ≤ (m' : ℝ) * (δl / log w) := by
      intro m'
      induction m' with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega),
            List.map_append, List.map_append, List.sum_append, List.sum_append,
            List.map_singleton, List.sum_singleton, List.map_singleton, List.sum_singleton]
        have h1 : (((lu.take n).map e).sum + e lu[n]) - (((lv.take n).map e).sum + e lv[n]) =
            (((lu.take n).map e).sum - ((lv.take n).map e).sum) + (e lu[n] - e lv[n]) := by ring
        rw [h1]
        have htri := abs_add_le (((lu.take n).map e).sum - ((lv.take n).map e).sum) (e lu[n] - e lv[n])
        have hih := ih (by omega)
        have hst := hstep_e n (by omega)
        push_cast
        linarith
    exact hmain m hm
  have hΔ : (u.card : ℝ) * (δl / log w) ≤ 2 * c * x := by
    have h1 : (u.card : ℝ) * (δl / log w) ≤ (c * log B) * (x / log w) := by
      have hlogB_nn : 0 ≤ c * log B := by
        have huc0 : (0 : ℝ) ≤ (u.card : ℝ) := Nat.cast_nonneg _
        linarith
      refine mul_le_mul hucard (div_le_div_of_nonneg_right hδl_le_x hlw.le) (by positivity) hlogB_nn
    have h2 : log B / log w ≤ 2 := (div_le_iff₀ hlw).mpr hlogB
    have h3 : (c * log B) * (x / log w) = c * x * (log B / log w) := by ring
    rw [h3] at h1
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) hx.le]
  have hvT : v ∈ T := by
    refine mem_filter.mpr ⟨hvP, ?_⟩
    intro p hpv heven
    have hplv : p ∈ lv := (Finset.mem_sort (r := (· ≥ ·))).mpr hpv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hplv
    have hidx_u : idx < lu.length := hlen.symm ▸ hidx
    set q := lu[idx]'hidx_u
    have hqu : q ∈ u := (Finset.mem_sort (r := (· ≥ ·))).mp (List.getElem_mem hidx_u)
    have hvf : (v.filter (lv[idx] ≤ ·)).val = ((lv.take (idx + 1) : List ℕ) : Multiset ℕ) :=
      sort_filter_ge_eq_take hidx
    have huf : (u.filter (q ≤ ·)).val = ((lu.take (idx + 1) : List ℕ) : Multiset ℕ) :=
      sort_filter_ge_eq_take hidx_u
    have hcard_eq : (u.filter (q ≤ ·)).card = (v.filter (lv[idx] ≤ ·)).card := by
      change (u.filter (q ≤ ·)).val.card = (v.filter (lv[idx] ≤ ·)).val.card
      rw [huf, hvf, Multiset.coe_card, Multiset.coe_card, List.length_take, List.length_take, hlen]
    have heven_u : Even (u.filter (q ≤ ·)).card := hcard_eq ▸ heven
    have hcl := hclear q hqu heven_u
    have huf_eq : u.filter (q ≤ ·) = (lu.take (idx + 1)).toFinset := by
      ext a; rw [← Finset.mem_val, huf, Multiset.mem_coe, List.mem_toFinset]
    have hvf_eq : v.filter (lv[idx] ≤ ·) = (lv.take (idx + 1)).toFinset := by
      ext a; rw [← Finset.mem_val, hvf, Multiset.mem_coe, List.mem_toFinset]
    have hgd := hpref_diff (idx + 1) (by omega)
    rw [← huf_eq, ← hvf_eq] at hgd
    have hgdiff : |g (u.filter (q ≤ ·)) - g (v.filter (lv[idx] ≤ ·))| ≤ 2 * c * x := by
      rw [hg_eq _ ((filter_subset _ _).trans huP), hg_eq _ ((filter_subset _ _).trans hvP')]
      have hsub : (log (Y : ℝ) / log w + 2 - 1/100 - ∑ a ∈ u.filter (q ≤ ·), e a) -
          (log (Y : ℝ) / log w + 2 - 1/100 - ∑ a ∈ v.filter (lv[idx] ≤ ·), e a) =
          -((∑ a ∈ u.filter (q ≤ ·), e a) - (∑ a ∈ v.filter (lv[idx] ≤ ·), e a)) := by ring
      rw [hsub, abs_neg]
      have hle_card : ((idx + 1 : ℕ) : ℝ) ≤ (u.card : ℝ) := by exact_mod_cast (show idx + 1 ≤ u.card by omega)
      exact hgd.trans ((mul_le_mul_of_nonneg_right hle_card (by positivity)).trans hΔ)
    have hed := hstep_e idx hidx_u
    have hed_le : δl / log w ≤ c * x := by
      have h1 : δl / log w ≤ δl := div_le_self hδl_pos.le hlw1
      have hδx : δl ≤ x := hδl_le_x
      have h2 : x ≤ c * x := by nlinarith
      linarith
    have hmax_diff : max (2 * e lv[idx]) (e lv[idx] + 2) ≤ max (2 * e q) (e q + 2) + 2 * c * x := by
      have hab := abs_le.mp hed
      apply max_le
      · have h2e : 2 * e lv[idx] ≤ 2 * e q + 2 * c * x := by linarith
        linarith [le_max_left (2 * e q) (e q + 2)]
      · have h1e : e lv[idx] + 2 ≤ e q + 2 + 2 * c * x := by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) hx.le]
        linarith [le_max_right (2 * e q) (e q + 2)]
    have hgab := abs_le.mp hgdiff
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) hx.le]
  refine mem_filter.mpr ⟨hvT, ?_⟩
  have huf_full : (lu.take lu.length).toFinset = u := by
    rw [List.take_length]; ext a; simp [lu]
  have hvf_full : (lv.take lu.length).toFinset = v := by
    rw [hlen, List.take_length]; ext a; simp [lv]
  have hgd := hpref_diff lu.length (le_refl _)
  rw [huf_full, hvf_full, hlu_len] at hgd
  have hgdiff : |g u - g v| ≤ 2 * c * x := by
    rw [hg_eq u huP, hg_eq v hvP']
    have hsub : (log (Y : ℝ) / log w + 2 - 1/100 - ∑ a ∈ u, e a) -
        (log (Y : ℝ) / log w + 2 - 1/100 - ∑ a ∈ v, e a) =
        -((∑ a ∈ u, e a) - (∑ a ∈ v, e a)) := by ring
    rw [hsub, abs_neg]
    exact hgd.trans hΔ
  have hgab := abs_le.mp hgdiff
  linarith

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro hreg hbox k ε δ τ hk hε hδ hτ
  obtain ⟨c, α, x₁, hc, hα, hα400, hx₁, hx₁1, h800₁, hReg⟩ := hreg k δ hk hδ
  obtain ⟨L0, C, hL0, hC, N, x₂, hx₂, hx₂1, hBox⟩ := hbox k ε τ c α hk hε hτ hc hα hα400
  let x₀ := min x₁ x₂
  have hx₀ : 0 < x₀ := lt_min hx₁ hx₂
  refine ⟨C, hC, N, x₀, hx₀, ?_⟩
  intro x hx hxx₀
  have hxx₁ : x ≤ x₁ := hxx₀.trans (min_le_left _ _)
  have hxx₂ : x ≤ x₂ := hxx₀.trans (min_le_right _ _)
  have h800 : 800 * c * x ≤ 1 := by
    have : 800 * c * x ≤ 800 * c * x₁ := by nlinarith
    linarith
  filter_upwards [hReg L0 hL0 x hx hxx₁, hBox x hx hxx₂ h800, eventual_scale] with z hregz hboxz hsc
  dsimp only at hregz hboxz hsc ⊢
  obtain ⟨hw, hwz, hY, hlw1, hlogB⟩ := hsc
  intro a
  set L := log z; set Y := ⌊z^2/L^2⌋₊; set w := L/(log L)^2; set B := L/log w
  set Q := Nat.primesLE ⌊w⌋₊; set P := Nat.primesLE ⌊z⌋₊ \ Q
  set μ := Y*(∏ p∈Q,(1-(p:ℝ)⁻¹)); set D := fun s : Finset ℕ => ∏ p∈s,(p:ℝ)
  set g := fun s => log (Y/D s)/log w+2-1/100; set e := fun p : ℕ => log p/log w
  set T := P.powerset.filter fun s => ∀ p∈s, Even (s.filter (p≤·)).card →
    max (2*e p) (e p+2)≤g (s.filter (p≤·))
  set M := ⌈log (z/w)/log (1+x)⌉₊; set δl := log (z/w)/(M:ℝ)
  set lab := fun p : ℕ => min (M-1) (⌈log ((p:ℝ)/w)/δl⌉₊-1)
  set al := fun (r : ℚ) (p : ℕ) => (r.den:ZMod p)*(a p:ZMod p)=(r.num:ZMod p)
  set ht := fun (r : ℚ) => (r.den:ℝ)≤w^C ∧ |(r.num:ℝ)|≤Y*w^(C+2)
  set err := fun u : Finset ℕ => ε < |(((Icc 1 Y).filter fun n =>
    (∀ p∈u,n≡a p [MOD p]) ∧ ∀ p∈Q,¬n≡a p [MOD p]).card:ℝ)/(μ/D u)-1|
  set Reg := T.filter fun u => g u≤k ∧ (u.card:ℝ)≤c*log B ∧
    (∀ p∈u, Even (u.filter (p≤·)).card → max (2*e p) (e p+2)+20*c*x<g (u.filter (p≤·))) ∧
    (∃ p∈u, z^α≤w*exp ((lab p:ℝ)*δl) ∧ w*exp ((lab p:ℝ)*δl)≤z^((1:ℝ)/100)) ∧
    (∀ p∈u, (w^((1:ℝ)/4)≤e p ∨ (e p≤L0 ∧ g (u.filter (p<·))≤L0+2)) →
      (u.filter (fun q => lab q=lab p)).card=1)
  have hchoose : ∀ t : Multiset ℕ, ∃ Vt : Finset ℚ, Vt.card ≤ N ∧ (∀ r ∈ Vt, ht r) ∧
      ((∃ u ∈ Reg, u.val.map lab = t) →
        (∑ u ∈ Reg.filter (fun u => u.val.map lab = t ∧
            ¬(∃ r ∈ Vt, ∀ p ∈ u, C < e p → al r p) ∧ err u), (D u)⁻¹) ≤
          τ * (∑ v ∈ P.powerset.filter (fun v => v.val.map lab = t), (D v)⁻¹)) := by
    intro t
    by_cases ht_ex : ∃ u ∈ Reg, u.val.map lab = t
    · obtain ⟨Vt, hcard, hht, hmass⟩ := hboxz a t ht_ex
      exact ⟨Vt, hcard, hht, fun _ => hmass⟩
    · exact ⟨∅, by simp, by simp, fun h => False.elim (ht_ex h)⟩
  choose V hVcard hVht hVmass using hchoose
  refine ⟨V, fun t => ⟨hVcard t, hVht t⟩, ?_⟩
  set Qr := fun u : Finset ℕ => ∃ r ∈ V (u.val.map lab), ∀ p ∈ u, C < e p → al r p
  set A := T.filter fun u => ¬Qr u ∧ g u ≤ k ∧ err u
  set G := A ∩ Reg
  refine ⟨G, inter_subset_left, ?_, ?_⟩
  · have hsub : A \ G ⊆ (T.filter (fun u => g u ≤ k)) \ Reg := by
      intro u hu
      obtain ⟨huA, huG⟩ := mem_sdiff.mp hu
      obtain ⟨huT, _, hgk, _⟩ := mem_filter.mp huA
      have huR : u ∉ Reg := fun hr => huG (mem_inter.mpr ⟨huA, hr⟩)
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨huT, hgk⟩, huR⟩
    have hnn : ∀ u, 0 ≤ (D u)⁻¹ := fun u => by dsimp [D]; positivity
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hnn u)
    exact (mul_le_mul_of_nonneg_left hle (sq_nonneg B)).trans hregz
  · set Z := T.filter (fun u => g u ≤ k + 1)
    intro t
    by_cases hne : (G.filter (fun u => u.val.map lab = t)).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      obtain ⟨hu₀G, hu₀t⟩ := mem_filter.mp hu₀
      have hu₀R : u₀ ∈ Reg := (mem_inter.mp hu₀G).2
      have hGsub : G.filter (fun u => u.val.map lab = t) ⊆
          Reg.filter (fun u => u.val.map lab = t ∧ ¬(∃ r ∈ V t, ∀ p ∈ u, C < e p → al r p) ∧ err u) := by
        intro u hu
        obtain ⟨huG, hut⟩ := mem_filter.mp hu
        obtain ⟨huA, huR⟩ := mem_inter.mp huG
        obtain ⟨_, hnQr, _, herr⟩ := mem_filter.mp huA
        refine mem_filter.mpr ⟨huR, hut, ?_, herr⟩
        rwa [← hut]
      have hBoxSub : P.powerset.filter (fun v => v.val.map lab = t) ⊆
          Z.filter (fun v => v.val.map lab = t) := by
        intro v hv
        obtain ⟨hvP, hvt⟩ := mem_filter.mp hv
        obtain ⟨hu₀T, hgk, hucard, hclear, _, _⟩ := mem_filter.mp hu₀R
        have hvZ := box_subset_Z hc hx h800 hw hwz hY hlw1 hlogB u₀ hu₀T hgk hucard hclear
          v hvP (hvt.trans hu₀t.symm)
        exact mem_filter.mpr ⟨hvZ, hvt⟩
      have hnn : ∀ u, 0 ≤ (D u)⁻¹ := fun u => by dsimp [D]; positivity
      have h1 := sum_le_sum_of_subset_of_nonneg hGsub (fun u _ _ => hnn u)
      have h2 := hVmass t ⟨u₀, hu₀R, hu₀t⟩
      have h3 := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hBoxSub (fun u _ _ => hnn u)) hτ.le
      exact (h1.trans h2).trans h3
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      have hnn : ∀ u, 0 ≤ (D u)⁻¹ := fun u => by dsimp [D]; positivity
      exact mul_nonneg hτ.le (Finset.sum_nonneg fun u _ => hnn u)

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
