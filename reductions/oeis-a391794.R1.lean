import OMAStatements.S_oeis_a391794

/-! Reduction for Alejandro Radišić's cubic partition cutoff. H1 is a finite integer coefficient bound, obtained from parity and a largest-part injection. H2 contains only estimates on the ordinary and cubic partition functions, independently known from the classical expansions of Hardy–Ramanujan and Mauth. -/
namespace OMA.R_oeis_a391794_R1
open Filter Asymptotics Real
open scoped Topology
noncomputable section

private theorem numeric {a b c d p s K : ℝ} (hb : 0 < b) (hs : 0 < s) (hk : 0 < K)
  (h : |2*a-(b-c)| ≤ 2*|b-2*c+d| + 16*(p+1))
  (hc : |(b-c)/b - π/(2*s)| ≤ K/s^2)
  (hd : |b-2*c+d| ≤ K*b/s^2) (hp : p+1 ≤ K*b/s^2) :
    |a/(π/4*b/s) - 1| ≤ (38*K/π)/s := by
  have h0 : |2*a-(b-c)| ≤ 18*K*b/s^2 := calc
    _ ≤ 2*|b-2*c+d| + 16*(p+1) := h
    _ ≤ 2*(K*b/s^2) + 16*(K*b/s^2) := by gcongr
    _ = _ := by ring
  have hx := div_le_div_of_nonneg_right h0 hb.le
  have id1 : |(2*a-(b-c))/b| ≤ 18*K/s^2 := by
    rw [abs_div,abs_of_pos hb]
    calc
      _ ≤ _ := hx
      _ = _ := by field_simp <;> ring
  have h1 := abs_add_le ((2*a-(b-c))/b) ((b-c)/b-π/(2*s))
  have h2 : |2*a/b-π/(2*s)| ≤ 19*K/s^2 := by
    rw [show (2*a-(b-c))/b+((b-c)/b-π/(2*s))=2*a/b-π/(2*s) by ring] at h1
    calc
      _ ≤ _ := h1
      _ ≤ 18*K/s^2 + K/s^2 := add_le_add id1 hc
      _ = _ := by ring
  have hpπ := Real.pi_pos
  rw [show a/(π/4*b/s)-1=(2*a/b-π/(2*s))*(2*s/π) by field_simp;ring,
    abs_mul,abs_of_pos (by positivity : 0<2*s/π)]
  calc
    _ ≤ (19*K/s^2)*(2*s/π) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by field_simp <;> ring

private theorem log_close {v : ℝ} (h : |v-1| ≤ 1/2) : |Real.log v| ≤ 2*|v-1| := by
  have h' : |1-v| < 1 := by rw [abs_sub_comm]; linarith
  have H := Real.abs_log_sub_add_sum_range_le h' 0
  simp only [Finset.sum_range_zero,zero_add,sub_sub_cancel,zero_add,pow_one] at H
  rw [abs_sub_comm 1 v] at H
  apply H.trans
  apply (div_le_iff₀ (show 0<1-|v-1| by linarith)).mpr
  nlinarith [mul_nonneg (abs_nonneg (v-1)) (show 0≤1-2*|v-1| by linarith)]

def H1 : Prop :=
  let geom : ℕ → PowerSeries ℤ := fun m => PowerSeries.mk fun n => if m ∣ n then 1 else 0
  let ordPart : ℕ → ℤ := fun n => PowerSeries.coeff n (∏ k ∈ Finset.range n, geom (k+1))
  ∀ a b : ℕ → ℤ, (∀ n : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  PowerSeries.coeff n (∑ k ∈ Finset.range (2*M+1),
    (-1 : PowerSeries ℤ)^k * ∏ j ∈ Finset.range k,(geom (j+2)*geom (2*j+2))) = a n) → (∀ n : ℕ,
  b n = PowerSeries.coeff n (∏ k ∈ Finset.range n,(geom (k+1)*geom (2*k+2)))) → ∀ n : ℕ, 2 ≤ n →
  |2*a n-(b n-b (n-1))| ≤ 2*|b n-2*b (n-1)+b (n-2)| + 16*(ordPart n+1)

def H2 : Prop :=
  let geom : ℕ → PowerSeries ℤ := fun m => PowerSeries.mk fun n => if m ∣ n then 1 else 0
  let ordPart : ℕ → ℤ := fun n => PowerSeries.coeff n (∏ k ∈ Finset.range n, geom (k+1))
  ∀ b : ℕ → ℤ, (∀ n : ℕ,
  b n = PowerSeries.coeff n (∏ k ∈ Finset.range n,(geom (k+1)*geom (2*k+2)))) → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
  0 < (b n : ℝ) ∧
  |Real.log (b n) - (π * √(n:ℝ) - 5/4*Real.log n - Real.log 8)| ≤ K / √(n:ℝ) ∧
  |((b n:ℝ) - b (n-1))/(b n:ℝ) - π/(2*√(n:ℝ))| ≤ K / n ∧
  |(b n:ℝ) - 2*b (n-1) + b (n-2)| ≤ K*(b n:ℝ)/n ∧
  ((ordPart n:ℝ)+1) ≤ K*(b n:ℝ)/n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391794.main := by
  intro comb analytic
  dsimp only
  intro a b ha hb
  let geom : ℕ → PowerSeries ℤ := fun m => PowerSeries.mk fun n => if m ∣ n then 1 else 0
  let ordPart : ℕ → ℤ := fun n => PowerSeries.coeff n (∏ k ∈ Finset.range n, geom (k+1))
  obtain ⟨K,hK,hB⟩ := analytic b hb
  let M : ℝ := 38*K/π
  let v := fun n : ℕ => (a n:ℝ)/(π/4*(b n:ℝ)/√(n:ℝ))
  have ns : Tendsto (fun n:ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have sm : Tendsto (fun n:ℕ => M/√(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ns
  have hV : ∀ᶠ n : ℕ in atTop, |v n - 1| ≤ M/√(n:ℝ) := by
    filter_upwards [hB,eventually_ge_atTop 2] with n H hn
    obtain ⟨B,_,hc,hd,hp⟩ := H
    have pos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have e := comb a b ha hb n hn
    change |2*a n-(b n-b (n-1))| ≤ 2*|b n-2*b (n-1)+b (n-2)|+16*(ordPart n+1) at e
    have er : |2*(a n:ℝ)-((b n:ℝ)-b (n-1))| ≤
        2*|(b n:ℝ)-2*b (n-1)+b (n-2)|+16*((ordPart n:ℝ)+1) := by exact_mod_cast e
    apply numeric B (Real.sqrt_pos.2 pos) hK er
    all_goals rw [Real.sq_sqrt pos.le] <;> assumption
  have V : Tendsto v atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hV sm
  constructor
  · refine ⟨Real.log (π/4) - Real.log 8,?_⟩
    apply Asymptotics.IsBigO.of_bound (2*M+K)
    filter_upwards [hB,hV,sm.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
      eventually_ge_atTop 2] with n H h hn hl
    obtain ⟨B,LB,_⟩ := H
    have pos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have sp := Real.sqrt_pos.2 pos
    have L := log_close (h.trans hn.le)
    have vp : 0<v n := by linarith [(abs_le.mp (h.trans hn.le)).1]
    have tp : 0<π/4*(b n:ℝ)/√(n:ℝ) := by positivity
    have hpπ : 0<π/4 := by positivity
    have id0 : (a n:ℝ) = v n*(π/4*(b n:ℝ)/√(n:ℝ)) := by
      dsimp [v];field_simp
    have logId : Real.log (a n) = Real.log (v n)+Real.log (π/4)+Real.log (b n)-Real.log n/2 := by
      rw [id0,Real.log_mul vp.ne' tp.ne',Real.log_div (mul_pos hpπ B).ne' sp.ne',
        Real.log_mul hpπ.ne' B.ne',Real.log_sqrt pos.le]
      ring
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.rpow_neg pos.le,←Real.sqrt_eq_rpow,abs_of_pos (inv_pos.mpr sp)]
    rw [logId]
    rw [show Real.log (v n)+Real.log (π/4)+Real.log (b n)-Real.log n/2-
        (π*√(n:ℝ)-7/4*Real.log n+(Real.log (π/4)-Real.log 8)) =
        Real.log (v n)+(Real.log (b n)-(π*√(n:ℝ)-5/4*Real.log n-Real.log 8)) by ring]
    apply (abs_add_le _ _).trans
    rw [←div_eq_mul_inv]
    calc
      _ ≤ 2*(M/√(n:ℝ))+K/√(n:ℝ) := add_le_add (L.trans (mul_le_mul_of_nonneg_left h (by norm_num))) LB
      _ = _ := by ring
  · exact Asymptotics.isEquivalent_of_tendsto_one V
end
end OMA.R_oeis_a391794_R1
