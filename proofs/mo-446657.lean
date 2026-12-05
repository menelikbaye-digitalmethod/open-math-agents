import OMAStatements.S_mo_446657

open OMA.S_mo_446657
open Set Real

private theorem scaleConcave (k θ : ℝ) (hk : 1 < k) (hθ : θ < π/2) :
    StrictConcaveOn ℝ (Icc 0 θ) (fun x => arctan (k * tan x)) := by
  have ht (x : ℝ) (hx : x ∈ Icc 0 θ) : x ∈ Ioo (-(π/2)) (π/2) :=
    ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) hx.1, hx.2.trans_lt hθ⟩
  have hd (x : ℝ) (hx : x ∈ Icc 0 θ) :
      HasDerivAt (fun x => arctan (k * tan x))
        (k*(1+tan x^2)/(1+k^2*tan x^2)) x := by
    have hc := (Real.cos_pos_of_mem_Ioo (ht x hx)).ne'
    have hsec : 1 / cos x ^ 2 = 1 + tan x ^ 2 := by
      have hh := Real.inv_one_add_tan_sq hc
      have hh' := congrArg (fun y : ℝ => y⁻¹) hh
      simpa only [one_div, inv_inv] using hh'.symm
    convert ((Real.hasDerivAt_tan hc).const_mul k).arctan using 1
    rw [hsec, mul_pow]
    ring
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 θ)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(hd x (Ioo_subset_Icc_self hx)).deriv, (hd y (Ioo_subset_Icc_self hy)).deriv]
  have hx' := ht x (Ioo_subset_Icc_self hx)
  have hy' := ht y (Ioo_subset_Icc_self hy)
  have hzero : (0 : ℝ) ∈ Ioo (-(π/2)) (π/2) := by
    constructor <;> linarith [Real.pi_pos]
  have hxpos : 0 < tan x := by
    simpa using Real.strictMonoOn_tan hzero hx' hx.1
  have hlt : tan x < tan y := Real.strictMonoOn_tan hx' hy' hxy
  have hsq : tan x ^ 2 < tan y ^ 2 := by nlinarith
  have hkpos : 0 < k := by linarith
  have hk2 : 1 < k^2 := by nlinarith
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hp := mul_pos (mul_pos hkpos (sub_pos.mpr hk2)) (sub_pos.mpr hsq)
  nlinarith only [hp]

private theorem offset_lt (R r s : ℝ) (hr : 0 < r) (hrR : r < R)
    (hs : s ∈ Ioo (0 : ℝ) 1) : offset r s < offset R s := by
  have hR := hr.trans hrR
  let k := R/r
  let θ := arctan (1/R)
  have hk : 1 < k := (one_lt_div hr).2 hrR
  have hθ : 0 < θ := Real.arctan_pos.mpr (by positivity)
  have hθ' : θ < π/2 := Real.arctan_lt_pi_div_two _
  have hf := scaleConcave k θ hk hθ'
  have hChord := hf.2 (x := θ) (y := 0)
    ⟨hθ.le, le_rfl⟩ ⟨le_rfl, hθ.le⟩ hθ.ne' hs.1 (sub_pos.mpr hs.2) (by ring)
  have harg : k * tan θ = 1/r := by
    dsimp [k, θ]
    rw [Real.tan_arctan]
    field_simp
  have hChord' : s * arctan (1/r) < arctan (k * tan (s*θ)) := by
    simpa only [smul_eq_mul, mul_zero, add_zero, Real.tan_zero, Real.arctan_zero, harg]
      using hChord
  have hpos : 0 < s * arctan (1/r) := mul_pos hs.1 (Real.arctan_pos.mpr (by positivity))
  have hl : s * arctan (1/r) < π/2 :=
    hChord'.trans (Real.arctan_lt_pi_div_two _)
  have hTan := Real.strictMonoOn_tan
    (show s * arctan (1/r) ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos], hl⟩)
    (Real.arctan_mem_Ioo _) hChord'
  rw [Real.tan_arctan] at hTan
  unfold offset
  calc
    r * tan (s * arctan (1/r)) < r * (k * tan (s*θ)) := mul_lt_mul_of_pos_left hTan hr
    _ = R * tan (s * arctan (1/R)) := by
      dsimp [k, θ]
      field_simp

private theorem edge_interior (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    edge t ∈ Ioo (-1 : ℝ) 1 := by
  let R := sqrt (2 : ℝ)
  let θ := arctan (1/R)
  have hR : 0 < R := by dsimp [R]; positivity
  have hθ : 0 < θ := Real.arctan_pos.mpr (by positivity)
  have hθ' : θ < π/2 := Real.arctan_lt_pi_div_two _
  have hlo : -θ < t*θ := by simpa using mul_lt_mul_of_pos_right ht.1 hθ
  have hhi : t*θ < θ := by simpa using mul_lt_mul_of_pos_right ht.2 hθ
  have hbelow : -(π/2) < -θ := by linarith
  have hleft : -θ ∈ Ioo (-(π/2)) (π/2) := ⟨hbelow, by linarith [Real.pi_pos]⟩
  have hmid : t*θ ∈ Ioo (-(π/2)) (π/2) := ⟨hbelow.trans hlo, hhi.trans hθ'⟩
  have hright : θ ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith [Real.pi_pos], hθ'⟩
  have hLo := mul_lt_mul_of_pos_left (Real.strictMonoOn_tan hleft hmid hlo) hR
  have hHi := mul_lt_mul_of_pos_left (Real.strictMonoOn_tan hmid hright hhi) hR
  have hOne : R * tan θ = 1 := by
    dsimp [θ]
    rw [Real.tan_arctan]
    field_simp
  rw [Real.tan_neg, mul_neg, hOne] at hLo
  rw [hOne] at hHi
  exact ⟨hLo, hHi⟩

theorem OMA.solution : type_of% @OMA.S_mo_446657.main := by
  refine ⟨offset_lt, ?_⟩
  intro s t hs ht ⟨y,z,hy,hz,hrow,_⟩
  have hzi := edge_interior t ht
  rw [← hz] at hzi
  have haz : |z| < 1 := abs_lt.mpr hzi
  have hzsq : z^2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg z]
  have hr : 0 < sqrt (1+z^2) := by positivity
  have hR : sqrt (1+z^2) < sqrt 2 := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hstrict := offset_lt (sqrt 2) (sqrt (1+z^2)) s hr hR hs
  rw [← hrow, hy] at hstrict
  exact (lt_irrefl _ hstrict)
