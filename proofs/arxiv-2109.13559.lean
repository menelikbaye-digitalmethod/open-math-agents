import OMAStatements.S_arxiv_2109_13559

open OMA.S_arxiv_2109_13559 Set
namespace EscapeProof

private lemma mono {f v : ℝ → ℝ} {h : ℝ}
    (df : ∀ t ∈ Icc 0 h, HasDerivWithinAt f (v t) (Icc 0 h) t)
    (hv : ∀ t ∈ Icc 0 h, 0 ≤ v t) : MonotoneOn f (Icc 0 h) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
    (fun t ht => (df t ht).continuousWithinAt)
    (fun t ht => (df t (interior_subset ht)).mono interior_subset)
    (fun t ht => hv t (interior_subset ht))

end EscapeProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2109_13559.main) := by
  intro hall
  obtain ⟨Ω,hΩ,hall⟩ := hall 0 (-1) (by norm_num)
  let ω := Ω+4
  have hw : 4 < ω := by dsimp [ω]; linarith
  have hw0 : 0 < ω := by linarith
  let h : ℝ := 1/(2*ω)
  have hh : 0 < h := by dsimp [h]; positivity
  let M : ℝ := 8*ω
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨y,k,hy0,hk0,ode,_⟩ := hall ω (by dsimp [ω]; linarith) 0 M M
  let S := Icc 0 h
  let c := fun t : ℝ => k t+Real.sqrt ω*Real.sin (ω*t)
  let d := fun t : ℝ => Real.sqrt ω*Real.cos (ω*t)
  have der (t) (ht : t ∈ S) :
      HasDerivWithinAt y (c t*y t) S t ∧ HasDerivWithinAt k (d t*(y t)^2) S t := by
    obtain ⟨dy,dk⟩ := ode t ht.1
    constructor
    · apply (dy.mono Icc_subset_Ici_self).congr_deriv
      dsimp [feedback,c]; ring
    · apply (dk.mono Icc_subset_Ici_self).congr_deriv
      dsimp [d]; ring
  have h0 : (0:ℝ) ∈ S := ⟨le_rfl,hh.le⟩
  have h1 : h ∈ S := ⟨hh.le,le_rfl⟩
  have trig (t) (ht : t ∈ S) : 0 ≤ Real.sin (ω*t) ∧ 1 ≤ d t := by
    have hz := mul_nonneg hw0.le ht.1
    have hm : ω*t ≤ 1/2 := calc
      _ ≤ ω*h := mul_le_mul_of_nonneg_left ht.2 hw0.le
      _ = _ := by dsimp [h]; field_simp
    have hp := Real.pi_gt_three
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi hz (show Real.pi/3 ≤ Real.pi by linarith) (by linarith : ω*t ≤ Real.pi/3)
    rw [Real.cos_pi_div_three] at hc
    have hs : 2 ≤ Real.sqrt ω := (Real.le_sqrt (by norm_num) hw0.le).mpr (by nlinarith)
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hz (by linarith), by dsimp [d]; nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ Real.cos (ω*t))]⟩
  have km := EscapeProof.mono (fun t ht => (der t ht).2) (fun t ht =>
    mul_nonneg (le_trans zero_le_one (trig t ht).2) (sq_nonneg _))
  have kp (t) (ht : t ∈ S) : 0 < k t := by
    have hkt := km h0 ht ht.1
    linarith
  have cp (t) (ht : t ∈ S) : k t ≤ c t := by
    dsimp [c]; linarith [mul_nonneg (Real.sqrt_nonneg ω) (trig t ht).1]
  have ym := EscapeProof.mono (fun t ht => ((der t ht).1).pow 2) (fun t ht => by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    nlinarith [mul_nonneg ((kp _ ht).le.trans (cp _ ht)) (sq_nonneg (y t))])
  have yn (t) (ht : t ∈ S) : y t ≠ 0 := by
    have hyt := ym h0 ht ht.1
    intro he
    change y 0 ^ 2 ≤ y t ^ 2 at hyt
    rw [hy0,he] at hyt
    nlinarith [sq_pos_of_pos hM]
  have yp (t) (ht : t ∈ S) : 0 < y t := by
    by_contra! hy
    have sub : Icc 0 t ⊆ S := Icc_subset_Icc_right ht.2
    have con : ContinuousOn y (Icc 0 t) := (fun u hu => (der u (sub hu)).1.continuousWithinAt.mono sub)
    obtain ⟨u,hu,hu0⟩ := intermediate_value_Icc' ht.1 con (show 0 ∈ Icc (y t) (y 0) from ⟨hy,hy0 ▸ hM.le⟩)
    exact yn u (sub hu) hu0
  -- Each of the two positive states drives the growth of the other one.
  let F : ℝ → ℝ := -(y⁻¹+k⁻¹+id)
  have df (t) (ht : t ∈ S) : HasDerivWithinAt F
      (-(-(c t*y t)/(y t)^2+ -(d t*(y t)^2)/(k t)^2+1)) S t := by
    have dy := (der t ht).1.inv (yn t ht)
    have dk := (der t ht).2.inv (kp t ht).ne'
    exact ((dy.add dk).add (hasDerivWithinAt_id t S)).neg
  have fm := EscapeProof.mono df (fun t ht => by
    have hy := yp t ht
    have hk := kp t ht
    have hc := cp t ht
    have hd := (trig t ht).2
    have hcy : 0 ≤ c t / y t := div_nonneg (hk.le.trans hc) hy.le
    have hd2 : 0 ≤ d t*(y t)^2/(k t)^2 := by positivity
    have eq : (c t*y t)/(y t)^2=c t/y t := by field_simp
    by_cases hyk : y t ≤ k t
    · have hcy' : 1 ≤ c t/y t := (one_le_div hy).mpr (hyk.trans hc)
      simp only [neg_div]; linarith
    · have hk2 : (k t)^2 ≤ (y t)^2 := by nlinarith [sq_nonneg (y t-k t),mul_nonneg hk.le (sub_nonneg.mpr (le_of_not_ge hyk))]
      have hd2' : 1 ≤ d t*(y t)^2/(k t)^2 := (one_le_div (sq_pos_of_pos hk)).mpr
        (hk2.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (y t))]))
      simp only [neg_div]; linarith)
  have hf := fm h0 h1 hh.le
  change -((y 0)⁻¹+(k 0)⁻¹+0) ≤ -((y h)⁻¹+(k h)⁻¹+h) at hf
  simp only [← one_div] at hf
  rw [hy0,hk0] at hf
  have hlt : 1/M+1/M < h := by dsimp [M,h]; field_simp; linarith
  linarith [one_div_pos.mpr (yp h h1),one_div_pos.mpr (kp h h1)]
