import OMAStatements.S_mo_511424
import Mathlib

/-!
Complete classification of the two parts of Đào Thanh Oai's MathOverflow question.
Wojowu suggested dimension counting for n>4. Matt F. suggested a four-circle
configuration. Julian Ibarz independently gave a twelve-circle obstruction in
project PR #131791 and thus disproved the unrestricted universal assertion.
The proof here addresses every n. A four-scale tangent-circle configuration
excludes each n≥4 in any vertex order. The direction n=3 uses the other
intersection of two circles following a rotation. AI-assisted contribution
by FelixGraeber. Derivation and links to the earlier work:
https://github.com/lefttosolve2/open-math-agents/pull/111898#issuecomment-7316691521
-/

namespace FelixCircles
open OMA.S_mo_511424
open Complex
noncomputable section

def root (n : ℕ) : ℂ := exp (2 * Real.pi * I / (n:ℂ))

theorem phase_eq (n : ℕ) (i : Fin n) : phase n i = root n ^ i.val := by
  rw [phase,root,←Complex.exp_nat_mul]
  congr 1
  ring

theorem root_unit (n : ℕ) : ‖root n‖=1 := by
  rw [root,show 2 * (Real.pi:ℂ) * I / (n:ℂ) = ((2*Real.pi/(n:ℝ):ℝ):ℂ)*I by push_cast; ring]
  rw [Complex.norm_exp]; simp

theorem phase_unit (n : ℕ) (i : Fin n) : ‖phase n i‖=1 := by simp [phase_eq,root_unit]
theorem phase_inj (n : ℕ) (hn : n≠0) : Function.Injective (phase n) := by
  intro i j h
  apply Fin.ext
  exact (Complex.isPrimitiveRoot_exp n hn).pow_inj i.isLt j.isLt (by simpa [phase_eq,root] using h)

end
end FelixCircles

namespace FelixCircles
open OMA.S_mo_511424
open Complex Finset Set
noncomputable section

private theorem two_on_vertical {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hab : a.re=b.re) : a=b ∨ a.im = -b.im := by
  have hass : a.re*a.re+a.im*a.im = 1 := by simp [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,ha]
  have hbss : b.re*b.re+b.im*b.im = 1 := by simp [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,hb]
  have h : (a.im-b.im)*(a.im+b.im)=0 := by rw [hab] at hass; nlinarith
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl (Complex.ext hab (sub_eq_zero.mp h))
  · exact Or.inr (by linarith)

private theorem vertical_impossible {a b c : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ¬(a.re=b.re ∧ a.re=c.re) := by
  rintro ⟨h,h'⟩
  have hb' := (two_on_vertical ha hb h).resolve_left hab
  have hc' := (two_on_vertical ha hc h').resolve_left hac
  exact hbc (Complex.ext (h.symm.trans h') (by linarith))

def spread (a b c u : ℂ) : ℝ := max |(u*a).re-(u*b).re| |(u*a).re-(u*c).re|

private theorem triple_min {a b c : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ∃ g : ℝ, 0<g ∧ ∀ u : ℂ, ‖u‖=1 → g ≤ spread a b c u := by
  have cont : Continuous (spread a b c) := by unfold spread; fun_prop
  obtain ⟨u,hu,hmin⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMinOn
    (show (Metric.sphere (0:ℂ) 1).Nonempty from ⟨1,by simp⟩) cont.continuousOn
  have hun : ‖u‖=1 := by simpa using hu
  have hne : u ≠ 0 := by intro h; simp [h] at hun
  have hp : 0<spread a b c u := by
    by_contra! h
    have h1 : |(u*a).re-(u*b).re| ≤ 0 := (le_max_left ..).trans h
    have h2 : |(u*a).re-(u*c).re| ≤ 0 := (le_max_right ..).trans h
    exact vertical_impossible (by simp [hun,ha]) (by simp [hun,hb])
      (by simp [hun,hc]) (fun h => hab (mul_left_cancel₀ hne h))
      (fun h => hac (mul_left_cancel₀ hne h)) (fun h => hbc (mul_left_cancel₀ hne h))
      ⟨sub_eq_zero.mp (abs_nonpos_iff.mp h1),sub_eq_zero.mp (abs_nonpos_iff.mp h2)⟩
  exact ⟨_,hp,fun w hw => hmin (by simpa using hw : w∈Metric.sphere 0 1)⟩

private theorem finite_min {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι→ℝ)
    (hh : ∀ i, 0<h i) : ∃ t : ℝ, 0<t ∧ ∀ i, t ≤ h i := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
  exact ⟨h i,hh i,fun j => hi j (Finset.mem_univ j)⟩

theorem shape_constants {n : ℕ} [NeZero n] (v : Fin n→ℂ) (hv : Function.Injective v)
    (hnorm : ∀ i, ‖v i‖=1) :
    ∃ δ γ : ℝ, 0<δ ∧ 0<γ ∧ (∀ i j, i≠j → δ ≤ ‖v i-v j‖) ∧
      (∀ i j k, i≠j → i≠k → j≠k → ∀ u:ℂ, ‖u‖=1 → γ ≤ spread (v i) (v j) (v k) u) := by
  classical
  let pair (p : Fin n × Fin n) := if p.1=p.2 then 1 else ‖v p.1-v p.2‖
  obtain ⟨δ,hδ,hsep⟩ := finite_min pair (by
    intro p
    simp only [pair]
    split
    · exact zero_lt_one
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr (hv.ne (by assumption))))
  have tri (p : Fin n × Fin n × Fin n) : ∃ g:ℝ, 0<g ∧ (p.1≠p.2.1 → p.1≠p.2.2 → p.2.1≠p.2.2 →
      ∀ u : ℂ, ‖u‖=1 → g ≤ spread (v p.1) (v p.2.1) (v p.2.2) u) := by
    by_cases h1 : p.1=p.2.1
    · exact ⟨1,zero_lt_one,fun h => (h h1).elim⟩
    by_cases h2 : p.1=p.2.2
    · exact ⟨1,zero_lt_one,fun _ h => (h h2).elim⟩
    by_cases h3 : p.2.1=p.2.2
    · exact ⟨1,zero_lt_one,fun _ _ h => (h h3).elim⟩
    obtain ⟨g,hg,h⟩ := triple_min (hnorm _) (hnorm _) (hnorm _) (hv.ne h1) (hv.ne h2) (hv.ne h3)
    exact ⟨g,hg,fun _ _ _ => h⟩
  choose g hpos hw using tri
  obtain ⟨γ,hγ,hsmall⟩ := finite_min g hpos
  exact ⟨δ,γ,hδ,hγ,fun i j hij => by simpa [pair,hij] using hsep (i,j),
    fun i j k hij hik hjk u hu => (hsmall (i,j,k)).trans (hw (i,j,k) hij hik hjk u hu)⟩

end
end FelixCircles

namespace FelixCircles
open OMA.S_mo_511424
open Finset

theorem on_axis_circle {z : ℂ} {t : ℝ} (h : dist z (t:ℂ) = t) :
    ‖z‖^2 = 2*t*z.re := by
  have hh := congrArg (fun x:ℝ => x^2) h
  simp only [dist_eq_norm,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at hh ⊢
  nlinarith

private lemma norm_radius {z : ℂ} {t : ℝ} (ht : 0≤t) (h : dist z (t:ℂ) = t) : ‖z‖ ≤ 2*t := by
  calc ‖z‖ ≤ ‖z-(t:ℂ)‖ + ‖(t:ℂ)‖ := (norm_sub_norm_le z (t:ℂ) |> fun h' => by linarith [h'])
       _ = _ := by rw [←dist_eq_norm,h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]; ring

/-- Four assigned circles already obstruct any shape with fixed distance and width lower bounds. -/
theorem four_circle_obstruction {δ γ L R : ℝ} (hd : 0<δ) (hg : 0<γ)
    (hL : 2 ≤ L) (hscale : 16+32/δ < γ*L)
    (hR : 0<R) (z : Fin 4 → ℂ)
    (hc : ∀ i : Fin 4, dist (z i) ((L^2:ℝ)^i.val : ℂ) = (L^2)^i.val)
    (hdiam : ∀ i j, dist (z i) (z j) ≤ 2*R)
    (hsep : δ*R ≤ dist (z 0) (z 1))
    (hwide : ∀ i j k : Fin 4, i≠j → i≠k → j≠k →
      γ*R ≤ max (z i).re (max (z j).re (z k).re)) : False := by
  let T := L^2
  have hT : 4 ≤ T := by dsimp [T]; nlinarith
  have hTp : 0 < T := by linarith
  have lpos : 0 < L := by linarith
  have circle (i : Fin 4) : dist (z i) (((T^i.val):ℝ):ℂ) = T^i.val := by simpa [T] using hc i
  have c0 : dist (z 0) (1:ℂ) = 1 := by simpa using circle 0
  have c1 : dist (z 1) (T:ℂ) = T := by simpa using circle 1
  have n0 : ‖z 0‖ ≤ 2 := by simpa using norm_radius (show (0:ℝ) ≤ 1 by norm_num) c0
  have n1 : ‖z 1‖ ≤ 2*T := norm_radius hTp.le c1
  have rmax : δ*R ≤ 4*T := by calc
    _ ≤ _ := hsep
    _ ≤ ‖z 0‖ + ‖z 1‖ := dist_le_norm_add_norm _ _
    _ ≤ _ := by linarith
  have eq0 : ‖z 0‖^2 = 2*(z 0).re := by simpa using on_axis_circle (t:=1) c0
  have radial (i : Fin 4) : ‖z i‖^2 = 2*T^i.val*(z i).re := on_axis_circle (circle i)
  have diam (i j : Fin 4) : ‖z i-z j‖ ≤ 2*R := by simpa only [dist_eq_norm] using hdiam i j
  have hd0 : (z 0).re ≤ 2*R+(z 1).re := by
    have hh := (Complex.re_le_norm (z 0-z 1)).trans (diam 0 1)
    simpa only [Complex.sub_re,tsub_le_iff_right] using hh
  have bound1 (i : Fin 4) : ‖z i‖^2 ≤ 4*(z 0).re + 8*R^2 := by
    have ht : ‖z i‖ ≤ ‖z 0‖ + 2*R := by
      linarith [norm_sub_norm_le (z i) (z 0),show ‖z i-z 0‖ ≤ 2*R from diam i 0]
    have hsq := sq_le_sq' (show -(‖z 0‖+2*R) ≤ ‖z i‖ by linarith [norm_nonneg (z i),norm_nonneg (z 0)]) ht
    nlinarith [sq_nonneg (‖z 0‖-2*R)]
  have x0 : T*(z 0).re ≤ 4*T*R+8*R^2 := by
    have b := bound1 1
    have one : ‖z 1‖^2 = 2*T*(z 1).re := by simpa using radial 1
    have xnon : 0≤(z 0).re := by nlinarith [sq_nonneg ‖z 0‖]
    nlinarith [mul_le_mul_of_nonneg_left hd0 hTp.le,mul_nonneg (sub_nonneg.mpr hT) xnon]
  have x0' : (z 0).re ≤ 4*R+2*R^2 := by
    apply (mul_le_mul_iff_right₀ hTp).mp
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) (sq_nonneg R)]
  have bound (i : Fin 4) : T^i.val * (z i).re ≤ 8*R*(1+R) := by
    have := bound1 i
    nlinarith [radial i]
  have bad (i j k : Fin 4) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
      (hi : (z i).re < γ*R) (hj : (z j).re < γ*R) (hk : (z k).re < γ*R) : False :=
    (not_lt_of_ge (hwide i j k hij hik hjk)) (max_lt hi (max_lt hj hk))
  have scale1 : 16 < γ*L := by linarith [div_pos (by norm_num : (0:ℝ)<32) hd]
  by_cases hsmall : R ≤ L
  · have hh (i : Fin 4) (hi : 1 ≤ i.val) : (z i).re < γ*R := by
      have hge : T ≤ T^i.val := by
        simpa using (pow_le_pow_right₀ (show 1≤T by linarith) hi)
      have hx : 0 ≤ (z i).re := by
        have h := radial i
        have hp : 0 < 2*T^i.val := by positivity
        exact nonneg_of_mul_nonneg_right (h ▸ sq_nonneg ‖z i‖) hp
      have hmul := mul_le_mul_of_nonneg_right hge hx
      have hb := bound i
      have h1 : T*(z i).re ≤ 16*R*L := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hsmall), mul_nonneg hR.le (show 0≤L-1 by linarith)]
      apply (mul_lt_mul_iff_right₀ hTp).mp
      dsimp [T] at h1 ⊢
      nlinarith [mul_pos (sub_pos.mpr scale1) (mul_pos lpos hR)]
    exact bad 1 2 3 (by decide) (by decide) (by decide) (hh 1 (by decide)) (hh 2 (by decide)) (hh 3 (by decide))
  · have hlarge : L ≤ R := le_of_not_ge hsmall
    have hx0 : (z 0).re < γ*R := lt_of_le_of_lt ((Complex.re_le_norm _).trans n0) (by nlinarith [mul_le_mul_of_nonneg_left hlarge hg.le])
    have hh (i : Fin 4) (hi : 2 ≤ i.val) : (z i).re < γ*R := by
      have hge : T^2 ≤ T^i.val := pow_le_pow_right₀ (by linarith) hi
      have hxi : 0 ≤ (z i).re := by
        have h := radial i
        exact nonneg_of_mul_nonneg_right (h ▸ sq_nonneg ‖z i‖) (by positivity)
      have hb := (mul_le_mul_of_nonneg_right hge hxi).trans (bound i)
      have hscale' : 16*δ+32 < γ*L*δ := by
        have h := (mul_lt_mul_iff_left₀ hd).mpr hscale
        field_simp at h
        linarith
      have hprod : 8*δ*(1+R) ≤ (8*δ+32)*T := by
        nlinarith [mul_nonneg hd.le (show 0 ≤ T-1 by linarith)]
      have hLT : L ≤ T := by dsimp [T]; nlinarith
      have hlt : (8*δ+32)*T < γ*δ*T^2 := by
        nlinarith [mul_lt_mul_of_pos_right hscale' hTp,
          mul_nonneg (show 0 ≤ T-L by linarith) (mul_nonneg hg.le (mul_nonneg hd.le hTp.le))]
      apply (mul_lt_mul_iff_right₀ (show 0 < δ*T^2 by positivity)).mp
      nlinarith [mul_le_mul_of_nonneg_left hb hd.le, mul_le_mul_of_nonneg_right hprod hR.le,
        mul_lt_mul_of_pos_right hlt hR]
    exact bad 0 2 3 (by decide) (by decide) (by decide) hx0 (hh 2 (by decide)) (hh 3 (by decide))

end FelixCircles

namespace FelixCircles
open OMA.S_mo_511424
open Complex
noncomputable section

private theorem rotated_width {z w a b c : ℂ} {γ : ℝ} (hw : w≠0)
    (h : ∀ u:ℂ, ‖u‖=1 → γ ≤ spread a b c u)
    (ha : 0≤(z+w*a).re) (hb : 0≤(z+w*b).re) (hc : 0≤(z+w*c).re) :
    γ*‖w‖ ≤ max (z+w*a).re (max (z+w*b).re (z+w*c).re) := by
  let R := ‖w‖
  have hp : 0<R := norm_pos_iff.mpr hw
  let u := w/(R:ℂ)
  have hR : (R:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hu : ‖u‖=1 := by simp [u,R,Complex.norm_real,hw]
  have wh : (R:ℂ)*u=w := by dsimp [u]; field_simp
  let M := max (z+w*a).re (max (z+w*b).re (z+w*c).re)
  have hma : (z+w*a).re≤M := le_max_left .. 
  have hmb : (z+w*b).re≤M := (le_max_left ..).trans (le_max_right ..)
  have hmc : (z+w*c).re≤M := (le_max_right ..).trans (le_max_right ..)
  have re (t : ℂ) : (z+w*t).re=z.re+R*(u*t).re := by
    nth_rw 1 [←wh]; rw [mul_assoc,Complex.add_re,Complex.re_ofReal_mul]
  have upper (t : ℂ) (ht : 0 ≤ (z+w*t).re) (hm : (z+w*t).re ≤ M) :
      R*|(u*a).re-(u*t).re| ≤ M := by
    rw [←abs_of_pos hp,←abs_mul,abs_le]
    rw [re] at ht hm ha hma
    constructor <;> linarith
  have hs := mul_le_mul_of_nonneg_left (h u hu) hp.le
  change R*γ ≤ R*max _ _ at hs
  rw [mul_max_of_nonneg _ _ hp.le] at hs
  change γ*R ≤ M
  rw [mul_comm]
  exact hs.trans (max_le (upper b hb hmb) (upper c hc hmc))

theorem failure {n : ℕ} (hn : 4 ≤ n) : ¬RegularCircles n := by
  classical
  have : NeZero n := ⟨by omega⟩
  let v := phase n
  have unit := phase_unit n
  obtain ⟨δ,γ,hd,hg,hs,hwid⟩ := shape_constants v (phase_inj n (by omega)) unit
  let L := max 2 ((16+32/δ+1)/γ)
  have hL : 2 ≤ L := le_max_left .. 
  have hscale : 16+32/δ < γ*L := by
    have h := (div_le_iff₀ hg).mp (le_max_right 2 ((16+32/δ+1)/γ)); linarith
  let t (i : Fin n) := (L^2)^i.val
  have ht (i : Fin n) : 0<t i := by dsimp [t]; positivity
  have hdif : Function.Injective t := by
    intro i j h
    exact Fin.ext ((pow_right_strictMono₀ (show 1<L^2 by nlinarith)).injective h)
  intro H
  obtain ⟨z,w,hwn,σ,hh⟩ := H (fun i => (t i:ℂ)) t 0 ht
    (fun i j hij => Or.inr (hdif.ne hij)) (by intro i; simp [Complex.norm_real,abs_of_pos (ht i)])
  let f (i : Fin 4) : Fin n := ⟨i.val,by omega⟩
  have hf : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h)
  let q (i : Fin 4) := σ (f i)
  have hi : Function.Injective q := σ.injective.comp hf
  let Z (i : Fin 4) := z+w*v (q i)
  have distance (i j : Fin 4) : dist (Z i) (Z j) = ‖w‖ * ‖v (q i)-v (q j)‖ := by
    rw [dist_eq_norm,show Z i-Z j=w*(v (q i)-v (q j)) by dsimp [Z]; ring,norm_mul]
  have circle (i : Fin 4) : dist (Z i) ((L^2:ℝ)^i.val : ℂ) = (L^2)^i.val := by
    simpa [t,f,Z,v,q] using hh (f i)
  have pos (i : Fin 4) : 0≤(Z i).re := by
    have eq := on_axis_circle (hh (f i))
    change ‖Z i‖^2 = 2*t (f i)*(Z i).re at eq
    by_contra! hh'
    linarith [mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0:ℝ)<2) (ht (f i))) hh',sq_nonneg ‖Z i‖]
  apply four_circle_obstruction hd hg hL hscale (norm_pos_iff.mpr hwn) Z circle
  · intro i j
    rw [distance,mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by simp [v,unit]; norm_num)) (norm_nonneg w)
  · rw [distance,mul_comm]
    exact mul_le_mul_of_nonneg_left (hs _ _ (hi.ne (by decide))) (norm_nonneg w)
  · intro i j k hij hik hjk
    exact rotated_width hwn (hwid _ _ _ (hi.ne hij) (hi.ne hik) (hi.ne hjk)) (pos i) (pos j) (pos k)

end
end FelixCircles

namespace FelixCircles
open OMA.S_mo_511424
open Complex ComplexConjugate
noncomputable section

private theorem other_intersection {a b : ℂ} (h : a*conj b ≠ conj a*b) :
    ∃ y:ℂ, y ≠ 0 ∧ ‖y-a‖=‖a‖ ∧ ‖y-b‖=‖b‖ := by
  have d : conj b-conj a ≠ 0 := by
    intro hz
    have hb : b=a := (starRingEnd ℂ).injective (sub_eq_zero.mp hz)
    exact h (by rw [hb]; ring)
  let y := (a*conj b-conj a*b)/(conj b-conj a)
  have formA : y-a = -conj a*(b-a)/(conj b-conj a) := by dsimp [y]; field_simp; ring
  have formB : y-b = -conj b*(b-a)/(conj b-conj a) := by dsimp [y]; field_simp; ring
  have hn : ‖b-a‖ ≠ 0 := by intro hn; apply d; simp [sub_eq_zero.mp (norm_eq_zero.mp hn)]
  refine ⟨y,div_ne_zero (sub_ne_zero.mpr h) d,?_,?_⟩
  · rw [formA,←map_sub,norm_div,norm_mul,norm_neg,Complex.norm_conj,Complex.norm_conj,mul_div_cancel_right₀ _ hn]
  · rw [formB,←map_sub,norm_div,norm_mul,norm_neg,Complex.norm_conj,Complex.norm_conj,mul_div_cancel_right₀ _ hn]

private theorem directed {g b c : ℂ} (hg : ‖g‖=1)
    (h : (g*b)*conj c ≠ conj (g*b)*c) :
    ∃ x:ℂ, x≠0 ∧ ‖x-b‖=‖b‖ ∧ ‖g*x-c‖=‖c‖ := by
  obtain ⟨y,hy,h1,h2⟩ := other_intersection h
  have hgne : g ≠ 0 := by intro hh; simp [hh] at hg
  refine ⟨y/g,div_ne_zero hy hgne,?_,?_⟩
  · rw [show y/g-b=(y-g*b)/g by field_simp,norm_div,h1,norm_mul,hg]; simp
  · rwa [mul_div_cancel₀ _ hgne]

private theorem orientations {g b c : ℂ} (hgs : g+conj g=1) (hgn : g≠conj g)
    (hb : b≠0) (hc : c≠0) :
    ((g*b)*conj c ≠ conj (g*b)*c) ∨ ((g*c)*conj b ≠ conj (g*c)*b) := by
  by_contra! bad
  obtain ⟨h1,h2⟩ := bad
  simp only [map_mul] at h1 h2
  have eq : b*conj c = conj b*c := by
    calc
      b*conj c = (g+conj g)*(b*conj c) := by rw [hgs,one_mul]
      _ = (g*b*conj c) + (conj g*conj c*b) := by ring
      _ = (conj g*conj b*c) + (g*c*conj b) := by rw [h1,←h2]
      _ = (g+conj g)*(conj b*c) := by ring
      _ = _ := by rw [hgs,one_mul]
  apply hgn
  apply mul_right_cancel₀ (mul_ne_zero hb (by simpa using hc : conj c ≠ 0))
  calc g*(b*conj c) = g*b*conj c := by ring
       _ = conj g*(conj b*c) := by rw [h1]; ring
       _ = _ := by rw [←eq]

private theorem cubic_facts :
    let r := root 3
    let g := r+1
    r≠1 ∧ r^2+r+1=0 ∧ ‖g‖=1 ∧ g+conj g=1 ∧ g≠conj g := by
  let r := root 3
  have prim : IsPrimitiveRoot r 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have h1 := prim.ne_one (by norm_num)
  have h3 := prim.pow_eq_one
  have poly : r^2+r+1=0 := (mul_eq_zero.mp (show (r-1)*(r^2+r+1)=0 by linear_combination h3)).resolve_left (sub_ne_zero.mpr h1)
  have rep : r+1 = -r^2 := by linear_combination poly
  have nr : ‖r‖=1 := root_unit 3
  have ng : ‖r+1‖=1 := by rw [rep]; simp [nr]
  have rg : (r+1)*conj (r+1)=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ng]; norm_num
  have g0 : r+1 ≠ 0 := by intro h; simp [h] at ng
  have cg : conj (r+1) = -r := by
    apply mul_left_cancel₀ g0
    rw [rg]; linear_combination poly
  refine ⟨h1,poly,ng,?_,?_⟩
  · change (r+1)+conj (r+1)=1
    rw [cg]; ring
  · change r+1 ≠ conj (r+1)
    rw [cg,rep]
    apply mt neg_inj.mp
    exact fun h => (by decide : ¬(2:ℕ)=1) (prim.pow_inj (by decide) (by decide) (show r^2=r^1 by simpa using h))

theorem triangle : RegularCircles 3 := by
  intro c radius p hp _ hpc
  let b := c 1-p
  let d := c 2-p
  have rad (i : Fin 3) : ‖c i-p‖=radius i := by rw [←dist_eq_norm,dist_comm,hpc]
  have hb : b≠0 := norm_pos_iff.mp (by change 0<‖c 1-p‖; rw [rad]; exact hp _)
  have hd : d≠0 := norm_pos_iff.mp (by change 0<‖c 2-p‖; rw [rad]; exact hp _)
  let r := root 3
  let g := r+1
  obtain ⟨h1,_,hgu,hgs,hgn⟩ := cubic_facts
  have place {x : ℂ} (hx : x≠0) : ∃ z w:ℂ, w≠0 ∧ z+w*phase 3 0=p ∧
      z+w*phase 3 1=p+x ∧ z+w*phase 3 2=p+g*x := by
    have dnon : r-1≠0 := sub_ne_zero.mpr h1
    let w := x/(r-1)
    refine ⟨p-w,w,div_ne_zero hx dnon,?_,?_,?_⟩
    · simp [phase_eq]
    · rw [phase_eq]
      change p-w+w*r^1=p+x
      dsimp [w]; field_simp; ring
    · rw [phase_eq]
      change p-w+w*r^2=p+g*x
      dsimp [w,g]; field_simp; ring
  have toCirc (i : Fin 3) (x : ℂ) (hx : ‖x-(c i-p)‖=‖c i-p‖) :
      dist (p+x) (c i)=radius i := by
    rw [dist_eq_norm,show p+x-c i=x-(c i-p) by ring,hx,rad]
  rcases orientations (g:=g) hgs hgn hb hd with hf | hf
  · obtain ⟨x,hx,hb',hd'⟩ := directed hgu hf
    obtain ⟨z,w,hw,h0,h1,h2⟩ := place hx
    refine ⟨z,w,hw,Equiv.refl _,?_⟩
    intro i
    change dist (z+w*phase 3 i) (c i)=radius i
    fin_cases i
    · simpa [h0] using hpc 0
    · simpa [h1] using toCirc 1 x hb'
    · simpa [h2] using toCirc 2 (g*x) hd'
  · obtain ⟨x,hx,hd',hb'⟩ := directed hgu hf
    obtain ⟨z,w,hw,h0,h1,h2⟩ := place hx
    refine ⟨z,w,hw,Equiv.swap 1 2,?_⟩
    intro i
    fin_cases i
    · have hz : Equiv.swap (1:Fin 3) 2 0=0 := by decide
      simpa [hz,h0] using hpc 0
    · simpa [h2] using toCirc 1 (g*x) hb'
    · simpa [h1] using toCirc 2 x hd'

end
end FelixCircles

theorem OMA.solution : type_of% @OMA.S_mo_511424.main := by
  intro n hn
  constructor
  · intro h
    by_contra hne
    exact FelixCircles.failure (by omega) h
  · rintro rfl
    exact FelixCircles.triangle
