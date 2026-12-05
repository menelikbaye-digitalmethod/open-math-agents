import OMAStatements.S_mo_269881
import Mathlib
open OMA.S_mo_269881 Set
private abbrev U : Set Circle := {w | 0 < (w : ℂ).re}
private lemma hu : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
private lemma inz : (1 : Circle)^2 ∈ U := by norm_num [U]
private lemma nz (z : {z : Circle // z^2 ∈ U}) : (z.1 : ℂ).re ≠ 0 := by
  have h := z.2
  change 0 < ((↑(z.1 ^ 2) : ℂ)).re at h
  simp only [pow_two, Circle.coe_mul, Complex.mul_re] at h
  intro e
  rw [e] at h
  nlinarith [sq_nonneg (z.1 : ℂ).im]
private noncomputable def sgn : Sec U := by
  let r : {z : Circle // z^2 ∈ U} → ℝ := fun z => (z.1 : ℂ).re
  have hr : Continuous r := Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact ⟨fun z => if 0 < r z then 1 else -1, by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro z
    rcases lt_or_gt_of_ne (nz z) with h|h
    · refine ⟨_, isOpen_lt hr (continuous_const (y := (0:ℝ))), h, fun y hy => ?_⟩
      change r y < 0 at hy
      change r z < 0 at h
      simp [hy.not_gt,h.not_gt]
    · refine ⟨_, isOpen_lt (continuous_const (y := (0:ℝ))) hr, h, fun y hy => ?_⟩
      change 0 < r y at hy
      change 0 < r z at h
      simp [hy,h]⟩
private lemma oddS : Odd U sgn := by
  intro z h
  change (if 0 < (- (z.1 : ℂ)).re then _ else _) = - (if 0 < (z.1 : ℂ).re then _ else _)
  rcases lt_or_gt_of_ne (nz z) with t|t <;> simp [Complex.neg_re,t,t.not_gt]
private lemma eqglob (s : Sec univ) (x y : {z : Circle // z^2 ∈ (univ : Set Circle)}) : s x = s y := by
  let t := s.comap (⟨fun z : Circle => ⟨z, trivial⟩, continuous_id.subtype_mk _⟩ : C(Circle,_))
  exact t.apply_eq_of_preconnectedSpace x.1 y.1
theorem OMA.solution : type_of% @OMA.S_mo_269881.main := by
  let a : {z : Circle // z^2 ∈ U} := ⟨1,inz⟩
  have ha : sgn a = 1 := by norm_num [sgn,a]
  constructor
  · constructor
    · intro V _ s hs z
      have h := hs z z.2
      let t := s.comap (⟨fun w : Circle => ⟨w,z.2⟩, continuous_id.subtype_mk _⟩ : C(Circle,_))
      have hh := t.apply_eq_of_preconnectedSpace (-z.1) z.1
      change s ⟨-z.1,z.2⟩ = s z at hh
      rw [hh] at h
      linear_combination h / 2
    · exact ⟨U,hu,sgn,oddS,a,ha.trans_ne one_ne_zero⟩
  · rintro ⟨e,he⟩
    let v := e U hu sgn
    let b : U := ⟨1,by norm_num [U]⟩
    obtain ⟨W,hW,hb,hw⟩ := v.isLocallyConstant.exists_open b
    let V := Subtype.val '' W
    have hv : IsOpen V := hu.isOpenEmbedding_subtypeVal.isOpenMap _ hW
    have sub : V ⊆ U := fun _ ⟨z,_,h⟩ => h ▸ z.property
    have one : (1 : Circle)^2 ∈ V := by simpa using (show b.val ∈ V from ⟨b,hb,rfl⟩)
    let g : PairSec univ := LocallyConstant.const _ (v b)
    let t := (e univ isOpen_univ).symm g
    have ht : res (subset_univ V) t = res sub sgn := by
      apply (e V hv).injective
      rw [he,he]
      change pres _ ((e univ isOpen_univ) ((e univ isOpen_univ).symm g)) = pres sub v
      rw [Equiv.apply_symm_apply]
      ext x : 1
      obtain ⟨y,hy,ey⟩ := x.2
      exact (hw y hy).symm.trans (congrArg v (Subtype.ext ey))
    let c : {z : Circle // z^2 ∈ V} := ⟨1,one⟩
    let d : {z : Circle // z^2 ∈ V} := ⟨-1,by simpa using one⟩
    have hc := congrArg (fun f : Sec V => f c) ht
    have hd := congrArg (fun f : Sec V => f d) ht
    change t ⟨1,trivial⟩ = sgn a at hc
    change t ⟨-1,trivial⟩ = sgn ⟨-a.1,_⟩ at hd
    rw [eqglob t _ ⟨1,trivial⟩,hc,oddS a,ha] at hd
    norm_num at hd
