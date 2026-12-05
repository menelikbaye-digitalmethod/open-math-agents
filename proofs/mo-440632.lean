import OMAStatements.S_mo_440632
import Mathlib

namespace OMA.P_mo_440632

/-- fold the circle onto its closed upper half -/
noncomputable def fold (z : Circle) : Circle := if 0 ≤ (z : ℂ).im then z else z⁻¹

lemma fold_im (z : Circle) : 0 ≤ ((fold z : Circle) : ℂ).im := by
  unfold fold
  split_ifs with h
  · exact h
  · rw [Circle.coe_inv_eq_conj, Complex.conj_im]
    linarith

lemma fold_mem (z : Circle) : fold z = z ∨ fold z = z⁻¹ := by
  unfold fold
  split_ifs <;> simp

lemma fold_continuous : Continuous fold := by
  unfold fold
  have him : Continuous fun z : Circle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  refine Continuous.if_le continuous_id continuous_inv continuous_const him ?_
  intro z hz
  apply Circle.ext
  rw [Circle.coe_inv_eq_conj]
  apply Complex.ext
  · simp
  · simp [← hz]

/-- the map from two circles: identity on the first, fold on the second -/
noncomputable def f : Circle ⊕ Circle → Circle := Sum.elim id fold

lemma f_continuous : Continuous f := Continuous.sumElim continuous_id fold_continuous

lemma f_not_open : ¬ IsOpenMap f := by
  intro ho
  have hopen : IsOpen (f '' Set.range Sum.inr) := ho _ isOpen_range_inr
  have hclosed : IsClosed (f '' Set.range Sum.inr) :=
    ((isClosed_range_inr.isCompact).image f_continuous).isClosed
  have hcl : IsClopen (f '' Set.range Sum.inr) := ⟨hclosed, hopen⟩
  rcases isClopen_iff.mp hcl with h | h
  · have : f (Sum.inr 1) ∈ f '' Set.range (Sum.inr : Circle → Circle ⊕ Circle) :=
      ⟨_, ⟨1, rfl⟩, rfl⟩
    rw [h] at this
    exact this
  · have hm : Circle.exp (-(Real.pi / 2)) ∈ f '' Set.range (Sum.inr : Circle → Circle ⊕ Circle) := by
      rw [h]; trivial
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hm
    have h1 := fold_im z
    have hz' : fold z = Circle.exp (-(Real.pi / 2)) := hz
    rw [hz', Circle.coe_exp] at h1
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two] at h1
    linarith

lemma f_fibre (s : Circle) : (f ⁻¹' {s}).Finite := by
  apply Set.Finite.subset (Set.toFinite {Sum.inl s, Sum.inr s, Sum.inr s⁻¹})
  rintro (x | x) hx
  · left
    have : x = s := hx
    rw [this]
  · have hx' : fold x = s := hx
    rcases fold_mem x with h | h
    · right; left
      rw [← hx', h]
    · right; right
      rw [← hx', h, inv_inv]
      rfl

end OMA.P_mo_440632

open OMA.P_mo_440632 in
theorem OMA.solution : type_of% @OMA.S_mo_440632.main := by
  intro hall
  obtain ⟨m, Y, _, _, _, _, g, e, hg, hgo, -, he, hge⟩ :=
    hall 1 1 (Circle ⊕ Circle) Circle f f_continuous
      (fun s => ⟨Sum.inl s, rfl⟩) f_continuous.isClosedMap f_fibre
  apply f_not_open
  rw [← hge]
  exact hgo.comp he.isOpenMap
