import OMAStatements.S_mo_444067
import Mathlib
open OMA.S_mo_444067
private lemma ff (p : P) : fixed p ↔ ∃ i j : ℤ, p = ((i:ℝ),(j:ℝ)) := by
  constructor
  · rintro ⟨i,j,hi,hj⟩
    change p.1 - -p.1 = _ at hi
    change p.2 - -p.2 = _ at hj
    exact ⟨i,j,Prod.ext (by dsimp; linarith) (by dsimp; linarith)⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨i,j,by change (i:ℝ) - -i = _; ring,by change (j:ℝ) - -j = _; ring⟩
private lemma up (a b : ℝ) (i j : ℤ) : phi (a,b) ≤ (a-i)^2+(b-j)^2 := by
  apply csInf_le
  · exact ⟨0,by rintro _ ⟨q,h,rfl⟩; positivity⟩
  · exact ⟨_,(ff _).2 ⟨i,j,rfl⟩,rfl⟩
private lemma nearest (x : ℝ) (i : ℤ) (h : |x-i| ≤ 1/2) (j : ℤ) : (x-i)^2 ≤ (x-j)^2 := by
  rcases abs_le.mp h with ⟨h1,h2⟩
  rcases lt_trichotomy i j with h'|rfl|h'
  · have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast h'
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-i by linarith) (show 0 ≤ (i:ℝ)+j-2*x by linarith)]
  · rfl
  · have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast h'
    nlinarith [mul_nonneg (show 0 ≤ (i:ℝ)-j by linarith) (show 0 ≤ 2*x-i-j by linarith)]
private lemma valp (x y : ℝ) (i j : ℤ) (hx : |x-i| ≤ 1/2) (hy : |y-j| ≤ 1/2) : phi (x,y) = (x-i)^2+(y-j)^2 := by
  apply le_antisymm (up ..)
  apply le_csInf
  · exact ⟨_,_,(ff _).2 ⟨i,j,rfl⟩,rfl⟩
  · rintro _ ⟨q,h,rfl⟩
    obtain ⟨k,l,rfl⟩ := (ff _).1 h
    exact add_le_add (nearest _ _ hx k) (nearest _ _ hy l)
private lemma topval : T = 1/2 := by
  have hb (x : ℝ) : (x-(round x:ℤ))^2 ≤ 1/4 := by
    have h := abs_sub_round x
    rcases abs_le.mp h with ⟨ha,hb⟩
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1/2+(x-(round x:ℤ))) (by linarith : 0 ≤ 1/2-(x-(round x:ℤ)))]
  have hu (p : P) : phi p ≤ 1/2 := by
    have h := up p.1 p.2 (round p.1) (round p.2)
    nlinarith [hb p.1,hb p.2]
  apply le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨p,rfl⟩; exact hu p))
  have h := le_csSup (show BddAbove (Set.range phi) from ⟨_,by rintro _ ⟨p,rfl⟩; exact hu p⟩) (Set.mem_range_self ((1/2,1/2):P) (f := phi))
  rw [valp _ _ 0 0 (by norm_num) (by norm_num)] at h
  norm_num at h ⊢
  linarith
theorem OMA.solution : type_of% @OMA.S_mo_444067.main := by
  have hv : phi (1/2,0) = 1/4 := by rw [valp _ _ 0 0 (by norm_num) (by norm_num)]; norm_num
  refine ⟨_,by rw [hv]; norm_num,by rw [hv,topval]; norm_num,?_⟩
  intro hd
  let g := fun x : ℝ => psi (x,(0:ℝ))
  have hg : DifferentiableAt ℝ g (1/2) := by
    have hc : DifferentiableAt ℝ (fun x : ℝ => (x,(0:ℝ))) (1/2) := differentiableAt_id.prodMk (differentiableAt_const _)
    have hh := hd.comp (1/2:ℝ) hc
    exact hh
  let f := fun x : ℝ => Real.tan (Real.pi / T * (x^2-T/2))
  have hf : HasDerivAt f (Real.pi/T) (1/2) := by
    have h0 : Real.pi / T * ((1/2:ℝ)^2-T/2) = 0 := by rw [topval]; ring
    have hc : HasDerivAt (fun x : ℝ => Real.pi/T * (x^2-T/2)) (Real.pi/T) (1/2) := by
      simpa using (((hasDerivAt_pow 2 (1/2:ℝ)).sub_const (T/2)).const_mul (Real.pi/T))
    have ht := (Real.hasDerivAt_tan (x := 0) (by norm_num)).comp_of_eq (1/2) hc h0.symm
    simpa [f, Function.comp_def] using ht
  have hl : g =ᶠ[nhdsWithin (1/2) (Set.Iic (1/2))] f := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with x hx hx0
    change x ≤ 1/2 at hx
    change 0 < x at hx0
    unfold g psi f
    rw [valp _ _ 0 0 (by simpa [abs_of_nonneg hx0.le] using hx) (by norm_num)]; simp
  have hr : g =ᶠ[nhdsWithin (1/2) (Set.Ici (1/2))] (fun x => f (1-x)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (1/2:ℝ)<1 by norm_num))] with x hx hx1
    change 1/2 ≤ x at hx
    change x < 1 at hx1
    unfold g psi f
    rw [valp _ _ 1 0 (by push_cast; rw [abs_of_nonpos (by linarith)]; linarith) (by norm_num)]
    push_cast; rw [show (x-1)^2 = (1-x)^2 by ring]; simp
  have hn : HasDerivAt (fun x => f (1-x)) (-(Real.pi/T)) (1/2) := by
    have hc : HasDerivAt (fun x : ℝ => 1-x) (0-1) (1/2) := (hasDerivAt_const _ _).sub (hasDerivAt_id _)
    simpa [Function.comp_def] using hf.comp_of_eq (1/2) hc (by norm_num)
  have e1 := (hf.hasDerivWithinAt.congr_of_eventuallyEq hl (hl.eq_of_nhdsWithin (by simp))).derivWithin (uniqueDiffWithinAt_Iic _)
  have e2 := (hn.hasDerivWithinAt.congr_of_eventuallyEq hr (hr.eq_of_nhdsWithin (by simp))).derivWithin (uniqueDiffWithinAt_Ici _)
  have eg1 := hg.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _)
  have eg2 := hg.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)
  have he := e1.symm.trans (eg1.trans (eg2.symm.trans e2))
  rw [topval] at he
  linarith [Real.pi_pos]
