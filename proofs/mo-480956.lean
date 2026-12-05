import OMAStatements.S_mo_480956

open CategoryTheory Opposite TopologicalSpace MeasureTheory Set OMA.S_mo_480956
open scoped Distributions

private theorem unitTest {k : ℕ} (W : Opens (Space k)) (x : W) :
    ∃ ψ : 𝓓(W,ℝ), (∫ w, ψ w) = 1 := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (W.isOpen.mem_nhds x.property)
  let b : ContDiffBump x.val := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let ψ : 𝓓(W,ℝ) := ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,by
    rw [b.tsupport_normed_eq]
    exact sub⟩
  exact ⟨ψ,b.integral_normed⟩

private theorem tensorTest {m k : ℕ} {A : Opens (Space m)} {W : Opens (Space k)}
    (φ : 𝓓(A,ℝ)) (ψ : 𝓓(W,ℝ)) :
    ∃ g : 𝓓(rectangle A W,ℝ), ∀ v, g v = φ v.1 * ψ v.2 := by
  let h (v : Space m × Space k) := φ v.1 * ψ v.2
  have supp : Function.support h ⊆ tsupport φ ×ˢ tsupport ψ := by
    intro v hv
    have H := mul_ne_zero_iff.mp (show φ v.1*ψ v.2 ≠ 0 from hv)
    exact ⟨subset_closure H.1,subset_closure H.2⟩
  have closed := (isClosed_tsupport φ).prod (isClosed_tsupport ψ)
  have incl : tsupport h ⊆ tsupport φ ×ˢ tsupport ψ := closure_minimal supp closed
  refine ⟨⟨h,(φ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd),?_,?_⟩,fun _ => rfl⟩
  · exact (φ.hasCompactSupport.prod ψ.hasCompactSupport).of_isClosed_subset (isClosed_tsupport _) incl
  · exact incl.trans (Set.prod_mono φ.tsupport_subset ψ.tsupport_subset)

private theorem sectionExt {Y : TopCat} (D : Y.Sheaf (Type)) {U : Opens Y}
    {s t : D.1.obj (op U)} (h : ∀ y ∈ U, ∃ V : Opens Y, ∃ i : V ≤ U, y ∈ V ∧
        D.1.map (homOfLE i).op s = D.1.map (homOfLE i).op t) : s=t := by
  choose V i hv eq using fun y : U => h y y.property
  have H := (isSheaf_iff_isSheaf_of_type _ _).mp D.2
  apply (H.isSheafFor (.ofArrows V fun y => homOfLE (i y)) ?_).isSeparatedFor.ext
  · intro Z j hj
    rcases hj with ⟨y⟩
    exact eq y
  · intro y hy
    exact ⟨V ⟨y,hy⟩,homOfLE (i ⟨y,hy⟩),Sieve.ofArrows_mk _ _ _,hv ⟨y,hy⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_480956.main := by
  intro X Y f D G m k P sur cover U s t eq
  apply sectionExt D
  intro y hy
  obtain ⟨x,rfl⟩ := sur y
  obtain ⟨c,hx,hU,law⟩ := cover U x hy
  let i := (homOfLE hU).op
  let S := D.1.map i s
  let T := D.1.map i t
  refine ⟨c.B,hU,c.into hx,?_⟩
  change S=T
  apply c.baseSection.injective
  ext φ
  obtain ⟨ψ,unit⟩ := unitTest c.W ((c.srcCoord ⟨x,hx⟩).2)
  obtain ⟨g,hg⟩ := tensorTest φ ψ
  have localEq : P.app (op c.B) S = P.app (op c.B) T := by
    have h := P.naturality i
    have hs := ConcreteCategory.congr_hom h s
    have ht := ConcreteCategory.congr_hom h t
    simpa [S,T,ConcreteCategory.comp_apply,eq] using hs.trans (by
      simpa only [ConcreteCategory.comp_apply,eq] using ht.symm)
  have a := law S φ ψ g hg
  have b := law T φ ψ g hg
  rw [localEq] at a
  simpa only [unit,mul_one] using a.symm.trans b
