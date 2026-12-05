import OMAStatements.S_mo_409220
import Mathlib
open Set Filter Topology OMA.S_mo_409220
theorem OMA.solution : type_of% @OMA.S_mo_409220.main := by
  intro M J E F _ _ _ _ _ _ C hC jet cont S
  constructor
  · intro h f hf
    obtain ⟨a, ha⟩ := h f hf
    let G (i : a.I) : Set (M × J) := {p | jet f p.1 ∈ (a.c i).source ∧ p.2 ∈ (a.c i).source ∧ dist (a.c i p.2) (a.c i (jet f p.1)) < a.e i}
    have go (i) : IsOpen (G i) := by
      apply isOpen_iff_mem_nhds.mpr
      intro p hp
      obtain ⟨h1,h2,h3⟩ := hp
      have cf : Continuous (fun p : M × J => jet f p.1) := (cont f).comp continuous_fst
      have d1 : ContinuousAt (fun q : M × J => a.c i q.2) p := ((a.c i).continuousAt h2).comp continuous_snd.continuousAt
      have d2 : ContinuousAt (fun q : M × J => a.c i (jet f q.1)) p := ContinuousAt.comp (g := a.c i) (f := fun q : M × J => jet f q.1) ((a.c i).continuousAt h1) cf.continuousAt
      exact inter_mem (cf.isOpen_preimage _ (a.c i).open_source |>.mem_nhds h1) (inter_mem ((a.c i).open_source.preimage continuous_snd |>.mem_nhds h2) ((d1.dist d2) (Iio_mem_nhds h3)))
    let B (i : a.I) : Set (M × J) := Prod.fst ⁻¹' a.K i ∩ (G i)ᶜ
    have lf : LocallyFinite B := (a.lf.preimage_continuous continuous_fst).subset fun i p hp => a.sub i hp.1
    have cl := lf.isClosed_iUnion fun i => ((a.comp i).isClosed.preimage continuous_fst).inter (go i).isClosed_compl
    refine ⟨(⋃ i, B i)ᶜ, cl.isOpen_compl, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hi.2 ⟨a.src i x hi.1,a.src i x hi.1, by simpa using a.pos i⟩
    · intro g hg
      apply ha
      intro i x hx
      have hh : (x,jet g x) ∈ G i := by
        by_contra hn
        exact hg x (mem_iUnion.mpr ⟨i,hx,hn⟩)
      exact hh.2
  · intro h f hf
    obtain ⟨W,hw,hfW,hS⟩ := h f hf
    have localData (x : M) : ∃ c ∈ C, ∃ e > (0:ℝ), ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ IsCompact (closure V) ∧ ∀ y ∈ V, jet f y ∈ c.source ∧ ∀ z ∈ c.source, dist (c z) (c (jet f y)) < e → (y,z) ∈ W := by
      obtain ⟨c,hc,hs⟩ := hC (jet f x)
      obtain ⟨A,B,hA,hB,hx,hz,hAB⟩ := isOpen_prod_iff.mp hw x (jet f x) (hfW x)
      have hn := c.continuousAt_symm (c.map_source hs) (hB.mem_nhds (by simpa [c.left_inv hs] using hz))
      obtain ⟨d,hd,hdB⟩ := Metric.mem_nhds_iff.mp hn
      have hcj := (c.continuousAt hs).comp (cont f).continuousAt
      have n := inter_mem (hA.mem_nhds hx) (inter_mem ((c.open_source.preimage (cont f)).mem_nhds hs) (hcj (Metric.ball_mem_nhds _ (half_pos hd))))
      obtain ⟨O,hO,hOo,hxO⟩ := mem_nhds_iff.mp n
      obtain ⟨K,hK,hKn,hsub⟩ := exists_compact_subset hOo hxO
      refine ⟨c,hc,d/2,half_pos hd,interior K,isOpen_interior,hKn,hK.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK.isClosed),?_⟩
      intro y hy
      have hy' := hO (hsub (interior_subset hy))
      refine ⟨hy'.2.1, fun z hzs hdist => hAB ⟨hy'.1,?_⟩⟩
      have hyball : dist (c (jet f y)) (c (jet f x)) < d/2 := hy'.2.2
      have hz' : c z ∈ Metric.ball (c (jet f x)) d := lt_of_le_of_lt (dist_triangle _ (c (jet f y)) _) (by linarith)
      simpa [c.left_inv hzs] using hdB hz'
    choose c hc e he V hV hxV hcomp good using localData
    obtain ⟨I,U,hU,cov,lf,sub⟩ := ParacompactSpace.locallyFinite_refinement M V hV (iUnion_eq_univ_iff.mpr fun x => ⟨x,hxV x⟩)
    choose idx hidx using sub
    have small (x : M) : ∃ i, ∃ L : Set M, IsCompact L ∧ x ∈ interior L ∧ L ⊆ U i := by
      obtain ⟨i,hi⟩ := iUnion_eq_univ_iff.mp cov x
      exact ⟨i,exists_compact_subset (hU i) hi⟩
    choose k L hL hxL hLU using small
    obtain ⟨T,D,hD,dc,dl,ds⟩ := ParacompactSpace.locallyFinite_refinement M (fun x => interior (L x)) (fun _ => isOpen_interior) (iUnion_eq_univ_iff.mpr fun x => ⟨x,hxL x⟩)
    choose j hj using ds
    classical
    let A (i : I) (t : T) : Set M := if k (j t) = i then closure (D t) else ∅
    have propA (i t) : A i t ⊆ closure (D t) ∧ A i t ⊆ U i ∧ IsClosed (A i t) := by
      dsimp [A]; split
      · rename_i hi; rw [← hi]; exact ⟨Subset.rfl,(closure_minimal ((hj t).trans interior_subset) (hL _).isClosed).trans (hLU _),isClosed_closure⟩
      · exact ⟨empty_subset _,empty_subset _,isClosed_empty⟩
    let K i := ⋃ t, A i t
    have hKU i : K i ⊆ U i := iUnion_subset fun t => (propA i t).2.1
    have hK i : IsClosed (K i) := (dl.closure.subset fun t => (propA i t).1).isClosed_iUnion fun t => (propA i t).2.2
    let a : Estimates M J E C (jet f) := ⟨I,U,K,fun i => c (idx i),fun i => e (idx i),fun i => hc _,fun i => he _,hU,lf,fun i => (hcomp _).of_isClosed_subset (hK i) ((hKU i).trans ((hidx i).trans subset_closure)),hKU,fun i x hx => (good _ _ (hidx i (hKU i hx))).1⟩
    refine ⟨a,fun g hg => hS g fun x => ?_⟩
    obtain ⟨t,ht⟩ := iUnion_eq_univ_iff.mp dc x
    have hi : x ∈ K (k (j t)) := mem_iUnion.mpr ⟨t,by simpa [A] using (subset_closure ht)⟩
    exact (good _ _ (hidx _ (hKU _ hi))).2 _ (hg _ x hi).1 (hg _ x hi).2
