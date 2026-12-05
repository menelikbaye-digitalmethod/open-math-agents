import OMAStatements.S_mo_223506

-- Credit: @baenregod
/-! The annulus argument for local connectedness at infinity is explained in project
note 592725. The two analytic inputs are the maximum principle and finiteness
of the components of a relatively compact semianalytic set (Bierstone–Milman,
Semianalytic and subanalytic sets, Corollary 2.7). -/

namespace OMA.HarmonicEnds
open Set
variable {X : Type*} [TopologicalSpace X]

theorem infinity_mem_closure {C : Set X}
    (h : ∀ K : Set X, IsCompact K → ∃ y ∈ C, y ∉ K) :
    OnePoint.infty ∈ closure (((↑) : X → OnePoint X) '' C) := by
  rw [mem_closure_iff]
  intro U hU hu
  obtain ⟨y,hy,hyU⟩ := h _ ((OnePoint.isOpen_iff_of_mem hu).mp hU).2
  exact ⟨↑y, not_not.mp hyU, y,hy,rfl⟩

theorem connected_withInfinity {s : Set X} (hs : (∀ x ∈ s, ∃ C : Set _, C ⊆ s ∧ x ∈ C ∧ IsConnected C ∧
      (∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K))) :
    IsConnected ((insert OnePoint.infty (((↑) : X → OnePoint X) '' s))) := by
  classical
  refine ⟨⟨OnePoint.infty,Set.mem_insert _ _⟩,isPreconnected_of_forall OnePoint.infty ?_⟩
  intro y hy
  rcases hy with rfl|⟨x,hx,rfl⟩
  · exact ⟨{OnePoint.infty},singleton_subset_iff.mpr (mem_insert _ _),
      rfl,rfl,isPreconnected_singleton⟩
  obtain ⟨C,cs,xc,conn,away⟩ := hs x hx
  have im := conn.image ((↑) : X → OnePoint X) OnePoint.continuous_coe.continuousOn
  refine ⟨(insert OnePoint.infty (((↑) : X → OnePoint X) '' C)),insert_subset_insert (image_mono cs),mem_insert _ _,
    Or.inr ⟨x,xc,rfl⟩,?_⟩
  apply im.isPreconnected.subset_closure (subset_insert _ _)
  exact insert_subset (infinity_mem_closure away) subset_closure

/-- A compact enlargement which clears all bounded exterior pieces gives a
connected relative neighborhood inside an arbitrary neighborhood of infinity. -/
theorem local_at_infinity {s : Set X}
    (h : ∀ K : Set X, IsClosed K → IsCompact K →
      ∃ L : Set X, IsClosed L ∧ IsCompact L ∧ K ⊆ L ∧ (∀ x ∈ (s \ L), ∃ C : Set _, C ⊆ (s \ L) ∧ x ∈ C ∧ IsConnected C ∧
      (∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K))) :
    ∀ U : Set (OnePoint X), IsOpen U → OnePoint.infty ∈ U →
      ∃ V : Set (OnePoint X), IsOpen V ∧ OnePoint.infty ∈ V ∧ V ⊆ U ∧
        IsConnected (V ∩ (insert OnePoint.infty (((↑) : X → OnePoint X) '' s))) := by
  classical
  intro U ho hi
  obtain ⟨kcl,kcp⟩ := (OnePoint.isOpen_iff_of_mem hi).mp ho
  obtain ⟨L,lcl,lcp,inc,hl⟩ := h _ kcl kcp
  let V := (((↑) : X → OnePoint X) '' L)ᶜ
  refine ⟨V,OnePoint.isOpen_compl_image_coe.mpr ⟨lcl,lcp⟩,
    OnePoint.infty_notMem_image_coe,?_,?_⟩
  · intro z hz
    induction z using OnePoint.rec with
    | infty => exact hi
    | coe x =>
      by_contra hx
      exact hz ⟨x,inc hx,rfl⟩
  · have eq : V ∩ (insert OnePoint.infty (((↑) : X → OnePoint X) '' s)) = (insert OnePoint.infty (((↑) : X → OnePoint X) '' (s \ L))) := by
      ext z
      induction z using OnePoint.rec with
      | infty => simp [V]
      | coe x => simp [V,and_comm]
    rw [eq]
    exact connected_withInfinity hl
end OMA.HarmonicEnds

namespace OMA.HarmonicEnds
open Set
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyConnectedSpace X]

omit [LocallyConnectedSpace X] in
private theorem compact_of_bounded {C : Set X} (h : ¬(∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K)) : IsCompact (closure C) := by
  classical
  push Not at h
  obtain ⟨K,hK,sub⟩ := h
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal sub hK.isClosed)

theorem clear_bounded_components {s J : Set X} (hs : IsOpen s) (hj : IsCompact J)
    (f : (({C : Set _ | ∃ x ∈ (s \ J), C = connectedComponentIn (s \ J) x ∧ ¬ (∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K)})).Finite) :
    ∃ L : Set X, IsClosed L ∧ IsCompact L ∧ J ⊆ L ∧ (∀ x ∈ (s \ L), ∃ C : Set _, C ⊆ (s \ L) ∧ x ∈ C ∧ IsConnected C ∧
      (∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K)) := by
  classical
  let T := s \ J
  let B := ({C : Set _ | ∃ x ∈ T, C = connectedComponentIn T x ∧ ¬ (∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K)})
  let holes := ⋃ C ∈ B, closure C
  have hcompact : IsCompact holes := f.isCompact_biUnion (fun C hC => by
    obtain ⟨_,_,_,bad⟩ := hC
    exact compact_of_bounded bad)
  have hT : IsOpen T := hs.sdiff hj.isClosed
  refine ⟨J ∪ holes,(hj.union hcompact).isClosed,hj.union hcompact,subset_union_left,?_⟩
  intro x hx
  have hxT : x ∈ T := ⟨hx.1,fun v => hx.2 (Or.inl v)⟩
  let C := connectedComponentIn T x
  have hxC : x ∈ C := mem_connectedComponentIn hxT
  have hgood : (∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K) := by
    by_contra h
    have memB : C ∈ B := ⟨x,hxT,rfl,h⟩
    exact hx.2 (Or.inr (mem_iUnion₂.mpr ⟨C,memB,subset_closure hxC⟩))
  have Copen : IsOpen C := hT.connectedComponentIn
  refine ⟨C,?_,hxC,isConnected_connectedComponentIn_iff.mpr hxT,hgood⟩
  intro y hy
  have yy : y ∈ T := connectedComponentIn_subset _ _ hy
  refine ⟨yy.1,fun h => h.elim yy.2 ?_⟩
  intro yholes
  obtain ⟨D,dB,hd⟩ := mem_iUnion₂.mp yholes
  obtain ⟨z,_,rfl,bad⟩ := dB
  obtain ⟨w,wC,wD⟩ := mem_closure_iff.mp hd C Copen hy
  have same : C = connectedComponentIn T z :=
    (connectedComponentIn_eq wC).trans (connectedComponentIn_eq wD).symm
  exact bad (same ▸ hgood)

end OMA.HarmonicEnds

namespace OMA.HarmonicEnds
open Set
variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]


omit [LocallyConnectedSpace X] in
theorem finite_of_shell {T S : Set X} (sub : S ⊆ T)
    (f : ((connectedComponentIn S '' S)).Finite)
    (meet : ∀ C ∈ ({C : Set _ | ∃ x ∈ T, C = connectedComponentIn T x ∧ ¬ (∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K)}), (C ∩ S).Nonempty) :
    (({C : Set _ | ∃ x ∈ T, C = connectedComponentIn T x ∧ ¬ (∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K)})).Finite := by
  classical
  let g : Set X → Set X := fun D =>
    if h : D.Nonempty then connectedComponentIn T h.choose else ∅
  apply (f.image g).subset
  intro C hc
  obtain ⟨y,hy,ys⟩ := meet C hc
  obtain ⟨x,xt,ce,_⟩ := hc
  let D := connectedComponentIn S y
  have yd : y ∈ D := mem_connectedComponentIn ys
  have non : D.Nonempty := ⟨y,yd⟩
  refine ⟨D,⟨y,ys,rfl⟩,?_⟩
  simp only [g,dif_pos non]
  have eq1 := connectedComponentIn_eq (connectedComponentIn_mono y sub non.choose_spec)
  have eq2 := connectedComponentIn_eq (ce ▸ hy : y ∈ connectedComponentIn T x)
  exact eq1.symm.trans (eq2.symm.trans ce.symm)

theorem shell_meets {E : Set X} (hE : IsOpen E) (escape : (∀ x ∈ E, ∃ C : Set _, C ⊆ E ∧ x ∈ C ∧ IsConnected C ∧
      (∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K)))
    (r : X → ℝ) (hr : Continuous r) (R : ℝ) :
    ∀ C ∈ ({C : Set _ | ∃ x ∈ (E ∩ {x | R < r x}), C = connectedComponentIn (E ∩ {x | R < r x}) x ∧ ¬ (∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K)}),
      (C ∩ {x | x ∈ E ∧ R < r x ∧ r x < R+1}).Nonempty := by
  classical
  let T := E ∩ {x | R < r x}
  have op : IsOpen T := hE.inter (isOpen_lt continuous_const hr)
  rintro C ⟨x,xt,rfl,bad⟩
  let C := connectedComponentIn T x
  have xc : x ∈ C := mem_connectedComponentIn xt
  have subC : C ⊆ T := connectedComponentIn_subset _ _
  by_contra miss
  have far : C ⊆ {y | R+1 ≤ r y} := by
    intro y yc
    change R+1 ≤ r y
    apply le_of_not_gt
    intro h
    exact miss ⟨y,yc,(subC yc).1,(subC yc).2,h⟩
  have far' := closure_minimal far (isClosed_le continuous_const hr)
  obtain ⟨D,ds,xd,conn,away⟩ := escape x xt.1
  have dsC : D ⊆ C := by
    apply conn.isPreconnected.subset_of_closure_inter_subset op.connectedComponentIn ⟨x,xd,xc⟩
    rintro y ⟨ycl,yd⟩
    have ry : R+1 ≤ r y := far' ycl
    have yt : y ∈ T := ⟨ds yd,by change R < r y; linarith⟩
    have yc' := mem_connectedComponentIn yt
    obtain ⟨w,wy,wx⟩ := mem_closure_iff.mp ycl _ op.connectedComponentIn yc'
    have eq : C = connectedComponentIn T y :=
      (connectedComponentIn_eq wx).trans (connectedComponentIn_eq wy).symm
    change y ∈ C
    rw [eq]
    exact yc'
  apply bad
  intro K hK
  obtain ⟨y,yd,yK⟩ := away K hK
  exact ⟨y,dsC yd,yK⟩

end OMA.HarmonicEnds

namespace OMA.R_mo_223506_R1
open OMA.HarmonicEnds OMA.S_mo_223506 Set

/-- The maximum-principle obligation. Each exterior point belongs to a connected
set which leaves every compact set. -/
def H1 : Prop := ∀ N : ℕ, 1 ≤ N → ∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
  (∀ x, InnerProductSpace.HarmonicAt u x) → ∀ M : ℝ, 0 < M →
  (∀ x ∈ {x | M < |u x|}, ∃ C : Set _, C ⊆ {x | M < |u x|} ∧ x ∈ C ∧ IsConnected C ∧
      (∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K))

/-- Analytic finiteness in a bounded annulus, independent of compactification. -/
def H2 : Prop := ∀ N : ℕ, 1 ≤ N → ∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
  (∀ x, InnerProductSpace.HarmonicAt u x) → ∀ M R : ℝ, 0 < M → 0 < R →
  let S := {x | M < |u x| ∧ R < ‖x‖ ∧ ‖x‖ < R+1}
  (connectedComponentIn S '' S).Finite

theorem main : H1 → H2 → type_of% @OMA.S_mo_223506.main := by
  intro glob shells N hn u hu M hm
  let E := {x | M < |u x|}
  have hcont : Continuous u := continuous_iff_continuousAt.mpr (fun x => (hu x).1.continuousAt)
  have hop : IsOpen E := isOpen_lt continuous_const hcont.abs
  have whole := glob N hn u hu M hm
  have cpl : (((↑) : EuclideanSpace ℝ (Fin N) → OnePoint _) '' {x | |u x| ≤ M})ᶜ = (insert OnePoint.infty (((↑) : EuclideanSpace ℝ (Fin N) → OnePoint (EuclideanSpace ℝ (Fin N))) '' E)) := by
    rw [OnePoint.compl_image_coe, Set.insert_eq, union_comm]
    congr 2
    ext x
    simp [E]
  refine ⟨isClosed_le hcont.abs continuous_const,?_,?_⟩
  · rw [cpl]
    exact connected_withInfinity whole
  · rw [cpl]
    apply local_at_infinity
    intro K _ hK
    obtain ⟨r,hr⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
    let R := max r 1
    have pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let J := Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R
    have inc : K ⊆ J := by
      intro x hx
      simpa only [J,Metric.mem_closedBall,dist_zero_right] using (hr x hx).trans (le_max_left r 1)
    have teq : E \ J = E ∩ {x | R < ‖x‖} := by
      ext x
      simp [J,Metric.mem_closedBall,dist_zero_right]
    have sub : {x | x ∈ E ∧ R < ‖x‖ ∧ ‖x‖ < R+1} ⊆ E ∩ {x | R < ‖x‖} :=
      fun _ hx => ⟨hx.1,hx.2.1⟩
    have fin := finite_of_shell sub (shells N hn u hu M R hm pos)
      (shell_meets hop whole (fun x => ‖x‖) continuous_norm R)
    obtain ⟨L,cl,cp,jl,es⟩ := clear_bounded_components hop (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R) (teq.symm ▸ fin)
    exact ⟨L,cl,cp,inc.trans jl,es⟩
end OMA.R_mo_223506_R1
