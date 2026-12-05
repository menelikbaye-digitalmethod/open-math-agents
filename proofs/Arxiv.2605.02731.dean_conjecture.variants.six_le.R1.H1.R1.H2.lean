import OMAReductions.R_Arxiv_2605_02731_dean_conjecture_variants_six_le_R1_H1_R1
section RedScope
namespace OMA.R_Arxiv_2605_02731_dean_conjecture_variants_six_le_R1_H1_R1_H2_R1
open SimpleGraph
def H1:Prop :=
  ∀ (k:ℕ),5≤ k →
    ∀ {V:Type} [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj] (x y:V),
      x ≠ y → 4≤ Fintype.card V →
      (H ⊔ SimpleGraph.fromEdgeSet {s(x,y)}).Connected →
      (∀ r:V,((H ⊔ SimpleGraph.fromEdgeSet {s(x,y)}).induce {v | v ≠ r}).Connected) →
      (∀ u v:V,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ H.degree u ∨ k≤ H.degree v) →
      ∃ a d:ℕ,(d=1 ∨ d=2) ∧ ∀ i < k - 1,∃ p:H.Walk x y,p.IsPath ∧ p.length=a + d * i
def H2:Prop :=
  (∀ (k:ℕ),5≤ k →
    ∀ {V:Type} [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj] (x y:V),
      x ≠ y → 4≤ Fintype.card V →
      (H ⊔ SimpleGraph.fromEdgeSet {s(x,y)}).Connected →
      (∀ r:V,((H ⊔ SimpleGraph.fromEdgeSet {s(x,y)}).induce {v | v ≠ r}).Connected) →
      (∀ u v:V,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ H.degree u ∨ k≤ H.degree v) →
      ∃ a d:ℕ,(d=1 ∨ d=2) ∧ ∀ i < k - 1,∃ p:H.Walk x y,p.IsPath ∧ p.length=a + d * i) →
  ∀ {V:Type} [Fintype V] [DecidableEq V] {k:ℕ},
    8≤ k → Even k → ∀ (G:SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → k≤ G.minDegree → ∃ m ∈ G.cycleLengths,k ∣ m
theorem main:H1 → H2 →
    OMA.R_Arxiv_2605_02731_dean_conjecture_variants_six_le_R1_H1_R1.H2 :=
  fun h1 h2=>h2 h1
end OMA.R_Arxiv_2605_02731_dean_conjecture_variants_six_le_R1_H1_R1_H2_R1
end RedScope
namespace ChildH1
namespace DeanBlocks
open SimpleGraph Finset
def IsTwoConn {W:Type*} (G:SimpleGraph W):Prop :=
  G.Connected ∧ ∀ c:W,(G.induce {v:W | v ≠ c}).Connected
lemma _z191 {W:Type*} {G:SimpleGraph W} {U:Set W}
    {u v:{w:W // w ∈ U}} (h:(G.induce U).Adj u v):G.Adj u.1 v.1:=h
def _z289 {W:Type*} {G:SimpleGraph W} {U:Set W} :
    ∀ {a b:{v:W // v ∈ U}},(G.induce U).Walk a b → G.Walk a.1 b.1
  | _,_,.nil=>.nil
  | _,_,.cons hadj rest=>.cons (_z191 hadj) (_z289 rest)
lemma _z71 {W:Type*} {G:SimpleGraph W} {U:Set W}
    {a b:{v:W // v ∈ U}} (p:(G.induce U).Walk a b) :
    ∀ w ∈ (_z289 p).support,w ∈ U:=by
  induction p with
  | @nil u =>
    intro w hw
    dsimp only [_z289]at hw
    simp only[Walk.support_nil,List.mem_singleton]at hw
    subst hw
    exact u.2
  | @cons u _ _ _ rest ih =>
    intro w hw
    dsimp only [_z289]at hw
    simp only[Walk.support_cons,List.mem_cons]at hw
    rcases hw with rfl | hw
    · exact u.2
    · exact ih w hw
def _z288 {W:Type*} {G:SimpleGraph W} {U:Set W} :
    ∀ {a b:W} (ha:a ∈ U) (hb:b ∈ U) (p:G.Walk a b),
      (∀ w ∈ p.support,w ∈ U) → (G.induce U).Walk ⟨a,ha⟩ ⟨b,hb⟩
  | _,_,_,_,.nil,_=>.nil
  | _,_,ha,hb,.cons (v:=c) hadj rest,hmem =>
    let hc:c ∈ U:=hmem c (by simp)
    let hadj' : (G.induce U).Adj ⟨_,ha⟩ ⟨c,hc⟩:=hadj
    .cons hadj' (_z288 hc hb rest (fun w hw ↦ hmem w (by simp[hw])))
lemma _z116 {W:Type*} {G:SimpleGraph W} {U:Set W} {a b:W}
    (ha:a ∈ U) (hb:b ∈ U) :
    (G.induce U).Reachable ⟨a,ha⟩ ⟨b,hb⟩ ↔
      ∃ p:G.Walk a b,∀ w ∈ p.support,w ∈ U:=by
  constructor
  · rintro ⟨p⟩
    exact ⟨_z289 p,_z71 p⟩
  · rintro ⟨p,hp⟩
    exact ⟨_z288 ha hb p hp⟩
lemma _z59 {W:Type*} {G:SimpleGraph W} {U:Set W} (b:W) (hb:b ∈ U)
    (hreach:∀ a (ha:a ∈ U),(G.induce U).Reachable ⟨b,hb⟩ ⟨a,ha⟩) :
    (G.induce U).Connected :=
  @Connected.mk _ (G.induce U)
    (fun ⟨x,hx⟩ ⟨y,hy⟩ ↦ (hreach x hx).symm.trans (hreach y hy)) ⟨⟨b,hb⟩⟩
lemma _z271 {W:Type*} [DecidableEq W] {G:SimpleGraph W}
    (Q:Finset W) {q z:W} (hq:q ∈ Q) (hz:z ∉ Q) (p:G.Walk q z) :
    ∃ q' ∈ Q,∃ w ∉ Q,G.Adj q' w ∧ w ∈ p.support ∧
      ∃ r:G.Walk q q',∀ t ∈ r.support,t ∈ Q ∧ t ∈ p.support:=by
  induction p with
  | nil=>exact (hz hq).elim
  | @cons a b c hadj rest ih =>
    by_cases hb:b ∈ Q
    · obtain ⟨q',hq'Q,w,hwQ,hadj',hwp,r,hr⟩:=ih hb hz
      refine ⟨q',hq'Q,w,hwQ,hadj',by simp[hwp],.cons hadj r,?_⟩
      intro t ht
      simp only[Walk.support_cons,List.mem_cons]at ht
      rcases ht with rfl | ht
      · exact ⟨hq,by simp⟩
      · exact ⟨(hr t ht).1,by simp[(hr t ht).2]⟩
    · refine ⟨a,hq,b,hb,hadj,by simp,.nil,?_⟩
      intro t ht
      simp only[Walk.support_nil,List.mem_singleton]at ht
      subst ht
      exact ⟨hq,by simp⟩
noncomputable def _z302 {W:Type*} [Fintype W] [DecidableEq W] (G:SimpleGraph W)
    (U:Finset W) (s:W):Finset W:=by
  classical
  exact U.filter (fun v ↦ ∃ p:G.Walk s v,∀ w ∈ p.support,w ∈ U)
lemma _z195 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    {U:Finset W} {s v:W} :
    v ∈ _z302 G U s ↔ v ∈ U ∧ ∃ p:G.Walk s v,∀ w ∈ p.support,w ∈ U:=by
  classical
  simp[_z302]
lemma _z186 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    {U:Finset W} {s:W} (hs:s ∈ U):s ∈ _z302 G U s:=by
  rw[_z195]
  exact ⟨hs,.nil,by simp[hs]⟩
lemma _z221 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    {U:Finset W} {s:W} : _z302 G U s ⊆ U:=by
  intro v hv
  exact (_z195.mp hv).1
lemma _z148 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    {U:Finset W} {s a b:W} (ha:a ∈ _z302 G U s) (hbU:b ∈ U) (hbC:b ∉ _z302 G U s) :
    ¬ G.Adj a b:=by
  intro hadj
  rcases _z195.mp ha with ⟨_,p,hp⟩
  apply hbC
  rw[_z195]
  refine ⟨hbU,p.append (.cons hadj .nil),?_⟩
  intro w hw
  rw[Walk.support_append]at hw
  simp only[Walk.support_cons,Walk.support_nil,List.tail_cons,List.mem_append,
    List.mem_singleton]at hw
  rcases hw with hw | rfl
  · exact hp w hw
  · exact hbU
lemma _z51 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    {U:Finset W} {s a b:W} (ha:a ∈ _z302 G U s) (p:G.Walk a b)
    (hpU:∀ w ∈ p.support,w ∈ U) :
    ∀ w ∈ p.support,w ∈ _z302 G U s:=by
  induction p with
  | nil =>
    intro w hw
    simp only[Walk.support_nil,List.mem_singleton]at hw
    rwa[hw]
  | @cons x y z hadj rest ih =>
    have hyU:y ∈ U:=hpU y (by simp)
    have hyC:y ∈ _z302 G U s:=by
      by_contra hyC
      exact _z148 ha hyU hyC hadj
    intro w hw
    simp only[Walk.support_cons,List.mem_cons]at hw
    rcases hw with rfl | hw
    · exact ha
    · exact ih hyC (fun t ht ↦ hpU t (by simp[ht])) w hw
lemma _z77 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    {U:Finset W} {s:W} (hs:s ∈ U) :
    (G.induce (_z302 G U s:Set W)).Connected:=by
  apply _z59 s (_z186 hs)
  intro a ha
  rcases _z195.mp ha with ⟨_,p,hp⟩
  rw[_z116]
  exact ⟨p,_z51 (_z186 hs) p hp⟩
end DeanBlocks
namespace DeanRootCores
open SimpleGraph DeanBlocks Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
theorem _z115 {U:Finset V} {a b:V} (bOut:b ∉ _z302 G U a) :
    Disjoint (_z302 G U a) (_z302 G U b):=by
  apply Finset.disjoint_left.mpr
  intro w wa wb
  obtain ⟨_,q,stay⟩:=_z195.mp wb
  exact bOut (_z51 wa q.reverse (fun v hv=>stay v (by simpa using hv))
    b q.reverse.end_mem_support)
theorem _z153 {S:Finset V} {r a:V} (hr:r ∈ S) (ha:a ∈ S.erase r)
    (con:(G.induce (S:Set V)).Connected) :
    (G.induce ((insert r (_z302 G (S.erase r) a):Finset V):Set V)).Connected:=by
  let C:=_z302 G (S.erase r) a
  have ac:a ∈ C:=_z186 ha
  have rc:r ∉ C:=fun h=>(mem_erase.mp (_z221 h)).1 rfl
  obtain ⟨p,stay⟩:=(_z116 (U:=(S:Set V)) (mem_erase.mp ha).2 hr).mp
    (con ⟨a,(mem_erase.mp ha).2⟩ ⟨r,hr⟩)
  obtain ⟨t,tc,v,vc,e,vp,_⟩:=_z271 C ac rc p
  have vr:v=r:=by
    by_contra ne
    exact _z148 tc (mem_erase.mpr ⟨ne,stay v vp⟩) vc e
  let B:=insert r C
  have lift (b:V) (hb:b ∈ C) :
      (G.induce (B:Set V)).Reachable ⟨a,mem_insert_of_mem ac⟩ ⟨b,mem_insert_of_mem hb⟩:=by
    obtain ⟨_,q,hq⟩:=_z195.mp hb
    exact (_z116 ..).mpr ⟨q,fun w hw=>mem_insert_of_mem
      (_z51 ac q hq w hw)⟩
  apply _z59 a (mem_insert_of_mem ac)
  intro b hb
  rcases mem_insert.mp hb with h|h
  · subst b
    have edge:(G.induce (B:Set V)).Adj ⟨t,mem_insert_of_mem tc⟩ ⟨r,mem_insert_self ..⟩:=vr ▸ e
    exact (lift t tc).trans edge.reachable
  exact lift b h
theorem _z179 {S:Finset V} {r:(S:Set V)} {a:V}
    (ha:a ∈ S.erase r.val)
    (cut:¬ ((G.induce (S:Set V)).induce {v | v ≠ r}).Connected) :
    ∃ t ∈ S.erase r.val,t ∉ _z302 G (S.erase r.val) a:=by
  by_contra! all
  apply cut
  let A:(S:Set V) := ⟨a,(mem_erase.mp ha).2⟩
  have ar:A ≠ r:=fun e=>(mem_erase.mp ha).1 (congrArg Subtype.val e)
  apply _z59 A ar
  intro b br
  have bu:b.val ∈ S.erase r.val:=mem_erase.mpr ⟨fun e=>br (Subtype.ext e),b.property⟩
  obtain ⟨_,p,seen⟩:=_z195.mp (all b.val bu)
  let U:=S.erase r.val
  let f:G.induce (U:Set V) →g (G.induce (S:Set V)).induce {v | v ≠ r} :=
    ⟨fun v=>⟨⟨v.val,(mem_erase.mp v.property).2⟩,fun e=>(mem_erase.mp v.property).1 (congrArg Subtype.val e)⟩,
      fun e=>e⟩
  exact ((_z116 (U:=(U:Set V)) ha bu).mpr ⟨p,seen⟩).map f
theorem _z278 {S F:Finset V} (sub:F ⊆ S) (size:3≤ F.card)
    (two:IsTwoConn (G.induce (F:Set V))) (r:V) :
    ∃ a ∈ S.erase r,F ⊆ insert r (_z302 G (S.erase r) a):=by
  classical
  obtain ⟨a,hit⟩:=card_pos.mp (show 0 < (F.erase r).card by
    by_cases h:r ∈ F
    · rw[card_erase_of_mem h]; omega
    · rw[erase_eq_of_notMem h]; omega)
  obtain ⟨ar,ha⟩:=mem_erase.mp hit
  refine ⟨a,mem_erase.mpr ⟨ar,sub ha⟩,?_⟩
  intro b hb
  by_cases br:b=r
  · exact mem_insert.mpr (Or.inl br)
  apply mem_insert_of_mem
  apply _z195.mpr
  refine ⟨mem_erase.mpr ⟨br,sub hb⟩,?_⟩
  let A:(F:Set V) := ⟨a,ha⟩
  let B:(F:Set V) := ⟨b,hb⟩
  have path:∃ p:(G.induce (F:Set V)).Walk A B,∀ v ∈ p.support,v.val ≠ r:=by
    by_cases hr:r ∈ F
    · let R:(F:Set V) := ⟨r,hr⟩
      have nr {v:(F:Set V)} (h:v.val ≠ r):v ≠ R:=fun e=>h (congrArg Subtype.val e)
      obtain ⟨p,seen⟩:=(_z116 (U:={v | v ≠ R}) (nr ar) (nr br)).mp
        ((two.2 R) ⟨A,nr ar⟩ ⟨B,nr br⟩)
      exact ⟨p,fun v h e=>seen v h (Subtype.ext e)⟩
    · obtain ⟨p⟩:=two.1 A B
      exact ⟨p,fun v _ e=>hr (e ▸ v.property)⟩
  obtain ⟨p,h⟩:=path
  let f:G.induce (F:Set V) ↪g G:=Embedding.induce _
  refine ⟨p.map f.toHom,?_⟩
  intro v hv
  have seen:v ∈ p.support.map f.toHom:=(Walk.support_map f.toHom p) ▸ hv
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp seen
  exact mem_erase.mpr ⟨h w hw,sub w.property⟩
def _z225 (G:SimpleGraph V) (S P:Finset V):Prop :=
  ∃ a ∈ S,∃ N:Finset V,N ⊆ S ∧ (∀ b ∈ N,G.Adj a b) ∧
    (3≤ N.card ∨ (a ∈ P ∧ 2≤ N.card))
theorem _z257 {S P:Finset V} (pc:P.card≤ 2) (r:V)
    (hit:∀ a ∈ S.erase r,(_z302 G (S.erase r) a ∩ P).Nonempty)
    (h:_z225 G S P) :
    ∃ a ∈ S.erase r,_z225 G (insert r (_z302 G (S.erase r) a))
      (insert r (_z302 G (S.erase r) a ∩ P)):=by
  classical
  let U:=S.erase r
  let C:=_z302 G U
  obtain ⟨b,bs,N,ns,edges,large⟩:=h
  by_cases br:b=r
  · subst b
    have inU {v} (hv:v ∈ N):v ∈ U:=mem_erase.mpr ⟨(edges v hv).ne.symm,ns hv⟩
    have pigeon:(P.erase r).card < N.card:=by
      rcases large with ln|⟨rp,ln⟩
      · have le:=card_le_card (erase_subset r P); omega
      · rw[card_erase_of_mem rp]; omega
    let f (a:V):=if ha:a ∈ N then (hit a (inU ha)).choose else r
    have hf {a:V} (ha:a ∈ N):f a ∈ C a ∩ P:=by
      simpa only [f,dif_pos ha] using (hit a (inU ha)).choose_spec
    obtain ⟨a,ha,b,hb,ab,equal⟩:=exists_ne_map_eq_of_card_lt_of_maps_to (f:=f) pigeon (by
      intro a ha
      have h:=mem_inter.mp (hf ha)
      exact mem_erase.mpr ⟨(mem_erase.mp (_z221 h.1)).1,h.2⟩)
    have bC:b ∈ C a:=by
      by_contra miss
      have aC:=(mem_inter.mp (hf ha)).1
      have bC:=(mem_inter.mp (hf hb)).1
      exact Finset.disjoint_left.mp (_z115 miss) aC (equal ▸ bC)
    refine ⟨a,inU ha,r,mem_insert_self ..,{a,b},?_,?_,Or.inr ⟨mem_insert_self ..,(card_pair ab).ge⟩⟩
    · exact insert_subset (mem_insert_of_mem (_z186 (inU ha))) (singleton_subset_iff.mpr (mem_insert_of_mem bC))
    · intro u hu
      rcases (show u=a ∨ u=b by simpa using hu) with rfl|rfl
      · exact edges _ ha
      · exact edges _ hb
  · have bu:b ∈ S.erase r:=mem_erase.mpr ⟨br,bs⟩
    have bc:b ∈ C b:=_z186 bu
    refine ⟨b,bu,b,mem_insert_of_mem bc,N,?_,edges,large.imp_right (fun ⟨bp,sz⟩ =>
      ⟨mem_insert_of_mem (mem_inter.mpr ⟨bc,bp⟩),sz⟩)⟩
    intro a ha
    by_cases ar:a=r
    · exact mem_insert.mpr (Or.inl ar)
    apply mem_insert_of_mem
    by_contra miss
    exact _z148 bc (mem_erase.mpr ⟨ar,ns ha⟩) miss (edges a ha)
def _z149 (G:SimpleGraph V) (B:Finset V):Prop :=
  ∃ f:V → V,(∀ a,f a ∈ B) ∧ (∀ a ∈ B,f a=a) ∧
    ∀ a ∉ B,∀ b,G.Adj a b → f a=f b
theorem _z171 {S:Finset V} {r a:V} (hr:r ∈ S) (old:_z149 G S) :
    _z149 G (insert r (_z302 G (S.erase r) a)):=by
  classical
  let C:=_z302 G (S.erase r) a
  let W:=insert r C
  obtain ⟨f,_,fix,edge⟩:=old
  let g (v:V):=if v ∈ W then v else r
  have ws:W ⊆ S:=insert_subset hr (_z221.trans (erase_subset ..))
  refine ⟨fun v=>g (f v),fun v=>?_,fun v hv=>?_,?_⟩
  · change (if f v ∈ W then f v else r) ∈ W
    split
    · assumption
    · exact mem_insert_self ..
  · change g (f v)=v
    rw[fix _ (ws hv)]
    exact if_pos hv
  · intro v hv w vw
    change g (f v)=g (f w)
    by_cases vs:v ∈ S
    · by_cases win:w ∈ S
      · rw[fix _ vs,fix _ win,show g v=r from if_neg hv]
        by_cases wk:w ∈ W
        · rw[show g w=w from if_pos wk]
          refine ((mem_insert.mp wk).resolve_right (fun wc=>?_)).symm
          have vr:v ≠ r:=fun eq=>hv (mem_insert.mpr (Or.inl eq))
          exact _z148 wc (mem_erase.mpr ⟨vr,vs⟩) (fun h=>hv (mem_insert_of_mem h)) vw.symm
        exact (if_neg wk).symm
      exact congrArg g (edge w win v vw.symm).symm
    exact congrArg g (edge v vs w vw)
def _z172 (G:SimpleGraph V) (M:Finset V):Prop :=
  ∃ B P:Finset V,P ⊆ B ∧ P.card≤ 2 ∧ P.card < B.card ∧ 2≤ B.card ∧
      IsTwoConn (G.induce (B:Set V)) ∧ _z149 G B ∧
      (∀ v ∈ B,v ∈ M → v ∈ P) ∧ (∀ v ∈ B,∀ w ∉ B,G.Adj v w → v ∈ P)
theorem _z190 (M:Finset V) (marks:M.card≤ 2) (n:2≤ Fintype.card V)
    (con:G.Connected)
    (start:M.card≤ 1 ∨ (∃ F:Finset V,3≤ F.card ∧ IsTwoConn (G.induce (F:Set V))) ∨
      ∃ a,∃ N:Finset V,(∀ b ∈ N,G.Adj a b) ∧ (3≤ N.card ∨ (a ∈ M ∧ 2≤ N.card))) :
    _z172 G M:=by
  classical
  let viable (S P:Finset V):=P ⊆ S ∧ P.card≤ 2 ∧ 2≤ S.card ∧
    (G.induce (S:Set V)).Connected ∧ _z149 G S ∧ (∀ v ∈ S,v ∈ M → v ∈ P) ∧
    (∀ v ∈ S,∀ w ∉ S,G.Adj v w → v ∈ P) ∧
    (P.card≤ 1 ∨ (∃ F:Finset V,F ⊆ S ∧ 3≤ F.card ∧ IsTwoConn (G.induce (F:Set V))) ∨ _z225 G S P)
  let prop (m:ℕ):=∃ S P,viable S P ∧ S.card=m
  have init:viable univ M:=by
    refine ⟨subset_univ _,marks,by simpa using n,?_,⟨id,mem_univ,fun _ _=>rfl,fun a ha=>(ha (mem_univ a)).elim⟩,fun _ _ h=>h,fun _ _ w hw=>(hw (mem_univ w)).elim,?_⟩
    · let emb:G →g G.induce ((univ:Finset V):Set V) := ⟨fun a=>⟨a,mem_univ _⟩,fun e=>e⟩
      exact @Connected.mk _ _ (fun a b=>(con a.val b.val).map emb) ⟨emb con.nonempty.some⟩
    · rcases start with l|⟨F,hs,ht⟩|⟨a,N,e,h⟩
      · exact Or.inl l
      · exact Or.inr (Or.inl ⟨F,subset_univ _,hs,ht⟩)
      · exact Or.inr (Or.inr ⟨a,mem_univ _,N,subset_univ _,e,h⟩)
  have hex:∃ m,prop m := ⟨_,univ,M,init,rfl⟩
  obtain ⟨S,P,⟨ps,pc,sc,conn,proj,mark,bound,keep⟩,sn⟩:=Nat.find_spec hex
  have minl {W D:Finset V} (v:viable W D):S.card≤ W.card:=sn ▸ Nat.find_min' hex ⟨W,D,v,rfl⟩
  have interior:P.card < S.card:=by
    rcases keep with l|⟨F,sub,sz,_⟩|⟨a,ha,N,ns,edges,large⟩
    · omega
    · have:=card_le_card sub; omega
    · have notMem:a ∉ N:=fun h=>(edges a h).ne rfl
      have extra:=card_le_card (insert_subset ha ns)
      rw[card_insert_of_notMem notMem]at extra
      rcases large with h|⟨_,h⟩ <;> omega
  refine ⟨S,P,ps,pc,interior,sc,⟨conn,?_⟩,proj,mark,bound⟩
  intro r
  by_contra cut
  let U:=S.erase r.val
  let C (a:V):=_z302 G U a
  have pick (a:V) (ha:a ∈ U) (port:(C a ∩ P).card≤ 1)
      (seed:C a ∩ P = ∅ ∨ (∃ F:Finset V,F ⊆ insert r.val (C a) ∧ 3≤ F.card ∧ IsTwoConn (G.induce (F:Set V))) ∨
        _z225 G (insert r.val (C a)) (insert r.val (C a ∩ P))) :
      False:=by
    let W:=insert r.val (C a)
    let D:=insert r.val (C a ∩ P)
    have ca:a ∈ C a:=_z186 ha
    have rw' : r.val ∉ C a:=fun h=>(mem_erase.mp (_z221 h)).1 rfl
    have ws:W ⊆ S:=insert_subset r.property (_z221.trans (erase_subset ..))
    have dw:D ⊆ W:=insert_subset_insert _ inter_subset_left
    have vs:viable W D:=by
      refine ⟨dw,(card_insert_le ..).trans (by omega),?_,_z153 r.property ha conn,_z171 r.property proj,?_,?_,?_⟩
      · have h:=card_le_card (show ({a,r.val} : Finset V) ⊆ W from insert_subset (mem_insert_of_mem ca)
            (singleton_subset_iff.mpr (mem_insert_self ..)))
        rwa[card_pair (mem_erase.mp ha).1]at h
      · intro v hv hm
        exact (mem_insert.mp hv).elim (fun e=>mem_insert.mpr (Or.inl e))
          (fun hc=>mem_insert_of_mem (mem_inter.mpr ⟨hc,mark v (ws hv) hm⟩))
      · intro v hv w hw e
        rcases mem_insert.mp hv with eq|hc
        · exact mem_insert.mpr (Or.inl eq)
        by_cases win:w ∈ S
        · have wr:w ≠ r.val:=fun eq=>hw (eq ▸ mem_insert_self ..)
          exact (_z148 hc (mem_erase.mpr ⟨wr,win⟩) (fun h=>hw (mem_insert_of_mem h)) e).elim
        exact mem_insert_of_mem (mem_inter.mpr ⟨hc,bound v (ws hv) w win e⟩)
      · rcases seed with e|s'
        · exact Or.inl (by simp[D,e])
        exact Or.inr s'
    obtain ⟨t,ht,htc⟩:=_z179 (r:=r) ha cut
    have neq:W ≠ S:=fun eq=>(show t ∉ W from fun h=>(mem_insert.mp h).elim (mem_erase.mp ht).1 htc)
      (eq ▸ (mem_erase.mp ht).2)
    exact (Nat.not_lt_of_ge (minl vs)) (card_lt_card (ssubset_of_subset_of_ne ws neq))
  by_cases free:∃ a ∈ U,C a ∩ P = ∅
  · obtain ⟨a,ha,empty⟩:=free
    exact pick a ha (by simp[empty]) (Or.inl empty)
  have hit (a:V) (ha:a ∈ U):(C a ∩ P).Nonempty :=
    nonempty_iff_ne_empty.mpr (fun eq=>free ⟨a,ha,eq⟩)
  have ports (a:V) (ha:a ∈ U):(C a ∩ P).card < P.card:=by
    obtain ⟨t,ht,tc⟩:=_z179 (r:=r) ha cut
    obtain ⟨w,hw⟩:=hit t ht
    obtain ⟨wt,wp⟩:=mem_inter.mp hw
    apply card_lt_card (ssubset_of_subset_of_ne inter_subset_right ?_)
    intro eq
    have wc:=(mem_inter.mp (show w ∈ C a ∩ P by rwa[eq])).1
    exact Finset.disjoint_left.mp (_z115 tc) wc wt
  rcases keep with le|⟨F,fs,sz,fc⟩|branch
  · obtain ⟨a,ha⟩:=card_pos.mp (show 0 < U.card by rw[show U.card=_ from card_erase_of_mem r.property]; omega)
    have pos:=card_pos.mpr (hit a ha)
    have lt:=ports a ha
    omega
  · obtain ⟨a,ha,sub⟩:=_z278 fs sz fc r.val
    exact pick a ha (by have:=ports a ha; omega) (Or.inr (Or.inl ⟨F,sub,sz,fc⟩))
  obtain ⟨a,ha,h⟩:=_z257 pc r.val hit branch
  exact pick a ha (by have:=ports a ha; omega) (Or.inr (Or.inr h))
omit [Fintype V] in
theorem _z208 {M:Finset V} {a b:V} (aM:a ∉ M)
    (adj:G.Adj a b) (only:∀ w,G.Adj a w → w=b):_z172 G M:=by
  let B:=({a,b} : Finset V)
  let A:(B:Set V) := ⟨a,by simp[B]⟩
  let Z:(B:Set V) := ⟨b,by simp[B]⟩
  have slots (r:(B:Set V)):r=A ∨ r=Z :=
    (show r.val=a ∨ r.val=b by simpa[B] using r.property).imp Subtype.ext Subtype.ext
  have az:A ≠ Z:=fun e=>adj.ne (congrArg Subtype.val e)
  have sub:({b} : Finset V) ⊆ B:=singleton_subset_iff.mpr Z.property
  have size:B.card=2:=card_pair adj.ne
  refine ⟨B,{b},sub,by simp,by simp[size],size.ge,⟨?_,?_⟩,?_,?_,?_⟩
  · have e:(G.induce (B:Set V)).Adj A Z:=adj
    have reach (v:(B:Set V)):(G.induce (B:Set V)).Reachable A v :=
      (slots v).elim (fun h=>h ▸ Reachable.refl _) (fun h=>h ▸ e.reachable)
    exact @Connected.mk _ _ (fun u v=>(reach u).symm.trans (reach v)) ⟨A⟩
  · intro r
    obtain ⟨w,wr⟩:∃ w:(B:Set V),w ≠ r :=
      (slots r).elim (fun h=>⟨Z,h ▸ az.symm⟩) (fun h=>⟨A,h ▸ az⟩)
    apply _z59 w wr
    intro u ur
    change u ≠ r at ur
    have eq:w=u:=by
      rcases slots r with hr|hr
      · exact ((slots w).resolve_left (fun h=>wr (h.trans hr.symm))).trans
          ((slots u).resolve_left (fun h=>ur (h.trans hr.symm))).symm
      · exact ((slots w).resolve_right (fun h=>wr (h.trans hr.symm))).trans
          ((slots u).resolve_right (fun h=>ur (h.trans hr.symm))).symm
    subst u
    exact Reachable.refl _
  · refine ⟨fun v=>if v=a then a else b,fun v=>?_,fun v hv=>?_,?_⟩
    · change (if v=a then a else b) ∈ B
      split <;> simp[B]
    · rcases mem_insert.mp hv with rfl|h
      · simp
      obtain rfl:=mem_singleton.mp h
      simp[adj.ne.symm]
    · intro v hv w e
      have va:v ≠ a:=fun eq=>hv (mem_insert.mpr (Or.inl eq))
      have wa:w ≠ a:=fun eq=>hv ((only v (eq ▸ e.symm)) ▸ Z.property)
      simp[va,wa]
  · intro v hv vm
    rcases mem_insert.mp hv with rfl|h
    · exact (aM vm).elim
    exact h
  · intro v hv w hw e
    rcases mem_insert.mp hv with rfl|h
    · exact (hw ((only w e) ▸ Z.property)).elim
    exact h
theorem _z53 [DecidableRel G.Adj] (M:Finset V) (marks:M.card≤ 2)
    (n:2≤ Fintype.card V) (con:G.Connected) :
    _z172 G M ∨ (M.card=2 ∧ (∀ a ∈ M,G.degree a=1) ∧ ∀ a ∉ M,G.degree a=2):=by
  classical
  by_cases ok:_z172 G M
  · exact Or.inl ok
  right
  have noBranch (a:V):¬ (3≤ G.degree a ∨ (a ∈ M ∧ 2≤ G.degree a)):=by
    intro h
    exact ok (_z190 M marks n con (Or.inr (Or.inr ⟨a,G.neighborFinset a,
      fun b hb=>(G.mem_neighborFinset _ _).mp hb,by simpa only [card_neighborFinset_eq_degree] using h⟩)))
  have pos (a:V):0 < G.degree a:=by
    obtain ⟨b,_,ne⟩:=exists_mem_notMem_of_card_lt_card (s:={a}) (t:=univ)
      (by rw[card_singleton,card_univ]; omega)
    obtain ⟨p⟩:=con a b
    have ab:a ≠ b:=fun h=>ne (mem_singleton.mpr h.symm)
    obtain ⟨b,e,_⟩:=p.exists_eq_cons_of_ne ab
    exact (G.degree_pos_iff_exists_adj _).mpr ⟨b,e⟩
  have full:¬ M.card≤ 1:=fun le=>ok (_z190 M marks n con (Or.inl le))
  refine ⟨by omega,fun a am=>?_,fun a am=>?_⟩
  · have lt:¬ 2≤ G.degree a:=fun h=>noBranch a (Or.inr ⟨am,h⟩)
    have:=pos a
    omega
  · have h3:¬ 3≤ G.degree a:=fun h=>noBranch a (Or.inl h)
    by_contra ne
    have da:(G.neighborFinset a).card=1:=by
      rw[card_neighborFinset_eq_degree]
      have:=pos a
      omega
    obtain ⟨b,hb⟩:=card_eq_one.mp da
    have adj:G.Adj a b:=(G.mem_neighborFinset _ _).mp (by rw[hb]; simp)
    exact ok (_z208 am adj (fun w e=>mem_singleton.mp (hb ▸ (G.mem_neighborFinset _ _).mpr e)))
theorem _z135 {M S:Finset V} {p:V} (hp:p ∈ S) (sz:2≤ S.card)
    (con:(G.induce (S:Set V)).Connected) (proj:_z149 G S)
    (mark:∀ v ∈ S,v ∈ M → v=p) (border:∀ v ∈ S,∀ w ∉ S,G.Adj v w → v=p) :
    ∃ D:Finset V,∃ q ∈ D,2≤ D.card ∧ IsTwoConn (G.induce (D:Set V)) ∧ _z149 G D ∧
      (∀ v ∈ D,v ∈ M → v=q) ∧ (∀ v ∈ D,∀ w ∉ D,G.Adj v w → v=q):=by
  classical
  generalize hn:S.card=n
  induction n using Nat.strongRecOn generalizing S p with
  | ind n ih =>
    by_cases all:∀ r:(S:Set V),((G.induce (S:Set V)).induce {v | v ≠ r}).Connected
    · exact ⟨S,p,hp,sz,⟨con,all⟩,proj,mark,border⟩
    push Not at all
    obtain ⟨r,cut⟩:=all
    let U:=S.erase r.val
    obtain ⟨a,ha,no⟩:∃ a ∈ U,p ∉ _z302 G U a:=by
      by_cases pr:p=r.val
      · obtain ⟨a,ha⟩:=card_pos.mp (show 0 < U.card by dsimp[U]; rw[card_erase_of_mem r.property]; omega)
        exact ⟨a,ha,fun h=>(mem_erase.mp (_z221 h)).1 pr⟩
      obtain ⟨a,ha,out⟩:=_z179 (G:=G) (r:=r) (mem_erase.mpr ⟨pr,hp⟩) cut
      exact ⟨a,ha,fun h=>Finset.disjoint_left.mp (_z115 out) (_z186 (mem_erase.mpr ⟨pr,hp⟩)) h⟩
    let C:=_z302 G U a
    let W:=insert r.val C
    have ws:W ⊆ S:=insert_subset r.property (_z221.trans (erase_subset ..))
    have ac:a ∈ C:=_z186 ha
    have enough:2≤ W.card:=by
      have lim:=card_le_card (show ({a,r.val} : Finset V) ⊆ W from
        insert_subset (mem_insert_of_mem ac) (singleton_subset_iff.mpr (mem_insert_self ..)))
      rwa[card_pair (mem_erase.mp ha).1]at lim
    obtain ⟨w,hw,out⟩:=_z179 (G:=G) (r:=r) ha cut
    have small:=card_lt_card (ssubset_of_subset_of_ne ws (fun eq=>(show w ∉ W from fun h =>
      (mem_insert.mp h).elim (mem_erase.mp hw).1 out) (eq ▸ (mem_erase.mp hw).2)))
    apply ih W.card (by omega) (mem_insert_self ..) enough (_z153 r.property ha con)
      (_z171 r.property proj) _ _ rfl
    · intro v hv vm
      exact (mem_insert.mp hv).resolve_right (fun vc=>no ((mark v (ws hv) vm) ▸ vc))
    · intro v hv w nw edge
      apply (mem_insert.mp hv).resolve_right
      intro vc
      by_cases ws' : w ∈ S
      · exact _z148 vc (mem_erase.mpr ⟨fun eq=>nw (mem_insert.mpr (Or.inl eq)),ws'⟩)
          (fun h=>nw (mem_insert_of_mem h)) edge
      exact no ((border v (ws hv) w ws' edge) ▸ vc)
theorem _z150 {M:Finset V} {r a:V} (ar:a ≠ r)
    (con:G.Connected) (clear:∀ w ∈ _z302 G (univ.erase r) a,w ∉ M) :
    ∃ D:Finset V,∃ q ∈ D,2≤ D.card ∧ IsTwoConn (G.induce (D:Set V)) ∧ _z149 G D ∧
      (∀ v ∈ D,v ∈ M → v=q) ∧ (∀ v ∈ D,∀ w ∉ D,G.Adj v w → v=q):=by
  classical
  let U:=(univ:Finset V).erase r
  let C:=_z302 G U a
  have ha:a ∈ U:=mem_erase.mpr ⟨ar,mem_univ _⟩
  have ac:a ∈ C:=_z186 ha
  have base:_z149 G univ :=
    ⟨id,mem_univ,fun _ _=>rfl,fun v hv=>(hv (mem_univ v)).elim⟩
  have conn:(G.induce ((univ:Finset V):Set V)).Connected:=by
    let f:G →g G.induce ((univ:Finset V):Set V) := ⟨fun v=>⟨v,mem_univ _⟩,fun e=>e⟩
    exact @Connected.mk _ _ (fun v w=>(con v.val w.val).map f) ⟨f a⟩
  apply _z135 (S:=insert r C) (mem_insert_self ..) _
    (_z153 (mem_univ r) ha conn) (_z171 (mem_univ r) base) _ _
  · have le:=card_le_card (insert_subset (mem_insert_of_mem ac)
        (singleton_subset_iff.mpr (mem_insert_self r C)):({a,r} : Finset V) ⊆ insert r C)
    rwa[card_pair ar]at le
  · intro v hv vm
    exact (mem_insert.mp hv).resolve_right (fun vc=>clear v vc vm)
  · intro v hv w out e
    exact (mem_insert.mp hv).resolve_right (fun vc=>_z148 vc
      (mem_erase.mpr ⟨fun eq=>out (mem_insert.mpr (Or.inl eq)),mem_univ _⟩)
      (fun h=>out (mem_insert_of_mem h)) e)
end DeanRootCores
namespace DeanPolygons
open SimpleGraph
variable {V:Type*} {G:SimpleGraph V}
def _z303 (G:SimpleGraph V) (S:Set V) (x y:V) (n:ℕ):Prop :=
  ∃ p:G.Walk x y,p.IsPath ∧ p.length=n ∧ ∀ v ∈ p.support,v ∈ S
def _z298 (S T:Set V) (v:V):Prop:=∀ z ∈ S,z ∈ T → z=v
private theorem _z275 {S:Set V} {x y:V} (h:G.Adj x y) (hx:x ∈ S) (hy:y ∈ S) :
    _z303 G S x y 1:=by
  refine ⟨.cons h .nil,Walk.IsPath.cons Walk.IsPath.nil (by simpa using h.ne),rfl,?_⟩
  intro v hv
  simp at hv
  rcases hv with rfl | rfl <;> assumption
theorem _z267 {S T:Set V} {x y z:V} {n m:ℕ}
    (p:_z303 G S x y n) (q:_z303 G T y z m) (h:_z298 S T y) :
    _z303 G (S ∪ T) x z (n+m):=by
  rcases p with ⟨p,hp,rfl,hs⟩
  rcases q with ⟨q,hq,rfl,ht⟩
  refine ⟨p.append q,?_,Walk.length_append _ _,?_⟩
  · rw[Walk.isPath_def,Walk.support_append,List.nodup_append']
    refine ⟨hp.support_nodup,hq.support_nodup.tail,List.disjoint_left.mpr ?_⟩
    intro v hv hw
    have eq:=h v (hs v hv) (ht v (List.mem_of_mem_tail hw))
    subst v
    have head:q.support=y :: q.support.tail:=by cases q <;> rfl
    have nd:=hq.support_nodup
    rw[head,List.nodup_cons]at nd
    exact nd.1 hw
  · intro v hv
    rw[Walk.support_append,List.mem_append]at hv
    exact hv.elim (fun hv=>Or.inl (hs v hv)) (fun hv=>Or.inr (ht v (List.mem_of_mem_tail hv)))
inductive Polygon (G:SimpleGraph V):ℕ → V → V → Set V → ℕ → Prop
  | edge (d) {x y} (adj:G.Adj x y):Polygon G d x y {x,y} 0
  | triangle {x u y S T s t} (base:G.Adj x y)
      (left:Polygon G 1 x u S s) (right:Polygon G 1 u y T t) (join:_z298 S T u) :
      Polygon G 1 x y (S ∪ T) (s+t+1)
  | quadrangle {x u v y S T U s t r} (base:G.Adj x y)
      (left:Polygon G 2 x u S s) (middle:Polygon G 2 u v T t)
      (right:Polygon G 2 v y U r) (first:_z298 S T u) (second:_z298 (S ∪ T) U v) :
      Polygon G 2 x y ((S ∪ T) ∪ U) (s+t+r+1)
theorem Polygon.ends {d x y S n} (p:Polygon G d x y S n):x ∈ S ∧ y ∈ S:=by
  induction p with
  | edge=>simp
  | triangle _ _ _ _ hl hr=>exact ⟨Or.inl hl.1,Or.inr hr.2⟩
  | quadrangle _ _ _ _ _ _ hl _ hr=>exact ⟨Or.inl (Or.inl hl.1),Or.inr hr.2⟩
private theorem _z260 {i s t:ℕ} (hi:i≤ s+t) :
    ∃ a≤ s,∃ b≤ t,i=a+b:=by
  refine ⟨min i s,Nat.min_le_right _ _,i-min i s,?_,?_⟩ <;> omega
theorem Polygon.paths {d x y S n} (p:Polygon G d x y S n) :
    ∀ i≤ n,_z303 G S x y (1+d*i):=by
  induction p with
  | edge d h =>
    intro i hi
    have:i=0:=by omega
    simpa[this] using _z275 h (by simp:_ ∈ ({_,_} : Set V)) (by simp)
  | triangle h l r j il ir =>
    intro i hi
    cases i with
    | zero=>simpa using _z275 h (Or.inl l.ends.1) (Or.inr r.ends.2)
    | succ i =>
      obtain ⟨a,ha,b,hb,eq⟩:=_z260 (Nat.le_of_succ_le_succ hi)
      convert _z267 (il a ha) (ir b hb) j using 1
      omega
  | quadrangle h l m r j j' il im ir =>
    intro i hi
    cases i with
    | zero=>simpa using _z275 h (Or.inl (Or.inl l.ends.1)) (Or.inr r.ends.2)
    | succ i =>
      obtain ⟨w,hw,c,hc,eq⟩:=_z260 (Nat.le_of_succ_le_succ hi)
      obtain ⟨a,ha,b,hb,eq'⟩:=_z260 hw
      convert _z267 (_z267 (il a ha) (im b hb) j) (ir c hc) j' using 1
      omega
end DeanPolygons
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
structure ExteriorBlock (G:SimpleGraph V) (C:Finset V) (y z:V) where
  B:Finset V
  P:Finset V
  sub:B ⊆ C
  ports:P ⊆ B
  few:P.card≤ 2
  interior:P.card < B.card
  size:2≤ B.card
  two:IsTwoConn (G.induce (B:Set V))
  f:V → V
  image:∀ v ∈ C,f v ∈ B
  fix:∀ v ∈ B,f v=v
  edge:∀ v ∈ C,v ∉ B → ∀ w ∈ C,G.Adj v w → f v=f w
  mark:∀ v ∈ B,v=y ∨ v=z → v ∈ P
  boundary:∀ v ∈ B,∀ w ∈ C,w ∉ B → G.Adj v w → v ∈ P
omit [Fintype V] in
theorem _z32 {C:Finset V} {y z:V} (M:Finset (C:Set V))
    (marked:∀ v,v ∈ M ↔ v.val=y ∨ v.val=z)
    (D Q:Finset (C:Set V)) (qs:Q ⊆ D) (qc:Q.card≤ 2) (ds:Q.card < D.card)
    (sz:2≤ D.card) (con:IsTwoConn ((G.induce (C:Set V)).induce (D:Set (C:Set V))))
    (g:↥(C:Set V) → ↥(C:Set V)) (img:∀ a,g a ∈ D) (fix:∀ a ∈ D,g a=a)
    (edge:∀ a ∉ D,∀ b,(G.induce (C:Set V)).Adj a b → g a=g b)
    (mark:∀ v ∈ D,v ∈ M → v ∈ Q)
    (bound:∀ v ∈ D,∀ w ∉ D,(G.induce (C:Set V)).Adj v w → v ∈ Q) :
    ∃ E:ExteriorBlock G C y z,E.P=Q.map (Function.Embedding.subtype _) ∧ E.B=D.map (Function.Embedding.subtype _) ∧
      ∀ v:(C:Set V),E.f v.val=(g v).val:=by
  classical
  let inc:(C:Set V) ↪ V:=Function.Embedding.subtype _
  let B:=D.map inc
  let P:=Q.map inc
  have sub {v:V} (h:v ∈ B):v ∈ C:=by
    obtain ⟨w,_,rfl⟩:=mem_map.mp h
    exact w.property
  have inside (v:(C:Set V)):v.val ∈ B ↔ v ∈ D:=mem_map' inc
  let lift (v:(B:Set V)):(D:Set (C:Set V)) :=
    ⟨⟨v.val,sub v.property⟩,(inside _).mp v.property⟩
  let down:(G.induce (C:Set V)).induce (D:Set (C:Set V)) →g G.induce (B:Set V) :=
    ⟨fun a=>⟨a.val.val,(inside _).mpr a.property⟩,fun e=>e⟩
  have two:IsTwoConn (G.induce (B:Set V)):=by
    refine ⟨@Connected.mk _ _ (fun a b=>(con.1 (lift a) (lift b)).map down)
      ⟨down con.1.nonempty.some⟩,?_⟩
    intro r
    let d:((G.induce (C:Set V)).induce (D:Set (C:Set V))).induce {v | v ≠ lift r} →g (G.induce (B:Set V)).induce {v | v ≠ r} :=
      {toFun:=fun v:{v // v ≠ lift r}=>⟨down v.val,fun eq =>
        v.property (Subtype.ext (Subtype.ext (congrArg (fun w:(B:Set V)=>w.val) eq)))⟩
       map_rel':=fun e=>e}
    let up (v:{v:(B:Set V) // v ≠ r}):{v // v ≠ lift r} :=
      ⟨lift v.val,fun eq=>v.property (congrArg down eq)⟩
    exact @Connected.mk _ _ (fun a b=>((con.2 (lift r)) (up a) (up b)).map d)
      ⟨d (con.2 (lift r)).nonempty.some⟩
  let f (v:V):=if h:v ∈ C then (g ⟨v,h⟩).val else v
  refine ⟨⟨B,P,fun _ h=>sub h,(map_subset_map.mpr qs),by simpa[P] using qc,by simpa[P,B] using ds,
    by simpa[B] using sz,two,f,?_,?_,?_,?_,?_⟩,rfl,rfl,fun v=>dif_pos v.property⟩
  · intro v hv
    simpa[f,hv] using (inside _).mpr (img ⟨v,hv⟩)
  · intro v hv
    have cv:=sub hv
    simpa[f,cv] using congrArg Subtype.val (fix ⟨v,cv⟩ ((inside _).mp hv))
  · intro v vc outside w wc adj
    simpa[f,vc,wc] using congrArg Subtype.val (edge ⟨v,vc⟩ (fun h=>outside ((inside _).mpr h)) ⟨w,wc⟩ adj)
  · intro v hv h
    exact mem_map.mpr ⟨⟨v,sub hv⟩,mark _ ((inside _).mp hv) ((marked _).mpr h),rfl⟩
  · intro v hv w wc miss adj
    exact mem_map.mpr ⟨⟨v,sub hv⟩,bound _ ((inside _).mp hv) ⟨w,wc⟩
      (fun h=>miss ((inside _).mpr h)) adj,rfl⟩
omit [Fintype V] in
theorem _z66 {C:Finset V} {y z:V} (M:Finset (C:Set V))
    (marked:∀ v,v ∈ M ↔ v.val=y ∨ v.val=z)
    (D Q:Finset (C:Set V)) (qs:Q ⊆ D) (qc:Q.card≤ 2) (ds:Q.card < D.card)
    (sz:2≤ D.card) (con:IsTwoConn ((G.induce (C:Set V)).induce (D:Set (C:Set V))))
    (proj:_z149 (G.induce (C:Set V)) D)
    (mark:∀ v ∈ D,v ∈ M → v ∈ Q)
    (bound:∀ v ∈ D,∀ w ∉ D,(G.induce (C:Set V)).Adj v w → v ∈ Q) :
    ∃ E:ExteriorBlock G C y z,E.P=Q.map (Function.Embedding.subtype _) ∧ E.B=D.map (Function.Embedding.subtype _):=by
  obtain ⟨g,img,fix,edge⟩:=proj
  obtain ⟨E,ep,eb,_⟩:=_z32 M marked D Q qs qc ds sz con g img fix edge mark bound
  exact ⟨E,ep,eb⟩
omit [Fintype V] in
theorem _z47 {C:Finset V} {y z:V} (M:Finset (C:Set V))
    (marked:∀ v,v ∈ M ↔ v.val=y ∨ v.val=z)
    (good:_z172 (G.induce (C:Set V)) M):Nonempty (ExteriorBlock G C y z):=by
  obtain ⟨D,Q,qs,qc,ds,sz,con,proj,mark,bound⟩:=good
  obtain ⟨E,_,_⟩:=_z66 M marked D Q qs qc ds sz con proj mark bound
  exact ⟨E⟩
variable {C:Finset V} {y z:V}
omit [Fintype V] [DecidableEq V] in
theorem _z165 (f:V → V) {a b:V} (p:G.Walk a b)
    (h:∀ v ∈ p.support,∀ w ∈ p.support,G.Adj v w → f v=f w) :
    ∀ w ∈ p.support,f w=f a:=by
  induction p with
  | nil=>simp
  | @cons a t b at' q ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hq
    · rfl
    exact (ih (fun v hv u hu=>h v (List.mem_cons_of_mem _ hv) u (List.mem_cons_of_mem _ hu)) w hq).trans
      (h a (by simp) t (by simp) at').symm
theorem ExteriorBlock.approach (E:ExteriorBlock G C y z) {a t:V} (p:G.Walk a t)
    (stay:∀ w ∈ p.support,w ∈ C) (endB:t ∈ E.B) :
    ∃ m,_z303 G {w | w ∈ p.support ∧ w ∈ C ∧ E.f w=E.f a} a (E.f a) m ∧
      (a ∉ E.B → E.f a ∈ E.P):=by
  classical
  by_cases ha:a ∈ E.B
  · rw[E.fix a ha]
    refine ⟨0,⟨.nil,Walk.IsPath.nil,rfl,?_⟩,fun h=>(h ha).elim⟩
    intro w hw
    have eq:w=a:=by simpa using hw
    subst w
    exact ⟨p.start_mem_support,stay a p.start_mem_support,E.fix a ha⟩
  obtain ⟨u,hu,b,hb,e,bp,q,hq⟩:=_z271 E.Bᶜ (mem_compl.mpr ha) (fun h=>mem_compl.mp h endB) p
  have bB:b ∈ E.B:=by simpa using hb
  have same:=_z165 E.f q (fun v hv w hw=>E.edge v (stay v (hq v hv).2)
    (mem_compl.mp (hq v hv).1) w (stay w (hq w hw).2))
  have eq:b=E.f a:=(E.fix b bB).symm.trans ((E.edge u (stay u (hq u q.end_mem_support).2)
    (mem_compl.mp hu) b (stay b bp) e).symm.trans (same u q.end_mem_support))
  rw[← eq]
  let r:=q.toPath.val.reverse
  have part {w:V} (hw:w ∈ r.support):w ∈ q.support :=
    q.support_toPath_subset_support (by simpa[r] using hw)
  have ps:=q.toPath.property.reverse.cons (u:=b) (h:=e.symm)
    (fun h=>mem_compl.mp (hq b (part h)).1 bB)
  refine ⟨_,⟨(r.cons e.symm).reverse,ps.reverse,rfl,?_⟩,fun _ =>
    E.boundary b bB u (stay u (hq u q.end_mem_support).2) (mem_compl.mp hu) e.symm⟩
  intro w hw
  rcases (List.mem_cons.mp (show w ∈ b :: r.support by simpa only [Walk.support_reverse,List.mem_reverse,Walk.support_cons] using hw)) with rfl|h
  · exact ⟨bp,stay _ bp,E.fix _ bB⟩
  exact ⟨(hq w (part h)).2,stay w (hq w (part h)).2,(same w (part h)).trans eq.symm⟩
theorem ExteriorBlock.tail (E:ExteriorBlock G C y z) (yc:y ∈ C)
    (con:(G.induce (C:Set V)).Connected) :
    E.f y ∈ E.P ∧ ∃ m,_z303 G {w | w ∈ C ∧ E.f w=E.f y} (E.f y) y m:=by
  obtain ⟨t,ht⟩:=card_pos.mp (show 0 < E.B.card by have:=E.size; omega)
  obtain ⟨p,stay⟩:=(_z116 (U:=(C:Set V)) yc (E.sub ht)).mp
    (con ⟨y,yc⟩ ⟨t,E.sub ht⟩)
  obtain ⟨m,⟨r,sp,len,supp⟩,port⟩:=E.approach p stay ht
  refine ⟨?_,m,r.reverse,sp.reverse,by simpa using len,fun w hw=>(supp w (by simpa using hw)).2⟩
  by_cases h:y ∈ E.B
  · rw[E.fix y h]
    exact E.mark y h (Or.inl rfl)
  exact port h
theorem ExteriorBlock.access {K:Finset V} {x:V} (E:ExteriorBlock G C y z)
    (yc:y ∈ C) (xK:x ∈ K) (dis:Disjoint C K)
    (border:∀ u ∈ C,∀ v ∉ C,G.Adj u v → v ∈ K) (two:IsTwoConn G) :
    ∃ u ∈ C,∃ v ∈ K,G.Adj v u ∧ E.f u ≠ E.f y ∧
      (u ∉ E.B → E.f u ∈ E.P) ∧ ∃ n,_z303 G {w | w ∈ C ∧ E.f w=E.f u} u (E.f u) n:=by
  classical
  let b:=E.f y
  have hb:b ∈ E.B:=E.image y yc
  obtain ⟨s,hs,sb⟩:∃ s ∈ E.B,s ≠ b:=by
    obtain ⟨s,h,n⟩:=exists_mem_notMem_of_card_lt_card (s:={b}) (t:=E.B)
      (by rw[card_singleton]; have:=E.size; omega)
    exact ⟨s,h,fun e=>n (mem_singleton.mpr e)⟩
  have xc:x ∉ C:=Finset.disjoint_right.mp dis xK
  have xb:x ≠ b:=fun eq=>xc (eq ▸ E.sub hb)
  obtain ⟨p,avoid⟩:=(_z116 (U:={w | w ≠ b}) sb xb).mp ((two.2 b) ⟨s,sb⟩ ⟨x,xb⟩)
  obtain ⟨u,uc,v,vc,uv,_,q,hq⟩:=_z271 C (E.sub hs) xc p
  have stay (w:V) (hw:w ∈ q.reverse.support):=hq w (by simpa using hw)
  obtain ⟨n,⟨r,sp,len,supp⟩,port⟩:=E.approach q.reverse (fun w hw=>(stay w hw).1) hs
  exact ⟨u,uc,v,border u uc v vc uv,uv.symm,avoid _ (stay _ (supp _ r.end_mem_support).1).2,
    port,n,r,sp,len,fun w hw=>(supp w hw).2⟩
end DeanRootCores
namespace DeanSeparations
open SimpleGraph
def _z295 {W:Type*} (G:SimpleGraph W) (x y:W):SimpleGraph W where
  Adj a b:=G.Adj a b ∨ (x ≠ y ∧ ((a=x ∧ b=y) ∨ (a=y ∧ b=x)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨hne,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne,Or.inr ⟨rfl,rfl⟩⟩
    · exact Or.inr ⟨hne,Or.inl ⟨rfl,rfl⟩⟩⟩
  loopless := ⟨fun a h ↦ by
    rcases h with h | ⟨hne,⟨rfl,h2⟩ | ⟨rfl,h2⟩⟩
    · exact G.ne_of_adj h rfl
    · exact hne h2
    · exact hne h2.symm⟩
instance instDecidableRelAddEdge {W:Type*} [DecidableEq W] (G:SimpleGraph W)
    [DecidableRel G.Adj] (x y:W):DecidableRel (_z295 G x y).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj a b ∨ _))
lemma _z272 {W:Type*} (G:SimpleGraph W) (x y:W):G≤ _z295 G x y :=
  fun _ _ h ↦ Or.inl h
lemma _z169 {W:Type*} (G:SimpleGraph W) {x y:W} (hxy:x ≠ y) :
    (_z295 G x y).Adj x y :=
  Or.inr ⟨hxy,Or.inl ⟨rfl,rfl⟩⟩
theorem _z10 {A B:Type*} {H:SimpleGraph A} {T:SimpleGraph B}
    (e:B ↪ A) (b:B) (hc:∀ u v,H.Reachable (e u) (e v))
    (inside:∀ u v,H.Adj (e u) (e v) → T.Adj u v)
    (cross:∀ u v,H.Adj (e u) v → v ∉ Set.range e → u=b ∨ T.Adj u b) :
    T.Connected:=by
  classical
  let f (v:A):B:=if h:v ∈ Set.range e then h.choose else b
  have retract (u:B):f (e u)=u:=by
    have hu:e u ∈ Set.range e := ⟨u,rfl⟩
    exact (dif_pos hu).trans (e.injective hu.choose_spec)
  have bridge {u v:A} (hu:u ∈ Set.range e) (hv:v ∉ Set.range e) (h:H.Adj u v) :
      T.Reachable (f u) (f v):=by
    obtain ⟨t,rfl⟩:=hu
    rw[retract,show f v=b from dif_neg hv]
    exact (cross t v h hv).elim (fun he=>he ▸ Reachable.refl _) Adj.reachable
  have step {u v:A} (h:H.Adj u v):T.Reachable (f u) (f v):=by
    by_cases hu:u ∈ Set.range e <;> by_cases hv:v ∈ Set.range e
    · obtain ⟨t,rfl⟩:=hu
      obtain ⟨s,rfl⟩:=hv
      rw[retract,retract]
      exact (inside t s h).reachable
    · exact bridge hu hv h
    · exact (bridge hv hu h.symm).symm
    · simp only[f,dif_neg hu,dif_neg hv]
      exact Reachable.refl _
  have follows {u v:A} (p:H.Walk u v):T.Reachable (f u) (f v):=by
    induction p with
    | nil=>exact Reachable.refl _
    | cons h _ ih=>exact (step h).trans ih
  refine @Connected.mk _ T (fun u v=>?_) ⟨b⟩
  obtain ⟨p⟩:=hc u v
  simpa only [retract] using follows p
private theorem _z121 {A B:Type*} {H:SimpleGraph A} {T:SimpleGraph B}
    (hc:H.Connected) (e:B ↪ A) (b:B)
    (inside:∀ u v,H.Adj (e u) (e v) → T.Adj u v)
    (cross:∀ u v,H.Adj (e u) v → v ∉ Set.range e → u=b ∨ T.Adj u b) :
    T.Connected:=by
  exact _z10 e b (fun u v=>hc (e u) (e v)) inside cross
def _z286 {V:Type*} (G:SimpleGraph V) (W:Set V) (x y:W):Prop :=
  ∀ (a:W) (v:V),G.Adj a.val v → v ∉ W → a=x ∨ a=y
theorem _z258 {V:Type*} {G:SimpleGraph V}
    (hc:G.Connected) (hdel:∀ r:V,(G.induce {v | v ≠ r}).Connected)
    {W:Set V} {x y:W} (hne:x ≠ y) (hb:_z286 G W x y) :
    let B:=_z295 (G.induce W) x y
    B.Connected ∧ ∀ r:W,(B.induce {v | v ≠ r}).Connected:=by
  let B:=_z295 (G.induce W) x y
  have hxy:B.Adj x y:=_z169 _ hne
  have clique {a b:W} (ha:a=x ∨ a=y) (hb:b=x ∨ b=y):a=b ∨ B.Adj a b:=by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hxy
    · exact Or.inr hxy.symm
    · exact Or.inl rfl
  constructor
  · apply _z121 hc (Function.Embedding.subtype W) x (fun _ _ h=>Or.inl h)
    intro u v h hv
    exact clique (hb u v h (fun hin=>hv ⟨⟨v,hin⟩,rfl⟩)) (Or.inl rfl)
  · intro r
    classical
    have pick:∃ b:W,(b=x ∨ b=y) ∧ b ≠ r:=by
      by_cases h:x=r
      · exact ⟨y,Or.inr rfl,by grind⟩
      · exact ⟨x,Or.inl rfl,h⟩
    obtain ⟨b,hroot,hbr⟩:=pick
    let e:{a:W // a ≠ r} ↪ {v:V // v ≠ r.val} :=
      ⟨fun a=>⟨a.val.val,fun h=>a.property (Subtype.ext h)⟩,
       fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun t=>t.val) h))⟩
    apply _z121 (hdel r.val) e ⟨b,hbr⟩ (fun _ _ h=>Or.inl h)
    intro a v h hv
    have outside:v.val ∉ W:=by
      intro hin
      exact hv ⟨⟨⟨v.val,hin⟩,fun eq=>v.property (congrArg Subtype.val eq)⟩,rfl⟩
    exact (clique (hb a.val v.val h outside) hroot).imp Subtype.ext id
theorem _z192 {V:Type*} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
    [DecidableRel G.Adj] {W:Set V} [DecidablePred (· ∈ W)] {x y:W}
    (hb:_z286 G W x y) (v:W) (hx:v ≠ x) (hy:v ≠ y) :
    (G.induce W).degree v=G.degree v.val:=by
  apply degree_induce_of_neighborSet_subset
  intro u hu
  by_contra h
  exact (hb v u hu h).elim hx hy
end DeanSeparations
namespace DeanRootCores
open SimpleGraph DeanBlocks DeanSeparations
lemma _z217 {W:Type*} {G:SimpleGraph W} {u v w:W}
    {p:G.Walk u v} {q:G.Walk v w} (hp:p.IsPath) (hq:q.IsPath)
    (hinter:∀ t ∈ p.support,t ∈ q.support → t=v) :
    (p.append q).IsPath:=by
  rw[Walk.isPath_def,Walk.support_append,List.nodup_append']
  refine ⟨hp.support_nodup,hq.support_nodup.tail,?_⟩
  rw[List.disjoint_left]
  intro t htp htq
  have hnodup_q:=hq.support_nodup
  rw[← Walk.cons_tail_support q,List.nodup_cons]at hnodup_q
  have htv:t=v:=hinter t htp (List.mem_of_mem_tail htq)
  exact hnodup_q.1 (htv ▸ htq)
def _z253 {W:Type*} (G:SimpleGraph W) (Q X0 X1:Finset W) :
    SimpleGraph ({v:W // v ∈ Q} ⊕ Fin 2) where
  Adj s1 s2 :=
    match s1,s2 with
    | .inl a,.inl b=>G.Adj a.1 b.1
    | .inl a,.inr i=>if i=0 then ∃ u ∈ X0,G.Adj a.1 u else ∃ u ∈ X1,G.Adj a.1 u
    | .inr i,.inl a=>if i=0 then ∃ u ∈ X0,G.Adj a.1 u else ∃ u ∈ X1,G.Adj a.1 u
    | .inr _,.inr _=>False
  symm := ⟨fun s1 s2 h ↦ by
    cases s1 <;> cases s2
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun s h ↦ by
    cases s
    · exact G.ne_of_adj h rfl
    · exact h⟩
noncomputable instance instDecidableRelContractTwo {W:Type*} (G:SimpleGraph W)
    (Q X0 X1:Finset W):DecidableRel (_z253 G Q X0 X1).Adj:=by
  classical
  infer_instance
lemma _z21 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    (h2G:IsTwoConn G) {U X0 X1:Finset W} {s:W} (hs:s ∈ U)
    (hdisj0:Disjoint (_z302 G U s) X0)
    (hbdy:∀ q ∈ _z302 G U s,∀ w ∉ _z302 G U s,G.Adj q w → w ∈ X0 ∪ X1)
    (hex0:∃ q0 ∈ _z302 G U s,∃ u0 ∈ X0,G.Adj q0 u0)
    (hex1:∃ q1 ∈ _z302 G U s,∃ u1 ∈ X1,G.Adj q1 u1) :
    IsTwoConn (_z295 (_z253 G (_z302 G U s) X0 X1) (.inr 0) (.inr 1)):=by
  set Q:=_z302 G U s
  set H:=_z253 G Q X0 X1
  set K:=_z295 H (.inr 0) (.inr 1)
  have h01_ne:(Sum.inr 0:{v:W // v ∈ Q} ⊕ Fin 2) ≠ Sum.inr 1:=by intro h; simp at h
  have hadj_01:K.Adj (.inr 0) (.inr 1):=_z169 H h01_ne
  rcases hex0 with ⟨q0,hq0Q,u0,hu0X0,hadj_q0⟩
  rcases hex1 with ⟨q1,hq1Q,u1,hu1X1,hadj_q1⟩
  have hu0_not_Q:u0 ∉ Q:=Finset.disjoint_right.mp hdisj0 hu0X0
  set S0:Set ({v:W // v ∈ Q} ⊕ Fin 2):={t | t ≠ .inr 0}
  set S1:Set ({v:W // v ∈ Q} ⊕ Fin 2):={t | t ≠ .inr 1}
  have hcut_inr0:(K.induce S0).Connected:=by
    have h1_ne:(Sum.inr 1:{v:W // v ∈ Q} ⊕ Fin 2) ∈ S0:=by intro h; simp at h
    apply _z59 (.inr 1) h1_ne
    intro t ht
    cases t with
    | inr j =>
      fin_cases j
      · exact (ht rfl).elim
      · exact Reachable.refl _
    | inl a =>
      have hQ_conn:=_z77 (G:=G) hs
      obtain ⟨p⟩:=hQ_conn.preconnected ⟨q1,hq1Q⟩ ⟨a.1,a.2⟩
      let mapInl:∀ {x y:{v:W // v ∈ (Q:Set W)}} (wlk:(G.induce (Q:Set W)).Walk x y),
          (K.induce S0).Walk
            ⟨.inl ⟨x.1,Finset.mem_coe.mp x.2⟩,Sum.inl_ne_inr⟩
            ⟨.inl ⟨y.1,Finset.mem_coe.mp y.2⟩,Sum.inl_ne_inr⟩:=by
        intro x y wlk
        induction wlk with
        | nil=>exact .nil
        | @cons u1 u2 _ hadj tl ihtl =>
          have hadj_K:(K.induce S0).Adj
              ⟨.inl ⟨u1.1,Finset.mem_coe.mp u1.2⟩,Sum.inl_ne_inr⟩
              ⟨.inl ⟨u2.1,Finset.mem_coe.mp u2.2⟩,Sum.inl_ne_inr⟩ :=
            Or.inl (_z191 hadj)
          exact .cons hadj_K ihtl
      have hadj_1_q1:(K.induce S0).Adj ⟨.inr 1,h1_ne⟩
          ⟨.inl ⟨q1,hq1Q⟩,Sum.inl_ne_inr⟩:=Or.inl (by simp[H,_z253]; exact ⟨u1,hu1X1,hadj_q1⟩)
      exact hadj_1_q1.reachable.trans ⟨mapInl p⟩
  have hcut_inr1:(K.induce S1).Connected:=by
    have h0_mem:(Sum.inr 0:{v:W // v ∈ Q} ⊕ Fin 2) ∈ S1:=h01_ne
    apply _z59 (.inr 0) h0_mem
    intro t ht
    cases t with
    | inr j =>
      fin_cases j
      · exact Reachable.refl _
      · exact (ht rfl).elim
    | inl a =>
      have hQ_conn:=_z77 (G:=G) hs
      obtain ⟨p⟩:=hQ_conn.preconnected ⟨q0,hq0Q⟩ ⟨a.1,a.2⟩
      let mapInl:∀ {x y:{v:W // v ∈ (Q:Set W)}} (wlk:(G.induce (Q:Set W)).Walk x y),
          (K.induce S1).Walk
            ⟨.inl ⟨x.1,Finset.mem_coe.mp x.2⟩,Sum.inl_ne_inr⟩
            ⟨.inl ⟨y.1,Finset.mem_coe.mp y.2⟩,Sum.inl_ne_inr⟩:=by
        intro x y wlk
        induction wlk with
        | nil=>exact .nil
        | @cons u1 u2 _ hadj tl ihtl =>
          have hadj_K:(K.induce S1).Adj
              ⟨.inl ⟨u1.1,Finset.mem_coe.mp u1.2⟩,Sum.inl_ne_inr⟩
              ⟨.inl ⟨u2.1,Finset.mem_coe.mp u2.2⟩,Sum.inl_ne_inr⟩ :=
            Or.inl (_z191 hadj)
          exact .cons hadj_K ihtl
      have hadj_0_q0:(K.induce S1).Adj ⟨.inr 0,h0_mem⟩
          ⟨.inl ⟨q0,hq0Q⟩,Sum.inl_ne_inr⟩:=Or.inl (by simp[H,_z253]; exact ⟨u0,hu0X0,hadj_q0⟩)
      exact hadj_0_q0.reachable.trans ⟨mapInl p⟩
  refine ⟨?_,fun c ↦ ?_⟩
  · have hreach0:∀ t:{v:W // v ∈ Q} ⊕ Fin 2,K.Reachable (.inr 0) t:=by
      intro t
      by_cases ht1:t = .inr 1
      · subst ht1
        exact hadj_01.reachable
      · obtain ⟨p⟩:=hcut_inr1 ⟨.inr 0,h01_ne⟩ ⟨t,ht1⟩
        exact ⟨_z289 p⟩
    exact @Connected.mk _ K (fun t1 t2 ↦ (hreach0 t1).symm.trans (hreach0 t2)) ⟨.inr 0⟩
  · cases c with
    | inr j =>
      fin_cases j
      · exact hcut_inr0
      · exact hcut_inr1
    | inl x =>
      set Sx:Set ({v:W // v ∈ Q} ⊕ Fin 2):={t | t ≠ .inl x}
      have h0_ne:(Sum.inr 0:{v:W // v ∈ Q} ⊕ Fin 2) ∈ Sx:=Sum.inr_ne_inl
      have h1_ne:(Sum.inr 1:{v:W // v ∈ Q} ⊕ Fin 2) ∈ Sx:=Sum.inr_ne_inl
      have hadj_01_sub:(K.induce Sx).Adj ⟨.inr 0,h0_ne⟩ ⟨.inr 1,h1_ne⟩:=hadj_01
      apply _z59 (.inr 0) h0_ne
      intro t ht
      cases t with
      | inr j =>
        fin_cases j
        · exact Reachable.refl _
        · exact hadj_01_sub.reachable
      | inl a =>
        have hax:a.1 ≠ x.1:=fun heq ↦ ht (congrArg Sum.inl (Subtype.ext heq))
        have hu0x:u0 ≠ x.1:=fun h ↦ hu0_not_Q (h ▸ x.2)
        obtain ⟨p,hp⟩:=(_z116 (U:={v:W | v ≠ x.1}) hax hu0x).mp
          ((h2G.2 x.1) ⟨a.1,hax⟩ ⟨u0,hu0x⟩)
        obtain ⟨q',hq'Q,w,hwQ,hadj_qw,_,r,hr⟩:=_z271 Q a.2 hu0_not_Q p
        have hq'_ne:(Sum.inl ⟨q',hq'Q⟩:{v:W // v ∈ Q} ⊕ Fin 2) ∈ Sx:=by
          intro heq
          have hqx:q'=x.1:=Subtype.mk.inj (Sum.inl.inj heq)
          exact hp q' (hr q' (Walk.end_mem_support r)).2 hqx
        have liftToK:∀ {u v:W} (hu:u ∈ Q) (hv:v ∈ Q)
            (hux:(Sum.inl ⟨u,hu⟩:{v:W // v ∈ Q} ⊕ Fin 2) ∈ Sx)
            (hvx:(Sum.inl ⟨v,hv⟩:{v:W // v ∈ Q} ⊕ Fin 2) ∈ Sx)
            (wlk:G.Walk u v),
            (∀ z ∈ wlk.support,∃ hz:z ∈ Q,(Sum.inl ⟨z,hz⟩:{v:W // v ∈ Q} ⊕ Fin 2) ∈ Sx) →
            (K.induce Sx).Reachable ⟨.inl ⟨u,hu⟩,hux⟩ ⟨.inl ⟨v,hv⟩,hvx⟩:=by
          intro u v hu hv hux hvx wlk
          induction wlk with
          | nil=>intro _; exact Reachable.refl _
          | @cons z1 z2 z3 hadj_step tl ihtl =>
            intro hmem
            obtain ⟨hz2Q,hz2x⟩:=hmem z2 (by simp)
            have hadj_K:(K.induce Sx).Adj
                ⟨.inl ⟨z1,hu⟩,hux⟩ ⟨.inl ⟨z2,hz2Q⟩,hz2x⟩:=Or.inl hadj_step
            exact hadj_K.reachable.trans
              (ihtl hz2Q hv hz2x hvx (fun z hz ↦ hmem z (by simp[hz])))
        have hreach_aq' : (K.induce Sx).Reachable ⟨.inl a,ht⟩ ⟨.inl ⟨q',hq'Q⟩,hq'_ne⟩:=by
          refine liftToK a.2 hq'Q ht hq'_ne r (fun z hz ↦ ⟨(hr z hz).1,fun heq ↦ ?_⟩)
          have hzx:z=x.1:=Subtype.mk.inj (Sum.inl.inj heq)
          exact hp z (hr z hz).2 hzx
        rcases Finset.mem_union.mp (hbdy q' hq'Q w hwQ hadj_qw) with hw0 | hw1
        · have hadj_0:(K.induce Sx).Adj ⟨.inr 0,h0_ne⟩ ⟨.inl ⟨q',hq'Q⟩,hq'_ne⟩ :=
            Or.inl (by simp[H,_z253]; exact ⟨w,hw0,hadj_qw⟩)
          exact hadj_0.reachable.trans hreach_aq'.symm
        · have hadj_1:(K.induce Sx).Adj ⟨.inr 1,h1_ne⟩ ⟨.inl ⟨q',hq'Q⟩,hq'_ne⟩ :=
            Or.inl (by simp[H,_z253]; exact ⟨w,hw1,hadj_qw⟩)
          exact hadj_01_sub.reachable.trans (hadj_1.reachable.trans hreach_aq'.symm)
lemma _z31 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    [DecidableRel G.Adj] {Q X0 X1:Finset W} (R:Finset W) (a:{v:W // v ∈ Q})
    (hbdy:∀ w ∉ Q,G.Adj a.1 w → w ∈ X0 ∪ X1)
    (hX0:((G.neighborFinset a.1 \ R) ∩ X0).card≤ 1)
    (hX1:((G.neighborFinset a.1 \ R) ∩ X1).card≤ 1) :
    (G.neighborFinset a.1 \ R).card≤ (_z253 G Q X0 X1).degree (.inl a):=by
  classical
  set H:=_z253 G Q X0 X1
  rw[← card_neighborFinset_eq_degree]
  let f:W → {v:W // v ∈ Q} ⊕ Fin 2:=fun w ↦
    if hw:w ∈ Q then .inl ⟨w,hw⟩ else if w ∈ X0 then .inr 0 else .inr 1
  apply Finset.card_le_card_of_injOn f
  · intro w hw
    have hw:=(G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hw).1
    rw[Finset.mem_coe,SimpleGraph.mem_neighborFinset]
    dsimp only [f]
    split_ifs with hwQ hw0
    · exact hw
    · simp[_z253]
      exact ⟨w,hw0,hw⟩
    · simp[_z253]
      rcases Finset.mem_union.mp (hbdy w hwQ hw) with h0 | h1
      · exact (hw0 h0).elim
      · exact ⟨w,h1,hw⟩
  · intro w1 hw1 w2 hw2 heq
    have e1:=(G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hw1).1
    have e2:=(G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hw2).1
    dsimp only [f]at heq
    by_cases h1Q:w1 ∈ Q <;> by_cases h2Q:w2 ∈ Q
    · simp only[h1Q,h2Q,↓reduceDIte,Sum.inl.injEq,Subtype.mk.injEq]at heq
      exact heq
    · simp only[h1Q,h2Q,↓reduceDIte]at heq
      split_ifs at heq
    · simp only[h1Q,h2Q,↓reduceDIte]at heq
      split_ifs at heq
    · simp only[h1Q,h2Q,↓reduceDIte]at heq
      by_cases h10:w1 ∈ X0 <;> by_cases h20:w2 ∈ X0
      · have hm1:w1 ∈ (G.neighborFinset a.1 \ R) ∩ X0 :=
          Finset.mem_inter.mpr ⟨hw1,h10⟩
        have hm2:w2 ∈ (G.neighborFinset a.1 \ R) ∩ X0 :=
          Finset.mem_inter.mpr ⟨hw2,h20⟩
        exact Finset.card_le_one.mp hX0 w1 hm1 w2 hm2
      · simp[h10,h20]at heq
      · simp[h10,h20]at heq
      · have hw1_X1:w1 ∈ X1:=by
          rcases Finset.mem_union.mp (hbdy w1 h1Q e1) with h0 | h1
          · exact (h10 h0).elim
          · exact h1
        have hw2_X1:w2 ∈ X1:=by
          rcases Finset.mem_union.mp (hbdy w2 h2Q e2) with h0 | h1
          · exact (h20 h0).elim
          · exact h1
        have hm1:w1 ∈ (G.neighborFinset a.1 \ R) ∩ X1 :=
          Finset.mem_inter.mpr ⟨hw1,hw1_X1⟩
        have hm2:w2 ∈ (G.neighborFinset a.1 \ R) ∩ X1 :=
          Finset.mem_inter.mpr ⟨hw2,hw2_X1⟩
        exact Finset.card_le_one.mp hX1 w1 hm1 w2 hm2
lemma _z46 {W:Type*} {G:SimpleGraph W} {Q X0 X1:Finset W}
    (hdisj1:Disjoint Q X1)
    {a:{v:W // v ∈ Q}} (wlk:(_z253 G Q X0 X1).Walk (.inl a) (.inr 1))
    (hno0:.inr 0 ∉ wlk.support) (hpath:wlk.IsPath) :
    ∃ u1 ∈ X1,∃ q1 ∈ Q,G.Adj q1 u1 ∧
      ∃ r:G.Walk a.1 q1,r.IsPath ∧ r.length + 1=wlk.length ∧
        ∀ t ∈ r.support,∃ ht:t ∈ Q,(Sum.inl ⟨t,ht⟩:_ ⊕ Fin 2) ∈ wlk.support:=by
  induction hlen:wlk.length using Nat.strongRecOn generalizing a with
  | ind k ih =>
    cases wlk with
    | @cons _ nxt _ hadj_step tl =>
      have hnd:=hpath.support_nodup
      simp only[Walk.support_cons,List.nodup_cons]at hnd
      cases nxt with
      | inr j =>
        fin_cases j
        · exact (hno0 (by simp)).elim
        · cases tl with
          | nil =>
            obtain ⟨u1,hu1X1,hadj_au1⟩:∃ u ∈ X1,G.Adj a.1 u:=by
              simpa[_z253] using hadj_step
            refine ⟨u1,hu1X1,a.1,a.2,hadj_au1,.nil,Walk.IsPath.nil,hlen,fun t ht ↦ ?_⟩
            simp only[Walk.support_nil,List.mem_singleton]at ht
            subst ht
            exact ⟨a.2,by simp⟩
          | cons _ _ =>
            exfalso
            have hnd_tl:=hpath.of_cons.support_nodup
            simp only[Walk.support_cons,List.nodup_cons]at hnd_tl
            exact hnd_tl.1 (Walk.end_mem_support _)
      | inl a' =>
        have hno0_tl:.inr 0 ∉ tl.support:=fun hm ↦ hno0 (by simp[hm])
        have hlt_tl:tl.length < k:=by simp only[Walk.length_cons]at hlen; omega
        obtain ⟨u1,hu1X1,q1,hq1Q,hadj_q1,r,hr_path,hr_len,hr_supp⟩ :=
          ih tl.length hlt_tl tl hno0_tl hpath.of_cons rfl
        have ha_not_r:a.1 ∉ r.support:=by
          intro har
          obtain ⟨haQ,ham⟩:=hr_supp a.1 har
          have heq:(⟨a.1,haQ⟩:{v:W // v ∈ Q})=a:=Subtype.ext rfl
          exact hnd.1 (heq ▸ ham)
        have _:=hdisj1
        have hadj_G:G.Adj a.1 a'.1:=hadj_step
        refine ⟨u1,hu1X1,q1,hq1Q,hadj_q1,.cons hadj_G r,
          Walk.IsPath.cons hr_path ha_not_r,by simp only[Walk.length_cons]at hlen ⊢; omega,fun t ht ↦ ?_⟩
        simp only[Walk.support_cons,List.mem_cons]at ht
        rcases ht with rfl | ht
        · exact ⟨a.2,by simp⟩
        · obtain ⟨htQ,htm⟩:=hr_supp t ht
          exact ⟨htQ,by simp[htm]⟩
lemma _z99 {W:Type*} {G:SimpleGraph W} {Q X0 X1:Finset W}
    (hdisj0:Disjoint Q X0) (hdisj1:Disjoint Q X1) (hdisj01:Disjoint X0 X1)
    (p:(_z253 G Q X0 X1).Walk (.inr 0) (.inr 1)) (hp:p.IsPath) :
    ∃ u0 ∈ X0,∃ u1 ∈ X1,∃ q:G.Walk u0 u1,q.IsPath ∧ q.length=p.length ∧
      ∀ t ∈ q.support,t ∈ Q ∨ t=u0 ∨ t=u1:=by
  cases p with
  | @cons _ mid _ hadj0 rest =>
    cases mid with
    | inr _=>exact hadj0.elim
    | inl a =>
      obtain ⟨u0,hu0X0,hadj_au0⟩:∃ u ∈ X0,G.Adj a.1 u:=by
        simpa[_z253] using hadj0
      have hnd:=hp.support_nodup
      simp only[Walk.support_cons,List.nodup_cons]at hnd
      obtain ⟨u1,hu1X1,q1,_,hadj_q1u1,r,hr_path,hr_len,hr_supp⟩ :=
        _z46 hdisj1 rest hnd.1 hp.of_cons
      have hu1_not_r:u1 ∉ r.support:=by
        intro hm
        obtain ⟨hu1Q,_⟩:=hr_supp u1 hm
        exact Finset.disjoint_left.mp hdisj1 hu1Q hu1X1
      have hr1_path:(r.append (.cons hadj_q1u1 .nil)).IsPath:=by
        apply _z217 hr_path (Walk.IsPath.cons Walk.IsPath.nil (by simp[G.ne_of_adj hadj_q1u1]))
        intro t htr ht_end
        simp only[Walk.support_cons,Walk.support_nil,List.mem_cons,
          List.not_mem_nil,or_false]at ht_end
        rcases ht_end with rfl | rfl
        · rfl
        · exact (hu1_not_r htr).elim
      have hu0_not_r1:u0 ∉ (r.append (.cons hadj_q1u1 .nil)).support:=by
        intro hm
        rw[Walk.support_append]at hm
        simp only[Walk.support_cons,Walk.support_nil,List.tail_cons,List.mem_append,
          List.mem_singleton]at hm
        rcases hm with hmr | rfl
        · obtain ⟨hu0Q,_⟩:=hr_supp u0 hmr
          exact Finset.disjoint_left.mp hdisj0 hu0Q hu0X0
        · exact Finset.disjoint_left.mp hdisj01 hu0X0 hu1X1
      set q:=Walk.cons hadj_au0.symm (r.append (.cons hadj_q1u1 .nil))
      refine ⟨u0,hu0X0,u1,hu1X1,q,Walk.IsPath.cons hr1_path hu0_not_r1,?_,?_⟩
      · simp[q,Walk.length_append,hr_len]
      · intro t ht
        simp only[q,Walk.support_cons,Walk.support_append,Walk.support_nil,List.tail_cons,
          List.mem_cons,List.mem_append,List.not_mem_nil,or_false]at ht
        rcases ht with rfl | htr | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (hr_supp t htr).1
        · exact Or.inr (Or.inr rfl)
end DeanRootCores
namespace DeanProgressions
open SimpleGraph
def Run (S:Set ℕ) (a d n:ℕ):Prop:=∀ i < n,a + d * i ∈ S
def _z269 (S:Set ℕ) (n:ℕ):Prop :=
  ∃ a d,(d=1 ∨ d=2) ∧ Run S a d n
theorem _z222 {X Y Z:Set ℕ} {a b d s t:ℕ}
    (hx:Run X a d (s+1)) (hy:Run Y b d (t+1))
    (hs:∀ x ∈ X,∀ y ∈ Y,x + y ∈ Z):Run Z (a+b) d (s+t+1):=by
  intro i hi
  let j:=min i s
  have hj:j≤ s:=Nat.min_le_right _ _
  have hji:j≤ i:=Nat.min_le_left _ _
  have hl:i-j≤ t:=by dsimp[j]; omega
  have h:=hs _ (hx j (by omega)) _ (hy (i-j) (by omega))
  rwa[show a + d*j + (b + d*(i-j))=a+b+d*i by
    have hsum:j + (i-j)=i:=by omega
    linear_combination (norm:=ring_nf) d * hsum]at h
theorem _z188 {X Y Z:Set ℕ} {a b s t:ℕ}
    (hx:Run X a 2 (s+1)) (hy:Run Y b 1 (t+2))
    (hs:∀ x ∈ X,∀ y ∈ Y,x + y ∈ Z):Run Z (a+b) 1 (2*s+t+2):=by
  intro i hi
  let j:=min (i/2) s
  have hj:j≤ s:=Nat.min_le_right _ _
  have hj2:2*j≤ i:=by dsimp[j]; omega
  have hl:i-2*j < t+2:=by dsimp[j]; omega
  have h:=hs _ (hx j (by omega)) _ (hy (i-2*j) hl)
  rwa[show a+2*j+(b+1*(i-2*j))=a+b+1*i by omega]at h
theorem _z197 {X Y Z:Set ℕ} {s t:ℕ}
    (hx:_z269 X (s+2)) (hy:_z269 Y (t+2))
    (hs:∀ x ∈ X,∀ y ∈ Y,x + y ∈ Z):_z269 Z (s+t+3):=by
  obtain ⟨a,d,rfl | rfl,hx⟩:=hx <;> obtain ⟨b,e,rfl | rfl,hy⟩:=hy
  · exact ⟨_,_,Or.inl rfl,fun i hi =>
      _z222 hx hy hs i (by omega)⟩
  · have h:=_z188 hy hx (Z:=Z) (fun y hY x hX=>add_comm x y ▸ hs x hX y hY)
    exact ⟨_,_,Or.inl rfl,fun i hi=>h i (by omega)⟩
  · exact ⟨_,_,Or.inl rfl,fun i hi=>_z188 hx hy hs i (by omega)⟩
  · exact ⟨_,_,Or.inr rfl,fun i hi=>_z222 hx hy hs i (by omega)⟩
def _z294 {V:Type*} (G:SimpleGraph V) (x y:V) (S:Set V):Set ℕ :=
  {m | ∃ p:G.Walk x y,p.IsPath ∧ p.length=m ∧
    ∀ v ∈ p.support,v=x ∨ v=y ∨ v ∈ S}
end DeanProgressions
namespace DeanRootCores
open SimpleGraph DeanProgressions DeanPolygons
theorem _z117 {V:Type} {G:SimpleGraph V} {x y:V} {s t a b d e:ℕ}
    (ds:d=1 ∨ d=2) (es:e=1 ∨ e=2)
    (paths:∀ i<s+1,∃ (u:V) (S T:Set V),_z298 S T u ∧ _z303 G T u y (a+d*i) ∧
      ∀ j<t+1,_z303 G S x u (b+e*j)) :
    _z269 (_z294 G x y Set.univ) (s+t+1):=by
  let Z:=_z294 G x y Set.univ
  let X:={l:ℕ | ∃ i<s+1,a+d*i=l}
  let Y:={l:ℕ | ∃ j<t+1,b+e*j=l}
  have rx:Run X a d (s+1):=fun i hi=>⟨i,hi,rfl⟩
  have ry:Run Y b e (t+1):=fun j hj=>⟨j,hj,rfl⟩
  have joins (l:ℕ) (hl:l ∈ X) (m:ℕ) (hm:m ∈ Y):l+m ∈ Z:=by
    obtain ⟨i,hi,rfl⟩:=hl
    obtain ⟨j,hj,rfl⟩:=hm
    obtain ⟨u,S,T,hmeet,tail,head⟩:=paths i hi
    obtain ⟨w,hw,len,_⟩:=_z267 (head j hj) tail hmeet
    exact ⟨w,hw,len.trans (Nat.add_comm ..),by simp⟩
  cases s with
  | zero =>
    refine ⟨a+b,e,es,fun j hj=>?_⟩
    have h:=joins _ (rx 0 (by decide)) _ (ry j (by omega))
    simpa[Nat.add_assoc] using h
  | succ s =>
    cases t with
    | zero =>
      refine ⟨a+b,d,ds,fun i hi=>?_⟩
      have h:=joins _ (rx i (by omega)) _ (ry 0 (by decide))
      simpa[Nat.add_right_comm] using h
    | succ t =>
      obtain ⟨c,g,sg,rg⟩:=_z197 (show _z269 X (s+2) from ⟨a,d,ds,rx⟩)
        (show _z269 Y (t+2) from ⟨b,e,es,ry⟩) joins
      exact ⟨c,g,sg,fun i hi=>rg i (by omega)⟩
end DeanRootCores
namespace DeanRootCores
open SimpleGraph DeanBlocks Finset DeanProgressions DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
omit [Fintype V] in
theorem _z110 {Q T K:Finset V} {t x y:V} {s h b e m:ℕ} {L:Set V}
    (qt:Disjoint Q T) (ht:t ∈ T) (tail:_z303 G L t y m)
    (meet:∀ u ∈ T.erase t,_z298 {z | z ∈ Q ∨ z=u ∨ z=t} L t ∧
      _z298 (K:Set V) ({z | z ∈ Q ∨ z=u ∨ z=t} ∪ L) u)
    (step:e=1 ∨ e=2) (heads:∀ u ∈ T.erase t,∀ j<h+1,_z303 G (K:Set V) x u (b+e*j))
    (ind:_z269 (_z294 (_z253 G Q (T.erase t) {t}) (.inr 0) (.inr 1) Set.univ) (s+1)) :
    _z269 (_z294 G x y Set.univ) (s+h+1):=by
  obtain ⟨a,d,ds,run⟩:=ind
  apply _z117 (a:=a+m) (b:=b) ds step
  intro i hi
  obtain ⟨p,hp,len,_⟩:=run i hi
  have d0:=qt.mono_right (erase_subset t T)
  have d1:=qt.mono_right (singleton_subset_iff.mpr ht)
  obtain ⟨u,hu,t',ht',q,hq,length,inside⟩:=_z99 d0 d1
    (show Disjoint (T.erase t) {t} by simp) p hp
  have eq:t'=t:=mem_singleton.mp ht'
  subst t'
  have joined:=_z267 (show _z303 G {z | z∈Q ∨ z=u ∨ z=t} u t (a+d*i) from
    ⟨q,hq,length.trans len,inside⟩) tail (meet u hu).1
  exact ⟨u,_,_,(meet u hu).2,by convert joined using 1; omega,heads u hu⟩
omit [Fintype V] in
theorem _z124 {Q T K:Finset V} {t x y:V} {s h b e:ℕ}
    (qt:Disjoint Q T) (qk:Disjoint Q K) (yt:G.Adj y t) (ht:t ∈ T)
    (yq:y ∉ Q) (yT:y ∉ T) (yK:y ∉ K) (tK:t ∉ K)
    (step:e=1 ∨ e=2) (heads:∀ u ∈ T.erase t,∀ j<h+1,_z303 G (K:Set V) x u (b+e*j))
    (ind:_z269 (_z294 (_z253 G Q (T.erase t) {t}) (.inr 0) (.inr 1) Set.univ) (s+1)) :
    _z269 (_z294 G x y Set.univ) (s+h+1):=by
  have tail:_z303 G {z | z=t ∨ z=y} t y 1 :=
    ⟨yt.symm.toWalk,by simp[yt.ne.symm],rfl,by intro z hz; simpa[Adj.toWalk] using hz⟩
  apply _z110 qt ht tail _ step heads ind
  intro u hu
  have yu:y ≠ u:=fun eq=>yT (eq ▸ (mem_erase.mp hu).2)
  constructor
  · intro z hz hit
    rcases hit with rfl|rfl
    · rfl
    exact (hz.elim yq (fun eq=>eq.elim yu yt.ne)).elim
  · intro z hz hit
    rcases hit with (h|rfl|rfl)|(rfl|rfl)
    · exact (Finset.disjoint_left.mp qk h hz).elim
    · rfl
    · exact (tK hz).elim
    · exact (tK hz).elim
    · exact (yK hz).elim
omit [Fintype V] in
theorem _z154 {Q T:Finset V} {w x:V} (hw:w ∈ Q) (hx:x ∉ Q) (xt:x ∉ T)
    (two:IsTwoConn G)
    (boundary:∀ a ∈ Q,∀ b ∉ Q,G.Adj a b → b ∈ T) :
    ∃ t ∈ T,(∃ a ∈ Q,G.Adj a t) ∧ ∃ a ∈ Q,∃ u ∈ T.erase t,G.Adj a u:=by
  obtain ⟨p⟩:=two.1 w x
  obtain ⟨a,ha,t,ht,e,_⟩:=_z271 Q hw hx p
  have tT:=boundary a ha t ht e
  have wt:w ≠ t:=fun eq=>ht (eq ▸ hw)
  have xne:x ≠ t:=fun eq=>xt (eq ▸ tT)
  obtain ⟨q,stay⟩:=(_z116 (U:={v | v ≠ t}) wt xne).mp
    ((two.2 t) ⟨w,wt⟩ ⟨x,xne⟩)
  obtain ⟨c,hc,u,hu,cu,hup,_⟩:=_z271 Q hw hx q
  exact ⟨t,tT,⟨a,ha,e⟩,c,hc,u,mem_erase.mpr ⟨stay _ hup,boundary c hc u hu cu⟩,cu⟩
theorem _z234 [DecidableRel G.Adj] {Q T:Finset V} (a:{v // v ∈ Q}) {t:V}
    (ht:t ∈ T) (size:2≤ T.card) (boundary:∀ b ∉ Q,G.Adj a.val b → b ∈ T) :
    G.degree a.val≤ (_z253 G Q (T.erase t) {t}).degree (.inl a) + (T.card-2):=by
  classical
  obtain ⟨u,hu⟩:=card_pos.mp (show 0 < (T.erase t).card by rw[card_erase_of_mem ht]; omega)
  let R:=(T.erase t).erase u
  have sz:R.card=T.card-2:=by simp only[R,card_erase_of_mem hu,card_erase_of_mem ht]; omega
  have retained:=_z31 (G:=G) (Q:=Q) (X0:=T.erase t) (X1:={t}) R a
    (fun w hw e=>by
      by_cases eq:w=t
      · exact mem_union_right _ (mem_singleton.mpr eq)
      exact mem_union_left _ (mem_erase.mpr ⟨eq,boundary w hw e⟩))
    (show ((G.neighborFinset a.val \ R) ∩ T.erase t).card≤ 1 by
      apply card_le_one.mpr
      intro v hv w hw
      have only (i:V) (hi:i ∈ (G.neighborFinset a.val \ R) ∩ T.erase t):i=u:=by
        by_contra ne
        exact (mem_sdiff.mp (mem_inter.mp hi).1).2 (mem_erase.mpr ⟨ne,(mem_inter.mp hi).2⟩)
      exact (only v hv).trans (only w hw).symm)
    (by simpa only [card_singleton] using (card_le_card (inter_subset_right (s₁:=G.neighborFinset a.val \ R) (s₂:={t}))))
  have lost:=card_le_card (inter_subset_right (s₁:=G.neighborFinset a.val) (s₂:=R))
  have total:=card_sdiff_add_card_inter (G.neighborFinset a.val) R
  rw[card_neighborFinset_eq_degree]at total
  omega
end DeanRootCores
namespace DeanRootCores
open SimpleGraph DeanPolygons Finset
variable {V:Type} [DecidableEq V] {G:SimpleGraph V}
omit [DecidableEq V] in
private theorem _z301 {a b:V} {U:Set V} (e:G.Adj a b) (ha:a ∈ U) (hb:b ∈ U) :
    _z303 G U a b 1:=by
  refine ⟨e.toWalk,by simp[e.ne],rfl,?_⟩
  intro w hw
  have h:w=a ∨ w=b:=by simpa[Adj.toWalk] using hw
  exact h.elim (fun e=>e ▸ ha) (fun e=>e ▸ hb)
omit [DecidableEq V] in
private theorem prepend {a b c:V} {U W:Set V} {n:ℕ} (e:G.Adj a b)
    (p:_z303 G U b c n) (fresh:a ∉ U) (ha:a ∈ W) (sub:U ⊆ W) :
    _z303 G W a c (n+1):=by
  obtain ⟨p,hp,hl,hs⟩:=p
  refine ⟨.cons e p,hp.cons (fun h=>fresh (hs _ h)),by simp[hl],?_⟩
  intro w hw
  exact (List.mem_cons.mp hw).elim (fun h=>h ▸ ha) (fun h=>sub (hs _ h))
private theorem _z229 {a b:V} {T:Finset V} {j:ℕ}
    (hab:a ≠ b) (ha:a ∉ T) (hb:b ∉ T) (cl:G.IsClique (T:Set V))
    (ea:∀ u ∈ T,G.Adj a u) (eb:∀ u ∈ T,G.Adj u b)
    (bound:j≤ T.card) (direct:j=0 → G.Adj a b) :
    _z303 G (↑(insert a (insert b T)):Set V) a b (j+1):=by
  induction j generalizing a T with
  | zero=>exact _z301 (direct rfl) (by simp) (by simp)
  | succ j ih =>
    obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < T.card)
    have tail:=ih (a:=u) (T:=T.erase u) (fun h=>hb (h ▸ hu)) (notMem_erase _ _)
      (fun h=>hb (mem_erase.mp h).2)
      (fun _ hi _ hj h=>cl (mem_erase.mp hi).2 (mem_erase.mp hj).2 h)
      (fun v hv=>cl hu (mem_erase.mp hv).2 (Ne.symm (mem_erase.mp hv).1))
      (fun v hv=>eb v (mem_erase.mp hv).2) (by rw[card_erase_of_mem hu]; omega)
      (fun _=>eb u hu)
    apply prepend (ea u hu) tail
    · simp[show a ≠ u from fun h=>ha (h ▸ hu),hab,ha]
    · simp
    · intro v hv
      simp only[coe_insert,Set.mem_insert_iff,mem_coe]at hv ⊢
      exact Or.inr (hv.elim (fun h=>Or.inr (h ▸ hu))
        (fun h=>h.imp_right (fun w=>(mem_erase.mp w).2)))
structure CliqueCore (G:SimpleGraph V) (x:V) (T:Finset V):Prop where
  fresh:x ∉ T
  clique:G.IsClique (T:Set V)
  edges:∀ u ∈ T,G.Adj x u
theorem CliqueCore.paths {x t:V} {T:Finset V} (c:CliqueCore G x T) (ht:t ∈ T)
    {i:ℕ} (hi:i < T.card):_z303 G (↑(insert x T):Set V) x t (i+1):=by
  have p:=_z229 (T:=T.erase t) (fun h=>c.fresh (h ▸ ht))
    (a:=x) (b:=t) (fun h=>c.fresh (mem_erase.mp h).2) (notMem_erase _ _)
    (fun _ hu _ hv h=>c.clique (mem_erase.mp hu).2 (mem_erase.mp hv).2 h)
    (fun u hu=>c.edges u (mem_erase.mp hu).2)
    (fun u hu=>c.clique (mem_erase.mp hu).2 ht (mem_erase.mp hu).1)
    (j:=i) (by rw[card_erase_of_mem ht]; omega) (fun _=>c.edges t ht)
  simpa[insert_erase ht] using p
structure BicliqueCore (G:SimpleGraph V) (x:V) (S T:Finset V):Prop where
  freshS:x ∉ S
  freshT:x ∉ T
  disjoint:Disjoint S T
  edges:∀ a ∈ insert x S,∀ b ∈ T,G.Adj a b
theorem BicliqueCore.odd_paths {x t:V} {S T:Finset V} (c:BicliqueCore G x S T)
    (ht:t ∈ T) {i:ℕ} (hs:i≤ S.card) (hi:i < T.card) :
    _z303 G (↑(insert x (S ∪ T)):Set V) x t (2*i+1):=by
  induction i generalizing x S T with
  | zero=>exact _z301 (c.edges x (mem_insert_self ..) t ht) (by simp) (by simp[ht])
  | succ i ih =>
    obtain ⟨a,ha⟩:=card_pos.mp (by omega:0<S.card)
    obtain ⟨b,hb⟩:=card_pos.mp (show 0 < (T.erase t).card by rw[card_erase_of_mem ht]; omega)
    obtain ⟨hbt,hbT⟩:=mem_erase.mp hb
    have small:BicliqueCore G a (S.erase a) (T.erase b):=by
      refine ⟨notMem_erase _ _,fun h=>Finset.disjoint_left.mp c.disjoint ha (mem_erase.mp h).2,
        c.disjoint.mono (erase_subset ..) (erase_subset ..),?_⟩
      intro v hv w hw
      exact c.edges v (mem_insert_of_mem ((mem_insert.mp hv).elim (fun h=>h ▸ ha)
        (fun h=>(mem_erase.mp h).2))) w (mem_erase.mp hw).2
    have p:=ih small (mem_erase.mpr ⟨Ne.symm hbt,ht⟩)
      (by rw[card_erase_of_mem ha]; omega) (by rw[card_erase_of_mem hbT]; omega)
    let U:=insert b (insert a ((S.erase a) ∪ (T.erase b)))
    have ba:=(c.edges a (mem_insert_of_mem ha) b hbT).symm
    have hba:=ba.ne
    have bS:=Finset.disjoint_right.mp c.disjoint hbT
    have q:=prepend (W:=(U:Set V)) ba p (by simp[hba,bS]) (by simp[U])
      (fun _ h=>mem_insert_of_mem h)
    have xa:x ≠ a:=fun h=>c.freshS (h ▸ ha)
    have xb:x ≠ b:=fun h=>c.freshT (h ▸ hbT)
    have r:=prepend (W:=(↑(insert x (S ∪ T)):Set V)) (c.edges x (mem_insert_self ..) b hbT) q
      (by simp[U,xa,xb,c.freshS,c.freshT]) (by simp) (by
        intro v hv
        change v ∈ U at hv
        simp only[U,mem_insert,mem_union,mem_erase]at hv
        exact mem_insert_of_mem (mem_union.mpr (hv.elim (fun h=>Or.inr (h ▸ hbT))
          (fun h=>h.elim (fun he=>Or.inl (he ▸ ha)) (fun w=>w.imp And.right And.right)))))
    convert r using 1
    all_goals omega
theorem BicliqueCore.even_paths {x s:V} {S T:Finset V} (c:BicliqueCore G x S T)
    (hs:s ∈ S) {i:ℕ} (hi:i < S.card) (ht:i < T.card) :
    _z303 G (↑(insert x (S ∪ T)):Set V) x s (2*i+2):=by
  obtain ⟨b,hb⟩:=card_pos.mp (by omega:0<T.card)
  have flip:BicliqueCore G b (T.erase b) S:=by
    refine ⟨notMem_erase _ _,Finset.disjoint_right.mp c.disjoint hb,
      c.disjoint.symm.mono (erase_subset ..) (fun _ h=>h),?_⟩
    intro u hu v hv
    rw[insert_erase hb]at hu
    exact (c.edges v (mem_insert_of_mem hv) u hu).symm
  have p:=flip.odd_paths hs (i:=i) (by rw[card_erase_of_mem hb]; omega) hi
  have xb:x ≠ b:=fun e=>c.freshT (e ▸ hb)
  exact prepend (c.edges x (mem_insert_self ..) b hb) p
    (by simp[xb,c.freshS,c.freshT]) (by simp) (by
      intro w hw
      simp only[coe_insert,Set.mem_insert_iff,coe_union,Set.mem_union,mem_coe]at hw ⊢
      exact Or.inr (hw.elim (fun e=>Or.inr (e ▸ hb))
        (fun h=>h.elim (fun h=>Or.inr (mem_erase.mp h).2) Or.inl)))
structure DoubleCore (G:SimpleGraph V) (x u v:V) (T:Finset V):Prop where
  xu:G.Adj x u
  xv:G.Adj x v
  uv:u ≠ v
  fresh:x ∉ T
  left:CliqueCore G u T
  right:CliqueCore G v T
theorem DoubleCore.to_arm {x u v:V} {T:Finset V} (c:DoubleCore G x u v T)
    {i:ℕ} (hi:i < T.card) :
    _z303 G (↑(insert x (insert u (insert v T))):Set V) x v (3+i):=by
  have p:=_z229 c.uv c.left.fresh c.right.fresh c.left.clique c.left.edges
    (fun a ha=>(c.right.edges a ha).symm) (j:=i+1) (by omega) (by omega)
  have q:=prepend (W:=(↑(insert x (insert u (insert v T))):Set V)) c.xu p
    (by simp[c.xu.ne,c.xv.ne,c.fresh]) (by simp) (fun _ h=>mem_insert_of_mem h)
  convert q using 1
  all_goals omega
theorem DoubleCore.to_clique {x u v t:V} {T:Finset V} (c:DoubleCore G x u v T)
    (ht:t ∈ T) (size:2≤ T.card) {i:ℕ} (hi:i≤ T.card) :
    _z303 G (↑(insert x (insert u (insert v T))):Set V) x t (2+i):=by
  let U:Set V:=↑(insert x (insert u (insert v T)))
  by_cases short:i < T.card
  · have p:=c.left.paths ht short
    have q:=prepend (W:=U) c.xu p (by simp[c.xu.ne,c.fresh]) (by simp[U]) (by
      intro w hw
      simp only[coe_insert,Set.mem_insert_iff,mem_coe]at hw
      exact mem_insert_of_mem (hw.imp_right (fun hw=>mem_insert_of_mem hw) |> mem_insert.mpr))
    convert q using 1
    all_goals omega
  let R:=T.erase t
  have restrict (a:V) (h:CliqueCore G a T):CliqueCore G a R :=
    ⟨fun e=>h.fresh (mem_erase.mp e).2,
     fun _ hp _ hq hn=>h.clique (mem_erase.mp hp).2 (mem_erase.mp hq).2 hn,
     fun w hw=>h.edges w (mem_erase.mp hw).2⟩
  have red:DoubleCore G x u v R :=
    ⟨c.xu,c.xv,c.uv,fun h=>c.fresh (mem_erase.mp h).2,restrict _ c.left,restrict _ c.right⟩
  have cardR:R.card=T.card-1:=card_erase_of_mem ht
  have p:=red.to_arm (i:=T.card-2) (by omega)
  have e:=c.right.edges t ht
  have q:=_z301 (U:=({v,t} : Set V)) e (by simp) (by simp)
  have tx:t ≠ x:=fun h=>c.fresh (h ▸ ht)
  have tu:t ≠ u:=fun h=>c.left.fresh (h ▸ ht)
  have tv:=e.ne.symm
  have r:=_z267 p q (by
    intro w hw hw'
    rcases (show w=v ∨ w=t from hw') with h|rfl
    · exact h
    · simp[tx,tu,tv,R]at hw)
  obtain ⟨w,hw,hl,hsub⟩:=r
  refine ⟨w,hw,hl.trans (by omega),fun a ha=>?_⟩
  rcases hsub a ha with h|h
  · simp only[coe_insert,Set.mem_insert_iff,mem_coe]at h ⊢
    exact h.imp_right (fun h=>h.imp_right (fun h=>h.imp_right (fun h=>(mem_erase.mp h).2)))
  · rcases (show a=v ∨ a=t from h) with rfl|rfl <;> simp[ht]
end DeanRootCores
namespace DeanRootCores
open SimpleGraph DeanBlocks DeanSeparations DeanProgressions DeanPolygons Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
def _z220 (V:Type) [Fintype V] (k:ℕ):Prop :=
  ∀ {W:Type} [Fintype W] [DecidableEq W] (B:SimpleGraph W) [DecidableRel B.Adj]
      (a b:W) (j:ℕ),Fintype.card W < Fintype.card V → 2≤ j → j≤ k → a ≠ b →
      4≤ Fintype.card W → IsTwoConn (_z295 B a b) →
      (∀ u v,u ≠ a → u ≠ b → v ≠ a → v ≠ b → u ≠ v → j≤ B.degree u ∨ j≤ B.degree v) →
      _z269 (_z294 B a b Set.univ) (j-1)
theorem _z91 {k:ℕ} {T U:Finset V} {w t:V}
    (ts:2≤ T.card) (small:T.card≤ k) (hw:w ∈ U) (two:IsTwoConn G)
    (qt:Disjoint (_z302 G U w) T) (ht:t ∈ T)
    (boundary:∀ a ∈ _z302 G U w,∀ b ∉ _z302 G U w,G.Adj a b → b ∈ T)
    (first:∃ a ∈ _z302 G U w,G.Adj a t)
    (other:∃ a ∈ _z302 G U w,∃ u ∈ T.erase t,G.Adj a u)
    (qsz:2≤ (_z302 G U w).card) (bsmall:(_z302 G U w).card+2 < Fintype.card V)
    (high:∀ a b,a ∈ _z302 G U w → b ∈ _z302 G U w → a ≠ b → k≤ G.degree a ∨ k≤ G.degree b)
    (ih:_z220 V k) :
    _z269 (_z294 (_z253 G (_z302 G U w) (T.erase t) {t}) (.inr 0) (.inr 1) Set.univ)
      (k-(T.card-2)-1):=by
  classical
  let Q:=_z302 G U w
  let B:=_z253 G Q (T.erase t) {t}
  let j:=k-(T.card-2)
  have bs:Fintype.card ({v // v ∈ Q} ⊕ Fin 2)=Q.card+2:=by simp
  change 2≤ Q.card at qsz
  change Q.card+2 < Fintype.card V at bsmall
  have aug:=_z21 two hw (qt.mono_right (erase_subset t T))
    (X1:={t}) (fun a ha b hb e=>by
      by_cases eq:b=t
      · exact mem_union_right _ (mem_singleton.mpr eq)
      exact mem_union_left _ (mem_erase.mpr ⟨eq,boundary a ha b hb e⟩)) other
    (by obtain ⟨a,ha,e⟩:=first; exact ⟨a,ha,t,mem_singleton_self _,e⟩)
  have jpos:2≤ j:=by dsimp[j]; omega
  have jj:j≤ k:=Nat.sub_le ..
  have fam:=ih B (.inr 0) (.inr 1) j (by omega) jpos jj (fun e=>(by decide:(0:Fin 2) ≠ 1) (Sum.inr.inj e)) (by omega) aug (by
    intro a b a0 a1 b0 b1 ne
    cases a with
    | inr i=>fin_cases i <;> contradiction
    | inl a =>
      cases b with
      | inr i=>fin_cases i <;> contradiction
      | inl b =>
        have keep (v:{w // w ∈ Q}) (h:k≤ G.degree v.val):j≤ B.degree (.inl v):=by
          have gain:=_z234 v ht ts (boundary _ v.property)
          change G.degree v.val≤ B.degree (.inl v) + (T.card-2) at gain
          dsimp[j]
          omega
        exact (high a b a.property b.property
          (fun e=>ne (congrArg Sum.inl (Subtype.ext e)))).imp (keep a) (keep b))
  exact fam
theorem _z34 {x y:V} {T:Finset V} {k:ℕ}
    (xy:x ≠ y) (core:CliqueCore G x T) (nx:G.neighborFinset x=T)
    (ny:G.neighborFinset y=T) (two:IsTwoConn G)
    (sz:k+2≤ Fintype.card V) (ts:2≤ T.card) (small:T.card < k-1)
    (high:∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ G.degree u ∨ k≤ G.degree v)
    (ih:_z220 V k) :
    _z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  let U:=(insert x (insert y T))ᶜ
  have yT:y ∉ T:=fun h=>(G.mem_neighborFinset _ _).mp (ny ▸ h) |> fun e=>e.ne rfl
  have usz:2≤ U.card:=by
    have h:(insert x (insert y T)).card≤ T.card+2:=by
      have:=card_insert_le x (insert y T)
      have:=card_insert_le y T
      omega
    rw[show U.card = _ from card_compl _]
    omega
  obtain ⟨a,ha,b,hb,ab⟩:=one_lt_card.mp (by omega:1 < U.card)
  have out {v:V} (hv:v ∈ U):v ≠ x ∧ v ≠ y ∧ v ∉ T:=by
    simpa[U] using hv
  obtain ⟨w,hw,degree⟩:∃ w ∈ U,k≤ G.degree w :=
    (high a b (out ha).1 (out ha).2.1 (out hb).1 (out hb).2.1 ab).elim
      (fun h=>⟨a,ha,h⟩) (fun h=>⟨b,hb,h⟩)
  let Q:=_z302 G U w
  have wQ:w ∈ Q:=_z186 hw
  have outside {v:V} (hv:v ∈ Q):=out (_z221 hv)
  have xQ:x ∉ Q:=fun h=>(outside h).1 rfl
  have yQ:y ∉ Q:=fun h=>(outside h).2.1 rfl
  have qt:Disjoint Q T:=Finset.disjoint_left.mpr (fun _ hv=>(outside hv).2.2)
  have boundary (a:V) (ha:a ∈ Q) (b:V) (hb:b ∉ Q) (e:G.Adj a b):b ∈ T:=by
    by_contra no
    have noadj (r:V) (eq:G.neighborFinset r=T):b ≠ r:=by
      rintro rfl
      exact (outside ha).2.2 (eq ▸ (G.mem_neighborFinset _ _).mpr e.symm)
    exact _z148 ha (show b ∈ U by simp[U,noadj x nx,noadj y ny,no]) hb e
  obtain ⟨t,ht,first,other⟩:=_z154 wQ xQ core.fresh two boundary
  have qsz:2≤ Q.card:=by
    have sub:G.neighborFinset w ⊆ Q ∪ T:=by
      intro v hv
      by_cases h:v ∈ Q
      · exact mem_union_left _ h
      exact mem_union_right _ (boundary w wQ v h ((G.mem_neighborFinset _ _).mp hv))
    have bound:=(card_le_card sub).trans (card_union_le ..)
    rw[card_neighborFinset_eq_degree]at bound
    omega
  let B:=_z253 G Q (T.erase t) {t}
  let j:=k-(T.card-2)
  have bsmall:Q.card+2 < Fintype.card V:=by
    have tq:t ∉ Q:=fun h=>Finset.disjoint_left.mp qt h ht
    have xt:x ≠ t:=fun e=>core.fresh (e ▸ ht)
    have yt:y ≠ t:=fun e=>yT (e ▸ ht)
    have h:=card_le_univ (insert x (insert y (insert t Q)))
    have ax:x ∉ insert y (insert t Q):=by simp[xy,xt,xQ]
    have ay:y ∉ insert t Q:=by simp[yt,yQ]
    rw[card_insert_of_notMem ax,card_insert_of_notMem ay,card_insert_of_notMem tq]at h
    omega
  have jpos:2≤ j:=by dsimp[j]; omega
  have fam:=_z91 (k:=k) (ts:=ts) (small:=by omega) hw two (t:=t)
    qt ht boundary first other qsz bsmall
    (fun a b ha hb=>high a b (outside ha).1 (outside ha).2.1 (outside hb).1 (outside hb).2.1) ih
  let R:=T.erase t
  let K:=insert x R
  have ck:CliqueCore G x R := ⟨fun h=>core.fresh (mem_erase.mp h).2,
    fun _ ha _ hb ne=>core.clique (mem_erase.mp ha).2 (mem_erase.mp hb).2 ne,
    fun _ h=>core.edges _ (mem_erase.mp h).2⟩
  have rsz:R.card=T.card-1:=card_erase_of_mem ht
  have yt:=(G.mem_neighborFinset _ _).mp (show t ∈ G.neighborFinset y by rwa[ny])
  have qk:Disjoint Q K:=Finset.disjoint_left.mpr (by
    intro v hv hK
    rcases mem_insert.mp hK with rfl|h
    · exact xQ hv
    exact (outside hv).2.2 (mem_erase.mp h).2)
  have fam' : _z269 (_z294 B (.inr 0) (.inr 1) Set.univ) (j-2+1):=by
    rwa[show j-2+1=j-1 by omega]
  have all:=_z124 (Q:=Q) (h:=T.card-2) (b:=1) (e:=1) qt qk yt ht
    yQ yT (show y ∉ K by simp[K,R,xy.symm,yT])
    (show t ∉ K by simp[K,R,show t ≠ x from fun e=>core.fresh (e ▸ ht)])
    (Or.inl rfl) (fun u hu i hi=>by
      simpa only [one_mul,Nat.add_comm 1] using ck.paths hu (i:=i) (by omega)) fam'
  convert all using 1
  dsimp[j]
  omega
end DeanRootCores
namespace DeanRootCores
open SimpleGraph DeanBlocks DeanSeparations DeanPolygons DeanProgressions Finset
def _z256 {W:Type*} (G:SimpleGraph W) (A X:Finset W) :
    SimpleGraph (Option {v:W // v ∈ A}) where
  Adj o1 o2 :=
    match o1,o2 with
    | none,none=>False
    | none,some a=>∃ u ∈ X,G.Adj u a.1
    | some a,none=>∃ u ∈ X,G.Adj u a.1
    | some a,some b=>G.Adj a.1 b.1
  symm := ⟨fun o1 o2 h ↦ by
    cases o1 <;> cases o2
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun o h ↦ by
    cases o
    · exact h
    · exact G.ne_of_adj h rfl⟩
noncomputable instance instDecidableRelContractOne {W:Type*} (G:SimpleGraph W)
    (A X:Finset W):DecidableRel (_z256 G A X).Adj:=by
  classical
  infer_instance
lemma _z37 {W:Type*} {G:SimpleGraph W} {A X:Finset W}
    {b c:{v:W // v ∈ A}} (wlk:(_z256 G A X).Walk (some b) (some c))
    (hno:none ∉ wlk.support) (hpath:wlk.IsPath) :
    ∃ r:G.Walk b.1 c.1,r.IsPath ∧ r.length=wlk.length ∧
      ∀ t ∈ r.support,∃ ht:t ∈ A,(some ⟨t,ht⟩:Option {v:W // v ∈ A}) ∈ wlk.support:=by
  suffices hgen:∀ {o1 o2:Option {v:W // v ∈ A}} (w:(_z256 G A X).Walk o1 o2),
      none ∉ w.support → w.IsPath → ∀ (b c:{v:W // v ∈ A}),o1=some b → o2=some c →
      ∃ r:G.Walk b.1 c.1,r.IsPath ∧ r.length=w.length ∧
        ∀ t ∈ r.support,∃ ht:t ∈ A,(some ⟨t,ht⟩:Option {v:W // v ∈ A}) ∈ w.support from
    hgen wlk hno hpath b c rfl rfl
  intro o1 o2 w
  induction w with
  | nil =>
    intro _ _ b c ho1 ho2
    have hbc:b=c:=Option.some.inj (ho1.symm.trans ho2)
    subst hbc; subst ho1
    refine ⟨.nil,Walk.IsPath.nil,rfl,fun t ht ↦ ?_⟩
    simp only[Walk.support_nil,List.mem_singleton]at ht
    subst ht
    exact ⟨b.2,Walk.start_mem_support _⟩
  | @cons u1 u2 u3 hadj_step tl ihtl =>
    intro hno_w hpath_w b c ho1 ho2
    subst ho1
    cases u2 with
    | none=>exact (hno_w (by simp)).elim
    | some b' =>
      have hno_tl:none ∉ tl.support:=fun hm ↦ hno_w (by simp[hm])
      have hnd:=hpath_w.support_nodup
      simp only[Walk.support_cons,List.nodup_cons]at hnd
      obtain ⟨r,hr_path,hr_len,hr_supp⟩:=ihtl hno_tl hpath_w.of_cons b' c rfl ho2
      have hb_not_r:b.1 ∉ r.support:=by
        intro hbr
        obtain ⟨hbA,hbm⟩:=hr_supp b.1 hbr
        have heq:(⟨b.1,hbA⟩:{v:W // v ∈ A})=b:=Subtype.ext rfl
        exact hnd.1 (heq ▸ hbm)
      let hadj_G:G.Adj b.1 b'.1:=hadj_step
      refine ⟨.cons hadj_G r,Walk.IsPath.cons hr_path hb_not_r,?_,fun t ht ↦ ?_⟩
      · rw[Walk.length_cons,Walk.length_cons,hr_len]
      · simp only[Walk.support_cons,List.mem_cons]at ht
        rcases ht with rfl | ht
        · exact ⟨b.2,Walk.start_mem_support _⟩
        · obtain ⟨htA,htm⟩:=hr_supp t ht
          exact ⟨htA,List.mem_cons_of_mem _ htm⟩
lemma _z94 {W:Type*} {G:SimpleGraph W} {A X:Finset W}
    (hdisj:Disjoint A X) {y:{v:W // v ∈ A}}
    (p:(_z256 G A X).Walk none (some y)) (hp:p.IsPath) :
    ∃ u ∈ X,∃ q:G.Walk u y.1,q.IsPath ∧ q.length=p.length ∧
      ∀ t ∈ q.support.tail,t ∈ A:=by
  cases p with
  | @cons _ mid _ hadj rest =>
    cases mid with
    | none=>exact hadj.elim
    | some a =>
      have hnd:=hp.support_nodup
      simp only[Walk.support_cons,List.nodup_cons]at hnd
      have hp_tl:rest.IsPath:=hp.of_cons
      clear hp
      rw[Walk.length_cons]
      rcases hadj with ⟨u,huX,hadj_ua⟩
      obtain ⟨r,hr_path,hr_len,hr_supp⟩:=_z37 rest hnd.1 hp_tl
      have hu_not_r:u ∉ r.support:=by
        intro hur
        obtain ⟨huA,_⟩:=hr_supp u hur
        exact Finset.disjoint_left.mp hdisj huA huX
      refine ⟨u,huX,.cons hadj_ua r,Walk.IsPath.cons hr_path hu_not_r,by rw[Walk.length_cons,hr_len],?_⟩
      intro t ht
      simp only[Walk.support_cons,List.tail_cons]at ht
      exact (hr_supp t ht).1
theorem _z112 {W:Type*} {G:SimpleGraph W} {H:SimpleGraph (Option W)}
    (two:IsTwoConn G) (inc:∀ a b,G.Adj a b → H.Adj (some a) (some b))
    {u v:W} (uv:u ≠ v) (hu:H.Adj none (some u)) (hv:H.Adj none (some v)) :
    IsTwoConn H:=by
  let f:G →g H := ⟨some,fun h=>inc _ _ h⟩
  have reach (a:Option W):H.Reachable none a:=by
    cases a with
    | none=>exact Reachable.refl _
    | some a=>exact hu.reachable.trans ((two.1 u a).map f)
  refine ⟨@Connected.mk _ H (fun a b=>(reach a).symm.trans (reach b)) ⟨none⟩,?_⟩
  intro r
  cases r with
  | none =>
    apply _z59 (some u) (Option.some_ne_none u)
    intro a ha
    cases a with
    | none=>exact (ha rfl).elim
    | some a =>
      let g:G →g H.induce {o | o ≠ none} :=
        ⟨fun t=>⟨some t,Option.some_ne_none _⟩,fun e=>inc _ _ e⟩
      exact (two.1 u a).map g
  | some r =>
    obtain ⟨b,br,e⟩:∃ b ≠ r,H.Adj none (some b):=by
      by_cases eq:u=r
      · exact ⟨v,eq ▸ uv.symm,hv⟩
      exact ⟨u,eq,hu⟩
    let O:Set (Option W):={o | o ≠ some r}
    let R:Set W:={a | a ≠ r}
    let g:G.induce R →g H.induce O :=
      ⟨fun t=>⟨some t.val,fun h=>t.property (Option.some.inj h)⟩,fun h=>inc _ _ h⟩
    apply _z59 none (Option.some_ne_none r).symm
    intro a ha
    cases a with
    | none=>exact Reachable.refl _
    | some a =>
      have ar:a ≠ r:=fun h=>ha (congrArg some h)
      have eb:(H.induce O).Adj ⟨none,(Option.some_ne_none r).symm⟩ (g ⟨b,br⟩):=e
      exact eb.reachable.trans (((two.2 r) ⟨b,br⟩ ⟨a,ar⟩).map g)
theorem _z119 {V:Type*} {G:SimpleGraph V} {B T:Finset V}
    (two:IsTwoConn (G.induce (B:Set V))) (b u:{v // v ∈ B}) (ub:u ≠ b)
    {t:V} (ht:t ∈ T) (tu:G.Adj t u.val) :
    IsTwoConn (_z295 (_z256 G B T) none (some b)):=by
  apply _z112 two (fun _ _ h=>Or.inl h) ub
  · exact Or.inl ⟨t,ht,tu⟩
  · exact _z169 _ (Option.some_ne_none b).symm
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z74 {B K T:Finset V} (a:{v // v ∈ B}) {l:ℕ}
    (outside:∀ w ∉ B,G.Adj a.val w → w ∈ K)
    (bound:(G.neighborFinset a.val ∩ K).card≤ l+1)
    (attain:(G.neighborFinset a.val ∩ K).card=l+1 → ∃ t ∈ T,G.Adj t a.val) :
    G.degree a.val≤ (_z256 G B T).degree (some a) + l:=by
  classical
  let H:=_z256 G B T
  let N:=G.neighborFinset a.val
  let I:=(N ∩ B).subtype (· ∈ B)
  let f:{v // v ∈ B} ↪ Option {v // v ∈ B} := ⟨some,Option.some_injective _⟩
  have hI:I.card=(N ∩ B).card:=by
    rw[show I.card = _ from card_subtype _ _,filter_true_of_mem (fun _ h=>(mem_inter.mp h).2)]
  have sub:I.map f ⊆ H.neighborFinset (some a):=by
    intro w hw
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hw
    apply (H.mem_neighborFinset _ _).mpr
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_subtype.mp hv)).1
  have lower:=card_le_card sub
  rw[card_map,hI,card_neighborFinset_eq_degree]at lower
  have containment:N \ B ⊆ N ∩ K:=by
    intro w hw
    obtain ⟨hn,hb⟩:=mem_sdiff.mp hw
    exact mem_inter.mpr ⟨hn,outside w hb ((G.mem_neighborFinset _ _).mp hn)⟩
  have loss:=card_le_card containment
  have total:=card_sdiff_add_card_inter N B
  change (N \ B).card + (N ∩ B).card=G.degree a.val at total
  change (N ∩ K).card≤ l+1 at bound
  change G.degree a.val≤ H.degree (some a) + l
  by_cases eq:(N ∩ K).card=l+1
  · obtain ⟨t,ht,edge⟩:=attain eq
    have more:insert none (I.map f) ⊆ H.neighborFinset (some a) :=
      insert_subset ((H.mem_neighborFinset _ _).mpr (show H.Adj (some a) none from ⟨t,ht,edge⟩)) sub
    have le:=card_le_card more
    have fresh:none ∉ I.map f:=by simp[f]
    rw[card_insert_of_notMem fresh,card_map,hI,card_neighborFinset_eq_degree]at le
    omega
  · omega
theorem _z48 {k l a e m:ℕ} {B K T:Finset V} {x y z:V}
    (b u:{v // v ∈ B}) (ub:u ≠ b) (con:IsTwoConn (G.induce (B:Set V)))
    (size:3≤ B.card) (smaller:B.card+1 < Fintype.card V) (enough:l+2≤ k)
    (bk:Disjoint B K) (tk:T ⊆ K) (attach:∃ t ∈ T,G.Adj t u.val)
    (degree:∀ v:{w // w ∈ B},v ≠ b → v.val ≠ z → k≤ G.degree v.val)
    (loss:∀ v:{w // w ∈ B},v ≠ b → v.val ≠ z →
      (∀ w ∉ B,G.Adj v.val w → w ∈ K) ∧ (G.neighborFinset v.val ∩ K).card≤ l+1 ∧
      ((G.neighborFinset v.val ∩ K).card=l+1 → ∃ t ∈ T,G.Adj t v.val))
    (step:e=1 ∨ e=2) (heads:∀ t ∈ T,∀ i<l+1,_z303 G (K:Set V) x t (a+e*i))
    {L:Set V} (tail:_z303 G L b.val y m) (bj:_z298 (B:Set V) L b.val)
    (noCore:∀ v ∈ K,v ∉ L) (ih:_z220 V k) :
    _z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  let H:=_z256 G B T
  have szH:Fintype.card (Option {w // w ∈ B})=B.card+1:=by simp
  obtain ⟨t,ht,tu⟩:=attach
  have aug:=_z119 con b u ub ht tu
  have deg (v:{w // w ∈ B}) (vb:v ≠ b) (vz:v.val ≠ z):k-l≤ H.degree (some v):=by
    obtain ⟨border,atMost,hit⟩:=loss v vb vz
    have le:=_z74 v border atMost hit
    have high:=degree v vb vz
    change G.degree v.val≤ H.degree (some v)+l at le
    omega
  obtain ⟨c,d,ds,run⟩:=ih H none (some b) (k-l) (by omega) (by omega) (Nat.sub_le ..)
    (Option.some_ne_none b).symm (by omega) aug (by
      intro v w vn vb wn wb vw
      obtain _|v:=v
      · exact (vn rfl).elim
      obtain _|w:=w
      · exact (wn rfl).elim
      by_cases vz:v.val=z
      · exact Or.inr (deg w (fun h=>wb (congrArg some h))
          (fun wz=>vw (congrArg some (Subtype.ext (vz.trans wz.symm)))))
      exact Or.inl (deg v (fun h=>vb (congrArg some h)) vz))
  suffices h:_z269 (_z294 G x y Set.univ) ((k-l-2)+l+1) by
    rwa[show k-l-2+l+1=k-1 by omega]at h
  apply _z117 (a:=c+m) (b:=a) ds step
  intro i hi
  obtain ⟨p,hp,len,_⟩:=run i (by omega)
  obtain ⟨v,hv,q,hq,ql,seen⟩:=_z94 (bk.mono_right tk) p hp
  let A:Set V:={w | w=v ∨ w∈B}
  have start:_z303 G A v b.val (c+d*i):=by
    refine ⟨q,hq,ql.trans len,?_⟩
    intro w hw
    rw[← Walk.cons_tail_support q]at hw
    exact (List.mem_cons.mp hw).imp_right (seen w)
  have join:_z298 A L b.val:=by
    intro w ha hl
    exact ha.elim (fun eq=>(noCore v (tk hv) (eq ▸ hl)).elim) (fun hb=>bj w hb hl)
  have extPath:=_z267 start tail join
  refine ⟨v,(K:Set V),A ∪ L,?_,by convert extPath using 1; omega,heads v hv⟩
  intro w hw hit
  rcases hit with (eq|hb)|hl
  · exact eq
  · exact (Finset.disjoint_left.mp bk hb hw).elim
  · exact (noCore w hw hl).elim
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem ExteriorBlock.paths_without_attachment {C K:Finset V} {x y z:V} {k:ℕ}
    (E:ExteriorBlock G C y z) (hk:3≤ k) (yc:y ∈ C) (xk:x ∈ K)
    (dis:Disjoint C K) (con:(G.induce (C:Set V)).Connected)
    (border:∀ u ∈ C,∀ v ∉ C,G.Adj u v → v ∈ K) (two:IsTwoConn G)
    (toCore:∀ v ∈ K,∃ m,_z303 G (K:Set V) x v m)
    (absent:∀ u ∈ E.B,u ≠ E.f y → ∀ v ∈ K,¬ G.Adj v u)
    (high:∀ v,v ≠ x → v ≠ y → v ≠ z → k≤ G.degree v)
    (ih:_z220 V k):_z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  obtain ⟨port,m,tail⟩:=E.tail yc con
  obtain ⟨u,uc,v,vk,vu,diff,other,n,approach⟩:=E.access yc xk dis border two
  let b:=E.f y
  let a:=E.f u
  have hb:b ∈ E.P:=port
  have ha:a ∈ E.P:=other (fun h=>absent u h (fun eq=>diff ((E.fix u h).trans eq)) v vk vu)
  have ports:E.P={a,b}:=(eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    (by rw[card_pair diff]; exact E.few)).symm
  let A:(E.B:Set V) := ⟨a,E.ports ha⟩
  let B:(E.B:Set V) := ⟨b,E.ports hb⟩
  have ordinary (w:(E.B:Set V)) (free:w.val ∉ E.P):k≤ (G.induce (E.B:Set V)).degree w:=by
    have sub:G.neighborSet w.val ⊆ (E.B:Set V):=by
      intro t adj
      by_contra outside
      by_cases tc:t ∈ C
      · exact free (E.boundary _ w.property _ tc outside adj)
      exact absent w.val w.property (fun eq=>free (eq ▸ hb)) t
        (border _ (E.sub w.property) _ tc adj) (show G.Adj w.val t from adj).symm
    have retain:(G.induce (E.B:Set V)).degree w=G.degree w.val :=
      (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _)).trans
        (degree_induce_of_neighborSet_subset (v:=w) sub)
    rw[retain]
    exact high _ (fun eq=>Finset.disjoint_left.mp dis (E.sub w.property) (eq ▸ xk))
      (fun eq=>free (E.mark _ w.property (Or.inl eq))) (fun eq=>free (E.mark _ w.property (Or.inr eq)))
  obtain ⟨w,hw,free⟩:=exists_mem_notMem_of_card_lt_card E.interior
  have large:=ordinary ⟨w,hw⟩ free
  have bound:=(G.induce (E.B:Set V)).degree_lt_card_verts ⟨w,hw⟩
  have small:E.B.card < Fintype.card V:=by
    have nx:x ∉ E.B:=fun h=>Finset.disjoint_left.mp dis (E.sub h) xk
    have le:=card_le_univ (insert x E.B)
    rwa[card_insert_of_notMem nx]at le
  have deg (w:(E.B:Set V)) (wa:w ≠ A) (wb:w ≠ B):=ordinary w (by
    rw[ports,mem_insert,mem_singleton]
    exact fun h=>h.elim (fun eq=>wa (Subtype.ext eq)) (fun eq=>wb (Subtype.ext eq)))
  have le:G.induce (E.B:Set V)≤ _z295 (G.induce (E.B:Set V)) A B:=fun _ _ e=>Or.inl e
  obtain ⟨h,d,step,run⟩:=ih (G.induce (E.B:Set V)) A B k (by simpa using small)
    (by omega) le_rfl (fun eq=>diff (congrArg Subtype.val eq)) (by omega)
    ⟨E.two.1.mono le,fun r=>(E.two.2 r).mono (fun _ _ e=>le e)⟩ (fun w _ wa wb _ _ _=>Or.inl (deg w wa wb))
  obtain ⟨p,head⟩:=toCore v vk
  let U:Set V:={w | w ∈ C ∧ E.f w=a}
  obtain ⟨q,sq,lq,hq⟩:=approach
  have extPath:_z303 G (insert v U) v a (n+1) :=
    ⟨q.cons vu,sq.cons (fun hit=>Finset.disjoint_left.mp dis (hq _ hit).1 vk),
      by simp[lq],fun w hw=>(List.mem_cons.mp hw).imp_right (hq w)⟩
  have pre:=_z267 head extPath (fun w wk h=>h.elim id
    (fun hw=>(Finset.disjoint_left.mp dis hw.1 wk).elim))
  refine ⟨p+(n+1)+h+m,d,step,fun i hi=>?_⟩
  obtain ⟨r,sr,lr,_⟩:=run i hi
  let f:G.induce (E.B:Set V) ↪g G:=Embedding.induce _
  have mid:_z303 G (E.B:Set V) a b (h+d*i):=by
    refine ⟨r.map f.toHom,sr.map f.injective,(Walk.length_map f.toHom r).trans lr,?_⟩
    intro w hw
    obtain ⟨s,_,rfl⟩:=List.mem_map.mp (show w ∈ r.support.map f.toHom from (Walk.support_map f.toHom r) ▸ hw)
    exact s.property
  have left:=_z267 pre mid (fun w hw wb=>by
    rcases hw with k'|h'
    · exact (Finset.disjoint_left.mp dis (E.sub wb) k').elim
    rcases h' with eq|fiber
    · exact (Finset.disjoint_left.mp dis (E.sub wb) (eq ▸ vk)).elim
    exact (E.fix w wb).symm.trans fiber.2)
  obtain ⟨s,ss,ls,_⟩:=_z267 left tail (fun w hw hl=>by
    rcases hw with (k'|h')|wb
    · exact (Finset.disjoint_left.mp dis hl.1 k').elim
    · rcases h' with eq|fiber
      · exact (Finset.disjoint_left.mp dis hl.1 (eq ▸ vk)).elim
      exact (diff (fiber.2.symm.trans hl.2)).elim
    exact (E.fix w wb).symm.trans hl.2)
  exact ⟨s,ss,by omega,by simp⟩
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem ExteriorBlock.attach {C K T:Finset V} {x y z:V} {k l a e:ℕ}
    (E:ExteriorBlock G C y z) (yc:y ∈ C) (xk:x ∈ K)
    (dis:Disjoint C K) (con:(G.induce (C:Set V)).Connected)
    (border:∀ u ∈ C,∀ v ∉ C,G.Adj u v → v ∈ K)
    (size:3≤ E.B.card) (smaller:E.B.card+1 < Fintype.card V) (enough:l+2≤ k)
    (tk:T ⊆ K) (attached:∃ u ∈ E.B,u ≠ E.f y ∧ ∃ t ∈ T,G.Adj t u)
    (loss:∀ v ∈ E.B,v ∉ E.P → (G.neighborFinset v ∩ K).card≤ l+1 ∧
      ((G.neighborFinset v ∩ K).card=l+1 → ∃ t ∈ T,G.Adj t v))
    (step:e=1 ∨ e=2) (heads:∀ t ∈ T,∀ i<l+1,_z303 G (K:Set V) x t (a+e*i))
    (high:∀ v,v ≠ x → v ≠ y → v ≠ z → k≤ G.degree v) (ih:_z220 V k) :
    _z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  obtain ⟨pb,m,tail⟩:=E.tail yc con
  let b:(E.B:Set V) := ⟨E.f y,E.ports pb⟩
  obtain ⟨v,hv,ne,at'⟩:=attached
  let _:Nonempty V := ⟨x⟩
  obtain ⟨z',cover⟩:∃ z' : V,E.P.erase b.val ⊆ {z'}:=by
    have h:=card_erase_of_mem pb
    have sz:=E.few
    exact card_le_one_iff_subset_singleton.mp (by change (E.P.erase (E.f y)).card≤ 1; omega)
  have free (v:(E.B:Set V)) (vb:v ≠ b) (vz:v.val ≠ z'):v.val ∉ E.P:=fun p =>
    vz (mem_singleton.mp (cover (mem_erase.mpr ⟨fun eq=>vb (Subtype.ext eq),p⟩)))
  refine _z48 (K:=K) (T:=T) (z:=z') (l:=l) (a:=a) (e:=e) b
    ⟨v,hv⟩ (fun eq=>ne (congrArg Subtype.val eq)) E.two size smaller enough
    (dis.mono_left E.sub) tk at' ?_ ?_ step heads tail ?_ ?_ ih
  · intro v vb vz
    exact high _ (fun eq=>Finset.disjoint_left.mp dis (E.sub v.property) (eq ▸ xk))
      (fun eq=>free v vb vz (E.mark _ v.property (Or.inl eq)))
      (fun eq=>free v vb vz (E.mark _ v.property (Or.inr eq)))
  · intro v vb vz
    refine ⟨?_,loss _ v.property (free v vb vz)⟩
    intro w wb edge
    by_cases wc:w ∈ C
    · exact (free v vb vz (E.boundary _ v.property _ wc wb edge)).elim
    exact border _ (E.sub v.property) w wc edge
  · intro w wb hw
    exact (E.fix w wb).symm.trans hw.2
  · intro w wk hw
    exact Finset.disjoint_left.mp dis hw.1 wk
theorem ExteriorBlock.order_bound {C K:Finset V} {x y z:V} {k cap:ℕ}
    (E:ExteriorBlock G C y z) (xk:x ∈ K) (dis:Disjoint C K)
    (border:∀ u ∈ C,∀ v ∉ C,G.Adj u v → v ∈ K)
    (loss:∀ v ∈ E.B,v ∉ E.P → (G.neighborFinset v ∩ K).card≤ cap)
    (high:∀ v,v ≠ x → v ≠ y → v ≠ z → k≤ G.degree v):k < E.B.card+cap:=by
  obtain ⟨w,wb,free⟩:=exists_mem_notMem_of_card_lt_card E.interior
  have h:=high w (fun eq=>Finset.disjoint_left.mp dis (E.sub wb) (eq ▸ xk))
    (fun eq=>free (E.mark _ wb (Or.inl eq))) (fun eq=>free (E.mark _ wb (Or.inr eq)))
  have sub:G.neighborFinset w \ E.B ⊆ G.neighborFinset w ∩ K:=by
    intro v hv
    obtain ⟨vn,vb⟩:=mem_sdiff.mp hv
    have edge:=(G.mem_neighborFinset _ _).mp vn
    by_cases vc:v ∈ C
    · exact (free (E.boundary _ wb _ vc vb edge)).elim
    exact mem_inter.mpr ⟨vn,border _ (E.sub wb) v vc edge⟩
  have le:=(card_le_card sub).trans (loss w wb free)
  have sub' : G.neighborFinset w ∩ E.B ⊆ E.B.erase w:=fun v hv =>
    mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1).ne.symm,(mem_inter.mp hv).2⟩
  have lt:=card_le_card sub'
  rw[card_erase_of_mem wb]at lt
  have sum:=card_sdiff_add_card_inter (G.neighborFinset w) E.B
  rw[card_neighborFinset_eq_degree]at sum
  have:=E.size
  omega
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset
variable {V:Type} [DecidableEq V] [Fintype V] {G:SimpleGraph V}
def _z245 (G:SimpleGraph V) (x y:V):Prop :=
  ¬ ∃ T:Finset V,CliqueCore G x T ∧ y ∉ insert x T ∧ 2≤ T.card
def _z241 (G:SimpleGraph V) (x y:V):Prop :=
  ¬ ∃ (u v:V) (T:Finset V),DoubleCore G x u v T ∧ y ∉ insert x (insert u (insert v T)) ∧
    2≤ T.card
omit [Fintype V] in
theorem _z266 {a b r:V} (ra:G.Adj r a) (rb:G.Adj r b) (ab:G.Adj a b) :
    CliqueCore G r {a,b}:=by
  refine ⟨by simp[ra.ne,rb.ne],?_,?_⟩
  · intro u hu v hv ne
    simp only[mem_coe,mem_insert,mem_singleton]at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | exact ab | exact ab.symm | contradiction
  · intro u hu
    rcases (show u=a ∨ u=b by simpa using hu) with rfl|rfl <;> assumption
omit [Fintype V] in
theorem _z254 {x y a b:V} (h:_z245 G x y)
    (yx:y ≠ x) (ya:y ≠ a) (yb:y ≠ b)
    (xa:G.Adj x a) (xb:G.Adj x b):¬ G.Adj a b:=by
  intro ab
  exact h ⟨{a,b},_z266 xa xb ab,by simp[yx,ya,yb],by rw[card_pair ab.ne]⟩
theorem _z132 {x y u v:V} {S:Finset V} (c:DoubleCore G x u v S)
    (out:y ∉ insert x (insert u (insert v S))) :
    ∃ (a b:V) (T:Finset V),DoubleCore G x a b T ∧ y ∉ insert x (insert a (insert b T)) ∧
      S.card≤ T.card ∧ ∀ (i j:V) (U:Finset V),DoubleCore G x i j U →
        y ∉ insert x (insert i (insert j U)) → U.card≤ T.card:=by
  classical
  let P:=fun n=>∃ (a b:V) (T:Finset V),DoubleCore G x a b T ∧
    y ∉ insert x (insert a (insert b T)) ∧ T.card=n
  obtain ⟨a,b,T,h,hout,eq⟩:=Nat.findGreatest_spec (P:=P) (card_le_univ S) ⟨u,v,S,c,out,rfl⟩
  have hm {i} (hi:i≤ Fintype.card V) (pi:P i):i≤ T.card :=
    eq ▸ Nat.le_findGreatest hi pi
  exact ⟨a,b,T,h,hout,hm (card_le_univ S) ⟨u,v,S,c,out,rfl⟩,
    fun i j U hU hy=>hm (card_le_univ U) ⟨i,j,U,hU,hy,rfl⟩⟩
omit [Fintype V] in
theorem _z246 {r w:V} {T:Finset V} (c:CliqueCore G r T)
    (rw:G.Adj r w) (wt:∀ a ∈ T,G.Adj w a):CliqueCore G r (insert w T):=by
  refine ⟨by simp[rw.ne,c.fresh],?_,?_⟩
  · intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|hat
    · exact wt b ((mem_insert.mp hb).resolve_left ne.symm)
    rcases mem_insert.mp hb with rfl|hb
    · exact (wt a hat).symm
    exact c.clique hat hb ne
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact rw
    exact c.edges a ha
theorem _z95 [DecidableRel G.Adj] {x y u v w:V} {T:Finset V}
    (c:DoubleCore G x u v T) (size:2≤ T.card)
    (hy:y ∉ insert x (insert u (insert v T))) (hw:w ∉ insert x (insert u (insert v T)))
    (wy:w ≠ y) (none:_z245 G x y)
    (maxl:∀ U,DoubleCore G x u v U → y ∉ insert x (insert u (insert v U)) → U.card≤ T.card) :
    let A:=G.neighborFinset w ∩ insert x (insert u (insert v T))
    A.card≤ T.card+1 ∧ (A.card=T.card+1 → ∃ t ∈ T,G.Adj w t):=by
  classical
  let N:=G.neighborFinset w
  let A:=G.neighborFinset w ∩ insert x (insert u (insert v T))
  change A.card≤ T.card+1 ∧ (A.card=T.card+1 → _)
  simp only[mem_insert,not_or]at hy hw
  have memN (a:V):a ∈ N ↔ G.Adj w a:=G.mem_neighborFinset w a
  by_cases xw:G.Adj x w
  · have wu:=_z254 none hy.1 wy.symm hy.2.1 xw c.xu
    have wv:=_z254 none hy.1 wy.symm hy.2.2.1 xw c.xv
    have sub:A ⊆ insert x (N ∩ T):=by
      intro a ha
      obtain ⟨hn,h⟩:=mem_inter.mp ha
      rcases mem_insert.mp h with rfl|h
      · exact mem_insert_self ..
      rcases mem_insert.mp h with rfl|h
      · exact (wu ((memN _).mp hn)).elim
      rcases mem_insert.mp h with rfl|h
      · exact (wv ((memN _).mp hn)).elim
      exact mem_insert_of_mem (mem_inter.mpr ⟨hn,h⟩)
    have bound:=(card_le_card sub).trans (card_insert_le ..)
    have sz:=card_le_card (inter_subset_right (s₁:=N) (s₂:=T))
    refine ⟨by omega,fun eq=>?_⟩
    obtain ⟨a,h⟩:=card_pos.mp (by omega:0 < (N ∩ T).card)
    exact ⟨a,(mem_inter.mp h).2,(memN _).mp (mem_inter.mp h).1⟩
  · let K:=insert u (insert v T)
    have sub:A ⊆ K:=by
      intro a ha
      have h:=mem_inter.mp ha
      rcases mem_insert.mp h.2 with rfl|hin
      · exact (xw ((memN _).mp h.1).symm).elim
      exact hin
    have ksz:K.card=T.card+2:=by
      simp[K,c.uv,c.left.fresh,c.right.fresh,Nat.add_assoc]
    have strict:A ≠ K:=by
      intro eq
      have seen (a:V) (h:a ∈ K):G.Adj w a :=
        (memN _).mp (mem_inter.mp (show a ∈ A by rwa[eq])).1
      have allT (a:V) (ha:a ∈ T):=seen a (mem_insert_of_mem (mem_insert_of_mem ha))
      have bigger:DoubleCore G x u v (insert w T) :=
        ⟨c.xu,c.xv,c.uv,by simp[Ne.symm hw.1,c.fresh],
          _z246 c.left (seen u (mem_insert_self ..)).symm allT,
          _z246 c.right (seen v (mem_insert_of_mem (mem_insert_self ..))).symm allT⟩
      have bad:=maxl _ bigger (by simp[hy.1,hy.2.1,hy.2.2.1,hy.2.2.2,wy.symm])
      rw[card_insert_of_notMem hw.2.2.2]at bad
      omega
    have bound:=card_lt_card (ssubset_of_subset_of_ne sub strict)
    refine ⟨by omega,fun eq=>?_⟩
    by_contra! miss
    have arms:A ⊆ {u,v}:=by
      intro a ha
      rcases mem_insert.mp (sub ha) with rfl|h
      · simp
      rcases mem_insert.mp h with rfl|h
      · simp
      exact (miss a h ((memN _).mp (mem_inter.mp ha).1)).elim
    have small:=card_le_card arms
    rw[card_pair c.uv]at small
    omega
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset
variable {V:Type} [DecidableEq V] [Fintype V] {G:SimpleGraph V}
structure EligibleBiclique (G:SimpleGraph V) (x y:V) (S T:Finset V):Prop
    extends BicliqueCore G x S T where
  outside:y ∉ insert x (S ∪ T)
  two:2≤ T.card
  room:S.card < T.card
structure OptimalBiclique (G:SimpleGraph V) (x y:V) (S T:Finset V):Prop
    extends EligibleBiclique G x y S T where
  maxS:∀ U W,EligibleBiclique G x y U W → U.card≤ S.card
  maxT:∀ U W,EligibleBiclique G x y U W → U.card=S.card → W.card≤ T.card
theorem _z173 {x y:V} {A B:Finset V} (seed:EligibleBiclique G x y A B) :
    ∃ S T,OptimalBiclique G x y S T:=by
  classical
  let P:=fun n=>∃ U W,EligibleBiclique G x y U W ∧ U.card=n
  let l:=Nat.findGreatest P (Fintype.card V)
  obtain ⟨U,W,hU,hu⟩:=Nat.findGreatest_spec (P:=P) (card_le_univ A) ⟨A,B,seed,rfl⟩
  let Q:=fun n=>∃ U W,EligibleBiclique G x y U W ∧ U.card=l ∧ W.card=n
  obtain ⟨S,T,h,hs,ht⟩:=Nat.findGreatest_spec (P:=Q) (card_le_univ W) ⟨U,W,hU,hu,rfl⟩
  refine ⟨S,T,h,?_,?_⟩
  · intro I J hI
    rw[hs]
    exact Nat.le_findGreatest (P:=P) (card_le_univ I) ⟨I,J,hI,rfl⟩
  · intro I J hI eq
    rw[ht]
    exact Nat.le_findGreatest (P:=Q) (card_le_univ J) ⟨I,J,hI,eq.trans hs,rfl⟩
theorem OptimalBiclique.right_neighbors [DecidableRel G.Adj] {x y w:V} {S T:Finset V}
    (h:OptimalBiclique G x y S T) (out:w ∉ insert x (S ∪ T)) (wy:w ≠ y) :
    (G.neighborFinset w ∩ T).card≤ S.card+1:=by
  let R:=G.neighborFinset w ∩ T
  by_contra! bad
  have hbad:S.card+1 < R.card:=bad
  simp only[mem_insert,mem_union,not_or]at out
  have hy:=h.outside
  simp only[mem_insert,mem_union,not_or]at hy
  have sub:R ⊆ T:=inter_subset_right
  have hR:EligibleBiclique G x y (insert w S) R:=by
    refine ⟨⟨by simp[Ne.symm out.1,h.freshS],fun hx=>h.freshT (sub hx),?_,?_⟩,
      ?_,by omega,by rwa[card_insert_of_notMem out.2.1]⟩
    · apply Finset.disjoint_left.mpr
      intro a ha hb
      rcases mem_insert.mp ha with rfl|hs
      · exact out.2.2 (sub hb)
      exact Finset.disjoint_left.mp h.disjoint hs (sub hb)
    · intro a ha b hb
      rcases mem_insert.mp ha with rfl|ha
      · exact h.edges _ (mem_insert_self ..) _ (sub hb)
      rcases mem_insert.mp ha with rfl|ha
      · exact (G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1
      exact h.edges _ (mem_insert_of_mem ha) _ (sub hb)
    · simp[hy.1,hy.2.1,wy.symm,show y ∉ R from fun a=>hy.2.2 (sub a)]
  have contra:=h.maxS _ _ hR
  rw[card_insert_of_notMem out.2.1]at contra
  omega
theorem OptimalBiclique.misses_left [DecidableRel G.Adj] {x y w:V} {S T:Finset V}
    (h:OptimalBiclique G x y S T) (out:w ∉ insert x (S ∪ T)) (wy:w ≠ y) :
    ¬ insert x S ⊆ G.neighborFinset w:=by
  intro all
  simp only[mem_insert,mem_union,not_or]at out
  have hy:=h.outside
  simp only[mem_insert,mem_union,not_or]at hy
  have hT:EligibleBiclique G x y S (insert w T):=by
    refine ⟨⟨h.freshS,by simp[Ne.symm out.1,h.freshT],?_,?_⟩,
      by simp[hy.1,hy.2.1,hy.2.2,wy.symm],h.two.trans (card_le_card (subset_insert ..)),
      h.room.trans_le (card_le_card (subset_insert ..))⟩
    · apply Finset.disjoint_left.mpr
      intro a ha hb
      rcases mem_insert.mp hb with rfl|hb
      · exact out.2.1 ha
      exact Finset.disjoint_left.mp h.disjoint ha hb
    · intro a ha b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact ((G.mem_neighborFinset _ _).mp (all ha)).symm
      exact h.edges a ha b hb
  have contra:=h.maxT _ _ hT rfl
  rw[card_insert_of_notMem out.2.2]at contra
  omega
theorem _z69 [DecidableRel G.Adj] {x y w:V} {S T:Finset V}
    (c:BicliqueCore G x S T) (hy:y ∉ insert x (S ∪ T)) (out:w ∉ insert x (S ∪ T))
    (wy:w ≠ y) (no1:_z245 G x y) (no2:_z241 G x y)
    (rightBound:(G.neighborFinset w ∩ T).card≤ S.card+1)
    (miss:¬ insert x S ⊆ G.neighborFinset w) :
    let A:=G.neighborFinset w ∩ insert x (S ∪ T)
    A.card≤ S.card+1 ∧ (A.card=S.card+1 → ∃ t ∈ T,G.Adj w t):=by
  let N:=G.neighborFinset w
  let L:=insert x S
  let A:=G.neighborFinset w ∩ insert x (S ∪ T)
  let R:=N ∩ T
  change A.card≤ S.card+1 ∧ (A.card=S.card+1 → _)
  change R.card≤ S.card+1 at rightBound
  have hsub:A ⊆ (N ∩ L) ∪ R:=by
    intro a ha
    obtain ⟨hn,h⟩:=mem_inter.mp ha
    rcases mem_insert.mp h with rfl|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hn,mem_insert_self ..⟩)
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hn,mem_insert_of_mem h⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hn,h⟩)
  have bound:=(card_le_card hsub).trans (card_union_le ..)
  have left:(N ∩ L).card≤ S.card:=by
    have strict:N ∩ L ≠ L:=by
      intro eq
      exact miss (fun a ha=>(mem_inter.mp (show a ∈ N ∩ L by rwa[eq])).1)
    have sl:=card_lt_card (ssubset_of_subset_of_ne inter_subset_right strict)
    have sz:L.card=S.card+1:=card_insert_of_notMem c.freshS
    omega
  have witness (pos:0 < R.card):∃ t ∈ T,G.Adj w t:=by
    obtain ⟨a,ha⟩:=card_pos.mp pos
    exact ⟨a,(mem_inter.mp ha).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1⟩
  refine ⟨?_,fun eq=>witness (by omega)⟩
  by_cases small:R.card≤ 1
  · omega
  obtain ⟨a,ha,b,hb,ab⟩:=one_lt_card.mp (by omega:1 < R.card)
  have ea:=(G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
  have eb:=(G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1
  have at':=(mem_inter.mp ha).2
  have bt:=(mem_inter.mp hb).2
  simp only[mem_insert,mem_union,not_or]at hy out
  have ya:y ≠ a:=fun e=>hy.2.2 (e ▸ at')
  have yb:y ≠ b:=fun e=>hy.2.2 (e ▸ bt)
  have empty:N ∩ L = ∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hn,hl⟩:=mem_inter.mp hs
    have ws:=(G.mem_neighborFinset _ _).mp hn
    rcases mem_insert.mp hl with rfl|hs
    · exact _z254 no1 hy.1 wy.symm ya ws.symm (c.edges _ (mem_insert_self ..) _ at') ea
    have right (t:V) (ht:t ∈ T) (wt:G.Adj w t):CliqueCore G t {w,s} :=
      _z266 wt.symm (c.edges _ (mem_insert_of_mem hs) t ht).symm ws
    have xs:x ≠ s:=fun e=>c.freshS (e ▸ hs)
    have double:DoubleCore G x a b {w,s} :=
      ⟨c.edges _ (mem_insert_self ..) _ at',c.edges _ (mem_insert_self ..) _ bt,ab,
        by simp[Ne.symm out.1,xs],right a at' ea,right b bt eb⟩
    exact no2 ⟨a,b,{w,s},double,by simp[hy.1,ya,yb,wy.symm,show y ≠ s from fun e=>hy.2.1 (e ▸ hs)],
      by rw[card_pair ws.ne]⟩
  rw[empty,card_empty,zero_add]at bound
  omega
theorem OptimalBiclique.exterior_bound [DecidableRel G.Adj] {x y w:V} {S T:Finset V}
    (c:OptimalBiclique G x y S T) (out:w ∉ insert x (S ∪ T))
    (wy:w ≠ y) (no1:_z245 G x y) (no2:_z241 G x y) :
    let A:=G.neighborFinset w ∩ insert x (S ∪ T)
    A.card≤ S.card+1 ∧ (A.card=S.card+1 → ∃ t ∈ T,G.Adj w t) :=
  _z69 c.toBicliqueCore c.outside out wy no1 no2
    (c.right_neighbors out wy) (c.misses_left out wy)
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
theorem _z285 [DecidableRel G.Adj] {x y:V} (hxy:x ≠ y) (nonadj:¬ G.Adj x y)
    (deg:2≤ G.degree x) :
    (∃ T,CliqueCore G x T ∧ T.card=2 ∧ y ∉ insert x T) ∨
    (∃ T,BicliqueCore G x ∅ T ∧ T.card=2 ∧ y ∉ insert x T):=by
  have sz:1 < (G.neighborFinset x).card:=by rw[card_neighborFinset_eq_degree]; omega
  obtain ⟨a,ha,b,hb,ab⟩:=one_lt_card.mp sz
  have xa:=(G.mem_neighborFinset _ _).mp ha
  have xb:=(G.mem_neighborFinset _ _).mp hb
  let T:Finset V:={a,b}
  have allT (t:V) (ht:t ∈ T):G.Adj x t:=by
    rcases (show t=a ∨ t=b by simpa[T] using ht) with rfl|rfl <;> assumption
  have fresh:x ∉ T:=fun h=>(allT x h).ne rfl
  have yout:y ∉ insert x T:=by
    intro h
    exact nonadj (allT _ ((mem_insert.mp h).resolve_left hxy.symm))
  by_cases e:G.Adj a b
  · refine Or.inl ⟨T,⟨fresh,?_,allT⟩,card_pair ab,yout⟩
    intro u hu v hv ne
    simp only[T,mem_coe,mem_insert,mem_singleton]at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | exact e | exact e.symm | contradiction
  · refine Or.inr ⟨T,⟨by simp,fresh,by simp,?_⟩,card_pair ab,yout⟩
    intro u hu v hv
    obtain rfl:u=x:=by simpa using hu
    exact allT v hv
theorem _z136 {x y:V} {S:Finset V} (seed:CliqueCore G x S)
    (out:y ∉ insert x S) :
    ∃ T,CliqueCore G x T ∧ y ∉ insert x T ∧ S.card≤ T.card ∧
      ∀ U,CliqueCore G x U → y ∉ insert x U → U.card≤ T.card:=by
  classical
  let P:=fun n=>∃ U:Finset V,U.card=n ∧ CliqueCore G x U ∧ y ∉ insert x U
  have spec:P (Nat.findGreatest P (Fintype.card V)) :=
    Nat.findGreatest_spec (card_le_univ S) ⟨S,rfl,seed,out⟩
  obtain ⟨T,eq,c,hy⟩:=spec
  have maxl (U:Finset V) (cc:CliqueCore G x U) (h:y ∉ insert x U):U.card≤ T.card :=
    eq ▸ Nat.le_findGreatest (P:=P) (card_le_univ U) ⟨U,rfl,cc,h⟩
  exact ⟨T,c,hy,maxl S seed out,maxl⟩
theorem _z100 [DecidableRel G.Adj] {x y w:V} {T:Finset V}
    (c:CliqueCore G x T) (hy:y ∉ insert x T) (hw:w ∉ insert x T) (wy:w ≠ y)
    (maxl:∀ U,CliqueCore G x U → y ∉ insert x U → U.card≤ T.card) :
    ((G.neighborFinset w) ∩ insert x T).card≤ T.card:=by
  classical
  let K:=insert x T
  have sz:K.card=T.card+1:=card_insert_of_notMem c.fresh
  by_contra! many
  change T.card < (G.neighborFinset w ∩ K).card at many
  have eq:G.neighborFinset w ∩ K=K:=eq_of_subset_of_card_le inter_subset_right (by omega)
  have adj (u:V) (hu:u ∈ K):G.Adj w u :=
    (G.mem_neighborFinset _ _).mp (mem_inter.mp (show u ∈ G.neighborFinset w ∩ K by rwa[eq])).1
  have wt:w ∉ T:=fun h=>hw (mem_insert_of_mem h)
  have large:CliqueCore G x (insert w T):=by
    refine ⟨by simp[c.fresh,(adj x (mem_insert_self ..)).ne.symm],?_,?_⟩
    · intro a ha b hb ne
      rcases mem_insert.mp ha with rfl|hat
      · exact adj b (mem_insert_of_mem ((mem_insert.mp hb).resolve_left ne.symm))
      rcases mem_insert.mp hb with rfl|hb
      · exact (adj a (mem_insert_of_mem hat)).symm
      exact c.clique hat hb ne
    · intro a ha
      rcases mem_insert.mp ha with rfl|hat
      · exact (adj x (mem_insert_self ..)).symm
      · exact c.edges a hat
  have h:=maxl _ large (by simpa[insert_comm x w,wy.symm] using hy)
  rw[card_insert_of_notMem wt]at h
  omega
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
noncomputable def _z287 (G:SimpleGraph V) (x y:V):ℕ:=by
  classical
  exact if _z245 G x y then if _z241 G x y then 3 else 2 else 1
def _z211 (G:SimpleGraph V) [DecidableRel G.Adj] (x y z:V):Prop :=
  _z287 G x y≤ _z287 G y x ∧
    (_z287 G x y = _z287 G y x → G.degree x≤ G.degree y) ∧
    (_z287 G x y = _z287 G y x → G.degree x=G.degree y → G.dist x z≤ G.dist y z)
theorem _z101 [DecidableRel G.Adj] (x y z:V) :
    _z211 G x y z ∨ _z211 G y x z:=by
  unfold _z211
  omega
theorem _z203 [DecidableRel G.Adj] {x y:V} (xy:x ≠ y) (miss:¬ G.Adj x y)
    (dx:2≤ G.degree x) :
    (_z287 G x y=1 ∧ ∃ T,CliqueCore G x T ∧ y ∉ insert x T ∧ 2≤ T.card ∧
      ∀ U,CliqueCore G x U → y ∉ insert x U → U.card≤ T.card) ∨
    (_z287 G x y=2 ∧ _z245 G x y ∧ ∃ u v T,DoubleCore G x u v T ∧
      y ∉ insert x (insert u (insert v T)) ∧ 2≤ T.card ∧ ∀ a b U,DoubleCore G x a b U →
        y ∉ insert x (insert a (insert b U)) → U.card≤ T.card) ∨
    (_z287 G x y=3 ∧ _z245 G x y ∧ _z241 G x y ∧ ∃ S T,OptimalBiclique G x y S T):=by
  classical
  by_cases h1:_z245 G x y
  · by_cases h2:_z241 G x y
    · right; right
      refine ⟨by simp[_z287,h1,h2],h1,h2,?_⟩
      obtain ⟨T,c,sz,hy⟩|⟨T,c,sz,hy⟩:=_z285 xy miss dx
      · exact (h1 ⟨T,c,hy,sz.ge⟩).elim
      exact _z173 (show EligibleBiclique G x y ∅ T from
        ⟨c,by simpa only [empty_union] using hy,sz.ge,by simp[sz]⟩)
    right; left
    unfold _z241 at h2
    obtain ⟨u,v,S,c,hy,sz⟩:=not_not.mp h2
    obtain ⟨a,b,T,cc,out,le,maxl⟩:=_z132 c hy
    exact ⟨by simp[_z287,h1,show ¬ _z241 G x y from h2],h1,a,b,T,cc,out,sz.trans le,maxl⟩
  left
  have h:=h1
  unfold _z245 at h
  obtain ⟨S,c,hy,sz⟩:=not_not.mp h
  obtain ⟨T,cc,out,le,maxl⟩:=_z136 c hy
  exact ⟨by simp[_z287,h1],T,cc,out,sz.trans le,maxl⟩
theorem _z54 [DecidableRel G.Adj] {x w:V} {T:Finset V} (ht:2≤ T.card)
    (eq:(G.neighborFinset w ∩ insert x T).card=T.card):∃ t ∈ T,G.Adj w t:=by
  by_contra! no
  have sub:G.neighborFinset w ∩ insert x T ⊆ {x}:=by
    intro a ha
    obtain ⟨hn,hin⟩:=mem_inter.mp ha
    exact mem_singleton.mpr ((mem_insert.mp hin).resolve_right
      (fun h=>no a h ((G.mem_neighborFinset _ _).mp hn)))
  have le:=card_le_card sub
  rw[card_singleton,eq]at le
  omega
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
theorem _z81 [DecidableRel G.Adj] {K:Finset V} {y:V}
    (v:(_z302 G Kᶜ y:Set V)) :
    (G.induce (_z302 G Kᶜ y:Set V)).degree v + (G.neighborFinset v.val ∩ K).card =
      G.degree v.val:=by
  classical
  let C:=_z302 G Kᶜ y
  have eq:G.neighborFinset v.val ∩ C=G.neighborFinset v.val \ K:=by
    ext b
    constructor
    · intro h
      obtain ⟨hn,hc⟩:=mem_inter.mp h
      exact mem_sdiff.mpr ⟨hn,mem_compl.mp (_z221 hc)⟩
    · intro h
      obtain ⟨hn,hk⟩:=mem_sdiff.mp h
      refine mem_inter.mpr ⟨hn,?_⟩
      by_contra outside
      exact _z148 v.property (mem_compl.mpr hk) outside ((G.mem_neighborFinset _ _).mp hn)
  have degree:(G.induce (C:Set V)).degree v=(G.neighborFinset v.val ∩ C).card:=by
    have m:=congrArg Finset.card (G.map_neighborFinset_induce (s:=(C:Set V)) v)
    simp only[card_map,card_neighborFinset_eq_degree,Finset.toFinset_coe]at m
    exact (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _)).trans m
  rw[degree,eq,card_sdiff_add_card_inter,card_neighborFinset_eq_degree]
theorem _z23 [DecidableRel G.Adj] {K:Finset V} {y:V}
    (hy:y ∉ K) (one:_z302 G Kᶜ y={y}):G.neighborFinset y ⊆ K:=by
  intro b hb
  by_contra out
  have e:=(G.mem_neighborFinset _ _).mp hb
  have miss:b ∉ _z302 G Kᶜ y:=by simpa only [one,mem_singleton] using e.ne.symm
  exact _z148 (_z186 (mem_compl.mpr hy)) (mem_compl.mpr out) miss e
theorem _z141 {K K' : Finset V} {y t b v:V} (sub:K' ⊆ K)
    (hy:y ∉ K) (ht:t ∉ K') (yt:G.Adj y t) (tb:G.Adj t b)
    (hv:v ∈ _z302 G Kᶜ b):t ∈ _z302 G K'ᶜ y ∧ v ∈ _z302 G K'ᶜ y:=by
  obtain ⟨vk,p,seen⟩:=_z195.mp hv
  have lift {a:V} (ha:a ∈ Kᶜ):a ∈ K'ᶜ :=
    mem_compl.mpr (fun h=>mem_compl.mp ha (sub h))
  have yout:=lift (mem_compl.mpr hy)
  have tout:=mem_compl.mpr ht
  refine ⟨_z195.mpr ⟨tout,yt.toWalk,?_⟩,
    _z195.mpr ⟨lift vk,(p.cons tb).cons yt,?_⟩⟩
  · intro a ha
    rcases (show a=y ∨ a=t by simpa[Adj.toWalk] using ha) with rfl|rfl <;> assumption
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact yout
    rcases List.mem_cons.mp ha with rfl|ha
    · exact tout
    exact lift (seen a ha)
theorem _z67 {K K' : Finset V} {y z t b v:V} (sub:K' ⊆ K)
    (hy:y ∉ K) (ht:t ∉ K') (old:t ∈ K) (yt:G.Adj y t) (yz:¬ G.Adj y z)
    (tb:G.Adj t b) (hv:v ∈ _z302 G Kᶜ b) (vy:v ≠ y) (vz:v ≠ z) :
    2≤ (_z302 G K'ᶜ y \ {y,z}).card:=by
  obtain ⟨tc,vc⟩:=_z141 sub hy ht yt tb hv
  have tv:t ≠ v:=fun e=>(mem_compl.mp (_z221 hv)) (e ▸ old)
  have tz:t ≠ z:=fun e=>yz (e ▸ yt)
  rw[← card_pair tv]
  apply card_le_card
  intro a ha
  rcases (show a=t ∨ a=v by simpa using ha) with rfl|rfl
  · exact mem_sdiff.mpr ⟨tc,by simp[yt.ne.symm,tz]⟩
  · exact mem_sdiff.mpr ⟨vc,by simp[vy,vz]⟩
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanPolygons DeanProgressions
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z109 {k:ℕ} {x y z:V} {T:Finset V} (c:CliqueCore G x T)
    (hy:y ∉ insert x T) (small:T.card < k-1) (yz:¬ G.Adj y z)
    (maxl:∀ U,CliqueCore G x U → y ∉ insert x U → U.card≤ T.card)
    (high:∀ v,v ≠ x → v ≠ y → v ≠ z → k≤ G.degree v)
    (nontrivial:_z302 G (insert x T)ᶜ y ≠ {y}) :
    3≤ (_z302 G (insert x T)ᶜ y).card:=by
  classical
  let K:=insert x T
  let B:=_z302 G Kᶜ y
  have yB:y ∈ B:=_z186 (mem_compl.mpr hy)
  obtain ⟨v,hv,vy⟩:∃ v ∈ B,v ≠ y:=by
    by_contra! all
    exact nontrivial (Subset.antisymm (fun a ha=>mem_singleton.mpr (all a ha)) (singleton_subset_iff.mpr yB))
  by_contra! few
  change B.card < 3 at few
  have full:B={y,v}:=(eq_of_subset_of_card_le (insert_subset yB (singleton_subset_iff.mpr hv))
    (by rw[card_pair vy.symm]; exact (by omega:B.card≤ 2))).symm
  have conn:=_z77 (G:=G) (mem_compl.mpr hy)
  have edge:G.Adj y v:=by
    obtain ⟨p⟩:=conn ⟨y,yB⟩ ⟨v,hv⟩
    obtain ⟨w,e,_⟩:=(p.exists_eq_cons_of_ne (fun h=>vy (congrArg Subtype.val h).symm))
    have slots:=w.property
    change w.val ∈ B at slots
    rw[full,mem_insert,mem_singleton]at slots
    have ev:G.Adj y w.val:=e
    exact (slots.resolve_left ev.ne.symm) ▸ ev
  have vK:v ∉ K:=mem_compl.mp (_z221 hv)
  have cap:=_z100 c hy vK vy maxl
  have hd:=high v (fun e=>vK (mem_insert.mpr (Or.inl e))) vy (fun eq=>yz (eq ▸ edge))
  let V' : (B:Set V) := ⟨v,hv⟩
  have total:=_z81 V'
  have le:=(G.induce (B:Set V)).degree_lt_card_verts V'
  have bs:Fintype.card (B:Set V)=B.card:=Fintype.card_coe B
  change (G.induce (B:Set V)).degree V' + (G.neighborFinset v ∩ K).card=G.degree v at total
  change (G.neighborFinset v ∩ K).card≤ T.card at cap
  omega
end DeanRootCores
namespace DeanRootCores
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
omit [Fintype V] [DecidableEq V] in
theorem _z85 {K T:Finset V} {x y z b u v:V} {n a e:ℕ}
    (tk:T ⊆ K) (hu:u ∈ T) (hv:v ∈ T) (ub:G.Adj u b) (vz:G.Adj v z) (zb:G.Adj z b)
    (zK:z ∉ K) (p:G.Walk b y) (simple:p.IsPath) (fresh:z ∉ p.support)
    (out:∀ w ∈ p.support,w ∉ K) (step:e=1 ∨ e=2)
    (heads:∀ t ∈ T,∀ j<n+1,_z303 G (K:Set V) x t (a+e*j)) :
    _z269 (_z294 G x y Set.univ) (n+2):=by
  suffices run:_z269 (_z294 G x y Set.univ) (1+n+1) by
    rwa[show 1+n+1=n+2 by omega]at run
  apply _z117 (s:=1) (t:=n) (a:=p.length+1) (b:=a) (d:=1)
    (Or.inl rfl) step
  intro i hi
  by_cases zero:i=0
  · subst i
    refine ⟨u,(K:Set V),{w | w=u ∨ w∉K},fun w hw h=>h.resolve_right (fun m=>m hw),
      ⟨p.cons ub,simple.cons (fun h=>out u h (tk hu)),by simp only[Walk.length_cons,Nat.mul_zero,Nat.add_zero],?_⟩,
      heads u hu⟩
    intro w hw
    exact (List.mem_cons.mp hw).imp_right (out w)
  · obtain rfl:i=1:=by omega
    let q:=p.cons zb
    have outside (w:V) (h:w ∈ q.support):w ∉ K :=
      (List.mem_cons.mp h).elim (fun eq=>eq ▸ zK) (out w)
    refine ⟨v,(K:Set V),{w | w=v ∨ w∉K},fun w hw h=>h.resolve_right (fun m=>m hw),
      ⟨q.cons vz,(simple.cons fresh).cons (fun h=>outside v h (tk hv)),?_,?_⟩,heads v hv⟩
    · rfl
    · intro w hw
      exact (List.mem_cons.mp hw).imp_right (outside w)
theorem _z20 [DecidableRel G.Adj] {k:ℕ} {x y z:V} {T:Finset V}
    (hk:4≤ k) (c:CliqueCore G x T) (hy:y ∉ insert x T)
    (ts:2≤ T.card) (small:T.card < k-1) (xz:¬ G.Adj x z) (yz:¬ G.Adj y z) (zy:z ≠ y)
    (maxl:∀ U,CliqueCore G x U → y ∉ insert x U → U.card≤ T.card)
    (high:∀ v,v ≠ x → v ≠ y → v ≠ z → k≤ G.degree v) (dz:2≤ G.degree z)
    (hz:z ∈ _z302 G (insert x T)ᶜ y)
    (leaf:(G.induce (_z302 G (insert x T)ᶜ y:Set V)).degree ⟨z,hz⟩=1)
    (regular:∀ v:(_z302 G (insert x T)ᶜ y:Set V),v.val ≠ y → v.val ≠ z →
      (G.induce (_z302 G (insert x T)ᶜ y:Set V)).degree v=2) :
    _z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  let K:=insert x T
  let C:=_z302 G Kᶜ y
  let Y:(C:Set V) := ⟨y,_z186 (mem_compl.mpr hy)⟩
  let Z:(C:Set V) := ⟨z,hz⟩
  have out (v:(C:Set V)):v.val ∉ K:=mem_compl.mp (_z221 v.property)
  have total:=_z81 (G:=G) Z
  change (G.induce (C:Set V)).degree Z + (G.neighborFinset z ∩ K).card=G.degree z at total
  change (G.induce (C:Set V)).degree Z=1 at leaf
  obtain ⟨v,hv⟩:=card_pos.mp (show 0 < (G.neighborFinset z ∩ K).card by omega)
  have vz:=((G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1).symm
  have vT:v ∈ T:=(mem_insert.mp (mem_inter.mp hv).2).resolve_left (fun eq=>xz (eq ▸ vz))
  let con:=_z77 (G:=G) (mem_compl.mpr hy)
  obtain ⟨p⟩:=con Z Y
  let path:=p.toPath
  obtain ⟨b,zb,q,eq⟩:=path.val.exists_eq_cons_of_ne (fun eq=>zy (congrArg Subtype.val eq))
  have sp:=path.property
  rw[eq]at sp
  have bs:=(Walk.cons_isPath_iff ..).mp sp
  have e:G.Adj z b.val:=zb
  have by' : b.val ≠ y:=fun eq=>yz (eq ▸ e.symm)
  have bk:=out b
  have db:=high b.val (fun eq=>bk (mem_insert.mpr (Or.inl eq))) by' e.ne.symm
  have base:=regular b by' e.ne.symm
  have split:=_z81 (G:=G) b
  change (G.induce (C:Set V)).degree b + (G.neighborFinset b.val ∩ K).card=G.degree b.val at split
  have cap:=_z100 c hy bk by' maxl
  change (G.neighborFinset b.val ∩ K).card≤ T.card at cap
  change (G.induce (C:Set V)).degree b=2 at base
  have exactCard:(G.neighborFinset b.val ∩ K).card=T.card:=by omega
  have lower:k≤ 2+T.card:=by
    rw[← base,← exactCard,split]
    exact db
  obtain ⟨u,hu,edge⟩:=_z54 ts exactCard
  let f:G.induce (C:Set V) ↪g G:=Embedding.induce _
  have members {w:V} (h:w ∈ (q.map f.toHom).support):∃ a ∈ q.support,f a=w :=
    List.mem_map.mp (show w ∈ q.support.map f.toHom from (Walk.support_map f.toHom q) ▸ h)
  have paths:=_z85 (K:=K) (n:=T.card-1) (a:=1) (e:=1)
    (subset_insert x T) hu vT edge.symm vz e (out Z) (q.map f.toHom) (bs.1.map f.injective)
    (by intro h; obtain ⟨a,ha,eq⟩:=members h; exact bs.2 ((show a=Z from Subtype.ext eq) ▸ ha))
    (fun w hw=>by obtain ⟨a,_,rfl⟩:=members hw; exact out a)
    (Or.inl rfl) (fun t ht j hj=>by
      simpa only [Nat.one_mul,Nat.add_comm 1] using c.paths ht (i:=j) (by omega))
  have count:T.card-1+2=k-1:=by omega
  rw[← count]
  exact paths
theorem _z12 [DecidableRel G.Adj] {k:ℕ} {x y z:V} {T:Finset V}
    (hk:4≤ k) (c:CliqueCore G x T) (hy:y ∉ insert x T)
    (ts:2≤ T.card) (small:T.card < k-1) (xz:¬ G.Adj x z) (yz:¬ G.Adj y z) (zy:z ≠ y)
    (maxl:∀ U,CliqueCore G x U → y ∉ insert x U → U.card≤ T.card)
    (high:∀ v,v ≠ x → v ≠ y → v ≠ z → k≤ G.degree v) (dz:2≤ G.degree z)
    (nontrivial:_z302 G (insert x T)ᶜ y ≠ {y}) (missing:¬ _z269 (_z294 G x y Set.univ) (k-1)) :
    let C:=_z302 G (insert x T)ᶜ y
    ∃ M:Finset (C:Set V),(∀ v,v ∈ M ↔ v.val=y ∨ v.val=z) ∧ _z172 (G.induce (C:Set V)) M:=by
  classical
  let C:=_z302 G (insert x T)ᶜ y
  let H:=G.induce (C:Set V)
  let Y:(C:Set V) := ⟨y,_z186 (mem_compl.mpr hy)⟩
  have sz:2≤ Fintype.card (C:Set V):=by
    change 2≤ Fintype.card C
    rw[Fintype.card_coe]
    exact (by have:=_z109 c hy small yz maxl high nontrivial; dsimp[C]; omega)
  have con:H.Connected:=_z77 (mem_compl.mpr hy)
  by_cases hz:z ∈ C
  · let Z:(C:Set V) := ⟨z,hz⟩
    have ne:Y ≠ Z:=fun h=>zy (congrArg Subtype.val h).symm
    let M:Finset (C:Set V):={Y,Z}
    have mem (v:(C:Set V)):v ∈ M ↔ v.val=y ∨ v.val=z:=by
      simp only[M,mem_insert,mem_singleton]
      exact or_congr (show v=Y ↔ v.val=y from Subtype.ext_iff) (show v=Z ↔ v.val=z from Subtype.ext_iff)
    refine ⟨M,mem,?_⟩
    rcases _z53 (G:=H) M (card_pair ne).le sz con with ok|⟨_,leaf,regular⟩
    · exact ok
    exact (missing (_z20 hk c hy ts small xz yz zy maxl high dz hz
      (leaf Z (mem Z |>.mpr (Or.inr rfl))) (fun v vy vz=>regular v (fun h=>((mem v).mp h).elim vy vz)))).elim
  · refine ⟨{Y},?_,_z190 (G:=H) {Y} (by simp) sz con (Or.inl (by simp))⟩
    intro v
    have nz:v.val ≠ z:=fun eq=>hz (eq ▸ v.property)
    simp only[mem_singleton,nz,or_false]
    exact Subtype.ext_iff
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z84 {k:ℕ} {x y z:V} {T:Finset V}
    (hk:4≤ k) (c:CliqueCore G x T) (hy:y ∉ insert x T)
    (ts:2≤ T.card) (small:T.card < k-1) (xz:¬ G.Adj x z) (yz:¬ G.Adj y z) (zy:z ≠ y)
    (maxl:∀ U,CliqueCore G x U → y ∉ insert x U → U.card≤ T.card)
    (high:∀ v,v ≠ x → v ≠ y → v ≠ z → k≤ G.degree v) (dz:2≤ G.degree z)
    (nontrivial:_z302 G (insert x T)ᶜ y ≠ {y}) (two:IsTwoConn G) (ih:_z220 V k) :
    _z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  by_contra missing
  let K:=insert x T
  let C:=_z302 G Kᶜ y
  obtain ⟨M,mem,good⟩:=_z12 hk c hy ts small xz yz zy maxl high dz nontrivial missing
  obtain ⟨E⟩:=_z47 M mem good
  change ExteriorBlock G C y z at E
  have yc:y ∈ C:=_z186 (mem_compl.mpr hy)
  have xk:x ∈ K:=mem_insert_self ..
  have dis:Disjoint C K:=Finset.disjoint_left.mpr (fun _ h=>mem_compl.mp (_z221 h))
  have con:(G.induce (C:Set V)).Connected:=_z77 (mem_compl.mpr hy)
  have border (u:V) (uc:u ∈ C) (v:V) (vc:v ∉ C) (e:G.Adj u v):v ∈ K:=by
    by_contra no
    exact _z148 uc (mem_compl.mpr no) vc e
  have cap (v:V) (vb:v ∈ E.B) (free:v ∉ E.P):(G.neighborFinset v ∩ K).card≤ T.card :=
    _z100 c hy (Finset.disjoint_left.mp dis (E.sub vb))
      (fun eq=>free (E.mark _ vb (Or.inl eq))) maxl
  have sz:3≤ E.B.card:=by have:=E.order_bound xk dis border cap high; omega
  obtain ⟨t,ht⟩:=card_pos.mp (show 0 < T.card by omega)
  have nb (u:V) (uk:u ∈ K):u ∉ E.B:=fun b=>Finset.disjoint_left.mp dis (E.sub b) uk
  have smaller:E.B.card+1 < Fintype.card V:=by
    have lim:=card_le_univ (insert x (insert t E.B))
    rw[card_insert_of_notMem (by simp[(c.edges t ht).ne,nb _ xk]),
      card_insert_of_notMem (nb _ (mem_insert_of_mem ht))]at lim
    omega
  apply missing
  by_cases touch:∃ u ∈ E.B,u ≠ E.f y ∧ ∃ t ∈ T,G.Adj t u
  · apply E.attach (l:=T.card-1) (a:=1) (e:=1) yc xk dis con border sz smaller (by omega)
      (subset_insert x T) touch _ (Or.inl rfl) _ high ih
    · intro v vb free
      rw[show T.card-1+1=T.card by omega]
      exact ⟨cap v vb free,fun eq=>by
        obtain ⟨t,ht,vt⟩:=_z54 ts eq
        exact ⟨t,ht,vt.symm⟩⟩
    · intro t ht i hi
      simpa only [Nat.one_mul,Nat.add_comm 1] using c.paths ht (i:=i) (by omega)
  have missT (u:V) (ub:u ∈ E.B) (ne:u ≠ E.f y) (t:V) (ht:t ∈ T):¬ G.Adj t u :=
    fun e=>touch ⟨u,ub,ne,t,ht,e⟩
  by_cases root:∃ u ∈ E.B,u ≠ E.f y ∧ G.Adj x u
  · obtain ⟨u,ub,ne,xu⟩:=root
    apply E.attach (T:={x}) (l:=0) (a:=0) (e:=1) yc xk dis con border sz smaller (by omega)
      (singleton_subset_iff.mpr xk) ⟨u,ub,ne,x,mem_singleton_self _,xu⟩ _ (Or.inl rfl) _ high ih
    · intro v vb free
      have pb:=(E.tail yc con).1
      have sub:G.neighborFinset v ∩ K ⊆ {x}:=by
        intro a ha
        obtain ⟨an,ak⟩:=mem_inter.mp ha
        exact mem_singleton.mpr ((mem_insert.mp ak).resolve_right (fun at'=>missT v vb
          (fun eq=>free (eq ▸ pb)) a at' ((G.mem_neighborFinset _ _).mp an).symm))
      refine ⟨by simpa using card_le_card sub,fun eq=>?_⟩
      obtain ⟨s,hs⟩:=card_pos.mp (show 0 < (G.neighborFinset v ∩ K).card by omega)
      exact ⟨s,sub hs,((G.mem_neighborFinset _ _).mp (mem_inter.mp hs).1).symm⟩
    · intro t ht i hi
      obtain rfl:t=x:=mem_singleton.mp ht
      obtain rfl:i=0:=by omega
      exact ⟨.nil,Walk.IsPath.nil,rfl,by simpa using xk⟩
  apply E.paths_without_attachment (by omega) yc xk dis con border two _ _ high ih
  · intro w wk
    rcases mem_insert.mp wk with rfl|h
    · exact ⟨0,.nil,Walk.IsPath.nil,rfl,by simpa using xk⟩
    exact ⟨_,c.paths h (i:=0) (by omega)⟩
  · intro u ub ne w wk
    rcases mem_insert.mp wk with rfl|wt
    · exact fun xu=>root ⟨u,ub,ne,xu⟩
    exact missT u ub ne w wt
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks
variable {V:Type} [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z102 {C:Finset V} {y z:V} (yc:y ∈ C) (zy:z ≠ y)
    (con:(G.induce (C:Set V)).Connected) (sz:2≤ C.card) :
    Nonempty (ExteriorBlock G C y z) ∨ ∃ hz:z ∈ C,
      (G.induce (C:Set V)).degree ⟨z,hz⟩=1 ∧ (G.induce (C:Set V)).degree ⟨y,yc⟩=1 ∧
      ∀ v:(C:Set V),v.val ≠ y → v.val ≠ z → (G.induce (C:Set V)).degree v=2:=by
  classical
  let H:=G.induce (C:Set V)
  let Y:(C:Set V) := ⟨y,yc⟩
  have size:2≤ Fintype.card (C:Set V):=by simpa using sz
  by_cases hz:z ∈ C
  · let Z:(C:Set V) := ⟨z,hz⟩
    have ne:Y ≠ Z:=fun eq=>zy (congrArg Subtype.val eq).symm
    let M:Finset (C:Set V):={Y,Z}
    have mem (v:(C:Set V)):v ∈ M ↔ v.val=y ∨ v.val=z:=by
      simp only[M,mem_insert,mem_singleton]
      exact or_congr (show v=Y ↔ v.val=y from Subtype.ext_iff) (show v=Z ↔ v.val=z from Subtype.ext_iff)
    rcases _z53 (G:=H) M (card_pair ne).le size con with ok|⟨_,leaf,regular⟩
    · exact Or.inl (_z47 M mem ok)
    exact Or.inr ⟨hz,leaf Z ((mem Z).mpr (Or.inr rfl)),leaf Y ((mem Y).mpr (Or.inl rfl)),
      fun v vy vz=>regular v (fun h=>((mem v).mp h).elim vy vz)⟩
  left
  apply _z47 {Y} _ (_z190 (G:=H) {Y} (by simp) size con (Or.inl (by simp)))
  intro v
  have nz:v.val ≠ z:=fun eq=>hz (eq ▸ v.property)
  simp only[mem_singleton,nz,or_false]
  exact Subtype.ext_iff
end DeanRootCores
namespace DeanSeparations
open SimpleGraph DeanProgressions
def _z162 (k:ℕ):Prop :=
  ∀ {V:Type} [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj]
    (x y:V),x ≠ y → 4≤ Fintype.card V →
    (_z295 H x y).Connected → (∀ r,((_z295 H x y).induce {v | v ≠ r}).Connected) →
    (∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ H.degree u ∨ k≤ H.degree v) →
    _z269 (_z294 H x y Set.univ) (k-1)
end DeanSeparations
namespace DeanSeparations
open SimpleGraph Finset DeanProgressions
variable {V:Type} [Fintype V] [DecidableEq V] {H:SimpleGraph V}
omit [Fintype V] [DecidableEq V] in
theorem _z176 {x y z:V} (p:H.Walk x y) (hp:p.IsPath)
    (hxy:x ≠ y) (hz:H.IsUniversal z) (hf:z ∉ p.support) :
    ∃ q:H.Walk x y,q.IsPath ∧ q.length=p.length+1 ∧
      ∀ w ∈ q.support,w=z ∨ w ∈ p.support:=by
  cases p with
  | nil=>exact (hxy rfl).elim
  | @cons x v y e t =>
    have hs:=(Walk.cons_isPath_iff _ _).mp hp
    have hzx:z ≠ x:=fun he=>hf (by simp[he])
    have hzv:z ≠ v:=fun he=>hf (by simp[he])
    have hzt:z ∉ t.support:=fun h=>hf (by simp[h])
    refine ⟨.cons (hz hzx).symm (.cons (hz hzv) t),
      (hs.1.cons hzt).cons (by simp[hzx.symm,hs.2]),by simp,?_⟩
    intro w hw
    simp only[Walk.support_cons,List.mem_cons]at hw ⊢
    tauto
omit [Fintype V] in
theorem _z163 {x y:V} (hxy:x ≠ y) (p:H.Walk x y) (hp:p.IsPath)
    (s:Finset V) (hs:∀ w ∈ s,H.IsUniversal w ∧ w ∉ p.support) {j:ℕ} (hj:j≤ s.card) :
    p.length+j ∈ _z294 H x y Set.univ:=by
  induction j generalizing p s with
  | zero=>exact ⟨p,hp,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0 < s.card)
    obtain ⟨q,hq,hl,hsub⟩:=_z176 p hp hxy (hs z hz).1 (hs z hz).2
    have hmem (w:V) (hw:w ∈ s.erase z):H.IsUniversal w ∧ w ∉ q.support:=by
      obtain ⟨hne,hi⟩:=mem_erase.mp hw
      exact ⟨(hs w hi).1,fun h=>(hsub w h).elim hne (hs w hi).2⟩
    have h:=ih q hq (s.erase z) hmem (by rw[card_erase_of_mem hz]; omega)
    rwa[hl,show p.length+1+j=p.length+(j+1) by omega]at h
theorem _z36 [DecidableRel H.Adj] {k:ℕ} (hk:4≤ k)
    {x y:V} (hxy:x ≠ y) (hc:4≤ Fintype.card V) (hn:Fintype.card V≤ k+1)
    (hd:∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
      k≤ H.degree u ∨ k≤ H.degree v) :
    Run (_z294 H x y Set.univ) 2 1 (k-1):=by
  classical
  let s:=(univ:Finset V) \ {x,y}
  have hs (u:V):u ∈ s ↔ u ≠ x ∧ u ≠ y:=by simp[s]
  have hsc:s.card+2=Fintype.card V:=by
    have h:=card_sdiff_add_card_eq_card (subset_univ ({x,y} : Finset V))
    simpa[s,card_pair hxy] using h
  have pick:∃ z ∈ s,∀ u ∈ s.erase z,k≤ H.degree u:=by
    by_cases bad:∃ z ∈ s,H.degree z < k
    · obtain ⟨z,hz,hl⟩:=bad
      refine ⟨z,hz,fun u hu=>?_⟩
      obtain ⟨hnz,hi⟩:=mem_erase.mp hu
      exact (hd u z (hs u |>.mp hi).1 (hs u |>.mp hi).2 (hs z |>.mp hz).1
        (hs z |>.mp hz).2 hnz).resolve_right (by omega)
    · obtain ⟨z,hz⟩:=card_pos.mp (by omega:0<s.card)
      exact ⟨z,hz,fun u hu=>Nat.le_of_not_gt (fun h=>bad ⟨u,(mem_erase.mp hu).2,h⟩)⟩
  obtain ⟨z,hz,high⟩:=pick
  let t:=s.erase z
  have ht:t.card+1=s.card:=by simp[t,card_erase_of_mem hz]; omega
  obtain ⟨u,hu⟩:=card_pos.mp (by omega:0<t.card)
  have bound:=(high u hu).trans_lt (H.degree_lt_card_verts u)
  have univAt (a:V) (ha:a ∈ t):H.IsUniversal a :=
    (H.degree_eq_card_sub_one a).mp (by have:=high a ha; have:=H.degree_lt_card_verts a; omega)
  have spec (a:V) (ha:a ∈ t):a ≠ z ∧ a ≠ x ∧ a ≠ y :=
    ⟨(mem_erase.mp ha).1,(hs a).mp (mem_erase.mp ha).2⟩
  obtain ⟨huz,hux,huy⟩:=spec u hu
  let p:H.Walk x y:=.cons ((univAt u hu) hux).symm (((univAt u hu) huy).toWalk)
  have hp:p.IsPath:=by simp[p,Walk.cons_isPath_iff,hxy,hux.symm,huy,Adj.toWalk]
  have hU:(t.erase u).card+1=t.card:=by rw[card_erase_of_mem hu]; omega
  have avoid (a:V) (ha:a ∈ t.erase u):H.IsUniversal a ∧ a ∉ p.support:=by
    obtain ⟨h₁,h₂⟩:=mem_erase.mp ha
    exact ⟨univAt a h₂,by simp[p,Adj.toWalk,h₁,(spec a h₂).2.1,(spec a h₂).2.2]⟩
  intro j hj
  by_cases hj' : j≤ (t.erase u).card
  · simpa[p] using _z163 hxy p hp _ avoid hj'
  obtain ⟨v,hv⟩:=card_pos.mp (by omega:0<(t.erase u).card)
  obtain ⟨hvu,hvt⟩:=mem_erase.mp hv
  obtain ⟨hvz,hvx,hvy⟩:=spec v hvt
  obtain ⟨hzx,hzy⟩:=(hs z).mp hz
  let q:H.Walk x y:=.cons ((univAt u hu) hux).symm (.cons ((univAt u hu) huz)
    (.cons ((univAt v hvt) hvz).symm (((univAt v hvt) hvy).toWalk)))
  have hq:q.IsPath:=by
    simp[q,Walk.cons_isPath_iff,Adj.toWalk,hxy,hux.symm,hvx.symm,hzx.symm,
      huz,hvu.symm,huy,hvz.symm,hzy,hvy]
  have rest (a:V) (ha:a ∈ (t.erase u).erase v):H.IsUniversal a ∧ a ∉ q.support:=by
    obtain ⟨hav,ha'⟩:=mem_erase.mp ha
    obtain ⟨hau,hat⟩:=mem_erase.mp ha'
    exact ⟨univAt a hat,by simp[q,Adj.toWalk,hav,hau,(spec a hat).1,(spec a hat).2.1,
      (spec a hat).2.2]⟩
  have h:=_z163 hxy q hq _ rest (j:=j-2) (by rw[card_erase_of_mem hv]; omega)
  have len:q.length=4:=by simp[q]
  rwa[len,show 4+(j-2)=2+1*j by omega]at h
end DeanSeparations
namespace DeanSeparations
open SimpleGraph DeanBlocks DeanPolygons DeanProgressions Finset
private theorem _z151 {V:Type} {H:SimpleGraph V} {x y:V} {k:ℕ}
    (h:_z269 (_z294 H x y Set.univ) k):_z269 (_z294 H y x Set.univ) k:=by
  obtain ⟨a,d,hd,h⟩:=h
  refine ⟨a,d,hd,fun i hi=>?_⟩
  obtain ⟨p,hp,hl,_⟩:=h i hi
  exact ⟨p.reverse,hp.reverse,by simpa using hl,by simp⟩
private theorem _z265 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] {k:ℕ} {x y c:V} {S:Set V} [DecidablePred (· ∈ S)]
    (hx:x ∈ S) (hy:y ∉ S) (hc:c ∈ S) (hne:x ≠ c)
    (only:∀ a ∈ S,∀ b ∉ S,G.Adj a b → a=c)
    (hconn:(_z295 G x y).Connected)
    (hdel:∀ r,((_z295 G x y).induce {v | v ≠ r}).Connected)
    (degree:∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ G.degree u ∨ k≤ G.degree v)
    (sz:4≤ Fintype.card S)
    (ih:∀ {W:Type} [Fintype W] [DecidableEq W] (B:SimpleGraph W) [DecidableRel B.Adj]
      (a b:W),Fintype.card W < Fintype.card V → a ≠ b → 4≤ Fintype.card W →
      IsTwoConn (_z295 B a b) →
      (∀ u v,u ≠ a → u ≠ b → v ≠ a → v ≠ b → u ≠ v → k≤ B.degree u ∨ k≤ B.degree v) →
      _z269 (_z294 B a b Set.univ) (k-1)) :
    _z269 (_z294 G x y Set.univ) (k-1):=by
  let X:S := ⟨x,hx⟩
  let K:S := ⟨c,hc⟩
  have xk:X ≠ K:=fun e=>hne (congrArg Subtype.val e)
  have boundary:_z286 (_z295 G x y) S X K:=by
    intro a b h hb
    rcases h with h|⟨_,h|h⟩
    · exact Or.inr (Subtype.ext (only a a.property b hb h))
    · exact Or.inl (Subtype.ext h.1)
    · exact (hy (h.1 ▸ a.property)).elim
  have heq:(_z295 G x y).induce S=G.induce S:=by
    ext a b
    constructor
    · rintro (h|⟨_,h|h⟩)
      · exact h
      · exact (hy (h.2 ▸ b.property)).elim
      · exact (hy (h.1 ▸ a.property)).elim
    · exact Or.inl
  have htwo:=_z258 hconn hdel xk boundary
  change IsTwoConn (_z295 ((_z295 G x y).induce S) X K) at htwo
  rw[heq]at htwo
  have deg (a:S) (ha:a ≠ K):(G.induce S).degree a=G.degree a.val:=by
    apply degree_induce_of_neighborSet_subset
    intro b hab
    by_contra hb
    exact ha (Subtype.ext (only a a.property b hb hab))
  have bound:Fintype.card S < Fintype.card V :=
    Fintype.card_lt_of_injective_of_notMem (fun a:S=>a.val) Subtype.val_injective
      (b:=y) (fun ⟨a,h⟩=>hy (h ▸ a.property))
  obtain ⟨a,d,hd,run⟩:=ih (G.induce S) X K bound xk sz htwo (by
    intro u v ux uc vx vc uv
    rw[deg u uc,deg v vc]
    exact degree _ _ (fun e=>ux (Subtype.ext e)) (fun e=>hy (e ▸ u.property))
      (fun e=>vx (Subtype.ext e)) (fun e=>hy (e ▸ v.property)) (fun e=>uv (Subtype.ext e)))
  let T:={v:V | v=c ∨ v ∉ S}
  let C:T := ⟨c,Or.inl rfl⟩
  let Y:T := ⟨y,Or.inr hy⟩
  let e:T ↪ {v:V // v ≠ x} :=
    ⟨fun t=>⟨t.val,fun h=>t.property.elim (fun ht=>hne (h.symm.trans ht))
      (fun ht=>ht (h.symm ▸ hx))⟩,fun _ _ h=>Subtype.ext (congrArg (fun v:{v:V // v ≠ x}=>v.val) h)⟩
  have drop (a b:{v:V // v ≠ x}) (h:((_z295 G x y).induce {v | v ≠ x}).Adj a b) :
      G.Adj a.val b.val:=by
    rcases h with h|⟨_,h|h⟩
    · exact h
    · exact (a.property h.1).elim
    · exact (b.property h.2).elim
  have connT:(G.induce T).Connected:=by
    apply _z10 e C (fun u v=>hdel x (e u) (e v))
      (fun u v h=>drop _ _ h)
    intro u v h hv
    have hin:v.val ∈ S:=by
      by_contra hn
      exact hv ⟨⟨v.val,Or.inr hn⟩,Subtype.ext rfl⟩
    have hnc:v.val ≠ c:=fun he=>hv ⟨C,Subtype.ext he.symm⟩
    left
    exact Subtype.ext (u.property.resolve_right fun ho=>hnc (only v.val hin u.val ho (drop _ _ h).symm))
  obtain ⟨q⟩:=connT C Y
  let path:=q.toPath
  let f:G.induce T ↪g G:=Embedding.induce T
  have tail:_z303 G T (f C) (f Y) path.val.length:=by
    refine ⟨path.val.map f.toHom,path.property.map f.injective,by simp,?_⟩
    intro v hv
    rw[Walk.support_map,List.mem_map]at hv
    obtain ⟨u,_,rfl⟩:=hv
    exact u.property
  refine ⟨a+path.val.length,d,hd,fun i hi=>?_⟩
  obtain ⟨p,hp,hl,_⟩:=run i hi
  let g:G.induce S ↪g G:=Embedding.induce S
  have head:_z303 G S (g X) (g K) (a+d*i):=by
    refine ⟨p.map g.toHom,hp.map g.injective,by simpa using hl,?_⟩
    intro v hv
    rw[Walk.support_map,List.mem_map]at hv
    obtain ⟨u,_,rfl⟩:=hv
    exact u.property
  obtain ⟨w,hw,hlen,_⟩:=_z267 head tail (fun u hu ht=>ht.resolve_right (fun hn=>hn hu))
  exact ⟨w,hw,hlen.trans (by omega),by simp⟩
private theorem _z164 {V:Type} [Fintype V] [DecidableEq V]
    (H:SimpleGraph V) [DecidableRel H.Adj] {k:ℕ} (x y:V) (ne:x ≠ y)
    (two:IsTwoConn (_z295 H x y))
    (high:∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ H.degree u ∨ k≤ H.degree v) :
    ∃ (D:SimpleGraph V) (_:DecidableRel D.Adj),¬ D.Adj x y ∧ IsTwoConn (_z295 D x y) ∧
      (∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ D.degree u ∨ k≤ D.degree v) ∧
      _z294 D x y Set.univ ⊆ _z294 H x y Set.univ:=by
  classical
  let D:=H.deleteEdges {s(x,y)}
  have eq:_z295 D x y = _z295 H x y:=by
    ext a b
    constructor
    · rintro (h|h)
      · exact Or.inl h.1
      · exact Or.inr h
    · rintro (h|h)
      · by_cases he:s(a,b)=s(x,y)
        · exact Or.inr ⟨ne,Sym2.eq_iff.mp he⟩
        · exact Or.inl (deleteEdges_adj.mpr ⟨h,he⟩)
      · exact Or.inr h
  have deg (v:V) (hx:v ≠ x) (hy:v ≠ y):D.degree v=H.degree v:=by
    rw[← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext a
    simp[D,hx,hy]
  refine ⟨D,inferInstance,by simp[D],eq ▸ two,?_,?_⟩
  · intro u v ux uy vx vy h
    rw[deg u ux uy,deg v vx vy]
    exact high u v ux uy vx vy h
  · rintro n ⟨p,hp,hl,_⟩
    let f:D →g H:=SimpleGraph.Hom.ofLE (H.deleteEdges_le _)
    have h:n ∈ _z294 H (f x) (f y) Set.univ :=
      ⟨p.map f,hp.map Function.injective_id,by simpa using hl,by simp⟩
    exact h
end DeanSeparations
namespace DeanRootCores
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset
variable {V:Type} [DecidableEq V] [Fintype V] {G:SimpleGraph V}
theorem approach {K:Finset V} {x y a:V} (hG:IsTwoConn G)
    (hx:x ∈ K) (hy:y ∉ K) (ha:a ∈ K) (hne:a ≠ x) :
    ∃ u ∈ K,u ≠ x ∧ ∃ m,_z303 G {v | v=u ∨ v ∉ K} u y m:=by
  classical
  have hyx:y ≠ x:=fun h=>hy (h ▸ hx)
  obtain ⟨p,hp⟩:=(_z116 (U:={v | v ≠ x}) hyx hne).mp
    ((hG.2 x) ⟨y,hyx⟩ ⟨a,hne⟩)
  obtain ⟨b,_,u,hu,e,hin,q,hs⟩:=_z271 Kᶜ (mem_compl.mpr hy)
    (fun h=>(mem_compl.mp h) ha) p
  have hK:u ∈ K:=by simpa using hu
  let r:=q.toPath.val.reverse
  have out (w:V) (h:w ∈ r.support):w ∉ K :=
    mem_compl.mp (hs w (q.support_toPath_subset_support (by simpa[r] using h))).1
  refine ⟨u,hK,hp _ hin,_,.cons e.symm r,q.toPath.property.reverse.cons (fun h=>out u h hK),rfl,?_⟩
  intro w hw
  exact (List.mem_cons.mp hw).imp_right (out w)
omit [Fintype V] [DecidableEq V] in
theorem attach {K:Finset V} {x y u:V} {n m a d:ℕ}
    (tail:_z303 G {v | v=u ∨ v ∉ K} u y m) (step:d=1 ∨ d=2)
    (family:∀ i<n,_z303 G (K:Set V) x u (a+d*i)) :
    _z269 (_z294 G x y Set.univ) n:=by
  refine ⟨a+m,d,step,fun i hi=>?_⟩
  obtain ⟨p,hp,hl,_⟩:=_z267 (family i hi) tail
    (fun w hw h=>h.resolve_right (fun hn=>hn hw))
  exact ⟨p,hp,hl.trans (by omega),by simp⟩
theorem _z243 {x y:V} {T:Finset V} {n:ℕ} (c:CliqueCore G x T)
    (hG:IsTwoConn G) (hy:y ∉ insert x T) (size:n≤ T.card) (pos:0 < n) :
    _z269 (_z294 G x y Set.univ) n:=by
  obtain ⟨a,ha⟩:=card_pos.mp (by omega:0<T.card)
  obtain ⟨u,hu,hux,m,q⟩:=approach hG (mem_insert_self x T) hy (mem_insert_of_mem ha)
    (fun h=>c.fresh (h ▸ ha))
  have ut:=(mem_insert.mp hu).resolve_left hux
  apply attach q (a:=1) (Or.inl rfl)
  intro i hi
  simpa[Nat.add_comm] using c.paths ut (show i<T.card by omega)
theorem _z204 {x y:V} {S T:Finset V} {n:ℕ} (c:BicliqueCore G x S T)
    (hG:IsTwoConn G) (hy:y ∉ insert x (S ∪ T)) (hs:n≤ S.card)
    (ht:n≤ T.card) (pos:0 < n):_z269 (_z294 G x y Set.univ) n:=by
  obtain ⟨a,ha⟩:=card_pos.mp (by omega:0<T.card)
  obtain ⟨u,hu,hux,m,q⟩:=approach hG (mem_insert_self x (S ∪ T)) hy
    (mem_insert_of_mem (mem_union_right S ha)) (fun h=>c.freshT (h ▸ ha))
  rcases mem_union.mp ((mem_insert.mp hu).resolve_left hux) with us|ut
  · apply attach q (a:=2) (Or.inr rfl)
    intro i hi
    simpa[Nat.add_comm] using c.even_paths us (i:=i) (by omega) (by omega)
  · apply attach q (a:=1) (Or.inr rfl)
    intro i hi
    simpa[Nat.add_comm] using c.odd_paths ut (i:=i) (by omega) (by omega)
theorem _z233 {x y u v:V} {T:Finset V} {n:ℕ} (c:DoubleCore G x u v T)
    (hG:IsTwoConn G) (hy:y ∉ insert x (insert u (insert v T)))
    (size:n≤ T.card) (two:2≤ T.card):_z269 (_z294 G x y Set.univ) n:=by
  obtain ⟨w,hw,hwx,m,q⟩:=approach hG (mem_insert_self x _) hy
    (mem_insert_of_mem (mem_insert_self u _)) c.xu.ne.symm
  rcases mem_insert.mp ((mem_insert.mp hw).resolve_left hwx) with rfl|hw'
  · have flip:DoubleCore G x v w T := ⟨c.xv,c.xu,c.uv.symm,c.fresh,c.right,c.left⟩
    apply attach q (a:=3) (Or.inl rfl)
    intro i hi
    simpa[Finset.insert_comm v w,Nat.add_comm] using flip.to_arm (i:=i) (by omega)
  rcases mem_insert.mp hw' with rfl|ht
  · apply attach q (a:=3) (Or.inl rfl)
    intro i hi
    simpa[Nat.add_comm] using c.to_arm (i:=i) (by omega)
  · apply attach q (a:=2) (Or.inl rfl)
    intro i hi
    simpa[Nat.add_comm] using c.to_clique ht two (i:=i) (by omega)
theorem _z72 {K:Finset V} {t w y:V} (ht:t ∈ K)
    (hw:w ∈ _z302 G Kᶜ y) (e:G.Adj t w) :
    ∃ m,_z303 G {v | v=t ∨ v ∉ K} t y m:=by
  obtain ⟨_,p,hp⟩:=_z195.mp hw
  let q:=p.toPath.val.reverse
  have out (v:V) (h:v ∈ q.support):v ∉ K :=
    mem_compl.mp (hp v (p.support_toPath_subset_support (by simpa[q] using h)))
  refine ⟨_,q.cons e,p.toPath.property.reverse.cons (fun h=>out t h ht),rfl,?_⟩
  intro v hv
  exact (List.mem_cons.mp hv).imp_right (out v)
theorem _z83 {x y u v t w:V} {T:Finset V} {n:ℕ}
    (c:DoubleCore G x u v T) (ht:t ∈ T) (size:2≤ T.card) (enough:n≤ T.card+1)
    (hw:w ∈ _z302 G (insert x (insert u (insert v T)))ᶜ y) (e:G.Adj t w) :
    _z269 (_z294 G x y Set.univ) n:=by
  obtain ⟨m,q⟩:=_z72 (by simp[ht]) hw e
  apply attach q (a:=2) (Or.inl rfl)
  intro i hi
  simpa[Nat.add_comm] using c.to_clique ht size (i:=i) (by omega)
theorem _z61 {x y t w:V} {S T:Finset V} {n:ℕ}
    (c:BicliqueCore G x S T) (ht:t ∈ T) (left:n≤ S.card+1) (right:n≤ T.card)
    (hw:w ∈ _z302 G (insert x (S ∪ T))ᶜ y) (e:G.Adj t w) :
    _z269 (_z294 G x y Set.univ) n:=by
  obtain ⟨m,q⟩:=_z72 (by simp[ht]) hw e
  apply attach q (a:=1) (Or.inr rfl)
  intro i hi
  simpa[Nat.add_comm] using c.odd_paths ht (i:=i) (by omega) (by omega)
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableRel G.Adj] in
theorem _z283 {x u v s:V} {T:Finset V} (c:DoubleCore G x u v T)
    (hs:s ∈ ({u,v} : Finset V)) {i:ℕ} (hi:i < T.card) :
    _z303 G (↑(insert x (insert u (insert v T))):Set V) x s (3+i):=by
  rcases mem_insert.mp hs with rfl|h
  · have flip:DoubleCore G x v s T := ⟨c.xv,c.xu,c.uv.symm,c.fresh,c.right,c.left⟩
    simpa only [Finset.insert_comm v s] using flip.to_arm hi
  exact (mem_singleton.mp h) ▸ c.to_arm hi
theorem _z155 {x y u v w:V} {T:Finset V} (c:DoubleCore G x u v T)
    (hy:y ∉ insert x (insert u (insert v T))) (wy:w ≠ y) (no1:_z245 G x y)
    (miss:∀ t ∈ T,¬ G.Adj t w) :
    let A:=G.neighborFinset w ∩ insert x (insert u (insert v T))
    A.card≤ 2 ∧ (A.card=2 → ∃ s ∈ ({u,v} : Finset V),G.Adj s w):=by
  classical
  let A:=G.neighborFinset w ∩ insert x (insert u (insert v T))
  change A.card≤ 2 ∧ (A.card=2 → _)
  have cover (a:V) (h:a ∈ A):a=x ∨ a=u ∨ a=v:=by
    obtain ⟨hn,hk⟩:=mem_inter.mp h
    simp only[mem_insert]at hk
    rcases hk with eq|eq|eq|ht
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr eq)
    exact (miss a ht ((G.mem_neighborFinset _ _).mp hn).symm).elim
  by_cases xw:G.Adj x w
  · simp only[mem_insert,not_or]at hy
    have sub:A ⊆ {x}:=by
      intro a ha
      have e:=(G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
      rcases cover _ ha with eq|rfl|rfl
      · exact mem_singleton.mpr eq
      · exact (_z254 no1 hy.1 wy.symm hy.2.1 xw c.xu e).elim
      · exact (_z254 no1 hy.1 wy.symm hy.2.2.1 xw c.xv e).elim
    have le:=card_le_card sub
    rw[card_singleton]at le
    exact ⟨by omega,by omega⟩
  have sub:A ⊆ {u,v}:=fun a ha=>by
    have edge:=(G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
    simpa only [mem_insert,mem_singleton] using (cover a ha).resolve_left (fun eq=>xw (eq ▸ edge.symm))
  have le:=card_le_card sub
  rw[card_pair c.uv]at le
  refine ⟨le,fun eq=>?_⟩
  obtain ⟨s,hs⟩:=card_pos.mp (show 0 < A.card by omega)
  exact ⟨s,sub hs,((G.mem_neighborFinset _ _).mp (mem_inter.mp hs).1).symm⟩
theorem _z114 {k:ℕ} {x y z u v:V} {T:Finset V}
    (hk:4≤ k) (c:DoubleCore G x u v T) (hy:y ∉ insert x (insert u (insert v T)))
    (ts:2≤ T.card) (none:_z245 G x y)
    (maxl:∀ U,DoubleCore G x u v U → y ∉ insert x (insert u (insert v U)) → U.card≤ T.card)
    (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w)
    (E:ExteriorBlock G (_z302 G (insert x (insert u (insert v T)))ᶜ y) y z)
    (two:IsTwoConn G) (ih:_z220 V k):_z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  let K:=insert x (insert u (insert v T))
  let C:=_z302 G Kᶜ y
  have xk:x ∈ K:=mem_insert_self ..
  have uk:u ∈ K:=mem_insert_of_mem (mem_insert_self ..)
  have yc:y ∈ C:=_z186 (mem_compl.mpr hy)
  have dis:Disjoint C K:=Finset.disjoint_left.mpr (fun _ h=>mem_compl.mp (_z221 h))
  have con:(G.induce (C:Set V)).Connected:=_z77 (mem_compl.mpr hy)
  have border (w:V) (wc:w ∈ C) (t:V) (tc:t ∉ C) (e:G.Adj w t):t ∈ K:=by
    by_contra no
    exact _z148 wc (mem_compl.mpr no) tc e
  have nb (w:V) (wk:w ∈ K):w ∉ E.B:=fun b=>Finset.disjoint_left.mp dis (E.sub b) wk
  have smaller:E.B.card+1 < Fintype.card V:=by
    have lim:=card_le_univ (insert x (insert u E.B))
    rw[card_insert_of_notMem (by simp[c.xu.ne,nb _ xk]),card_insert_of_notMem (nb _ uk)]at lim
    omega
  have wy {w:V} (wb:w ∈ E.B) (free:w ∉ E.P):w ≠ y:=fun eq=>free (E.mark _ wb (Or.inl eq))
  have cap (w:V) (wb:w ∈ E.B) (free:w ∉ E.P):=_z95 c ts hy
    (Finset.disjoint_left.mp dis (E.sub wb)) (wy wb free) none maxl
  have tk:T ⊆ K:=fun _ h=>mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h))
  by_cases touch:∃ w ∈ E.B,w ≠ E.f y ∧ ∃ t ∈ T,G.Adj t w
  · obtain ⟨w,wb,_,t,ht,e⟩:=id touch
    by_cases enough:k-1≤ T.card+1
    · exact _z83 c ht ts enough (E.sub wb) e
    have sz:=E.order_bound xk dis border (fun w wb free=>(cap w wb free).1) high
    apply E.attach (T:=T) (l:=T.card) (a:=2) (e:=1) yc xk dis con border (by omega)
      smaller (by omega) tk touch _ (Or.inl rfl) _ high ih
    · intro w wb free
      exact ⟨(cap w wb free).1,fun eq=>by
        obtain ⟨t,ht,e⟩:=(cap w wb free).2 eq
        exact ⟨t,ht,e.symm⟩⟩
    · intro s hs i hi
      simpa only [Nat.one_mul] using c.to_clique hs ts (i:=i) (by omega)
  have missT (w:V) (wb:w ∈ E.B) (ne:w ≠ E.f y) (t:V) (ht:t ∈ T):¬ G.Adj t w :=
    fun e=>touch ⟨w,wb,ne,t,ht,e⟩
  have pb:=(E.tail yc con).1
  have left (w:V) (wb:w ∈ E.B) (free:w ∉ E.P):=_z155 c hy (wy wb free) none
    (missT w wb (fun eq=>free (eq ▸ pb)))
  have ord:=E.order_bound xk dis border (fun w wb free=>(left w wb free).1) high
  have sk:({u,v} : Finset V) ⊆ K:=by simp[K,insert_subset_iff]
  by_cases arms:∃ w ∈ E.B,w ≠ E.f y ∧ ∃ s ∈ ({u,v} : Finset V),G.Adj s w
  · apply E.attach (l:=1) (a:=3) (e:=1) yc xk dis con border (by omega) smaller (by omega)
      sk arms left (Or.inl rfl) _ high ih
    intro s hs i hi
    simpa only [Nat.one_mul] using _z283 c hs (i:=i) (by omega)
  have only {w t:V} (wb:w ∈ E.B) (ne:w ≠ E.f y) (h:t ∈ K) (e:G.Adj t w):t=x:=by
    rcases mem_insert.mp h with eq|h
    · exact eq
    rcases mem_insert.mp h with rfl|h
    · exact (arms ⟨w,wb,ne,t,by simp,e⟩).elim
    rcases mem_insert.mp h with rfl|h
    · exact (arms ⟨w,wb,ne,t,by simp,e⟩).elim
    exact (missT w wb ne t h e).elim
  by_cases root:∃ w ∈ E.B,w ≠ E.f y ∧ G.Adj x w
  · obtain ⟨w,wb,ne,xw⟩:=root
    apply E.attach (T:={x}) (l:=0) (a:=0) (e:=1) yc xk dis con border (by omega) smaller
      (by omega) (singleton_subset_iff.mpr xk) ⟨w,wb,ne,x,mem_singleton_self _,xw⟩ _ (Or.inl rfl) _ high ih
    · intro w wb free
      have sub:G.neighborFinset w ∩ K ⊆ {x}:=fun t ht=>mem_singleton.mpr
        (only wb (fun eq=>free (eq ▸ pb)) (mem_inter.mp ht).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1).symm)
      refine ⟨by simpa using card_le_card sub,fun eq=>?_⟩
      obtain ⟨s,hs⟩:=card_pos.mp (show 0 < (G.neighborFinset w ∩ K).card by omega)
      exact ⟨s,sub hs,((G.mem_neighborFinset _ _).mp (mem_inter.mp hs).1).symm⟩
    · intro t ht i hi
      have eq:=mem_singleton.mp ht
      subst t
      have iz:i=0:=by omega
      subst i
      exact ⟨.nil,Walk.IsPath.nil,rfl,by simpa using xk⟩
  apply E.paths_without_attachment (by omega) yc xk dis con border two _ _ high ih
  · intro t ht
    rcases mem_insert.mp ht with eq|ht
    · subst t
      exact ⟨0,.nil,Walk.IsPath.nil,rfl,by simpa using xk⟩
    rcases mem_insert.mp ht with eq|ht
    · exact ⟨_,_z283 c (mem_insert.mpr (Or.inl eq)) (i:=0) (by omega)⟩
    rcases mem_insert.mp ht with eq|ht
    · exact ⟨_,_z283 c (mem_insert_of_mem (mem_singleton.mpr eq)) (i:=0) (by omega)⟩
    exact ⟨_,c.to_clique ht ts (i:=0) (by omega)⟩
  · intro w wb ne t ht edge
    exact root ⟨w,wb,ne,only wb ne ht edge ▸ edge⟩
theorem _z106 {k:ℕ} {x y z u v:V} {T:Finset V}
    (hk:4≤ k) (c:DoubleCore G x u v T) (hy:y ∉ insert x (insert u (insert v T)))
    (ts:2≤ T.card) (no1:_z245 G x y) (xz:¬ G.Adj x z) (yz:¬ G.Adj y z) (zy:z ≠ y)
    (maxl:∀ U,DoubleCore G x u v U → y ∉ insert x (insert u (insert v U)) → U.card≤ T.card)
    (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w) (dz:2≤ G.degree z)
    (hz:z ∈ _z302 G (insert x (insert u (insert v T)))ᶜ y)
    (leaf:(G.induce (_z302 G (insert x (insert u (insert v T)))ᶜ y:Set V)).degree ⟨z,hz⟩=1)
    (regular:∀ w:(_z302 G (insert x (insert u (insert v T)))ᶜ y:Set V),w.val ≠ y → w.val ≠ z →
      (G.induce (_z302 G (insert x (insert u (insert v T)))ᶜ y:Set V)).degree w=2) :
    _z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  let K:=insert x (insert u (insert v T))
  let C:=_z302 G Kᶜ y
  let Y:(C:Set V) := ⟨y,_z186 (mem_compl.mpr hy)⟩
  let Z:(C:Set V) := ⟨z,hz⟩
  have out (w:(C:Set V)):w.val ∉ K:=mem_compl.mp (_z221 w.property)
  have tk:T ⊆ K:=fun _ ht=>mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht))
  have total:=_z81 (G:=G) Z
  change (G.induce (C:Set V)).degree Z + (G.neighborFinset z ∩ K).card=G.degree z at total
  change (G.induce (C:Set V)).degree Z=1 at leaf
  obtain ⟨s,hs⟩:=card_pos.mp (show 0 < (G.neighborFinset z ∩ K).card by omega)
  have sz:=((G.mem_neighborFinset _ _).mp (mem_inter.mp hs).1).symm
  have sk:=(mem_inter.mp hs).2
  obtain ⟨p⟩:=_z77 (G:=G) (mem_compl.mpr hy) Z Y
  let path:=p.toPath
  obtain ⟨w,zw,q,eq⟩:=path.val.exists_eq_cons_of_ne (fun eq=>zy (congrArg Subtype.val eq))
  have sp:=path.property
  rw[eq]at sp
  have bs:=(Walk.cons_isPath_iff ..).mp sp
  have e:G.Adj z w.val:=zw
  have wy:w.val ≠ y:=fun eq=>yz (eq ▸ e.symm)
  have db:=high w.val (fun eq=>out w (mem_insert.mpr (Or.inl eq))) wy e.ne.symm
  have base:=regular w wy e.ne.symm
  have split:=_z81 (G:=G) w
  change (G.induce (C:Set V)).degree w + (G.neighborFinset w.val ∩ K).card=G.degree w.val at split
  change (G.induce (C:Set V)).degree w=2 at base
  let f:G.induce (C:Set V) ↪g G:=Embedding.induce _
  let r:=q.map f.toHom
  have members {w:V} (h:w ∈ r.support):∃ a ∈ q.support,f a=w :=
    List.mem_map.mp (show w ∈ q.support.map f.toHom from (Walk.support_map f.toHom q) ▸ h)
  have outside (v:V) (h:v ∈ r.support):v ∉ K:=by
    obtain ⟨a,_,rfl⟩:=members h
    exact out a
  have fresh:z ∉ r.support:=by
    intro h
    obtain ⟨a,ha,eq⟩:=members h
    exact bs.2 ((show a=Z from Subtype.ext eq) ▸ ha)
  have simple:r.IsPath:=bs.1.map f.injective
  by_cases touch:∃ t ∈ T,G.Adj t w.val
  case neg =>
    have lost:=_z155 c hy wy no1 (fun t ht e=>touch ⟨t,ht,e⟩)
    change (G.neighborFinset w.val ∩ K).card≤ 2 ∧ ((G.neighborFinset w.val ∩ K).card=2 → _) at lost
    have four:k=4:=by omega
    obtain ⟨a,ha,aw⟩:=lost.2 (by omega)
    by_cases st:s ∈ T
    · exact _z83 c st ts (by omega) hz sz
    have arms:({u,v} : Finset V) ⊆ K:=by simp[K,insert_subset_iff]
    have sa:s ∈ ({u,v} : Finset V):=by
      simp only[K,mem_insert]at sk
      simp only[mem_insert,mem_singleton]
      exact (sk.resolve_left (fun eq=>xz (eq ▸ sz))).imp_right (fun h=>h.resolve_right st)
    rw[four]
    exact _z85 (n:=1) (a:=3) (e:=1) arms ha sa aw sz e (out Z) r simple
      fresh outside (Or.inl rfl) (fun t ht i hi=>by simpa only [Nat.one_mul] using _z283 c ht (i:=i) (by omega))
  obtain ⟨t,ht,tw⟩:=touch
  by_cases enough:k-1≤ T.card+1
  · exact _z83 c ht ts enough w.property tw
  have cap:=(_z95 c ts hy (out w) wy no1 maxl).1
  change (G.neighborFinset w.val ∩ K).card≤ T.card+1 at cap
  have count:T.card+2=k-1:=by omega
  rw[← count]
  by_cases st:s ∈ T
  · exact _z85 (n:=T.card) (a:=2) (e:=1) tk ht st tw sz e (out Z) r simple
      fresh outside (Or.inl rfl) (fun t ht i hi=>by
        simpa only [Nat.one_mul] using c.to_clique ht ts (i:=i) (by omega))
  have arm:s ∈ ({u,v} : Finset V):=by
    simp only[K,mem_insert]at sk
    simp only[mem_insert,mem_singleton]
    exact (sk.resolve_left (fun eq=>xz (eq ▸ sz))).imp_right (fun h=>h.resolve_right st)
  let tail:=r.cons e
  have away (a:V) (h:a ∈ tail.support):a ∉ K :=
    (List.mem_cons.mp h).elim (fun eq=>eq ▸ out Z) (outside a)
  have sk' : s ∈ K:=(mem_inter.mp hs).2
  have finish {a:V} {n:ℕ} {p:G.Walk a y} (head:_z303 G (K:Set V) x a n)
      (sp:p.IsPath) (away:∀ w ∈ p.support,w=a ∨ w ∉ K) :
      n+p.length ∈ _z294 G x y Set.univ:=by
    obtain ⟨q,sq,len,_⟩:=_z267 head (show _z303 G {w | w=a ∨ w ∉ K} a y p.length from
      ⟨p,sp,rfl,away⟩) (fun w wk h=>h.resolve_right (fun miss=>miss wk))
    exact ⟨q,sq,len,by simp⟩
  refine ⟨3+r.length,1,Or.inl rfl,fun i hi=>?_⟩
  by_cases low:i≤ T.card
  · have path:=finish (c.to_clique ht ts low) (simple.cons (h:=tw) (fun h=>outside t h (tk ht)))
      (fun w hw=>(List.mem_cons.mp hw).imp_right (outside w))
    change 2+i+(r.length+1) ∈ _z294 G x y Set.univ at path
    convert path using 1
    all_goals omega
  have path:=finish (_z283 c arm (i:=T.card-1) (by omega))
    ((simple.cons fresh (h:=e)).cons (h:=sz) (fun h=>away s h sk'))
    (fun w hw=>(List.mem_cons.mp hw).imp_right (away w))
  change 3+(T.card-1)+(r.length+1+1) ∈ _z294 G x y Set.univ at path
  convert path using 1
  all_goals omega
theorem _z88 {k:ℕ} {x y z u v:V} {T:Finset V}
    (hk:4≤ k) (c:DoubleCore G x u v T) (hy:y ∉ insert x (insert u (insert v T)))
    (ts:2≤ T.card) (no1:_z245 G x y) (xz:¬ G.Adj x z) (yz:¬ G.Adj y z) (zy:z ≠ y)
    (maxl:∀ U,DoubleCore G x u v U → y ∉ insert x (insert u (insert v U)) → U.card≤ T.card)
    (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w) (dz:2≤ G.degree z)
    (nontrivial:_z302 G (insert x (insert u (insert v T)))ᶜ y ≠ {y}) (two:IsTwoConn G)
    (ih:_z220 V k):_z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  let C:=_z302 G (insert x (insert u (insert v T)))ᶜ y
  have yc:y ∈ C:=_z186 (mem_compl.mpr hy)
  have sz:2≤ C.card:=by
    have lt:=card_lt_card (ssubset_of_subset_of_ne (singleton_subset_iff.mpr yc) nontrivial.symm)
    rw[card_singleton]at lt
    omega
  rcases _z102 yc zy (_z77 (mem_compl.mpr hy)) sz with E|⟨hz,leaf,_,regular⟩
  · exact _z114 hk c hy ts no1 maxl high E.some two ih
  exact _z106 hk c hy ts no1 xz yz zy maxl high dz hz leaf regular
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z19 {k:ℕ} {x y z:V} {S T:Finset V}
    (hk:3≤ k) (c:EligibleBiclique G x y S T)
    (E:ExteriorBlock G (_z302 G (insert x (S ∪ T))ᶜ y) y z)
    (cap:∀ w ∈ E.B,w ∉ E.P →
      let A:=G.neighborFinset w ∩ insert x (S ∪ T)
      A.card≤ S.card+1 ∧ (A.card=S.card+1 → ∃ t ∈ T,G.Adj w t))
    (two:IsTwoConn G) (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w)
    (ih:_z220 V k) :
    _z269 (_z294 G x y Set.univ) (k-1) ∨
    (S.card=1 ∧ (∀ w ∈ E.B,w ≠ E.f y → ∀ t ∈ T,¬ G.Adj t w) ∧
      (∃ w ∈ E.B,w ≠ E.f y ∧ G.Adj x w) ∧ ∃ w ∈ E.B,w ≠ E.f y ∧ ∃ s ∈ S,G.Adj s w):=by
  classical
  let K:=insert x (S ∪ T)
  let C:=_z302 G Kᶜ y
  have xk:x ∈ K:=mem_insert_self ..
  have yc:y ∈ C:=_z186 (mem_compl.mpr c.outside)
  have dis:Disjoint C K:=Finset.disjoint_left.mpr (fun _ h=>mem_compl.mp (_z221 h))
  have con:(G.induce (C:Set V)).Connected:=_z77 (mem_compl.mpr c.outside)
  have border (w:V) (wc:w ∈ C) (t:V) (tc:t ∉ C) (e:G.Adj w t):t ∈ K:=by
    by_contra no
    exact _z148 wc (mem_compl.mpr no) tc e
  have room:=c.room
  have rt:=c.two
  have tk:T ⊆ K:=fun _ ht=>mem_insert_of_mem (mem_union_right _ ht)
  have sk:S ⊆ K:=fun _ hs=>mem_insert_of_mem (mem_union_left _ hs)
  have nb (w:V) (wk:w ∈ K):w ∉ E.B:=fun b=>Finset.disjoint_left.mp dis (E.sub b) wk
  have smaller:E.B.card+1 < Fintype.card V:=by
    obtain ⟨t,ht⟩:=card_pos.mp (show 0 < T.card by omega)
    have lim:=card_le_univ (insert x (insert t E.B))
    rw[card_insert_of_notMem (by simp[show x ≠ t from fun eq=>c.freshT (eq ▸ ht),nb _ xk]),
      card_insert_of_notMem (nb _ (tk ht))]at lim
    omega
  by_cases large:k-1≤ S.card
  · exact Or.inl (_z204 c.toBicliqueCore two c.outside large (by omega) (by omega))
  by_cases touch:∃ w ∈ E.B,w ≠ E.f y ∧ ∃ t ∈ T,G.Adj t w
  · left
    obtain ⟨w,wb,_,t,ht,e⟩:=id touch
    by_cases enough:k-1≤ S.card+1
    · exact _z61 c.toBicliqueCore ht enough (by omega) (E.sub wb) e
    have ord:=E.order_bound xk dis border (fun w wb free=>(cap w wb free).1) high
    apply E.attach (l:=S.card) (a:=1) (e:=2) yc xk dis con border (by omega) smaller (by omega)
      tk touch _ (Or.inr rfl) _ high ih
    · intro w wb free
      exact ⟨(cap w wb free).1,fun eq=>by
        obtain ⟨t,ht,e⟩:=(cap w wb free).2 eq
        exact ⟨t,ht,e.symm⟩⟩
    · intro t ht i hi
      simpa only [Nat.add_comm 1] using c.odd_paths ht (i:=i) (by omega) (by omega)
  have missT (w:V) (wb:w ∈ E.B) (ne:w ≠ E.f y) (t:V) (ht:t ∈ T):¬ G.Adj t w :=
    fun e=>touch ⟨w,wb,ne,t,ht,e⟩
  have pb:=(E.tail yc con).1
  have atMost (w:V) (wb:w ∈ E.B) (free:w ∉ E.P):(G.neighborFinset w ∩ K).card≤ S.card:=by
    have bound:=(cap w wb free).1
    change (G.neighborFinset w ∩ K).card≤ S.card+1 at bound
    by_contra! gt
    obtain ⟨t,ht,e⟩:=(cap w wb free).2 (by change (G.neighborFinset w ∩ K).card=S.card+1; omega)
    exact missT w wb (fun eq=>free (eq ▸ pb)) t ht e.symm
  have ord:=E.order_bound xk dis border atMost high
  have only {w t:V} (wb:w ∈ E.B) (ne:w ≠ E.f y) (tk:t ∈ K) (e:G.Adj t w):t=x ∨ t ∈ S :=
    (mem_insert.mp tk).imp_right (fun h=>(mem_union.mp h).resolve_right (fun ht=>missT w wb ne t ht e))
  by_cases leftSide:∃ w ∈ E.B,w ≠ E.f y ∧ ∃ s ∈ S,G.Adj s w
  · obtain ⟨_,_,_,s,hs,_⟩:=id leftSide
    have spos:=card_pos.mpr ⟨s,hs⟩
    by_cases mixed:S.card=1 ∧ ∃ w ∈ E.B,w ≠ E.f y ∧ G.Adj x w
    · exact Or.inr ⟨mixed.1,missT,mixed.2,leftSide⟩
    left
    apply E.attach (l:=S.card-1) (a:=2) (e:=2) yc xk dis con border (by omega) smaller (by omega)
      sk leftSide _ (Or.inr rfl) _ high ih
    · intro w wb free
      rw[show S.card-1+1=S.card by omega]
      refine ⟨atMost w wb free,fun eq=>?_⟩
      by_contra! missS
      have ne:w ≠ E.f y:=fun eq=>free (eq ▸ pb)
      have sub:G.neighborFinset w ∩ K ⊆ {x}:=by
        intro t ht
        have e:=((G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1).symm
        exact mem_singleton.mpr ((only wb ne (mem_inter.mp ht).2 e).resolve_right (fun sh=>missS t sh e))
      have le:=card_le_card sub
      rw[card_singleton,eq]at le
      obtain ⟨t,ht⟩:=card_pos.mp (show 0 < (G.neighborFinset w ∩ K).card by omega)
      have tx:=mem_singleton.mp (sub ht)
      exact mixed ⟨by omega,w,wb,ne,tx ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1).symm⟩
    · intro s hs i hi
      simpa only [Nat.add_comm 2] using c.even_paths hs (i:=i) (by omega) (by omega)
  left
  have justX {w t:V} (wb:w ∈ E.B) (ne:w ≠ E.f y) (ht:t ∈ K) (e:G.Adj t w):t=x :=
    (only wb ne ht e).resolve_right (fun hs=>leftSide ⟨w,wb,ne,t,hs,e⟩)
  by_cases root:∃ w ∈ E.B,w ≠ E.f y ∧ G.Adj x w
  · obtain ⟨w,wb,ne,xw⟩:=root
    apply E.attach (T:={x}) (l:=0) (a:=0) (e:=1) yc xk dis con border (by omega) smaller
      (by omega) (singleton_subset_iff.mpr xk) ⟨w,wb,ne,x,mem_singleton_self _,xw⟩ _ (Or.inl rfl) _ high ih
    · intro w wb free
      have sub:G.neighborFinset w ∩ K ⊆ {x}:=fun t ht=>mem_singleton.mpr
        (justX wb (fun eq=>free (eq ▸ pb)) (mem_inter.mp ht).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1).symm)
      refine ⟨by simpa using card_le_card sub,fun eq=>?_⟩
      obtain ⟨s,hs⟩:=card_pos.mp (show 0 < (G.neighborFinset w ∩ K).card by omega)
      exact ⟨s,sub hs,((G.mem_neighborFinset _ _).mp (mem_inter.mp hs).1).symm⟩
    · intro t ht i hi
      have eq:=mem_singleton.mp ht
      subst t
      have iz:i=0:=by omega
      subst i
      exact ⟨.nil,Walk.IsPath.nil,rfl,by simpa using xk⟩
  apply E.paths_without_attachment (by omega) yc xk dis con border two _ _ high ih
  · intro t ht
    rcases mem_insert.mp ht with eq|ht
    · subst t
      exact ⟨0,.nil,Walk.IsPath.nil,rfl,by simpa using xk⟩
    rcases mem_union.mp ht with hs|ht
    · exact ⟨_,c.even_paths hs (i:=0) (card_pos.mpr ⟨t,hs⟩) (by omega)⟩
    exact ⟨_,c.odd_paths ht (i:=0) (by omega) (by omega)⟩
  · intro w wb ne t ht edge
    exact root ⟨w,wb,ne,justX wb ne ht edge ▸ edge⟩
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanPolygons DeanProgressions
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableRel G.Adj] in
theorem ExteriorBlock.leaf_neighbor {C:Finset V} {y z t:V} (E:ExteriorBlock G C y z)
    (yc:y ∈ C) (tc:t ∈ C) (con:(G.induce (C:Set V)).Connected)
    (sz:3≤ C.card) (yt:G.Adj y t) (only:∀ v ∈ C,G.Adj y v → v=t)
    (tb:t ∈ E.B):t=E.f y:=by
  classical
  by_cases yb:y ∈ E.B
  · exfalso
    have contained:E.B ⊆ {y,t}:=by
      intro v vb
      by_contra miss
      simp only[mem_insert,mem_singleton,not_or]at miss
      let Y:(E.B:Set V) := ⟨y,yb⟩
      let T:(E.B:Set V) := ⟨t,tb⟩
      let W:(E.B:Set V) := ⟨v,vb⟩
      have YT:Y ≠ T:=fun eq=>yt.ne (congrArg Subtype.val eq)
      have WT:W ≠ T:=fun eq=>miss.2 (congrArg Subtype.val eq)
      obtain ⟨p⟩:=(E.two.2 T) ⟨Y,YT⟩ ⟨W,WT⟩
      obtain ⟨w,adj,_⟩:=p.exists_eq_cons_of_ne (fun eq=>miss.1
        (congrArg (fun a:{v:(E.B:Set V) // v ≠ T}=>a.val.val) eq).symm)
      exact w.property (Subtype.ext (only _ (E.sub w.val.property) adj))
    have bp:=E.mark y yb (Or.inl rfl)
    have interior:=E.interior
    have notPort:t ∉ E.P:=fun tp=>(Nat.not_le_of_gt interior)
      (card_le_card (contained.trans (insert_subset bp (singleton_subset_iff.mpr tp))))
    obtain ⟨v,vc,vb⟩:=exists_mem_notMem_of_card_lt_card (s:=E.B) (t:=C)
      (by have h:=card_le_card contained; rw[card_pair yt.ne]at h; omega)
    obtain ⟨p,stay⟩:=(_z116 (U:=(C:Set V)) yc vc).mp (con ⟨y,yc⟩ ⟨v,vc⟩)
    obtain ⟨a,ab,w,wb,e,seen,_⟩:=_z271 E.B yb vb p
    rcases mem_insert.mp (contained ab) with eq|eq
    · subst a
      exact wb (only w (stay w seen) e ▸ tb)
    exact notPort (mem_singleton.mp eq ▸ E.boundary a ab w (stay w seen) wb e)
  exact (E.fix t tb).symm.trans (E.edge y yc yb t tc yt).symm
theorem _z89 {k:ℕ} {x y z t:V} {S T:Finset V}
    (hk:3≤ k) (c:EligibleBiclique G x y S T) (nx:G.neighborFinset x ⊆ insert t T)
    (out:t ∉ insert x (S ∪ T)) (yt:G.Adj y t) (only:∀ a ∉ insert x (S ∪ T),G.Adj y a → a=t)
    (sz:2≤ (_z302 G (insert x (S ∪ T))ᶜ y \ {y,z}).card)
    (cap:∀ w ∉ insert x (S ∪ T),w ≠ y → w ≠ t →
      let A:=G.neighborFinset w ∩ insert x (S ∪ T)
      A.card≤ S.card+1 ∧ (A.card=S.card+1 → ∃ a ∈ T,G.Adj w a))
    (E:ExteriorBlock G (_z302 G (insert x (S ∪ T))ᶜ y) y z)
    (two:IsTwoConn G) (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w)
    (ih:_z220 V k):_z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  let K:=insert x (S ∪ T)
  let C:=_z302 G Kᶜ y
  have yc:y ∈ C:=_z186 (mem_compl.mpr c.outside)
  have tc:t ∈ C:=by
    apply _z195.mpr
    exact ⟨mem_compl.mpr out,yt.toWalk,by
      intro w hw
      rcases (show w=y ∨ w=t by simpa[Adj.toWalk] using hw) with eq|eq
      · exact eq ▸ mem_compl.mpr c.outside
      exact eq ▸ mem_compl.mpr out⟩
  have con:(G.induce (C:Set V)).Connected:=_z77 (mem_compl.mpr c.outside)
  have three:3≤ C.card:=by
    have h:=card_le_card (show C \ {y,z} ⊆ C.erase y from fun w hw=>mem_erase.mpr
      ⟨fun eq=>(mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inl eq)),(mem_sdiff.mp hw).1⟩)
    rw[card_erase_of_mem yc]at h
    change 2≤ (C \ {y,z}).card at sz
    omega
  have port:=E.leaf_neighbor yc tc con three yt (fun w wc=>only w (mem_compl.mp (_z221 wc)))
  have pb:=(E.tail yc con).1
  have ext:=_z19 hk c E (fun w wb free =>
    cap w (mem_compl.mp (_z221 (E.sub wb))) (fun eq=>free (E.mark _ wb (Or.inl eq)))
      (fun eq=>free ((eq.trans (port (eq ▸ wb))) ▸ pb))) two high ih
  apply ext.resolve_right
  rintro ⟨_,_,⟨w,wb,ne,xw⟩,_⟩
  have old:=mem_insert.mp (nx ((G.mem_neighborFinset _ _).mpr xw))
  have wt':=old.resolve_left (fun wt=>ne (wt.trans (port (wt ▸ wb))))
  exact (mem_compl.mp (_z221 (E.sub wb))) (mem_insert_of_mem (mem_union_right S wt'))
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z146 {k:ℕ} {x y z t:V} {S T:Finset V}
    (hk:3≤ k) (c:EligibleBiclique G x y S T) (toY:∀ s ∈ T,G.Adj s y)
    (out:t ∉ insert x (S ∪ T)) (yt:G.Adj y t) (only:∀ a ∉ insert x (S ∪ T),G.Adj y a → a=t)
    (sz:2≤ (_z302 G (insert x (S ∪ T))ᶜ y \ {y,z}).card)
    (cap:∀ w ∉ insert x (S ∪ T),w ≠ y → w ≠ t →
      let A:=G.neighborFinset w ∩ insert x (S ∪ T)
      A.card≤ S.card+1 ∧ (A.card=S.card+1 → ∃ a ∈ T,G.Adj w a))
    (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w)
    (hz:z ∈ _z302 G (insert x (S ∪ T))ᶜ y) (yz:¬ G.Adj y z)
    (leaf:(G.induce (_z302 G (insert x (S ∪ T))ᶜ y:Set V)).degree ⟨z,hz⟩=1)
    (regular:∀ w:(_z302 G (insert x (S ∪ T))ᶜ y:Set V),w.val ≠ y → w.val ≠ z →
      (G.induce (_z302 G (insert x (S ∪ T))ᶜ y:Set V)).degree w=2) :
    _z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  let K:=insert x (S ∪ T)
  let C:=_z302 G Kᶜ y
  let H:=G.induce (C:Set V)
  let Y:(C:Set V) := ⟨y,_z186 (mem_compl.mpr c.outside)⟩
  let Z:(C:Set V) := ⟨z,hz⟩
  have tc:t ∈ C:=_z195.mpr ⟨mem_compl.mpr out,yt.toWalk,by
      intro w hw
      rcases (show w=y ∨ w=t by simpa[Adj.toWalk] using hw) with eq|eq
      · exact eq ▸ mem_compl.mpr c.outside
      exact eq ▸ mem_compl.mpr out⟩
  let R:(C:Set V) := ⟨t,tc⟩
  have tz:t ≠ z:=fun eq=>yz (eq ▸ yt)
  have reg:=regular R yt.ne.symm tz
  change H.degree R=2 at reg
  have con:H.Connected:=_z77 (mem_compl.mpr c.outside)
  obtain ⟨w,wr,wy,wz⟩:∃ w:(C:Set V),H.Adj R w ∧ w.val ≠ y ∧ w.val ≠ z:=by
    by_contra! no
    have sub:H.neighborFinset R ⊆ {Y,Z}:=by
      intro w hw
      by_cases wy:w.val=y
      · exact mem_insert.mpr (Or.inl (Subtype.ext wy))
      exact mem_insert_of_mem (mem_singleton.mpr (Subtype.ext (no w ((H.mem_neighborFinset _ _).mp hw) wy)))
    have all:=eq_of_subset_of_card_le sub ((card_le_two (a:=Y) (b:=Z)).trans
      (by rw[card_neighborFinset_eq_degree,reg]))
    have rz:H.Adj R Z:=(H.mem_neighborFinset _ _).mp (all ▸ (show Z ∈ ({Y,Z} : Finset _) by simp))
    have onlyZ:H.neighborFinset Z={R}:=(eq_of_subset_of_card_le
      (singleton_subset_iff.mpr ((H.mem_neighborFinset _ _).mpr rz.symm))
      (by rw[card_singleton,card_neighborFinset_eq_degree]; exact leaf.le)).symm
    obtain ⟨a,ha,at'⟩:=exists_mem_notMem_of_card_lt_card (s:={t}) (t:=C \ {y,z})
      (by rw[card_singleton]; exact sz)
    obtain ⟨ac,ne⟩:=mem_sdiff.mp ha
    let A:(C:Set V) := ⟨a,ac⟩
    have outside:A ∉ ({Y,R,Z} : Finset (C:Set V)):=by
      simp only[mem_insert,mem_singleton,not_or]at ne at' ⊢
      exact ⟨fun e=>ne.1 (congrArg Subtype.val e),fun e=>at' (congrArg Subtype.val e),
        fun e=>ne.2 (congrArg Subtype.val e)⟩
    obtain ⟨p⟩:=con Y A
    obtain ⟨u,hu,v,hv,e,_⟩:=_z271 {Y,R,Z} (mem_insert_self ..) outside p
    apply hv
    rcases mem_insert.mp hu with eq|hu
    · have eq':=only v.val (mem_compl.mp (_z221 v.property)) (show H.Adj Y v from eq ▸ e)
      exact mem_insert_of_mem (mem_insert.mpr (Or.inl (Subtype.ext eq')))
    rcases mem_insert.mp hu with eq|hu
    · have h:=sub ((H.mem_neighborFinset _ _).mpr (eq ▸ e))
      simp only[mem_insert,mem_singleton]at h ⊢
      tauto
    have h:=(H.mem_neighborFinset _ _).mpr (show H.Adj Z v from mem_singleton.mp hu ▸ e)
    rw[onlyZ,mem_singleton]at h
    exact h ▸ (by simp)
  have wk:=mem_compl.mp (_z221 w.property)
  have d:=high w.val (fun eq=>wk (mem_insert.mpr (Or.inl eq))) wy wz
  have wt:w.val ≠ t:=(show G.Adj t w.val from wr).ne.symm
  have bd:=cap w.val wk wy wt
  change (G.neighborFinset w.val ∩ K).card≤ S.card+1 ∧ _ at bd
  have sum:=_z81 (G:=G) w
  change H.degree w + (G.neighborFinset w.val ∩ K).card=G.degree w.val at sum
  have dw:=regular w wy wz
  change H.degree w=2 at dw
  have room:=c.room
  obtain ⟨s,hs⟩:=card_pos.mp (show 0 < T.card by have:=c.two; omega)
  by_cases big:k-1≤ S.card+1
  · exact _z61 c.toBicliqueCore hs big (by omega) Y.property (toY s hs)
  obtain ⟨b,hb,bw⟩:=bd.2 (by change (G.neighborFinset w.val ∩ K).card=S.card+1; omega)
  have ey:=toY s hs
  have tk:T ⊆ K:=fun _ h=>mem_insert_of_mem (mem_union_right _ h)
  let last:G.Walk w.val y:=yt.symm.toWalk.cons (show G.Adj t w.val from wr).symm
  have simple:last.IsPath:=by
    apply Walk.IsPath.cons (show yt.symm.toWalk.IsPath from by simp[yt.ne.symm])
    simp[Adj.toWalk,wt,wy]
  have away (a:V) (ha:a ∈ last.support):a ∉ K:=by
    have alts:a=w.val ∨ a=t ∨ a=y:=by simpa[last,Adj.toWalk] using ha
    rcases alts with eq|eq|eq
    · exact eq ▸ wk
    · exact eq ▸ out
    exact eq ▸ c.outside
  have count:1+S.card+1=k-1:=by omega
  rw[← count]
  apply _z117 (s:=1) (t:=S.card) (a:=1) (b:=1) (d:=2) (e:=2) (Or.inr rfl) (Or.inr rfl)
  intro i hi
  have heads (a:V) (ha:a ∈ T) (j:ℕ) (hj:j<S.card+1):=c.odd_paths ha (i:=j) (by omega) (by omega)
  by_cases zero:i=0
  · subst i
    refine ⟨s,(K:Set V),{a | a=s ∨ a∉K},fun a h v=>v.resolve_right (fun m=>m h),
      ⟨ey.toWalk,by simp[ey.ne],rfl,?_⟩,fun j hj=>?_⟩
    · intro a ha
      have pair:a=s ∨ a=y:=by simpa[Adj.toWalk] using ha
      change a=s ∨ a ∉ K
      exact pair.imp_right (fun (eq:a=y)=>eq ▸ (show y ∉ K from c.outside))
    · simpa only [Nat.add_comm 1] using heads s hs j hj
  have one:i=1:=by omega
  subst i
  refine ⟨b,(K:Set V),{a | a=b ∨ a∉K},fun a h v=>v.resolve_right (fun m=>m h),
    ⟨last.cons bw.symm,simple.cons (fun h=>away b h (tk hb)),rfl,fun a ha=>(List.mem_cons.mp ha).imp_right (away a)⟩,
    fun j hj=>?_⟩
  simpa only [Nat.add_comm 1] using heads b hb j hj
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z68 {x y z w:V} {S T:Finset V}
    (c:EligibleBiclique G x y S T) (xy:¬ G.Adj x y) (xz:¬ G.Adj x z)
    (zx:z ≠ x) (zw:G.Adj z w) (wy:G.Adj w y) (con:G.Connected)
    (yzero:∀ t ∈ T,¬ G.Adj t y) (zzero:∀ t ∈ T,¬ G.Adj t z)
    (pref:_z211 G x y z) (rank:_z287 G x y=3)
    (leaf:(G.induce (_z302 G (insert x (S ∪ T))ᶜ y:Set V)).degree
      ⟨y,_z186 (mem_compl.mpr c.outside)⟩=1):False:=by
  classical
  let K:=insert x (S ∪ T)
  let C:=_z302 G Kᶜ y
  let Y:(C:Set V) := ⟨y,_z186 (mem_compl.mpr c.outside)⟩
  have cap:G.neighborFinset y ∩ K ⊆ S:=by
    intro a ha
    obtain ⟨hn,hk⟩:=mem_inter.mp ha
    have e:=((G.mem_neighborFinset _ _).mp hn).symm
    exact (mem_union.mp ((mem_insert.mp hk).resolve_left (fun eq=>xy (eq ▸ e)))).resolve_right
      (fun ht=>yzero a ht e)
  have sub:T ⊆ G.neighborFinset x:=fun t ht=>(G.mem_neighborFinset _ _).mpr (c.edges x (mem_insert_self ..) t ht)
  have low:=card_le_card sub
  rw[card_neighborFinset_eq_degree]at low
  have room:=c.room
  have total:=_z81 (G:=G) Y
  change (G.induce (C:Set V)).degree Y + (G.neighborFinset y ∩ K).card=G.degree y at total
  change (G.induce (C:Set V)).degree Y=1 at leaf
  have le:=card_le_card cap
  have rle:_z287 G y x≤ 3:=by unfold _z287; split_ifs <;> decide
  have eq:_z287 G x y=_z287 G y x:=by have:=pref.1; omega
  have order:=pref.2.1 eq
  have tied:G.degree x=G.degree y:=by omega
  have nx:=eq_of_subset_of_card_le sub (by rw[card_neighborFinset_eq_degree]; omega)
  have near:=pref.2.2 eq tied
  have via:=dist_le (zw.symm.toWalk.cons wy.symm)
  change G.dist y z≤ 2 at via
  obtain ⟨q,len⟩:=con.exists_walk_length_eq_dist x z
  obtain ⟨a,xa,r,eq'⟩:=q.exists_eq_cons_of_ne zx.symm
  rw[eq',Walk.length_cons]at len
  have az:a ≠ z:=fun eq=>xz (eq ▸ xa)
  have pos:r.length ≠ 0:=fun zero=>az (Walk.eq_of_length_eq_zero zero)
  exact zzero a (nx.symm ▸ (G.mem_neighborFinset _ _).mpr xa) (Walk.adj_of_length_eq_one (by omega:r.length=1))
theorem _z105 {k:ℕ} {x y z:V} {S T:Finset V}
    (hk:3≤ k) (roomAtThree:k=3 → S=∅) (c:OptimalBiclique G x y S T) (pref:_z211 G x y z)
    (no1:_z245 G x y) (no2:_z241 G x y)
    (xy:¬ G.Adj x y) (xz:¬ G.Adj x z) (yz:¬ G.Adj y z) (zx:z ≠ x) (zy:z ≠ y)
    (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w) (dz:2≤ G.degree z)
    (two:IsTwoConn G) (hz:z ∈ _z302 G (insert x (S ∪ T))ᶜ y)
    (leaf:(G.induce (_z302 G (insert x (S ∪ T))ᶜ y:Set V)).degree ⟨z,hz⟩=1)
    (leafY:(G.induce (_z302 G (insert x (S ∪ T))ᶜ y:Set V)).degree
      ⟨y,_z186 (mem_compl.mpr c.outside)⟩=1)
    (regular:∀ w:(_z302 G (insert x (S ∪ T))ᶜ y:Set V),w.val ≠ y → w.val ≠ z →
      (G.induce (_z302 G (insert x (S ∪ T))ᶜ y:Set V)).degree w=2) :
    _z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  let K:=insert x (S ∪ T)
  let C:=_z302 G Kᶜ y
  let Y:(C:Set V) := ⟨y,_z186 (mem_compl.mpr c.outside)⟩
  let Z:(C:Set V) := ⟨z,hz⟩
  have out (w:(C:Set V)):w.val ∉ K:=mem_compl.mp (_z221 w.property)
  have tk:T ⊆ K:=fun _ h=>mem_insert_of_mem (mem_union_right _ h)
  have sk:S ⊆ K:=fun _ h=>mem_insert_of_mem (mem_union_left _ h)
  have room:=c.room
  have total:=_z81 (G:=G) Z
  change (G.induce (C:Set V)).degree Z + (G.neighborFinset z ∩ K).card=G.degree z at total
  change (G.induce (C:Set V)).degree Z=1 at leaf
  obtain ⟨s,hs⟩:=card_pos.mp (show 0 < (G.neighborFinset z ∩ K).card by omega)
  have sz:=((G.mem_neighborFinset _ _).mp (mem_inter.mp hs).1).symm
  have score:s ∈ S ∨ s ∈ T:=mem_union.mp ((mem_insert.mp (mem_inter.mp hs).2).resolve_left (fun eq=>xz (eq ▸ sz)))
  obtain ⟨p⟩:=_z77 (G:=G) (mem_compl.mpr c.outside) Z Y
  let path:=p.toPath
  obtain ⟨w,zw,q,eq⟩:=path.val.exists_eq_cons_of_ne (fun eq=>zy (congrArg Subtype.val eq))
  have sp:=path.property
  rw[eq]at sp
  have sq:=(Walk.cons_isPath_iff ..).mp sp
  have e:G.Adj z w.val:=zw
  have wy:w.val ≠ y:=fun eq=>yz (eq ▸ e.symm)
  have counts (a:(C:Set V)) (ay:a.val ≠ y) (az:a.val ≠ z) :
      k≤ (G.neighborFinset a.val ∩ K).card+2 ∧
      (G.neighborFinset a.val ∩ K).card≤ S.card+1 ∧
      ((G.neighborFinset a.val ∩ K).card=S.card+1 → ∃ t ∈ T,G.Adj t a.val):=by
    have deg:=high _ (fun eq=>out a (mem_insert.mpr (Or.inl eq))) ay az
    have split:=_z81 (G:=G) a
    change (G.induce (C:Set V)).degree a + (G.neighborFinset a.val ∩ K).card=G.degree a.val at split
    have reg:=regular a ay az
    change (G.induce (C:Set V)).degree a=2 at reg
    obtain ⟨bd,hit⟩:=c.exterior_bound (out a) ay no1 no2
    exact ⟨by omega,bd,fun eq=>by obtain ⟨t,ht,et⟩:=hit eq; exact ⟨t,ht,et.symm⟩⟩
  let f:G.induce (C:Set V) ↪g G:=Embedding.induce _
  have usePair {U:Finset V} {i a d:ℕ} {b v:(C:Set V)} {t s:V}
      (uk:U ⊆ K) (ht:t ∈ U) (hs:s ∈ U) (tb:G.Adj t b.val) (sv:G.Adj s v.val)
      (vb:G.Adj v.val b.val) (r:(G.induce (C:Set V)).Walk b Y) (sr:r.IsPath)
      (fresh:v ∉ r.support) (enough:k-1≤ i+2) (ds:d=1 ∨ d=2)
      (heads:∀ t ∈ U,∀ j < i+1,_z303 G (K:Set V) x t (a+d*j)) :
      _z269 (_z294 G x y Set.univ) (k-1):=by
    have member {t:V} (h:t ∈ (r.map f.toHom).support):∃ w ∈ r.support,f w=t :=
      List.mem_map.mp (show t ∈ r.support.map f.toHom from (Walk.support_map f.toHom r) ▸ h)
    obtain ⟨h,d,ds,run⟩:=_z85 uk ht hs tb sv vb (out v) (r.map f.toHom) (sr.map f.injective)
      (by intro h; obtain ⟨w,hw,eq⟩:=member h; exact fresh ((show w=v from Subtype.ext eq) ▸ hw))
      (fun t h=>by obtain ⟨a,_,rfl⟩:=member h; exact out a) ds heads
    exact ⟨h,d,ds,fun j hj=>run j (lt_of_lt_of_le hj enough)⟩
  have cw:=counts w wy e.ne.symm
  by_cases big:k-1≤ S.card+1
  · by_cases ht:∃ a ∈ C,∃ t ∈ T,G.Adj t a
    · obtain ⟨a,ha,t,ht,e⟩:=ht
      exact _z61 c.toBicliqueCore ht big (by omega) ha e
    have four:4≤ k:=by
      by_contra! low
      have empty:=roomAtThree (by omega)
      rw[empty,card_empty]at big
      omega
    have sS:=score.resolve_right (fun st=>ht ⟨z,hz,s,st,sz⟩)
    obtain ⟨u,hu,uw⟩:∃ u ∈ S,G.Adj u w.val:=by
      by_contra! no
      have sub:G.neighborFinset w.val ∩ K ⊆ {x}:=by
        intro a ha
        obtain ⟨hn,h⟩:=mem_inter.mp ha
        have ew:=((G.mem_neighborFinset _ _).mp hn).symm
        exact mem_singleton.mpr ((mem_insert.mp h).resolve_right (fun h=>(mem_union.mp h).elim
          (fun h=>no a h ew) (fun h=>ht ⟨w.val,w.property,a,h,ew⟩)))
      have le:=card_le_card sub
      rw[card_singleton]at le
      omega
    exact usePair (i:=S.card-1) (a:=2) (d:=2) sk hu sS uw sz e q sq.1 sq.2 (by omega)
      (Or.inr rfl) (fun t ht j hj=>by simpa only [Nat.add_comm 2] using c.even_paths ht (i:=j) (by omega) (by omega))
  have hit (a:(C:Set V)) (ay:a.val ≠ y) (az:a.val ≠ z):∃ t ∈ T,G.Adj t a.val:=by
    obtain ⟨h,le,eq⟩:=counts a ay az
    exact eq (by omega)
  obtain ⟨t,ht,tw⟩:=hit w wy e.ne.symm
  have rightHeads (t:V) (ht:t ∈ T) (j:ℕ) (hj:j<S.card+1) :
      _z303 G (K:Set V) x t (1+2*j):=by
    simpa only [Nat.add_comm 1] using c.odd_paths ht (i:=j) (by omega) (by omega)
  by_cases zT:∃ t ∈ T,G.Adj t z
  · obtain ⟨s,hs,sz⟩:=zT
    exact usePair tk ht hs tw sz e q sq.1 sq.2 (by omega) (Or.inr rfl) rightHeads
  obtain ⟨b,wb,r,eq⟩:=q.exists_eq_cons_of_ne (fun eq=>wy (congrArg Subtype.val eq))
  rw[eq]at sq
  have sr:=(Walk.cons_isPath_iff ..).mp sq.1
  have bz:b.val ≠ z:=fun h=>sq.2 (by
    have eq:b=Z:=Subtype.ext h
    simp[← eq])
  obtain ⟨a,ha,ab⟩:∃ a ∈ T,G.Adj a b.val:=by
    by_cases by' : b.val=y
    · by_contra! no
      have rank:_z287 G x y=3:=by simp[_z287,no1,no2]
      have wy' : G.Adj w.val y:=(congrArg (G.Adj w.val) by').mp wb
      exact _z68 c.toEligibleBiclique xy xz zx e wy' two.1
        (fun t ht et=>no t ht (by rwa[by'])) (fun t ht et=>zT ⟨t,ht,et⟩) pref rank leafY
    exact hit b by' bz
  exact usePair tk ha ht ab tw (show G.Adj w.val b.val from wb) r sr.1 sr.2 (by omega) (Or.inr rfl) rightHeads
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanSeparations DeanProgressions
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
theorem _z38 [DecidableRel G.Adj] {x y u v:V} {T:Finset V}
    (h:DoubleCore G x u v T) (out:y ∉ insert x (insert u (insert v T)))
    (no1:_z245 G y x) (xy:¬ G.Adj x y) (dy:2≤ G.degree y)
    (inside:G.neighborFinset y ⊆ insert x (insert u (insert v T))) :
    G.neighborFinset y={u,v}:=by
  have support (a:V) (ha:a ∈ G.neighborFinset y):a ∈ insert u (insert v T) :=
    (mem_insert.mp (inside ha)).resolve_left (fun eq=>xy ((G.mem_neighborFinset _ _).mp (eq ▸ ha)).symm)
  have size:1 < (G.neighborFinset y).card:=by rw[card_neighborFinset_eq_degree]; omega
  have sub:G.neighborFinset y ⊆ {u,v}:=by
    intro t ht
    rcases mem_insert.mp (support t ht) with rfl|ht'
    · simp
    rcases mem_insert.mp ht' with rfl|htT
    · simp
    obtain ⟨b,hb⟩:=card_pos.mp (show 0 < ((G.neighborFinset y).erase t).card by
      rw[card_erase_of_mem ht]; omega)
    obtain ⟨bt,hby⟩:=mem_erase.mp hb
    have adjacent:G.Adj b t:=by
      rcases mem_insert.mp (support b hby) with rfl|h'
      · exact h.left.edges _ htT
      rcases mem_insert.mp h' with rfl|hbT
      · exact h.right.edges _ htT
      exact h.left.clique hbT htT bt
    have xb:x ≠ b:=fun eq=>xy ((G.mem_neighborFinset _ _).mp (eq ▸ hby)).symm
    have xt:x ≠ t:=fun eq=>h.fresh (eq ▸ htT)
    exact (_z254 no1 (fun eq=>out (mem_insert.mpr (Or.inl eq.symm))) xb xt
      ((G.mem_neighborFinset _ _).mp hby) ((G.mem_neighborFinset _ _).mp ht) adjacent).elim
  exact eq_of_subset_of_card_le sub (by rw[card_pair h.uv]; omega)
theorem _z82 [DecidableRel G.Adj] {x y u v:V} {T:Finset V}
    (h:DoubleCore G x u v T) (hy:G.neighborFinset y={u,v})
    (le:G.degree x≤ G.degree y):G.neighborFinset x={u,v}:=by
  symm
  apply eq_of_subset_of_card_le
  · intro a ha
    rcases (show a=u ∨ a=v by simpa using ha) with rfl|rfl
    · exact (G.mem_neighborFinset _ _).mpr h.xu
    · exact (G.mem_neighborFinset _ _).mpr h.xv
  · rw[← hy,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]
    exact le
theorem _z137 [DecidableRel G.Adj] {k:ℕ} {x y u v:V}
    (hn:6≤ Fintype.card V) (xy:x ≠ y) (uv:u ≠ v)
    (nx:G.neighborFinset x={u,v}) (ny:G.neighborFinset y={u,v})
    (con:G.Connected) (del:∀ r,(G.induce {a | a ≠ r}).Connected)
    (high:∀ a b,a ≠ x → a ≠ y → b ≠ x → b ≠ y → a ≠ b → k≤ G.degree a ∨ k≤ G.degree b)
    (ih:∀ {W:Type} [Fintype W] [DecidableEq W] (B:SimpleGraph W) [DecidableRel B.Adj]
      (a b:W),Fintype.card W < Fintype.card V → a ≠ b → 4≤ Fintype.card W →
      (_z295 B a b).Connected → (∀ r,((_z295 B a b).induce {z | z ≠ r}).Connected) →
      (∀ p q,p ≠ a → p ≠ b → q ≠ a → q ≠ b → p ≠ q → k≤ B.degree p ∨ k≤ B.degree q) →
      _z269 (_z294 B a b Set.univ) (k-1)) :
    _z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  let W:=({x,y} : Finset V)ᶜ
  have memW (a:V):a ∈ W ↔ a ≠ x ∧ a ≠ y:=by simp[W]
  have edges (r:V) (hr:G.neighborFinset r={u,v}) (a:V) :
      G.Adj r a ↔ a=u ∨ a=v:=by rw[← G.mem_neighborFinset,hr]; simp
  have xu:=(edges x nx u).mpr (Or.inl rfl)
  have xv:=(edges x nx v).mpr (Or.inr rfl)
  have yu:=(edges y ny u).mpr (Or.inl rfl)
  have yv:=(edges y ny v).mpr (Or.inr rfl)
  let U:(W:Set V) := ⟨u,(memW u).mpr ⟨xu.ne.symm,yu.ne.symm⟩⟩
  let Z:(W:Set V) := ⟨v,(memW v).mpr ⟨xv.ne.symm,yv.ne.symm⟩⟩
  have uz:U ≠ Z:=fun eq=>uv (congrArg Subtype.val eq)
  have boundary:_z286 G (W:Set V) U Z:=by
    intro a b ab hb
    have outside:b=x ∨ b=y:=by
      by_contra! h
      exact hb ((memW b).mpr h)
    rcases outside with rfl|rfl
    · exact ((edges _ nx _).mp ab.symm).imp Subtype.ext Subtype.ext
    · exact ((edges _ ny _).mp ab.symm).imp Subtype.ext Subtype.ext
  obtain ⟨conn,cut⟩:=_z258 con del uz boundary
  have sz:Fintype.card (W:Set V)=Fintype.card V-2:=by
    change Fintype.card W = _
    rw[Fintype.card_coe,Finset.card_compl,card_pair xy]
  have deg (p:(W:Set V)) (pu:p ≠ U) (pv:p ≠ Z) :
      (G.induce (W:Set V)).degree p=G.degree p.val:=by
    exact (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _)).trans (_z192 boundary p pu pv)
  obtain ⟨a,d,step,run⟩:=ih (G.induce (W:Set V)) U Z (by omega) uz (by omega) conn cut (by
    intro p q pu pv qu qv pq
    rw[deg p pu pv,deg q qu qv]
    obtain ⟨px,py⟩:=(memW _).mp p.property
    obtain ⟨qx,qy⟩:=(memW _).mp q.property
    exact high _ _ px py qx qy (fun eq=>pq (Subtype.ext eq)))
  refine ⟨a+2,d,step,fun i hi=>?_⟩
  obtain ⟨p,hp,hl,_⟩:=run i hi
  let f:G.induce (W:Set V) ↪g G:=Embedding.induce _
  let q:G.Walk u v:=p.map f.toHom
  have hq:q.IsPath:=hp.map f.injective
  have inside (b:V) (hb:b ∈ q.support):b ∈ W:=by
    rw[show q.support=p.support.map f from Walk.support_map ..,List.mem_map]at hb
    obtain ⟨c,_,rfl⟩:=hb
    exact c.property
  have freshX:x ∉ q.support:=fun h=>((memW _).mp (inside x h)).1 rfl
  have freshY:y ∉ q.support:=fun h=>((memW _).mp (inside y h)).2 rfl
  let first:=q.cons xu
  have hfirst:first.IsPath:=hq.cons freshX
  have endFresh:y ∉ first.reverse.support:=by
    rw[Walk.support_reverse,List.mem_reverse]
    exact fun h=>(List.mem_cons.mp h).elim xy.symm freshY
  have full:=hfirst.reverse.cons (p:=first.reverse) (h:=yv) endFresh
  refine ⟨(first.reverse.cons yv).reverse,full.reverse,?_,by simp⟩
  have qlen:q.length=p.length:=Walk.length_map f.toHom p
  have flen:first.length=q.length+1:=rfl
  rw[Walk.length_reverse,Walk.length_cons,Walk.length_reverse,flen,qlen,hl]
  omega
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z215 {v:V} (three:3≤ Fintype.card V) (two:IsTwoConn G):2≤ G.degree v:=by
  classical
  by_contra! low
  let _:Nonempty V := ⟨v⟩
  obtain ⟨a,sub⟩:=card_le_one_iff_subset_singleton.mp (show (G.neighborFinset v).card≤ 1 by
    rw[card_neighborFinset_eq_degree]; omega)
  have avoid (r:V) (vr:v ≠ r):∃ w ≠ r,G.Adj v w:=by
    obtain ⟨b,_,hb⟩:=exists_mem_notMem_of_card_lt_card (s:={v,r}) (t:=univ)
      (by rw[card_univ]; have:=card_le_two (a:=v) (b:=r); omega)
    simp only[mem_insert,mem_singleton,not_or]at hb
    obtain ⟨p⟩:=(two.2 r) ⟨v,vr⟩ ⟨b,hb.2⟩
    obtain ⟨w,e,_⟩:=p.exists_eq_cons_of_ne (fun eq=>hb.1 (congrArg Subtype.val eq).symm)
    exact ⟨w.val,w.property,e⟩
  by_cases va:v=a
  · obtain ⟨r,_,hr⟩:=exists_mem_notMem_of_card_lt_card (s:={v}) (t:=univ)
      (by rw[card_singleton,card_univ]; omega)
    obtain ⟨w,_,vw⟩:=avoid r (fun eq=>hr (mem_singleton.mpr eq.symm))
    exact vw.ne (va.trans (mem_singleton.mp (sub ((G.mem_neighborFinset _ _).mpr vw))).symm)
  obtain ⟨w,wa,e⟩:=avoid a va
  exact wa (mem_singleton.mp (sub ((G.mem_neighborFinset _ _).mpr e)))
theorem _z180 {x y u v:V} (size:Fintype.card V=5)
    (xy:x ≠ y) (uv:u ≠ v) (nx:G.neighborFinset x={u,v}) (ny:G.neighborFinset y={u,v})
    (two:IsTwoConn G):_z269 (_z294 G x y Set.univ) 2:=by
  classical
  have edges (r:V) (h:G.neighborFinset r={u,v}) (a:V):G.Adj r a ↔ a=u ∨ a=v:=by
    rw[← G.mem_neighborFinset,h]; simp
  have xu:=(edges x nx u).mpr (Or.inl rfl)
  have xv:=(edges x nx v).mpr (Or.inr rfl)
  have yu:=(edges y ny u).mpr (Or.inl rfl)
  have yv:=(edges y ny v).mpr (Or.inr rfl)
  let S:Finset V:={x,y,u,v}
  have card:S.card=4:=by simp[S,xy,xu.ne,xv.ne,yu.ne,yv.ne,uv]
  obtain ⟨w,_,ws⟩:=exists_mem_notMem_of_card_lt_card (s:=S) (t:=univ) (by rw[card_univ,card,size]; decide)
  have full:insert w S=univ:=eq_univ_of_card _ (by rw[card_insert_of_notMem ws,card,size])
  have ns:w ≠ x ∧ w ≠ y ∧ w ≠ u ∧ w ≠ v:=by simpa[S] using ws
  have bound:G.neighborFinset w ⊆ {u,v}:=by
    intro a ha
    have e:=(G.mem_neighborFinset _ _).mp ha
    have h:a ∈ insert w S:=full ▸ mem_univ _
    simp only[S,mem_insert,mem_singleton]at h ⊢
    rcases h with eq|eq|eq|eq|eq
    · exact (e.ne eq.symm).elim
    · exact ((edges x nx w).mp (eq ▸ e.symm)).elim (fun h=>(ns.2.2.1 h).elim) (fun h=>(ns.2.2.2 h).elim)
    · exact ((edges y ny w).mp (eq ▸ e.symm)).elim (fun h=>(ns.2.2.1 h).elim) (fun h=>(ns.2.2.2 h).elim)
    · exact Or.inl eq
    exact Or.inr eq
  have eq:=eq_of_subset_of_card_le bound (by rw[card_neighborFinset_eq_degree,card_pair uv]; exact _z215 (by omega) two)
  have uw:=((G.mem_neighborFinset _ _).mp (eq ▸ mem_insert_self ..)).symm
  have wv:=(G.mem_neighborFinset _ _).mp (eq ▸ mem_insert_of_mem (mem_singleton_self v))
  refine ⟨2,2,Or.inr rfl,fun i hi=>?_⟩
  by_cases h:i=0
  · subst i
    refine ⟨yu.symm.toWalk.cons xu,?_,rfl,by simp⟩
    simp[Walk.cons_isPath_iff,Adj.toWalk,xy,xu.ne,yu.ne.symm]
  have h:i=1:=by omega
  subst i
  refine ⟨((yv.symm.toWalk.cons wv).cons uw).cons xu,?_,rfl,by simp⟩
  simp[Walk.cons_isPath_iff,Adj.toWalk,xy,xu.ne,xv.ne,yu.ne.symm,yv.ne.symm,uv,
    ns.1.symm,ns.2.1,ns.2.2.1.symm,ns.2.2.2]
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
omit [Fintype V] in
theorem _z73 {x y a b:V} {T:Finset V} (no2:_z241 G x y)
    (yx:y ≠ x) (ya:y ≠ a) (yb:y ≠ b) (xa:x ≠ a) (xb:x ≠ b)
    (yT:y ∉ T) (two:2≤ T.card)
    (root:∀ t ∈ T,G.Adj x t) (left:∀ t ∈ T,G.Adj a t)
    (right:∀ t ∈ T,G.Adj b t):¬ G.Adj a b:=by
  intro ab
  obtain ⟨u,hu,v,hv,uv⟩:=one_lt_card.mp (by omega:1 < T.card)
  have cl (t:V) (ht:t ∈ T):CliqueCore G t {a,b} :=
    _z266 (left t ht).symm (right t ht).symm ab
  exact no2 ⟨u,v,{a,b},⟨root u hu,root v hv,uv,by simp[xa,xb],cl u hu,cl v hv⟩,
    by simp[yx,ya,yb,show y ≠ u from fun e=>yT (e ▸ hu),show y ≠ v from fun e=>yT (e ▸ hv)],
    by rw[card_pair ab.ne]⟩
theorem _z8 [DecidableRel G.Adj] {k:ℕ} {x y z:V} {S T:Finset V}
    (_hk:3≤ k) (h:OptimalBiclique G x y S T) (small:S.card+3≤ k)
    (no1:_z245 G x y) (no2:_z241 G x y)
    (nx:G.neighborFinset x=T) (ny:G.neighborFinset y=T)
    (zx:z ≠ x) (zy:z ≠ y)
    (high:∀ v,v ≠ x → v ≠ y → v ≠ z → k≤ G.degree v) :
    ∃ v,v ∉ insert x (S ∪ T) ∧ v ≠ y ∧ v ≠ z:=by
  classical
  by_contra! closed
  have hy:=h.outside
  simp only[mem_insert,mem_union,not_or]at hy
  have all (v:V):v ∈ insert x (insert y (insert z (S ∪ T))):=by
    by_contra miss
    simp only[mem_insert,mem_union,not_or]at miss
    exact miss.2.2.1 (closed v (by simp[miss.1,miss.2.2.2.1,miss.2.2.2.2]) miss.2.1)
  have xt (t:V) (ht:t ∈ T):=h.edges x (mem_insert_self ..) t ht
  have t_ind {u t:V} (hu:u ∈ T) (ht:t ∈ T):¬ G.Adj u t :=
    _z254 no1 hy.1 (fun e=>hy.2.2 (e ▸ hu)) (fun e=>hy.2.2 (e ▸ ht)) (xt u hu) (xt t ht)
  let B:=insert x (insert y (insert z S))
  have bound:B.card≤ S.card+3:=by
    have:=card_insert_le x (insert y (insert z S))
    have:=card_insert_le y (insert z S)
    have:=card_insert_le z S
    change (insert x (insert y (insert z S))).card≤ _
    omega
  have saturate (t:V) (ht:t ∈ T) (tz:t ≠ z):G.neighborFinset t=B:=by
    have sub:G.neighborFinset t ⊆ B:=by
      intro a ha
      have slots:=all a
      simp only[mem_insert,mem_union]at slots
      rcases slots with rfl|rfl|rfl|hs|ht'
      · simp[B]
      · simp[B]
      · simp[B]
      · simp[B,hs]
      exact (t_ind ht ht' ((G.mem_neighborFinset _ _).mp ha)).elim
    have d:=high t (xt t ht).ne.symm (fun e=>hy.2.2 (e ▸ ht)) tz
    exact eq_of_subset_of_card_le sub (by rw[card_neighborFinset_eq_degree]; omega)
  obtain ⟨u,hu,v,hv,uv⟩:=one_lt_card.mp (show 1 < T.card from h.two)
  obtain ⟨t,ht,tz⟩:∃ t ∈ T,t ≠ z:=by
    by_cases e:u=z
    · exact ⟨v,hv,e ▸ uv.symm⟩
    exact ⟨u,hu,e⟩
  have tzedge:G.Adj t z:=(G.mem_neighborFinset _ _).mp (by rw[saturate t ht tz]; simp[B])
  have zT:z ∉ T:=fun hz=>t_ind ht hz tzedge
  have dz:=high t (xt t ht).ne.symm (fun e=>hy.2.2 (e ▸ ht)) tz
  have eqsz:G.degree t=B.card:=by rw[← card_neighborFinset_eq_degree,saturate t ht tz]
  have zS:z ∉ S:=by
    intro hz
    have le:B.card≤ S.card+2:=by
      have hb:B=insert x (insert y S):=by simp[B,hz]
      rw[hb]
      have:=card_insert_le x (insert y S)
      have:=card_insert_le y S
      omega
    omega
  have z_all (a:V) (ha:a ∈ T):G.Adj z a:=by
    apply Adj.symm
    apply (G.mem_neighborFinset _ _).mp
    rw[saturate a ha (fun e=>zT (e ▸ ha))]
    simp[B]
  have z_out:z ∉ insert x (S ∪ T):=by simp[zx,zS,zT]
  have rb:=h.right_neighbors z_out zy
  have eq:G.neighborFinset z ∩ T=T:=inter_eq_right.mpr
    (fun a ha=>(G.mem_neighborFinset _ _).mpr (z_all a ha))
  rw[eq]at rb
  obtain ⟨s,hs⟩:=card_pos.mp (show 0 < S.card by have:=h.two; omega)
  have sx:x ≠ s:=fun e=>h.freshS (e ▸ hs)
  have sy:y ≠ s:=fun e=>hy.2.1 (e ▸ hs)
  have sT:=Finset.disjoint_left.mp h.disjoint hs
  have st (a:V) (ha:a ∈ T):=h.edges s (mem_insert_of_mem hs) a ha
  have ss (b:V) (yb:y ≠ b) (xb:x ≠ b) (be:∀ t ∈ T,G.Adj b t) :=
    _z73 no2 hy.1 sy yb sx xb hy.2.2 h.two xt st be
  have neighbors:G.neighborFinset s ⊆ T:=by
    intro b hb
    have sb:=(G.mem_neighborFinset _ _).mp hb
    have slots:=all b
    simp only[mem_insert,mem_union]at slots
    rcases slots with rfl|rfl|rfl|bs|bt
    · exact (sT (nx ▸ (G.mem_neighborFinset _ _).mpr sb.symm)).elim
    · exact (sT (ny ▸ (G.mem_neighborFinset _ _).mpr sb.symm)).elim
    · exact (ss _ zy.symm zx.symm z_all sb).elim
    · exact (ss _ (fun e=>hy.2.1 (e ▸ bs)) (fun e=>h.freshS (e ▸ bs))
        (h.edges _ (mem_insert_of_mem bs)) sb).elim
    exact bt
  have ds:=high s sx.symm sy.symm (fun e=>zS (e ▸ hs))
  have le:=card_le_card neighbors
  rw[card_neighborFinset_eq_degree]at le
  omega
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
omit [Fintype V] in
theorem BicliqueCore.restrict_parts {x:V} {S T U R:Finset V} (h:BicliqueCore G x S T)
    (us:U ⊆ S) (rt:R ⊆ T):BicliqueCore G x U R :=
  ⟨fun hx=>h.freshS (us hx),fun hx=>h.freshT (rt hx),h.disjoint.mono us rt,
    fun _ ha _ hb=>h.edges _ (insert_subset_insert _ us ha) _ (rt hb)⟩
omit [Fintype V] in
theorem EligibleBiclique.shrink {x y:V} {S T U R:Finset V}
    (h:EligibleBiclique G x y S T) (us:U ⊆ S) (rt:R ⊆ T)
    (room:U.card < R.card) (size:2≤ R.card):EligibleBiclique G x y U R :=
  ⟨h.toBicliqueCore.restrict_parts us rt,
    fun hy=>h.outside (insert_subset_insert _ (union_subset_union us rt) hy),size,room⟩
omit [Fintype V] in
theorem _z238 {x y s t:V} {S T:Finset V} (h:EligibleBiclique G x y S T)
    (hs:s ∈ S) (ht:t ∈ T) (tight:T.card=S.card+1) (size:3≤ T.card) :
    EligibleBiclique G x y (S.erase s) (T.erase t):=by
  apply h.shrink (erase_subset ..) (erase_subset ..)
  · rw[card_erase_of_mem hs,card_erase_of_mem ht]; omega
  · rw[card_erase_of_mem ht]; omega
omit [Fintype V] in
theorem _z235 {x y t:V} {S T:Finset V} (h:EligibleBiclique G x y S T)
    (ht:t ∈ T) (slack:S.card+2≤ T.card) (size:3≤ T.card) :
    EligibleBiclique G x y S (T.erase t):=by
  apply h.shrink Subset.rfl (erase_subset ..)
  · rw[card_erase_of_mem ht]; omega
  · rw[card_erase_of_mem ht]; omega
theorem _z49 [DecidableRel G.Adj] {x w t:V} {T U:Finset V}
    (neighbors:G.neighborFinset x=T) (out:w ∉ insert x (U ∪ T.erase t)) (wt:w ≠ t) :
    ¬ insert x U ⊆ G.neighborFinset w:=by
  intro all
  have edge:=(G.mem_neighborFinset _ _).mp (all (mem_insert_self ..))
  have inside:w ∈ T:=neighbors ▸ (G.mem_neighborFinset _ _).mpr edge.symm
  exact out (mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨wt,inside⟩)))
theorem _z70 [DecidableRel G.Adj] {x y w s t:V} {S T:Finset V}
    (h:EligibleBiclique G x y S T) (hs:s ∈ S) (ht:t ∈ T)
    (tight:T.card=S.card+1) (size:3≤ T.card) (neighbors:G.neighborFinset x=T)
    (out:w ∉ insert x (S.erase s ∪ T.erase t)) (wy:w ≠ y) (wt:w ≠ t)
    (no1:_z245 G x y) (no2:_z241 G x y) :
    let A:=G.neighborFinset w ∩ insert x (S.erase s ∪ T.erase t)
    A.card≤ (S.erase s).card+1 ∧
      (A.card=(S.erase s).card+1 → ∃ v ∈ T.erase t,G.Adj w v):=by
  have modif:=_z238 h hs ht tight size
  apply _z69 modif.toBicliqueCore modif.outside out wy no1 no2
  · have bound:=card_le_card (inter_subset_right (s₁:=G.neighborFinset w) (s₂:=T.erase t))
    rw[card_erase_of_mem ht]at bound
    rw[card_erase_of_mem hs]
    omega
  · exact _z49 neighbors out wt
theorem _z78 [DecidableRel G.Adj] {x y w t:V} {S T:Finset V}
    (h:OptimalBiclique G x y S T) (ht:t ∈ T)
    (slack:S.card+2≤ T.card) (size:3≤ T.card) (neighbors:G.neighborFinset x=T)
    (out:w ∉ insert x (S ∪ T.erase t)) (wy:w ≠ y) (wt:w ≠ t)
    (no1:_z245 G x y) (no2:_z241 G x y) :
    let A:=G.neighborFinset w ∩ insert x (S ∪ T.erase t)
    A.card≤ S.card+1 ∧ (A.card=S.card+1 → ∃ v ∈ T.erase t,G.Adj w v):=by
  have modif:=_z235 h.toEligibleBiclique ht slack size
  apply _z69 modif.toBicliqueCore modif.outside out wy no1 no2
  · have outsideOld:w ∉ insert x (S ∪ T):=by simpa[wt] using out
    apply le_trans (card_le_card (inter_subset_inter_left (erase_subset t T)))
    exact h.right_neighbors outsideOld wy
  · exact _z49 neighbors out wt
end DeanRootCores
namespace DeanRootCores
open SimpleGraph DeanBlocks DeanSeparations DeanPolygons DeanProgressions Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z138 {k:ℕ} {x y w:V} {S T U:Finset V}
    (c:EligibleBiclique G x y S T) (ny:G.neighborFinset y=T)
    (small:S.card+2≤ k) (hw:w ∈ U) (two:IsTwoConn G)
    (outside:∀ a ∈ _z302 G U w,a ∉ insert x (S ∪ T) ∧ a ≠ y)
    (boundary:∀ a ∈ _z302 G U w,∀ b ∉ _z302 G U w,G.Adj a b → b ∈ S)
    (dw:k≤ G.degree w)
    (high:∀ a b,a ∈ _z302 G U w → b ∈ _z302 G U w → a ≠ b → k≤ G.degree a ∨ k≤ G.degree b)
    (ih:_z220 V k):_z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  let Q:=_z302 G U w
  have wQ:w ∈ Q:=_z186 hw
  have hQ {v:V} (hv:v ∈ Q):v ≠ x ∧ v ∉ S ∧ v ∉ T:=by simpa using (outside _ hv).1
  have xq:x ∉ Q:=fun h=>(hQ h).1 rfl
  have yq:y ∉ Q:=fun h=>(outside _ h).2 rfl
  have qs:Disjoint Q S:=Finset.disjoint_left.mpr (fun _ h=>(hQ h).2.1)
  obtain ⟨s,hs,first,other⟩:=_z154 wQ xq c.freshS two boundary
  obtain ⟨_,_,u,hu,_⟩:=id other
  have ss:2≤ S.card:=one_lt_card.mpr ⟨u,(mem_erase.mp hu).2,s,hs,(mem_erase.mp hu).1⟩
  have qsz:2≤ Q.card:=by
    have sub:G.neighborFinset w ⊆ Q ∪ S:=by
      intro v hv
      by_cases vq:v ∈ Q
      · exact mem_union_left _ vq
      exact mem_union_right _ (boundary w wQ v vq ((G.mem_neighborFinset _ _).mp hv))
    have le:=(card_le_card sub).trans (card_union_le ..)
    rw[card_neighborFinset_eq_degree]at le
    omega
  have hy:=c.outside
  simp only[mem_insert,mem_union,not_or]at hy
  have lt:Q.card+2 < Fintype.card V:=by
    have sq:=fun (h:s ∈ Q)=>(hQ h).2.1 hs
    have h:=card_le_univ (insert y (insert x (insert s Q)))
    rw[card_insert_of_notMem (by simp[hy.1,show y ≠ s from fun e=>hy.2.1 (e ▸ hs),yq]),
      card_insert_of_notMem (by simp[show x ≠ s from fun e=>c.freshS (e ▸ hs),xq]),
      card_insert_of_notMem sq]at h
    omega
  let j:=k-(S.card-2)
  have jpos:2≤ j:=by dsimp[j]; omega
  have fam:=_z91 ss (by omega) hw two qs hs boundary first other qsz lt high ih
  obtain ⟨t,ht⟩:=card_pos.mp (show 0 < T.card by have:=c.two; omega)
  let A:=S.erase s
  let R:=T.erase t
  let K:=insert x (A ∪ R)
  have cr:=c.toBicliqueCore.restrict_parts (erase_subset s S) (erase_subset t T)
  have ac:(S.erase s).card=S.card-1:=card_erase_of_mem hs
  have rc:(T.erase t).card=T.card-1:=card_erase_of_mem ht
  have room:=c.room
  have st:=c.edges s (mem_insert_of_mem hs) t ht
  have yt:=(G.mem_neighborFinset _ _).mp (show t ∈ G.neighborFinset y by rwa[ny])
  have tail:_z303 G {a | a=s ∨ a=t ∨ a=y} s y 2:=by
    refine ⟨yt.symm.toWalk.cons st,?_,rfl,?_⟩
    · apply Walk.IsPath.cons (by simp[yt.ne.symm])
      simp[Adj.toWalk,st.ne,show s ≠ y from fun e=>hy.2.1 (e ▸ hs)]
    · intro a ha
      simpa[Adj.toWalk] using ha
  have ksub:K ⊆ insert x (S ∪ T) :=
    insert_subset_insert _ (union_subset_union (erase_subset ..) (erase_subset ..))
  have sk:s ∉ K:=by
    simp[K,A,R,show s ≠ x from fun e=>c.freshS (e ▸ hs),Finset.disjoint_left.mp c.disjoint hs]
  have tk:t ∉ K:=by
    simp[K,A,R,show t ≠ x from fun e=>c.freshT (e ▸ ht),Finset.disjoint_right.mp c.disjoint ht]
  have yk:y ∉ K:=fun h=>c.outside (ksub h)
  have fam' : _z269 (_z294 (_z253 G Q (S.erase s) {s}) (.inr 0) (.inr 1) Set.univ)
      (j-2+1):=by simpa only [show j-2+1=j-1 by omega] using fam
  have all:=_z110 (K:=K) (h:=S.card-2) (b:=2) (e:=2) qs hs tail (by
    intro u hu
    have us:=(mem_erase.mp hu).2
    constructor
    · intro a ha hit
      rcases hit with rfl|rfl|rfl
      · rfl
      · rcases ha with q|rfl|e
        · exact ((hQ q).2.2 ht).elim
        · exact (Finset.disjoint_left.mp c.disjoint us ht).elim
        · exact e
      rcases ha with q|rfl|e
      · exact (yq q).elim
      · exact (hy.2.1 us).elim
      · exact e
    · intro a ha hit
      rcases hit with (q|rfl|rfl)|(rfl|rfl|rfl)
      · exact ((outside _ q).1 (ksub ha)).elim
      · rfl
      · exact (sk ha).elim
      · exact (sk ha).elim
      · exact (tk ha).elim
      · exact (yk ha).elim) (Or.inr rfl) (fun u hu i hi=>by
        simpa only [Nat.add_comm 2] using cr.even_paths hu (i:=i) (by omega) (by omega)) fam'
  convert all using 1
  dsimp[j]
  omega
end DeanRootCores
namespace DeanRootCores
open SimpleGraph DeanBlocks DeanSeparations DeanProgressions DeanPolygons Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
def _z131 (G:SimpleGraph V) [DecidableRel G.Adj] (x y z t:V) (A R:Finset V):Prop :=
  ∃ S T,OptimalBiclique G x y S T ∧ G.neighborFinset x=T ∧ G.neighborFinset y=T ∧
    t ∈ T ∧ 3≤ T.card ∧ R=T.erase t ∧
    ((T.card=S.card+1 ∧ ∃ s ∈ S,A=S.erase s) ∨ (S.card+2≤ T.card ∧ A=S)) ∧
    ∃ b w,G.Adj t b ∧ w ∈ _z302 G (insert x (S ∪ T))ᶜ b ∧ w ≠ y ∧ w ≠ z
def _z158 (G:SimpleGraph V) [DecidableRel G.Adj] (x y z:V):Prop :=
  ∃ S T t,EligibleBiclique G x y S T ∧ _z131 G x y z t S T ∧
    let K:=insert x (S ∪ T)
    t ∉ K ∧ G.Adj y t ∧ (∀ a ∉ K,G.Adj y a → a=t) ∧
    2≤ (_z302 G Kᶜ y \ {y,z}).card ∧
    ∀ w ∉ K,w ≠ y → w ≠ t →
      let A:=G.neighborFinset w ∩ K
      A.card≤ S.card+1 ∧ (A.card=S.card+1 → ∃ a ∈ T,G.Adj w a)
theorem _z4 {k:ℕ} {x y z:V} {S T:Finset V}
    (hk:3≤ k) (n:k+2≤ Fintype.card V) (c:OptimalBiclique G x y S T)
    (no1:_z245 G x y) (no2:_z241 G x y) (two:IsTwoConn G)
    (nx:G.neighborFinset x=T) (ny:G.neighborFinset y=T)
    (zx:z ≠ x) (zy:z ≠ y) (yz:¬ G.Adj y z)
    (high:∀ v,v ≠ x → v ≠ y → v ≠ z → k≤ G.degree v) (ih:_z220 V k) :
    _z269 (_z294 G x y Set.univ) (k-1) ∨ _z158 G x y z:=by
  classical
  let K:=insert x (S ∪ T)
  have yK:=c.outside
  have xy:x ≠ y:=fun eq=>yK (mem_insert.mpr (Or.inl eq.symm))
  have yn (t:V) (ht:t ∈ T):=(G.mem_neighborFinset _ _).mp (ny ▸ ht)
  have pair (u v:V) (ux:u ≠ x) (uy:u ≠ y) (vx:v ≠ x) (vy:v ≠ y) (uv:u ≠ v) :
      k≤ G.degree u ∨ k≤ G.degree v:=by
    by_cases uz:u=z
    · exact Or.inr (high v vx vy (fun e=>uv (uz.trans e.symm)))
    exact Or.inl (high u ux uy uz)
  by_cases narrow:T.card=2
  · obtain ⟨u,v,uv,eq⟩:=card_eq_two.mp narrow
    by_cases smallN:Fintype.card V < 6
    · obtain rfl:k=3:=by omega
      exact Or.inl (_z180 (by omega) xy uv (nx.trans eq) (ny.trans eq) two)
    exact Or.inl (_z137 (by omega) xy uv (nx.trans eq) (ny.trans eq) two.1 two.2 pair
      (fun B _ a b lt ne sz con cut=>ih B a b k lt (by omega) le_rfl ne sz ⟨con,cut⟩))
  by_cases small:S.card+3≤ k
  · obtain ⟨w,wK,wy,wz⟩:=_z8 (by omega) c small no1 no2 nx ny zx zy high
    let U:=(insert y K)ᶜ
    have hw:w ∈ U:=mem_compl.mpr (fun hit=>(mem_insert.mp hit).elim wy wK)
    let Q:=_z302 G U w
    have out {a:V} (h:a ∈ Q):a ∉ K ∧ a ≠ y:=by
      have:=mem_compl.mp (_z221 h)
      exact ⟨fun h'=>this (mem_insert_of_mem h'),fun eq=>this (mem_insert.mpr (Or.inl eq))⟩
    have ax {a:V} (h:a ∈ Q):a ≠ x:=fun eq=>(out h).1 (mem_insert.mpr (Or.inl eq))
    by_cases touch:∃ b ∈ Q,∃ t ∈ T,G.Adj t b
    · obtain ⟨b,hb,t,ht,tb⟩:=touch
      have wt:w ∈ _z302 G Kᶜ b:=by
        obtain ⟨_,p,seen⟩:=_z195.mp hb
        refine _z195.mpr ⟨mem_compl.mpr wK,p.reverse,?_⟩
        intro a ha
        have hu:=mem_compl.mp (seen a (by simpa using ha))
        exact mem_compl.mpr (fun h=>hu (mem_insert_of_mem h))
      have yt:=yn t ht
      have szT:3≤ T.card:=by have:=c.two; omega
      have finishModification (A:Finset V) (sub:A ⊆ S) (elig:EligibleBiclique G x y A (T.erase t))
          (removed:(T.card=S.card+1 ∧ ∃ s ∈ S,A=S.erase s) ∨ (S.card+2≤ T.card ∧ A=S))
          (extBound:∀ v ∉ insert x (A ∪ T.erase t),v ≠ y → v ≠ t →
            let Z:=G.neighborFinset v ∩ insert x (A ∪ T.erase t)
            Z.card≤ A.card+1 ∧ (Z.card=A.card+1 → ∃ a ∈ T.erase t,G.Adj v a)) :
          _z158 G x y z:=by
        let K':=insert x (A ∪ T.erase t)
        have tK:t ∉ K':=by
          simp[K',show t ≠ x from fun e=>c.freshT (e ▸ ht),
            show t ∉ A from fun h=>Finset.disjoint_left.mp c.disjoint (sub h) ht]
        have old:t ∈ K:=mem_insert_of_mem (mem_union_right S ht)
        have shrunk:K' ⊆ K:=insert_subset_insert _ (union_subset_union sub (erase_subset ..))
        refine ⟨A,T.erase t,t,elig,⟨S,T,c,nx,ny,ht,szT,rfl,removed,b,w,tb,wt,wy,wz⟩,tK,yt,?_,_z67 shrunk yK tK old yt yz tb wt wy wz,extBound⟩
        intro a outside ya
        have at':=ny ▸ (G.mem_neighborFinset _ _).mpr ya
        by_contra ne
        exact outside (mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨ne,at'⟩)))
      have room:=c.room
      by_cases tight:T.card=S.card+1
      · obtain ⟨s,hs⟩:=card_pos.mp (show 0 < S.card by omega)
        exact Or.inr (finishModification _ (erase_subset s S) (_z238 c.toEligibleBiclique hs ht tight szT)
          (Or.inl ⟨tight,s,hs,rfl⟩) (fun _ out wy wt=>_z70 c.toEligibleBiclique hs ht tight szT nx out wy wt no1 no2))
      have slack:S.card+2≤ T.card:=by omega
      exact Or.inr (finishModification _ Subset.rfl (_z235 c.toEligibleBiclique ht slack szT)
        (Or.inr ⟨slack,rfl⟩) (fun _ out wy wt=>_z78 c ht slack szT nx out wy wt no1 no2))
    · left
      apply _z138 c.toEligibleBiclique ny (by omega) hw two (fun _ h=>out h) _
        (high w (ax (_z186 hw)) wy wz)
        (fun a b ha hb=>pair a b (ax ha) (out ha).2 (ax hb) (out hb).2) ih
      intro a ha b hb ab
      have bk:b ∈ K:=by
        by_contra no
        have by' : b ≠ y:=by
          rintro rfl
          exact (out ha).1 (mem_insert_of_mem (mem_union_right _ (ny ▸ (G.mem_neighborFinset _ _).mpr ab.symm)))
        exact _z148 ha (show b ∈ U by simp[U,by',no]) hb ab
      rcases mem_insert.mp bk with rfl|h
      · exact ((out ha).1 (mem_insert_of_mem (mem_union_right _ (nx ▸ (G.mem_neighborFinset _ _).mpr ab.symm)))).elim
      exact (mem_union.mp h).resolve_right (fun ht=>touch ⟨a,ha,b,ht,ab.symm⟩)
  · left
    obtain ⟨t,ht⟩:=card_pos.mp (show 0 < T.card by have:=c.two; omega)
    refine ⟨2,2,Or.inr rfl,fun i hi=>?_⟩
    have room:=c.room
    obtain ⟨p,hp,len,seen⟩:=c.odd_paths ht (i:=i) (by omega) (by omega)
    have fresh:y ∉ p.reverse.support:=by
      rw[Walk.support_reverse,List.mem_reverse]
      exact fun h=>yK (seen y h)
    let q:=(p.reverse.cons (yn t ht)).reverse
    have simple:q.IsPath:=(hp.reverse.cons fresh).reverse
    refine ⟨q,simple,?_,by simp⟩
    simp only[q,Walk.length_reverse,Walk.length_cons,len]
    omega
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V] in
theorem _z29 {x y:V} {T:Finset V}
    (lower:G.neighborFinset y ⊆ T) (upper:T ⊆ G.neighborFinset x)
    (order:G.degree x≤ G.degree y) :
    G.neighborFinset x=T ∧ G.neighborFinset y=T:=by
  have le:(G.neighborFinset x).card≤ (G.neighborFinset y).card:=by
    simpa only [card_neighborFinset_eq_degree] using order
  exact ⟨(eq_of_subset_of_card_le upper (le.trans (card_le_card lower))).symm,
    eq_of_subset_of_card_le lower ((card_le_card upper).trans le)⟩
theorem _z86 {x y:V} {T:Finset V} (c:CliqueCore G x T)
    (xy:¬ G.Adj x y) (inside:G.neighborFinset y ⊆ insert x T)
    (order:G.degree x≤ G.degree y) :
    G.neighborFinset x=T ∧ G.neighborFinset y=T:=by
  apply _z29 _ _ order
  · intro a ha
    exact (mem_insert.mp (inside ha)).resolve_left (fun eq =>
      xy ((G.mem_neighborFinset _ _).mp (eq ▸ ha)).symm)
  · intro a ha
    exact (G.mem_neighborFinset _ _).mpr (c.edges _ ha)
theorem _z56 {x y:V} {S T:Finset V}
    (c:EligibleBiclique G x y S T) (no1:_z245 G y x) (xy:¬ G.Adj x y)
    (inside:G.neighborFinset y ⊆ insert x (S ∪ T)) (order:G.degree x≤ G.degree y) :
    G.neighborFinset x=T ∧ G.neighborFinset y=T:=by
  have upper:T ⊆ G.neighborFinset x:=fun a ha =>
    (G.mem_neighborFinset _ _).mpr (c.edges _ (mem_insert_self ..) a ha)
  have support (a:V) (ha:a ∈ G.neighborFinset y):a ∈ S ∨ a ∈ T :=
    mem_union.mp ((mem_insert.mp (inside ha)).resolve_left (fun eq =>
      xy ((G.mem_neighborFinset _ _).mp (eq ▸ ha)).symm))
  apply _z29 _ upper order
  intro s hsy
  obtain hs|hs:=support s hsy
  · exfalso
    have nsub:G.neighborFinset y ⊆ S:=by
      intro a hay
      obtain ha|ha:=support a hay
      · exact ha
      have yx:=fun (eq:x=y)=>c.outside (mem_insert.mpr (Or.inl eq.symm))
      exact (_z254 no1 yx (fun e=>c.freshS (e ▸ hs)) (fun e=>c.freshT (e ▸ ha))
        ((G.mem_neighborFinset _ _).mp hsy) ((G.mem_neighborFinset _ _).mp hay)
        (c.edges s (mem_insert_of_mem hs) a ha)).elim
    have low:=card_le_card nsub
    have hi:=card_le_card upper
    rw[card_neighborFinset_eq_degree]at low hi
    have lt:=c.room
    omega
  exact hs
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z92 {k:ℕ} {x y z:V} {T:Finset V}
    (n:k+2≤ Fintype.card V) (xy:x ≠ y) (miss:¬ G.Adj x y) (pref:_z211 G x y z)
    (c:CliqueCore G x T) (hy:y ∉ insert x T) (size:2≤ T.card) (small:T.card < k-1)
    (single:_z302 G (insert x T)ᶜ y={y}) (two:IsTwoConn G) (dy:2≤ G.degree y)
    (high:∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ G.degree u ∨ k≤ G.degree v)
    (ih:_z220 V k):_z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  have inside:=_z23 hy single
  have yt {v:V} (hv:v ∈ G.neighborFinset y):v ∈ T :=
    (mem_insert.mp (inside hv)).resolve_left (fun e=>miss ((G.mem_neighborFinset _ _).mp (e ▸ hv)).symm)
  obtain ⟨a,ha,b,hb,ab⟩:=one_lt_card.mp (show 1 < (G.neighborFinset y).card by
    rw[card_neighborFinset_eq_degree]; omega)
  have fx:¬ _z245 G x y:=fun h=>h ⟨_,c,hy,size⟩
  have fy:¬ _z245 G y x:=fun h=>h ⟨{a,b},
    _z266 ((G.mem_neighborFinset _ _).mp ha) ((G.mem_neighborFinset _ _).mp hb) (c.clique (yt ha) (yt hb) ab),
    by simp[xy,show x ≠ a from fun e=>c.fresh (e ▸ yt ha),show x ≠ b from fun e=>c.fresh (e ▸ yt hb)],
    by rw[card_pair ab]⟩
  have order:=pref.2.1 (by simp[_z287,fx,fy])
  obtain ⟨nx,ny⟩:=_z86 c miss inside order
  exact _z34 xy c nx ny two n size small high ih
theorem _z22 {k:ℕ} {x y z a b:V} {T:Finset V}
    (hk:4≤ k) (n:k+2≤ Fintype.card V) (xy:x ≠ y) (miss:¬ G.Adj x y)
    (pref:_z211 G x y z) (no1:_z245 G x y) (c:DoubleCore G x a b T)
    (hy:y ∉ insert x (insert a (insert b T))) (size:2≤ T.card)
    (single:_z302 G (insert x (insert a (insert b T)))ᶜ y={y}) (two:IsTwoConn G) (dy:2≤ G.degree y)
    (high:∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ G.degree u ∨ k≤ G.degree v)
    (ih:_z220 V k):_z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  have dx:¬ _z241 G x y:=fun h=>h ⟨a,b,T,c,hy,size⟩
  have rank:_z287 G x y=2:=by simp[_z287,no1,dx]
  have next:2≤ _z287 G y x:=rank ▸ pref.1
  have noY:_z245 G y x:=by
    by_contra l
    simp[_z287,l]at next
  have ny:=_z38 c hy noY miss dy (_z23 hy single)
  have ya:G.Adj y a:=(G.mem_neighborFinset _ _).mp (by rw[ny]; simp)
  have yb:G.Adj y b:=(G.mem_neighborFinset _ _).mp (by rw[ny]; simp)
  have yT:y ∉ T:=fun h=>hy (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h)))
  have dy' : ¬ _z241 G y x:=fun h=>h ⟨a,b,T,⟨ya,yb,c.uv,yT,c.left,c.right⟩,
    by simp[xy,c.xu.ne,c.xv.ne,c.fresh],size⟩
  have order:=pref.2.1 (rank.trans (by simp[_z287,noY,dy']))
  exact _z137 (by omega) xy c.uv (_z82 c ny order) ny two.1 two.2 high
    (fun B _ u v lt ne sz con cut=>ih B u v k lt (by omega) le_rfl ne sz ⟨con,cut⟩)
theorem _z15 {k:ℕ} {x y z:V} {S T:Finset V}
    (hk:3≤ k) (n:k+2≤ Fintype.card V) (miss:¬ G.Adj x y) (pref:_z211 G x y z)
    (c:OptimalBiclique G x y S T) (no1:_z245 G x y) (no2:_z241 G x y)
    (single:_z302 G (insert x (S ∪ T))ᶜ y={y}) (two:IsTwoConn G)
    (zx:z ≠ x) (zy:z ≠ y) (yz:¬ G.Adj y z)
    (high:∀ v,v ≠ x → v ≠ y → v ≠ z → k≤ G.degree v) (ih:_z220 V k) :
    _z269 (_z294 G x y Set.univ) (k-1) ∨ _z158 G x y z:=by
  classical
  have rank:_z287 G x y=3:=by simp[_z287,no1,no2]
  have le:3≤ _z287 G y x:=rank ▸ pref.1
  have noY:_z245 G y x:=by
    by_contra low
    simp[_z287,low]at le
  have hi:_z287 G y x≤ 3:=by unfold _z287; split_ifs <;> decide
  have order:=pref.2.1 (by omega)
  obtain ⟨nx,ny⟩:=_z56 c.toEligibleBiclique noY miss
    (_z23 c.outside single) order
  exact _z4 hk n c no1 no2 two nx ny zx zy yz high ih
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
def _z199 (G:SimpleGraph V) [DecidableRel G.Adj] (x y z:V):Prop :=
  (∃ T,CliqueCore G x T ∧ y ∉ insert x T ∧ 2≤ T.card ∧
    _z302 G (insert x T)ᶜ y ≠ {y} ∧
    ∀ U,CliqueCore G x U → y ∉ insert x U → U.card≤ T.card) ∨
  (_z245 G x y ∧ ∃ a b T,DoubleCore G x a b T ∧ y ∉ insert x (insert a (insert b T)) ∧
    2≤ T.card ∧ _z302 G (insert x (insert a (insert b T)))ᶜ y ≠ {y} ∧
    ∀ i j U,DoubleCore G x i j U → y ∉ insert x (insert i (insert j U)) → U.card≤ T.card) ∨
  (_z245 G x y ∧ _z241 G x y ∧
    ((∃ S T,OptimalBiclique G x y S T ∧ _z302 G (insert x (S ∪ T))ᶜ y ≠ {y}) ∨
      _z158 G x y z))
theorem _z42 {k:ℕ} {x y z:V} (hk:4≤ k) (n:k+2≤ Fintype.card V)
    (xy:x ≠ y) (miss:¬ G.Adj x y) (pref:_z211 G x y z)
    (dx:2≤ G.degree x) (dy:2≤ G.degree y) (two:IsTwoConn G)
    (zx:z ≠ x) (zy:z ≠ y) (yz:¬ G.Adj y z)
    (high:∀ v,v ≠ x → v ≠ y → v ≠ z → k≤ G.degree v)
    (cliques:∀ T,CliqueCore G x T → y ∉ insert x T → T.card < k-1)
    (ih:_z220 V k) (no:¬ _z269 (_z294 G x y Set.univ) (k-1)) :
    _z199 G x y z:=by
  have pair (a b:V) (ax:a ≠ x) (ay:a ≠ y) (bx:b ≠ x) (by' : b ≠ y) (ab:a ≠ b) :
      k≤ G.degree a ∨ k≤ G.degree b:=by
    by_cases az:a=z
    · exact Or.inr (high b bx by' (fun eq=>ab (az.trans eq.symm)))
    exact Or.inl (high a ax ay az)
  rcases _z203 xy miss dx with ⟨_,T,c,hy,sz,opt⟩|⟨_,no1,a,b,T,c,hy,sz,opt⟩|⟨_,no1,no2,S,T,c⟩
  · exact Or.inl ⟨T,c,hy,sz,fun single=>no (_z92 n xy miss pref c hy sz
      (cliques T c hy) single two dy pair ih),opt⟩
  · exact Or.inr (Or.inl ⟨no1,a,b,T,c,hy,sz,fun single=>no (_z22 hk n xy miss pref
      no1 c hy sz single two dy pair ih),opt⟩)
  · refine Or.inr (Or.inr ⟨no1,no2,?_⟩)
    by_cases single:_z302 G (insert x (S ∪ T))ᶜ y={y}
    · exact Or.inr ((_z15 (by omega) n miss pref c no1 no2 single two zx zy yz high ih).resolve_left no)
    exact Or.inl ⟨S,T,c,single⟩
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z57 {k:ℕ} {x y z:V} (hk:3≤ k)
    (modif:_z158 G x y z) (zy:z ≠ y) (yz:¬ G.Adj y z)
    (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w)
    (two:IsTwoConn G) (ih:_z220 V k):_z269 (_z294 G x y Set.univ) (k-1):=by
  obtain ⟨S,T,t,c,orig,out,yt,only,sz,cap⟩:=modif
  let C:=_z302 G (insert x (S ∪ T))ᶜ y
  have yc:y ∈ C:=_z186 (mem_compl.mpr c.outside)
  have card:2≤ C.card:=sz.trans (card_le_card sdiff_subset)
  obtain ⟨_,T₀,_,nx,ny,told,_,eq,_⟩:=orig
  have root:G.neighborFinset x ⊆ insert t T:=by rw[nx,eq,insert_erase told]
  have toY (s:V) (hs:s ∈ T):G.Adj s y:=((G.mem_neighborFinset _ _).mp
    (ny ▸ (mem_erase.mp (show s ∈ T₀.erase t from eq ▸ hs)).2)).symm
  rcases _z102 yc zy (_z77 (mem_compl.mpr c.outside)) card with
    E|⟨hz,leaf,_,regular⟩
  · exact _z89 (by omega) c root out yt only sz cap E.some two high ih
  exact _z146 (by omega) c toY out yt only sz cap high hz yz leaf regular
theorem _z25 {k:ℕ} {x y z:V} (hk:4≤ k)
    (choices:_z199 G x y z) (pref:_z211 G x y z)
    (xy:¬ G.Adj x y) (xz:¬ G.Adj x z) (yz:¬ G.Adj y z) (zx:z ≠ x) (zy:z ≠ y)
    (cliques:∀ T,CliqueCore G x T → y ∉ insert x T → T.card < k-1)
    (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w) (dz:2≤ G.degree z)
    (two:IsTwoConn G) (ih:_z220 V k) (miss:¬ _z269 (_z294 G x y Set.univ) (k-1)) :
    _z245 G x y ∧ _z241 G x y ∧ ∃ s T,OptimalBiclique G x y {s} T ∧
      let C:=_z302 G (insert x ({s} ∪ T))ᶜ y
      Nonempty (ExteriorBlock G C y z) ∧ ∀ E:ExteriorBlock G C y z,
        (∀ w ∈ E.B,w ≠ E.f y → ∀ t ∈ T,¬ G.Adj t w) ∧
        (∃ w ∈ E.B,w ≠ E.f y ∧ G.Adj x w) ∧ ∃ w ∈ E.B,w ≠ E.f y ∧ G.Adj s w:=by
  classical
  rcases choices with ⟨T,c,hy,ts,nt,opt⟩|⟨no1,a,b,T,c,hy,ts,nt,opt⟩|⟨no1,no2,choice⟩
  · exact (miss (_z84 hk c hy ts (cliques T c hy) xz yz zy opt high dz nt two ih)).elim
  · exact (miss (_z88 hk c hy ts no1 xz yz zy (opt a b) high dz nt two ih)).elim
  obtain ⟨S,T,c,nt⟩|modif:=choice
  · let C:=_z302 G (insert x (S ∪ T))ᶜ y
    have yc:y ∈ C:=_z186 (mem_compl.mpr c.outside)
    have card:2≤ C.card:=by
      have lt:=card_lt_card (ssubset_of_subset_of_ne (singleton_subset_iff.mpr yc) nt.symm)
      rw[card_singleton]at lt
      omega
    have has:Nonempty (ExteriorBlock G C y z):=by
      rcases _z102 yc zy (_z77 (mem_compl.mpr c.outside)) card with
        ok|⟨hz,leaf,leafY,reg⟩
      · exact ok
      exact (miss (_z105 (by omega) (fun e=>by omega) c pref no1 no2 xy xz yz zx zy high dz two hz leaf leafY reg)).elim
    have mixed (E:ExteriorBlock G C y z):=(_z19 (by omega) c.toEligibleBiclique E
      (fun w wb free=>c.exterior_bound (mem_compl.mp (_z221 (E.sub wb)))
        (fun eq=>free (E.mark _ wb (Or.inl eq))) no1 no2) two high ih).resolve_left miss
    obtain ⟨s,eq⟩:=card_eq_one.mp (mixed has.some).1
    subst S
    refine ⟨no1,no2,s,T,c,has,fun E=>?_⟩
    obtain ⟨_,absent,root,w,wb,ne,t,ht,tw⟩:=mixed E
    exact ⟨absent,root,w,wb,ne,mem_singleton.mp ht ▸ tw⟩
  exact (miss (_z57 (by omega) modif zy yz high two ih)).elim
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations
variable {V:Type} [DecidableEq V] {G:SimpleGraph V}
theorem _z152 {C:Finset V} {y z:V} (yc:y ∈ C) (zy:z ≠ y)
    (sz:2≤ C.card) (con:(G.induce (C:Set V)).Connected)
    (many:∀ E:ExteriorBlock G C y z,2≤ E.P.card) :
    ∃ hz:z ∈ C,IsTwoConn (_z295 (G.induce (C:Set V)) ⟨y,yc⟩ ⟨z,hz⟩):=by
  classical
  let H:=G.induce (C:Set V)
  let Y:(C:Set V) := ⟨y,yc⟩
  let M:=univ.filter (fun w:(C:Set V)=>w.val=y ∨ w.val=z)
  have marked (v:(C:Set V)):v ∈ M ↔ v.val=y ∨ v.val=z:=by simp[M]
  have impossible (D:Finset (C:Set V)) (q:(C:Set V)) (qd:q ∈ D) (ds:2≤ D.card)
      (two:IsTwoConn (H.induce (D:Set (C:Set V)))) (proj:_z149 H D)
      (mark:∀ v ∈ D,v ∈ M → v=q)
      (bound:∀ v ∈ D,∀ w ∉ D,H.Adj v w → v=q):False:=by
    obtain ⟨E,ep,_⟩:=_z66 M marked D {q} (singleton_subset_iff.mpr qd)
      (by simp) (by rw[card_singleton]; omega) ds two proj
      (fun v hd hm=>mem_singleton.mpr (mark v hd hm))
      (fun v hd w hw e=>mem_singleton.mpr (bound v hd w hw e))
    have h:=many E
    simp[ep]at h
  have hz:z ∈ C:=by
    by_contra outside
    let f:H →g H.induce ((univ:Finset (C:Set V)):Set (C:Set V)) :=
      ⟨fun w=>⟨w,mem_univ _⟩,fun e=>e⟩
    have conn:(H.induce ((univ:Finset (C:Set V)):Set (C:Set V))).Connected :=
      @Connected.mk _ _ (fun u v=>(con u.val v.val).map f) ⟨f Y⟩
    obtain ⟨D,q,qd,ds,two,proj,mark,bound⟩:=_z135 (M:=M) (mem_univ Y)
      (by simpa using sz) conn ⟨id,mem_univ,fun _ _=>rfl,fun v hv=>(hv (mem_univ v)).elim⟩
      (fun w _ wm=>Subtype.ext (((marked w).mp wm).resolve_right (fun eq=>outside (eq ▸ w.property))))
      (fun _ _ w hw=>(hw (mem_univ w)).elim)
    exact impossible D q qd ds two proj mark bound
  let Z:(C:Set V) := ⟨z,hz⟩
  let F:=_z295 H Y Z
  have yz:Y ≠ Z:=fun eq=>zy (congrArg Subtype.val eq).symm
  refine ⟨hz,con.mono (_z272 H Y Z),?_⟩
  intro r
  let R:Set (C:Set V):={w | w ≠ r}
  let U:=(univ:Finset (C:Set V)).erase r
  have hit (a:(C:Set V)) (ar:a ≠ r):∃ w ∈ _z302 H U a,w ∈ M:=by
    by_contra! no
    obtain ⟨D,q,qd,ds,two,proj,mark,bound⟩:=_z150 ar con no
    exact impossible D q qd ds two proj mark bound
  have reach (a:R):∃ w:R,(w.val=Y ∨ w.val=Z) ∧ (F.induce R).Reachable a w:=by
    obtain ⟨w,wc,wm⟩:=hit a.val a.property
    obtain ⟨wu,p,stay⟩:=_z195.mp wc
    have wr:w ≠ r:=(mem_erase.mp wu).1
    have path:=(_z116 (U:=R) a.property wr).mpr ⟨p,fun v h=>(mem_erase.mp (stay v h)).1⟩
    exact ⟨⟨w,wr⟩,((marked w).mp wm).imp Subtype.ext Subtype.ext,path.mono (fun _ _ e=>Or.inl e)⟩
  have edge {u v:R} (hu:u.val=Y ∨ u.val=Z) (hv:v.val=Y ∨ v.val=Z) :
      (F.induce R).Reachable u v:=by
    rcases hu with uy|uz <;> rcases hv with vy|vz
    · exact (show u=v from Subtype.ext (uy.trans vy.symm)) ▸ Reachable.refl _
    · exact (show (F.induce R).Adj u v from (show F.Adj u.val v.val by rw[uy,vz]; exact _z169 H yz)).reachable
    · exact (show (F.induce R).Adj u v from (show F.Adj u.val v.val by rw[uz,vy]; exact (_z169 H yz).symm)).reachable
    · exact (show u=v from Subtype.ext (uz.trans vz.symm)) ▸ Reachable.refl _
  have nonempty:Nonempty R:=by
    by_cases eq:Y=r
    · exact ⟨⟨Z,fun h=>yz (eq.trans h.symm)⟩⟩
    exact ⟨⟨Y,eq⟩⟩
  refine @Connected.mk _ _ (fun a b=>?_) nonempty
  obtain ⟨u,hu,p⟩:=reach a
  obtain ⟨v,hv,q⟩:=reach b
  exact p.trans ((edge hu hv).trans q.symm)
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z43 {k:ℕ} {x y z s:V} {T:Finset V}
    (hk:2≤ k) (c:EligibleBiclique G x y {s} T) (two:IsTwoConn G)
    (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w) (ih:_z220 V k)
    (miss:¬ _z269 (_z294 G x y Set.univ) (k-1)) :
    ∃ w ∈ _z302 G (insert x ({s} ∪ T))ᶜ y,∃ t ∈ T,G.Adj t w:=by
  classical
  by_contra! absent
  let K:=insert x ({s} ∪ T)
  let C:=_z302 G Kᶜ y
  let D:=Cᶜ
  have yc:y ∈ C:=_z186 (mem_compl.mpr c.outside)
  have sub:K ⊆ D:=fun _ hk=>mem_compl.mpr (fun hc=>mem_compl.mp (_z221 hc) hk)
  have xd:x ∈ D:=sub (mem_insert_self ..)
  have sd:s ∈ D:=sub (mem_insert_of_mem (mem_union_left _ (mem_singleton_self _)))
  have xs:x ≠ s:=fun eq=>c.freshS (mem_singleton.mpr eq)
  have border (w:V) (wc:w ∈ C) (a:V) (ac:a ∉ C) (e:G.Adj w a):a=x ∨ a=s:=by
    have ak:a ∈ K:=by
      by_contra out
      exact _z148 wc (mem_compl.mpr out) ac e
    rcases mem_insert.mp ak with eq|m
    · exact Or.inl eq
    rcases mem_union.mp m with eq|at'
    · exact Or.inr (mem_singleton.mp eq)
    exact (absent w wc a at' e.symm).elim
  let X:(D:Set V) := ⟨x,xd⟩
  let S:(D:Set V) := ⟨s,sd⟩
  have aug:=_z258 two.1 two.2 (show X ≠ S from fun eq=>xs (congrArg Subtype.val eq)) (by
    intro a w e wd
    have wc:w ∈ C:=by simpa[D] using wd
    exact (border w wc a.val (mem_compl.mp a.property) e.symm).imp Subtype.ext Subtype.ext)
  have card:4≤ Fintype.card (D:Set V):=by
    have le:=card_le_card sub
    have eq:K.card=T.card+2:=by
      simp[K,c.freshT,xs,show s ∉ T from Finset.disjoint_left.mp c.disjoint (mem_singleton_self _),
        Nat.add_assoc]
    have:=c.two
    change 4≤ Fintype.card D
    rw[Fintype.card_coe]
    omega
  have lt:Fintype.card (D:Set V) < Fintype.card V:=Fintype.card_lt_of_injective_of_notMem
    Subtype.val Subtype.val_injective (b:=y) (fun ⟨a,e⟩=>mem_compl.mp a.property (e ▸ yc))
  have deg (a:(D:Set V)) (ax:a ≠ X) (as' : a ≠ S) (az:a.val ≠ z) :
      k≤ (G.induce (D:Set V)).degree a:=by
    have inside:G.neighborSet a.val ⊆ (D:Set V):=by
      intro w adj
      exact mem_compl.mpr (fun wc=>(border w wc _ (mem_compl.mp a.property)
        (show G.Adj a.val w from adj).symm).elim (fun eq=>ax (Subtype.ext eq)) (fun eq=>as' (Subtype.ext eq)))
    have eq:(G.induce (D:Set V)).degree a=G.degree a.val :=
      (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _)).trans (degree_induce_of_neighborSet_subset (v:=a) inside)
    rw[eq]
    exact high _ (fun eq=>ax (Subtype.ext eq)) (fun eq=>mem_compl.mp a.property (eq ▸ yc)) az
  obtain ⟨a,d,ds,run⟩:=ih (G.induce (D:Set V)) X S k lt hk le_rfl
    (fun eq=>xs (congrArg Subtype.val eq)) card aug (by
      intro u v ux us vx vs uv
      by_cases uz:u.val=z
      · exact Or.inr (deg v vx vs (fun vz=>uv (Subtype.ext (uz.trans vz.symm))))
      exact Or.inl (deg u ux us uz))
  have yx:y ≠ x:=fun eq=>c.outside (mem_insert.mpr (Or.inl eq))
  obtain ⟨p,avoid⟩:=(_z116 (U:={w | w ≠ x}) yx xs.symm).mp
    ((two.2 x) ⟨y,yx⟩ ⟨s,xs.symm⟩)
  obtain ⟨u,uc,b,bc,e,seen,q,stay⟩:=_z271 C yc (mem_compl.mp sd) p
  have bs:=(border u uc b bc e).resolve_left (avoid b seen)
  subst b
  let r:=q.toPath.val.reverse
  have outside (w:V) (h:w ∈ r.support):w ∈ C :=
    (stay w (q.support_toPath_subset_support (by simpa[r] using h))).1
  have tail:_z303 G {w | w=s ∨ w∈C} s y (r.length+1) :=
    ⟨r.cons e.symm,q.toPath.property.reverse.cons (fun h=>mem_compl.mp sd (outside s h)),rfl,
      fun w hw=>(List.mem_cons.mp hw).imp_right (outside w)⟩
  apply miss
  refine ⟨a+(r.length+1),d,ds,fun i hi=>?_⟩
  obtain ⟨q,hq,len,_⟩:=run i hi
  let f:G.induce (D:Set V) ↪g G:=Embedding.induce _
  have head:_z303 G (D:Set V) x s (a+d*i):=by
    refine ⟨q.map f.toHom,hq.map f.injective,(Walk.length_map f.toHom q).trans len,?_⟩
    intro w hw
    obtain ⟨t,_,rfl⟩:=List.mem_map.mp (show w ∈ q.support.map f.toHom from (Walk.support_map f.toHom q) ▸ hw)
    exact t.property
  obtain ⟨w,sp,len,_⟩:=_z267 head tail (fun w wd h=>h.resolve_right (mem_compl.mp wd))
  exact ⟨w,sp,by omega,by simp⟩
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z213 {A B:Type} {H:SimpleGraph A} {F:SimpleGraph B} (f:A → B)
    (step:∀ u v,H.Adj u v → F.Reachable (f u) (f v)) {a b:A} (p:H.Walk a b) :
    F.Reachable (f a) (f b):=by
  induction p with
  | nil=>exact Reachable.refl _
  | cons e _ ih=>exact (step _ _ e).trans ih
theorem _z93 {A B:Type} {H:SimpleGraph A} {F:SimpleGraph B}
    (h:H.Connected) (f:B ↪ A) (b:B) (inc:∀ u v,H.Adj (f u) (f v) → F.Adj u v)
    (access:∀ u v,H.Adj (f u) v → v ∉ Set.range f → F.Reachable u b):F.Connected:=by
  classical
  let g (a:A):=if ha:a ∈ Set.range f then ha.choose else b
  have fix (u:B):g (f u)=u:=by
    have ha:f u ∈ Set.range f := ⟨u,rfl⟩
    exact (dif_pos ha).trans (f.injective ha.choose_spec)
  have cross (u v:A) (hu:u ∈ Set.range f) (hv:v ∉ Set.range f) (e:H.Adj u v) :
      F.Reachable (g u) (g v):=by
    obtain ⟨u,rfl⟩:=hu
    rw[fix,show g v=b from dif_neg hv]
    exact access u v e hv
  have step (u v:A) (e:H.Adj u v):F.Reachable (g u) (g v):=by
    by_cases hu:u ∈ Set.range f <;> by_cases hv:v ∈ Set.range f
    · obtain ⟨u,rfl⟩:=hu
      obtain ⟨v,rfl⟩:=hv
      rw[fix,fix]
      exact (inc _ _ e).reachable
    · exact cross u v hu hv e
    · exact (cross v u hv hu e.symm).symm
    · rw[show g u=b from dif_neg hu,show g v=b from dif_neg hv]
  refine @Connected.mk _ _ (fun u v=>?_) ⟨b⟩
  obtain ⟨p⟩:=h (f u) (f v)
  simpa only [fix] using _z213 g step p
theorem _z58 {k:ℕ} {x y z s t:V} {T:Finset V}
    (hk:2≤ k) (c:EligibleBiclique G x y {s} T) (ht:t ∈ T) (ty:G.Adj t y)
    (hz:z ∈ _z302 G (insert x ({s} ∪ T))ᶜ y) (zy:z ≠ y)
    (all:∀ w ∈ _z302 G (insert x ({s} ∪ T))ᶜ y,∀ a ∈ T,G.Adj a w → w=y)
    (two:IsTwoConn G) (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w)
    (ih:_z220 V k):_z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  let K:=insert x ({s} ∪ T)
  let C:=_z302 G Kᶜ y
  let D:=insert y Cᶜ
  have yc:y ∈ C:=_z186 (mem_compl.mpr c.outside)
  have sub:K ⊆ D:=fun _ h=>mem_insert_of_mem (mem_compl.mpr (fun c=>mem_compl.mp (_z221 c) h))
  have xd:x ∈ D:=sub (mem_insert_self ..)
  have sd:s ∈ D:=sub (by simp[K])
  have td (a:V) (ha:a ∈ T):a ∈ D:=sub (mem_insert_of_mem (mem_union_right _ ha))
  have yd:y ∈ D:=mem_insert_self ..
  have zD:z ∉ D:=fun h=>(mem_insert.mp h).elim zy (fun e=>mem_compl.mp e hz)
  let X:(D:Set V) := ⟨x,xd⟩
  let Y:(D:Set V) := ⟨y,yd⟩
  let S:(D:Set V) := ⟨s,sd⟩
  let F:=_z295 (G.induce (D:Set V)) X Y
  have xy:X ≠ Y:=fun eq=>c.outside (mem_insert.mpr (Or.inl (congrArg Subtype.val eq).symm))
  have edge:=_z169 (G.induce (D:Set V)) xy
  have boundary (v:(D:Set V)) (w:V) (wd:w ∉ D) (e:G.Adj v.val w) :
      v=X ∨ v=Y ∨ v=S:=by
    have wc:w ∈ C:=by
      by_contra h
      exact wd (mem_insert_of_mem (mem_compl.mpr h))
    have wy:w ≠ y:=fun eq=>wd (eq ▸ yd)
    rcases mem_insert.mp v.property with vy|vc
    · exact Or.inr (Or.inl (Subtype.ext vy))
    have vk:v.val ∈ K:=by
      by_contra o
      exact _z148 wc (mem_compl.mpr o) (mem_compl.mp vc) e.symm
    rcases mem_insert.mp vk with eq|m
    · exact Or.inl (Subtype.ext eq)
    rcases mem_union.mp m with m|ht
    · exact Or.inr (Or.inr (Subtype.ext (mem_singleton.mp m)))
    exact (wy (all w wc _ ht e)).elim
  let A:(D:Set V) := ⟨t,td t ht⟩
  have atY:F.Adj A Y:=Or.inl ty
  have sa (a:V) (ha:a ∈ T):F.Adj S ⟨a,td a ha⟩:=Or.inl (c.edges s (by simp) a ha)
  have xa (a:V) (ha:a ∈ T):F.Adj X ⟨a,td a ha⟩:=Or.inl (c.edges x (mem_insert_self ..) a ha)
  have aug:IsTwoConn F:=by
    constructor
    · apply _z93 two.1 (Function.Embedding.subtype _) Y (fun _ _ e=>Or.inl e)
      intro v w e out
      rcases boundary v w (fun h=>out ⟨⟨w,h⟩,rfl⟩) e with eq|eq|eq
      · exact eq ▸ edge.reachable
      · exact eq ▸ Reachable.refl _
      exact eq ▸ (sa t ht).reachable.trans atY.reachable
    intro r
    let B:=F.induce {v | v ≠ r}
    let emb:{v:(D:Set V) // v ≠ r} ↪ {v:V // v ≠ r.val} :=
      ⟨fun w=>⟨w.val.val,fun e=>w.property (Subtype.ext e)⟩,fun _ _ e=>Subtype.ext (Subtype.ext (congrArg (fun v:{w:V // w ≠ r.val}=>v.val) e))⟩
    have applyBase (b:{v:(D:Set V) // v ≠ r})
        (access:∀ v:{v:(D:Set V) // v ≠ r},v.val=X ∨ v.val=Y ∨ v.val=S → B.Reachable v b) :
        B.Connected:=by
      apply _z93 (two.2 r.val) emb b (fun _ _ e=>Or.inl e)
      intro v w e out
      apply access v (boundary v.val w.val _ e)
      intro h
      exact out ⟨⟨⟨w.val,h⟩,fun eq=>w.property (congrArg Subtype.val eq)⟩,rfl⟩
    by_cases xr:X=r
    · have yr:Y ≠ r:=xr ▸ xy.symm
      have ar:A ≠ r:=xr ▸ (xa t ht).ne.symm
      apply applyBase ⟨Y,yr⟩
      intro v hv
      rcases hv with eq|eq|eq
      · exact (v.property (eq.trans xr)).elim
      · exact (show v=⟨Y,yr⟩ from Subtype.ext eq) ▸ Reachable.refl _
      have e:B.Adj v ⟨A,ar⟩:=(show F.Adj v.val A from eq ▸ sa t ht)
      exact e.reachable.trans (show B.Adj ⟨A,ar⟩ ⟨Y,yr⟩ from atY).reachable
    apply applyBase ⟨X,xr⟩
    intro v hv
    rcases hv with eq|eq|eq
    · exact (show v=⟨X,xr⟩ from Subtype.ext eq) ▸ Reachable.refl _
    · exact (show B.Adj v ⟨X,xr⟩ from (show F.Adj v.val X from eq ▸ edge.symm)).reachable
    obtain ⟨a,ha,ar⟩:∃ a ∈ T,a ≠ r.val:=by
      obtain ⟨a,ha,h⟩:=exists_mem_notMem_of_card_lt_card (s:={r.val}) (t:=T)
        (by rw[card_singleton]; have:=c.two; omega)
      exact ⟨a,ha,fun e=>h (mem_singleton.mpr e)⟩
    let U:{v:(D:Set V) // v ≠ r} := ⟨⟨a,td a ha⟩,fun e=>ar (congrArg Subtype.val e)⟩
    exact (show B.Adj v U from (show F.Adj v.val U.val from eq ▸ sa a ha)).reachable.trans
      (show B.Adj U ⟨X,xr⟩ from (xa a ha).symm).reachable
  have deg (v:(D:Set V)) (vx:v ≠ X) (vy:v ≠ Y) (vs:v ≠ S):k≤ (G.induce (D:Set V)).degree v:=by
    have nb:G.neighborSet v.val ⊆ (D:Set V):=by
      intro w e
      by_contra wd
      exact (boundary v w wd e).elim vx (fun h=>h.elim vy vs)
    have eq:(G.induce (D:Set V)).degree v=G.degree v.val :=
      (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _)).trans (degree_induce_of_neighborSet_subset (v:=v) nb)
    rw[eq]
    exact high _ (fun eq=>vx (Subtype.ext eq)) (fun eq=>vy (Subtype.ext eq)) (fun eq=>zD (eq ▸ v.property))
  have lt:Fintype.card (D:Set V) < Fintype.card V:=Fintype.card_lt_of_injective_of_notMem
    Subtype.val Subtype.val_injective (b:=z) (fun ⟨a,e⟩=>zD (e ▸ a.property))
  have large:4≤ Fintype.card (D:Set V):=by
    have lim:=card_le_card sub
    have xs:x ≠ s:=fun eq=>c.freshS (mem_singleton.mpr eq)
    have eq:K.card=T.card+2:=by
      simp[K,c.freshT,xs,show s ∉ T from Finset.disjoint_left.mp c.disjoint (mem_singleton_self _),Nat.add_assoc]
    have:=c.two
    change 4≤ Fintype.card D
    rw[Fintype.card_coe]
    omega
  obtain ⟨a,d,ds,run⟩:=ih (G.induce (D:Set V)) X Y k lt hk le_rfl xy large aug (by
    intro u v ux uy vx vy uv
    by_cases us:u=S
    · exact Or.inr (deg v vx vy (fun e=>uv (us.trans e.symm)))
    exact Or.inl (deg u ux uy us))
  let f:G.induce (D:Set V) ↪g G:=Embedding.induce _
  refine ⟨a,d,ds,fun i hi=>?_⟩
  obtain ⟨p,sp,len,_⟩:=run i hi
  exact ⟨p.map f.toHom,sp.map f.injective,(Walk.length_map f.toHom p).trans len,by simp⟩
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z133 {k:ℕ} {x y z s:V} {T:Finset V}
    (hk:4≤ k) (c:OptimalBiclique G x y {s} T) (no1:_z245 G x y) (no2:_z241 G x y)
    (E:ExteriorBlock G (_z302 G (insert x ({s} ∪ T))ᶜ y) y z)
    (missing:∀ w ∈ E.B,w ≠ E.f y → ∀ t ∈ T,¬ G.Adj t w)
    (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w)
    (ih:_z220 V k) (miss:¬ _z269 (_z294 G x y Set.univ) (k-1))
    {w t:V} (wc:w ∈ _z302 G (insert x ({s} ∪ T))ᶜ y) (ht:t ∈ T) (tw:G.Adj t w) :
    E.f w=E.f y:=by
  classical
  by_contra ne
  let K:=insert x ({s} ∪ T)
  let C:=_z302 G Kᶜ y
  have yc:y ∈ C:=_z186 (mem_compl.mpr c.outside)
  have dis:Disjoint C K:=Finset.disjoint_left.mpr (fun _ h=>mem_compl.mp (_z221 h))
  have con:(G.induce (C:Set V)).Connected:=_z77 (mem_compl.mpr c.outside)
  let b:=E.f y
  let a:=E.f w
  let A:(E.B:Set V) := ⟨a,E.image w wc⟩
  let B:(E.B:Set V) := ⟨b,E.image y yc⟩
  obtain ⟨pb,m,tail⟩:=E.tail yc con
  obtain ⟨q,stay⟩:=(_z116 (U:=(C:Set V)) wc (E.sub A.property)).mp
    (con ⟨w,wc⟩ ⟨a,E.sub A.property⟩)
  obtain ⟨n,⟨r,sr,len,supp⟩,port⟩:=E.approach q stay A.property
  have pa:=port (fun wb=>missing w wb (fun eq=>ne ((E.fix w wb).trans eq)) t ht tw)
  have ports:E.P={a,b}:=(eq_of_subset_of_card_le (insert_subset pa (singleton_subset_iff.mpr pb))
    (by rw[card_pair ne]; exact E.few)).symm
  have xk:x ∈ K:=mem_insert_self ..
  have border (u:V) (uc:u ∈ C) (v:V) (vc:v ∉ C) (e:G.Adj u v):v ∈ K:=by
    by_contra no
    exact _z148 uc (mem_compl.mpr no) vc e
  have loss (v:V) (vb:v ∈ E.B) (free:v ∉ E.P):(G.neighborFinset v ∩ K).card≤ 1:=by
    have bd:=c.exterior_bound (Finset.disjoint_left.mp dis (E.sub vb)) (fun eq=>free (E.mark _ vb (Or.inl eq))) no1 no2
    simp only[card_singleton]at bd
    change (G.neighborFinset v ∩ K).card≤ 1+1 ∧ _ at bd
    by_contra! gt
    obtain ⟨t,ht,e⟩:=bd.2 (by change (G.neighborFinset v ∩ K).card=1+1; omega)
    exact missing v vb (fun eq=>free (eq ▸ pb)) t ht e.symm
  have ord:=E.order_bound xk dis border loss high
  have small:Fintype.card (E.B:Set V) < Fintype.card V:=Fintype.card_lt_of_injective_of_notMem
    Subtype.val Subtype.val_injective (b:=x) (fun ⟨v,eq⟩=>Finset.disjoint_left.mp dis (E.sub v.property) ((congrArg (fun w:V=>w ∈ K) eq).mpr xk))
  have degree (v:(E.B:Set V)) (va:v ≠ A) (vb:v ≠ B):k-1≤ (G.induce (E.B:Set V)).degree v:=by
    have free:v.val ∉ E.P:=by
      rw[ports,mem_insert,mem_singleton]
      exact fun h=>h.elim (fun eq=>va (Subtype.ext eq)) (fun eq=>vb (Subtype.ext eq))
    have h:=high v.val (fun eq=>Finset.disjoint_left.mp dis (E.sub v.property) ((congrArg (fun w:V=>w ∈ K) eq).mpr xk))
      (fun eq=>free (E.mark _ v.property (Or.inl eq))) (fun eq=>free (E.mark _ v.property (Or.inr eq)))
    have sub:G.neighborFinset v.val \ E.B ⊆ G.neighborFinset v.val ∩ K:=by
      intro t ht
      obtain ⟨tn,tb⟩:=mem_sdiff.mp ht
      have adj:=(G.mem_neighborFinset _ _).mp tn
      by_cases tc:t ∈ C
      · exact (free (E.boundary _ v.property t tc tb adj)).elim
      exact mem_inter.mpr ⟨tn,border _ (E.sub v.property) t tc adj⟩
    have le:=(card_le_card sub).trans (loss _ v.property free)
    have sum:=card_sdiff_add_card_inter (G.neighborFinset v.val) E.B
    rw[card_neighborFinset_eq_degree]at sum
    have map:=congrArg Finset.card (G.map_neighborFinset_induce (s:=(E.B:Set V)) v)
    simp only[card_map,card_neighborFinset_eq_degree,Finset.toFinset_coe]at map
    have eq:(G.induce (E.B:Set V)).degree v=(G.neighborFinset v.val ∩ E.B).card :=
      (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _)).trans map
    omega
  have le:=_z272 (G.induce (E.B:Set V)) A B
  obtain ⟨h,d,step,run⟩:=ih (G.induce (E.B:Set V)) A B (k-1) small (by omega) (by omega)
    (fun eq=>ne (congrArg Subtype.val eq)) (by simpa using (show 4≤ E.B.card by omega))
    ⟨E.two.1.mono le,fun _=>(E.two.2 _).mono (fun _ _ e=>le e)⟩ (fun v _ va vb _ _ _=>Or.inl (degree v va vb))
  have tk:t ∈ K:=mem_insert_of_mem (mem_union_right _ ht)
  let U:Set V:={v | v ∈ C ∧ E.f v=a}
  have front:_z303 G (insert t U) t a (n+1) :=
    ⟨r.cons tw,sr.cons (fun h=>Finset.disjoint_left.mp dis (supp _ h).2.1 tk),by simp[len],
      fun v hv=>(List.mem_cons.mp hv).imp_right (fun h=>(supp _ h).2)⟩
  apply miss
  rw[show k-1=(k-3)+1+1 by omega]
  apply _z117 (s:=k-3) (t:=1) (a:=h+m) (b:=n+2) step (Or.inr rfl)
  intro i hi
  obtain ⟨p,sp,lp,_⟩:=run i (by omega)
  let f:G.induce (E.B:Set V) ↪g G:=Embedding.induce _
  have mid:_z303 G (E.B:Set V) a b (h+d*i):=by
    refine ⟨p.map f.toHom,sp.map f.injective,(Walk.length_map f.toHom p).trans lp,?_⟩
    intro v hv
    obtain ⟨s,_,rfl⟩:=List.mem_map.mp (show v ∈ p.support.map f.toHom from (Walk.support_map f.toHom p) ▸ hv)
    exact s.property
  let L:Set V:={v | v ∈ C ∧ E.f v=b}
  have finish:=_z267 mid tail (fun v vb hl=>(E.fix _ vb).symm.trans hl.2)
  refine ⟨a,(K:Set V) ∪ insert t U,(E.B:Set V) ∪ L,?_,by convert finish using 1; omega,?_⟩
  · intro v hv hl
    rcases hv with vk|eq|hu
    · exact (Finset.disjoint_left.mp dis (show v ∈ C from hl.elim (fun h=>E.sub h) (fun h=>h.1)) vk).elim
    · exact (Finset.disjoint_left.mp dis (show v ∈ C from hl.elim (fun h=>E.sub h) (fun h=>h.1)) (eq ▸ tk)).elim
    exact hl.elim (fun vb=>(E.fix _ vb).symm.trans hu.2) (fun h=>(ne (hu.2.symm.trans h.2)).elim)
  · intro j hj
    have head:=c.odd_paths ht (i:=j) (by rw[card_singleton]; omega) (by have:=c.two; omega)
    have combo:=_z267 head front (fun v vk vU=>vU.elim id (fun h=>(Finset.disjoint_left.mp dis h.1 vk).elim))
    convert combo using 1
    omega
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableRel G.Adj] in
theorem _z107 {D:Finset V} {s a b:V} (con:IsTwoConn (G.induce (D:Set V)))
    (ha:a ∈ D) (hb:b ∈ D) (ne:a ≠ b) (sa:G.Adj s a) (sb:G.Adj s b) :
    IsTwoConn (G.induce (insert s D:Finset V)):=by
  classical
  let F:=insert s D
  let f:G.induce (D:Set V) →g G.induce (F:Set V) :=
    ⟨fun w=>⟨w.val,mem_insert_of_mem w.property⟩,fun e=>e⟩
  let S:(F:Set V) := ⟨s,mem_insert_self ..⟩
  have reach (v:(F:Set V)):(G.induce (F:Set V)).Reachable S v:=by
    rcases mem_insert.mp v.property with vs|vd
    · have eq:v=S:=Subtype.ext vs
      exact eq ▸ Reachable.refl _
    have edge:(G.induce (F:Set V)).Adj S (f ⟨a,ha⟩):=sa
    exact edge.reachable.trans ((con.1 ⟨a,ha⟩ ⟨v.val,vd⟩).map f)
  refine ⟨@Connected.mk _ _ (fun u v=>(reach u).symm.trans (reach v)) ⟨S⟩,?_⟩
  intro r
  let H:=(G.induce (F:Set V)).induce {w | w ≠ r}
  by_cases rd:r.val ∈ D
  · let R:(D:Set V) := ⟨r.val,rd⟩
    let g:(G.induce (D:Set V)).induce {w | w ≠ R} →g H :=
      ⟨fun v=>⟨f v.val,fun e=>v.property (Subtype.ext (congrArg (fun w:(F:Set V)=>w.val) e))⟩,fun e=>e⟩
    obtain ⟨t,td,tr,st⟩:∃ t ∈ D,t ≠ r.val ∧ G.Adj s t:=by
      by_cases ar:a=r.val
      · exact ⟨b,hb,ar ▸ ne.symm,sb⟩
      exact ⟨a,ha,ar,sa⟩
    let T:{w:(D:Set V) // w ≠ R} := ⟨⟨t,td⟩,fun eq=>tr (congrArg Subtype.val eq)⟩
    apply _z59 (g T).val (g T).property
    intro v vr
    rcases mem_insert.mp v.property with eq|vd
    · exact (show H.Adj (g T) ⟨v,vr⟩ from (show G.Adj t v.val from by rw[eq]; exact st.symm)).reachable
    let W:{w:(D:Set V) // w ≠ R} := ⟨⟨v.val,vd⟩,fun eq=>vr (Subtype.ext (congrArg (fun w:(D:Set V)=>w.val) eq))⟩
    exact ((con.2 R) T W).map g
  · let g:G.induce (D:Set V) →g H := ⟨fun v=>⟨f v,fun eq=>rd ((congrArg Subtype.val eq) ▸ v.property)⟩,
      fun e=>e⟩
    have rs:=(mem_insert.mp r.property).resolve_right rd
    apply _z59 (g ⟨a,ha⟩).val (g ⟨a,ha⟩).property
    intro v vr
    have vd:=(mem_insert.mp v.property).resolve_left (fun eq=>vr (Subtype.ext (eq.trans rs.symm)))
    exact (con.1 ⟨a,ha⟩ ⟨v.val,vd⟩).map g
theorem _z206 {C K:Finset V} {x y z s:V} {k:ℕ}
    (E:ExteriorBlock G C y z) (hk:4≤ k) (yc:y ∈ C) (xk:x ∈ K) (sk:s ∈ K)
    (xs:x ≠ s) (dis:Disjoint C K) (con:(G.induce (C:Set V)).Connected)
    (border:∀ u ∈ C,∀ v ∉ C,G.Adj u v → v ∈ K) (single:E.P={E.f y})
    (only:∀ w ∈ E.B,w ≠ E.f y → ∀ t ∈ K,G.Adj t w → t=x ∨ t=s)
    (root:∃ w ∈ E.B,w ≠ E.f y ∧ G.Adj x w)
    (size:E.B.card+2 < Fintype.card V)
    (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w) (ih:_z220 V k) :
    _z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  let b:=E.f y
  have bb:b ∈ E.B:=E.image y yc
  have free {w:V} (ne:w ≠ b):w ∉ E.P:=fun h=>ne (mem_singleton.mp (single ▸ h))
  have nb (s:V) (h:s ∈ K):s ∉ E.B:=fun wb=>Finset.disjoint_left.mp dis (E.sub wb) h
  have bound (w:V) (wb:w ∈ E.B) (ne:w ≠ b) (v:V) (vb:v ∉ E.B) (e:G.Adj w v):v=x ∨ v=s:=by
    by_cases vc:v ∈ C
    · exact (free ne (E.boundary w wb v vc vb e)).elim
    exact only w wb ne v (border _ (E.sub wb) _ vc e) e.symm
  have ordinary (w:V) (wb:w ∈ E.B) (ne:w ≠ b):k≤ G.degree w:=high w
    (fun eq=>nb x xk (eq ▸ wb)) (fun eq=>free ne (E.mark _ wb (Or.inl eq)))
    (fun eq=>free ne (E.mark _ wb (Or.inr eq)))
  let A:=(G.neighborFinset s ∩ E.B).erase b
  obtain ⟨u,ub,un,xu⟩:=root
  have base:=E.size
  obtain ⟨_,m,tail⟩:=E.tail yc con
  have finish (D:Finset V) (inc:E.B ⊆ D) (inside:∀ w ∈ D,w ∈ E.B ∨ w=s)
      (two:IsTwoConn (G.induce (D:Set V))) (small:D.card+1 < Fintype.card V)
      (large:3≤ D.card) (exc:V)
      (keep:∀ w ∈ D,w ≠ b → w ≠ exc →
        k≤ G.degree w ∧ ∀ v ∉ D,G.Adj w v → v=x) :
      _z269 (_z294 G x y Set.univ) (k-1):=by
    let B:(D:Set V) := ⟨b,inc bb⟩
    have nx:x ∉ D:=fun h=>(inside _ h).elim (nb x xk) xs
    apply _z48 (K:={x}) (T:={x}) (z:=exc) (l:=0) (a:=0) (e:=1)
      B ⟨u,inc ub⟩ (fun eq=>un (congrArg Subtype.val eq)) two large small (by omega)
      (by simpa using nx) Subset.rfl ⟨x,mem_singleton_self _,xu⟩ _ _ (Or.inl rfl) _ tail _ _ ih
    · intro w ne nz
      exact (keep _ w.property (fun eq=>ne (Subtype.ext eq)) nz).1
    · intro w ne nz
      have bd:=(keep _ w.property (fun eq=>ne (Subtype.ext eq)) nz).2
      refine ⟨fun v vd e=>mem_singleton.mpr (bd v vd e),by simpa only [card_singleton] using card_le_card (inter_subset_right (s₁:=G.neighborFinset w.val) (s₂:={x})),?_⟩
      intro eq
      obtain ⟨t,ht⟩:=card_pos.mp (show 0 < (G.neighborFinset w.val ∩ {x}).card by omega)
      exact ⟨t,(mem_inter.mp ht).2,((G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1).symm⟩
    · intro t ht i hi
      have eq:=mem_singleton.mp ht
      subst t
      have iz:i=0:=by omega
      subst i
      exact ⟨.nil,Walk.IsPath.nil,rfl,by simp⟩
    · intro w wd hw
      exact (inside w wd).elim (fun wb=>(E.fix _ wb).symm.trans hw.2)
        (fun eq=>(Finset.disjoint_left.mp dis hw.1 (eq ▸ sk)).elim)
    · intro w hw hl
      exact Finset.disjoint_left.mp dis hl.1 (mem_singleton.mp hw ▸ xk)
  have cap (w:V) (wb:w ∈ E.B) (wp:w ∉ E.P):(G.neighborFinset w ∩ K).card≤ 2:=by
    apply le_trans (card_le_card (t:={x,s}) _) (card_le_two ..)
    intro t ht
    simpa only [mem_insert,mem_singleton] using only w wb (fun eq=>wp (eq ▸ (E.tail yc con).1)) t
      (mem_inter.mp ht).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1).symm
  have large:=E.order_bound xk dis border cap high
  by_cases many:1 < A.card
  · obtain ⟨a,ha,c,hc,ne⟩:=one_lt_card.mp many
    have h (w:V) (hw:w ∈ A):=mem_inter.mp (mem_erase.mp hw).2
    let D:=insert s E.B
    apply finish D (subset_insert ..) (fun _ h=>(mem_insert.mp h).symm)
      (_z107 E.two (h a ha).2 (h c hc).2 ne ((G.mem_neighborFinset _ _).mp (h a ha).1)
        ((G.mem_neighborFinset _ _).mp (h c hc).1))
      (by have eq:=card_insert_of_notMem (nb s sk); dsimp[D]; omega)
      (by have le:=card_le_card (subset_insert s E.B); dsimp[D]; omega) s
    intro w wd ne ns
    have wb:=(mem_insert.mp wd).resolve_left ns
    exact ⟨ordinary _ wb ne,fun v vd e=>(bound _ wb ne _ (fun h=>vd (mem_insert_of_mem h)) e).resolve_right
      (fun eq=>vd (mem_insert.mpr (Or.inl eq)))⟩
  let _:Nonempty V := ⟨x⟩
  obtain ⟨c,sub⟩:=card_le_one_iff_subset_singleton.mp (Nat.le_of_not_gt many)
  apply finish E.B Subset.rfl (fun _ h=>Or.inl h) E.two (by omega) (by omega) c
  intro w wb ne nc
  exact ⟨ordinary _ wb ne,fun v vd e=>(bound _ wb ne v vd e).resolve_right (fun eq =>
    nc (mem_singleton.mp (sub (mem_erase.mpr ⟨ne,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (eq ▸ e.symm),wb⟩⟩))))⟩
end DeanRootCores
namespace DeanRootCores
open SimpleGraph DeanSeparations DeanBlocks Finset
variable {V:Type} [Fintype V] [DecidableEq V] {H:SimpleGraph V}
theorem _z247 {x y z r:V} (xy:H.Adj x y)
    (aug:IsTwoConn (_z295 H x z)) (cut:¬ (H.induce {v | v ≠ r}).Connected) :
    ∃ (S:Finset V) (hx:x ∈ S) (_hy:y ∈ S) (hr:r ∈ S),
      x ≠ r ∧ z ∉ S ∧ IsTwoConn (_z295 (H.induce (S:Set V)) ⟨x,hx⟩ ⟨r,hr⟩) ∧
      ∀ a ∈ S,∀ b ∉ S,H.Adj a b → a=r:=by
  classical
  have xr:x ≠ r:=by
    intro eq
    subst r
    apply cut
    apply (aug.2 x).mono
    intro a b e
    rcases e with e|⟨_,e|e⟩
    · exact e
    · exact (a.property e.1).elim
    · exact (b.property e.2).elim
  let U:=univ.erase r
  let C:=_z302 H U x
  have inU (v:V):v ∈ U ↔ v ≠ r:=by simp[U]
  have xc:x ∈ C:=_z186 ((inU _).mpr xr)
  obtain ⟨t,ht,htc⟩:∃ t ∈ U,t ∉ C:=by
    by_contra! all
    apply cut
    apply _z59 x xr
    intro v hv
    obtain ⟨_,p,seen⟩:=_z195.mp (all v ((inU _).mpr hv))
    exact (_z116 ..).mpr ⟨p,fun a ha=>(inU _).mp (seen a ha)⟩
  obtain ⟨p,seen⟩:=(_z116 (U:={a | a ≠ r}) xr ((inU _).mp ht)).mp
    ((aug.2 r) ⟨x,xr⟩ ⟨t,(inU _).mp ht⟩)
  obtain ⟨a,ha,b,hb,e,hbp,_⟩:=_z271 C xc htc p
  have bn:b ≠ r:=seen _ hbp
  have border:=e.resolve_left (_z148 ha ((inU _).mpr bn) hb)
  have bz:b=z:=border.2.elim And.right (fun he=>(hb (he.2 ▸ xc)).elim)
  let S:=insert r C
  have zout:z ∉ S:=by simpa only [← bz,S,mem_insert,not_or] using And.intro bn hb
  have xs:x ∈ S:=mem_insert_of_mem xc
  have rs:r ∈ S:=mem_insert_self ..
  have only (a:V) (ha:a ∈ S) (b:V) (hb:b ∉ S) (ab:H.Adj a b):a=r:=by
    apply (mem_insert.mp ha).resolve_right
    intro hac
    have nb:b ≠ r:=fun eq=>hb (eq ▸ rs)
    exact _z148 hac ((inU _).mpr nb) (fun hin=>hb (mem_insert_of_mem hin)) ab
  have ys:y ∈ S:=by
    by_contra no
    exact xr (only x xs y no xy)
  let X:(S:Set V) := ⟨x,xs⟩
  let R:(S:Set V) := ⟨r,rs⟩
  have boundary:_z286 (_z295 H x z) (S:Set V) X R:=by
    intro u v e hv
    rcases e with e|⟨_,he|he⟩
    · exact Or.inr (Subtype.ext (only _ u.property v hv e))
    · exact Or.inl (Subtype.ext he.1)
    · exact (zout (he.1 ▸ u.property)).elim
  have eqG:(_z295 H x z).induce (S:Set V)=H.induce (S:Set V):=by
    ext u v
    constructor
    · rintro (e|⟨_,he|he⟩)
      · exact e
      · exact (zout (he.2 ▸ v.property)).elim
      · exact (zout (he.1 ▸ u.property)).elim
    · exact Or.inl
  have small:=_z258 aug.1 aug.2 (show X ≠ R from fun e=>xr (congrArg Subtype.val e)) boundary
  change IsTwoConn (_z295 ((_z295 H x z).induce (S:Set V)) X R) at small
  rw[eqG]at small
  exact ⟨S,xs,ys,rs,xr,zout,small,only⟩
theorem _z181 {k:ℕ} (hk:3≤ k) :
    ∀ {W:Type} [Fintype W] [DecidableEq W] (H:SimpleGraph W) [DecidableRel H.Adj]
      (x y z:W),H.Adj x y → IsTwoConn (_z295 H x z) →
      2≤ H.degree x → (y ≠ z → 3≤ H.degree y) →
      (∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ H.degree w) →
      ∃ (A:Type) (_:Fintype A) (_:DecidableEq A) (B:SimpleGraph A) (_:DecidableRel B.Adj)
        (X Y Z:A) (f:B ↪g H),f X=x ∧ f Y=y ∧ 4≤ Fintype.card A ∧ IsTwoConn B ∧
          ∀ w,w ≠ X → w ≠ Y → w ≠ Z → k≤ B.degree w:=by
  intro W inst eq H dec x y z xy aug dx dy high
  classical
  generalize hn:Fintype.card W=n
  induction n using Nat.strongRecOn generalizing W with
  | ind n ih =>
    by_cases cuts:∀ r:W,(H.induce {v | v ≠ r}).Connected
    · have sz:4≤ Fintype.card W:=by
        have dlt:=H.degree_lt_card_verts x
        by_cases yz:y=z
        · obtain ⟨a,_,ha⟩:=exists_mem_notMem_of_card_lt_card (s:={x,y}) (t:=univ)
            (by rw[card_univ,card_pair xy.ne]; omega)
          simp only[mem_insert,mem_singleton,not_or]at ha
          have:=high a ha.1 ha.2 (yz ▸ ha.2)
          have:=H.degree_lt_card_verts a
          omega
        · have:=dy yz
          have:=H.degree_lt_card_verts y
          omega
      have connected:H.Connected:=by
        refine @Connected.mk _ _ (fun a b=>?_) ⟨x⟩
        obtain ⟨r,_,hr⟩:=exists_mem_notMem_of_card_lt_card (s:={a,b}) (t:=univ)
          (by have:=card_le_two (a:=a) (b:=b); rw[card_univ]; omega)
        simp only[mem_insert,mem_singleton,not_or]at hr
        exact ((cuts r) ⟨a,Ne.symm hr.1⟩ ⟨b,Ne.symm hr.2⟩).map (Embedding.induce _).toHom
      exact ⟨W,inst,eq,H,dec,x,y,z,RelEmbedding.refl _,rfl,rfl,sz,⟨connected,cuts⟩,high⟩
    push Not at cuts
    obtain ⟨r,cut⟩:=cuts
    obtain ⟨S,hx,hy,hr,xr,hz,aug',only⟩:=_z247 xy aug cut
    let X:(S:Set W) := ⟨x,hx⟩
    let Y:(S:Set W) := ⟨y,hy⟩
    let R:(S:Set W) := ⟨r,hr⟩
    have deg (a:(S:Set W)) (h:a ≠ R):(H.induce (S:Set W)).degree a=H.degree a.val:=by
      have sub:H.neighborSet a.val ⊆ (S:Set W):=by
        intro b hb
        by_contra no
        exact h (Subtype.ext (only _ a.property b no hb))
      exact (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _)).trans
        (degree_induce_of_neighborSet_subset (v:=a) sub)
    have lt:Fintype.card (S:Set W) < n:=hn ▸ Fintype.card_lt_of_injective_of_notMem
      (fun a:(S:Set W)=>a.val) Subtype.val_injective (b:=z) (fun ⟨a,e⟩=>hz (e ▸ a.property))
    have hd' (w:(S:Set W)) (wx:w ≠ X) (wy:w ≠ Y) (wr:w ≠ R) :
        k≤ (H.induce (S:Set W)).degree w:=by
      rw[deg w wr]
      exact high _ (fun e=>wx (Subtype.ext e)) (fun e=>wy (Subtype.ext e)) (fun e=>hz (e ▸ w.property))
    obtain ⟨A,fi,eqA,B,dc,u,v,t,f,fx,fy,sz,con,hd⟩:=ih _ lt (H.induce (S:Set W)) X Y R xy aug'
      (by rwa[deg X (fun e=>xr (congrArg Subtype.val e))])
      (fun ne=>by rw[deg Y ne]; exact dy (fun e=>hz (e ▸ hy)))
      hd' rfl
    exact ⟨A,fi,eqA,B,dc,u,v,t,f.trans (Embedding.induce _),congrArg Subtype.val fx,
      congrArg Subtype.val fy,sz,con,hd⟩
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z144 :
    ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (y w z:V),
    G.Adj y w → y ≠ z → G.Connected → IsTwoConn (_z295 G y z) → 2≤ G.degree y →
    ∃ (A:Type) (_:Fintype A) (H:SimpleGraph A) (Y Q:A) (f:H ↪g G),
      f Y=y ∧ Y ≠ Q ∧ 3≤ Fintype.card A ∧ IsTwoConn H ∧
      (∀ a,f a=z → a=Q) ∧ ∀ a v,G.Adj (f a) v → v ∉ Set.range f → a=Q:=by
  intro V fi dec G dc y w z edge yz con aug deg
  classical
  generalize hn:Fintype.card V=n
  induction n using Nat.strongRecOn generalizing V with
  | ind n ih =>
    by_cases all:∀ r:V,(G.induce {a | a ≠ r}).Connected
    · have bound:=G.degree_lt_card_verts y
      exact ⟨V,fi,G,y,z,RelEmbedding.refl _,rfl,yz,by omega,⟨con,all⟩,fun _ e=>e,
        fun _ v _ empty=>(empty ⟨v,rfl⟩).elim⟩
    push Not at all
    obtain ⟨r,cut⟩:=all
    obtain ⟨S,ys,ws,rs,yr,zout,aug',only⟩:=_z247 edge aug cut
    let Y:(S:Set V) := ⟨y,ys⟩
    let W:(S:Set V) := ⟨w,ws⟩
    let R:(S:Set V) := ⟨r,rs⟩
    have yr' : Y ≠ R:=fun eq=>yr (congrArg Subtype.val eq)
    have sub:G.neighborSet y ⊆ (S:Set V):=by
      intro a ey
      by_contra out
      exact yr (only y ys a out ey)
    have retain:(G.induce (S:Set V)).degree Y=G.degree y :=
      (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _)).trans
        (degree_induce_of_neighborSet_subset (v:=Y) sub)
    have connected:(G.induce (S:Set V)).Connected:=by
      apply _z59 r rs
      intro a sa
      obtain ⟨p⟩:=con a r
      by_cases allS:∀ w ∈ p.support,w ∈ S
      · exact ((_z116 sa rs).mpr ⟨p,allS⟩).symm
      push Not at allS
      obtain ⟨b,hb,bs⟩:=allS
      let q:=p.takeUntil b hb
      obtain ⟨u,us,v,vs,uv,_,q,hq⟩:=_z271 S sa bs q
      have ur:=only u us v vs uv
      subst u
      exact ((_z116 sa rs).mpr ⟨q,fun a h=>(hq a h).1⟩).symm
    have lt:Fintype.card (S:Set V) < n:=hn ▸ Fintype.card_lt_of_injective_of_notMem
      Subtype.val Subtype.val_injective (b:=z) (fun ⟨a,e⟩=>zout (e ▸ a.property))
    obtain ⟨A,ai,H,X,Q,f,fx,xq,sz,two,exc,bound⟩:=ih _ lt (G.induce (S:Set V)) Y W R
      edge yr' connected aug' (retain ▸ deg) rfl
    refine ⟨A,ai,H,X,Q,f.trans (Embedding.induce _),congrArg Subtype.val fx,xq,sz,two,?_,?_⟩
    · intro a e
      exact (zout (e ▸ (f a).property)).elim
    · intro a v e outside
      by_cases vs:v ∈ S
      · exact bound a ⟨v,vs⟩ e (fun ⟨a',e'⟩=>outside ⟨a',congrArg Subtype.val e'⟩)
      exact exc a (Subtype.ext (only _ (f a).property v vs e))
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem _z63 {A:Type} {H:SimpleGraph A} (f:H →g G)
    (hf:Function.Bijective f) (con:IsTwoConn H):IsTwoConn G:=by
  refine ⟨@Connected.mk _ _ (fun a b=>?_) ⟨f con.1.nonempty.some⟩,?_⟩
  · obtain ⟨a,rfl⟩:=hf.2 a
    obtain ⟨b,rfl⟩:=hf.2 b
    exact (con.1 a b).map f
  intro r
  obtain ⟨r,rfl⟩:=hf.2 r
  let g:H.induce {v | v ≠ r} →g G.induce {v | v ≠ f r} :=
    ⟨fun v=>⟨f v.val,fun eq=>v.property (hf.1 eq)⟩,fun e=>f.map_rel e⟩
  have onto (v:{v // v ≠ f r}):∃ w,g w=v:=by
    obtain ⟨a,eq⟩:=hf.2 v.val
    exact ⟨⟨a,fun ar=>v.property (eq.symm.trans (congrArg f ar))⟩,Subtype.ext eq⟩
  refine @Connected.mk _ _ (fun a b=>?_) ⟨g (con.2 r).nonempty.some⟩
  obtain ⟨a,rfl⟩:=onto a
  obtain ⟨b,rfl⟩:=onto b
  exact ((con.2 r) a b).map g
theorem _z189 {y z:V} (yz:y ≠ z) (con:G.Connected) (aug:IsTwoConn (_z295 G y z))
    (deg:2≤ G.degree y):∃ D:Finset V,∃ q ∈ D,y ∈ D ∧ y ≠ q ∧ 3≤ D.card ∧
      IsTwoConn (G.induce (D:Set V)) ∧ (z ∈ D → z=q) ∧ ∀ a ∈ D,∀ v ∉ D,G.Adj a v → a=q:=by
  classical
  obtain ⟨w,e⟩:=(G.degree_pos_iff_exists_adj y).mp (by omega)
  obtain ⟨A,fi,H,Y,Q,f,fy,ne,sz,two,exc,bound⟩:=_z144 G y w z e yz con aug deg
  let D:=univ.map f.toEmbedding
  have mem (a:V):a ∈ D ↔ ∃ v,f v=a:=by simp[D]
  let g:H →g G.induce (D:Set V) := ⟨fun a=>⟨f a,(mem _).mpr ⟨a,rfl⟩⟩,fun e=>f.toHom.map_rel e⟩
  have bij:Function.Bijective g :=
    ⟨fun _ _ eq=>f.injective (congrArg Subtype.val eq),fun v=>by
      obtain ⟨a,eq⟩:=(mem _).mp v.property
      exact ⟨a,Subtype.ext eq⟩⟩
  refine ⟨D,f Q,(mem _).mpr ⟨Q,rfl⟩,(mem _).mpr ⟨Y,fy⟩,fun eq=>ne (f.injective (fy.trans eq)),
    by simpa[D] using sz,_z63 g bij two,?_,?_⟩
  · intro zd
    obtain ⟨a,eq⟩:=(mem _).mp zd
    exact eq.symm.trans (congrArg f (exc a eq))
  · intro a ad v vd e
    obtain ⟨a,rfl⟩:=(mem _).mp ad
    exact congrArg f (bound a v e (fun h=>vd ((mem _).mpr h)))
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
structure NearTerminal (G:SimpleGraph V) (y z:V) where
  D:Finset V
  b:V
  q:V
  hb:b ∈ D
  hq:q ∈ D
  bq:b ≠ q
  size:3≤ D.card
  two:IsTwoConn (G.induce (D:Set V))
  zport:z ∈ D → z=q
  lastEdge:b=y ∨ (y ∉ D ∧ G.Adj y b ∧ ∀ w,G.Adj y w → w=b)
  bound:∀ a ∈ D,∀ v ∉ D,v ≠ y → G.Adj a v → a=q
theorem _z223 {y z:V} (yz:y ≠ z) (con:G.Connected) (aug:IsTwoConn (_z295 G y z))
    (absent:¬ G.Adj y z) (high:G.degree y≤ 1 → ∀ b,G.Adj y b → 3≤ G.degree b):Nonempty (NearTerminal G y z):=by
  classical
  by_cases big:2≤ G.degree y
  · obtain ⟨D,q,hq,hy,ne,sz,two,port,bound⟩:=_z189 yz con aug big
    exact ⟨⟨D,y,q,hy,hq,ne,sz,two,port,Or.inl rfl,fun a ha v hv _=>bound a ha v hv⟩⟩
  obtain ⟨p⟩:=con y z
  obtain ⟨b,yb,_⟩:=p.exists_eq_cons_of_ne yz
  have bz:b ≠ z:=fun eq=>absent (eq ▸ yb)
  have lone:=(eq_of_subset_of_card_le (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr yb))
    (by rw[card_neighborFinset_eq_degree,card_singleton]; omega)).symm
  have only (v:V) (e:G.Adj y v):v=b:=mem_singleton.mp (lone ▸ (G.mem_neighborFinset _ _).mpr e)
  let U:Set V:={v | v ≠ y}
  let B:U := ⟨b,yb.ne.symm⟩
  let Z:U := ⟨z,yz.symm⟩
  let H:=G.induce U
  have ne:B ≠ Z:=fun eq=>bz (congrArg Subtype.val eq)
  have bound:_z286 (_z295 G y z) U B Z:=by
    intro a w e hw
    have wy:w=y:=Classical.byContradiction hw
    subst w
    rcases e with e|⟨_,h|h⟩
    · exact Or.inl (Subtype.ext (only _ e.symm))
    · exact (a.property h.1).elim
    exact Or.inr (Subtype.ext h.1)
  have orig:(_z295 G y z).induce U=H:=by
    ext u v
    constructor
    · rintro (e|⟨_,h|h⟩)
      · exact e
      · exact (u.property h.1).elim
      exact (v.property h.2).elim
    exact Or.inl
  have small:=_z258 aug.1 aug.2 ne bound
  change IsTwoConn (_z295 ((_z295 G y z).induce U) B Z) at small
  rw[orig]at small
  have conn:H.Connected:=orig ▸ aug.2 y
  have deg:2≤ H.degree B:=by
    have map:=congrArg Finset.card (G.map_neighborFinset_induce (s:=U) B)
    simp only[card_map,card_neighborFinset_eq_degree]at map
    have eq:H.degree B=(G.neighborFinset b ∩ U.toFinset).card :=
      (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _)).trans map
    have sub:G.neighborFinset b \ U.toFinset ⊆ {y}:=by
      intro w hw
      exact mem_singleton.mpr (Classical.byContradiction (fun no=>(mem_sdiff.mp hw).2 (Set.mem_toFinset.mpr no)))
    have le:=card_le_card sub
    rw[card_singleton]at le
    have sum:=card_sdiff_add_card_inter (G.neighborFinset b) U.toFinset
    rw[card_neighborFinset_eq_degree]at sum
    have:=high (by omega) b yb
    omega
  obtain ⟨F,Q,qf,bf,bq,sz,two,zport,edges⟩:=_z189 ne conn small deg
  let inc:U ↪ V:=Function.Embedding.subtype _
  let D:=F.map inc
  have mem (v:U):v.val ∈ D ↔ v ∈ F:=mem_map' inc
  have dy {v:V} (vd:v ∈ D):v ≠ y:=by obtain ⟨w,_,rfl⟩:=mem_map.mp vd; exact w.property
  let f:H.induce (F:Set U) →g G.induce (D:Set V) :=
    ⟨fun a=>⟨a.val.val,(mem _).mpr a.property⟩,fun e=>e⟩
  have bij:Function.Bijective f:=by
    refine ⟨fun _ _ eq=>Subtype.ext (Subtype.ext (congrArg (fun w:(D:Set V)=>w.val) eq)),fun v=>?_⟩
    let w:U := ⟨v.val,dy v.property⟩
    exact ⟨⟨w,(mem _).mp v.property⟩,rfl⟩
  refine ⟨⟨D,b,Q.val,(mem B).mpr bf,(mem Q).mpr qf,fun eq=>bq (Subtype.ext eq),by simpa[D] using sz,
    _z63 f bij two,fun hz=>congrArg Subtype.val (zport ((mem Z).mp hz)),
    Or.inr ⟨fun h=>dy h rfl,yb,only⟩,?_⟩⟩
  intro a ha v vd vy adj
  let A:U := ⟨a,dy ha⟩
  exact congrArg Subtype.val (edges A ((mem A).mp ha) ⟨v,vy⟩ (fun h=>vd ((mem _).mpr h)) adj)
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks
variable {V:Type} [DecidableEq V] {G:SimpleGraph V}
theorem _z60 {C:Finset V} {y z:V} (yc:y ∈ C) (zc:z ∈ C)
    (N:NearTerminal (G.induce (C:Set V)) ⟨y,yc⟩ ⟨z,zc⟩) :
    ∃ E:ExteriorBlock G C y z,E.f y=N.b.val ∧
      (∀ w:(C:Set V),w.val ∉ E.B → w.val ≠ y → E.f w.val=N.q.val):=by
  classical
  let H:=G.induce (C:Set V)
  let Y:(C:Set V) := ⟨y,yc⟩
  let Z:(C:Set V) := ⟨z,zc⟩
  let M:=({Y,Z} : Finset (C:Set V))
  have marked (v:(C:Set V)):v ∈ M ↔ v.val=y ∨ v.val=z:=by
    simp only[M,mem_insert,mem_singleton]
    exact or_congr (show v=Y ↔ v.val=y from Subtype.ext_iff) (show v=Z ↔ v.val=z from Subtype.ext_iff)
  let g (v:(C:Set V)):=if v ∈ N.D then v else if v=Y then N.b else N.q
  have fy:g Y=N.b:=by
    rcases N.lastEdge with by'|⟨yd,_,_⟩
    · have h:Y ∈ N.D:=(congrArg (fun a=>a ∈ N.D) by').mp N.hb
      exact (show g Y=Y from if_pos h).trans by'.symm
    simp[g,show Y ∉ N.D from yd]
  have bound (v:(C:Set V)) (vd:v ∈ N.D) (w:(C:Set V)) (wd:w ∉ N.D) (e:H.Adj v w) :
      g w=v:=by
    by_cases wy:w=Y
    · subst w
      rw[fy]
      rcases N.lastEdge with eq|⟨_,_,all⟩
      · exact (wd ((congrArg (fun a=>a ∈ N.D) eq).mp N.hb)).elim
      exact (all v e.symm).symm
    simpa only [g,if_neg wd,if_neg wy] using (N.bound v vd w wd wy e).symm
  have edge (v:(C:Set V)) (vd:v ∉ N.D) (w:(C:Set V)) (e:H.Adj v w):g v=g w:=by
    by_cases wD:w ∈ N.D
    · rw[show g w=w from if_pos wD]
      exact bound _ wD _ vd e.symm
    have notY (a b:(C:Set V)) (ab:a ∉ N.D) (bb:b ∉ N.D) (e:H.Adj a b):a ≠ Y:=by
      rintro rfl
      rcases N.lastEdge with eq|⟨_,_,all⟩
      · exact ab ((congrArg (fun a=>a ∈ N.D) eq).mp N.hb)
      exact bb (all _ e ▸ N.hb)
    simp[g,vd,wD,notY _ _ vd wD e,notY _ _ wD vd e.symm]
  let P:=({N.b,N.q} : Finset (C:Set V))
  have pc:P.card=2:=card_pair N.bq
  obtain ⟨E,_,mapB,proj⟩:=_z32 M marked N.D P
    (insert_subset N.hb (singleton_subset_iff.mpr N.hq)) pc.le (by have:=N.size; omega) (by have:=N.size; omega)
    N.two g (fun v=>by dsimp[g]; split_ifs <;> first | assumption | exact N.hb | exact N.hq)
    (fun _ h=>if_pos h) edge (fun v vd vm=>by
      rcases mem_insert.mp vm with eq|eq
      · subst v
        rcases N.lastEdge with eq|⟨out,_,_⟩
        · exact mem_insert.mpr (Or.inl eq.symm)
        exact (out vd).elim
      have vz:=mem_singleton.mp eq
      exact mem_insert_of_mem (mem_singleton.mpr (vz.trans (N.zport ((congrArg (fun a=>a ∈ N.D) vz).mp vd))))) (fun v vd w wd e=>by
        by_cases wy:w=Y
        · exact mem_insert.mpr (Or.inl ((bound v vd w wd e).symm.trans ((congrArg g wy).trans fy)))
        exact mem_insert_of_mem (mem_singleton.mpr (N.bound v vd w wd wy e)))
  refine ⟨E,(proj Y).trans (congrArg Subtype.val fy),fun w outside wy=>?_⟩
  have wd:w ∉ N.D:=fun h=>outside (mapB ▸ mem_map.mpr ⟨w,h,rfl⟩)
  have ne:w ≠ Y:=fun e=>wy (congrArg Subtype.val e)
  exact (proj w).trans (congrArg Subtype.val (show g w=N.q by simp[g,wd,ne]))
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z108 {k:ℕ} {x y z:V} (hk:4≤ k)
    (choices:_z199 G x y z) (pref:_z211 G x y z)
    (xy:¬ G.Adj x y) (xz:¬ G.Adj x z) (yz:¬ G.Adj y z) (zx:z ≠ x) (zy:z ≠ y)
    (cliques:∀ T,CliqueCore G x T → y ∉ insert x T → T.card < k-1)
    (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w) (dz:2≤ G.degree z)
    (two:IsTwoConn G) (ih:_z220 V k):_z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  by_contra miss
  obtain ⟨no1,no2,s,T,c,has,mixed⟩:=_z25 hk choices pref xy xz yz zx zy cliques high dz two ih miss
  let K:=insert x ({s} ∪ T)
  let C:=_z302 G Kᶜ y
  let H:=G.induce (C:Set V)
  have yc:y ∈ C:=_z186 (mem_compl.mpr c.outside)
  let Y:(C:Set V) := ⟨y,yc⟩
  have xk:x ∈ K:=mem_insert_self ..
  have sk:s ∈ K:=by simp[K]
  have tk (t:V) (tT:t ∈ T):t ∈ K:=mem_insert_of_mem (mem_union_right _ tT)
  have xs:x ≠ s:=fun eq=>c.freshS (mem_singleton.mpr eq)
  have dis:Disjoint C K:=Finset.disjoint_left.mpr (fun _ h=>mem_compl.mp (_z221 h))
  have con:H.Connected:=_z77 (mem_compl.mpr c.outside)
  have border (u:V) (uc:u ∈ C) (v:V) (vc:v ∉ C) (e:G.Adj u v):v ∈ K:=by
    by_contra no
    exact _z148 uc (mem_compl.mpr no) vc e
  have many (E:ExteriorBlock G C y z):2≤ E.P.card:=by
    by_contra! few
    have pb:=(E.tail yc con).1
    have single:=(eq_of_subset_of_card_le (singleton_subset_iff.mpr pb) (by rw[card_singleton]; omega)).symm
    obtain ⟨absent,root,_⟩:=mixed E
    obtain ⟨t,ht⟩:=card_pos.mp (show 0 < T.card by have:=c.two; omega)
    have nb (v:V) (vk:v ∈ K):v ∉ E.B:=fun h=>Finset.disjoint_left.mp dis (E.sub h) vk
    have lim:=card_le_univ (insert x (insert s (insert t E.B)))
    have xt:x ≠ t:=fun eq=>c.freshT (eq ▸ ht)
    have st:s ≠ t:=fun eq=>Finset.disjoint_left.mp c.disjoint (mem_singleton_self _) (eq ▸ ht)
    rw[card_insert_of_notMem (by simp[xs,xt,nb _ xk]),card_insert_of_notMem (by simp[st,nb _ sk]),
      card_insert_of_notMem (nb _ (tk _ ht))]at lim
    apply miss (_z206 E hk yc xk sk xs dis con border single _ root (by omega) high ih)
    intro w wb ne v vk e
    exact (mem_insert.mp vk).imp_right (fun m=>mem_singleton.mp ((mem_union.mp m).resolve_right (fun h=>absent w wb ne v h e)))
  have szC:2≤ C.card:=has.some.size.trans (card_le_card has.some.sub)
  obtain ⟨hz,chain⟩:=_z152 yc zy szC con many
  let Z:(C:Set V) := ⟨z,hz⟩
  obtain ⟨_,⟨u,ub,_,xu⟩,_⟩:=mixed has.some
  have outU:=Finset.disjoint_left.mp dis (has.some.sub ub)
  have larger:T.card+1≤ G.degree x:=by
    have bound:=card_le_card (show insert u T ⊆ G.neighborFinset x from
      insert_subset ((G.mem_neighborFinset _ _).mpr xu) (fun t ht=>(G.mem_neighborFinset _ _).mpr (c.edges x (mem_insert_self ..) t ht)))
    rwa[card_insert_of_notMem (fun ut=>outU (tk _ ut)),card_neighborFinset_eq_degree]at bound
  have rank:_z287 G x y=3:=by simp[_z287,no1,no2]
  have le:=pref.1
  have cap:_z287 G y x≤ 3:=by unfold _z287; split_ifs <;> decide
  have same:_z287 G x y=_z287 G y x:=by omega
  have order:=pref.2.1 same
  have ncy:_z245 G y x:=by
    by_contra n
    have low:_z287 G y x=1:=by simp[_z287,n]
    omega
  have leafMiss (w:V) (wc:w ∈ C) (yw:G.Adj y w)
      (only:∀ a ∈ C,G.Adj y a → a=w) (t:V) (ht:t ∈ T) (tw:G.Adj t w):False:=by
    have outsideW:=Finset.disjoint_left.mp dis wc
    have xy' : x ≠ y:=fun eq=>c.outside (eq ▸ xk)
    have xt:x ≠ t:=fun eq=>c.freshT (eq ▸ ht)
    have xw:x ≠ w:=fun eq=>outsideW (eq ▸ xk)
    have noYt:¬ G.Adj y t:=fun yt=>_z254 ncy xy' xw xt yw yt tw.symm
    have neighbors (a:V) (ay:G.Adj y a):a=w ∨ a=s ∨ a ∈ T:=by
      by_cases ac:a ∈ C
      · exact Or.inl (only a ac ay)
      have ak:=border y yc a ac ay
      exact Or.inr ((mem_union.mp ((mem_insert.mp ak).resolve_left (fun eq=>xy (eq ▸ ay.symm)))).imp_left mem_singleton.mp)
    by_cases ys:G.Adj y s
    · have few:G.neighborFinset y ⊆ {w,s}:=by
        intro a h
        have ya:=(G.mem_neighborFinset _ _).mp h
        rcases neighbors a ya with eq|eq|at'
        · exact mem_insert.mpr (Or.inl eq)
        · exact mem_insert_of_mem (mem_singleton.mpr eq)
        exact (_z254 ncy xy' xs (fun eq=>c.freshT (eq ▸ at')) ys ya
          (c.edges s (mem_insert_of_mem (mem_singleton_self _)) a at')).elim
      have bd:=(card_le_card few).trans (card_le_two ..)
      rw[card_neighborFinset_eq_degree]at bd
      have:=c.two
      omega
    have cover:G.neighborFinset y ⊆ insert w (T.erase t):=by
      intro a h
      have ya:=(G.mem_neighborFinset _ _).mp h
      exact mem_insert.mpr ((neighbors a ya).imp_right (fun h=>mem_erase.mpr
        ⟨fun eq=>noYt (eq ▸ ya),h.resolve_left (fun eq=>ys (eq ▸ ya))⟩))
    have bd:=(card_le_card cover).trans (card_insert_le ..)
    rw[card_neighborFinset_eq_degree,card_erase_of_mem ht]at bd
    have:=c.two
    omega
  have neighborDegree (leaf:H.degree Y≤ 1) (b:(C:Set V)) (yb:H.Adj Y b):3≤ H.degree b:=by
    have e:G.Adj y b.val:=yb
    have out:=Finset.disjoint_left.mp dis b.property
    have bd:=(c.exterior_bound out e.ne.symm no1 no2).1
    change (G.neighborFinset b.val ∩ K).card≤ ({s} : Finset V).card+1 at bd
    rw[card_singleton]at bd
    have one:H.neighborFinset Y={b}:=(eq_of_subset_of_card_le (singleton_subset_iff.mpr
      ((H.mem_neighborFinset _ _).mpr yb)) (by rw[card_neighborFinset_eq_degree,card_singleton]; exact leaf)).symm
    have strict:(G.neighborFinset b.val ∩ K).card ≠ 2:=by
      intro eq
      obtain ⟨t,ht,bt⟩:=(c.exterior_bound out e.ne.symm no1 no2).2 (by simpa only [card_singleton] using eq)
      have sole (a:V) (ac:a ∈ C) (ay:G.Adj y a):a=b.val:=by
        let A:(C:Set V) := ⟨a,ac⟩
        have adj:H.Adj Y A:=ay
        have mem:A ∈ H.neighborFinset Y:=(H.mem_neighborFinset Y A).mpr adj
        rw[one,mem_singleton]at mem
        exact congrArg (fun w:(C:Set V)=>w.val) mem
      exact leafMiss b.val b.property e sole t ht bt.symm
    have h:=high b.val (fun eq=>out ((congrArg (fun w:V=>w ∈ K) eq).mpr xk)) e.ne.symm (fun eq=>yz (eq ▸ e))
    have sum:=_z81 (G:=G) b
    change H.degree b + (G.neighborFinset b.val ∩ K).card=G.degree b.val at sum
    omega
  obtain ⟨N⟩:=_z223 (show Y ≠ Z from fun eq=>zy (congrArg Subtype.val eq).symm)
    con chain (show ¬ H.Adj Y Z from yz) neighborDegree
  obtain ⟨E,by',other⟩:=_z60 yc hz N
  have absent:=(mixed E).1
  have all (w:V) (wc:w ∈ C) (t:V) (ht:t ∈ T) (tw:G.Adj t w):w=y:=by
    by_contra wy
    have proj:=_z133 hk c no1 no2 E absent high ih miss wc ht tw
    have wb:w ∈ E.B:=by
      by_contra outside
      exact N.bq (Subtype.ext (by'.symm.trans (proj.symm.trans (other ⟨w,wc⟩ outside wy))))
    have wf:w=E.f y:=Classical.byContradiction (fun ne=>absent w wb ne t ht tw)
    have wn:=wf.trans by'
    rcases N.lastEdge with eq|⟨_,yb,only⟩
    · exact wy (wn.trans (congrArg Subtype.val eq))
    exact leafMiss w wc ((congrArg (G.Adj y) wn).mpr yb)
      (fun a ac ay=>(congrArg Subtype.val (only ⟨a,ac⟩ ay)).trans wn.symm) t ht tw
  obtain ⟨w,wc,t,ht,tw⟩:=_z43 (by omega) c.toEligibleBiclique two high ih miss
  have ty:=all w wc t ht tw ▸ tw
  exact miss (_z58 (by omega) c.toEligibleBiclique ht ty hz zy all two high ih)
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z80 {x y z:V} (n:5≤ Fintype.card V)
    (xy:x ≠ y) (nonadj:¬ G.Adj x y) (xz:¬ G.Adj x z) (yz:¬ G.Adj y z) (zx:z ≠ x) (zy:z ≠ y)
    (pref:_z211 G x y z) (two:IsTwoConn G)
    (high:∀ v,v ≠ x → v ≠ y → v ≠ z → 3≤ G.degree v)
    (ih:_z220 V 3):_z269 (_z294 G x y Set.univ) 2:=by
  classical
  rcases _z203 xy nonadj (_z215 (by omega) two) with
    ⟨_,T,c,hy,sz,_⟩|⟨_,_,a,b,T,c,hy,sz,_⟩|⟨_,no1,no2,S,T,c⟩
  · exact _z243 c two hy sz (by decide)
  · exact _z233 c two hy sz sz
  by_contra miss
  by_cases zero:S=∅
  · let K:=insert x (S ∪ T)
    let C:=_z302 G Kᶜ y
    have yc:y ∈ C:=_z186 (mem_compl.mpr c.outside)
    by_cases single:C={y}
    · rcases _z15 (k:=3) (by decide) n nonadj pref c no1 no2 single two zx zy yz high ih with ok|modif
      · exact miss ok
      exact miss (_z57 (by decide:3≤ 3) modif zy yz high two ih)
    have card:2≤ C.card:=by
      have lt:=card_lt_card (ssubset_of_subset_of_ne (singleton_subset_iff.mpr yc) (fun eq=>single eq.symm))
      rw[card_singleton]at lt
      omega
    rcases _z102 yc zy (_z77 (mem_compl.mpr c.outside)) card with
      e|⟨hz,leaf,leafY,reg⟩
    · let E:=e.some
      have alt:=_z19 (by decide:3≤ 3) c.toEligibleBiclique E
        (fun w wb free=>c.exterior_bound (mem_compl.mp (_z221 (E.sub wb)))
          (fun eq=>free (E.mark _ wb (Or.inl eq))) no1 no2) two high ih
      have bad:=(alt.resolve_left miss).1
      simp[zero]at bad
    exact miss (_z105 (by decide:3≤ 3) (fun _=>zero) c pref no1 no2 nonadj xz yz zx zy high
      (_z215 (by omega) two) two hz leaf leafY reg)
  by_cases big:2≤ S.card
  · exact miss (_z204 c.toBicliqueCore two c.outside big c.two (by decide))
  have pos:=card_pos.mpr (nonempty_iff_ne_empty.mpr zero)
  obtain ⟨s,eq⟩:=card_eq_one.mp (by omega:S.card=1)
  subst S
  obtain ⟨w,wc,t,ht,tw⟩:=_z43 (by decide:2≤ 3) c.toEligibleBiclique two high ih miss
  exact miss (_z61 c.toBicliqueCore ht (by simp) c.two wc tw)
theorem _z33 {x y:V} (n:Fintype.card V=4) (xy:x ≠ y)
    (aug:IsTwoConn (_z295 G x y)) (pair:∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
      3≤ G.degree u ∨ 3≤ G.degree v):_z269 (_z294 G x y Set.univ) 2:=by
  classical
  let S:=({x,y} : Finset V)ᶜ
  have card:S.card=2:=by
    change ({x,y} : Finset V)ᶜ.card=2
    rw[card_compl,card_pair xy,n]
  obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp card
  have sides {v:V} (h:v ∈ S):v ≠ x ∧ v ≠ y:=by simpa[S] using h
  have aa:=sides (eq ▸ mem_insert_self ..)
  have bb:=sides (eq ▸ mem_insert_of_mem (mem_singleton_self b))
  have run (u v:V) (us:u ∈ S) (vs:v ∈ S) (uv:u ≠ v) (deg:3≤ G.degree u) :
      _z269 (_z294 G x y Set.univ) 2:=by
    have univ:G.IsUniversal u:=((G.degree_eq_card_sub_one u).mp (by
      have:=G.degree_lt_card_verts u
      omega))
    obtain ⟨ux,uy⟩:=sides us
    obtain ⟨vx,vy⟩:=sides vs
    have Ux:=univ ux
    have Uy:=univ uy
    have Uv:=univ uv
    have low:2≤ (_z295 G x y).degree v:=_z215 (by omega) aug
    have edge:G.Adj v x ∨ G.Adj v y:=by
      by_contra! miss
      have cover:(_z295 G x y).neighborFinset v ⊆ {u}:=by
        intro w hw
        have e:=((_z295 G x y).mem_neighborFinset _ _).mp hw
        have vw:G.Adj v w:=e.resolve_right (fun h=>h.2.elim (fun h=>vx h.1) (fun h=>vy h.1))
        have ws:w ∈ S:=mem_compl.mpr (fun h=>(mem_insert.mp h).elim
          (fun eq=>miss.1 (eq ▸ vw)) (fun h=>miss.2 (mem_singleton.mp h ▸ vw)))
        have full:S={u,v}:=(eq_of_subset_of_card_le (insert_subset us (singleton_subset_iff.mpr vs))
          (by rw[card,card_pair uv])).symm
        exact mem_singleton.mpr ((mem_insert.mp (full ▸ ws)).resolve_right
          (fun h=>vw.ne (mem_singleton.mp h).symm))
      have le:=card_le_card cover
      rw[card_singleton,card_neighborFinset_eq_degree]at le
      omega
    refine ⟨2,1,Or.inl rfl,fun i hi=>?_⟩
    by_cases zero:i=0
    · subst i
      exact ⟨Uy.toWalk.cons Ux.symm,by simp[Walk.cons_isPath_iff,Adj.toWalk,ux.symm,xy,uy],rfl,by simp⟩
    have one:i=1:=by omega
    subst i
    rcases edge with e|e
    · exact ⟨(Uy.toWalk.cons Uv.symm).cons e.symm,by
        simp[Walk.cons_isPath_iff,Adj.toWalk,vx.symm,ux.symm,xy,uv.symm,vy,uy],rfl,by simp⟩
    exact ⟨(e.toWalk.cons Uv).cons Ux.symm,by
      simp[Walk.cons_isPath_iff,Adj.toWalk,ux.symm,vx.symm,xy,uv,uy,vy],rfl,by simp⟩
  rcases pair a b aa.1 aa.2 bb.1 bb.2 ab with h|h
  · exact run a b (eq ▸ mem_insert_self ..) (eq ▸ mem_insert_of_mem (mem_singleton_self b)) ab h
  exact run b a (eq ▸ mem_insert_of_mem (mem_singleton_self b)) (eq ▸ mem_insert_self ..) ab.symm h
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
private theorem _z151 {V:Type} {H:SimpleGraph V} {x y:V} {k:ℕ}
    (h:_z269 (_z294 H x y Set.univ) k):_z269 (_z294 H y x Set.univ) k:=by
  obtain ⟨a,d,hd,h⟩:=h
  refine ⟨a,d,hd,fun i hi=>?_⟩
  obtain ⟨p,hp,hl,_⟩:=h i hi
  exact ⟨p.reverse,hp.reverse,by simpa using hl,by simp⟩
private theorem _z265 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] {k:ℕ} {x y c:V} {S:Set V} [DecidablePred (· ∈ S)]
    (hx:x ∈ S) (hy:y ∉ S) (hc:c ∈ S) (hne:x ≠ c)
    (only:∀ a ∈ S,∀ b ∉ S,G.Adj a b → a=c)
    (hconn:(_z295 G x y).Connected)
    (hdel:∀ r,((_z295 G x y).induce {v | v ≠ r}).Connected)
    (degree:∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ G.degree u ∨ k≤ G.degree v)
    (sz:4≤ Fintype.card S)
    (ih:∀ {W:Type} [Fintype W] [DecidableEq W] (B:SimpleGraph W) [DecidableRel B.Adj]
      (a b:W),Fintype.card W < Fintype.card V → a ≠ b → 4≤ Fintype.card W →
      IsTwoConn (_z295 B a b) →
      (∀ u v,u ≠ a → u ≠ b → v ≠ a → v ≠ b → u ≠ v → k≤ B.degree u ∨ k≤ B.degree v) →
      _z269 (_z294 B a b Set.univ) (k-1)) :
    _z269 (_z294 G x y Set.univ) (k-1):=by
  let X:S := ⟨x,hx⟩
  let K:S := ⟨c,hc⟩
  have xk:X ≠ K:=fun e=>hne (congrArg Subtype.val e)
  have boundary:_z286 (_z295 G x y) S X K:=by
    intro a b h hb
    rcases h with h|⟨_,h|h⟩
    · exact Or.inr (Subtype.ext (only a a.property b hb h))
    · exact Or.inl (Subtype.ext h.1)
    · exact (hy (h.1 ▸ a.property)).elim
  have heq:(_z295 G x y).induce S=G.induce S:=by
    ext a b
    constructor
    · rintro (h|⟨_,h|h⟩)
      · exact h
      · exact (hy (h.2 ▸ b.property)).elim
      · exact (hy (h.1 ▸ a.property)).elim
    · exact Or.inl
  have htwo:=_z258 hconn hdel xk boundary
  change IsTwoConn (_z295 ((_z295 G x y).induce S) X K) at htwo
  rw[heq]at htwo
  have deg (a:S) (ha:a ≠ K):(G.induce S).degree a=G.degree a.val:=by
    apply degree_induce_of_neighborSet_subset
    intro b hab
    by_contra hb
    exact ha (Subtype.ext (only a a.property b hb hab))
  have bound:Fintype.card S < Fintype.card V :=
    Fintype.card_lt_of_injective_of_notMem (fun a:S=>a.val) Subtype.val_injective
      (b:=y) (fun ⟨a,h⟩=>hy (h ▸ a.property))
  obtain ⟨a,d,hd,run⟩:=ih (G.induce S) X K bound xk sz htwo (by
    intro u v ux uc vx vc uv
    rw[deg u uc,deg v vc]
    exact degree _ _ (fun e=>ux (Subtype.ext e)) (fun e=>hy (e ▸ u.property))
      (fun e=>vx (Subtype.ext e)) (fun e=>hy (e ▸ v.property)) (fun e=>uv (Subtype.ext e)))
  let T:={v:V | v=c ∨ v ∉ S}
  let C:T := ⟨c,Or.inl rfl⟩
  let Y:T := ⟨y,Or.inr hy⟩
  let e:T ↪ {v:V // v ≠ x} :=
    ⟨fun t=>⟨t.val,fun h=>t.property.elim (fun ht=>hne (h.symm.trans ht))
      (fun ht=>ht (h.symm ▸ hx))⟩,fun _ _ h=>Subtype.ext (congrArg (fun v:{v:V // v ≠ x}=>v.val) h)⟩
  have drop (a b:{v:V // v ≠ x}) (h:((_z295 G x y).induce {v | v ≠ x}).Adj a b) :
      G.Adj a.val b.val:=by
    rcases h with h|⟨_,h|h⟩
    · exact h
    · exact (a.property h.1).elim
    · exact (b.property h.2).elim
  have connT:(G.induce T).Connected:=by
    apply _z10 e C (fun u v=>hdel x (e u) (e v))
      (fun u v h=>drop _ _ h)
    intro u v h hv
    have hin:v.val ∈ S:=by
      by_contra hn
      exact hv ⟨⟨v.val,Or.inr hn⟩,Subtype.ext rfl⟩
    have hnc:v.val ≠ c:=fun he=>hv ⟨C,Subtype.ext he.symm⟩
    left
    exact Subtype.ext (u.property.resolve_right fun ho=>hnc (only v.val hin u.val ho (drop _ _ h).symm))
  obtain ⟨q⟩:=connT C Y
  let path:=q.toPath
  let f:G.induce T ↪g G:=Embedding.induce T
  have tail:_z303 G T (f C) (f Y) path.val.length:=by
    refine ⟨path.val.map f.toHom,path.property.map f.injective,by simp,?_⟩
    intro v hv
    rw[Walk.support_map,List.mem_map]at hv
    obtain ⟨u,_,rfl⟩:=hv
    exact u.property
  refine ⟨a+path.val.length,d,hd,fun i hi=>?_⟩
  obtain ⟨p,hp,hl,_⟩:=run i hi
  let g:G.induce S ↪g G:=Embedding.induce S
  have head:_z303 G S (g X) (g K) (a+d*i):=by
    refine ⟨p.map g.toHom,hp.map g.injective,by simpa using hl,?_⟩
    intro v hv
    rw[Walk.support_map,List.mem_map]at hv
    obtain ⟨u,_,rfl⟩:=hv
    exact u.property
  obtain ⟨w,hw,hlen,_⟩:=_z267 head tail (fun u hu ht=>ht.resolve_right (fun hn=>hn hu))
  exact ⟨w,hw,hlen.trans (by omega),by simp⟩
private theorem _z164 {V:Type} [Fintype V] [DecidableEq V]
    (H:SimpleGraph V) [DecidableRel H.Adj] {k:ℕ} (x y:V) (ne:x ≠ y)
    (two:IsTwoConn (_z295 H x y))
    (high:∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ H.degree u ∨ k≤ H.degree v) :
    ∃ (D:SimpleGraph V) (_:DecidableRel D.Adj),D.edgeFinset.card≤ H.edgeFinset.card ∧ ¬ D.Adj x y ∧ IsTwoConn (_z295 D x y) ∧
      (∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ D.degree u ∨ k≤ D.degree v) ∧
      _z294 D x y Set.univ ⊆ _z294 H x y Set.univ:=by
  classical
  let D:=H.deleteEdges {s(x,y)}
  have eq:_z295 D x y = _z295 H x y:=by
    ext a b
    constructor
    · rintro (h|h)
      · exact Or.inl h.1
      · exact Or.inr h
    · rintro (h|h)
      · by_cases he:s(a,b)=s(x,y)
        · exact Or.inr ⟨ne,Sym2.eq_iff.mp he⟩
        · exact Or.inl (deleteEdges_adj.mpr ⟨h,he⟩)
      · exact Or.inr h
  have deg (v:V) (hx:v ≠ x) (hy:v ≠ y):D.degree v=H.degree v:=by
    rw[← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext a
    simp[D,hx,hy]
  refine ⟨D,inferInstance,card_le_card (edgeFinset_mono (H.deleteEdges_le _)),by simp[D],eq ▸ two,?_,?_⟩
  · intro u v ux uy vx vy h
    rw[deg u ux uy,deg v vx vy]
    exact high u v ux uy vx vy h
  · rintro n ⟨p,hp,hl,_⟩
    let f:D →g H:=SimpleGraph.Hom.ofLE (H.deleteEdges_le _)
    have h:n ∈ _z294 H (f x) (f y) Set.univ :=
      ⟨p.map f,hp.map Function.injective_id,by simpa using hl,by simp⟩
    exact h
theorem _z252 {W:Type} [Fintype W] [DecidableEq W] {k:ℕ} (hk:3≤ k)
    (G:SimpleGraph W) [origDec:DecidableRel G.Adj] (x y:W) (hxy:x ≠ y)
    (hs:4≤ Fintype.card W) (ht:IsTwoConn (_z295 G x y))
    (hd:∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ G.degree u ∨ k≤ G.degree v)
    (ih:_z220 W k)
    (solve:∀ (D:SimpleGraph W) [DecidableRel D.Adj],D.edgeFinset.card≤ G.edgeFinset.card →
      k+2≤ Fintype.card W → IsTwoConn D → ¬ D.Adj x y →
      (∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ D.degree u ∨ k≤ D.degree v) →
      _z269 (_z294 D x y Set.univ) (k-1)):_z269 (_z294 G x y Set.univ) (k-1):=by
  classical
  by_cases hsmall:Fintype.card W≤ k+1
  · by_cases four:4≤ k
    · exact ⟨2,1,Or.inl rfl,_z36 four hxy hs hsmall hd⟩
    obtain rfl:k=3:=by omega
    exact _z33 (by omega) hxy ht hd
  obtain ⟨D,dec,cost,nonadj,two,high,lift⟩:=_z164 G x y hxy ht hd
  suffices h:_z269 (_z294 D x y Set.univ) (k-1) by
    obtain ⟨a,d,step,run⟩:=h
    exact ⟨a,d,step,fun i hi=>lift (run i hi)⟩
  clear lift hd ht
  rename' G=>orig
  rename' D=>G
  rename' two=>ht
  rename' high=>hd
  by_cases hcut:∀ c:W,(G.induce {v | v ≠ c}).Connected
  · apply solve G cost (by omega) ⟨?_,hcut⟩ nonadj hd
    apply @Connected.mk _ _ _ ⟨x⟩
    intro u v
    obtain ⟨b,_,hb⟩:=exists_mem_notMem_of_card_lt_card (s:={u,v}) (t:=univ) (by
      have:=Finset.card_le_two (a:=u) (b:=v)
      rw[card_univ]; omega)
    simp only[mem_insert,mem_singleton,not_or]at hb
    exact ((hcut b) ⟨u,Ne.symm hb.1⟩ ⟨v,Ne.symm hb.2⟩).map (Embedding.induce _).toHom
  push Not at hcut
  obtain ⟨c,hcut⟩:=hcut
  let A:Finset W:={x,y,c}
  have hA:A.card≤ 3:=(card_insert_le _ _).trans (by have:=card_le_two (a:=y) (b:=c); omega)
  obtain ⟨u,_,hu⟩:=exists_mem_notMem_of_card_lt_card (s:=A) (t:=univ) (by rw[card_univ]; omega)
  obtain ⟨v,_,hv⟩:=exists_mem_notMem_of_card_lt_card (s:=insert u A) (t:=univ)
    (by have:=card_insert_le u A; rw[card_univ]; omega)
  simp only[mem_insert,not_or]at hv
  have high:∃ w ∉ A,k≤ G.degree w:=by
    have hu':=hu
    have hv':=hv.2
    simp only[A,mem_insert,mem_singleton,not_or]at hu' hv'
    exact (hd u v hu'.1 hu'.2.1 hv'.1 hv'.2.1 (Ne.symm hv.1)).elim
      (fun h=>⟨u,hu,h⟩) (fun h=>⟨v,hv.2,h⟩)
  obtain ⟨w,hw,hdeg⟩:=high
  simp only[A,mem_insert,mem_singleton,not_or]at hw
  let U:=univ.erase c
  let C:=_z302 G U w
  let S:Set W:={a | a ∈ C ∨ a=c}
  have hwU:w ∈ U:=mem_erase.mpr ⟨hw.2.2,mem_univ _⟩
  have hwC:w ∈ C:=_z186 hwU
  have hcC:c ∉ C:=fun h=>(mem_erase.mp (_z221 h)).1 rfl
  have only:∀ a ∈ S,∀ b ∉ S,G.Adj a b → a=c:=by
    intro a ha b hb e
    apply ha.resolve_left
    intro hac
    exact _z148 hac (mem_erase.mpr ⟨fun he=>hb (Or.inr he),mem_univ _⟩)
      (fun h=>hb (Or.inl h)) e
  have sz:4≤ Fintype.card S:=by
    let s:S := ⟨w,Or.inl hwC⟩
    have eq:(G.induce S).degree s=G.degree w:=by
      apply degree_induce_of_neighborSet_subset
      intro b hb
      by_contra hn
      exact hw.2.2 (only w s.property b hn hb)
    have lt:=(G.induce S).degree_lt_card_verts s
    omega
  have out:∃ t ∈ U,t ∉ C:=by
    by_contra hall
    push Not at hall
    have eq:C=U:=Finset.Subset.antisymm _z221 hall
    have conn:=_z77 (G:=G) hwU
    change (G.induce (C:Set W)).Connected at conn
    rw[eq]at conn
    apply hcut
    have heq:(U:Set W)={a | a ≠ c}:=by ext; simp[U]
    rwa[heq]at conn
  obtain ⟨t,htU,htC⟩:=out
  have htne:=(mem_erase.mp htU).1
  obtain ⟨p,hp⟩:=(_z116 (U:={a | a ≠ c}) hw.2.2 htne).mp
    ((ht.2 c) ⟨w,hw.2.2⟩ ⟨t,htne⟩)
  obtain ⟨a,ha,b,hb,e,hbp,rest⟩:=_z271 C hwC htC p
  have hbne:b ≠ c:=hp b hbp
  have hnone:=_z148 ha (mem_erase.mpr ⟨hbne,mem_univ _⟩) hb
  obtain ⟨_,h|h⟩:=e.resolve_left hnone
  · obtain ⟨hae,hbe⟩:=h
    subst a
    subst b
    have ax:=(mem_erase.mp (_z221 ha)).1
    exact _z265 G (S:=S) (Or.inl ha) (fun e=>e.elim hb hbne) (Or.inr rfl)
      ax only ht.1 ht.2 hd sz (fun B _ a b lt=>ih B a b k lt (by omega) le_rfl)
  · obtain ⟨hae,hbe⟩:=h
    subst a
    subst b
    have ax:=(mem_erase.mp (_z221 ha)).1
    have flip:_z295 G y x = _z295 G x y:=by
      ext a b
      constructor <;> rintro (h | ⟨ne,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hxy,h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨Ne.symm hxy,h.symm⟩
    rw[← flip]at ht
    apply _z151
    exact _z265 G (S:=S) (Or.inl ha) (fun e=>e.elim hb hbne) (Or.inr rfl)
      ax only ht.1 ht.2 (fun u v uy ux vy vx=>hd u v ux uy vx vy) sz
      (fun B _ a b lt=>ih B a b k lt (by omega) le_rfl)
end DeanRootCores
namespace DeanReduction
open SimpleGraph Finset DeanSeparations DeanProgressions
theorem rooted_path_degree_two:_z162 2:=by
  intro V _ _ G _ x y xy size _ del _
  classical
  obtain ⟨z,_,out⟩:=exists_mem_notMem_of_card_lt_card (s:={x,y}) (t:=univ)
    (by rw[card_univ]; have:=card_le_two (a:=x) (b:=y); omega)
  simp only[mem_insert,mem_singleton,not_or]at out
  let gx:(_z295 G x y).induce {v | v ≠ x} →g G :=
    ⟨Subtype.val,fun {a b} e=>e.resolve_right (fun h=>h.2.elim
      (fun h=>a.property h.1) (fun h=>b.property h.2))⟩
  let gy:(_z295 G x y).induce {v | v ≠ y} →g G :=
    ⟨Subtype.val,fun {a b} e=>e.resolve_right (fun h=>h.2.elim
      (fun h=>b.property h.2) (fun h=>a.property h.1))⟩
  have left:G.Reachable x z:=((del y) ⟨x,xy⟩ ⟨z,out.2⟩).map gy
  have right:G.Reachable z y:=((del x) ⟨z,out.1⟩ ⟨y,xy.symm⟩).map gx
  obtain ⟨p⟩:=left.trans right
  refine ⟨p.toPath.val.length,1,Or.inl rfl,fun i hi=>?_⟩
  obtain rfl:i=0:=by omega
  exact ⟨p.toPath.val,p.toPath.property,by simp,by simp⟩
end DeanReduction
namespace DeanRootCores
open SimpleGraph DeanBlocks DeanSeparations DeanProgressions Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z75 {k:ℕ} (hk:3≤ k) {x y z:V}
    (xy:x ≠ y) (nonadj:¬ G.Adj x y) (xz:G.Adj x z)
    (two:IsTwoConn G) (dx:2≤ G.degree x) (dy:2≤ G.degree y)
    (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w) :
    ∃ (A:Type) (_:Fintype A) (_:DecidableEq A) (F:SimpleGraph A) (_:DecidableRel F.Adj)
      (X Y Z:A) (f:F →g G),Function.Injective f ∧ f X=x ∧ f Y=y ∧ X ≠ Y ∧
        4≤ Fintype.card A ∧ Fintype.card A + F.edgeFinset.card < Fintype.card V + G.edgeFinset.card ∧
        IsTwoConn (_z295 F X Y) ∧ ∀ w,w ≠ X → w ≠ Y → w ≠ Z → k≤ F.degree w:=by
  classical
  let D:=G.deleteEdges {s(x,z)}
  let H:=_z295 D x y
  have yz:y ≠ z:=fun e=>nonadj (e ▸ xz)
  have aug:G≤ _z295 H x z:=by
    intro a b ab
    by_cases eq:s(a,b)=s(x,z)
    · exact Or.inr ⟨xz.ne,Sym2.eq_iff.mp eq⟩
    exact Or.inl (Or.inl (deleteEdges_adj.mpr ⟨ab,eq⟩))
  have twoH:IsTwoConn (_z295 H x z) :=
    ⟨two.1.mono aug,fun r=>(two.2 r).mono (fun _ _ e=>aug e)⟩
  have nx:H.neighborFinset x=insert y ((G.neighborFinset x).erase z):=by
    ext b
    rw[H.mem_neighborFinset]
    simp only[SimpleGraph.mem_neighborFinset,mem_insert,mem_erase,H,_z295,D,deleteEdges_adj,
      Set.mem_singleton_iff,Sym2.eq_iff]
    have ne:=xz.ne
    tauto
  have ny:H.neighborFinset y=insert x (G.neighborFinset y):=by
    ext b
    rw[H.mem_neighborFinset]
    simp only[SimpleGraph.mem_neighborFinset,mem_insert,H,_z295,D,deleteEdges_adj,
      Set.mem_singleton_iff,Sym2.eq_iff]
    tauto
  have zx:=(G.mem_neighborFinset _ _).mpr xz
  have xyn:y ∉ G.neighborFinset x:=fun h=>nonadj ((G.mem_neighborFinset _ _).mp h)
  have yxn:x ∉ G.neighborFinset y:=fun h=>nonadj ((G.mem_neighborFinset _ _).mp h).symm
  have dxH:2≤ H.degree x:=by
    rw[← card_neighborFinset_eq_degree,nx,card_insert_of_notMem (fun h=>xyn (mem_erase.mp h).2),
      card_erase_of_mem zx,card_neighborFinset_eq_degree]
    omega
  have dyH:3≤ H.degree y:=by
    rw[← card_neighborFinset_eq_degree,ny,card_insert_of_notMem yxn,card_neighborFinset_eq_degree]
    omega
  have hH (v:V) (vx:v ≠ x) (vy:v ≠ y) (vz:v ≠ z):k≤ H.degree v:=by
    have eq:H.neighborFinset v=G.neighborFinset v:=by
      ext b
      rw[H.mem_neighborFinset,G.mem_neighborFinset]
      simp[H,_z295,D,vx,vy,vz]
    rw[← card_neighborFinset_eq_degree,eq,card_neighborFinset_eq_degree]
    exact high v vx vy vz
  obtain ⟨A,fi,de,B,dc,X,Y,Z,f,fx,fy,sz,block,hd⟩ :=
    _z181 hk H x y z (_z169 _ xy) twoH dxH (fun _=>dyH) hH
  let F:=D.comap f
  let g:F ↪g D := ⟨f.toEmbedding,Iff.rfl⟩
  let incl:D →g G:=SimpleGraph.Hom.ofLE (G.deleteEdges_le _)
  have uv:X ≠ Y:=fun eq=>xy (fx.symm.trans ((congrArg f eq).trans fy))
  have adj (a b:A):B.Adj a b ↔ D.Adj (f a) (f b) ∨
      (a=X ∧ b=Y) ∨ (a=Y ∧ b=X):=by
    rw[← f.map_rel_iff]
    change (D.Adj (f a) (f b) ∨ (x ≠ y ∧ _)) ↔ _
    simp[← fx,← fy,uv,f.injective.eq_iff]
  have recover:_z295 F X Y=B:=by
    ext a b
    exact (or_congr_right (and_iff_right uv)).trans (adj a b).symm
  have deg (v:A) (vx:v ≠ X) (vy:v ≠ Y):F.degree v=B.degree v:=by
    rw[← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext b
    simp only[mem_neighborFinset,adj,vx,vy,false_and,or_false]
    rfl
  have fewer:D.edgeFinset.card < G.edgeFinset.card:=by
    apply card_lt_card
    apply ssubset_of_subset_of_ne (edgeFinset_mono (G.deleteEdges_le _))
    intro eq
    have h:s(x,z) ∈ D.edgeFinset:=eq ▸ (G.mem_edgeFinset.mpr xz)
    simp[D]at h
  have edges:F.edgeFinset.card≤ D.edgeFinset.card:=by
    simpa only [edgeFinset_card] using Fintype.card_le_of_embedding g.mapEdgeSet
  have verts:=Fintype.card_le_of_embedding f.toEmbedding
  exact ⟨A,fi,de,F,inferInstance,X,Y,Z,incl.comp g.toHom,f.injective,fx,fy,uv,sz,by omega,
    recover ▸ block,fun w wx wy wz=>deg w wx wy ▸ hd w wx wy wz⟩
theorem _z30 {k:ℕ} (hk:3≤ k) {x y z:V}
    (xy:x ≠ y) (nonadj:¬ G.Adj x y) (incident:G.Adj x z ∨ G.Adj y z)
    (two:IsTwoConn G) (dx:2≤ G.degree x) (dy:2≤ G.degree y)
    (high:∀ w,w ≠ x → w ≠ y → w ≠ z → k≤ G.degree w)
    (ih:∀ {W:Type} [Fintype W] [DecidableEq W] (B:SimpleGraph W) [DecidableRel B.Adj]
      (a b:W),Fintype.card W≤ Fintype.card V →
      Fintype.card W + B.edgeFinset.card < Fintype.card V + G.edgeFinset.card →
      a ≠ b → 4≤ Fintype.card W → IsTwoConn (_z295 B a b) →
      (∀ u v,u ≠ a → u ≠ b → v ≠ a → v ≠ b → u ≠ v → k≤ B.degree u ∨ k≤ B.degree v) →
      _z269 (_z294 B a b Set.univ) (k-1)) :
    _z269 (_z294 G x y Set.univ) (k-1):=by
  have forward {a b:V} (ab:a ≠ b) (miss:¬ G.Adj a b) (az:G.Adj a z)
      (da:2≤ G.degree a) (db:2≤ G.degree b)
      (hd:∀ v,v ≠ a → v ≠ b → v ≠ z → k≤ G.degree v) :
      _z269 (_z294 G a b Set.univ) (k-1):=by
    obtain ⟨W,fi,de,B,dc,X,Y,Z,f,inj,fx,fy,ne,sz,lt,aug,deg⟩ :=
      _z75 hk ab miss az two da db hd
    obtain ⟨c,d,step,run⟩:=ih B X Y (Fintype.card_le_of_injective f inj) lt ne sz aug (by
      intro u v ux uy vx vy uv
      by_cases uz:u=Z
      · exact Or.inr (deg v vx vy (fun vz=>uv (uz.trans vz.symm)))
      exact Or.inl (deg u ux uy uz))
    subst a
    subst b
    refine ⟨c,d,step,fun i hi=>?_⟩
    obtain ⟨p,hp,len,_⟩:=run i hi
    exact ⟨p.map f,hp.map inj,by simpa only [Walk.length_map] using len,by simp⟩
  rcases incident with az|bz
  · exact forward xy nonadj az dx dy high
  obtain ⟨c,d,step,run⟩:=forward xy.symm (fun e=>nonadj e.symm) bz dy dx
    (fun v vy vx=>high v vx vy)
  refine ⟨c,d,step,fun i hi=>?_⟩
  obtain ⟨p,hp,len,_⟩:=run i hi
  exact ⟨p.reverse,hp.reverse,by simpa only [Walk.length_reverse] using len,by simp⟩
end DeanRootCores
namespace DeanRootCores
open SimpleGraph Finset DeanBlocks DeanSeparations DeanProgressions DeanPolygons
theorem _z236 (n m:ℕ) :
    ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
      (x y:V) (k:ℕ),Fintype.card V=n → G.edgeFinset.card=m → 2≤ k →
      x ≠ y → 4≤ Fintype.card V → IsTwoConn (_z295 G x y) →
      (∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ G.degree u ∨ k≤ G.degree v) →
      _z269 (_z294 G x y Set.univ) (k-1):=by
  induction n using Nat.strongRecOn generalizing m with
  | ind n outer =>
    induction m using Nat.strongRecOn with
    | ind m inner =>
      intro V fi de G dc x y k hn hm hk xy size aug pairs
      classical
      by_cases base:k=2
      · subst k
        exact DeanReduction.rooted_path_degree_two G x y xy size aug.1 aug.2 pairs
      have three:3≤ k:=by omega
      have ih:_z220 V k:=by
        intro W fiW eqW H dH a b j smaller lower _ ne card con hd
        exact outer _ (by omega) _ H a b j rfl rfl lower ne card con hd
      apply _z252 three G x y xy size aug pairs ih
      intro D instD cost big two nonadj high
      let U:=(univ:Finset V) \ {x,y}
      have inU (v:V):v ∈ U ↔ v ≠ x ∧ v ≠ y:=by simp[U]
      obtain ⟨z,zx,zy,ordinary⟩:∃ z ≠ x,z ≠ y ∧ ∀ v,v ≠ x → v ≠ y → v ≠ z → k≤ D.degree v:=by
        by_cases deficient:∃ z ∈ U,D.degree z < k
        · obtain ⟨z,hz,h⟩:=deficient
          obtain ⟨zx,zy⟩:=(inU z).mp hz
          exact ⟨z,zx,zy,fun v vx vy vz=>(high v z vx vy zx zy vz).resolve_right (Nat.not_le_of_gt h)⟩
        obtain ⟨z,_,hz⟩:=exists_mem_notMem_of_card_lt_card (s:={x,y}) (t:=univ)
          (by rw[card_univ,card_pair xy]; omega)
        simp only[mem_insert,mem_singleton,not_or]at hz
        exact ⟨z,hz.1,hz.2,fun v vx vy _=>Nat.le_of_not_gt (fun h=>deficient ⟨v,(inU v).mpr ⟨vx,vy⟩,h⟩)⟩
      have md (v:V):2≤ D.degree v:=_z215 (by omega) two
      by_cases adjacent:D.Adj x z ∨ D.Adj y z
      · apply _z30 three xy nonadj adjacent two (md x) (md y) ordinary
        intro W fiW deW H decH a b le cheaper ne card con hd
        by_cases small:Fintype.card W < Fintype.card V
        · exact outer _ (by omega) _ H a b k rfl rfl hk ne card con hd
        exact inner _ (by omega) H a b k (by omega) rfl hk ne card con hd
      have both:=not_or.mp adjacent
      have orient (a b:V) (ne:a ≠ b) (ab:¬ D.Adj a b) (az:¬ D.Adj a z) (bz:¬ D.Adj b z)
          (za:z ≠ a) (zb:z ≠ b) (pref:_z211 D a b z)
          (hd:∀ v,v ≠ a → v ≠ b → v ≠ z → k≤ D.degree v) :
          _z269 (_z294 D a b Set.univ) (k-1):=by
        by_cases four:4≤ k
        · by_contra missing
          have cliques (T:Finset V) (c:CliqueCore D a T) (outside:b ∉ insert a T):T.card < k-1:=by
            by_contra! enough
            exact missing (_z243 c two outside enough (by omega))
          have choices:=_z42 four big ne ab pref (md a) (md b) two za zb bz hd cliques ih missing
          exact missing (_z108 four choices pref ab az bz za zb cliques hd (md z) two ih)
        obtain rfl:k=3:=by omega
        exact _z80 big ne ab az bz za zb pref two hd ih
      rcases _z101 (G:=D) x y z with p|p
      · exact orient x y xy nonadj both.1 both.2 zx zy p ordinary
      obtain ⟨a,d,step,run⟩:=orient y x xy.symm (fun e=>nonadj e.symm) both.2 both.1 zy zx p
        (fun v vy vx=>ordinary v vx vy)
      refine ⟨a,d,step,fun i hi=>?_⟩
      obtain ⟨q,sq,len,_⟩:=run i hi
      exact ⟨q.reverse,sq.reverse,by simpa only [Walk.length_reverse] using len,by simp⟩
theorem rooted_all_degrees {k:ℕ} (hk:2≤ k):_z162 k:=by
  intro V _ _ G _ x y xy sz con cut hd
  exact _z236 _ _ G x y k rfl rfl hk xy sz ⟨con,cut⟩ hd
end DeanRootCores
open SimpleGraph DeanSeparations DeanProgressions
private theorem _z255 {V:Type} (H:SimpleGraph V) {x y:V} (xy:x ≠ y) :
    H ⊔ SimpleGraph.fromEdgeSet {s(x,y)} = _z295 H x y:=by
  ext a b
  change (H.Adj a b ∨ (SimpleGraph.edge x y).Adj a b) ↔
    H.Adj a b ∨ (x ≠ y ∧ ((a=x ∧ b=y) ∨ (a=y ∧ b=x)))
  rw[SimpleGraph.edge_adj]
  grind
theorem solution:OMA.R_Arxiv_2605_02731_dean_conjecture_variants_six_le_R1_H1_R1_H2_R1.H1:=by
  intro k hk V _ _ H _ x y xy sz con cut high
  rw[_z255 H xy]at con cut
  obtain ⟨a,d,hd,run⟩:=DeanRootCores.rooted_all_degrees (by omega:2≤ k) H x y xy sz con cut high
  refine ⟨a,d,hd,fun i hi=>?_⟩
  obtain ⟨p,hp,len,_⟩:=run i hi
  exact ⟨p,hp,len⟩
end ChildH1
namespace ChildH2
namespace DeanPolygons
open SimpleGraph
variable {V:Type*} {G:SimpleGraph V}
def _z303 (G:SimpleGraph V) (S:Set V) (x y:V) (n:ℕ):Prop :=
  ∃ p:G.Walk x y,p.IsPath ∧ p.length=n ∧ ∀ v ∈ p.support,v ∈ S
def _z298 (S T:Set V) (v:V):Prop:=∀ z ∈ S,z ∈ T → z=v
private theorem _z275 {S:Set V} {x y:V} (h:G.Adj x y) (hx:x ∈ S) (hy:y ∈ S) :
    _z303 G S x y 1:=by
  refine ⟨.cons h .nil,Walk.IsPath.cons Walk.IsPath.nil (by simpa using h.ne),rfl,?_⟩
  intro v hv
  simp at hv
  rcases hv with rfl | rfl <;> assumption
theorem _z267 {S T:Set V} {x y z:V} {n m:ℕ}
    (p:_z303 G S x y n) (q:_z303 G T y z m) (h:_z298 S T y) :
    _z303 G (S ∪ T) x z (n+m):=by
  rcases p with ⟨p,hp,rfl,hs⟩
  rcases q with ⟨q,hq,rfl,ht⟩
  refine ⟨p.append q,?_,Walk.length_append _ _,?_⟩
  · rw[Walk.isPath_def,Walk.support_append,List.nodup_append']
    refine ⟨hp.support_nodup,hq.support_nodup.tail,List.disjoint_left.mpr ?_⟩
    intro v hv hw
    have eq:=h v (hs v hv) (ht v (List.mem_of_mem_tail hw))
    subst v
    have head:q.support=y :: q.support.tail:=by cases q <;> rfl
    have nd:=hq.support_nodup
    rw[head,List.nodup_cons]at nd
    exact nd.1 hw
  · intro v hv
    rw[Walk.support_append,List.mem_append]at hv
    exact hv.elim (fun hv=>Or.inl (hs v hv)) (fun hv=>Or.inr (ht v (List.mem_of_mem_tail hv)))
inductive Polygon (G:SimpleGraph V):ℕ → V → V → Set V → ℕ → Prop
  | edge (d) {x y} (adj:G.Adj x y):Polygon G d x y {x,y} 0
  | triangle {x u y S T s t} (base:G.Adj x y)
      (left:Polygon G 1 x u S s) (right:Polygon G 1 u y T t) (join:_z298 S T u) :
      Polygon G 1 x y (S ∪ T) (s+t+1)
  | quadrangle {x u v y S T U s t r} (base:G.Adj x y)
      (left:Polygon G 2 x u S s) (middle:Polygon G 2 u v T t)
      (right:Polygon G 2 v y U r) (first:_z298 S T u) (second:_z298 (S ∪ T) U v) :
      Polygon G 2 x y ((S ∪ T) ∪ U) (s+t+r+1)
theorem Polygon.ends {d x y S n} (p:Polygon G d x y S n):x ∈ S ∧ y ∈ S:=by
  induction p with
  | edge=>simp
  | triangle _ _ _ _ hl hr=>exact ⟨Or.inl hl.1,Or.inr hr.2⟩
  | quadrangle _ _ _ _ _ _ hl _ hr=>exact ⟨Or.inl (Or.inl hl.1),Or.inr hr.2⟩
private theorem _z260 {i s t:ℕ} (hi:i≤ s+t) :
    ∃ a≤ s,∃ b≤ t,i=a+b:=by
  refine ⟨min i s,Nat.min_le_right _ _,i-min i s,?_,?_⟩ <;> omega
theorem Polygon.paths {d x y S n} (p:Polygon G d x y S n) :
    ∀ i≤ n,_z303 G S x y (1+d*i):=by
  induction p with
  | edge d h =>
    intro i hi
    have:i=0:=by omega
    simpa[this] using _z275 h (by simp:_ ∈ ({_,_} : Set V)) (by simp)
  | triangle h l r j il ir =>
    intro i hi
    cases i with
    | zero=>simpa using _z275 h (Or.inl l.ends.1) (Or.inr r.ends.2)
    | succ i =>
      obtain ⟨a,ha,b,hb,eq⟩:=_z260 (Nat.le_of_succ_le_succ hi)
      convert _z267 (il a ha) (ir b hb) j using 1
      omega
  | quadrangle h l m r j j' il im ir =>
    intro i hi
    cases i with
    | zero=>simpa using _z275 h (Or.inl (Or.inl l.ends.1)) (Or.inr r.ends.2)
    | succ i =>
      obtain ⟨w,hw,c,hc,eq⟩:=_z260 (Nat.le_of_succ_le_succ hi)
      obtain ⟨a,ha,b,hb,eq'⟩:=_z260 hw
      convert _z267 (_z267 (il a ha) (im b hb) j) (ir c hc) j' using 1
      omega
end DeanPolygons
namespace DeanPolygons
open SimpleGraph
variable {V:Type*} {G:SimpleGraph V}
def _z279 (f:ℕ → V) (n:ℕ):Set V:={v | ∃ i < n,f i=v}
structure BoundaryOrder (G:SimpleGraph V) (n:ℕ) (f:ℕ → V):Prop where
  size:2≤ n
  inj:∀ i < n,∀ j < n,f i=f j → i=j
  step:∀ i,i+1 < n → G.Adj (f i) (f (i+1))
  close:G.Adj (f (n-1)) (f 0)
theorem _z303.enlarge {S T:Set V} {a b l} (p:_z303 G S a b l) (sub:S ⊆ T) :
    _z303 G T a b l:=by
  obtain ⟨w,hw,hl,hs⟩:=p
  exact ⟨w,hw,hl,fun v hv=>sub (hs v hv)⟩
theorem _z303.rev {S:Set V} {a b l} (p:_z303 G S a b l):_z303 G S b a l:=by
  obtain ⟨w,hw,hl,hs⟩:=p
  exact ⟨w.reverse,hw.reverse,by simpa using hl,fun v hv=>hs v (by simpa using hv)⟩
theorem _z224 {f:ℕ → V} {i t:ℕ}
    (inj:∀ a,i≤ a → a≤ i+t → ∀ b,i≤ b → b≤ i+t → f a=f b → a=b)
    (step:∀ a,i≤ a → a < i+t → G.Adj (f a) (f (a+1))) :
    _z303 G (f '' Set.Icc i (i+t)) (f i) (f (i+t)) t:=by
  induction t generalizing i with
  | zero =>
    exact ⟨.nil,Walk.IsPath.nil,rfl,by simp⟩
  | succ t ih =>
    have eq:i + (t+1)=(i+1)+t:=by omega
    obtain ⟨w,hw,hl,hs⟩:=ih (i:=i+1)
      (fun a ha hb b hc hd he=>inj a (by omega) (by omega) b (by omega) (by omega) he)
      (fun a ha hb=>step a (by omega) (by omega))
    rw[eq]
    refine ⟨w.cons (step i (by omega) (by omega)),hw.cons ?_,by simp[hl],?_⟩
    · intro h
      obtain ⟨b,⟨hb,hb'⟩,he⟩:=hs _ h
      have:=inj b (by omega) (by omega) i (by omega) (by omega) he
      omega
    · intro v hv
      simp only[Walk.support_cons,List.mem_cons]at hv
      rcases hv with rfl | hv
      · exact ⟨i,⟨by omega,by omega⟩,rfl⟩
      obtain ⟨b,⟨hb,hb'⟩,he⟩:=hs _ hv
      exact ⟨b,⟨by omega,by omega⟩,he⟩
theorem _z268 {n f} (b:BoundaryOrder G n f) {i t:ℕ} (ht:t < n) :
    _z303 G (_z279 f n) (f (i%n)) (f ((i+t)%n)) t:=by
  have hn:=b.size
  let g:=fun a=>f (a%n)
  apply _z303.enlarge (_z224 (G:=G) (f:=g) (i:=i) (t:=t) ?_ ?_)
  · rintro _ ⟨a,_,rfl⟩
    exact ⟨a%n,Nat.mod_lt _ (by omega),rfl⟩
  · intro a ha ha' c hc hc' h
    have he:=b.inj _ (Nat.mod_lt a (by omega)) _ (Nat.mod_lt c (by omega)) h
    have ea:=Nat.mod_add_div a n
    have ec:=Nat.mod_add_div c n
    by_contra hne
    rcases lt_trichotomy (a/n) (c/n) with hlt | heq | hgt
    · have:=Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
      rw[Nat.mul_succ]at this
      omega
    · rw[heq]at ea
      omega
    · have:=Nat.mul_le_mul_left n (Nat.succ_le_of_lt hgt)
      rw[Nat.mul_succ]at this
      omega
  · intro a _ _
    have hm:=Nat.mod_lt a (by omega:0 < n)
    change G.Adj (f (a%n)) (f ((a+1)%n))
    rw[Nat.add_mod,Nat.mod_eq_of_lt (by omega:1 < n)]
    by_cases h:a%n+1 < n
    · rw[Nat.mod_eq_of_lt h]
      exact b.step _ h
    · rw[show a%n+1=n by omega,Nat.mod_self,show a%n=n-1 by omega]
      exact b.close
theorem BoundaryOrder.arcs {n f} (b:BoundaryOrder G n f) {i j:ℕ} (hij:i < j) (hj:j < n) :
    _z303 G (_z279 f n) (f i) (f j) (j-i) ∧
    _z303 G (_z279 f n) (f i) (f j) (n-(j-i)):=by
  constructor
  · simpa only [Nat.mod_eq_of_lt (by omega:i < n),show i+(j-i)=j by omega,
      Nat.mod_eq_of_lt hj] using _z268 b (i:=i) (t:=j-i) (by omega)
  · simpa only [Nat.mod_eq_of_lt hj,show j+(n-(j-i))=i+n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega:i<n)] using (_z268 b (i:=j) (t:=n-(j-i)) (by omega)).rev
inductive EarPolygon (G:SimpleGraph V) (d:ℕ):ℕ → (ℕ → V) → Prop
  | edge {f} (boundary:BoundaryOrder G 2 f):EarPolygon G d 2 f
  | rotate {n f g} (old:EarPolygon G d n f) (r:ℕ) (hr:r<n)
      (eq:∀ i<n,g i=f ((i+r)%n)):EarPolygon G d n g
  | grow {n f g} (old:EarPolygon G d n f) (boundary:BoundaryOrder G (n+d) g)
      (eq:∀ i<n,f i=g i):EarPolygon G d (n+d) g
def _z274 (n d gap l:ℕ):Prop :=
  min gap (n-gap)≤ l ∧ l≤ max gap (n-gap) ∧ l%d=gap%d
def _z280 (G:SimpleGraph V) (n d:ℕ) (f:ℕ → V):Prop :=
  ∀ i j,i<j → j<n → ∀ l,_z274 n d (j-i) l → _z303 G (_z279 f n) (f i) (f j) l
theorem _z264 {S:Set V} {a b c:V} {l}
    (p:_z303 G S a b l) (e:G.Adj b c) (fresh:c ∉ S) :
    _z303 G (insert c S) a c (l+1):=by
  obtain ⟨w,hw,hl,hs⟩:=p.rev
  apply _z303.rev
  refine ⟨w.cons e.symm,hw.cons (fun h=>fresh (hs _ h)),by simp[hl],?_⟩
  intro v hv
  simp only[Walk.support_cons,List.mem_cons]at hv
  exact hv.elim Or.inl (fun h=>Or.inr (hs _ h))
theorem _z230 {n d g e a b l:ℕ} (hd:d=1 ∨ d=2)
    (ha:g+e=a) (hb:b≤ (n-g)+e) (hb' : (n-g)+e≤ b+d)
    (lo:min a b≤ l) (hi:l≤ max a b) (nb:l≠b)
    (mod:l%d=a%d) (same:a%d=b%d):_z274 n d g (l-e) ∧ e≤ l:=by
  have step:b<l → b+d≤ l:=by rcases hd with rfl|rfl <;> omega
  have cases:(g+e≤ l ∧ l≤ (n-g)+e) ∨ ((n-g)+e≤ l ∧ l≤ g+e):=by
    by_cases h:a<b
    · rw[min_eq_left h.le]at lo
      rw[max_eq_right h.le]at hi
      exact Or.inl ⟨by omega,by omega⟩
    · rw[min_eq_right (by omega)]at lo
      rw[max_eq_left (by omega)]at hi
      exact Or.inr ⟨hb'.trans (step (by omega)),by omega⟩
  have enough:e≤ l:=by rcases cases with h|h <;> omega
  refine ⟨⟨?_,?_,?_⟩,enough⟩
  · rcases cases with h|h
    · exact (min_le_left _ _).trans (by omega)
    · exact (min_le_right _ _).trans (by omega)
  · rcases cases with h|h
    · exact (show l-e≤ n-g by omega).trans (le_max_right _ _)
    · exact (show l-e≤ g by omega).trans (le_max_left _ _)
  · rcases hd with rfl|rfl <;> omega
theorem _z262 {n d f g} (hd:d=1 ∨ d=2) (hn:2≤ n)
    (par:d=2 → n%2=0)
    (old:_z280 G n d f) (b:BoundaryOrder G (n+d) g)
    (eq:∀ i<n,f i=g i):_z280 G (n+d) d g:=by
  let S:=_z279 g n
  let T:=_z279 g (n+d)
  have pos:0<d:=by omega
  have incl:_z279 f n ⊆ S:=by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,hi,(eq i hi).symm⟩
  have enlarge:S ⊆ T:=by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,by omega,rfl⟩
  have prior (i j l:ℕ) (hij:i<j) (hj:j<n) (hl:_z274 n d (j-i) l) :
      _z303 G S (g i) (g j) l:=by
    rw[← eq i (by omega),← eq j hj]
    exact (old i j hij hj l hl).enlarge incl
  have mem (i:ℕ) (hi:i<n+d):g i ∈ T := ⟨i,hi,rfl⟩
  have fresh (i:ℕ) (ha:n≤ i) (hb:i<n+d):g i ∉ S:=by
    rintro ⟨j,hj,he⟩
    have:=b.inj j (by omega) i hb he
    omega
  have leftEdge:G.Adj (g (n-1)) (g n):=by
    convert b.step (n-1) (by omega) using 2; omega
  have lastEdge:G.Adj (g 0) (g (n+d-1)):=b.close.symm
  have extendLast (i j l:ℕ) (hj:n≤ j) (hj' : j<n+d)
      (p:_z303 G S (g i) (g (n-1)) l) :
      _z303 G T (g i) (g j) (l+(j-(n-1))):=by
    have q:=_z264 p leftEdge (fresh n (by omega) (by omega))
    by_cases h:j=n
    · subst j
      simpa only [show n-(n-1)=1 by omega] using q.enlarge (Set.insert_subset (mem _ (by omega)) enlarge)
    have hj1:j=n+1:=by omega
    subst j
    have ne:g (n+1) ≠ g n:=fun e=>by
      have:=b.inj _ (by omega) _ (by omega) e
      omega
    have q':=_z264 q (b.step n (by omega)) (by
      simpa only [Set.mem_insert_iff,not_or] using And.intro ne (fresh (n+1) (by omega) (by omega)))
    convert q'.enlarge (Set.insert_subset (mem _ (by omega)) (Set.insert_subset (mem _ (by omega)) enlarge)) using 1
    omega
  have extendFirst (i j l:ℕ) (hj:n≤ j) (hj' : j<n+d)
      (p:_z303 G S (g i) (g 0) l) :
      _z303 G T (g i) (g j) (l+(n+d-j)):=by
    have q:=_z264 p lastEdge (fresh (n+d-1) (by omega) (by omega))
    by_cases h:j=n+d-1
    · rw[h,show n+d-(n+d-1)=1 by omega]
      exact q.enlarge (Set.insert_subset (mem _ (by omega)) enlarge)
    have hj1:j+1=n+d-1:=by omega
    have e:=(b.step j (by omega)).symm
    rw[hj1]at e
    have ne:g j ≠ g (n+d-1):=fun he=>h (b.inj _ hj' _ (by omega) he)
    have q':=_z264 q e (by
      simpa only [Set.mem_insert_iff,not_or] using And.intro ne (fresh j hj hj'))
    convert q'.enlarge (Set.insert_subset (mem _ hj') (Set.insert_subset (mem _ (by omega)) enlarge)) using 1
    omega
  intro i j hij hj l hl
  obtain ⟨arc,other⟩:=b.arcs hij hj
  by_cases h₁:l=j-i
  · exact h₁ ▸ arc
  by_cases h₂:l=n+d-(j-i)
  · exact h₂ ▸ other
  by_cases jo:j<n
  · apply (prior i j l hij jo ?_).enlarge enlarge
    unfold _z274 at *
    rcases hd with rfl|rfl <;> omega
  by_cases io:i<n
  · have hcases :
        (i<n-1 ∧ _z274 n d (n-1-i) (l-(j-(n-1))) ∧ j-(n-1)≤ l) ∨
        (0 < i ∧ _z274 n d i (l-(n+d-j)) ∧ n+d-j≤ l):=by
      obtain ⟨low,high,mod⟩:=hl
      have gap:(j-i)%d=(n+d-(j-i))%d:=by
        rcases hd with rfl|rfl
        · omega
        · have:=par rfl
          omega
      by_cases hi:i<n-1
      · left
        refine ⟨hi,_z230 (a:=j-i) (b:=n+d-(j-i)) hd (by omega)
          (by rcases hd with rfl|rfl <;> omega) (by rcases hd with rfl|rfl <;> omega)
          low high h₂ mod gap⟩
      · right
        refine ⟨by omega,_z230 (a:=n+d-(j-i)) (b:=j-i) hd (by omega)
          (by rcases hd with rfl|rfl <;> omega) (by rcases hd with rfl|rfl <;> omega)
          (by omega) (by omega) h₁ (mod.trans gap) gap.symm⟩
    rcases hcases with ⟨hi,hr,hb⟩ | ⟨hi,hr,hb⟩
    · simpa only [Nat.sub_add_cancel hb] using extendLast i j _ (by omega) hj
        (prior _ _ _ hi (by omega) hr)
    · convert extendFirst i j (l-(n+d-j)) (by omega) hj
        (prior 0 i _ hi io (by simpa using hr)).rev using 1; omega
  have htwo:d=2:=by omega
  subst d
  have he:=par rfl
  have hiEq:i=n:=by omega
  subst i
  obtain rfl:j=n+1:=by omega
  have hr:_z274 n 2 (n-1-0) (l-2):=by unfold _z274 at *; omega
  have q:=_z264 (prior 0 (n-1) (l-2) (by omega) (by omega) hr) leftEdge
    (fresh n (by omega) (by omega))
  have e:G.Adj (g 0) (g (n+1)):=by simpa only [show n+2-1=n+1 by omega] using lastEdge
  have ne:g (n+1) ≠ g n:=fun h=>by
    have:=b.inj _ (by omega) _ (by omega) h
    omega
  have q':=_z264 q.rev e (by
    simpa only [Set.mem_insert_iff,not_or] using And.intro ne (fresh (n+1) (by omega) (by omega)))
  convert q'.enlarge (Set.insert_subset (mem _ (by omega)) (Set.insert_subset (mem _ (by omega)) enlarge)) using 1
  unfold _z274 at hl
  omega
theorem _z244 {n d f g} (hd:d=1 ∨ d=2) (par:d=2 → n%2=0)
    (old:_z280 G n d f) {r:ℕ} (hr:r<n) (eq:∀ i<n,g i=f ((i+r)%n)) :
    _z280 G n d g:=by
  have shift (z:ℕ) (hz:z<n) :
      (z+r)%n=if z+r<n then z+r else z+r-n:=by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw[Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have incl:_z279 f n ⊆ _z279 g n:=by
    rintro _ ⟨a,ha,rfl⟩
    by_cases h:r≤ a
    · refine ⟨a-r,by omega,?_⟩
      rw[eq _ (by omega),show a-r+r=a by omega,Nat.mod_eq_of_lt ha]
    · refine ⟨n-r+a,by omega,?_⟩
      rw[eq _ (by omega),show n-r+a+r=a+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt ha]
  intro i j hij hj l hl
  have hi:i<n:=by omega
  rw[eq i hi,eq j hj,shift i hi,shift j hj]
  split_ifs with h₁ h₂ h₃
  · exact (old _ _ (by omega) (by omega) l (by simpa only [show j+r-(i+r)=j-i by omega] using hl)).enlarge incl
  · apply _z303.rev
    apply (old _ _ (by omega) (by omega) l ?_).enlarge incl
    unfold _z274 at *
    rcases hd with rfl|rfl <;> omega
  · omega
  · exact (old _ _ (by omega) (by omega) l (by simpa only [show j+r-n-(i+r-n)=j-i by omega] using hl)).enlarge incl
theorem EarPolygon.pair_paths {n d f} (p:EarPolygon G d n f) (hd:d=1 ∨ d=2)
    {i j l:ℕ} (hij:i<j) (hj:j<n) (hl:_z274 n d (j-i) l) :
    _z303 G (_z279 f n) (f i) (f j) l:=by
  suffices 2≤ n ∧ (d=2 → n%2=0) ∧ _z280 G n d f from this.2.2 i j hij hj l hl
  clear hl hj hij i j l
  induction p with
  | edge b =>
    refine ⟨by omega,fun _=>rfl,?_⟩
    intro i j hij hj l hl
    obtain ⟨arc,_⟩:=b.arcs hij hj
    unfold _z274 at hl
    rwa[show l=j-i by omega]
  | rotate p r hr eq ih=>exact ⟨ih.1,ih.2.1,_z244 hd ih.2.1 ih.2.2 hr eq⟩
  | grow p b eq ih =>
    exact ⟨b.size,fun h=>by have:=ih.2.1 h; omega,_z262 hd ih.1 ih.2.1 ih.2.2 b eq⟩
end DeanPolygons
namespace DeanPolygons
open SimpleGraph
variable {V:Type*} {G:SimpleGraph V}
theorem _z161 {x:V} {p:G.Walk x x} (hp:p.IsCycle) :
    BoundaryOrder G p.length p.getVert:=by
  have hn:=hp.three_le_length
  refine ⟨by omega,fun i hi j hj eq=>hp.getVert_injOn' (by change i≤ _; omega)
    (by change j≤ _; omega) eq,fun i hi=>p.adj_getVert_succ (by omega),?_⟩
  simpa only [show p.length-1+1=p.length by omega,Walk.getVert_length,Walk.getVert_zero]
    using p.adj_getVert_succ (i:=p.length-1) (by omega)
lemma _z263 {n f} (b:BoundaryOrder G n f):BoundaryOrder G 2 f:=by
  have hn:=b.size
  have adj:G.Adj (f 0) (f 1):=b.step 0 (by omega)
  refine ⟨by omega,fun i hi j hj eq=>b.inj i (by omega) j (by omega) eq,?_,adj.symm⟩
  intro i hi
  obtain rfl:i=0:=by omega
  exact adj
theorem _z237 {d:ℕ} (hc:2+d ∈ G.cycleLengths) :
    ∃ f,EarPolygon G d (2+d) f:=by
  obtain ⟨x,p,hp,hl⟩:=hc
  have b:=_z161 hp
  rw[hl]at b
  exact ⟨p.getVert,.grow (.edge (_z263 b)) b (fun _ _=>rfl)⟩
theorem BoundaryOrder.rotate {n f g} (b:BoundaryOrder G n f) {r} (hr:r<n)
    (eq:∀ i<n,g i=f ((i+r)%n)):BoundaryOrder G n g:=by
  have hn:=b.size
  have shift (z:ℕ) (hz:z<n) :
      (z+r)%n=if z+r<n then z+r else z+r-n:=by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw[Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  refine ⟨hn,?_,?_,?_⟩
  · intro i hi j hj h
    rw[eq _ hi,eq _ hj]at h
    have he:=b.inj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) h
    rw[shift i hi,shift j hj]at he
    split_ifs at he <;> omega
  · intro i hi
    rw[eq i (by omega),eq _ hi,shift i (by omega),shift _ hi]
    split_ifs with h h' h''
    · rw[show i+1+r=(i+r)+1 by omega]
      exact b.step _ (by omega)
    · rw[show i+r=n-1 by omega,show i+1+r-n=0 by omega]
      exact b.close
    · omega
    · convert b.step (i+r-n) (by omega) using 2; omega
  · rw[eq _ (by omega),eq 0 (by omega),Nat.zero_add,Nat.mod_eq_of_lt hr,shift _ (by omega)]
    split_ifs with h
    · obtain rfl:r=0:=by omega
      simpa using b.close
    · convert b.step (n-1+r-n) (by omega) using 2; omega
theorem EarPolygon.boundary {n d f} (p:EarPolygon G d n f):BoundaryOrder G n f:=by
  induction p with
  | edge b=>exact b
  | rotate _ _ hr eq ih=>exact ih.rotate hr eq
  | grow _ b _ _=>exact b
theorem EarPolygon.order_le [Fintype V] {n d f} (p:EarPolygon G d n f) :
    n≤ Fintype.card V:=by
  have:=Fintype.card_le_of_injective (fun i:Fin n=>f i.val) (fun i j eq =>
    Fin.ext (p.boundary.inj _ i.isLt _ j.isLt eq))
  simpa using this
theorem _z143 [Fintype V] {d:ℕ} (hc:2+d ∈ G.cycleLengths)
    (score:ℕ → (ℕ → V) → ℕ) (limit:ℕ) (bound:∀ n f,EarPolygon G d n f → score n f≤ limit) :
    ∃ n f,EarPolygon G d n f ∧ 2+d≤ n ∧
      (∀ m g,EarPolygon G d m g → m≤ n) ∧ (∀ g,EarPolygon G d n g → score n g≤ score n f):=by
  classical
  let P:=fun m=>∃ g,EarPolygon G d m g
  obtain ⟨seed,hseed⟩:=_z237 hc
  let n:=Nat.findGreatest P (Fintype.card V)
  have hn:P n:=Nat.findGreatest_spec hseed.order_le ⟨seed,hseed⟩
  obtain ⟨g,hg⟩:=hn
  let Q:=fun s=>∃ f,EarPolygon G d n f ∧ score n f=s
  have hQ:Q (Nat.findGreatest Q limit) :=
    Nat.findGreatest_spec (bound n g hg) ⟨g,hg,rfl⟩
  obtain ⟨f,hf,eq⟩:=hQ
  exact ⟨n,f,hf,Nat.le_findGreatest hseed.order_le ⟨seed,hseed⟩,
    fun _ g h=>Nat.le_findGreatest h.order_le ⟨g,h⟩,
    fun g h=>eq ▸ Nat.le_findGreatest (P:=Q) (bound n g h) ⟨g,h,rfl⟩⟩
theorem EarPolygon.contains_cycle {n d f} (p:EarPolygon G d n f) (hd:d=1 ∨ d=2)
    {m:ℕ} (hm:3≤ m) (hn:m≤ n) (step:(m-1)%d=1%d):m ∈ G.cycleLengths:=by
  have hsize:=p.boundary.size
  have hr:_z274 n d (1-0) (m-1):=by unfold _z274; simp only[Nat.sub_zero]; omega
  obtain ⟨w,hw,hl,_⟩:=p.pair_paths hd (i:=0) (j:=1) (by omega) (by omega) hr
  let c:=w.cons (p.boundary.step 0 (by omega)).symm
  exact ⟨_,c,Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa[c] using hw,by simp[c,hl]; omega⟩,by simp[c,hl]; omega⟩
theorem _z24 [Fintype V] {k:ℕ} (hk:3≤ k)
    (htri:3 ∈ G.cycleLengths) (hno:¬ ∃ m ∈ G.cycleLengths,k ∣ m) :
    ∃ n f,EarPolygon G 1 n f ∧ 3≤ n ∧ n < k ∧
      ∀ m g,EarPolygon G 1 m g → m≤ n:=by
  obtain ⟨n,f,p,hn,hm,_⟩:=_z143 (d:=1) htri (fun _ _=>0) 0 (by simp)
  refine ⟨n,f,p,hn,?_,hm⟩
  by_contra! h
  exact hno ⟨k,p.contains_cycle (Or.inl rfl) hk h (by omega),dvd_refl k⟩
end DeanPolygons
namespace DeanPolygons
open SimpleGraph Finset
variable {V:Type} {G:SimpleGraph V}
theorem _z277 {n f} (p:EarPolygon G 1 n f) {w:V}
    (out:w ∉ _z279 f n) (last:G.Adj (f (n-1)) w) (first:G.Adj w (f 0)) :
    ∃ g,EarPolygon G 1 (n+1) g:=by
  let g:=fun i=>if i=n then w else f i
  have hn:=p.boundary.size
  have old (i:ℕ) (hi:i<n):g i=f i:=if_neg (by omega)
  have fresh (i:ℕ) (hi:i<n):f i ≠ w:=fun he=>out ⟨i,hi,he⟩
  refine ⟨g,.grow p ⟨by omega,?_,?_,?_⟩ (fun i hi=>(old i hi).symm)⟩
  · intro i hi j hj h
    by_cases ei:i=n <;> by_cases ej:j=n
    · omega
    · subst i
      rw[old j (by omega)]at h
      exact (fresh j (by omega) (by simpa[g] using h.symm)).elim
    · subst j
      rw[old i (by omega)]at h
      exact (fresh i (by omega) (by simpa[g] using h)).elim
    · exact p.boundary.inj i (by omega) j (by omega) (by simpa[g,ei,ej] using h)
  · intro i hi
    rw[old i (by omega)]
    by_cases e:i+1=n
    · rw[e,show g n=w by simp[g],show i=n-1 by omega]
      exact last
    · rw[old _ (by omega)]
      exact p.boundary.step _ (by omega)
  · simpa[g,show 0 ≠ n by omega] using first
theorem _z228 {n f} (p:EarPolygon G 1 n f) {i:ℕ} (hi:i<n) {w:V}
    (out:w ∉ _z279 f n) (here:G.Adj (f i) w) (prev:G.Adj (f ((n-1+i)%n)) w) :
    ∃ g,EarPolygon G 1 (n+1) g:=by
  have size:=p.boundary.size
  let g:=fun j=>f ((j+i)%n)
  have q:EarPolygon G 1 n g:=.rotate p i hi (by intros; rfl)
  exact _z277 q (by rintro ⟨j,_,h⟩; exact out ⟨_,Nat.mod_lt _ (by omega),h⟩)
    prev (by simpa[g,Nat.mod_eq_of_lt hi] using here.symm)
theorem _z40 [DecidableEq V] [DecidableRel G.Adj] {n f}
    (p:EarPolygon G 1 n f) (maximal:∀ g,¬ EarPolygon G 1 (n+1) g)
    {w:V} (out:w ∉ _z279 f n) :
    2 * ((range n).filter (fun i=>G.Adj w (f i))).card≤ n:=by
  classical
  let A:=(range n).filter fun i=>G.Adj w (f i)
  let prev:=fun i:ℕ=>(n-1+i)%n
  have size:=p.boundary.size
  have ev (i:ℕ) (hi:i<n):prev i=if i=0 then n-1 else i-1:=by
    split_ifs with hz
    · simp[prev,hz,Nat.mod_eq_of_lt (show n-1<n by omega)]
    · dsimp[prev]
      rw[Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  have inj:Set.InjOn prev (↑A:Set ℕ):=by
    intro i hi j hj e
    have bi:=mem_range.mp (mem_filter.mp hi).1
    have bj:=mem_range.mp (mem_filter.mp hj).1
    rw[ev i bi,ev j bj]at e
    split_ifs at e <;> omega
  have sub:A.image prev ⊆ range n \ A:=by
    intro j hj
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hj
    obtain ⟨bi,ei⟩:=mem_filter.mp hi
    refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),fun h=>?_⟩
    obtain ⟨g,q⟩:=_z228 p (mem_range.mp bi) out ei.symm (mem_filter.mp h).2.symm
    exact maximal g q
  have h:=card_le_card sub
  rw[card_image_of_injOn inj,card_sdiff_of_subset (filter_subset ..),card_range]at h
  have hle:=card_le_card (show A ⊆ range n from filter_subset ..)
  rw[card_range]at hle
  change A.card≤ n-A.card at h
  change 2*A.card≤ n
  omega
end DeanPolygons
namespace DeanPolygons
open SimpleGraph
variable {V:Type*} {G:SimpleGraph V}
def _z299 (n r i:ℕ):=if r≤ i then i-r else n-r+i
theorem _z284 {n r i:ℕ} (hr:r<n) (hi:i<n):_z299 n r i<n:=by
  unfold _z299
  split <;> omega
theorem _z209 {n r i:ℕ} (hr:r<n) (hi:i<n) :
    (_z299 n r i+r)%n=i:=by
  unfold _z299
  split_ifs with h
  · rw[Nat.sub_add_cancel h,Nat.mod_eq_of_lt hi]
  · rw[show n-r+i+r=i+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
theorem _z218 {n f} (b:BoundaryOrder G n f) (A B:Bool → ℕ)
    (ha:∀ i,A i<n) (hb:∀ i,B i<n) (da:∀ i,A i ≠ A (!i)) (db:∀ i,B i ≠ B (!i)) :
    ∃ (i j:Bool) (S T:Set V) (l m:ℕ),
      S ⊆ _z279 f n ∧ T ⊆ _z279 f n ∧ Disjoint S T ∧
      _z303 G S (f (A i)) (f (B j)) l ∧ _z303 G T (f (A (!i))) (f (B (!j))) m:=by
  classical
  let delta (x:Bool × Bool):=_z299 n (A x.1) (B x.2)
  obtain ⟨⟨i,j⟩,_,least⟩:=Finset.univ.exists_min_image delta Finset.univ_nonempty
  let r:=A i
  let s:=_z299 n r (B j)
  let a:=_z299 n r (A (!i))
  let t:=_z299 n r (B (!j))
  have rr:=ha i
  have sN:s<n:=_z284 rr (hb j)
  have aN:a<n:=_z284 rr (ha (!i))
  have tN:t<n:=_z284 rr (hb (!j))
  have ltBlue:s<t:=by
    have h:s≤ t:=least (i,!j) (Finset.mem_univ _)
    have hs:=_z209 rr (hb j)
    have ht:=_z209 rr (hb (!j))
    change (s+r)%n=B j at hs
    change (t+r)%n=B (!j) at ht
    exact lt_of_le_of_ne h (fun he=>db j (hs.symm.trans (he ▸ ht)))
  have ltRed:s<a:=by
    have h:s≤ _z299 n (A (!i)) (B j):=least (!i,j) (Finset.mem_univ _)
    have neq:=da i
    have hr':=ha (!i)
    have hj:=hb j
    dsimp[s,a,r,_z299]at h ⊢
    split_ifs at h <;> split_ifs <;> omega
  let g:=fun k=>f ((k+r)%n)
  have bg:BoundaryOrder G n g:=b.rotate rr (fun _ _=>rfl)
  have shift (k:ℕ) (hk:k<n):g (_z299 n r k)=f k:=congrArg f (_z209 rr hk)
  have atZero:g 0=f (A i):=by simp[g,r,Nat.mod_eq_of_lt rr]
  let low:=min a t
  let high:=max a t
  have lh:low≤ high:=by dsimp[low,high]; omega
  have highN:high<n:=by dsimp[high]; omega
  have lowS:s<low:=by dsimp[low]; omega
  have interval (l h:ℕ) (ord:l≤ h) (bound:h<n) :
      _z303 G (g '' Set.Icc l h) (g l) (g h) (h-l):=by
    have q:=_z224 (G:=G) (f:=g) (i:=l) (t:=h-l)
      (fun a _ ha b _ hb eq=>bg.inj a (by omega) b (by omega) eq)
      (fun a _ ha=>bg.step a (by omega))
    simpa only [Nat.add_sub_of_le ord] using q
  let S:=g '' Set.Icc 0 s
  let T:=g '' Set.Icc low high
  have subset (l h:ℕ):g '' Set.Icc l h ⊆ _z279 f n:=by
    rintro _ ⟨k,_,rfl⟩
    exact ⟨(k+r)%n,Nat.mod_lt _ (by omega),rfl⟩
  refine ⟨i,j,S,T,s,high-low,subset _ _,subset _ _,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨k,⟨_,hk⟩,rfl⟩ ⟨l,⟨hl,hl'⟩,he⟩
    have:=bg.inj l (by omega) k (by omega) he
    omega
  · simpa only [Nat.sub_zero,atZero,show g s=f (B j) from shift _ (hb j)] using interval 0 s (by omega) sN
  · have q:=interval low high lh highN
    have sa:g a=f (A (!i)):=shift _ (ha _)
    have st:g t=f (B (!j)):=shift _ (hb _)
    by_cases h:a≤ t
    · simpa only [T,← sa,← st,show low=a from min_eq_left h,show high=t from max_eq_right h] using q
    · have h':=le_of_not_ge h
      simpa only [T,← sa,← st,show low=t from min_eq_right h',show high=a from max_eq_left h'] using q.rev
end DeanPolygons
namespace DeanBlocks
open SimpleGraph Finset
def IsTwoConn {W:Type*} (G:SimpleGraph W):Prop :=
  G.Connected ∧ ∀ c:W,(G.induce {v:W | v ≠ c}).Connected
lemma _z191 {W:Type*} {G:SimpleGraph W} {U:Set W}
    {u v:{w:W // w ∈ U}} (h:(G.induce U).Adj u v):G.Adj u.1 v.1:=h
def _z289 {W:Type*} {G:SimpleGraph W} {U:Set W} :
    ∀ {a b:{v:W // v ∈ U}},(G.induce U).Walk a b → G.Walk a.1 b.1
  | _,_,.nil=>.nil
  | _,_,.cons hadj rest=>.cons (_z191 hadj) (_z289 rest)
lemma _z71 {W:Type*} {G:SimpleGraph W} {U:Set W}
    {a b:{v:W // v ∈ U}} (p:(G.induce U).Walk a b) :
    ∀ w ∈ (_z289 p).support,w ∈ U:=by
  induction p with
  | @nil u =>
    intro w hw
    dsimp only [_z289]at hw
    simp only[Walk.support_nil,List.mem_singleton]at hw
    subst hw
    exact u.2
  | @cons u _ _ _ rest ih =>
    intro w hw
    dsimp only [_z289]at hw
    simp only[Walk.support_cons,List.mem_cons]at hw
    rcases hw with rfl | hw
    · exact u.2
    · exact ih w hw
def _z288 {W:Type*} {G:SimpleGraph W} {U:Set W} :
    ∀ {a b:W} (ha:a ∈ U) (hb:b ∈ U) (p:G.Walk a b),
      (∀ w ∈ p.support,w ∈ U) → (G.induce U).Walk ⟨a,ha⟩ ⟨b,hb⟩
  | _,_,_,_,.nil,_=>.nil
  | _,_,ha,hb,.cons (v:=c) hadj rest,hmem =>
    let hc:c ∈ U:=hmem c (by simp)
    let hadj' : (G.induce U).Adj ⟨_,ha⟩ ⟨c,hc⟩:=hadj
    .cons hadj' (_z288 hc hb rest (fun w hw ↦ hmem w (by simp[hw])))
lemma _z116 {W:Type*} {G:SimpleGraph W} {U:Set W} {a b:W}
    (ha:a ∈ U) (hb:b ∈ U) :
    (G.induce U).Reachable ⟨a,ha⟩ ⟨b,hb⟩ ↔
      ∃ p:G.Walk a b,∀ w ∈ p.support,w ∈ U:=by
  constructor
  · rintro ⟨p⟩
    exact ⟨_z289 p,_z71 p⟩
  · rintro ⟨p,hp⟩
    exact ⟨_z288 ha hb p hp⟩
lemma _z59 {W:Type*} {G:SimpleGraph W} {U:Set W} (b:W) (hb:b ∈ U)
    (hreach:∀ a (ha:a ∈ U),(G.induce U).Reachable ⟨b,hb⟩ ⟨a,ha⟩) :
    (G.induce U).Connected :=
  @Connected.mk _ (G.induce U)
    (fun ⟨x,hx⟩ ⟨y,hy⟩ ↦ (hreach x hx).symm.trans (hreach y hy)) ⟨⟨b,hb⟩⟩
lemma _z271 {W:Type*} [DecidableEq W] {G:SimpleGraph W}
    (Q:Finset W) {q z:W} (hq:q ∈ Q) (hz:z ∉ Q) (p:G.Walk q z) :
    ∃ q' ∈ Q,∃ w ∉ Q,G.Adj q' w ∧ w ∈ p.support ∧
      ∃ r:G.Walk q q',∀ t ∈ r.support,t ∈ Q ∧ t ∈ p.support:=by
  induction p with
  | nil=>exact (hz hq).elim
  | @cons a b c hadj rest ih =>
    by_cases hb:b ∈ Q
    · obtain ⟨q',hq'Q,w,hwQ,hadj',hwp,r,hr⟩:=ih hb hz
      refine ⟨q',hq'Q,w,hwQ,hadj',by simp[hwp],.cons hadj r,?_⟩
      intro t ht
      simp only[Walk.support_cons,List.mem_cons]at ht
      rcases ht with rfl | ht
      · exact ⟨hq,by simp⟩
      · exact ⟨(hr t ht).1,by simp[(hr t ht).2]⟩
    · refine ⟨a,hq,b,hb,hadj,by simp,.nil,?_⟩
      intro t ht
      simp only[Walk.support_nil,List.mem_singleton]at ht
      subst ht
      exact ⟨hq,by simp⟩
noncomputable def _z302 {W:Type*} [Fintype W] [DecidableEq W] (G:SimpleGraph W)
    (U:Finset W) (s:W):Finset W:=by
  classical
  exact U.filter (fun v ↦ ∃ p:G.Walk s v,∀ w ∈ p.support,w ∈ U)
lemma _z195 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    {U:Finset W} {s v:W} :
    v ∈ _z302 G U s ↔ v ∈ U ∧ ∃ p:G.Walk s v,∀ w ∈ p.support,w ∈ U:=by
  classical
  simp[_z302]
lemma _z186 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    {U:Finset W} {s:W} (hs:s ∈ U):s ∈ _z302 G U s:=by
  rw[_z195]
  exact ⟨hs,.nil,by simp[hs]⟩
lemma _z221 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    {U:Finset W} {s:W} : _z302 G U s ⊆ U:=by
  intro v hv
  exact (_z195.mp hv).1
lemma _z148 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    {U:Finset W} {s a b:W} (ha:a ∈ _z302 G U s) (hbU:b ∈ U) (hbC:b ∉ _z302 G U s) :
    ¬ G.Adj a b:=by
  intro hadj
  rcases _z195.mp ha with ⟨_,p,hp⟩
  apply hbC
  rw[_z195]
  refine ⟨hbU,p.append (.cons hadj .nil),?_⟩
  intro w hw
  rw[Walk.support_append]at hw
  simp only[Walk.support_cons,Walk.support_nil,List.tail_cons,List.mem_append,
    List.mem_singleton]at hw
  rcases hw with hw | rfl
  · exact hp w hw
  · exact hbU
lemma _z51 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    {U:Finset W} {s a b:W} (ha:a ∈ _z302 G U s) (p:G.Walk a b)
    (hpU:∀ w ∈ p.support,w ∈ U) :
    ∀ w ∈ p.support,w ∈ _z302 G U s:=by
  induction p with
  | nil =>
    intro w hw
    simp only[Walk.support_nil,List.mem_singleton]at hw
    rwa[hw]
  | @cons x y z hadj rest ih =>
    have hyU:y ∈ U:=hpU y (by simp)
    have hyC:y ∈ _z302 G U s:=by
      by_contra hyC
      exact _z148 ha hyU hyC hadj
    intro w hw
    simp only[Walk.support_cons,List.mem_cons]at hw
    rcases hw with rfl | hw
    · exact ha
    · exact ih hyC (fun t ht ↦ hpU t (by simp[ht])) w hw
lemma _z77 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    {U:Finset W} {s:W} (hs:s ∈ U) :
    (G.induce (_z302 G U s:Set W)).Connected:=by
  apply _z59 s (_z186 hs)
  intro a ha
  rcases _z195.mp ha with ⟨_,p,hp⟩
  rw[_z116]
  exact ⟨p,_z51 (_z186 hs) p hp⟩
lemma _z0 {W:Type*} [Fintype W] [DecidableEq W]
    {G:SimpleGraph W} {U:Finset W} (hU:U.Nonempty)
    (hnc:¬ (G.induce (U:Set W)).Connected) :
    ∃ u ∈ U,∃ v ∈ U,Disjoint (_z302 G U u) (_z302 G U v):=by
  rcases hU with ⟨u,hu⟩
  by_contra hall
  push Not at hall
  apply hnc
  apply _z59 u hu
  intro v hv
  obtain ⟨w,hw⟩:=Finset.not_disjoint_iff.mp (hall u hu v hv)
  rcases _z195.mp hw.1 with ⟨_,p1,hp1⟩
  rcases _z195.mp hw.2 with ⟨_,p2,hp2⟩
  rw[_z116]
  refine ⟨p1.append p2.reverse,?_⟩
  intro t ht
  rw[Walk.support_append]at ht
  rcases List.mem_append.mp ht with ht1 | ht2
  · exact hp1 t ht1
  · have ht2' : t ∈ p2.reverse.support:=List.mem_of_mem_tail ht2
    rw[Walk.support_reverse,List.mem_reverse]at ht2'
    exact hp2 t ht2'
lemma _z35 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    [DecidableRel G.Adj] {U X:Finset W} {s a:W} (ha:a ∈ _z302 G U s)
    (hX:Finset.univ \ U ⊆ X) :
    (G.induce (((_z302 G U s ∪ X):Finset W):Set W)).degree
      ⟨a,Finset.mem_coe.mpr (Finset.mem_union_left X ha)⟩=G.degree a:=by
  classical
  set S:=_z302 G U s ∪ X
  have haS:a ∈ (S:Set W):=Finset.mem_coe.mpr (Finset.mem_union_left X ha)
  rw[← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun (w:{v:W // v ∈ (S:Set W)}) _ ↦ w.1)
  · intro w hw
    rw[SimpleGraph.mem_neighborFinset]at hw
    rw[SimpleGraph.mem_neighborFinset]
    exact hw
  · intro w1 _ w2 _ heq
    exact Subtype.ext heq
  · intro w hw
    rw[SimpleGraph.mem_neighborFinset]at hw
    have hwS:w ∈ S:=by
      by_cases hwU:w ∈ U
      · apply Finset.mem_union_left
        by_contra hwC
        exact _z148 ha hwU hwC hw
      · exact Finset.mem_union_right _ (hX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,hwU⟩))
    exact ⟨⟨w,Finset.mem_coe.mpr hwS⟩,(SimpleGraph.mem_neighborFinset _ _ _).mpr hw,rfl⟩
def _z291 {V:Type} (G:SimpleGraph V) (k:ℕ):Prop :=
  ∃ (W:Type) (_:Fintype W) (B:SimpleGraph W) (_:DecidableRel B.Adj) (r:W),
    Nonempty (B ↪g G) ∧ 3≤ Fintype.card W ∧ IsTwoConn B ∧ ∀ v ≠ r,k≤ B.degree v
def _z249 {V:Type} (G:SimpleGraph V) (k:ℕ) (r:V):Prop :=
  ∃ (W:Type) (_:Fintype W) (B:SimpleGraph W) (_:DecidableRel B.Adj) (b:W)
    (f:B ↪g G),3≤ Fintype.card W ∧ IsTwoConn B ∧ (∀ v ≠ b,k≤ B.degree v) ∧
    (∀ v,f v=r → v=b) ∧ (∀ v w,G.Adj (f v) w → w ∉ Set.range f → v=b)
theorem _z276 {k:ℕ} (hk:2≤ k) :
    ∀ (N:ℕ) {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
      (r:V),Fintype.card V=N → 3≤ Fintype.card V → G.Connected →
      (∀ v ≠ r,k≤ G.degree v) → _z249 G k r:=by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro V _ _ G _ r hN hcard3 hG_conn hdeg
    by_contra hno
    have h2G:IsTwoConn G:=by
      refine ⟨hG_conn,fun b ↦ ?_⟩
      by_contra hb_cut
      set Ub:=Finset.univ.erase b
      have hUb_ne:Ub.Nonempty:=by
        apply Finset.card_pos.mp
        rw[Finset.card_erase_of_mem (Finset.mem_univ b),Finset.card_univ]
        omega
      have hnc_Ub:¬ (G.induce (Ub:Set V)).Connected:=by
        intro hconn
        apply hb_cut
        apply _z59 hUb_ne.choose (Finset.mem_erase.mp hUb_ne.choose_spec).1
        intro a ha
        have haUb:a ∈ Ub:=Finset.mem_erase.mpr ⟨ha,Finset.mem_univ a⟩
        obtain ⟨p,hp⟩:=(_z116 hUb_ne.choose_spec haUb).mp
          (hconn.preconnected ⟨_,hUb_ne.choose_spec⟩ ⟨a,haUb⟩)
        exact (_z116 _ ha).mpr ⟨p,fun w hw ↦ (Finset.mem_erase.mp (hp w hw)).1⟩
      obtain ⟨u1,hu1,u2,hu2,hdisj12⟩ :=
        _z0 hUb_ne hnc_Ub
      have hex_no_r:∃ u0 ∈ Ub,r ∉ _z302 G Ub u0 ∧
          ∃ w_other ∈ Ub,w_other ∉ _z302 G Ub u0:=by
        by_cases hr1:r ∈ _z302 G Ub u1
        · refine ⟨u2,hu2,Finset.disjoint_left.mp hdisj12 hr1,u1,hu1,?_⟩
          exact Finset.disjoint_left.mp hdisj12 (_z186 hu1)
        · refine ⟨u1,hu1,hr1,u2,hu2,?_⟩
          exact Finset.disjoint_right.mp hdisj12 (_z186 hu2)
      rcases hex_no_r with ⟨u0,hu0,hr_not_C0,w_other,hw_other_Ub,hw_not_C0⟩
      set C0:=_z302 G Ub u0
      have hu0_C0:u0 ∈ C0:=_z186 hu0
      set S0:=C0 ∪ ({b} : Finset V)
      have hb_not_C0:b ∉ C0:=fun hm ↦ (Finset.mem_erase.mp (_z221 hm)).1 rfl
      have hdeg_u0:k≤ (G.induce (S0:Set V)).degree
          ⟨u0,Finset.mem_coe.mpr (Finset.mem_union_left _ hu0_C0)⟩:=by
        rw[_z35 hu0_C0]
        · exact hdeg u0 (fun h ↦ hr_not_C0 (h ▸ hu0_C0))
        · intro w hw
          simp only[Ub,Finset.mem_sdiff,Finset.mem_univ,Finset.mem_erase,
            and_true,true_and,not_not]at hw
          exact Finset.mem_singleton.mpr hw
      have hcard_S0:3≤ Fintype.card (S0:Set V):=by
        have hlt:=(G.induce (S0:Set V)).degree_lt_card_verts
          ⟨u0,Finset.mem_coe.mpr (Finset.mem_union_left _ hu0_C0)⟩
        omega
      have hlt_S0:Fintype.card (S0:Set V) < N:=by
        have hc_eq:Fintype.card (S0:Set V)=S0.card:=by
          convert Fintype.card_coe S0
          exact Finset.mem_coe
        have hlt_card:S0.card < Fintype.card V:=by
          apply Finset.card_lt_card
          rw[Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
          refine ⟨w_other,Finset.mem_univ _,?_⟩
          simp[S0,hw_not_C0,(Finset.mem_erase.mp hw_other_Ub).1]
        omega
      have hconn_S0:(G.induce (S0:Set V)).Connected:=by
        obtain ⟨p_ub⟩:=hG_conn u0 b
        obtain ⟨q',hq'C0,w_ex,hw_exC0,hadj_qw,_,_,_⟩ :=
          _z271 C0 hu0_C0 hb_not_C0 p_ub
        have hw_eq_b:w_ex=b:=by
          by_contra hneb
          exact _z148 hq'C0 (Finset.mem_erase.mpr ⟨hneb,Finset.mem_univ _⟩)
            hw_exC0 hadj_qw
        rw[hw_eq_b]at hadj_qw
        have hbS0:b ∈ (S0:Set V):=by simp[S0]
        apply _z59 b hbS0
        intro a haS0
        have ha_cases:a ∈ C0 ∨ a=b:=by
          have hm:a ∈ S0:=Finset.mem_coe.mp haS0
          simp only[S0,Finset.mem_union,Finset.mem_singleton]at hm
          exact hm
        rcases ha_cases with haC0 | rfl
        · have hC0_conn:=_z77 (G:=G) hu0
          obtain ⟨p_qa⟩:=hC0_conn.preconnected ⟨q',hq'C0⟩ ⟨a,haC0⟩
          have hq'S0:q' ∈ (S0:Set V):=Finset.mem_coe.mpr (Finset.mem_union_left _ hq'C0)
          have hadj_bq:(G.induce (S0:Set V)).Adj ⟨b,hbS0⟩ ⟨q',hq'S0⟩:=hadj_qw.symm
          have hreach_qa:(G.induce (S0:Set V)).Reachable ⟨q',hq'S0⟩ ⟨a,haS0⟩ :=
            (_z116 hq'S0 haS0).mpr ⟨_z289 p_qa,fun t ht ↦
              Finset.mem_coe.mpr (Finset.mem_union_left _
                (Finset.mem_coe.mp (_z71 p_qa t ht)))⟩
          exact hadj_bq.reachable.trans hreach_qa
        · exact Reachable.refl _
      have hdeg_S0:∀ v:{w:V // w ∈ (S0:Set V)},
          v ≠ ⟨b,by simp[S0]⟩ → k≤ (G.induce (S0:Set V)).degree v:=by
        intro v hvb
        have hvC0:v.1 ∈ C0:=by
          have hm:v.1 ∈ S0:=v.2
          simp only[S0,Finset.mem_union,Finset.mem_singleton]at hm
          rcases hm with hm | h_eq
          · exact hm
          · exact (hvb (Subtype.ext h_eq)).elim
        have hv_eq:(⟨v.1,Finset.mem_coe.mpr (Finset.mem_union_left _ hvC0)⟩ :
            {w:V // w ∈ (S0:Set V)})=v:=Subtype.ext rfl
        rw[← hv_eq,_z35 hvC0]
        · exact hdeg v.1 (fun h ↦ hr_not_C0 (h ▸ hvC0))
        · intro w hw
          simp only[Ub,Finset.mem_sdiff,Finset.mem_univ,Finset.mem_erase,
            and_true,true_and,not_not]at hw
          exact Finset.mem_singleton.mpr hw
      have hcyc_S0:=ih _ hlt_S0 (G.induce (S0:Set V)) ⟨b,by simp[S0]⟩
        rfl (by omega) hconn_S0 hdeg_S0
      obtain ⟨W,inst,B,dec,root,f,hsize,htwo,hd,mark,fringe⟩:=hcyc_S0
      let g:G.induce (S0:Set V) ↪g G:=Embedding.induce _
      refine hno ⟨W,inst,B,dec,root,f.trans g,hsize,htwo,hd,?_,?_⟩
      · intro v he
        change (f v).val=r at he
        apply mark
        apply Subtype.ext
        exact (mem_union.mp (f v).property).elim
          (fun hv=>(hr_not_C0 (he ▸ hv)).elim) mem_singleton.mp
      · intro v z e hout
        change G.Adj (f v).val z at e
        by_cases hz:z ∈ S0
        · apply fringe v ⟨z,hz⟩ e
          rintro ⟨a,ha⟩
          exact hout ⟨a,congrArg Subtype.val ha⟩
        · apply mark
          apply Subtype.ext
          apply mem_singleton.mp
          apply (mem_union.mp (f v).property).resolve_left
          intro hv
          have zb:z ≠ b:=fun he=>hz (mem_union_right _ (mem_singleton.mpr he))
          exact _z148 hv (mem_erase.mpr ⟨zb,mem_univ _⟩)
            (fun hzC=>hz (mem_union_left _ hzC)) e
    exact hno ⟨V,inferInstance,G,inferInstance,r,RelEmbedding.refl _,hcard3,h2G,hdeg,
      fun _ h=>h,fun _ w _ h=>(h ⟨w,rfl⟩).elim⟩
theorem _z79 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] {k:ℕ} (hk:2≤ k) (r:V) (hn:3≤ Fintype.card V)
    (hc:G.Connected) (hd:∀ v ≠ r,k≤ G.degree v):_z249 G k r :=
  _z276 hk _ G r rfl hn hc hd
theorem _z129 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] {k:ℕ} (hk:2≤ k) (r:V) (hn:3≤ Fintype.card V)
    (hc:G.Connected) (hd:∀ v ≠ r,k≤ G.degree v):_z291 G k:=by
  obtain ⟨W,i,B,d,b,f,hs,ht,hv,_⟩:=_z79 G hk r hn hc hd
  exact ⟨W,i,B,d,b,⟨f⟩,hs,ht,hv⟩
theorem _z231 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] {k:ℕ} (hk:2≤ k) (hc:G.Connected) (hd:k≤ G.minDegree) :
    _z291 G k:=by
  obtain ⟨r⟩:=hc.nonempty
  have hr:=hd.trans (G.minDegree_le_degree r)
  have hcard:=G.degree_lt_card_verts r
  exact _z129 G hk r (by omega) hc fun v _=>hd.trans (G.minDegree_le_degree v)
theorem _z147 {k:ℕ} (hk:2≤ k)
    (solve:∀ {W:Type} [Fintype W] [DecidableEq W] (B:SimpleGraph W)
      [DecidableRel B.Adj] (r:W),3≤ Fintype.card W → IsTwoConn B →
      (∀ v ≠ r,k≤ B.degree v) → ∃ m ∈ B.cycleLengths,k ∣ m)
    {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (hc:G.Connected) (hd:k≤ G.minDegree):∃ m ∈ G.cycleLengths,k ∣ m:=by
  classical
  obtain ⟨W,inst,B,dec,r,⟨f⟩,hs,ht,hv⟩:=_z231 G hk hc hd
  obtain ⟨m,⟨v,w,hw,rfl⟩,hm⟩:=solve B r hs ht hv
  exact ⟨w.length,⟨f v,w.map f.toHom,hw.map f.injective,by simp⟩,hm⟩
end DeanBlocks
namespace DeanBlocks
open SimpleGraph Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
omit [Fintype V] in
theorem _z207 (ht:IsTwoConn G) (S:Finset V) (r:V)
    {a b:V} (ha:a ∈ S) (hb:b ∉ S) (har:a ≠ r) (hbr:b ≠ r) :
    ∃ u ∈ S,∃ v ∉ S,u ≠ r ∧ v ≠ r ∧ G.Adj u v:=by
  obtain ⟨w,hs⟩:=(_z116 (U:={v | v ≠ r}) har hbr).mp
    ((ht.2 r) ⟨a,har⟩ ⟨b,hbr⟩)
  obtain ⟨u,hu,v,hv,e,hv',q,hq⟩:=_z271 S ha hb w
  exact ⟨u,hu,v,hv,hs u (hq u q.end_mem_support).2,hs v hv',e⟩
theorem _z45 (ht:IsTwoConn G) (S:Finset V) {x y:V}
    (hx:x ∈ S) (hy:y ∉ S) (hadj:G.Adj x y)
    (hx' : ∃ a ∈ S,a ≠ x) (hy' : ∃ b ∉ S,b ≠ y) :
    ∃ u ∈ S,∃ v ∉ S,∃ w ∉ S,u ≠ x ∧ v ≠ w ∧ G.Adj x v ∧ G.Adj u w:=by
  classical
  by_cases alt:∃ u ∈ S,∃ w ∉ S,u ≠ x ∧ w ≠ y ∧ G.Adj u w
  · obtain ⟨u,hu,w,hw,hux,hwy,e⟩:=alt
    exact ⟨u,hu,y,hy,w,hw,hux,Ne.symm hwy,hadj,e⟩
  obtain ⟨a,ha,hax⟩:=hx'
  obtain ⟨b,hb,hby⟩:=hy'
  obtain ⟨u,hu,w,hw,hux,_,e⟩:=_z207 ht S x ha hy hax (fun h=>hy (h ▸ hx))
  have he:w=y:=by by_contra hh; exact alt ⟨u,hu,w,hw,hux,hh,e⟩
  subst w
  obtain ⟨s,hs,t,houtside,_,hty,edge⟩:=_z207 ht S y hx hb (fun h=>hy (h ▸ hx)) hby
  have he:s=x:=by by_contra hh; exact alt ⟨s,hs,t,houtside,hh,hty,edge⟩
  exact ⟨u,hu,t,houtside,y,hy,hux,hty,he ▸ edge,e⟩
end DeanBlocks
namespace DeanProgressions
open SimpleGraph
def Run (S:Set ℕ) (a d n:ℕ):Prop:=∀ i < n,a + d * i ∈ S
def _z269 (S:Set ℕ) (n:ℕ):Prop :=
  ∃ a d,(d=1 ∨ d=2) ∧ Run S a d n
theorem _z210 {k:ℕ} (hk:0 < k) (a:ℕ) :
    ∃ i < k,k ∣ a + i:=by
  by_cases h:a % k=0
  · exact ⟨0,hk,by simpa using Nat.dvd_of_mod_eq_zero h⟩
  · have hr:=Nat.mod_lt a hk
    refine ⟨k - a % k,by omega,Nat.dvd_of_mod_eq_zero ?_⟩
    rw[Nat.add_mod,Nat.mod_eq_of_lt (show k - a % k < k by omega),
      show a % k + (k - a % k)=k by omega,Nat.mod_self]
theorem _z55 {S:Set ℕ} {a k:ℕ} (hk:0 < k)
    (h:Run S a 1 k):∃ m ∈ S,k ∣ m:=by
  obtain ⟨i,hi,hm⟩:=_z210 hk a
  exact ⟨_,by simpa using h i hi,hm⟩
theorem _z41 {S:Set ℕ} {a q:ℕ} (hq:0 < q)
    (he:Even a) (h:Run S a 2 q):∃ m ∈ S,(2*q) ∣ m:=by
  obtain ⟨b,hb⟩:=he
  obtain ⟨i,hi,hm⟩:=_z210 hq b
  refine ⟨_,h i hi,?_⟩
  rw[show a + 2*i=2*(b+i) by omega]
  exact Nat.mul_dvd_mul_left 2 hm
theorem _z222 {X Y Z:Set ℕ} {a b d s t:ℕ}
    (hx:Run X a d (s+1)) (hy:Run Y b d (t+1))
    (hs:∀ x ∈ X,∀ y ∈ Y,x + y ∈ Z):Run Z (a+b) d (s+t+1):=by
  intro i hi
  let j:=min i s
  have hj:j≤ s:=Nat.min_le_right _ _
  have hji:j≤ i:=Nat.min_le_left _ _
  have hl:i-j≤ t:=by dsimp[j]; omega
  have h:=hs _ (hx j (by omega)) _ (hy (i-j) (by omega))
  rwa[show a + d*j + (b + d*(i-j))=a+b+d*i by
    have hsum:j + (i-j)=i:=by omega
    linear_combination (norm:=ring_nf) d * hsum]at h
theorem _z188 {X Y Z:Set ℕ} {a b s t:ℕ}
    (hx:Run X a 2 (s+1)) (hy:Run Y b 1 (t+2))
    (hs:∀ x ∈ X,∀ y ∈ Y,x + y ∈ Z):Run Z (a+b) 1 (2*s+t+2):=by
  intro i hi
  let j:=min (i/2) s
  have hj:j≤ s:=Nat.min_le_right _ _
  have hj2:2*j≤ i:=by dsimp[j]; omega
  have hl:i-2*j < t+2:=by dsimp[j]; omega
  have h:=hs _ (hx j (by omega)) _ (hy (i-2*j) hl)
  rwa[show a+2*j+(b+1*(i-2*j))=a+b+1*i by omega]at h
def _z294 {V:Type*} (G:SimpleGraph V) (x y:V) (S:Set V):Set ℕ :=
  {m | ∃ p:G.Walk x y,p.IsPath ∧ p.length=m ∧
    ∀ v ∈ p.support,v=x ∨ v=y ∨ v ∈ S}
theorem _z227 {V:Type*} {G:SimpleGraph V} {x y:V} (p:G.Walk x y) :
    p.support=x :: p.support.tail:=by cases p <;> rfl
theorem _z248 {V:Type*} {G:SimpleGraph V} {x y:V} {S T:Set V}
    (hne:x ≠ y) (hdis:Disjoint S T) {a b:ℕ}
    (ha:a ∈ _z294 G x y S) (hb:b ∈ _z294 G x y T) :
    a+b ∈ insert 2 G.cycleLengths:=by
  obtain ⟨p,hp,rfl,hs⟩:=ha
  obtain ⟨q,hq,rfl,ht⟩:=hb
  by_cases h:p.length + q.length=2
  · exact Or.inl h
  apply Or.inr
  have pos {u v:V} (w:G.Walk u v) (huv:u ≠ v):0 < w.length:=by
    cases w with
    | nil=>exact (huv rfl).elim
    | cons=>simp
  have hp':=pos p hne
  have hq':=pos q hne
  have htail:p.support.tail.Disjoint q.reverse.support.tail:=by
    apply List.disjoint_left.mpr
    intro v hv hw
    have np:=hp.support_nodup
    rw[_z227 p,List.nodup_cons]at np
    have nq:=hq.reverse.support_nodup
    rw[_z227 q.reverse,List.nodup_cons]at nq
    have nx:v ≠ x:=fun he=>np.1 (he ▸ hv)
    have ny:v ≠ y:=fun he=>nq.1 (he ▸ hw)
    have hs':=hs v (List.mem_of_mem_tail hv)
    have ht':=ht v (by simpa using List.mem_of_mem_tail hw)
    exact Set.disjoint_left.mp hdis (hs'.resolve_left nx |>.resolve_left ny)
      (ht'.resolve_left nx |>.resolve_left ny)
  refine ⟨x,p.append q.reverse,hp.isCycle_append hq.reverse htail ?_,by simp⟩
  rw[Walk.length_reverse]
  omega
theorem _z128 {V:Type*} {G:SimpleGraph V} (c:G.Coloring Bool)
    {q:ℕ} (hq:2≤ q) (h:_z269 G.cycleLengths q) :
    ∃ m ∈ G.cycleLengths,2*q ∣ m:=by
  have he:∀ m ∈ G.cycleLengths,Even m:=by
    rintro m ⟨v,w,_,rfl⟩
    exact (c.even_length_iff_congr w).2 Iff.rfl
  obtain ⟨a,d,hd,hr⟩:=h
  have h0:=he _ (hr 0 (by omega))
  have h1:=he _ (hr 1 (by omega))
  simp only[Nat.mul_zero,Nat.add_zero]at h0
  rcases hd with rfl | rfl
  · obtain ⟨b,hb⟩:=h0
    obtain ⟨t,ht⟩:=h1
    omega
  · exact _z41 (by omega) h0 hr
end DeanProgressions
namespace DeanSeparations
open SimpleGraph
def _z295 {W:Type*} (G:SimpleGraph W) (x y:W):SimpleGraph W where
  Adj a b:=G.Adj a b ∨ (x ≠ y ∧ ((a=x ∧ b=y) ∨ (a=y ∧ b=x)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨hne,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne,Or.inr ⟨rfl,rfl⟩⟩
    · exact Or.inr ⟨hne,Or.inl ⟨rfl,rfl⟩⟩⟩
  loopless := ⟨fun a h ↦ by
    rcases h with h | ⟨hne,⟨rfl,h2⟩ | ⟨rfl,h2⟩⟩
    · exact G.ne_of_adj h rfl
    · exact hne h2
    · exact hne h2.symm⟩
instance instDecidableRelAddEdge {W:Type*} [DecidableEq W] (G:SimpleGraph W)
    [DecidableRel G.Adj] (x y:W):DecidableRel (_z295 G x y).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj a b ∨ _))
lemma _z272 {W:Type*} (G:SimpleGraph W) (x y:W):G≤ _z295 G x y :=
  fun _ _ h ↦ Or.inl h
lemma _z169 {W:Type*} (G:SimpleGraph W) {x y:W} (hxy:x ≠ y) :
    (_z295 G x y).Adj x y :=
  Or.inr ⟨hxy,Or.inl ⟨rfl,rfl⟩⟩
theorem _z10 {A B:Type*} {H:SimpleGraph A} {T:SimpleGraph B}
    (e:B ↪ A) (b:B) (hc:∀ u v,H.Reachable (e u) (e v))
    (inside:∀ u v,H.Adj (e u) (e v) → T.Adj u v)
    (cross:∀ u v,H.Adj (e u) v → v ∉ Set.range e → u=b ∨ T.Adj u b) :
    T.Connected:=by
  classical
  let f (v:A):B:=if h:v ∈ Set.range e then h.choose else b
  have retract (u:B):f (e u)=u:=by
    have hu:e u ∈ Set.range e := ⟨u,rfl⟩
    exact (dif_pos hu).trans (e.injective hu.choose_spec)
  have bridge {u v:A} (hu:u ∈ Set.range e) (hv:v ∉ Set.range e) (h:H.Adj u v) :
      T.Reachable (f u) (f v):=by
    obtain ⟨t,rfl⟩:=hu
    rw[retract,show f v=b from dif_neg hv]
    exact (cross t v h hv).elim (fun he=>he ▸ Reachable.refl _) Adj.reachable
  have step {u v:A} (h:H.Adj u v):T.Reachable (f u) (f v):=by
    by_cases hu:u ∈ Set.range e <;> by_cases hv:v ∈ Set.range e
    · obtain ⟨t,rfl⟩:=hu
      obtain ⟨s,rfl⟩:=hv
      rw[retract,retract]
      exact (inside t s h).reachable
    · exact bridge hu hv h
    · exact (bridge hv hu h.symm).symm
    · simp only[f,dif_neg hu,dif_neg hv]
      exact Reachable.refl _
  have follows {u v:A} (p:H.Walk u v):T.Reachable (f u) (f v):=by
    induction p with
    | nil=>exact Reachable.refl _
    | cons h _ ih=>exact (step h).trans ih
  refine @Connected.mk _ T (fun u v=>?_) ⟨b⟩
  obtain ⟨p⟩:=hc u v
  simpa only [retract] using follows p
private theorem _z121 {A B:Type*} {H:SimpleGraph A} {T:SimpleGraph B}
    (hc:H.Connected) (e:B ↪ A) (b:B)
    (inside:∀ u v,H.Adj (e u) (e v) → T.Adj u v)
    (cross:∀ u v,H.Adj (e u) v → v ∉ Set.range e → u=b ∨ T.Adj u b) :
    T.Connected:=by
  exact _z10 e b (fun u v=>hc (e u) (e v)) inside cross
def _z286 {V:Type*} (G:SimpleGraph V) (W:Set V) (x y:W):Prop :=
  ∀ (a:W) (v:V),G.Adj a.val v → v ∉ W → a=x ∨ a=y
theorem _z258 {V:Type*} {G:SimpleGraph V}
    (hc:G.Connected) (hdel:∀ r:V,(G.induce {v | v ≠ r}).Connected)
    {W:Set V} {x y:W} (hne:x ≠ y) (hb:_z286 G W x y) :
    let B:=_z295 (G.induce W) x y
    B.Connected ∧ ∀ r:W,(B.induce {v | v ≠ r}).Connected:=by
  let B:=_z295 (G.induce W) x y
  have hxy:B.Adj x y:=_z169 _ hne
  have clique {a b:W} (ha:a=x ∨ a=y) (hb:b=x ∨ b=y):a=b ∨ B.Adj a b:=by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hxy
    · exact Or.inr hxy.symm
    · exact Or.inl rfl
  constructor
  · apply _z121 hc (Function.Embedding.subtype W) x (fun _ _ h=>Or.inl h)
    intro u v h hv
    exact clique (hb u v h (fun hin=>hv ⟨⟨v,hin⟩,rfl⟩)) (Or.inl rfl)
  · intro r
    classical
    have pick:∃ b:W,(b=x ∨ b=y) ∧ b ≠ r:=by
      by_cases h:x=r
      · exact ⟨y,Or.inr rfl,by grind⟩
      · exact ⟨x,Or.inl rfl,h⟩
    obtain ⟨b,hroot,hbr⟩:=pick
    let e:{a:W // a ≠ r} ↪ {v:V // v ≠ r.val} :=
      ⟨fun a=>⟨a.val.val,fun h=>a.property (Subtype.ext h)⟩,
       fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun t=>t.val) h))⟩
    apply _z121 (hdel r.val) e ⟨b,hbr⟩ (fun _ _ h=>Or.inl h)
    intro a v h hv
    have outside:v.val ∉ W:=by
      intro hin
      exact hv ⟨⟨⟨v.val,hin⟩,fun eq=>v.property (congrArg Subtype.val eq)⟩,rfl⟩
    exact (clique (hb a.val v.val h outside) hroot).imp Subtype.ext id
theorem _z192 {V:Type*} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
    [DecidableRel G.Adj] {W:Set V} [DecidablePred (· ∈ W)] {x y:W}
    (hb:_z286 G W x y) (v:W) (hx:v ≠ x) (hy:v ≠ y) :
    (G.induce W).degree v=G.degree v.val:=by
  apply degree_induce_of_neighborSet_subset
  intro u hu
  by_contra h
  exact (hb v u hu h).elim hx hy
end DeanSeparations
namespace DeanSeparations
open SimpleGraph DeanProgressions
def _z162 (k:ℕ):Prop :=
  ∀ {V:Type} [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj]
    (x y:V),x ≠ y → 4≤ Fintype.card V →
    (_z295 H x y).Connected → (∀ r,((_z295 H x y).induce {v | v ≠ r}).Connected) →
    (∀ u v,u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k≤ H.degree u ∨ k≤ H.degree v) →
    _z269 (_z294 H x y Set.univ) (k-1)
theorem _z226 {k:ℕ} (hpaths:_z162 k)
    {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (hc:G.Connected) (hdel:∀ r,(G.induce {v | v ≠ r}).Connected)
    (r:V) (hd:∀ v ≠ r,k≤ G.degree v)
    {W:Set V} [DecidablePred (· ∈ W)] (hsize:4≤ Fintype.card W)
    (x y:W) (hne:x ≠ y) (hb:_z286 G W x y) :
    _z269 (_z294 G x.val y.val (W \ {x.val,y.val})) (k-1):=by
  obtain ⟨hconn,hdelete⟩:=_z258 hc hdel hne hb
  have degree:=fun v hx hy=>_z192 hb v hx hy
  obtain ⟨a,d,hstep,hprog⟩:=hpaths (G.induce W) x y hne hsize hconn hdelete (by
    intro u v hux huy hvx hvy huv
    rw[degree u hux huy,degree v hvx hvy]
    by_cases hur:u.val=r
    · exact Or.inr (hd _ fun hvr=>huv (Subtype.ext (hur.trans hvr.symm)))
    · exact Or.inl (hd _ hur))
  refine ⟨a,d,hstep,?_⟩
  intro i hi
  obtain ⟨p,hp,hpLen,_⟩:=hprog i hi
  let f:G.induce W ↪g G:=Embedding.induce W
  have lifted:a+d*i ∈ _z294 G (f x) (f y) (W \ {x.val,y.val}):=by
    refine ⟨p.map f.toHom,hp.map f.injective,by simpa using hpLen,?_⟩
    intro v hv
    rw[Walk.support_map,List.mem_map]at hv
    obtain ⟨t,_,rfl⟩:=hv
    change t.val=x.val ∨ t.val=y.val ∨ t.val ∈ W \ {x.val,y.val}
    by_cases hx:t.val=x.val
    · exact Or.inl hx
    by_cases hy:t.val=y.val
    · exact Or.inr (Or.inl hy)
    exact Or.inr (Or.inr ⟨t.property,by simp[hx,hy]⟩)
  exact lifted
end DeanSeparations
namespace DeanSeparations
open SimpleGraph DeanBlocks DeanProgressions DeanPolygons
theorem _z118 {V W:Type} [Fintype W] [DecidableEq W]
    {G:SimpleGraph V} {B:SimpleGraph W} [DecidableRel B.Adj] {k:ℕ}
    (paths:_z162 k) (hc:G.Connected) (f:B ↪g G) (b:W)
    (hs:4≤ Fintype.card W) (ht:IsTwoConn B) (hd:∀ v ≠ b,k≤ B.degree v)
    (boundary:∀ v w,G.Adj (f v) w → w ∉ Set.range f → v=b)
    (u:W) (hub:u ≠ b) (v:V) (hne:f u ≠ v) :
    _z269 (_z294 G (f u) v Set.univ) (k-1):=by
  classical
  let S:=Set.range f
  have family (t:W) (hut:u ≠ t) :
      ∃ a d,(d=1 ∨ d=2) ∧ ∀ i<k-1,_z303 G S (f u) (f t) (a+d*i):=by
    have aug:B≤ _z295 B u t:=_z272 _ _ _
    obtain ⟨a,d,step,run⟩:=paths B u t hut hs (ht.1.mono aug)
      (fun r=>(ht.2 r).mono (fun _ _ h=>Or.inl h)) (by
        intro v w _ _ _ _ h
        by_cases eq:v=b
        · exact Or.inr (hd w (fun he=>h (eq.trans he.symm)))
        · exact Or.inl (hd v eq))
    refine ⟨a,d,step,fun i hi=>?_⟩
    obtain ⟨w,hw,hl,_⟩:=run i hi
    refine ⟨w.map f.toHom,hw.map f.injective,by simpa using hl,?_⟩
    intro z hz
    rw[Walk.support_map,List.mem_map]at hz
    obtain ⟨w,_,rfl⟩:=hz
    exact ⟨w,rfl⟩
  by_cases hv:v ∈ S
  · obtain ⟨t,rfl⟩:=hv
    obtain ⟨a,d,step,h⟩:=family t (fun e=>hne (congrArg f e))
    refine ⟨a,d,step,fun i hi=>?_⟩
    obtain ⟨p,hp,hl,_⟩:=h i hi
    exact ⟨p,hp,hl,by simp⟩
  let T:={w:V | w=f b ∨ w ∉ S}
  let C:T := ⟨f b,Or.inl rfl⟩
  let Y:T := ⟨v,Or.inr hv⟩
  let incl:=Function.Embedding.subtype T
  have htconn:(G.induce T).Connected:=by
    apply _z10 incl C (fun a b=>hc (incl a) (incl b))
      (fun _ _ h=>h)
    intro a w h hw
    have hout:w ∉ T:=fun hin=>hw ⟨⟨w,hin⟩,rfl⟩
    have win:w ∈ S:=by by_contra miss; exact hout (Or.inr miss)
    obtain ⟨z,rfl⟩:=win
    left
    apply Subtype.ext
    exact a.property.resolve_right (fun ha=>hout (Or.inl (congrArg f (boundary z a.val h.symm ha))))
  obtain ⟨q⟩:=htconn C Y
  let p:=q.toPath
  let e:G.induce T ↪g G:=Embedding.induce T
  have tail:_z303 G T (e C) (e Y) p.val.length:=by
    refine ⟨p.val.map e.toHom,p.property.map e.injective,by simp,?_⟩
    intro w hw
    rw[Walk.support_map,List.mem_map]at hw
    obtain ⟨t,_,rfl⟩:=hw
    exact t.property
  obtain ⟨a,d,step,run⟩:=family b hub
  refine ⟨a+p.val.length,d,step,fun i hi=>?_⟩
  obtain ⟨w,hw,hl,_⟩:=_z267 (run i hi) tail (fun _ hin ht=>ht.resolve_right (fun h=>h hin))
  exact ⟨w,hw,hl.trans (by omega),by simp⟩
end DeanSeparations
namespace DeanShortest
open SimpleGraph DeanProgressions DeanPolygons DeanSeparations DeanBlocks Finset
variable {V:Type} {G:SimpleGraph V}
theorem with_attachments {S:Set V} {a b x y l} (p:_z303 G S a b l)
    (xa:G.Adj x a) (yb:G.Adj y b) (hx:x ∉ S) (hy:y ∉ S) (hxy:x ≠ y) :
    _z303 G (insert x (insert y S)) x y (l+2):=by
  obtain ⟨w,hw,hl,hs⟩:=p
  let q:=w.cons xa
  have hq:q.IsPath:=hw.cons (fun h=>hx (hs _ h))
  let t:=q.reverse.cons yb
  have ht:t.IsPath:=hq.reverse.cons (by
    simp only[Walk.support_reverse,List.mem_reverse,q,Walk.support_cons,List.mem_cons,not_or]
    exact ⟨Ne.symm hxy,fun h=>hy (hs _ h)⟩)
  refine ⟨t.reverse,ht.reverse,by simp[t,q,hl],?_⟩
  intro z hz
  simp only[t,q,Walk.support_reverse,List.mem_reverse,Walk.support_cons,List.mem_cons]at hz
  exact hz.elim (fun h=>Or.inr (Or.inl h)) (fun h=>h.imp_right fun h=>Or.inr (hs _ h))
def _z196 (G:SimpleGraph V) (M:Set V) (n:ℕ) (f:ℕ → V) (count:ℕ):Prop :=
  ∃ A:Bool → ℕ,(∀ i,A i<n) ∧ (∀ i,A i ≠ A (!i)) ∧
    ∃ a d,(d=1 ∨ d=2) ∧ ∀ i j,j<count →
      _z303 G (insert (f (A i)) (insert (f (A (!i))) M)) (f (A i)) (f (A (!i))) (a+d*j+2)
end DeanShortest
namespace DeanPolygons
open SimpleGraph DeanShortest DeanProgressions Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
theorem _z303.prepend_fresh {S:Set V} {x y z:V} {l:ℕ} (p:_z303 G S y z l)
    (xy:G.Adj x y) (xo:x ∉ S):_z303 G (insert x S) x z (l+1):=by
  obtain ⟨w,hw,hl,hs⟩:=p
  refine ⟨w.cons xy,hw.cons (fun h=>xo (hs _ h)),by simp[hl],?_⟩
  intro v hv
  exact (List.mem_cons.mp hv).imp_right (hs v)
end DeanPolygons
namespace DeanPolygons
open SimpleGraph DeanProgressions
variable {V:Type} {G:SimpleGraph V}
def _z273 (G:SimpleGraph V) (S:Set V):Prop :=
  ∀ x ∈ S,∀ y ∈ S,x ≠ y → ∀ p < 2,∃ l,_z303 G S x y l ∧ l%2=p
theorem _z130 {n f} (b:BoundaryOrder G n f) (odd:Odd n) :
    _z273 G (_z279 f n):=by
  have hn:=Nat.odd_iff.mp odd
  have pick {i j:ℕ} (lt:i<j) (hj:j<n) (p:ℕ) (hp:p<2) :
      ∃ l,_z303 G (_z279 f n) (f i) (f j) l ∧ l%2=p:=by
    obtain ⟨u,v⟩:=b.arcs lt hj
    by_cases eq:(j-i)%2=p
    · exact ⟨_,u,eq⟩
    · exact ⟨_,v,by omega⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne p hp
  rcases lt_or_gt_of_ne (fun h=>ne (congrArg f h)) with h|h
  · exact pick h hj p hp
  · obtain ⟨l,P,par⟩:=pick h hi p hp
    exact ⟨l,P.rev,par⟩
theorem _z113 {n f} (p:EarPolygon G 1 n f) (hn:3≤ n) :
    _z273 G (_z279 f n):=by
  induction p with
  | edge _=>omega
  | @rotate n f g old r hr eq ih =>
    have setEq:_z279 g n=_z279 f n:=by
      ext v
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact ⟨_,Nat.mod_lt _ (by omega),(eq j hj).symm⟩
      · rintro ⟨j,hj,rfl⟩
        by_cases le:r≤ j
        · exact ⟨j-r,by omega,by rw[eq _ (by omega),Nat.sub_add_cancel le,Nat.mod_eq_of_lt hj]⟩
        · exact ⟨n-r+j,by omega,by rw[eq _ (by omega),show n-r+j+r=j+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]⟩
    exact setEq ▸ ih hn
  | @grow n f g old b eq ih =>
    by_cases small:n=2
    · apply _z130 b
      exact ⟨1,by omega⟩
    have size:=old.boundary.size
    have prev:=ih (by omega)
    let S:=_z279 f n
    have same:_z279 g (n+1)=insert (g n) S:=by
      ext v
      constructor
      · rintro ⟨i,hi,rfl⟩
        by_cases last:i=n
        · exact Or.inl (congrArg g last)
        · exact Or.inr ⟨i,by omega,eq i (by omega)⟩
      · rintro (rfl|⟨i,hi,rfl⟩)
        · exact ⟨n,by omega,rfl⟩
        · exact ⟨i,by omega,(eq i hi).symm⟩
    have fresh:g n ∉ S:=by
      rintro ⟨i,hi,h⟩
      have:=b.inj i (by omega) n (by omega) ((eq i hi).symm.trans h)
      omega
    rw[same]
    have via {y:V} (ys:y ∈ S) (p:ℕ) (hp:p<2) :
        ∃ l,_z303 G (insert (g n) S) (g n) y l ∧ l%2=p:=by
      have ports:∃ w ∈ S,w ≠ y ∧ G.Adj (g n) w:=by
        by_cases h:g 0=y
        · refine ⟨g (n-1),⟨n-1,by omega,eq _ (by omega)⟩,fun e=>?_,?_⟩
          · have:=b.inj (n-1) (by omega) 0 (by omega) (e.trans h.symm)
            omega
          · simpa only [Nat.sub_add_cancel (by omega:1≤ n)] using (b.step (n-1) (by omega)).symm
        · exact ⟨g 0,⟨0,by omega,eq _ (by omega)⟩,h,by simpa using b.close⟩
      obtain ⟨w,ws,wy,e⟩:=ports
      obtain ⟨l,P,par⟩:=prev w ws y ys wy (1-p) (by omega)
      exact ⟨_,P.prepend_fresh e fresh,by omega⟩
    rintro x (rfl|xs) y (rfl|ys) ne p hp
    · exact (ne rfl).elim
    · exact via ys p hp
    · obtain ⟨l,P,par⟩:=via xs p hp
      exact ⟨l,P.rev,par⟩
    · obtain ⟨l,P,par⟩:=prev x xs y ys ne p hp
      exact ⟨l,P.enlarge (Set.subset_insert ..),par⟩
end DeanPolygons
namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations
variable {V:Type} {G:SimpleGraph V}
theorem _z174 {S T M N X:Set V} {x y u v:V} (ne:x ≠ y)
    (hd:Disjoint M N) (hm:Disjoint M X) (hn:Disjoint N X)
    (sx:S ⊆ X) (tx:T ⊆ X) (st:Disjoint S T)
    {a b c e:ℕ} (P:_z303 G S x u a) (Q:_z303 G T y v b)
    (L:_z303 G (insert x (insert y M)) x y c) (R:_z303 G (insert u (insert v N)) u v e)
    (large:2 < c+(a+e+b)):c+(a+e+b) ∈ G.cycleLengths:=by
  have endmem {F:Set V} {x y:V} {n:ℕ} (p:_z303 G F x y n):y ∈ F:=by
    obtain ⟨w,_,_,s⟩:=p
    exact s _ w.end_mem_support
  have us:=endmem P
  have vt:=endmem Q
  let K:=insert u (insert v N)
  have meet:_z298 S K u:=by
    intro z zs h
    rcases h with eq|eq|zn
    · exact eq
    · exact (Set.disjoint_left.mp st zs (eq ▸ vt)).elim
    · exact (Set.disjoint_left.mp hn zn (sx zs)).elim
  have meet' : _z298 (S ∪ K) T v:=by
    rintro z (zs|eq|eq|zn) zt
    · exact (Set.disjoint_left.mp st zs zt).elim
    · exact (Set.disjoint_left.mp st (eq ▸ us) zt).elim
    · exact eq
    · exact (Set.disjoint_left.mp hn zn (tx zt)).elim
  obtain ⟨p,hp,lp,s⟩:=_z267 (_z267 P R meet) Q.rev meet'
  have other:a+e+b ∈ _z294 G x y (N ∪ X):=by
    refine ⟨p,hp,lp,fun z hz=>Or.inr (Or.inr ?_)⟩
    rcases s z hz with (zs|(eq|eq|zn))|zt
    · exact Or.inr (sx zs)
    · exact Or.inr (sx (eq ▸ us))
    · exact Or.inr (tx (eq ▸ vt))
    · exact Or.inl zn
    · exact Or.inr (tx zt)
  exact (_z248 ne (Set.disjoint_union_right.mpr ⟨hd,hm⟩) L other).resolve_left (by change c+(a+e+b) ≠ 2; omega)
theorem _z142 {q n f} (hq:0<q) (boundary:BoundaryOrder G n f)
    (parity:_z273 G (_z279 f n)) {M N:Set V} (hd:Disjoint M N)
    (hm:Disjoint M (_z279 f n)) (hn:Disjoint N (_z279 f n)) {s t:ℕ}
    (ms:q≤ s) (mt:q≤ t) (total:2*q+1≤ s+t)
    (left:_z196 G M n f s) (right:_z196 G N n f t) :
    ∃ z ∈ G.cycleLengths,2*q ∣ z:=by
  by_contra miss
  have stepOne {X:Set V} (dis:Disjoint X (_z279 f n)) {a d count:ℕ}
      (ds:d=1 ∨ d=2) (enough:q≤ count) {x y:V}
      (xc:x ∈ _z279 f n) (yc:y ∈ _z279 f n) (xy:x ≠ y)
      (F:∀ i<count,_z303 G (insert x (insert y X)) x y (a+d*i+2)):d=1:=by
    rcases ds with h|rfl
    · exact h
    exfalso
    apply miss
    obtain ⟨l,P,par⟩:=parity x xc y yc xy (a%2) (by omega)
    have pos:0<l:=by
      obtain ⟨p,_,len,_⟩:=P
      by_contra! zero
      exact xy (Walk.exists_length_eq_zero_iff.mp ⟨p,by omega⟩)
    obtain ⟨w,hw,lw,ws⟩:=P
    have inner:l ∈ _z294 G x y (_z279 f n) := ⟨w,hw,lw,fun z hz=>Or.inr (Or.inr (ws _ hz))⟩
    apply _z41 (a:=a+2+l) hq (Nat.even_iff.mpr (by omega))
    intro i hi
    have cyc:=(_z248 xy dis (show a+2*i+2 ∈ _z294 G x y X from F i (by omega)) inner).resolve_left
      (by change a+2*i+2+l ≠ 2; omega)
    convert cyc using 1; omega
  obtain ⟨A,ab,ad,a,d,ds,L⟩:=left
  obtain ⟨B,bb,bd,c,e,es,R⟩:=right
  have ain (i:Bool):f (A i) ∈ _z279 f n := ⟨_,ab _,rfl⟩
  have bin (i:Bool):f (B i) ∈ _z279 f n := ⟨_,bb _,rfl⟩
  have ane (i:Bool):f (A i) ≠ f (A (!i)):=fun h=>ad _ (boundary.inj _ (ab _) _ (ab _) h)
  have bne (i:Bool):f (B i) ≠ f (B (!i)):=fun h=>bd _ (boundary.inj _ (bb _) _ (bb _) h)
  obtain rfl:=stepOne hm ds ms (ain false) (ain _) (ane false) (L false)
  obtain rfl:=stepOne hn es mt (bin false) (bin _) (bne false) (R false)
  obtain ⟨i,j,S,T,l,m,sx,tx,st,P,Q⟩:=_z218 boundary A B ab bb ad bd
  apply miss
  apply _z55 (a:=a+2+(l+(c+2)+m)) (by omega:0<2*q)
  intro z hz
  let b:=min z (s-1)
  have small:=Nat.min_le_left z (s-1)
  have last:=Nat.min_le_right z (s-1)
  have h:=_z174 (ane i) hd hm hn sx tx st P Q (L i b (by omega))
    (R j (z-b) (by dsimp[b]; omega)) (by omega)
  convert h using 1; omega
end DeanShortest
namespace DeanShortest
open SimpleGraph SimpleGraph.Walk
variable {V:Type*} {G:SimpleGraph V}
theorem complementary_arcs {o x y:V} (c:G.Walk o o) (hc:c.IsCycle)
    (hx:x ∈ c.support) (hy:y ∈ c.support) (hne:x ≠ y) :
    ∃ p q:G.Walk x y,p.IsPath ∧ q.IsPath ∧ p.length + q.length=c.length ∧
      p.support ⊆ c.support ∧ q.support ⊆ c.support:=by
  classical
  let w:=c.rotate x hx
  have hw:w.IsCycle:=hc.rotate hx
  have hy' : y ∈ w.support:=(c.mem_support_rotate_iff x hx).mpr hy
  let a:=w.takeUntil y hy'
  let b:=w.dropUntil y hy'
  have eq:a.append b=w:=w.take_spec hy'
  have hlen:a.length + b.length=c.length:=by
    rw[← Walk.length_append,eq,Walk.length_rotate]
  have ha:a.IsPath:=hw.isPath_takeUntil hy'
  have hb:b.IsPath:=(eq.symm ▸ hw).isPath_of_append_right (Walk.not_nil_of_ne hne)
  have sub:w.support ⊆ c.support:=fun _ h=>(c.mem_support_rotate_iff x hx).mp h
  refine ⟨a,b.reverse,ha,hb.reverse,by simpa using hlen,?_,?_⟩
  · exact fun _ h=>sub ((w.support_takeUntil_prefix_support hy').sublist.subset h)
  · intro v hv
    have hvb:v ∈ b.support:=by simpa using hv
    exact sub ((w.support_dropUntil_suffix_support hy').sublist.subset hvb)
theorem _z182 {a b:V} (w:G.Walk a b) (hne:a ≠ b):0 < w.length:=by
  cases w with
  | nil=>exact (hne rfl).elim
  | cons=>simp
theorem _z159 {x y z:V} {p:G.Walk x y} (hp:p.IsPath)
    (hne:x ≠ y) (hz:z ∉ p.support) (h1:G.Adj z x) (h2:G.Adj z y) :
    p.length+2 ∈ G.cycleLengths:=by
  let q:=p.reverse.cons h2
  have hq:q.IsPath:=hp.reverse.cons (by simpa using hz)
  let small:=q.cons h1.symm
  have hpos:=_z182 p hne
  have hsmall:small.IsCycle:=isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa[small] using hq,by simp[small,q]; omega⟩
  exact ⟨_,small,hsmall,by simp[small,q]⟩
end DeanShortest
namespace DeanShortest
open SimpleGraph DeanPolygons DeanBlocks Finset
theorem _z160 {V:Type*} {G:SimpleGraph V} {u v:V} (p:G.Walk u u)
    (hp:p.IsCycle):v ∈ p.support ↔ ∃ i < p.length,p.getVert i=v:=by
  constructor
  · intro h
    obtain ⟨i,hi,hle⟩:=Walk.mem_support_iff_exists_getVert.mp h
    by_cases hn:i=p.length
    · exact ⟨0,by have:=hp.three_le_length; omega,by simpa[hn] using hi⟩
    · exact ⟨i,by omega,hi⟩
  · rintro ⟨i,hi,rfl⟩
    exact p.getVert_mem_support i
theorem _z145 {V:Type*} {G:SimpleGraph V} {u z:V} (p:G.Walk u u)
    (hp:p.IsCycle) (ho:Odd p.length)
    (small:∀ m ∈ G.cycleLengths,Odd m → p.length≤ m) (hz:z ∉ p.support)
    {i j:ℕ} (hij:i<j) (hj:j<p.length) (ha:G.Adj z (p.getVert i))
    (hb:G.Adj z (p.getVert j)):j-i=2 ∨ j-i=p.length-2:=by
  have b:=_z161 hp
  have ne:p.getVert i ≠ p.getVert j:=fun he=>by
    have:=b.inj i (by omega) j hj he
    omega
  have out:z ∉ _z279 p.getVert p.length:=fun h=>hz ((_z160 p hp).mpr h)
  obtain ⟨⟨w,hw,hl,hs⟩,⟨w',hw',hl',hs'⟩⟩:=b.arcs hij hj
  have h:=_z159 hw ne (fun h=>out (hs _ h)) ha hb
  have h':=_z159 hw' ne (fun h=>out (hs' _ h)) ha hb
  have par:=Nat.odd_iff.mp ho
  by_cases oddgap:(j-i)%2=1
  · have:=small _ h (Nat.odd_iff.mpr (by omega))
    omega
  · have:=small _ h' (Nat.odd_iff.mpr (by omega))
    omega
theorem _z64 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
    [DecidableRel G.Adj] {u z:V} (p:G.Walk u u) (hp:p.IsCycle)
    (ho:Odd p.length) (hf:5≤ p.length)
    (small:∀ m ∈ G.cycleLengths,Odd m → p.length≤ m) (hz:z ∉ p.support) :
    ((G.neighborFinset z) ∩ p.support.toFinset).card≤ 2:=by
  classical
  let N:=G.neighborFinset z ∩ p.support.toFinset
  have idx (x:V) (hx:x ∈ N):∃ i < p.length,p.getVert i=x :=
    (_z160 p hp).mp (List.mem_toFinset.mp (mem_inter.mp hx).2)
  have edge (x:V) (hx:x ∈ N):G.Adj z x:=(G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
  change N.card≤ 2
  by_contra! many
  obtain ⟨x,hx⟩:=card_pos.mp (by omega:0<N.card)
  have cx:=card_erase_of_mem hx
  obtain ⟨y,hy⟩:=card_pos.mp (by omega:0<(N.erase x).card)
  have cy:=card_erase_of_mem hy
  obtain ⟨v,hv⟩:=card_pos.mp (by omega:0<((N.erase x).erase y).card)
  obtain ⟨hyx,hNy⟩:=mem_erase.mp hy
  obtain ⟨hvy,hv₁⟩:=mem_erase.mp hv
  obtain ⟨hvx,hNv⟩:=mem_erase.mp hv₁
  obtain ⟨i,hi,rfl⟩:=idx x hx
  obtain ⟨j,hj,rfl⟩:=idx y hNy
  obtain ⟨l,hl,rfl⟩:=idx v hNv
  have gap (a b:ℕ) (ha:a<p.length) (hb:b<p.length) (hne:a≠b)
      (h₁:G.Adj z (p.getVert a)) (h₂:G.Adj z (p.getVert b)) :
      b-a=2 ∨ b-a=p.length-2 ∨ a-b=2 ∨ a-b=p.length-2:=by
    rcases lt_or_gt_of_ne hne with hab|hab
    · exact (_z145 p hp ho small hz hab hb h₁ h₂).imp_right Or.inl
    · exact Or.inr (Or.inr (_z145 p hp ho small hz hab ha h₂ h₁))
  have g₁:=gap j i hj hi (fun h=>hyx (congrArg _ h)) (edge _ hNy) (edge _ hx)
  have g₂:=gap l i hl hi (fun h=>hvx (congrArg _ h)) (edge _ hNv) (edge _ hx)
  have g₃:=gap l j hl hj (fun h=>hvy (congrArg _ h)) (edge _ hNv) (edge _ hNy)
  have:=Nat.odd_iff.mp ho
  omega
end DeanShortest
namespace DeanShortest
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset
theorem _z123 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
    [DecidableRel G.Adj] {x} (p:G.Walk x x)
    (chordless:∀ {a b},a<b → b<p.length → G.Adj (p.getVert a) (p.getVert b) →
      b-a=1 ∨ b-a=p.length-1) (i) (hi:i<p.length)
    (deg:3≤ G.degree (p.getVert i)):∃ v ∉ p.support,G.Adj (p.getVert i) v:=by
  let prev:=if i=0 then p.length-1 else i-1
  let next:=if i+1=p.length then 0 else i+1
  by_contra! bad
  have sub:G.neighborFinset (p.getVert i) ⊆ {p.getVert prev,p.getVert next}:=by
    intro v hv
    have edge:=(G.mem_neighborFinset _ _).mp hv
    have hsup:v ∈ p.support:=by by_contra h; exact bad v h edge
    obtain ⟨j,he,hle⟩:=Walk.mem_support_iff_exists_getVert.mp hsup
    have idx:∃ j<p.length,p.getVert j=v:=by
      by_cases hn:j=p.length
      · exact ⟨0,by omega,by simpa[hn] using he⟩
      · exact ⟨j,by omega,he⟩
    obtain ⟨j,hj,rfl⟩:=idx
    have ne:i ≠ j:=fun h=>edge.ne (congrArg _ h)
    have cases:j=prev ∨ j=next:=by
      rcases lt_or_gt_of_ne ne with h|h
      · have:=chordless h hj edge
        dsimp[prev,next]
        split_ifs <;> omega
      · have:=chordless h hi edge.symm
        dsimp[prev,next]
        split_ifs <;> omega
    simpa only [mem_insert,mem_singleton] using cases.imp (congrArg _) (congrArg _)
  have:=card_le_card sub
  have:=card_le_two (a:=p.getVert prev) (b:=p.getVert next)
  rw[← card_neighborFinset_eq_degree]at deg
  omega
theorem _z185 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
    {T:Set V} (hG:IsTwoConn G) (x:V) (hx:x ∉ T)
    {W:Type} [Fintype W] {B:SimpleGraph W} (f:B ↪g G.induce T) (b z:W) (hz:z ≠ b)
    (boundary:∀ u w,(G.induce T).Adj (f u) w → w ∉ Set.range f → u=b) :
    ∃ u ≠ b,∃ t ∉ T,G.Adj (f u).val t:=by
  classical
  let i (w:W):V:=(f w).val
  let R:=univ.image i
  have inj:Function.Injective i:=fun a b eq=>f.injective (Subtype.ext eq)
  have hzr:i z ∈ R:=mem_image.mpr ⟨z,mem_univ _,rfl⟩
  have hxr:x ∉ R:=by
    rintro h
    obtain ⟨w,_,he⟩:=mem_image.mp h
    exact hx (he ▸ (f w).property)
  have xb:x ≠ i b:=fun he=>hx (he.symm ▸ (show i b ∈ T from (f b).property))
  have zb:i z ≠ i b:=fun e=>hz (inj e)
  obtain ⟨w,hw⟩:=(_z116 (U:={v | v ≠ i b}) zb xb).mp
    ((hG.2 (i b)) ⟨i z,zb⟩ ⟨x,xb⟩)
  obtain ⟨v,hv,t,ht,edge,_,q,hq⟩:=_z271 R hzr hxr w
  obtain ⟨u,_,rfl⟩:=mem_image.mp hv
  have hub:u ≠ b:=fun he=>(hw _ (hq _ q.end_mem_support).2) (congrArg i he)
  refine ⟨u,hub,t,?_,edge⟩
  intro hin
  apply hub (boundary u ⟨t,hin⟩ edge ?_)
  rintro ⟨a,he⟩
  exact ht (mem_image.mpr ⟨a,mem_univ _,congrArg Subtype.val he⟩)
end DeanShortest
namespace DeanSeparations
open SimpleGraph DeanBlocks DeanProgressions DeanPolygons
theorem _z5 {V W:Type} [Fintype W] [DecidableEq W]
    {G:SimpleGraph V} {B:SimpleGraph W} [DecidableRel B.Adj] {k:ℕ}
    (paths:_z162 k) (hc:G.Connected) (f:B ↪g G) (b:W)
    (hs:4≤ Fintype.card W) (ht:IsTwoConn B)
    (boundary:∀ v w,G.Adj (f v) w → w ∉ Set.range f → v=b)
    (u:W) (hub:u ≠ b) (v:V) (hne:f u ≠ v)
    (hd:∀ z ≠ b,z ≠ u → f z ≠ v → k≤ B.degree z) :
    _z269 (_z294 G (f u) v Set.univ) (k-1):=by
  classical
  let S:=Set.range f
  have family (t:W) (hut:u ≠ t) (avoid:∀ z,z ≠ t → f z ≠ v) :
      ∃ a d,(d=1 ∨ d=2) ∧ ∀ i<k-1,_z303 G S (f u) (f t) (a+d*i):=by
    have aug:B≤ _z295 B u t:=_z272 _ _ _
    obtain ⟨a,d,step,run⟩:=paths B u t hut hs (ht.1.mono aug)
      (fun r=>(ht.2 r).mono (fun _ _ h=>Or.inl h)) (by
        intro v w vu vt wu wt h
        by_cases eq:v=b
        · exact Or.inr (hd w (fun he=>h (eq.trans he.symm)) wu (avoid w wt))
        · exact Or.inl (hd v eq vu (avoid v vt)))
    refine ⟨a,d,step,fun i hi=>?_⟩
    obtain ⟨w,hw,hl,_⟩:=run i hi
    refine ⟨w.map f.toHom,hw.map f.injective,by simpa using hl,?_⟩
    intro z hz
    rw[Walk.support_map,List.mem_map]at hz
    obtain ⟨w,_,rfl⟩:=hz
    exact ⟨w,rfl⟩
  by_cases hv:v ∈ S
  · obtain ⟨t,rfl⟩:=hv
    obtain ⟨a,d,step,h⟩:=family t (fun e=>hne (congrArg f e)) (fun z ne eq=>ne (f.injective eq))
    refine ⟨a,d,step,fun i hi=>?_⟩
    obtain ⟨p,hp,hl,_⟩:=h i hi
    exact ⟨p,hp,hl,by simp⟩
  let T:={w:V | w=f b ∨ w ∉ S}
  let C:T := ⟨f b,Or.inl rfl⟩
  let Y:T := ⟨v,Or.inr hv⟩
  let incl:=Function.Embedding.subtype T
  have htconn:(G.induce T).Connected:=by
    apply _z10 incl C (fun a b=>hc (incl a) (incl b))
      (fun _ _ h=>h)
    intro a w h hw
    have hout:w ∉ T:=fun hin=>hw ⟨⟨w,hin⟩,rfl⟩
    have win:w ∈ S:=by by_contra miss; exact hout (Or.inr miss)
    obtain ⟨z,rfl⟩:=win
    left
    apply Subtype.ext
    exact a.property.resolve_right (fun ha=>hout (Or.inl (congrArg f (boundary z a.val h.symm ha))))
  obtain ⟨q⟩:=htconn C Y
  let p:=q.toPath
  let e:G.induce T ↪g G:=Embedding.induce T
  have tail:_z303 G T (e C) (e Y) p.val.length:=by
    refine ⟨p.val.map e.toHom,p.property.map e.injective,by simp,?_⟩
    intro w hw
    rw[Walk.support_map,List.mem_map]at hw
    obtain ⟨t,_,rfl⟩:=hw
    exact t.property
  obtain ⟨a,d,step,run⟩:=family b hub (fun z _ eq=>hv ⟨z,eq⟩)
  refine ⟨a+p.val.length,d,step,fun i hi=>?_⟩
  obtain ⟨w,hw,hl,_⟩:=_z267 (run i hi) tail (fun _ hin ht=>ht.resolve_right (fun h=>h hin))
  exact ⟨w,hw,hl.trans (by omega),by simp⟩
end DeanSeparations
namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset
theorem _z7 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (C:Finset V) (c₀:V) (hc₀:c₀ ∈ C)
    (hG:IsTwoConn G) {k L:ℕ} (hk:3≤ k-L) (r:V) (high:∀ v ≠ r,k≤ G.degree v)
    (T:Set V) [DecidablePred (· ∈ T)] (con:(G.induce T).Connected)
    (dis:Disjoint T (C:Set V)) (boundaryC:∀ v ∈ T,∀ w ∉ T,G.Adj v w → w ∈ C)
    (large:∃ v ∈ T,v ≠ r) (bounded:∀ w ∈ T,w ≠ r → (G.neighborFinset w ∩ C).card≤ L)
    (floor:ℕ) (floor_le:floor≤ k) (Q:Prop)
    (dense:∀ {W:Type} [Fintype W] [DecidableEq W] (B:SimpleGraph W) [DecidableRel B.Adj]
      (e:B ↪g G) (b:W),IsTwoConn B → (∀ w,e w ∈ T) →
      (∀ w ≠ b,k≤ B.degree w + (G.neighborFinset (e w) ∩ C).card) →
      (∀ w ≠ b,(G.neighborFinset (e w) ∩ C).card≤ L) →
      ∀ u v:W,u ≠ b → v ≠ b → u ≠ v → k-floor < (G.neighborFinset (e u) ∩ C).card →
        k-floor < (G.neighborFinset (e v) ∩ C).card → Q) :
    let loss:=fun v:V=>(G.neighborFinset v ∩ C).card
    Q ∨ ∃ u ∈ T,u ≠ r ∧ 1≤ loss u ∧
      ∀ v ∈ T,u ≠ v → ∀ j,(∀ w ∈ T,w ≠ u → w ≠ v → w ≠ r → loss w≤ j) →
        _z162 (max floor (k-min j (loss u))) →
        _z269 (_z294 G u v T) (k-min j (loss u)-1):=by
  classical
  let D:=G.induce T
  let loss:=fun v:V=>(G.neighborFinset v ∩ C).card
  obtain ⟨a⟩:=con.nonempty
  let r' : T:=if hr:r ∈ T then ⟨r,hr⟩ else a
  change Q ∨ ∃ u ∈ T,u ≠ r ∧ 1≤ loss u ∧ ∀ v ∈ T,u ≠ v → ∀ j,
    (∀ w ∈ T,w ≠ u → w ≠ v → w ≠ r → loss w≤ j) → _z162 (max floor (k-min j (loss u))) →
    _z269 (_z294 G u v T) (k-min j (loss u)-1)
  have lower (v:T):G.degree v.val≤ D.degree v+loss v.val:=by
    let e:=Function.Embedding.subtype (· ∈ T)
    have sub:G.neighborFinset v.val ⊆ (D.neighborFinset v).map e ∪ (G.neighborFinset v.val ∩ C):=by
      intro w hw
      by_cases h:w ∈ C
      · exact mem_union_right _ (mem_inter.mpr ⟨hw,h⟩)
      · exact mem_union_left _ (mem_map.mpr ⟨⟨w,by by_contra miss; exact h (boundaryC _ v.property _ miss ((G.mem_neighborFinset _ _).mp hw))⟩,(D.mem_neighborFinset _ _).mpr
          ((G.mem_neighborFinset _ _).mp hw),rfl⟩)
    have le:=(card_le_card sub).trans (card_union_le ..)
    simpa[loss] using le
  have different (v:T) (hv:v ≠ r'):v.val ≠ r:=by
    intro eq
    have hr:r ∈ T:=eq ▸ v.property
    exact hv (Subtype.ext (by simpa[r',hr] using eq))
  have highD (v:T) (hv:v ≠ r'):k-L≤ D.degree v:=by
    have:=high _ (different v hv)
    have:=lower v
    have h:loss v.val≤ L:=bounded _ v.property (different v hv)
    omega
  obtain ⟨v,hv,vr⟩:=large
  let u₀:T := ⟨v,hv⟩
  have sizeD:3≤ Fintype.card T:=by
    have lo:=lower u₀
    have hi:=high v vr
    have lV:loss v≤ L:=bounded v hv vr
    change G.degree v≤ D.degree u₀ + loss v at lo
    have:=D.degree_lt_card_verts u₀
    omega
  obtain ⟨W,inst,B,dec,b,f,sz,two,hd,mark,boundary⟩ :=
    _z79 D (by omega:2≤ k-L) r' sizeD con highD
  let _:=inst
  let _:=dec
  obtain ⟨z,_,hz⟩:=exists_mem_notMem_of_card_lt_card (s:={b}) (t:=univ) (by simp; omega)
  have zb:z ≠ b:=by simpa using hz
  have bsize:=(hd z zb).trans_lt (B.degree_lt_card_verts z)
  obtain ⟨v,vb,t,out,e⟩:=_z185 (T:=T) hG c₀ (fun h=>Set.disjoint_left.mp dis h hc₀) f b z zb boundary
  let I:=univ.erase b
  obtain ⟨u,hu,maxl⟩:=exists_max_image I (fun w=>loss (f w).val)
    ⟨v,mem_erase.mpr ⟨vb,mem_univ _⟩⟩
  have pos:1≤ loss (f u).val:=by
    apply le_trans _ (maxl v (mem_erase.mpr ⟨vb,mem_univ _⟩))
    exact card_pos.mpr ⟨t,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,boundaryC _ (f v).property _ out e⟩⟩
  have equality (w:W) (wb:w ≠ b):B.degree w=D.degree (f w):=by
    have eq:(B.neighborFinset w).map f.toEmbedding=D.neighborFinset (f w):=by
      ext a
      constructor
      · rintro h
        obtain ⟨j,hj,rfl⟩:=mem_map.mp h
        exact (D.mem_neighborFinset _ _).mpr (f.map_rel_iff.mpr ((B.mem_neighborFinset _ _).mp hj))
      · intro h
        have edge:=(D.mem_neighborFinset _ _).mp h
        have ran:a ∈ Set.range f:=by by_contra miss; exact wb (boundary _ _ edge miss)
        obtain ⟨j,rfl⟩:=ran
        exact mem_map.mpr ⟨j,(B.mem_neighborFinset _ _).mpr (f.map_rel_iff.mp edge),rfl⟩
    simpa using congrArg Finset.card eq
  have degree (w:W) (wb:w ≠ b):k≤ B.degree w+loss (f w).val:=by
    rw[equality w wb]
    exact (high _ (different (f w) (fun eq=>wb (mark w eq)))).trans (lower (f w))
  by_cases bad:∃ w:W,w ≠ b ∧ w ≠ u ∧ k-floor < loss (f w).val
  · obtain ⟨w,wb,wu,heavy⟩:=bad
    have max:=maxl w (mem_erase.mpr ⟨wb,mem_univ _⟩)
    exact Or.inl (dense B (f.trans (Embedding.induce T)) b two (fun z=>(f z).property) degree
      (fun z zb=>bounded _ (f z).property (different _ (fun eq=>zb (mark z eq))))
      w u wb (mem_erase.mp hu).1 wu heavy (heavy.trans_le max))
  right
  refine ⟨(f u).val,(f u).property,different _ (fun eq=>(mem_erase.mp hu).1 (mark u eq)),pos,?_⟩
  intro v vm ne j cap rooted
  let W' : T := ⟨v,vm⟩
  have hb (w:W) (wb:w ≠ b) (wu:w ≠ u) (wv:f w ≠ W') :
      max floor (k-min j (loss (f u).val))≤ B.degree w:=by
    have max:=maxl w (mem_erase.mpr ⟨wb,mem_univ _⟩)
    have lim:=cap _ (f w).property (fun e=>wu (f.injective (Subtype.ext e)))
      (fun e=>wv (Subtype.ext e)) (different _ (fun eq=>wb (mark w eq)))
    have hi:=degree w wb
    have le:loss (f w).val≤ k-floor:=by by_contra! miss; exact bad ⟨w,wb,wu,miss⟩
    omega
  obtain ⟨a,d,ds,run⟩:=_z5 rooted con f b (by omega) two boundary
    u (mem_erase.mp hu).1 W' (fun h=>ne (congrArg Subtype.val h)) hb
  refine ⟨a,d,ds,fun i hi=>?_⟩
  obtain ⟨q,hq,hl,_⟩:=run i (by omega)
  let emb:D ↪g G:=Embedding.induce T
  change _ ∈ _z294 G (emb (f u)) (emb W') T
  refine ⟨q.map emb.toHom,hq.map emb.injective,by simpa using hl,?_⟩
  intro z hz
  rw[Walk.support_map,List.mem_map]at hz
  obtain ⟨a,_,rfl⟩:=hz
  exact Or.inr (Or.inr a.property)
theorem _z13 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (C:Finset V) (c₀:V) (hc₀:c₀ ∈ C)
    (hG:IsTwoConn G) {k L:ℕ} (hk:3≤ k-L) (r:V) (high:∀ v ≠ r,k≤ G.degree v)
    (T:Set V) [DecidablePred (· ∈ T)] (con:(G.induce T).Connected)
    (dis:Disjoint T (C:Set V)) (boundaryC:∀ v ∈ T,∀ w ∉ T,G.Adj v w → w ∈ C)
    (large:∃ v ∈ T,v ≠ r) (bounded:∀ w ∈ T,w ≠ r → (G.neighborFinset w ∩ C).card≤ L)
    :
    let loss:=fun v:V=>(G.neighborFinset v ∩ C).card
    ∃ u ∈ T,u ≠ r ∧ 1≤ loss u ∧
      ∀ v ∈ T,u ≠ v → ∀ j,(∀ w ∈ T,w ≠ u → w ≠ v → w ≠ r → loss w≤ j) →
        _z162 (k-min j (loss u)) →
        _z269 (_z294 G u v T) (k-min j (loss u)-1):=by
  simpa only [false_or,Nat.zero_max] using _z7 G C c₀ hc₀ hG hk r high T con
    dis boundaryC large bounded 0 (Nat.zero_le _) False (by
      intro W _ _ B _ e b _ _ _ cap u v ub _ _ heavy _
      have:=cap u ub
      omega)
end DeanShortest
namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset
theorem _z111 {V:Type*} {G:SimpleGraph V} {x v:V} (p:G.Walk x x)
    (hp:p.IsCycle):v ∈ _z279 p.getVert p.length ↔ v ∈ p.support:=by
  constructor
  · rintro ⟨i,_,rfl⟩
    exact p.getVert_mem_support _
  · intro h
    obtain ⟨i,he,hi⟩:=Walk.mem_support_iff_exists_getVert.mp h
    by_cases eq:i=p.length
    · exact ⟨0,by have:=hp.three_le_length; omega,by simpa[eq] using he⟩
    · exact ⟨i,by omega,he⟩
theorem _z6 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (C:Finset V) (c₀:V) (hc₀:c₀ ∈ C)
    (hG:IsTwoConn G) {k L:ℕ} (hk:4≤ k-L) (r:V) (high:∀ v ≠ r,k≤ G.degree v)
    (T:Set V) [DecidablePred (· ∈ T)] (con:(G.induce T).Connected)
    (dis:Disjoint T (C:Set V)) (boundaryC:∀ v ∈ T,∀ w ∉ T,G.Adj v w → w ∈ C)
    (large:∃ v ∈ T,v ≠ r) (bounded:∀ w ∈ T,w ≠ r → (G.neighborFinset w ∩ C).card≤ L)
    (rooted:∀ j,1≤ j → j≤ L → _z162 (k-j)) :
    ∃ u ∈ T,u ≠ r ∧ 1≤ (G.neighborFinset u ∩ C).card ∧
      ∀ w ∈ T,u ≠ w → _z269 (_z294 G u w T) (k-(G.neighborFinset u ∩ C).card-1):=by
  obtain ⟨u,um,ur,pos,F⟩:=_z13 G C c₀ hc₀ hG (k:=k) (L:=L)
    (by omega) r high T con dis boundaryC large bounded
  have cap:=bounded u um ur
  refine ⟨u,um,ur,pos,fun v vm ne=>?_⟩
  have eq:=Nat.min_eq_right cap
  have P:=F v vm ne L (fun w wm _ _ wr=>bounded w wm wr)
    (by rw[eq]; exact rooted _ pos cap)
  simpa only [eq] using P
theorem _z11 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (C:Finset V) (c₀:V) (hc₀:c₀ ∈ C)
    (hG:IsTwoConn G) {k L:ℕ} (hk:4≤ k-L) (r:V) (high:∀ v ≠ r,k≤ G.degree v)
    (T:Set V) [DecidablePred (· ∈ T)] (con:(G.induce T).Connected)
    (dis:Disjoint T (C:Set V)) (boundaryC:∀ v ∈ T,∀ w ∉ T,G.Adj v w → w ∈ C)
    (large:∃ v ∈ T,v ≠ r) (bounded:∀ w ∈ T,w ≠ r → (G.neighborFinset w ∩ C).card≤ L)
    (rooted:∀ j,1≤ j → j≤ L → _z162 (k-j)) :
    ∃ u ∈ T,1≤ (G.neighborFinset u ∩ C).card ∧
      ∀ w ∈ T,u ≠ w → _z269 (_z294 G u w T) (k-(G.neighborFinset u ∩ C).card-1):=by
  obtain ⟨u,um,_,pos,F⟩:=_z6 G C c₀ hc₀ hG hk r high T con dis
    boundaryC large bounded rooted
  exact ⟨u,um,pos,F⟩
theorem _z39 {V:Type} [Fintype V] [DecidableEq V]
    {G:SimpleGraph V} (two:IsTwoConn G) {n:ℕ} {f:ℕ → V} (core:BoundaryOrder G n f)
    (M:Finset V) (dis:Disjoint (M:Set V) (_z279 f n))
    (boundary:∀ v ∈ M,∀ w ∉ M,G.Adj v w → w ∈ _z279 f n)
    (size:2≤ M.card) {u:V} (hu:u ∈ M) {t:V} (ht:t ∉ M) (edge:G.Adj u t)
    {count:ℕ} (family:∀ v ∈ M,u ≠ v → _z269 (_z294 G u v (M:Set V)) count) :
    _z196 G (M:Set V) n f count:=by
  classical
  have outside (i:ℕ) (hi:i<n):f i ∉ M:=fun h=>Set.disjoint_left.mp dis h ⟨i,hi,rfl⟩
  have hn:=core.size
  have twoOut:∃ a ∉ M,a ≠ t:=by
    by_cases h:f 0=t
    · exact ⟨_,outside 1 (by omega),fun eq=>by
        have:=core.inj 0 (by omega) 1 (by omega) (h.trans eq.symm)
        omega⟩
    · exact ⟨_,outside 0 (by omega),h⟩
  obtain ⟨v,hv,a,ha,b,hb,vu,ab,ua,vb⟩ :=
    _z45 (S:=M) two hu ht edge (exists_mem_ne size u) twoOut
  obtain ⟨i,hi,ei⟩:=boundary u hu a ha ua
  obtain ⟨j,hj,ej⟩:=boundary v hv b hb vb
  have ij:i ≠ j:=fun eq=>ab (ei.symm.trans ((congrArg _ eq).trans ej))
  obtain ⟨start,d,step,run⟩:=family v hv vu.symm
  let A:=fun t:Bool=>if t then j else i
  refine ⟨A,fun t=>?_,fun t=>?_,start,d,step,?_⟩
  · cases t <;> simp[A,hi,hj]
  · cases t <;> simp[A,ij,Ne.symm ij]
  intro t m hm
  obtain ⟨p,hp,hl,hs⟩:=run m hm
  have inside:_z303 G (M:Set V) u v (start+d*m) :=
    ⟨p,hp,hl,fun w hw=>(hs w hw).elim (fun h=>h ▸ hu) (fun h=>h.elim (fun h=>h ▸ hv) id)⟩
  cases t
  · simp only[A,Bool.false_eq_true,Bool.not_false,if_false,if_true,ei,ej]
    exact with_attachments inside ua.symm vb.symm ha hb ab
  · simp[A,ei,ej]
    exact with_attachments inside.rev vb.symm ua.symm hb ha ab.symm
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z14 {k:ℕ} (hk:7≤ k) {x:V}
    (p:G.Walk x x) (hp:p.IsCycle)
    (rooted:∀ j,1≤ j → j≤ 2 → _z162 (k-j))
    (r:V) (high:∀ v ≠ r,k≤ G.degree v) (two:IsTwoConn G)
    (bounded:∀ w ∉ p.support,(G.neighborFinset w ∩ p.support.toFinset).card≤ 2)
    (neighbors:∀ w ∉ p.support,∃ v ∉ p.support,G.Adj w v)
    (nonempty:∃ w,w ∉ p.support) (con:¬ (G.induce {v | v ∉ p.support}).Connected) :
    ∃ M N:Set V,Disjoint M N ∧ Disjoint M (_z279 p.getVert p.length) ∧
      Disjoint N (_z279 p.getVert p.length) ∧
      _z196 G M p.length p.getVert ((k-5)+2) ∧ _z196 G N p.length p.getVert ((k-5)+2):=by
  classical
  let C:=p.support.toFinset
  let U:=univ.filter (fun v=>v ∉ p.support)
  have hu (v:V):v ∈ U ↔ v ∉ p.support:=by simp[U]
  obtain ⟨w,hw⟩:=nonempty
  have edge_out (a:V) (ha:a ∈ U):∃ b ∈ U,G.Adj a b:=by
    obtain ⟨b,hb,e⟩:=neighbors a ((hu _).mp ha)
    exact ⟨b,(hu _).mpr hb,e⟩
  have eq:(U:Set V)={v | v ∉ p.support}:=by ext v; exact hu v
  obtain ⟨a,ha,b,hb,dis⟩:=_z0
    (G:=G) (U:=U) ⟨w,(hu _).mpr hw⟩ (by rwa[eq])
  have out (a:V):Disjoint (_z302 G U a:Set V) (_z279 p.getVert p.length) :=
    Set.disjoint_left.mpr (fun v h c=>(hu _).mp (_z221 h) ((_z111 p hp).mp c))
  have make (a:V) (ha:a ∈ U):_z196 G (_z302 G U a:Set V) p.length p.getVert
      ((k-5)+2):=by
    let M:=_z302 G U a
    have am:a ∈ M:=_z186 ha
    obtain ⟨b,hb,ab⟩:=edge_out a ha
    have bm:b ∈ M:=by by_contra miss; exact _z148 am hb miss ab
    have size:2≤ M.card:=by
      have:=card_le_card (show ({a,b} : Finset V) ⊆ M by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro am bm)
      rwa[card_pair ab.ne]at this
    have ex:∃ v ∈ M,v ≠ r:=by
      by_cases h:a=r
      · exact ⟨b,bm,h ▸ ab.ne.symm⟩
      · exact ⟨a,am,h⟩
    have sep:Disjoint (M:Set V) (C:Set V):=Set.disjoint_left.mpr
      (fun v hv hc=>(hu _).mp (_z221 hv) (List.mem_toFinset.mp hc))
    have boundary (v:V) (hv:v ∈ M) (w:V) (hw:w ∉ M) (e:G.Adj v w):w ∈ C:=by
      by_contra miss
      exact _z148 hv ((hu _).mpr (fun h=>miss (List.mem_toFinset.mpr h))) hw e
    have bound (w:V) (hw:w ∈ M):(G.neighborFinset w ∩ C).card≤ 2 :=
      bounded _ ((hu _).mp (_z221 hw))
    obtain ⟨u,um,pos,F⟩:=_z11 G C x (List.mem_toFinset.mpr p.start_mem_support)
      two (k:=k) (L:=2) (by omega) r high M (_z77 ha) sep boundary ex (fun v h _=>bound v h) rooted
    obtain ⟨t,ht⟩:=card_pos.mp pos
    obtain ⟨et,tc⟩:=mem_inter.mp ht
    apply _z39 two (_z161 hp) M (out a)
      (fun v hv w hw e=>(_z111 p hp).mpr (List.mem_toFinset.mp (boundary v hv w hw e)))
      size um (fun h=>Set.disjoint_left.mp sep h tc) ((G.mem_neighborFinset _ _).mp et)
    intro v hv ne
    obtain ⟨s,d,step,R⟩:=F v hv ne
    have:=bound u um
    exact ⟨s,d,step,fun i hi=>R i (by omega)⟩
  exact ⟨_,_,Finset.disjoint_coe.mpr dis,out a,out b,make a ha,make b hb⟩
end DeanShortest
namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] in
theorem _z126 {n f} (hn:5≤ n) (p:EarPolygon G 1 n f)
    (maximum:∀ g,¬ EarPolygon G 1 (n+1) g) {u:V} (fresh:u ∉ _z279 f n)
    (dense:n≤ 2*((range n).filter (fun i=>G.Adj u (f i))).card+1) :
    G.Adj u (f 1) ∨ G.Adj u (f (n-1)) ∨ (G.Adj u (f 0) ∧ (G.Adj u (f 2) ∨ G.Adj u (f (n-2)))):=by
  classical
  let A:=(range n).filter (fun i=>G.Adj u (f i))
  let prev (i:ℕ):=if i=0 then n-1 else i-1
  let next (i:ℕ):=if i+1=n then 0 else i+1
  have form (i:ℕ) (hi:i<n):(n-1+i)%n=prev i:=by
    dsimp[prev]
    split_ifs with z
    · simp[z,Nat.mod_eq_of_lt (by omega:n-1<n)]
    · rw[Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  have inv (i:ℕ) (hi:i<n):next (prev i)=i:=by dsimp[next,prev]; split_ifs <;> omega
  have inj:Set.InjOn prev (↑A:Set ℕ):=fun i hi j hj eq =>
    (inv i (mem_range.mp (mem_filter.mp hi).1)).symm.trans ((congrArg next eq).trans (inv j (mem_range.mp (mem_filter.mp hj).1)))
  let H:=A ∪ A.image prev
  have dis:Disjoint A (A.image prev):=Finset.disjoint_left.mpr (by
    rintro a ha hb
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hb
    have jt:=mem_range.mp (mem_filter.mp hj).1
    obtain ⟨g,P⟩:=_z228 p jt fresh (mem_filter.mp hj).2.symm (form j jt ▸ (mem_filter.mp ha).2.symm)
    exact maximum g P)
  have sh:H ⊆ range n:=by
    intro j hj
    rcases mem_union.mp hj with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨a,ha,rfl⟩:=mem_image.mp h
      have bound:=mem_range.mp (mem_filter.mp ha).1
      exact mem_range.mpr (by dsimp[prev]; split <;> omega)
  have thin:((range n) \ H).card≤ 1:=by
    rw[card_sdiff_of_subset sh,card_range,show H.card=A.card+A.card from (card_union_of_disjoint dis).trans (by rw[card_image_of_injOn inj])]
    change n≤ 2*A.card+1 at dense
    omega
  have hole (i:ℕ) (hi:i<n) (here:¬ G.Adj u (f i)) (there:¬ G.Adj u (f (next i))):i ∈ range n \ H:=by
    refine mem_sdiff.mpr ⟨mem_range.mpr hi,fun h=>?_⟩
    rcases mem_union.mp h with h|h
    · exact here (mem_filter.mp h).2
    · obtain ⟨j,hj,he⟩:=mem_image.mp h
      have e:next i=j:=he ▸ inv j (mem_range.mp (mem_filter.mp hj).1)
      exact there (e ▸ (mem_filter.mp hj).2)
  by_cases r:G.Adj u (f 1)
  · exact Or.inl r
  by_cases l:G.Adj u (f (n-1))
  · exact Or.inr (Or.inl l)
  right; right
  have zero:G.Adj u (f 0):=by
    by_contra no
    have a:=hole 0 (by omega) no (by simpa[next,show 1 ≠ n by omega] using r)
    have b:=hole (n-1) (by omega) l (by simpa[next,Nat.sub_add_cancel (by omega:1≤ n)] using no)
    have:=card_le_one.mp thin _ a _ b
    omega
  refine ⟨zero,?_⟩
  by_contra! miss
  have a:=hole 1 (by omega) r (by simpa[next,show 2 ≠ n by omega] using miss.1)
  have b:=hole (n-2) (by omega) miss.2 (by simpa[next,show n-2+1=n-1 by omega,show n-1 ≠ n by omega] using l)
  have:=card_le_one.mp thin _ a _ b
  omega
theorem _z52 {q n:ℕ} {f:ℕ → V} (p:EarPolygon G 1 n f)
    (hq:4≤ q) (ord:n<2*q) (maximum:∀ g,¬ EarPolygon G 1 (n+1) g)
    {M:Set V} (dis:Disjoint M (_z279 f n)) {u w:V} (hu:u ∈ M) (hw:w ∈ M)
    (ne:u ≠ w) {i:ℕ} (hi:i<n) (edge:G.Adj w (f i))
    (C:Finset V) (hc:∀ v,v ∈ C ↔ v ∈ _z279 f n) (cardC:C.card=n)
    (heavy:2*q-3 < 2*(G.neighborFinset u ∩ C).card)
    (bound:2*(G.neighborFinset u ∩ C).card≤ n)
    (F:_z269 (_z294 G u w M) (2*q-(G.neighborFinset u ∩ C).card-1)) :
    ∃ m ∈ G.cycleLengths,2*q ∣ m:=by
  classical
  have ct:(G.neighborFinset u ∩ C).card=q-1:=by omega
  let g:=fun j=>f ((j+i)%n)
  have P:EarPolygon G 1 n g:=.rotate p i hi (by intros; rfl)
  have subset:(range n).image g ⊆ C:=by
    rintro v hv
    obtain ⟨j,_,rfl⟩:=mem_image.mp hv
    exact (hc _).mpr ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  have inj:Set.InjOn g (↑(range n):Set ℕ):=fun a ha b hb =>
    P.boundary.inj _ (mem_range.mp ha) _ (mem_range.mp hb)
  have cover:=eq_of_subset_of_card_le subset (by rw[card_image_of_injOn inj,card_range,cardC])
  have eq:((range n).filter (fun j=>G.Adj u (g j))).image g=G.neighborFinset u ∩ C:=by
    ext v
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩:=mem_image.mp h
      obtain ⟨hj,e⟩:=mem_filter.mp hj
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,subset (mem_image.mpr ⟨_,hj,rfl⟩)⟩
    · intro h
      obtain ⟨e,c⟩:=mem_inter.mp h
      obtain ⟨j,hj,rfl⟩:=mem_image.mp (cover ▸ c)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(G.mem_neighborFinset _ _).mp e⟩,rfl⟩
  have full:=congrArg Finset.card eq
  rw[card_image_of_injOn (inj.mono (by exact filter_subset ..)),ct]at full
  have dis' : Disjoint M (_z279 g n):=Set.disjoint_left.mpr (fun v vm h=>by
    obtain ⟨j,hj,rfl⟩:=h
    exact Set.disjoint_left.mp dis vm ((hc _).mp (subset (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩))))
  have z:=_z126 (by omega:5≤ n) P maximum (Set.disjoint_left.mp dis' hu) (by rw[full]; omega)
  have e0:G.Adj w (g 0):=by simpa[g,Nat.mod_eq_of_lt hi] using edge
  obtain ⟨a,d,ds,R⟩:=F
  have arc {j t:ℕ} (jj:0<j) (jn:j<n) (adj:G.Adj u (g j))
      (tlo:min j (n-j)≤ t) (thi:t≤ max j (n-j)) (c:ℕ) (cc:c<q) :
      a+d*c+(t+2) ∈ G.cycleLengths:=by
    have inner:=(P.pair_paths (Or.inl rfl) jj jn (l:=t) (by
      unfold _z274
      simpa only [Nat.sub_zero,Nat.mod_one] using And.intro tlo (And.intro thi (rfl:0=0)))).rev
    obtain ⟨w',hp,lp,s⟩:=with_attachments inner adj e0 (Set.disjoint_left.mp dis' hu) (Set.disjoint_left.mp dis' hw) ne
    exact (_z248 ne dis' (R c (by omega)) ⟨w',hp,lp,s⟩).resolve_left (by change a+d*c+(t+2) ≠ 2; omega)
  have route {h j:ℕ} (hh:h=1 ∨ h=2) (atJ:j=h ∨ j=n-h) (adj:G.Adj u (g j))
      (i:ℕ) (hi:i<q) (t:ℕ) (lo:h≤ t) (up:t≤ n-h) :
      a+d*i+(t+2) ∈ G.cycleLengths :=
    arc (by omega) (by omega) adj (by omega) (by omega) i hi
  obtain ⟨h,j,hh,atJ,adj,common⟩:∃ h j,(h=1 ∨ h=2) ∧ (j=h ∨ j=n-h) ∧ G.Adj u (g j) ∧ (h=2 → G.Adj u (g 0)):=by
    rcases z with yes|yes|⟨z,yes|yes⟩
    · exact ⟨1,1,Or.inl rfl,Or.inl rfl,yes,by omega⟩
    · exact ⟨1,n-1,Or.inl rfl,Or.inr rfl,yes,by omega⟩
    · exact ⟨2,2,Or.inr rfl,Or.inl rfl,yes,fun _=>z⟩
    · exact ⟨2,n-2,Or.inr rfl,Or.inr rfl,yes,fun _=>z⟩
  have run:=route hh atJ adj
  rcases ds with rfl|rfl
  · by_cases one:h=1
    · apply _z55 (a:=a+3) (by omega:0<2*q)
      intro b hb
      let i:=min b (q-1)
      have low:=Nat.min_le_left b (q-1)
      have high:=Nat.min_le_right b (q-1)
      have res:=run i (by omega) (b-i+1) (by omega) (by dsimp[i]; omega)
      convert res using 1; omega
    have z:=common (by omega)
    have short:2 ∈ _z294 G u w (_z279 g n):=by
      refine ⟨.cons z e0.symm.toWalk,?_,rfl,?_⟩
      · simp[Adj.toWalk,Walk.cons_isPath_iff,z.ne,e0.ne.symm,ne]
      · intro y hy
        simp[Adj.toWalk]at hy
        rcases hy with eq|eq|eq
        · exact Or.inl eq
        · exact Or.inr (Or.inr ⟨0,by omega,eq.symm⟩)
        · exact Or.inr (Or.inl eq)
    apply _z55 (a:=a+2) (by omega:0<2*q)
    intro b hb
    by_cases early:b<q
    · have outer:=R b (by omega)
      have big:a+1*b ≠ 0:=by
        obtain ⟨w',_,lw,_⟩:=outer
        exact fun zero=>ne (Walk.exists_length_eq_zero_iff.mp ⟨w',lw.trans zero⟩)
      have res:=(_z248 ne dis' outer short).resolve_left (by change a+1*b+2 ≠ 2; omega)
      convert res using 1; omega
    let i:=min (b-2) (q-1)
    have lo:=Nat.min_le_left (b-2) (q-1)
    have up:=Nat.min_le_right (b-2) (q-1)
    have res:=run i (by omega) (b-i) (by omega) (by dsimp[i]; omega)
    convert res using 1; omega
  · apply _z55 (a:=a+(h+2)) (by omega:0<2*q)
    intro b hb
    let i:=min (b/2) (q-1)
    have lo:=Nat.min_le_left (b/2) (q-1)
    have up:=Nat.min_le_right (b/2) (q-1)
    have res:=run i (by omega) (h+b-2*i) (by omega) (by dsimp[i]; omega)
    convert res using 1; omega
end DeanReduction
namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions
variable {V:Type} {G:SimpleGraph V}
theorem _z127 {U M:Set V} {u w a b:V} {l m:ℕ} (dis:Disjoint M U)
    (ne:u ≠ w) (hu:u ∉ U) (hw:w ∉ U) (ua:G.Adj u a) (wb:G.Adj w b)
    (exterior:m ∈ _z294 G u w M) (arc:_z303 G U a b l) (len:1≤ l) :
    m+(l+2) ∈ G.cycleLengths:=by
  obtain ⟨q,hq,hl,hs⟩:=with_attachments arc ua wb hu hw ne
  have interior:l+2 ∈ _z294 G u w U := ⟨q,hq,hl,fun v hv=>hs v hv⟩
  exact (_z248 ne dis exterior interior).resolve_left (fun h=>by change m+(l+2)=2 at h; omega)
theorem _z28 {s k:ℕ} {f:ℕ → V} (core:BoundaryOrder G (2*s+1) f)
    (size:2≤ s) (hk:7≤ k) {M:Set V} (dis:Disjoint M (_z279 f (2*s+1)))
    {u w:V} (hu:u ∈ M) (hw:w ∈ M) (ne:u ≠ w) (e₀:G.Adj u (f 0))
    {j:ℕ} (hj:j=s+2 ∨ j=s-1) (ew:G.Adj w (f j)) (family:_z269 (_z294 G u w M) (k-2)) :
    ∃ a,Run G.cycleLengths a 1 k:=by
  obtain ⟨p,q⟩:=core.arcs (i:=0) (j:=j) (by omega) (by omega)
  have attach:=fun {l m} (h:m ∈ _z294 G u w M)
    (t:_z303 G (_z279 f (2*s+1)) (f 0) (f j) l) (len:1≤ l) =>
      _z127 dis ne (Set.disjoint_left.mp dis hu) (Set.disjoint_left.mp dis hw) e₀ ew h t len
  obtain ⟨a,d,hd,h⟩:=family
  have low (i:ℕ) (hi:i<k-2):a+d*i+(s+1) ∈ G.cycleLengths:=by
    rcases hj with eq|eq
    · convert attach (h i hi) q (by omega) using 1; omega
    · convert attach (h i hi) p (by omega) using 1; omega
  have top (i:ℕ) (hi:i<k-2):a+d*i+(s+4) ∈ G.cycleLengths:=by
    rcases hj with eq|eq
    · convert attach (h i hi) p (by omega) using 1; omega
    · convert attach (h i hi) q (by omega) using 1; omega
  rcases hd with rfl|rfl
  · refine ⟨a+s+1,fun i hi=>?_⟩
    by_cases lt:i<k-2
    · convert low i lt using 1; omega
    · convert top (i-3) (by omega) using 1; omega
  · refine ⟨a+s+3,fun i hi=>?_⟩
    by_cases even:i%2=0
    · convert low ((i+2)/2) (by omega) using 1; omega
    · convert top ((i-1)/2) (by omega) using 1; omega
theorem _z26 {s k:ℕ} {f:ℕ → V} (core:BoundaryOrder G (2*s+1) f)
    (size:2≤ s) (hk:7≤ k) {M:Set V} (dis:Disjoint M (_z279 f (2*s+1)))
    {u w:V} (hu:u ∈ M) (hw:w ∈ M) (ne:u ≠ w) (e₀:G.Adj u (f 0))
    (e₂:G.Adj u (f 2)) {j:ℕ} (hj:j=s+2 ∨ j=s+1) (ew:G.Adj w (f j))
    (family:_z269 (_z294 G u w M) (k-3)):∃ a,Run G.cycleLengths a 1 k:=by
  obtain ⟨p,q⟩:=core.arcs (i:=0) (j:=j) (by omega) (by omega)
  obtain ⟨r,t⟩:=core.arcs (i:=2) (j:=j) (by omega) (by omega)
  let X:=_z294 G u w M
  let Y:=Set.Icc (s+1) (s+4)
  have sum (m:ℕ) (hm:m ∈ X) (l:ℕ) (hl:l ∈ Y):m+l ∈ G.cycleLengths:=by
    obtain ⟨le,ge⟩:=hl
    have add:=fun {i l} (e:G.Adj u (f i))
      (z:_z303 G (_z279 f (2*s+1)) (f i) (f j) l) (len:1≤ l) =>
      _z127 dis ne (Set.disjoint_left.mp dis hu) (Set.disjoint_left.mp dis hw) e ew hm z len
    have choices:l=s+1 ∨ l=s+2 ∨ l=s+3 ∨ l=s+4:=by omega
    rcases hj with eq|eq
    · rcases choices with h|h|h|h
      · convert add e₀ q (by omega) using 1; omega
      · convert add e₂ r (by omega) using 1; omega
      · convert add e₂ t (by omega) using 1; omega
      · convert add e₀ p (by omega) using 1; omega
    · rcases choices with h|h|h|h
      · convert add e₂ r (by omega) using 1; omega
      · convert add e₀ q (by omega) using 1; omega
      · convert add e₀ p (by omega) using 1; omega
      · convert add e₂ t (by omega) using 1; omega
  have ry:Run Y (s+1) 1 4:=fun i hi=>⟨by omega,by omega⟩
  obtain ⟨a,d,step,rx⟩:=family
  have rx' : Run X a d ((k-4)+1):=fun i hi=>rx i (by omega)
  rcases step with rfl|rfl
  · have h:=_z222 (s:=k-4) (t:=3) rx' ry sum
    exact ⟨_,fun i hi=>h i (by omega)⟩
  · have h:=_z188 (s:=k-4) (t:=2) rx' ry sum
    exact ⟨_,fun i hi=>h i (by omega)⟩
end DeanShortest
namespace DeanShortest
open SimpleGraph DeanPolygons Finset
theorem _z18 {V:Type} [Fintype V] [DecidableEq V]
    {G:SimpleGraph V} [DecidableRel G.Adj] (r:V) (dr:2≤ G.degree r)
    (oddExists:∃ m ∈ G.cycleLengths,Odd m) :
    ∃ x,∃ p:G.Walk x x,p.IsCycle ∧ Odd p.length ∧
      (∀ m ∈ G.cycleLengths,Odd m → p.length≤ m) ∧
      (r ∉ p.support → ∃ v ∉ p.support,G.Adj r v):=by
  classical
  obtain ⟨⟨x,p,hp,len⟩,par⟩:=Nat.find_spec oddExists
  have odd:Odd p.length:=len ▸ par
  have small (m:ℕ) (hm:m ∈ G.cycleLengths) (ho:Odd m):p.length≤ m :=
    len ▸ Nat.find_min' oddExists ⟨hm,ho⟩
  by_cases good:r ∉ p.support → ∃ v ∉ p.support,G.Adj r v
  · exact ⟨x,p,hp,odd,small,good⟩
  push Not at good
  obtain ⟨out,allIn⟩:=good
  have cn:2≤ (G.neighborFinset r).card:=by simpa using dr
  obtain ⟨a,ha⟩:=card_pos.mp (by omega:0 < (G.neighborFinset r).card)
  obtain ⟨b,hb,ba⟩:=exists_mem_ne cn a
  have ra:=(G.mem_neighborFinset _ _).mp ha
  have rb:=(G.mem_neighborFinset _ _).mp hb
  have idx (w:V) (e:G.Adj r w):∃ i < p.length,p.getVert i=w :=
    (_z111 p hp).mpr (by by_contra miss; exact allIn w miss e)
  obtain ⟨i,hi,ei⟩:=idx a ra
  obtain ⟨j,hj,ej⟩:=idx b rb
  have construct {i j:ℕ} (lt:i<j) (hj:j<p.length) (e₁:G.Adj r (p.getVert i))
      (e₂:G.Adj r (p.getVert j)) :
      ∃ q:G.Walk r r,q.IsCycle ∧ q.length=p.length:=by
    obtain ⟨a,b⟩:=(_z161 hp).arcs lt hj
    have path:_z303 G (_z279 p.getVert p.length) (p.getVert i) (p.getVert j) (p.length-2):=by
      rcases _z145 p hp odd small out lt hj e₁ e₂ with h|h
      · simpa only [h] using b
      · simpa only [h] using a
    obtain ⟨t,ht,hl,hs⟩:=path
    have fresh:r ∉ t.support:=fun h=>out ((_z111 p hp).mp (hs _ h))
    let q:=(t.cons e₁).reverse.cons e₂
    refine ⟨q,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩,?_⟩
    · simp only[q,Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr (show (t.cons e₁).IsPath from ht.cons fresh).reverse
    · have:=hp.three_le_length
      simp[q,hl]; omega
    · have:=hp.three_le_length
      simp[q,hl]; omega
  have ne:i ≠ j:=fun h=>ba (ej.symm.trans ((congrArg _ h.symm).trans ei))
  obtain ⟨q,hq,le⟩:∃ q:G.Walk r r,q.IsCycle ∧ q.length=p.length:=by
    rcases lt_or_gt_of_ne ne with h|h
    · exact construct h hj (ei ▸ ra) (ej ▸ rb)
    · exact construct h hi (ej ▸ rb) (ei ▸ ra)
  exact ⟨r,q,hq,le ▸ odd,fun m hm ho=>le ▸ small m hm ho,fun h=>(h q.start_mem_support).elim⟩
end DeanShortest
namespace DeanShortest
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset
theorem _z65 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] {x:V} (p:G.Walk x x) (hp:p.IsCycle)
    {loss:ℕ} (hloss:loss≤ 2)
    (lowerExterior:∀ a:{v:V // v ∉ p.support},
      G.degree a.val≤ (G.induce {v | v ∉ p.support}).degree a + loss)
    {k:ℕ} (hk:7≤ k) (rooted:_z162 (k-loss)) (r:V) (deg:∀ v ≠ r,k≤ G.degree v)
    (mindeg:∀ v,loss+1≤ G.degree v) (hG:IsTwoConn G)
    {U:Finset V} (hU:∀ a,a ∈ U ↔ a ∉ p.support) (w:V) (hw:w ∈ U) :
    _z196 G (_z302 G U w:Set V) p.length p.getVert (k-loss-1):=by
  classical
  let M:=_z302 G U w
  let S:Set V:=M
  let D:=G.induce S
  let T:={v:V | v ∉ p.support}
  have incl (v:V) (hv:v ∈ S):v ∈ T:=(hU _).mp (_z221 hv)
  have exitToCycle (v:V) (hv:v ∈ S) (u:V) (hu:u ∉ S) (e:G.Adj v u):u ∈ p.support:=by
    by_contra h
    exact _z148 hv ((hU _).mpr h) hu e
  have lower (a:S):G.degree a.val≤ D.degree a+loss:=by
    let b:T := ⟨a.val,incl _ a.property⟩
    have h:=lowerExterior b
    have eq:D.degree a=(G.induce T).degree b:=by
      have h₁:=congrArg Finset.card (map_neighborFinset_induce (G:=G) (s:=S) a)
      have h₂:=congrArg Finset.card (map_neighborFinset_induce (G:=G) (s:=T) b)
      simp only[card_map,card_neighborFinset_eq_degree]at h₁ h₂
      refine Eq.trans ?_ (h₁.trans (Eq.trans ?_ h₂.symm))
      · exact congrArg (@SimpleGraph.degree _ D a) (Subsingleton.elim _ _)
      apply congrArg Finset.card
      ext v
      simp only[mem_inter,Set.mem_toFinset,mem_neighborFinset]
      constructor
      · rintro ⟨e,hin⟩
        exact ⟨e,incl _ hin⟩
      · rintro ⟨e,hin⟩
        exact ⟨e,by by_contra miss; exact hin (exitToCycle _ a.property v miss e)⟩
    rw[eq]
    exact h
  let W:S := ⟨w,_z186 hw⟩
  let r' : S:=if hr:r ∈ S then ⟨r,hr⟩ else W
  have high (v:S) (hv:v ≠ r'):k-loss≤ D.degree v:=by
    have hne:v.val ≠ r:=by
      intro he
      have hr:r ∈ S:=he ▸ v.property
      exact hv (Subtype.ext (by simpa[r',hr] using he))
    have:=deg _ hne
    have:=lower v
    omega
  have sizeD:3≤ Fintype.card S:=by
    have lw:=lower W
    change G.degree w≤ _ at lw
    have:=mindeg w
    obtain ⟨t,et⟩:=(D.degree_pos_iff_exists_adj W).mp (by omega)
    by_cases h:W=r'
    · have:=high t (fun he=>et.ne (h.trans he.symm))
      have:=D.degree_lt_card_verts t
      omega
    · have:=high W h
      have:=D.degree_lt_card_verts W
      omega
  have hconn:D.Connected:=_z77 hw
  obtain ⟨Z,inst,B,dec,b,f,sz,ht,hd,_,boundary⟩ :=
    _z79 D (by omega:2≤ k-loss) r' sizeD hconn high
  let _:=inst
  let _:=dec
  obtain ⟨z,_,hz⟩:=exists_mem_notMem_of_card_lt_card (s:={b}) (t:=univ) (by simp; omega)
  have hzb:z ≠ b:=by simpa using hz
  have bsize:=(hd z hzb).trans_lt (B.degree_lt_card_verts z)
  have xo:x ∉ S:=fun h=>incl _ h p.start_mem_support
  obtain ⟨u,hub,t,hout,edge⟩:=_z185 hG x xo f b z hzb boundary
  let X:=(f u).val
  have hx:X ∈ M:=(f u).property
  have sx:∃ a ∈ M,a ≠ X := ⟨(f b).val,(f b).property,fun h=>hub
    (f.injective (Subtype.ext h.symm))⟩
  have sy:∃ a ∉ M,a ≠ t:=by
    have:=hp.three_le_length
    have hne:=(_z161 hp).inj 0 (by omega) 1 (by omega)
    have outside (i:ℕ):p.getVert i ∉ M:=fun h=>incl _ h (p.getVert_mem_support i)
    by_cases he:p.getVert 0=t
    · exact ⟨_,outside 1,fun h=>by have:=hne (he.trans h.symm); omega⟩
    · exact ⟨_,outside 0,he⟩
  obtain ⟨y,hy,a,ha,b',hb',hyx,hab,ea,eb⟩ :=
    _z45 (S:=M) hG hx hout edge sx sy
  have index (v:V) (h:v ∈ p.support):∃ i<p.length,p.getVert i=v:=by
    obtain ⟨i,he,hle⟩:=Walk.mem_support_iff_exists_getVert.mp h
    by_cases hn:i=p.length
    · exact ⟨0,by have:=hp.three_le_length; omega,by simpa[hn] using he⟩
    · exact ⟨i,by omega,he⟩
  obtain ⟨i,hi,ei⟩:=index a (exitToCycle X hx a ha ea)
  obtain ⟨j,hj,ej⟩:=index b' (exitToCycle y hy b' hb' eb)
  have ij:i ≠ j:=fun h=>hab (ei.symm.trans ((congrArg _ h).trans ej))
  let Y:S := ⟨y,hy⟩
  obtain ⟨start,d,step,run⟩:=_z118 rooted hconn f b (by omega) ht hd boundary
    u hub Y (fun h=>hyx (congrArg Subtype.val h).symm)
  let A:=fun t:Bool=>if t then j else i
  refine ⟨A,fun t=>?_,fun t=>?_,start,d,step,?_⟩
  · cases t <;> simp[A,hi,hj]
  · cases t <;> simp[A,ij,Ne.symm ij]
  intro t n hn
  obtain ⟨path,hp',hl,_⟩:=run n (by omega)
  let e:D ↪g G:=Embedding.induce S
  have inside:_z303 G S (e (f u)) (e Y) (start+d*n):=by
    refine ⟨path.map e.toHom,hp'.map e.injective,by simpa using hl,?_⟩
    intro v h
    rw[Walk.support_map,List.mem_map]at h
    obtain ⟨a,_,rfl⟩:=h
    exact a.property
  cases t
  · simp only[A,Bool.false_eq_true,Bool.not_false,if_false,if_true,ei,ej]
    exact with_attachments inside ea.symm eb.symm ha hb' hab
  · simp[A,ei,ej]
    exact with_attachments inside.rev eb.symm ea.symm hb' ha (Ne.symm hab)
end DeanShortest
namespace DeanShortest
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset
theorem _z156 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] {x:V} (p:G.Walk x x) (hp:p.IsCycle)
    (ho:Odd p.length) (hf:5≤ p.length)
    (small:∀ m ∈ G.cycleLengths,Odd m → p.length≤ m)
    (a:{v:V // v ∉ p.support}) :
    G.degree a.val≤ (G.induce {v | v ∉ p.support}).degree a + 2:=by
  classical
  let T:={v:V | v ∉ p.support}
  let D:=G.induce T
  let N:=G.neighborFinset a.val ∩ p.support.toFinset
  let e:=Function.Embedding.subtype (· ∈ T)
  have sub:G.neighborFinset a.val ⊆ (D.neighborFinset a).map e ∪ N:=by
    intro b hb
    by_cases h:b ∈ p.support
    · exact mem_union_right _ (mem_inter.mpr ⟨hb,List.mem_toFinset.mpr h⟩)
    · exact mem_union_left _ (mem_map.mpr ⟨⟨b,h⟩,(D.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp hb),rfl⟩)
  have loss:=(card_le_card sub).trans (card_union_le ..)
  rw[card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]at loss
  have bound:N.card≤ 2:=_z64 p hp ho hf small a.property
  change G.degree a.val≤ D.degree a + 2
  omega
end DeanShortest
namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem _z90 {x:V} (p:G.Walk x x) (hp:p.IsCycle) (odd:Odd p.length)
    (small:∀ m ∈ G.cycleLengths,Odd m → p.length≤ m)
    {i j:ℕ} (lt:i<j) (bound:j<p.length) (edge:G.Adj (p.getVert i) (p.getVert j)) :
    j-i=1 ∨ j-i=p.length-1:=by
  obtain ⟨a,b⟩:=(_z161 hp).arcs lt bound
  have close {l} (h:_z303 G (_z279 p.getVert p.length) (p.getVert i) (p.getVert j) l)
      (hl:2≤ l):l+1 ∈ G.cycleLengths:=by
    obtain ⟨q,hq,len,_⟩:=h
    exact ⟨_,q.cons edge.symm,Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa using hq,by simp[len]; omega⟩,by simp[len]⟩
  by_contra! miss
  have par:=Nat.odd_iff.mp odd
  by_cases even:(j-i)%2=0
  · have:=small _ (close a (by omega)) (Nat.odd_iff.mpr (by omega))
    omega
  · have:=small _ (close b (by omega)) (Nat.odd_iff.mpr (by omega))
    omega
theorem _z87 {x u a:V} (p:G.Walk x x) (hp:p.IsCycle) (odd:Odd p.length)
    (small:∀ m ∈ G.cycleLengths,Odd m → p.length≤ m) (out:u ∉ p.support)
    (ha:a ∈ G.neighborFinset u ∩ p.support.toFinset) :
    ∃ q:G.Walk a a,q.IsCycle ∧ q.length=p.length ∧
      (∀ v,v ∈ q.support ↔ v ∈ p.support) ∧
      ((G.neighborFinset u ∩ p.support.toFinset).card=2 → G.Adj u (q.getVert 2)):=by
  classical
  let N:=G.neighborFinset u ∩ p.support.toFinset
  have haS:=List.mem_toFinset.mp (mem_inter.mp ha).2
  have ea:=(G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
  let c:=p.rotate a haS
  have hc:c.IsCycle:=hp.rotate haS
  have len:c.length=p.length:=Walk.length_rotate ..
  have supp (v:V):v ∈ c.support ↔ v ∈ p.support:=p.mem_support_rotate_iff ..
  by_cases two:N.card=2
  · obtain ⟨b,hb,ba⟩:=exists_mem_ne (s:=N) (by omega) a
    have bs:=(supp b).mpr (List.mem_toFinset.mp (mem_inter.mp hb).2)
    have eb:=(G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1
    obtain ⟨j,eq,hj⟩:=Walk.mem_support_iff_exists_getVert.mp bs
    have bound:j<c.length:=by
      by_contra! ge
      exact ba (by simpa[show j=c.length by omega] using eq.symm)
    have zero:0<j:=by
      by_contra! hz
      exact ba (by simpa[show j=0 by omega] using eq.symm)
    have gap:=_z145 c hc (len ▸ odd) (fun m hm h=>len ▸ small m hm h)
      (fun h=>out ((supp u).mp h)) zero bound (by simpa using ea) (eq ▸ eb)
    rcases gap with g|g
    · exact ⟨c,hc,len,supp,fun _=>by simpa[show j=2 by omega] using (eq ▸ eb:G.Adj u (c.getVert j))⟩
    · refine ⟨c.reverse,hc.reverse,by simpa using len,fun v=>by simpa using supp v,fun _=>?_⟩
      rw[Walk.getVert_reverse,show c.length-2=j by omega,eq]
      exact eb
  · exact ⟨c,hc,len,supp,fun h=>(two h).elim⟩
theorem _z1 {x:V} (p:G.Walk x x) (hp:p.IsCycle)
    (odd:Odd p.length) (hf:5≤ p.length) (small:∀ m ∈ G.cycleLengths,Odd m → p.length≤ m)
    {k:ℕ} (hk:7≤ k) (rooted:∀ j,1≤ j → j≤ 2 → _z162 (k-j))
    (r:V) (high:∀ v ≠ r,k≤ G.degree v) (large:∃ v ∉ p.support,v ≠ r) (two:IsTwoConn G)
    (con:(G.induce {v | v ∉ p.support}).Connected):∃ a,Run G.cycleLengths a 1 k:=by
  classical
  let C:=p.support.toFinset
  let M:={v:V | v ∉ C}
  have bound (v:V) (hv:v ∉ C):(G.neighborFinset v ∩ C).card≤ 2 :=
    _z64 p hp odd hf small (fun h=>hv (List.mem_toFinset.mpr h))
  have eqC:{v:V | v ∉ C} = {v | v ∉ p.support}:=by
    ext v
    exact not_congr List.mem_toFinset
  have conn:(G.induce {v | v ∉ C}).Connected:=eqC ▸ con
  have sep:Disjoint M (C:Set V):=Set.disjoint_left.mpr (fun _ a b=>a b)
  have front:∀ v ∈ M,∀ w ∉ M,G.Adj v w → w ∈ C:=by
    intro _ _ w hw _
    by_contra miss
    exact hw miss
  obtain ⟨v,hv,vr⟩:=large
  obtain ⟨u,hu,pos,family⟩:=_z11 G C x
    (List.mem_toFinset.mpr p.start_mem_support) two (k:=k) (L:=2) (by omega) r high
    M conn sep front ⟨v,fun h=>hv (List.mem_toFinset.mp h),vr⟩ (fun w hw _=>bound w hw) rooted
  let N:=G.neighborFinset u ∩ C
  obtain ⟨v,hv⟩:=card_pos.mp pos
  obtain ⟨q,hq,len,supp,second⟩:=_z87 p hp odd small (fun h=>hu (List.mem_toFinset.mpr h)) hv
  obtain ⟨s,hs⟩:=odd
  have eq:q.length=2*s+1:=by omega
  have hmin (m:ℕ) (hm:m ∈ G.cycleLengths) (ho:Odd m):q.length≤ m:=len ▸ small _ hm ho
  have qo:Odd q.length:=len ▸ ⟨s,hs⟩
  have core:=_z161 hq
  rw[eq]at core
  let alt:=if N.card=1 then s-1 else s+1
  let j:=if q.getVert (s+2)=r then alt else s+2
  have alt_lt:alt < 2*s+1:=by dsimp[alt]; split <;> omega
  have bounds:j < 2*s+1:=by dsimp[j]; split <;> omega
  have jr:q.getVert j ≠ r:=by
    dsimp[j]
    split_ifs with h
    · intro eqr
      have he:=core.inj alt alt_lt (s+2) (by omega) (eqr.trans h.symm)
      dsimp[alt]at he
      split at he <;> omega
    · exact h
  obtain ⟨w,hw,ew⟩:=_z123 q (fun lt hj e=>_z90 q hq qo hmin lt hj e)
    j (by omega) ((by omega:3≤ k).trans (high _ jr))
  have choice1 (one:N.card=1):j=s+2 ∨ j=s-1:=by
    simp only[j,alt,if_pos one]; split <;> simp
  have choice2 (one:N.card ≠ 1):j=s+2 ∨ j=s+1:=by
    simp only[j,alt,if_neg one]; split <;> simp
  have wM:w ∉ C:=fun h=>hw ((supp _).mpr (List.mem_toFinset.mp h))
  have dis:Disjoint M (_z279 q.getVert (2*s+1)):=by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨i,_,rfl⟩
    exact h (List.mem_toFinset.mpr ((supp _).mp (q.getVert_mem_support i)))
  have ea:G.Adj u (q.getVert 0):=by simpa using (G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1
  have onN (i:ℕ) (e:G.Adj u (q.getVert i)):q.getVert i ∈ N :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,List.mem_toFinset.mpr ((supp _).mp (q.getVert_mem_support i))⟩
  have diff (i j:ℕ) (hi:i<2*s+1) (hj:j<2*s+1) (neq:i≠j):q.getVert i ≠ q.getVert j :=
    fun he=>neq (core.inj _ hi _ hj he)
  by_cases one:N.card=1
  · have hj:=choice1 one
    have ne:u ≠ w:=by
      intro same
      have h:=card_le_one.mp one.le _ (onN 0 ea) _ (onN j (same ▸ ew.symm))
      exact diff 0 j (by omega) (by omega) (by omega) h
    have paths:=family w wM ne
    change _z269 (_z294 G u w M) (k-N.card-1) at paths
    rw[one]at paths
    exact _z28 core (by omega) hk dis hu wM ne ea (choice1 one) ew.symm
      (by convert paths using 1; omega)
  · have hj:=choice2 one
    have le:=bound u hu
    change N.card≤ 2 at le
    change 1≤ N.card at pos
    have twoN:N.card=2:=by omega
    have e₂:=second twoN
    have ne:u ≠ w:=by
      intro same
      let z:=q.getVert
      have h02:=diff 0 2 (by omega) (by omega) (by decide)
      have hz:=diff 0 j (by omega) (by omega) (by omega)
      have h₂:=diff 2 j (by omega) (by omega) (by omega)
      have sub:({z 0,z 2,z j} : Finset V) ⊆ N:=by
        simpa only [insert_subset_iff,singleton_subset_iff] using
          (show z 0 ∈ N ∧ z 2 ∈ N ∧ z j ∈ N from ⟨onN 0 ea,onN 2 e₂,onN _ (same ▸ ew.symm)⟩)
      have ct:=card_le_card sub
      have notin:z 0 ∉ ({z 2,z j} : Finset V) :=
        fun h=>((mem_insert.mp h).elim h02 (fun he=>hz (mem_singleton.mp he)))
      rw[card_insert_of_notMem notin,card_pair h₂,twoN]at ct
      omega
    have paths:=family w wM ne
    change _z269 (_z294 G u w M) (k-N.card-1) at paths
    rw[twoN]at paths
    exact _z26 core (by omega) hk dis hu wM ne ea e₂ (choice2 one) ew.symm
      (by convert paths using 1; omega)
end DeanShortest
namespace DeanWeak
open SimpleGraph DeanSeparations DeanBlocks
def _z198 {V:Type} [Fintype V] (G:SimpleGraph V):Prop :=
  4≤ Fintype.card V ∧ G.Connected ∧ ∀ v:V,IsTwoConn (G.induce {w | w ≠ v})
abbrev _z293 {V:Type} (z:V):={v:V // v ≠ z}
abbrev _z296 {V:Type} (G:SimpleGraph V) (z:V) (x y:_z293 z) :=
  _z295 (G.induce {v | v ≠ z}) x y
def _z297 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (k:ℕ) (z:V):Prop :=
  ∃ (x y:_z293 z),x ≠ y ∧ (∀ v,G.Adj z v ↔ v=x.val ∨ v=y.val) ∧
    _z198 (_z296 G z x y) ∧ k≤ (_z296 G z x y).minDegree
def _z300 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (k:ℕ):Prop :=
  (_z198 G ∧ ∃ r,∀ v ≠ r,k≤ G.degree v) ∨ ∃ z,_z297 G k z
theorem _z175 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (z:V) (x y:_z293 z) (hx:G.Adj z x.val) (hy:G.Adj z y.val)
    (v:_z293 z):(_z296 G z x y).degree v≤ G.degree v.val:=by
  classical
  let H:=_z296 G z x y
  let f (w:_z293 z):V:=if G.Adj v.val w.val then w.val else z
  have new_neighbor {w:_z293 z} (ha:H.Adj v w) (hn:¬G.Adj v.val w.val) :
      (v=x ∧ w=y) ∨ (v=y ∧ w=x):=(ha.resolve_left hn).2
  rw[← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn f
  · intro w hw
    have ha:H.Adj v w:=(mem_neighborFinset ..).mp hw
    apply (mem_neighborFinset ..).mpr
    by_cases hadj:G.Adj v.val w.val
    · simp[f,hadj]
    · rw[show f w=z from if_neg hadj]
      rcases new_neighbor ha hadj with ⟨h,_⟩ | ⟨h,_⟩
      · simpa[h] using hx.symm
      · simpa[h] using hy.symm
  · intro a ha b hb he
    have ha' : H.Adj v a:=(mem_neighborFinset ..).mp ha
    have hb' : H.Adj v b:=(mem_neighborFinset ..).mp hb
    by_cases h1:G.Adj v.val a.val <;> by_cases h2:G.Adj v.val b.val
    · exact Subtype.ext (by simpa[f,h1,h2] using he)
    · exact (a.property (by simpa[f,h1,h2] using he)).elim
    · exact (b.property (by simpa[f,h1,h2] using he.symm)).elim
    · have ha'':=new_neighbor ha' h1
      have hb'':=new_neighbor hb' h2
      grind
theorem _z201 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] {k:ℕ} {z:V} (h:_z297 G k z) :
    G.degree z=2 ∧ ∀ v ≠ z,k≤ G.degree v:=by
  obtain ⟨x,y,hxy,hn,_,hk⟩:=h
  constructor
  · have hset:G.neighborFinset z={x.val,y.val}:=by
      ext v
      simp[hn]
    rw[← card_neighborFinset_eq_degree,hset,Finset.card_pair (fun h=>hxy (Subtype.ext h))]
  · intro v hv
    exact (hk.trans ((_z296 G z x y).minDegree_le_degree ⟨v,hv⟩)).trans
      (_z175 G z x y ((hn _).mpr (Or.inl rfl)) ((hn _).mpr (Or.inr rfl)) ⟨v,hv⟩)
theorem _z216 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] {k:ℕ} (hw:_z300 G k):∃ r,∀ v ≠ r,k≤ G.degree v:=by
  rcases hw with ⟨_,h⟩ | ⟨r,h⟩
  · exact h
  · exact ⟨r,(_z201 G h).2⟩
end DeanWeak
namespace DeanWeak
open SimpleGraph DeanBlocks DeanSeparations
theorem _z281 {V:Type} (G:SimpleGraph V) (x y b:V)
    (hroot:b=x ∨ b=y) (hc:((_z295 G x y).induce {v | v ≠ b}).Connected)
    {u v:V} (hu:u ≠ b) (hv:v ≠ b):G.Reachable u v:=by
  let f:(_z295 G x y).induce {v | v ≠ b} →g G := ⟨Subtype.val,by
    intro a t h
    rcases h with h | ⟨_,h | h⟩
    · exact h
    · exact (hroot.elim (fun hb=>a.property (h.1.trans hb.symm))
        (fun hb=>t.property (h.2.trans hb.symm))).elim
    · exact (hroot.elim (fun hb=>t.property (h.2.trans hb.symm))
        (fun hb=>a.property (h.1.trans hb.symm))).elim⟩
  exact (hc ⟨u,hu⟩ ⟨v,hv⟩).map f
theorem connected_before_root_edge {W:Type} [Fintype W] (G:SimpleGraph W) (x y:W)
    (hne:x ≠ y) (size:3≤ Fintype.card W)
    (del:∀ w,((_z295 G x y).induce {v | v ≠ w}).Connected):G.Connected:=by
  classical
  obtain ⟨w,_,hw⟩:=Finset.exists_mem_notMem_of_card_lt_card
    (s:={x,y}) (t:=Finset.univ) (by
      rw[Finset.card_univ,Finset.card_pair hne]
      omega)
  simp only[Finset.mem_insert,Finset.mem_singleton,not_or]at hw
  have reach (u:W):G.Reachable u w:=by
    by_cases h:u=x
    · exact _z281 G x y y (Or.inr rfl) (del y) (h ▸ hne) hw.2
    · exact _z281 G x y x (Or.inl rfl) (del x) h hw.1
  exact @Connected.mk _ G (fun u v=>(reach u).trans (reach v).symm) ⟨x⟩
theorem _z50 {W:Type} [Fintype W] (G:SimpleGraph W) (x y:W)
    (hne:x ≠ y) (hH:_z198 (_z295 G x y)):G.Connected :=
  connected_before_root_edge G x y hne (by have:=hH.1; omega) (fun v=>(hH.2.2 v).1)
theorem follow {A B:Type} {H:SimpleGraph A} {G:SimpleGraph B} (f:A → B)
    (h:∀ {u v},H.Adj u v → G.Reachable (f u) (f v)) {u v:A} (hr:H.Reachable u v) :
    G.Reachable (f u) (f v):=by
  obtain ⟨w⟩:=hr
  induction w with
  | nil=>exact Reachable.refl _
  | cons ha _ ih=>exact (h ha).trans ih
theorem _z122 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] {k:ℕ} {z:V} (h:_z297 G k z):IsTwoConn G:=by
  obtain ⟨x,y,hxy,hn,h3,_⟩:=h
  have hx:=(hn _).mpr (Or.inl rfl:x.val=x.val ∨ x.val=y.val)
  have hy:=(hn _).mpr (Or.inr rfl:y.val=x.val ∨ y.val=y.val)
  have hbase:=_z50 (G.induce {v | v ≠ z}) x y hxy h3
  constructor
  · have reach (v:V):G.Reachable z v:=by
      by_cases h:v=z
      · exact h ▸ Reachable.refl _
      · exact hx.reachable.trans ((hbase x ⟨v,h⟩).map (Embedding.induce {v | v ≠ z}).toHom)
    exact @Connected.mk _ G (fun u v=>(reach u).symm.trans (reach v)) ⟨z⟩
  · intro r
    by_cases hr:r=z
    · exact hr ▸ hbase
    let r' : _z293 z := ⟨r,hr⟩
    let T:=G.induce {v | v ≠ r}
    let mid:_z293 r := ⟨z,Ne.symm hr⟩
    let f (a:{v:_z293 z // v ≠ r'}):_z293 r :=
      ⟨a.val.val,fun eq=>a.property (Subtype.ext eq)⟩
    have step {a b:{v:_z293 z // v ≠ r'}}
        (h:((_z296 G z x y).induce {v | v ≠ r'}).Adj a b):T.Reachable (f a) (f b):=by
      rcases h with h | ⟨_,hh | hh⟩
      · exact (show T.Adj (f a) (f b) from h).reachable
      · have h1:T.Adj mid (f a):=(hn _).mpr (Or.inl (congrArg Subtype.val hh.1))
        have h2:T.Adj mid (f b):=(hn _).mpr (Or.inr (congrArg Subtype.val hh.2))
        exact h1.symm.reachable.trans h2.reachable
      · have h1:T.Adj mid (f a):=(hn _).mpr (Or.inr (congrArg Subtype.val hh.1))
        have h2:T.Adj mid (f b):=(hn _).mpr (Or.inl (congrArg Subtype.val hh.2))
        exact h1.symm.reachable.trans h2.reachable
    have root:∃ a:{v:_z293 z // v ≠ r'},T.Adj mid (f a):=by
      by_cases h:x=r'
      · exact ⟨⟨y,by grind⟩,hy⟩
      · exact ⟨⟨x,h⟩,hx⟩
    obtain ⟨a,ha⟩:=root
    have reach (v:_z293 r):T.Reachable mid v:=by
      by_cases hv:v.val=z
      · have he:v=mid:=Subtype.ext hv
        exact he ▸ Reachable.refl _
      · let b:{v:_z293 z // v ≠ r'} :=
          ⟨⟨v.val,hv⟩,fun eq=>v.property (congrArg Subtype.val eq)⟩
        exact ha.reachable.trans (follow f step ((h3.2.2 r').1 a b))
    exact @Connected.mk _ T (fun u v=>(reach u).symm.trans (reach v)) ⟨mid⟩
theorem _z219 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] {k:ℕ} (hw:_z300 G k):IsTwoConn G:=by
  rcases hw with ⟨h,_⟩ | ⟨z,h⟩
  · exact ⟨h.2.1,fun v=>(h.2.2 v).1⟩
  · exact _z122 G h
theorem _z167 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (z:V) (x y:_z293 z) (hne:x ≠ y) (hmiss:¬G.Adj x.val y.val)
    (hn:∀ w,G.Adj z w ↔ w=x.val ∨ w=y.val) (v:_z293 z) :
    (_z296 G z x y).degree v=G.degree v.val:=by
  classical
  refine le_antisymm (_z175 G z x y ((hn _).mpr (Or.inl rfl))
    ((hn _).mpr (Or.inr rfl)) v) ?_
  let H:=_z296 G z x y
  let f (w:_z293 z):V:=if G.Adj v.val w.val then w.val else z
  rw[← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_surjOn f
  intro w hw
  have ha:=(G.mem_neighborFinset _ _).mp hw
  by_cases hwz:w=z
  · subst w
    have root:=(hn _).mp ha.symm
    rcases root with he | he
    · have vx:v=x:=Subtype.ext he
      subst v
      exact ⟨y,(H.mem_neighborFinset ..).mpr (_z169 _ hne),by simp[f,hmiss]⟩
    · have vy:v=y:=Subtype.ext he
      subst v
      have hmiss' : ¬ G.Adj y.val x.val:=fun h=>hmiss h.symm
      exact ⟨x,(H.mem_neighborFinset ..).mpr (_z169 _ hne).symm,by simp[f,hmiss']⟩
  · exact ⟨⟨w,hwz⟩,(H.mem_neighborFinset ..).mpr (Or.inl ha),by simp[f,ha]⟩
end DeanWeak
namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z9 {k:ℕ} (hk:7≤ k)
    (oddExists:∃ m ∈ G.cycleLengths,Odd m) (triangleFree:3 ∉ G.cycleLengths)
    (rooted:∀ j,1≤ j → j≤ 2 → _z162 (k-j))
    (r:V) (dr:2≤ G.degree r) (high:∀ v ≠ r,k≤ G.degree v) (two:IsTwoConn G) {Q:Prop}
    (connected:∀ a,Run G.cycleLengths a 1 k → Q)
    (separated:∀ {x} (p:G.Walk x x),p.IsCycle → Odd p.length → ∀ M N:Set V,
      Disjoint M N → Disjoint M (_z279 p.getVert p.length) → Disjoint N (_z279 p.getVert p.length) →
      _z196 G M p.length p.getVert ((k-5)+2) → _z196 G N p.length p.getVert ((k-5)+2) → Q):Q:=by
  classical
  obtain ⟨x,p,hp,odd,small,good⟩:=_z18 r dr oddExists
  let C:=p.support.toFinset
  let U:=univ.filter (fun v=>v ∉ p.support)
  have hu (v:V):v ∈ U ↔ v ∉ p.support:=by simp[U]
  have hf:5≤ p.length:=by
    have:=hp.three_le_length
    have:=Nat.odd_iff.mp odd
    have h:p.length ≠ 3:=fun h=>triangleFree ⟨_,p,hp,h⟩
    omega
  have edge_out (w:V) (hw:w ∈ U):∃ v ∈ U,G.Adj w v:=by
    by_cases eq:w=r
    · subst w
      obtain ⟨v,hv,e⟩:=good ((hu _).mp hw)
      exact ⟨v,(hu _).mpr hv,e⟩
    let W:{v:V // v ∉ p.support} := ⟨w,(hu _).mp hw⟩
    let D:=G.induce {v | v ∉ p.support}
    have loss:=_z156 G p hp odd hf small W
    change G.degree w≤ D.degree W + 2 at loss
    have:=high w eq
    obtain ⟨v,e⟩:=(D.degree_pos_iff_exists_adj W).mp (by omega)
    exact ⟨v.val,(hu _).mpr v.property,e⟩
  have pick:∃ i<p.length,p.getVert i ≠ r:=by
    by_cases h:p.getVert 0=r
    · exact ⟨1,by omega,fun e=>by
        have:=(_z161 hp).inj 0 (by omega) 1 (by omega) (h.trans e.symm)
        omega⟩
    · exact ⟨0,by omega,h⟩
  obtain ⟨i,hi,ir⟩:=pick
  obtain ⟨w,hw,_⟩:=_z123 p (fun h b e=>_z90 p hp odd small h b e)
    i hi ((by omega:3≤ k).trans (high _ ir))
  by_cases con:(G.induce {v | v ∉ p.support}).Connected
  · have large:∃ v ∉ p.support,v ≠ r:=by
      by_cases eq:w=r
      · obtain ⟨v,hv,e⟩:=edge_out w ((hu _).mpr hw)
        exact ⟨v,(hu _).mp hv,eq ▸ e.ne.symm⟩
      · exact ⟨w,hw,eq⟩
    obtain ⟨s,h⟩:=_z1 p hp odd hf small hk rooted r high large two con
    exact connected s h
  have neighbors (a:V) (ha:a ∉ p.support):∃ b ∉ p.support,G.Adj a b:=by
    obtain ⟨b,hb,e⟩:=edge_out a ((hu _).mpr ha)
    exact ⟨b,(hu _).mp hb,e⟩
  obtain ⟨M,N,dis,sm,sn,F,H⟩:=_z14 hk p hp rooted r high two
    (fun _ h=>_z64 p hp odd hf small h) neighbors ⟨w,hw⟩ con
  exact separated p hp odd M N dis sm sn F H
end DeanShortest
namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions DeanSeparations DeanBlocks Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem _z62 {n k L:ℕ} {f:ℕ → V} (p:EarPolygon G 1 n f)
    (hn:5≤ n) (counts:L+3≤ n) (order:n≤ k) {M:Set V} (dis:Disjoint M (_z279 f n))
    {u v:V} (hu:u ∈ M) (hv:v ∈ M) (ne:u ≠ v) {j:ℕ} (hj:j=1 ∨ j=n-1)
    (eu:G.Adj u (f 0)) (ev:G.Adj v (f j)) (outer:_z269 (_z294 G u v M) (k-L-1)) :
    ∃ start,Run G.cycleLengths start 1 k:=by
  classical
  let C:=_z279 f n
  have path (i:ℕ) (hi:i < n-1):_z303 G C (f 0) (f j) (i+1):=by
    apply p.pair_paths (Or.inl rfl) (i:=0) (j:=j) (by omega) (by omega)
    have h:j=1 ∨ j=n-1:=hj
    rcases h with h|h
    · change min (j-0) (n-(j-0))≤ i+1 ∧ i+1≤ max (j-0) (n-(j-0)) ∧ _
      rw[h,Nat.sub_zero,min_eq_left (by omega),max_eq_right (by omega)]
      exact ⟨by omega,by omega,(Nat.mod_one _).trans (Nat.mod_one _).symm⟩
    · change min (j-0) (n-(j-0))≤ i+1 ∧ i+1≤ max (j-0) (n-(j-0)) ∧ _
      rw[h,Nat.sub_zero,show n-(n-1)=1 by omega,min_eq_right (by omega),max_eq_left (by omega)]
      exact ⟨by omega,by omega,(Nat.mod_one _).trans (Nat.mod_one _).symm⟩
  have inside:Run {l | l ∈ _z294 G u v C ∧ 3≤ l} 3 1 ((n-3)+2):=by
    intro i hi
    obtain ⟨w,hw,len,s⟩:=with_attachments (path i (by omega)) eu ev
      (Set.disjoint_left.mp dis hu) (Set.disjoint_left.mp dis hv) ne
    exact ⟨⟨w,hw,len.trans (by omega),s⟩,by omega⟩
  obtain ⟨a,d,step,run⟩:=outer
  have run' : Run (_z294 G u v M) a d ((k-L-2)+1):=fun i h=>run i (by omega)
  have add (x:ℕ) (hx:x ∈ _z294 G u v M) (y:ℕ) (hy:y ∈ {l | l ∈ _z294 G u v C ∧ 3≤ l}) :
      x+y ∈ G.cycleLengths :=
    (_z248 ne dis hx hy.1).resolve_left (fun h=>by change x+y=2 at h; have:=hy.2; omega)
  rcases step with rfl|rfl
  · refine ⟨_,fun i hi=>_z222 (t:=n-3+1) run' inside add i (by omega)⟩
  · exact ⟨_,fun i hi=>_z188 run' inside add i (by omega)⟩
theorem _z2 {k n:ℕ} (hk:7≤ k) {f:ℕ → V}
    (p:EarPolygon G 1 n f) (hn:5≤ n) (nk:n < k)
    (maximal:∀ g,¬ EarPolygon G 1 (n+1) g)
    (rooted:∀ j,5≤ j → _z162 j) (r:V)
    (high:∀ v ≠ r,k≤ G.degree v) (two:IsTwoConn G)
    (reduced:5≤ k-n/2 ∨ ∀ w ∉ _z279 f n,w ≠ r →
      (G.neighborFinset w ∩ (range n).image f).card≤ k-5)
    (dense:∀ {M:Set V},Disjoint M (_z279 f n) → ∀ {u w:V},u ∈ M → w ∈ M → u ≠ w →
      ∀ {i:ℕ},i<n → G.Adj w (f i) → ∀ C:Finset V,(∀ v,v ∈ C ↔ v ∈ _z279 f n) → C.card=n →
      k-3 < 2*(G.neighborFinset u ∩ C).card → 2*(G.neighborFinset u ∩ C).card≤ n →
      _z269 (_z294 G u w M) (k-(G.neighborFinset u ∩ C).card-1) → ∃ m ∈ G.cycleLengths,k ∣ m)
    (separated:∀ M N:Set V,Disjoint M N → Disjoint M (_z279 f n) → Disjoint N (_z279 f n) →
      _z196 G M n f ((k-(k-3)/2-3)+2) → _z196 G N n f ((k-(k-3)/2-3)+2) →
      ∃ m ∈ G.cycleLengths,k ∣ m):∃ m ∈ G.cycleLengths,k ∣ m:=by
  classical
  by_cases noCycle:∃ m ∈ G.cycleLengths,k ∣ m
  · exact noCycle
  let C:=(range n).image f
  let U:=univ \ C
  have memC {v:V} : v ∈ C ↔ v ∈ _z279 f n:=by simp[C,_z279]
  have image {i:ℕ} (hi:i<n):f i ∈ C:=memC.mpr ⟨i,hi,rfl⟩
  have inj:Set.InjOn f (↑(range n):Set ℕ):=fun i hi j hj=>p.boundary.inj _ (mem_range.mp hi) _ (mem_range.mp hj)
  have cardC:C.card=n:=by simp[C,card_image_of_injOn inj]
  have out {v:V} : v ∈ U ↔ v ∉ C:=by simp[U]
  let loss (w:V):=(G.neighborFinset w ∩ C).card
  have bound {w:V} (hw:w ∈ U):loss w≤ n/2:=by
    let S:=(range n).filter (fun i=>G.Adj w (f i))
    have eq:S.image f=G.neighborFinset w ∩ C:=by
      ext v
      constructor
      · rintro h
        obtain ⟨i,hi,rfl⟩:=mem_image.mp h
        obtain ⟨hi,e⟩:=mem_filter.mp hi
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,image (mem_range.mp hi)⟩
      · intro h
        obtain ⟨a,b⟩:=mem_inter.mp h
        obtain ⟨i,hi,rfl⟩:=memC.mp b
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,(G.mem_neighborFinset _ _).mp a⟩,rfl⟩
    have b:=_z40 p maximal (fun h=>(out.mp hw) (memC.mpr h))
    change 2*S.card≤ n at b
    change (G.neighborFinset w ∩ C).card≤ n/2
    rw[← eq,card_image_of_injOn (inj.mono (show (S:Set ℕ) ⊆ ↑(range n) from filter_subset ..))]
    omega
  let L:=min (n/2) (k-5)
  have safe:5≤ k-L:=by dsimp[L]; omega
  have limit {v:V} (hv:v ∈ U) (vr:v ≠ r):loss v≤ L:=by
    apply le_min (bound hv)
    rcases reduced with h|h
    · have:=bound hv
      omega
    · exact h _ (fun h=>(out.mp hv) (memC.mpr h)) vr
  have select (c u:V) (hc:c ∈ C) (hr:c ≠ r) (un:¬ G.Adj c u):∃ w ∈ U,w ≠ r ∧ w ≠ u ∧ G.Adj c w:=by
    by_contra! no
    have sub:G.neighborFinset c ⊆ insert r (C.erase c):=by
      intro w hw
      have e:=(G.mem_neighborFinset _ _).mp hw
      by_cases wc:w ∈ C
      · exact mem_insert_of_mem (mem_erase.mpr ⟨e.ne.symm,wc⟩)
      · by_cases wr:w=r
        · simp[wr]
        · by_cases wu:w=u
          · exact (un (wu ▸ e)).elim
          · exact (no w (out.mpr wc) wr wu e).elim
    have h:=(card_le_card sub).trans (card_insert_le ..)
    rw[card_erase_of_mem hc,cardC]at h
    rw[card_neighborFinset_eq_degree]at h
    have:=high c hr
    omega
  have base:∃ w ∈ U,w ≠ r:=by
    have pick:∃ c ∈ C,c ≠ r:=exists_mem_ne (by omega:2≤ C.card) r
    obtain ⟨c,hc,cr⟩:=pick
    obtain ⟨w,hw,wr,_⟩:=select c c hc cr (fun h=>h.ne rfl)
    exact ⟨w,hw,wr⟩
  obtain ⟨w,hw,wr⟩:=base
  let M:=_z302 G U w
  have boundary (a x:V) (hx:x ∈ _z302 G U a) (y:V) (hy:y ∉ _z302 G U a)
      (e:G.Adj x y):y ∈ C:=by
    by_contra miss
    exact _z148 hx (out.mpr miss) hy e
  have sep (a:V):Disjoint (_z302 G U a:Set V) (C:Set V) :=
    Set.disjoint_left.mpr (fun _ h=>out.mp (_z221 h))
  have sep' (a:V):Disjoint (_z302 G U a:Set V) (_z279 f n) :=
    Set.disjoint_left.mpr (fun _ h hv=>Set.disjoint_left.mp (sep a) h (memC.mpr hv))
  have pivot (a:V) (ha:a ∈ U) (ar:a ≠ r) :=
    _z11 G C (f 0) (image (by omega)) two
      (k:=k) (L:=L) (by omega) r high (_z302 G U a:Set V) (_z77 ha)
      (sep a) (boundary a) ⟨a,_z186 ha,ar⟩ (fun _ h vr=>limit (_z221 h) vr)
      (fun j _ hj=>rooted (k-j) (by omega))
  have make (a:V) (ha:a ∈ U) (ar:a ≠ r):_z196 G (_z302 G U a:Set V) n f
      ((k-(k-3)/2-3)+2):=by
    obtain ⟨u,hum,pos,F⟩:=pivot a ha ar
    obtain ⟨t,ht⟩:=card_pos.mp pos
    obtain ⟨ut,tc⟩:=mem_inter.mp ht
    have sz:2≤ (_z302 G U a).card:=by
      by_contra! one
      have am:=_z186 (G:=G) ha
      have sub:G.neighborFinset a ⊆ C:=by
        intro v hv
        apply boundary a a am v _ ((G.mem_neighborFinset _ _).mp hv)
        intro vm
        exact ((G.mem_neighborFinset _ _).mp hv).ne (card_le_one.mp (by omega) _ am _ vm)
      have:=card_le_card sub
      rw[card_neighborFinset_eq_degree,cardC]at this
      have:=high a ar
      omega
    have manageable:(G.neighborFinset u ∩ C).card≤ (k-3)/2:=by
      by_contra! heavy
      have bigOut:∃ v ∉ _z302 G U a,v ≠ t:=by
        by_cases e:f 0=t
        · exact ⟨f 1,fun h=>Set.disjoint_left.mp (sep a) h (image (by omega)),fun h=>by
            have:=p.boundary.inj 0 (by omega) 1 (by omega) (e.trans h.symm)
            omega⟩
        · exact ⟨f 0,fun h=>Set.disjoint_left.mp (sep a) h (image (by omega)),e⟩
      obtain ⟨v,vm,_,_,b,bm,vu,_,_,vb⟩:=_z45 two (_z302 G U a)
        hum (fun h=>Set.disjoint_left.mp (sep a) h tc) ((G.mem_neighborFinset _ _).mp ut)
        (exists_mem_ne sz u) bigOut
      obtain ⟨i,hi,e⟩:=memC.mp (boundary a v vm b bm vb)
      have b:=bound (_z221 hum)
      change (G.neighborFinset u ∩ C).card≤ n/2 at b
      exact noCycle (dense (sep' a) hum vm vu.symm hi
        (e ▸ vb) C (fun _=>memC) cardC (by omega) (by omega) (F v vm vu.symm))
    apply _z39 two p.boundary _ (sep' a)
      (fun v hv w hw e=>memC.mp (boundary a v hv w hw e)) sz hum
      (fun h=>Set.disjoint_left.mp (sep a) h tc) ((G.mem_neighborFinset _ _).mp ut)
    intro v hv ne
    obtain ⟨s,d,step,R⟩:=F v hv ne
    have b:=bound (_z221 hum)
    change (G.neighborFinset u ∩ C).card≤ _ at b
    exact ⟨s,d,step,fun i hi=>R i (by omega)⟩
  by_cases extra:∃ a ∈ U,a ≠ r ∧ a ∉ M
  · obtain ⟨a,ha,ar,am⟩:=extra
    have dis:Disjoint (M:Set V) (_z302 G U a:Set V):=by
      apply Set.disjoint_left.mpr
      intro v vm hv
      obtain ⟨_,t,inside⟩:=_z195.mp hv
      exact am (_z51 vm t.reverse (fun x hx=>inside x (by simpa using hx))
        a t.reverse.end_mem_support)
    exact separated _ _ dis (sep' w) (sep' a) (make w hw wr) (make a ha ar)
  obtain ⟨u,um,pos,F⟩:=pivot w hw wr
  obtain ⟨a,ha⟩:=card_pos.mp pos
  obtain ⟨ua,ac⟩:=mem_inter.mp ha
  obtain ⟨i,hi,ei⟩:=memC.mp ac
  let g:=fun j=>f ((j+i)%n)
  have q:EarPolygon G 1 n g:=.rotate p i hi (by intros; rfl)
  have gc (j:ℕ):g j ∈ C:=image (Nat.mod_lt _ (by omega))
  have e0:G.Adj u (g 0):=by
    simpa[g,Nat.mod_eq_of_lt hi,ei] using (G.mem_neighborFinset _ _).mp ua
  have pick:∃ j,(j=1 ∨ j=n-1) ∧ g j ≠ r:=by
    by_cases h:g 1=r
    · exact ⟨n-1,Or.inr rfl,fun eq=>by
        have:=q.boundary.inj 1 (by omega) (n-1) (by omega) (h.trans eq.symm)
        omega⟩
    · exact ⟨1,Or.inl rfl,h⟩
  obtain ⟨j,hj,jr⟩:=pick
  have notU:¬ G.Adj (g j) u:=by
    intro ej
    have fresh:u ∉ _z279 g n:=by
      rintro ⟨h,_,e⟩
      exact Set.disjoint_left.mp (sep w) um (e ▸ gc h)
    rcases hj with h|h
    · obtain ⟨t,ht⟩:=_z228 q (i:=1) (by omega) fresh (h ▸ ej)
        (by simpa[show n-1+1=n by omega] using e0.symm)
      exact maximal t ht
    · obtain ⟨t,ht⟩:=_z228 q (i:=0) (by omega) fresh e0.symm
        (by simpa[Nat.mod_eq_of_lt (by omega:n-1<n),h] using ej)
      exact maximal t ht
  obtain ⟨v,vU,vr,vu,ev⟩:=select (g j) u (gc j) jr notU
  have vm:v ∈ M:=by by_contra miss; exact extra ⟨v,vU,vr,miss⟩
  have dis:Disjoint (M:Set V) (_z279 g n):=Set.disjoint_left.mpr
    (fun v h ⟨j,_,e⟩=>Set.disjoint_left.mp (sep w) h (e ▸ gc j))
  have b:=bound (_z221 um)
  change (G.neighborFinset u ∩ C).card≤ n/2 at b
  obtain ⟨s,R⟩:=_z62 q hn (by omega) (by omega:n≤ k) dis um vm vu.symm hj
    e0 ev.symm (F v vm vu.symm)
  exact _z55 (by omega) R
end DeanReduction
namespace DeanReduction
open SimpleGraph DeanSeparations DeanProgressions DeanBlocks DeanShortest
variable {V:Type} [DecidableEq V] {G:SimpleGraph V}
def _z170 (G:SimpleGraph V) {c:V} (a b:{v:V // v ≠ c}) :
    SimpleGraph {v:V // v ≠ c} where
  Adj u v:=(u ≠ b ∧ v ≠ b ∧ G.Adj u.val v.val) ∨
    (u=b ∧ v ≠ b ∧ v ≠ a ∧ (G.Adj b.val v.val ∨ G.Adj c v.val)) ∨
    (v=b ∧ u ≠ b ∧ u ≠ a ∧ (G.Adj b.val u.val ∨ G.Adj c u.val))
  symm := ⟨by rintro u v (⟨hu,hv,h⟩|h|h)
              · exact Or.inl ⟨hv,hu,h.symm⟩
              · exact Or.inr (Or.inr h)
              · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by rintro u (⟨_,_,h⟩|⟨e,h,_⟩|⟨e,h,_⟩)
                  · exact h.ne rfl
                  · exact h e
                  · exact h e⟩
theorem _z187 [Fintype V] [DecidableRel G.Adj]
    {c:V} (a b:{v:V // v ≠ c}) (u:{v:V // v ≠ c}) (ua:u ≠ a) (ub:u ≠ b)
    (unique:G.Adj u.val b.val → ¬ G.Adj u.val c) :
    letI:=Classical.decRel (_z170 G a b).Adj
    G.degree u.val≤ (_z170 G a b).degree u:=by
  classical
  let H:=_z170 G a b
  let proj (w:V):{v:V // v ≠ c}:=if h:w=c then b else ⟨w,h⟩
  rw[← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn proj
  · intro w hw
    have e:=(G.mem_neighborFinset _ _).mp hw
    apply (H.mem_neighborFinset _ _).mpr
    by_cases wc:w=c
    · subst w
      simpa only [proj,dif_pos rfl] using (show H.Adj u b from Or.inr (Or.inr ⟨rfl,ub,ua,Or.inr e.symm⟩))
    · let W:{v:V // v ≠ c} := ⟨w,wc⟩
      change H.Adj u (proj w)
      rw[show proj w=W from dif_neg wc]
      by_cases wb:W=b
      · exact Or.inr (Or.inr ⟨wb,ub,ua,Or.inl (congrArg Subtype.val wb ▸ e.symm)⟩)
      · exact Or.inl ⟨ub,wb,e⟩
  · intro v hv w hw eq
    have ev:=(G.mem_neighborFinset _ _).mp hv
    have ew:=(G.mem_neighborFinset _ _).mp hw
    by_cases vc:v=c <;> by_cases wc:w=c
    · exact vc.trans wc.symm
    · have same:b.val=w:=by simpa[proj,vc,wc] using congrArg Subtype.val eq
      exact (unique (same ▸ ew) (vc ▸ ev)).elim
    · have same:v=b.val:=by simpa[proj,vc,wc] using congrArg Subtype.val eq
      exact (unique (same ▸ ev) (wc ▸ ew)).elim
    · simpa[proj,vc,wc] using congrArg Subtype.val eq
omit [DecidableEq V] in
theorem _z282 {c:V} {a b u v:{w:V // w ≠ c}}
    (p:(_z170 G a b).Walk u v) (avoid:b ∉ p.support) :
    ∃ q:G.Walk u.val v.val,q.support=p.support.map Subtype.val ∧ q.length=p.length:=by
  induction p with
  | nil=>exact ⟨.nil,rfl,rfl⟩
  | @cons u w v e t ih =>
    have hu:u ≠ b:=fun h=>avoid (by simp[h])
    have tail:b ∉ t.support:=fun h=>avoid (by simp[h])
    have hw:w ≠ b:=fun h=>tail (h ▸ t.start_mem_support)
    have edge:G.Adj u.val w.val:=by
      rcases e with h|h|h
      · exact h.2.2
      · exact (hu h.1).elim
      · exact (hw h.1).elim
    obtain ⟨q,hs,hl⟩:=ih tail
    exact ⟨q.cons edge,by simp[hs],by simp[hl]⟩
omit [DecidableEq V] in
theorem _z194 {a w b c:V} {p:G.Walk w a} (hp:p.IsPath)
    (wa:w ≠ a) (bc:G.Adj b c) (ba:G.Adj b a) (ca:G.Adj c a)
    (hb:b ∉ p.support) (hc:c ∉ p.support) (bw:G.Adj b w) :
    p.length+2 ∈ G.cycleLengths ∧ p.length+3 ∈ G.cycleLengths:=by
  refine ⟨_z159 hp wa hb bw ba,?_⟩
  simpa[Nat.add_assoc] using _z159 (hp.cons hb) ba.ne
    (show c ∉ (p.cons bw).support by simp[bc.ne.symm,hc]) bc.symm ca
omit [DecidableEq V] in
theorem _z166 {c:V} {a b:{v:V // v ≠ c}} (ab:G.Adj a.val b.val)
    (ac:G.Adj a.val c) (bc:G.Adj b.val c)
    (p:(_z170 G a b).Walk b a) (hp:p.IsPath) :
    p.length+1 ∈ G.cycleLengths ∧ p.length+2 ∈ G.cycleLengths:=by
  have ne:b ≠ a:=fun e=>ab.ne (congrArg Subtype.val e.symm)
  generalize hstart:b=x at p
  cases p with
  | nil=>exact (ne hstart).elim
  | @cons x w a' e t =>
    subst x
    have hs:=(Walk.cons_isPath_iff _ _).mp hp
    obtain ⟨q,supp,len⟩:=_z282 t hs.2
    have hq:q.IsPath:=by
      rw[Walk.isPath_def,supp,List.nodup_map_iff Subtype.val_injective]
      exact hs.1.support_nodup
    have hb:b.val ∉ q.support:=by
      rw[supp,List.mem_map]
      rintro ⟨v,h,eq⟩
      exact hs.2 ((Subtype.ext eq:v=b) ▸ h)
    have hc:c ∉ q.support:=by
      rw[supp,List.mem_map]
      rintro ⟨v,_,eq⟩
      exact v.property eq
    have first:w ≠ a ∧ (G.Adj b.val w.val ∨ G.Adj c w.val):=by
      rcases e with h|h|h
      · exact (h.1 rfl).elim
      · exact h.2.2
      · exact (h.2.1 rfl).elim
    have wa:=fun eq=>first.1 (Subtype.ext eq)
    rcases first.2 with bw|cw
    · simpa[len,Nat.add_assoc] using _z194 hq wa bc ab.symm ac.symm hb hc bw
    · simpa[len,Nat.add_assoc] using _z194 hq wa bc.symm ac.symm ab.symm hc hb cw
theorem _z17 [Fintype V] [DecidableRel G.Adj]
    {k:ℕ} (hk:5≤ k) (rooted:_z162 k)
    {a b c:V} (ab:G.Adj a b) (ac:G.Adj a c) (bc:G.Adj b c)
    (unique:∀ v,G.Adj v b → G.Adj v c → v=a)
    (size:4≤ Fintype.card {v:V // v ≠ c}) (two:IsTwoConn (G.induce {v | v ≠ c}))
    (r:V) (high:∀ v ≠ r,k≤ G.degree v) :
    ∃ start,Run G.cycleLengths start 1 k:=by
  classical
  let A:{v:V // v ≠ c} := ⟨a,ac.ne⟩
  let B:{v:V // v ≠ c} := ⟨b,bc.ne⟩
  let H:=_z170 G A B
  have ne:B ≠ A:=fun e=>ab.ne (congrArg Subtype.val e.symm)
  have sub:G.induce {v | v ≠ c}≤ _z295 H B A:=by
    intro u v e
    by_cases ub:u=B
    · by_cases va:v=A
      · exact Or.inr ⟨ne,Or.inl ⟨ub,va⟩⟩
      · exact Or.inl (Or.inr (Or.inl ⟨ub,fun h=>e.ne (ub.trans h.symm),va,Or.inl (ub ▸ e)⟩))
    · by_cases vb:v=B
      · by_cases ua:u=A
        · exact Or.inr ⟨ne,Or.inr ⟨ua,vb⟩⟩
        · exact Or.inl (Or.inr (Or.inr ⟨vb,ub,ua,Or.inl (vb ▸ e.symm)⟩))
      · exact Or.inl (Or.inl ⟨ub,vb,e⟩)
  have deg (u:{v:V // v ≠ c}) (ub:u ≠ B) (ua:u ≠ A) (ur:u.val ≠ r) :
      k≤ H.degree u:=(high _ ur).trans (_z187 A B u ua ub
        (fun h₁ h₂=>ua (Subtype.ext (unique u.val h₁ h₂))))
  obtain ⟨s,d,step,run⟩:=rooted H B A ne size (two.1.mono sub)
    (fun v=>(two.2 v).mono (fun _ _ e=>sub e)) (by
      intro u v ub ua vb va uv
      by_cases h:u.val=r
      · exact Or.inr (deg v vb va fun e=>uv (Subtype.ext (h.trans e.symm)))
      · exact Or.inl (deg u ub ua h))
  have both (i:ℕ) (hi:i<k-1) :
      s+d*i+1 ∈ G.cycleLengths ∧ s+d*i+2 ∈ G.cycleLengths:=by
    obtain ⟨p,hp,hl,_⟩:=run i hi
    simpa only [hl] using _z166 (a:=A) (b:=B) ab ac bc p hp
  refine ⟨s+1,fun i hi=>?_⟩
  rcases step with rfl|rfl
  · by_cases h:i<k-1
    · convert (both i h).1 using 1; omega
    · convert (both (i-1) (by omega)).2 using 1; omega
  · by_cases h:i%2=0
    · convert (both (i/2) (by omega)).1 using 1; omega
    · convert (both (i/2) (by omega)).2 using 1; omega
end DeanReduction
namespace DeanWeak
open SimpleGraph DeanSeparations DeanBlocks
theorem _z261 {A B:Type} {H:SimpleGraph A} {D:SimpleGraph B}
    (f:A → B) (step:∀ {u v},H.Adj u v → D.Reachable (f u) (f v))
    {u v:A} (h:H.Reachable u v):D.Reachable (f u) (f v):=by
  obtain ⟨p⟩:=h
  induction p with
  | nil=>exact Reachable.refl _
  | cons e _ ih=>exact (step e).trans ih
theorem _z3 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {k:ℕ} {z c:V} (hz:_z297 G k z)
    (cz:c ≠ z) (nc:¬ G.Adj z c):IsTwoConn (G.induce {v | v ≠ c}):=by
  classical
  have conn:=(_z122 G hz).2 c
  obtain ⟨x,y,xy,neigh,three,_⟩:=hz
  let H:=_z296 G z x y
  let C:_z293 z := ⟨c,cz⟩
  let X:_z293 C := ⟨x,fun h=>nc ((neigh _).mpr (Or.inl (congrArg Subtype.val h.symm)))⟩
  let Y:_z293 C := ⟨y,fun h=>nc ((neigh _).mpr (Or.inr (congrArg Subtype.val h.symm)))⟩
  let H':=H.induce {v | v ≠ C}
  have htwo:IsTwoConn H':=three.2.2 C
  let Z:_z293 c := ⟨z,Ne.symm cz⟩
  refine ⟨conn,fun w=>?_⟩
  let D:=(G.induce {v | v ≠ c}).induce {v | v ≠ w}
  let f (v:_z293 C):_z293 c := ⟨v.val.val,fun eq=>v.property (Subtype.ext eq)⟩
  have fx:G.Adj z (f X).val:=(neigh _).mpr (Or.inl rfl)
  have fy:G.Adj z (f Y).val:=(neigh _).mpr (Or.inr rfl)
  have range (t:_z293 c) (tz:t ≠ Z):∃ v,f v=t :=
    ⟨⟨⟨t.val,fun e=>tz (Subtype.ext e)⟩,fun e=>t.property (congrArg Subtype.val e)⟩,Subtype.ext rfl⟩
  by_cases wz:w=Z
  · subst w
    let F (v:_z293 C):_z293 Z := ⟨f v,fun e=>v.val.property (congrArg Subtype.val e)⟩
    have base (r:_z293 C) (root:r=X ∨ r=Y) {u v:_z293 C}
        (ur:u ≠ r) (vr:v ≠ r):D.Reachable (F u) (F v):=by
      let hom:H'.induce {s | s ≠ r} →g D := ⟨fun t=>F t.val,by
        intro i j e
        rcases e with orig|⟨_,⟨ix,jy⟩|⟨iy,jx⟩⟩
        · exact orig
        · rcases root with rfl|rfl
          · exact (i.property (Subtype.ext ix)).elim
          · exact (j.property (Subtype.ext jy)).elim
        · rcases root with rfl|rfl
          · exact (j.property (Subtype.ext jx)).elim
          · exact (i.property (Subtype.ext iy)).elim⟩
      exact ((htwo.2 r) ⟨u,ur⟩ ⟨v,vr⟩).map hom
    have size:4≤ Fintype.card (_z293 z):=by
      convert three.1 using 1
      exact congrArg (@Fintype.card (_z293 z)) (Subsingleton.elim _ _)
    have sz:3≤ Fintype.card (_z293 C):=by
      change 3≤ Fintype.card {v:_z293 z // ¬ v=C}
      rw[Fintype.card_subtype_compl,Fintype.card_subtype_eq]
      omega
    obtain ⟨p,_,hp⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:={X,Y}) (t:=Finset.univ)
      (by have:=Finset.card_le_two (a:=X) (b:=Y); rw[Finset.card_univ]; omega)
    simp only[Finset.mem_insert,Finset.mem_singleton,not_or]at hp
    have path (v:_z293 Z):D.Reachable v (F p):=by
      obtain ⟨u,e⟩:=range v.val v.property
      have eq:F u=v:=Subtype.ext e
      rw[← eq]
      by_cases ex:u=X
      · exact base Y (Or.inr rfl) (fun ey=>xy (congrArg Subtype.val (ex.symm.trans ey))) hp.2
      · exact base X (Or.inl rfl) ex hp.1
    exact @Connected.mk _ D (fun u v=>(path u).trans (path v).symm) ⟨F p⟩
  · obtain ⟨W,hW⟩:=range w wz
    let mid:_z293 w := ⟨Z,Ne.symm wz⟩
    let F (v:_z293 W):_z293 w := ⟨f v.val,fun eq=>v.property
      (Subtype.ext (Subtype.ext (congrArg (fun t:_z293 c=>t.val) (eq.trans hW.symm))))⟩
    have step {i j:_z293 W} (e:(H'.induce {v | v ≠ W}).Adj i j) :
        D.Reachable (F i) (F j):=by
      rcases e with orig|⟨_,⟨ix,jy⟩|⟨iy,jx⟩⟩
      · exact (show D.Adj (F i) (F j) from orig).reachable
      · have ei:D.Adj mid (F i):=(neigh _).mpr (Or.inl (congrArg Subtype.val ix))
        have ej:D.Adj mid (F j):=(neigh _).mpr (Or.inr (congrArg Subtype.val jy))
        exact ei.symm.reachable.trans ej.reachable
      · have ei:D.Adj mid (F i):=(neigh _).mpr (Or.inr (congrArg Subtype.val iy))
        have ej:D.Adj mid (F j):=(neigh _).mpr (Or.inl (congrArg Subtype.val jx))
        exact ei.symm.reachable.trans ej.reachable
    have pick:∃ t,D.Adj mid (F t):=by
      by_cases h:X=W
      · exact ⟨⟨Y,fun he=>xy (congrArg Subtype.val (h.trans he.symm))⟩,fy⟩
      · exact ⟨⟨X,h⟩,fx⟩
    obtain ⟨t,et⟩:=pick
    have reach (v:_z293 w):D.Reachable mid v:=by
      by_cases vz:v.val=Z
      · exact (show v=mid from Subtype.ext vz) ▸ Reachable.refl _
      obtain ⟨u,e⟩:=range v.val vz
      let U:_z293 W := ⟨u,fun eq=>v.property (e.symm.trans ((congrArg f eq).trans hW))⟩
      have eq:F U=v:=Subtype.ext e
      exact eq ▸ et.reachable.trans (_z261 F step ((htwo.2 W) t U))
    exact @Connected.mk _ D (fun u v=>(reach u).symm.trans (reach v)) ⟨mid⟩
end DeanWeak
namespace DeanSeparations
open SimpleGraph DeanProgressions DeanBlocks
theorem _z239 {V:Type} {G:SimpleGraph V} {x y:V} (h:G.Adj x y) (T:Set V) :
    1 ∈ _z294 G x y T:=by
  refine ⟨.cons h .nil,Walk.IsPath.cons Walk.IsPath.nil (by simpa using h.ne),rfl,?_⟩
  intro w hw
  simp at hw
  tauto
theorem _z251 {V:Type} {G:SimpleGraph V} {x y z:V}
    (hx:G.Adj x z) (hy:G.Adj z y) (hne:x ≠ y) :
    2 ∈ _z294 G x y {z}:=by
  refine ⟨.cons hx (.cons hy .nil),?_,rfl,?_⟩
  · apply Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simpa using hy.ne))
    simp[hx.ne,hne]
  · intro w hw
    simp at hw ⊢
    tauto
theorem _z178 {k:ℕ} (hk:3≤ k) (hpaths:_z162 k)
    {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (r:V) (htwo:IsTwoConn G) (hd:∀ v ≠ r,k≤ G.degree v)
    (x y:{v:V // v ≠ r}) (hadj:G.Adj x.val y.val)
    (hn:∀ v,G.Adj r v ↔ v=x.val ∨ v=y.val)
    (hsize:4≤ Fintype.card {v:V // v ≠ r}):∃ m ∈ G.cycleLengths,k ∣ m:=by
  classical
  have card_eq {A:Type} (i j:Fintype A):@Fintype.card A i = @Fintype.card A j :=
    congrArg (@Fintype.card A) (Subsingleton.elim i j)
  let W:Set V:={v | v ≠ r}
  have bound:_z286 G W x y:=by
    intro a v h hv
    have eq:v=r:=by simpa[W] using hv
    obtain ha | ha:=(hn _).mp (eq ▸ h.symm)
    · exact Or.inl (Subtype.ext ha)
    · exact Or.inr (Subtype.ext ha)
  obtain ⟨a,d,step,run⟩:=_z226 hpaths G htwo.1 htwo.2 r hd
    (W:=W) (by convert hsize using 1; exact card_eq _ _) x y (fun e=>hadj.ne (congrArg Subtype.val e)) bound
  let X:=_z294 G x.val y.val (W \ {x.val,y.val})
  let Y:=_z294 G x.val y.val {r}
  let Z:=insert 2 G.cycleLengths
  have join:∀ m ∈ X,∀ n ∈ Y,m+n ∈ Z:=by
    have dis:Disjoint (W \ {x.val,y.val}) ({r} : Set V) :=
      Set.disjoint_left.mpr (fun v hv hw=>hv.1 (Set.mem_singleton_iff.mp hw))
    exact fun _ hm _ hn'=>_z248 hadj.ne dis hm hn'
  have pair:Run Y 1 1 2:=by
    intro i hi
    interval_cases i
    · exact _z239 hadj _
    · exact _z251 ((hn _).mpr (Or.inl rfl)).symm ((hn _).mpr (Or.inr rfl)) hadj.ne
  have eq:k-1=(k-2)+1:=by omega
  rw[eq]at run
  have growth:Run Z (a+1) 1 k:=by
    rcases step with rfl | rfl
    · exact fun i hi=>_z222 run pair join i (by omega)
    · exact fun i hi=>_z188 run pair join i (by omega)
  obtain ⟨m,hm,hdiv⟩:=_z55 (by omega) growth
  rcases hm with h2 | hm
  · have:=Nat.le_of_dvd (by decide:0 < 2) (show k ∣ 2 from h2 ▸ hdiv)
    omega
  · exact ⟨_,hm,hdiv⟩
end DeanSeparations
namespace DeanReduction
open SimpleGraph DeanPolygons DeanSeparations DeanWeak DeanProgressions
theorem _z44 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {k:ℕ} (hk:5≤ k)
    (rooted:_z162 k) (weak:_z300 G k) (size:5≤ Fintype.card V)
    {a b c:V} (ab:G.Adj a b) (ac:G.Adj a c) (bc:G.Adj b c)
    (unique:∀ v,G.Adj v b → G.Adj v c → v=a) :
    ∃ m ∈ G.cycleLengths,k ∣ m:=by
  classical
  have sz (v:V):4≤ Fintype.card {w:V // w ≠ v}:=by
    rw[Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    omega
  obtain ⟨r,high⟩:=_z216 G weak
  have useC (hc:DeanBlocks.IsTwoConn (G.induce {v | v ≠ c})):∃ m ∈ G.cycleLengths,k ∣ m:=by
    obtain ⟨s,R⟩:=_z17 hk rooted ab ac bc unique (sz c) hc r high
    exact _z55 (by omega:0 < k) R
  rcases weak with ⟨three,_⟩|⟨z,hz⟩
  · exact useC (three.2.2 c)
  have two:=_z122 G hz
  have highZ:=(_z201 G hz).2
  obtain ⟨x,y,xy,neigh,three,minD⟩:=hz
  have hz' : _z297 G k z := ⟨x,y,xy,neigh,three,minD⟩
  by_cases adj:G.Adj x.val y.val
  · exact _z178 (by omega) rooted G z two highZ x y adj neigh (sz z)
  have independent {u v:V} (zu:G.Adj z u) (zv:G.Adj z v):¬ G.Adj u v:=by
    intro e
    rcases (neigh _).mp zu with h|h <;> rcases (neigh _).mp zv with h'|h'
    · exact e.ne (h.trans h'.symm)
    · exact adj (h ▸ h' ▸ e)
    · exact adj (h ▸ h' ▸ e.symm)
    · exact e.ne (h.trans h'.symm)
  by_cases zc:G.Adj z c
  · have zb:¬ G.Adj z b:=fun h=>independent h zc bc
    have bz:b ≠ z:=fun eq=>independent (eq ▸ ab.symm) (eq ▸ bc) ac
    have del:=_z3 G hz' bz zb
    obtain ⟨s,R⟩:=_z17 hk rooted ac ab bc.symm
      (fun v h₁ h₂=>unique v h₂ h₁) (sz b) del r high
    exact _z55 (by omega) R
  · have cz:c ≠ z:=fun eq=>independent (eq ▸ ac.symm) (eq ▸ bc.symm) ab
    exact useC (_z3 G hz' cz zc)
end DeanReduction
namespace DeanRootCores
open SimpleGraph DeanPolygons Finset
variable {V:Type} [DecidableEq V] {G:SimpleGraph V}
omit [DecidableEq V] in
private theorem _z301 {a b:V} {U:Set V} (e:G.Adj a b) (ha:a ∈ U) (hb:b ∈ U) :
    _z303 G U a b 1:=by
  refine ⟨e.toWalk,by simp[e.ne],rfl,?_⟩
  intro w hw
  have h:w=a ∨ w=b:=by simpa[Adj.toWalk] using hw
  exact h.elim (fun e=>e ▸ ha) (fun e=>e ▸ hb)
omit [DecidableEq V] in
private theorem prepend {a b c:V} {U W:Set V} {n:ℕ} (e:G.Adj a b)
    (p:_z303 G U b c n) (fresh:a ∉ U) (ha:a ∈ W) (sub:U ⊆ W) :
    _z303 G W a c (n+1):=by
  obtain ⟨p,hp,hl,hs⟩:=p
  refine ⟨.cons e p,hp.cons (fun h=>fresh (hs _ h)),by simp[hl],?_⟩
  intro w hw
  exact (List.mem_cons.mp hw).elim (fun h=>h ▸ ha) (fun h=>sub (hs _ h))
private theorem _z229 {a b:V} {T:Finset V} {j:ℕ}
    (hab:a ≠ b) (ha:a ∉ T) (hb:b ∉ T) (cl:G.IsClique (T:Set V))
    (ea:∀ u ∈ T,G.Adj a u) (eb:∀ u ∈ T,G.Adj u b)
    (bound:j≤ T.card) (direct:j=0 → G.Adj a b) :
    _z303 G (↑(insert a (insert b T)):Set V) a b (j+1):=by
  induction j generalizing a T with
  | zero=>exact _z301 (direct rfl) (by simp) (by simp)
  | succ j ih =>
    obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < T.card)
    have tail:=ih (a:=u) (T:=T.erase u) (fun h=>hb (h ▸ hu)) (notMem_erase _ _)
      (fun h=>hb (mem_erase.mp h).2)
      (fun _ hi _ hj h=>cl (mem_erase.mp hi).2 (mem_erase.mp hj).2 h)
      (fun v hv=>cl hu (mem_erase.mp hv).2 (Ne.symm (mem_erase.mp hv).1))
      (fun v hv=>eb v (mem_erase.mp hv).2) (by rw[card_erase_of_mem hu]; omega)
      (fun _=>eb u hu)
    apply prepend (ea u hu) tail
    · simp[show a ≠ u from fun h=>ha (h ▸ hu),hab,ha]
    · simp
    · intro v hv
      simp only[coe_insert,Set.mem_insert_iff,mem_coe]at hv ⊢
      exact Or.inr (hv.elim (fun h=>Or.inr (h ▸ hu))
        (fun h=>h.imp_right (fun w=>(mem_erase.mp w).2)))
structure CliqueCore (G:SimpleGraph V) (x:V) (T:Finset V):Prop where
  fresh:x ∉ T
  clique:G.IsClique (T:Set V)
  edges:∀ u ∈ T,G.Adj x u
theorem CliqueCore.paths {x t:V} {T:Finset V} (c:CliqueCore G x T) (ht:t ∈ T)
    {i:ℕ} (hi:i < T.card):_z303 G (↑(insert x T):Set V) x t (i+1):=by
  have p:=_z229 (T:=T.erase t) (fun h=>c.fresh (h ▸ ht))
    (a:=x) (b:=t) (fun h=>c.fresh (mem_erase.mp h).2) (notMem_erase _ _)
    (fun _ hu _ hv h=>c.clique (mem_erase.mp hu).2 (mem_erase.mp hv).2 h)
    (fun u hu=>c.edges u (mem_erase.mp hu).2)
    (fun u hu=>c.clique (mem_erase.mp hu).2 ht (mem_erase.mp hu).1)
    (j:=i) (by rw[card_erase_of_mem ht]; omega) (fun _=>c.edges t ht)
  simpa[insert_erase ht] using p
end DeanRootCores
namespace DeanReduction
open SimpleGraph DeanShortest DeanPolygons DeanProgressions DeanBlocks DeanSeparations DeanRootCores Finset
variable {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V} [DecidableRel G.Adj]
theorem _z76 {x:V} (p:G.Walk x x) (hp:p.IsCycle)
    {k loss:ℕ} (hk:7≤ k) (hl:loss≤ 2)
    (rooted:_z162 (k-loss)) (r:V) (high:∀ v ≠ r,k≤ G.degree v)
    (md:∀ v,loss+1≤ G.degree v) (two:IsTwoConn G)
    (lossBound:∀ a:{v:V // v ∉ p.support},
      G.degree a.val≤ (G.induce {v | v ∉ p.support}).degree a + loss)
    (clique:G.IsClique (p.support.toFinset:Set V))
    (size:loss+3≤ p.support.toFinset.card) (outside:∃ w,w ∉ p.support) :
    ∃ start,Run G.cycleLengths start 1 k:=by
  classical
  let U:=univ.filter (fun v=>v ∉ p.support)
  have memU (v:V):v ∈ U ↔ v ∉ p.support:=by simp[U]
  obtain ⟨w,hw⟩:=outside
  let M:Set V:=_z302 G U w
  obtain ⟨A,ib,di,s,d,ds,F⟩:=_z65 G p hp hl lossBound hk rooted
    r high md two memU w ((memU _).mpr hw)
  let a:=p.getVert (A false)
  let b:=p.getVert (A true)
  let C:=p.support.toFinset
  have ha:a ∈ C:=List.mem_toFinset.mpr (p.getVert_mem_support _)
  have hb:b ∈ C:=List.mem_toFinset.mpr (p.getVert_mem_support _)
  have ne:a ≠ b:=fun h=>di false ((_z161 hp).inj _ (ib _) _ (ib _) h)
  have cl:CliqueCore G a (C.erase a) := ⟨notMem_erase _ _,
    fun _ hi _ hj neq=>clique (mem_erase.mp hi).2 (mem_erase.mp hj).2 neq,
    fun _ hi=>clique ha (mem_erase.mp hi).2 (Ne.symm (mem_erase.mp hi).1)⟩
  have outer:Run (_z294 G a b M) (s+2) d ((k-loss-2)+1):=by
    intro i hi
    obtain ⟨t,ht,le,supp⟩:=F false i (by omega)
    exact ⟨t,ht,le.trans (by omega),fun v hv=>supp v hv⟩
  have inner:Run (_z294 G a b (C:Set V)) 1 1 (loss+2):=by
    intro i hi
    have bound:i < (C.erase a).card:=by rw[card_erase_of_mem ha]; change loss+3≤ C.card at size; omega
    obtain ⟨t,ht,le,supp⟩:=cl.paths (mem_erase.mpr ⟨ne.symm,hb⟩) bound
    rw[insert_erase ha]at supp
    exact ⟨t,ht,le.trans (by omega),fun v hv=>Or.inr (Or.inr (supp v hv))⟩
  have dis:Disjoint M (C:Set V) :=
    Set.disjoint_left.mpr (fun _ h h'=>(memU _).mp (_z221 h) (List.mem_toFinset.mp h'))
  have add:=fun (m:ℕ) (hm:m ∈ _z294 G a b M) (n:ℕ)
    (hn:n ∈ _z294 G a b (C:Set V))=>_z248 ne dis hm hn
  have extract {s:ℕ} (q:Run (insert 2 G.cycleLengths) s 1 k) (large:3≤ s) :
      Run G.cycleLengths s 1 k:=by
    intro i hi
    exact (q i hi).resolve_left (by change s+1*i ≠ 2; omega)
  rcases ds with rfl|rfl
  · refine ⟨s+2+1,extract (fun i hi=>?_) (by omega)⟩
    exact _z222 (t:=loss+1) outer inner add i (by omega)
  · refine ⟨s+2+1,extract (fun i hi=>?_) (by omega)⟩
    exact _z188 outer inner add i (by omega)
end DeanReduction
namespace DeanSeparations
open SimpleGraph DeanBlocks Finset
def _z168 (k:ℕ):Prop :=
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ r,(G.induce {v | v ≠ r}).Connected) →
    ∀ r:V,(∀ v ≠ r,k≤ G.degree v) →
    ∀ {S T:Set V} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)],
    4≤ Fintype.card S → 4≤ Fintype.card T →
    ∀ (x y:V),x ≠ y → ∀ (hxS:x ∈ S) (hyS:y ∈ S) (hxT:x ∈ T) (hyT:y ∈ T),
    _z286 G S ⟨x,hxS⟩ ⟨y,hyS⟩ → _z286 G T ⟨x,hxT⟩ ⟨y,hyT⟩ →
    (∀ v ∈ S,v ∈ T → v=x ∨ v=y) → ∃ m ∈ G.cycleLengths,k ∣ m
theorem _z202 {k:ℕ} (hk:3≤ k) (cut:_z168 k)
    {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (r:V) (htwo:IsTwoConn G)
    (hd:∀ v ≠ r,k≤ G.degree v) (x y:V) (hxy:x ≠ y)
    (u v:V) (hu:u ∈ (univ \ {x,y} : Finset V)) (hv:v ∈ (univ \ {x,y} : Finset V))
    (hdj:Disjoint (_z302 G (univ \ {x,y}) u) (_z302 G (univ \ {x,y}) v)) :
    (∃ m ∈ G.cycleLengths,k ∣ m) ∨
      ((u=r ∨ v=r) ∧ r ≠ x ∧ r ≠ y ∧ G.neighborFinset r ⊆ {x,y}):=by
  classical
  have card_eq {A:Type} (i j:Fintype A):@Fintype.card A i = @Fintype.card A j :=
    congrArg (@Fintype.card A) (Subsingleton.elim i j)
  let R:Finset V:={x,y}
  let U:=univ \ R
  let C (u:V):=_z302 G U u
  let W (u:V):=C u ∪ R
  have hUr:univ \ U ⊆ R:=by simp[U]
  have hmem (a:V):x ∈ W a ∧ y ∈ W a:=by simp[W,R]
  have boundary (a:V):_z286 G (W a:Set V) ⟨x,(hmem a).1⟩ ⟨y,(hmem a).2⟩:=by
    intro b t hab hout
    have hb:b.val ∈ C a ∨ b.val ∈ R:=mem_union.mp b.property
    rcases hb with hin | hr
    · have ht:t ∉ C a:=fun h=>hout (mem_union_left _ h)
      have htr:t ∉ R:=fun h=>hout (mem_union_right _ h)
      exact (_z148 hin (mem_sdiff.mpr ⟨mem_univ _,htr⟩) ht hab).elim
    · rcases mem_insert.mp hr with hx | hy
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inr (Subtype.ext (mem_singleton.mp hy))
  have small {a:V} (ha:a ∈ U) (hsmall:¬ 4≤ Fintype.card (W a:Set V)) :
      a=r ∧ r ≠ x ∧ r ≠ y ∧ G.neighborFinset r ⊆ R:=by
    have deg (v:V) (h:v ∈ C a):G.degree v≤ 2:=by
      have hlt:=(G.induce (W a:Set V)).degree_lt_card_verts
        ⟨v,mem_union_left R h⟩
      rw[_z35 h hUr]at hlt
      omega
    have eqr (v:V) (h:v ∈ C a):v=r:=by
      by_contra hne
      have:=hd v hne
      have:=deg v h
      omega
    have ha' : a ∈ C a:=_z186 ha
    have ar:=eqr a ha'
    have hnot:=(mem_sdiff.mp ha).2
    have hx:a ≠ x:=fun h=>hnot (by simp[R,h])
    have hy:a ≠ y:=fun h=>hnot (by simp[R,h])
    refine ⟨ar,ar ▸ hx,ar ▸ hy,?_⟩
    intro w hw
    by_contra hwr
    have hadj:=(mem_neighborFinset ..).mp hw
    have hwu:w ∈ U:=mem_sdiff.mpr ⟨mem_univ _,hwr⟩
    by_cases hwc:w ∈ C a
    · exact hadj.ne (eqr w hwc).symm
    · exact _z148 ha' hwu hwc (ar ▸ hadj)
  by_cases su:4≤ Fintype.card (W u:Set V)
  · by_cases sv:4≤ Fintype.card (W v:Set V)
    · left
      apply cut G htwo.1 htwo.2 r hd (S:=(W u:Set V)) (T:=(W v:Set V))
        (by convert su using 1; exact card_eq _ _) (by convert sv using 1; exact card_eq _ _) x y hxy
        (hmem u).1 (hmem u).2 (hmem v).1 (hmem v).2 (boundary u) (boundary v)
      intro w hwu hwv
      by_cases hw:w ∈ R
      · simpa[R] using hw
      · exact (Finset.disjoint_left.mp hdj ((mem_union.mp hwu).resolve_right hw)
          ((mem_union.mp hwv).resolve_right hw)).elim
    · exact Or.inr ⟨Or.inr (small hv sv).1,(small hv sv).2⟩
  · exact Or.inr ⟨Or.inl (small hu su).1,(small hu su).2⟩
theorem _z103 {k:ℕ} (hk:3≤ k) (cut:_z168 k)
    {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (r:V) (htwo:IsTwoConn G)
    (hd:∀ v ≠ r,k≤ G.degree v) (x y:V) (hxy:x ≠ y)
    (hcut:¬ (G.induce ((univ \ {x,y} : Finset V):Set V)).Connected)
    (hsize:3≤ Fintype.card V) :
    (∃ m ∈ G.cycleLengths,k ∣ m) ∨
      (r ≠ x ∧ r ≠ y ∧ G.neighborFinset r ⊆ {x,y}):=by
  classical
  let R:Finset V:={x,y}
  let U:=univ \ R
  have hrs:R.card=2:=card_pair hxy
  have hU:U.Nonempty:=by
    apply card_pos.mp
    have h:=card_sdiff_add_card_eq_card (subset_univ R)
    rw[card_univ]at h
    change 0 < (univ \ R).card
    omega
  obtain ⟨u,hu,v,hv,hdj⟩:=_z0 hU hcut
  exact (_z202 hk cut G r htwo hd x y hxy u v hu hv hdj).imp_right And.right
theorem _z120 {k:ℕ} (hk:3≤ k) (cut:_z168 k)
    {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (r:V) (htwo:IsTwoConn G) (hd:∀ v ≠ r,k≤ G.degree v)
    (hno:¬ ∃ m ∈ G.cycleLengths,k ∣ m) (x y:V) (hxy:x ≠ y)
    (u v:((univ \ {x,y} : Finset V):Set V)) (hu:u.val ≠ r) (hv:v.val ≠ r) :
    (G.induce ((univ \ {x,y} : Finset V):Set V)).Reachable u v:=by
  classical
  by_contra hr
  let U:Finset V:=univ \ {x,y}
  have hdj:Disjoint (_z302 G U u.val) (_z302 G U v.val):=by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨hwU,p,hp⟩:=_z195.mp hw
    obtain ⟨_,q,hq⟩:=_z195.mp hw'
    have pu:=(_z116 (U:=(U:Set V)) u.property hwU).mpr ⟨p,hp⟩
    have qv:=(_z116 (U:=(U:Set V)) v.property hwU).mpr ⟨q,hq⟩
    exact hr (pu.trans qv.symm)
  rcases _z202 hk cut G r htwo hd x y hxy u.val v.val u.property v.property hdj
    with h | ⟨eq,_⟩
  · exact hno h
  · exact eq.elim hu hv
end DeanSeparations
namespace DeanSeparations
open SimpleGraph DeanWeak DeanBlocks Finset
def _z177 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    (x:V) (y:_z293 x) :
    ((G.induce {v | v ≠ x}).induce {v | v ≠ y}) ≃g
      G.induce ((univ \ {x,y.val} : Finset V):Set V):=by
  classical
  exact {
    toFun:=fun v=>⟨v.val.val,by
      simp only[mem_coe,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or]
      exact ⟨v.val.property,fun h=>v.property (Subtype.ext h)⟩⟩
    invFun:=fun v=>by
      have h:v.val ≠ x ∧ v.val ≠ y.val:=by simpa using v.property
      exact ⟨⟨v.val,h.1⟩,fun e=>h.2 (congrArg Subtype.val e)⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl
    map_rel_iff':=Iff.rfl }
theorem _z205 {k:ℕ} (hk:3≤ k) (cut:_z168 k)
    {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (r:V) (htwo:IsTwoConn G)
    (hd:∀ v ≠ r,k≤ G.degree v) (hr:3≤ G.degree r) :
    (_z198 G ∧ ∃ s,∀ v ≠ s,k≤ G.degree v) ∨ ∃ m ∈ G.cycleLengths,k ∣ m:=by
  classical
  by_cases ans:∃ m ∈ G.cycleLengths,k ∣ m
  · exact Or.inr ans
  left
  have hsize:=G.degree_lt_card_verts r
  refine ⟨⟨by omega,htwo.1,?_⟩,⟨r,hd⟩⟩
  intro x
  refine ⟨htwo.2 x,?_⟩
  intro y
  apply (_z177 G x y).connected_iff.mpr
  by_contra hcut
  obtain h | ⟨_,_,hsub⟩:=_z103 hk cut G r htwo hd x y.val
    (Ne.symm y.property) hcut (by omega)
  · exact ans h
  · have hle:=card_le_card hsub
    rw[card_neighborFinset_eq_degree,card_pair (Ne.symm y.property)]at hle
    omega
end DeanSeparations
namespace DeanProgressions
open SimpleGraph
theorem _z193 {a k:ℕ} (hk:0 < k) :
    (∃ i < k-1,k ∣ a+i) ∨ k ∣ a+(k-1):=by
  by_cases h:∃ i < k-1,k ∣ a+i
  · exact Or.inl h
  · right
    have exists_i:∃ i < k,k ∣ a+i:=by
      obtain ⟨m,⟨i,hi,rfl⟩,hm⟩:=_z55
        (S:={m | ∃ i < k,a+i=m}) hk (a:=a)
        (fun i hi=>⟨i,hi,by simp⟩)
      exact ⟨i,hi,hm⟩
    obtain ⟨i,hi,hdiv⟩:=exists_i
    by_cases hi' : i < k-1
    · exact (h ⟨i,hi',hdiv⟩).elim
    · rwa[show k-1=i by omega]
theorem _z240 {V:Type*} {G:SimpleGraph V} {x y:V} {S T:Set V}
    {q:ℕ} (hq:2≤ q) (hne:x ≠ y) (hd:Disjoint S T)
    (hs:_z269 (_z294 G x y S) (2*q-1))
    {p t:ℕ} (hp:p ∈ _z294 G x y T) (ht:t ∈ _z294 G x y T)
    (hpar:p % 2 ≠ t % 2):∃ m ∈ G.cycleLengths,2*q ∣ m:=by
  obtain ⟨a,d,hstep,run⟩:=hs
  let L:=insert 2 G.cycleLengths
  have shift {b} (hb:b ∈ _z294 G x y T):Run L (a+b) d (2*q-1):=by
    intro i hi
    rw[show a+b+d*i=(a+d*i)+b by omega]
    exact _z248 hne hd (run i hi) hb
  suffices ans:∃ m ∈ L,2*q ∣ m by
    obtain ⟨m,hm,hdiv⟩:=ans
    rcases hm with h2 | hcyc
    · have h:=Nat.le_of_dvd (by decide:0 < 2) (show 2*q ∣ 2 from h2 ▸ hdiv)
      omega
    · exact ⟨_,hcyc,hdiv⟩
  rcases hstep with rfl | rfl
  · rcases _z193 (a:=a+p) (by omega:0 < 2*q) with ⟨i,hi,hm⟩ | hlast
    · exact ⟨_,by simpa using shift hp i hi,hm⟩
    rcases _z193 (a:=a+t) (by omega:0 < 2*q) with ⟨i,hi,hm⟩ | hlast'
    · exact ⟨_,by simpa using shift ht i hi,hm⟩
    have h1:=dvd_trans (dvd_mul_right 2 q) hlast
    have h2:=dvd_trans (dvd_mul_right 2 q) hlast'
    omega
  · by_cases he:Even (a+p)
    · exact _z41 (by omega) he (fun i hi=>shift hp i (by omega))
    · have he' : Even (a+t):=by rw[Nat.even_iff]at *; omega
      exact _z41 (by omega) he' (fun i hi=>shift ht i (by omega))
end DeanProgressions
namespace DeanExceptions
open SimpleGraph
theorem cycleLengths_copy {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
    (f:Copy G H):G.cycleLengths ⊆ H.cycleLengths:=by
  rintro m ⟨v,w,hw,rfl⟩
  exact ⟨f v,w.map f.toHom,hw.map f.injective,by simp⟩
def side {k:ℕ} (i:Fin (2*k)):Fin k ⊕ Fin k :=
  let j:Fin k := ⟨i.val / 2,by omega⟩
  if i.val % 2=0 then Sum.inl j else Sum.inr j
end DeanExceptions
namespace DeanSeparations
open SimpleGraph DeanProgressions
def _z96 (q:ℕ):Prop :=
  ∀ {W:Type} [Fintype W] [DecidableEq W] (B:SimpleGraph W) [DecidableRel B.Adj],
    B.Coloring Bool → 4≤ Fintype.card W → ∀ x y:W,
    (∀ w ≠ x,w ≠ y → 2*q≤ B.degree w) → _z269 B.cycleLengths q
def _z157:Prop :=
  ∀ {W:Type} [Fintype W] (B:SimpleGraph W) (x y:W),x ≠ y →
    4≤ Fintype.card W → (_z295 B x y).Connected →
    (∀ r,((_z295 B x y).induce {v | v ≠ r}).Connected) →
    Nonempty (B.Coloring Bool) ∨ ∃ p ∈ _z294 B x y Set.univ,
      ∃ t ∈ _z294 B x y Set.univ,p % 2 ≠ t % 2
theorem _z232 {V:Type} {G:SimpleGraph V} {S:Set V} (x y:S) :
    _z294 (G.induce S) x y Set.univ ⊆ _z294 G x.val y.val (S \ {x.val,y.val}):=by
  rintro m ⟨p,hp,rfl,_⟩
  let f:G.induce S ↪g G:=Embedding.induce S
  have h:p.length ∈ _z294 G (f x) (f y) (S \ {x.val,y.val}):=by
    refine ⟨p.map f.toHom,hp.map f.injective,by simp,?_⟩
    intro v hv
    rw[Walk.support_map,List.mem_map]at hv
    obtain ⟨w,_,rfl⟩:=hv
    change w.val=x.val ∨ w.val=y.val ∨ w.val ∈ S \ {x.val,y.val}
    by_cases hx:w.val=x.val <;> by_cases hy:w.val=y.val <;> simp[hx,hy,w.property]
  exact h
theorem _z134 {q:ℕ} (hq:2≤ q) (paths:_z162 (2*q))
    (cycles:_z96 q) (parity:_z157):_z168 (2*q):=by
  intro V _ _ G _ hc hdel r hd S T _ _ hs ht x y hxy hxS hyS hxT hyT bs bt sep
  let core (W:Set V):=W \ {x,y}
  have dis:Disjoint (core S) (core T) :=
    Set.disjoint_left.mpr (fun v hv hw=>hv.2 (sep v hv.1 hw.1))
  have side {W U:Set V} [DecidablePred (· ∈ W)] (hx:x ∈ W) (hy:y ∈ W)
      (hsz:4≤ Fintype.card W) (hb:_z286 G W ⟨x,hx⟩ ⟨y,hy⟩)
      (hdis:Disjoint (core U) (core W)) (hr:r ∉ core W)
      (hu:_z269 (_z294 G x y (core U)) (2*q-1)) :
      ∃ m ∈ G.cycleLengths,2*q ∣ m:=by
    let X:W := ⟨x,hx⟩
    let Y:W := ⟨y,hy⟩
    have ne:X ≠ Y:=fun eq=>hxy (congrArg Subtype.val eq)
    obtain ⟨hc',hdel'⟩:=_z258 hc hdel ne hb
    rcases parity (G.induce W) X Y ne hsz hc' hdel' with hcolor | ⟨p,hp,t,ht,hpar⟩
    · obtain ⟨c⟩:=hcolor
      have hadm:=cycles (G.induce W) c hsz X Y (by
        intro w hwx hwy
        rw[_z192 hb w hwx hwy]
        apply hd
        intro eq
        apply hr
        rw[← eq]
        exact ⟨w.property,fun h=>(h.elim (fun he=>hwx (Subtype.ext he))
          (fun he=>hwy (Subtype.ext he)))⟩)
      obtain ⟨m,hm,hdiv⟩:=_z128 c hq hadm
      exact ⟨m,DeanExceptions.cycleLengths_copy (Embedding.induce W).toCopy hm,hdiv⟩
    · exact _z240 hq hxy hdis hu (_z232 X Y hp) (_z232 X Y ht) hpar
  by_cases hr:r ∈ core S
  · exact side hxT hyT ht bt dis (Set.disjoint_left.mp dis hr)
      (_z226 paths G hc hdel r hd hs _ _ (fun eq=>hxy (congrArg Subtype.val eq)) bs)
  · exact side hxS hyS hs bs dis.symm hr
      (_z226 paths G hc hdel r hd ht _ _ (fun eq=>hxy (congrArg Subtype.val eq)) bt)
end DeanSeparations
namespace DeanWeak
open SimpleGraph DeanSeparations Finset
theorem _z27 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    (z:V) (x y:_z293 z) (hxy:x ≠ y) (hn:∀ w,G.Adj z w ↔ w=x.val ∨ w=y.val)
    (a b:_z293 z)
    (hsize:(univ \ {a,b} : Finset (_z293 z)).Nonempty)
    (reach:∀ u v:((univ \ {a.val,b.val} : Finset V):Set V),u.val ≠ z → v.val ≠ z →
      (G.induce ((univ \ {a.val,b.val} : Finset V):Set V)).Reachable u v) :
    ((_z296 G z x y).induce ((univ \ {a,b} : Finset (_z293 z)):Set (_z293 z))).Connected:=by
  classical
  let S:Finset V:=univ \ {a.val,b.val}
  let T:Finset (_z293 z):=univ \ {a,b}
  let e:(T:Set (_z293 z)) ↪ (S:Set V):={
    toFun:=fun u=>⟨u.val.val,by
      have h:u.val ≠ a ∧ u.val ≠ b:=by simpa[T] using u.property
      simpa[S] using And.intro (fun ha=>h.1 (Subtype.ext ha)) (fun hb=>h.2 (Subtype.ext hb))⟩
    inj':=fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun t:(S:Set V)=>t.val) h)) }
  have outside {v:(S:Set V)} (hv:v ∉ Set.range e):v.val=z:=by
    by_contra h
    let w:_z293 z := ⟨v.val,h⟩
    have hSv:v.val ≠ a.val ∧ v.val ≠ b.val:=by simpa[S] using v.property
    have ht:w ∈ T:=by
      simp only[T,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or]
      exact ⟨fun he=>hSv.1 (congrArg Subtype.val he),fun he=>hSv.2 (congrArg Subtype.val he)⟩
    exact hv ⟨⟨w,ht⟩,rfl⟩
  let root (u:(T:Set (_z293 z))):=u.val=x ∨ u.val=y
  obtain ⟨w,hw⟩:=hsize
  let t:(T:Set (_z293 z)):=if h:∃ u,root u then h.choose else ⟨w,hw⟩
  have ht (h:∃ u,root u):root t:=by
    simpa only [t,dif_pos h] using h.choose_spec
  apply _z10 (H:=G.induce (S:Set V)) e t
    (fun u v=>reach _ _ u.val.property v.val.property) (fun _ _ h=>Or.inl h)
  intro u v h hv
  have hav:G.Adj v.val u.val.val:=h.symm
  rw[outside hv]at hav
  have hu:root u:=((hn _).mp hav).imp Subtype.ext Subtype.ext
  have ht':=ht ⟨u,hu⟩
  change u=t ∨ (_z296 G z x y).Adj u.val t.val
  rcases hu with hu | hu <;> rcases ht' with ht | ht
  · exact Or.inl (Subtype.ext (hu.trans ht.symm))
  · exact Or.inr (Or.inr ⟨hxy,Or.inl ⟨hu,ht⟩⟩)
  · exact Or.inr (Or.inr ⟨hxy,Or.inr ⟨hu,ht⟩⟩)
  · exact Or.inl (Subtype.ext (hu.trans ht.symm))
end DeanWeak
namespace DeanReduction
open SimpleGraph DeanWeak DeanBlocks DeanSeparations Finset
lemma _z212 {W:Type*} [Fintype W] [DecidableEq W] {G:SimpleGraph W}
    [DecidableRel G.Adj] (hcard:3≤ Fintype.card W) (h2:IsTwoConn G) (v:W) :
    2≤ G.degree v:=by
  by_contra hlt
  have hle1:(G.neighborFinset v).card≤ 1:=by
    rw[card_neighborFinset_eq_degree]
    omega
  rcases Nat.eq_zero_or_pos (G.neighborFinset v).card with h0 | hpos
  · have hex:∃ w:W,w ≠ v:=by
      by_contra hall
      push Not at hall
      have hsub:Fintype.card W≤ 1 :=
        Fintype.card_le_one_iff.mpr (fun a b ↦ by rw[hall a,hall b])
      omega
    rcases hex with ⟨w,hwv⟩
    obtain ⟨p⟩:=h2.1 v w
    cases p with
    | nil=>exact hwv rfl
    | cons hadj _ =>
      have hm:_ ∈ G.neighborFinset v:=(G.mem_neighborFinset _ _).mpr hadj
      rw[Finset.card_eq_zero.mp h0]at hm
      simp at hm
  · have hc1:(G.neighborFinset v).card=1:=by omega
    rcases Finset.card_eq_one.mp hc1 with ⟨u,hu⟩
    have hex:∃ w:W,w ≠ v ∧ w ≠ u:=by
      have hsub:({v,u} : Finset W).card≤ 2:=Finset.card_le_two
      obtain ⟨w,_,hw⟩:=Finset.exists_mem_notMem_of_card_lt_card
        (s:={v,u}) (t:=Finset.univ) (by simp; omega)
      simp only[Finset.mem_insert,Finset.mem_singleton,not_or]at hw
      exact ⟨w,hw⟩
    rcases hex with ⟨w,hwv,hwu⟩
    have hv_ne_u:v ≠ u:=by
      rintro rfl
      have hm:v ∈ G.neighborFinset v:=by simp[hu]
      exact G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp hm)
    obtain ⟨p,hp⟩:=(_z116 (U:={t:W | t ≠ u}) hv_ne_u hwu).mp
      ((h2.2 u) ⟨v,hv_ne_u⟩ ⟨w,hwu⟩)
    cases p with
    | nil=>exact hwv rfl
    | @cons _ nxt _ hadj _ =>
      have hm:nxt ∈ G.neighborFinset v:=(G.mem_neighborFinset _ _).mpr hadj
      rw[hu,Finset.mem_singleton]at hm
      exact hp nxt (by simp) hm
theorem _z214 {k:ℕ} (hk:7≤ k) (cut:_z168 k) (hpaths:_z162 k)
    {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (r:V) (hc:3≤ Fintype.card V) (htwo:IsTwoConn G)
    (hd:∀ v ≠ r,k≤ G.degree v):_z300 G k ∨ ∃ m ∈ G.cycleLengths,k ∣ m:=by
  classical
  by_cases ans:∃ m ∈ G.cycleLengths,k ∣ m
  · exact Or.inr ans
  left
  by_cases hr:3≤ G.degree r
  · exact Or.inl ((_z205 (by omega) cut G r htwo hd hr).resolve_right ans)
  right
  have h2:=_z212 hc htwo r
  have d2:(G.neighborFinset r).card=2:=by rw[card_neighborFinset_eq_degree]; omega
  obtain ⟨x,y,hxy,heq⟩:=card_eq_two.mp d2
  have hn:∀ w,G.Adj r w ↔ w=x ∨ w=y:=by
    intro w
    rw[← mem_neighborFinset,heq,mem_insert,mem_singleton]
  have hx:G.Adj r x:=(hn _).mpr (Or.inl rfl)
  have hy:G.Adj r y:=(hn _).mpr (Or.inr rfl)
  let X:_z293 r := ⟨x,hx.ne.symm⟩
  let Y:_z293 r := ⟨y,hy.ne.symm⟩
  have hXY:X ≠ Y:=fun e=>hxy (congrArg Subtype.val e)
  have hcard:4≤ Fintype.card (_z293 r):=by
    have hlarge:=(hd x hx.ne.symm).trans_lt (G.degree_lt_card_verts x)
    change 4≤ Fintype.card {w:V // ¬ w=r}
    rw[Fintype.card_subtype_compl]
    rw[Fintype.card_subtype_eq]
    omega
  have miss:¬ G.Adj X.val Y.val:=fun h =>
    ans (_z178 (by omega) hpaths G r htwo hd X Y h hn hcard)
  let H:=_z296 G r X Y
  have dH (w:_z293 r):k≤ H.degree w:=by
    rw[show H.degree w=G.degree w.val from _z167 G r X Y hXY miss hn w]
    exact hd _ w.property
  have bnd:_z286 G {w | w ≠ r} X Y:=by
    intro w v h hout
    have eq:v=r:=by simpa using hout
    exact ((hn w.val).mp (eq ▸ h.symm)).imp Subtype.ext Subtype.ext
  obtain ⟨hH,hHr⟩:=_z258 htwo.1 htwo.2 hXY bnd
  refine ⟨r,X,Y,hXY,hn,⟨hcard,hH,?_⟩,?_⟩
  · intro a
    refine ⟨hHr a,?_⟩
    intro b
    apply (_z177 H a b).connected_iff.mpr
    have hne:a ≠ b.val:=Ne.symm b.property
    have hab:a.val ≠ b.val.val:=fun eq=>hne (Subtype.ext eq)
    have nonempty:(univ \ {a,b.val} : Finset (_z293 r)).Nonempty:=by
      apply card_pos.mp
      have hh:=card_sdiff_add_card_eq_card (subset_univ ({a,b.val} : Finset (_z293 r)))
      rw[card_univ,card_pair hne]at hh
      omega
    exact _z27 G r X Y hXY hn a b.val nonempty
      (_z120 (by omega) cut G r htwo hd ans a.val b.val.val hab)
  · exact @SimpleGraph.le_minDegree_of_forall_le_degree _ H _ _ ⟨X⟩ k dH
theorem _z98 {k:ℕ} (hk:7≤ k)
    (cut:_z168 k) (paths:_z162 k)
    (weak:∀ {W:Type} [Fintype W] [DecidableEq W] (B:SimpleGraph W) [DecidableRel B.Adj],
      _z300 B k → ∃ m ∈ B.cycleLengths,k ∣ m)
    {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (hc:G.Connected) (hd:k≤ G.minDegree):∃ m ∈ G.cycleLengths,k ∣ m:=by
  apply _z147 (k:=k) (by omega) _ G hc hd
  intro W _ _ B _ r hs ht hv
  exact (_z214 hk cut paths B r hs ht hv).elim (weak B) id
theorem _z125
    (paths:∀ q,4≤ q → _z162 (2*q))
    (cycles:∀ q,4≤ q → _z96 q)
    (parity:_z157)
    (weak:∀ {V:Type} [Fintype V] [DecidableEq V] (q:ℕ),4≤ q →
      ∀ (G:SimpleGraph V) [DecidableRel G.Adj],_z300 G (2*q) →
        ∃ m ∈ G.cycleLengths,(2*q) ∣ m) :
    OMA.R_Arxiv_2605_02731_dean_conjecture_variants_six_le_R1_H1_R1.H2:=by
  intro V _ _ k hk he G _ hc hd
  obtain ⟨q,hq⟩:=he
  obtain rfl:k=2*q:=by omega
  have h4:4≤ q:=by omega
  exact _z98 (by omega) (_z134 (by omega) (paths q h4)
    (cycles q h4) parity) (paths q h4) (fun B _=>weak q h4 B) G hc hd
end DeanReduction
namespace DeanReduction
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanWeak DeanBlocks Finset
variable {V:Type} {G:SimpleGraph V}
def four (a b c d:V):ℕ → V
  | 0=>a
  | 1=>b
  | 2=>c
  | _=>d
theorem _z292 {a b c d:V} (ab:G.Adj a b) (bc:G.Adj b c) (cd:G.Adj c d)
    (da:G.Adj d a) (ac:G.Adj a c) (bd:b ≠ d):EarPolygon G 1 4 (four a b c d):=by
  let f:=four a b c d
  have inj (i:ℕ) (hi:i<4) (j:ℕ) (hj:j<4):f i=f j → i=j:=by
    have:=ab.ne; have:=bc.ne; have:=cd.ne; have:=da.ne; have:=ac.ne
    interval_cases i <;> interval_cases j <;> simp_all [f,four,ne_comm]
  have step (i:ℕ) (hi:i+1<4):G.Adj (f i) (f (i+1)):=by
    have bound:i≤ 2:=by omega
    interval_cases i <;> first | exact ab | exact bc | exact cd
  have base:BoundaryOrder G 2 f := ⟨by decide,fun i hi j hj=>inj i (by omega) j (by omega),
    fun i hi=>step i (by omega),ab.symm⟩
  have tri:BoundaryOrder G 3 f := ⟨by decide,fun i hi j hj=>inj i (by omega) j (by omega),
    fun i hi=>step i (by omega),ac.symm⟩
  have sq:BoundaryOrder G 4 f := ⟨by decide,inj,step,da⟩
  exact .grow (.grow (.edge base) tri (fun _ _=>rfl)) sq (fun _ _=>rfl)
theorem _z140 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {C:Finset V}
    (sz:4≤ C.card) (cl:G.IsClique (C:Set V)) (small:∀ f,¬ EarPolygon G 1 5 f)
    {w:V} (out:w ∉ C):(G.neighborFinset w ∩ C).card≤ 1:=by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra ab
  let T:=(C.erase a).erase b
  obtain ⟨wa,ac⟩:=mem_inter.mp ha
  obtain ⟨wb,bc⟩:=mem_inter.mp hb
  have bt:b ∈ C.erase a:=mem_erase.mpr ⟨Ne.symm ab,bc⟩
  have st:2≤ T.card:=by simp[T,card_erase_of_mem bt,card_erase_of_mem ac]; omega
  obtain ⟨x,hx⟩:=card_pos.mp (by omega:0<T.card)
  obtain ⟨y,hy,yx⟩:=exists_mem_ne st x
  have prop (z:V) (hz:z ∈ T):z ≠ a ∧ z ≠ b ∧ z ∈ C :=
    ⟨(mem_erase.mp (mem_erase.mp hz).2).1,(mem_erase.mp hz).1,(mem_erase.mp (mem_erase.mp hz).2).2⟩
  obtain ⟨xa,xb,xc⟩:=prop x hx
  obtain ⟨ya,yb,yc⟩:=prop y hy
  have p:=_z292 (cl ac xc xa.symm) (cl xc yc yx.symm) (cl yc bc yb) (cl bc ac (Ne.symm ab))
    (cl ac yc ya.symm) xb
  have fresh:w ∉ _z279 (four a x y b) 4:=by
    rintro ⟨i,hi,e⟩
    apply out
    rw[← e]
    interval_cases i <;> assumption
  obtain ⟨f,h⟩:=_z228 p (i:=0) (by decide) fresh ((G.mem_neighborFinset _ _).mp wa).symm
    ((G.mem_neighborFinset _ _).mp wb).symm
  exact small f h
theorem _z104 {k:ℕ} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hk:7≤ k) (rooted:∀ j,5≤ j → _z162 j) (hw:_z300 G k)
    (size:5≤ Fintype.card V) (triangle:3 ∈ G.cycleLengths)
    (small:∀ f,¬ EarPolygon G 1 5 f):∃ m ∈ G.cycleLengths,k ∣ m:=by
  classical
  obtain ⟨f,p⟩:=_z237 (d:=1) triangle
  let a:=f 0
  let b:=f 1
  let c:=f 2
  have ab:G.Adj a b:=p.boundary.step 0 (by decide)
  have bc:G.Adj b c:=p.boundary.step 1 (by decide)
  have ca:G.Adj c a:=p.boundary.close
  by_cases lone:∀ v,G.Adj v a → G.Adj v c → v=b
  · exact _z44 G (by omega) (rooted k (by omega)) hw size ab.symm bc ca.symm lone
  push Not at lone
  obtain ⟨d,da,dc,db⟩:=lone
  have q:=_z292 ab bc dc.symm da ca.symm db.symm
  by_cases bd:G.Adj b d
  · let C:Finset V:={a,b,c,d}
    have ac:a ≠ c:=ca.ne.symm
    have ad:a ≠ d:=da.ne.symm
    have cd:c ≠ d:=dc.ne.symm
    have sc:C.card=4:=by simp[C,ab.ne,ac,ad,bc.ne,bd.ne,cd]
    have cl:G.IsClique (C:Set V):=by
      intro u hu v hv ne
      simp only[C,mem_coe,mem_insert,mem_singleton]at hu hv
      rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;>
        first | contradiction | assumption | apply Adj.symm; assumption
    let t:G.Walk a a:=.cons ab (.cons bc (.cons dc.symm da.toWalk))
    have ht:t.IsCycle:=by
      apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      constructor
      · simp[t,Walk.cons_isPath_iff,Adj.toWalk,ab.ne.symm,bc.ne,bd.ne,ca.ne,cd,da.ne]
      · simp[t,Adj.toWalk]
    have eq:t.support.toFinset=C:=by ext v; simp[t,C,Adj.toWalk]; tauto
    have lower (v:{v:V // v ∉ t.support}) :
        G.degree v.val≤ (G.induce {v | v ∉ t.support}).degree v+1:=by
      let T:={v:V | v ∉ t.support}
      let D:=G.induce T
      let e:=Function.Embedding.subtype (· ∈ T)
      have sub:G.neighborFinset v.val ⊆ (D.neighborFinset v).map e ∪ (G.neighborFinset v.val ∩ C):=by
        intro w h
        by_cases wc:w ∈ C
        · exact mem_union_right _ (mem_inter.mpr ⟨h,wc⟩)
        · have wt:w ∈ T:=fun h=>wc (eq ▸ List.mem_toFinset.mpr h)
          exact mem_union_left _ (mem_map.mpr ⟨⟨w,wt⟩,(D.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h),rfl⟩)
      have h:=(card_le_card sub).trans (card_union_le ..)
      rw[card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]at h
      have o:v.val ∉ C:=fun h=>v.property (List.mem_toFinset.mp (eq ▸ h))
      have:=_z140 sc.ge cl small o
      change G.degree v.val≤ D.degree v+1
      omega
    obtain ⟨r,high⟩:=_z216 G hw
    have two:=_z219 G hw
    obtain ⟨w,_,wc⟩:=exists_mem_notMem_of_card_lt_card (s:=C) (t:=univ)
      (by rw[sc,card_univ]; omega)
    obtain ⟨s,R⟩:=_z76 t ht hk (loss:=1) (by decide) (rooted (k-1) (by omega))
      r high (_z212 (by omega) two) two lower (eq ▸ cl) (by rw[eq,sc])
      ⟨w,fun h=>wc (eq ▸ List.mem_toFinset.mpr h)⟩
    exact _z55 (by omega) R
  · apply _z44 G (by omega) (rooted k (by omega)) hw size ca bc.symm ab
    intro v va vb
    by_contra miss
    have outside:v ∉ _z279 (four a b c d) 4:=by
      rintro ⟨i,hi,e⟩
      interval_cases i
      · exact va.ne e.symm
      · exact vb.ne e.symm
      · exact miss e.symm
      · change d=v at e
        exact bd (e ▸ vb.symm)
    obtain ⟨f,h⟩:=_z228 q (i:=1) (by decide) outside vb.symm va.symm
    exact small f h
end DeanReduction
namespace DeanSeparations
open SimpleGraph DeanBlocks DeanProgressions Finset
theorem _z183 {V:Type} [Fintype V] [DecidableEq V]
    (B:SimpleGraph V) [DecidableRel B.Adj] {k q:ℕ} (hk:q+3≤ k) (hq:1≤ q)
    (rooted:_z162 k) (r:V) (hn:3≤ Fintype.card V) (ht:IsTwoConn B)
    (hd:∀ v ≠ r,k≤ B.degree v):_z269 B.cycleLengths q:=by
  obtain ⟨s,_,hs⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:={r}) (t:=univ)
    (by simp; omega)
  have hsr:s ≠ r:=by simpa using hs
  have hds:=hd s hsr
  have hsize:=B.degree_lt_card_verts s
  obtain ⟨t,hadj⟩:=(B.degree_pos_iff_exists_adj s).mp (by omega:0 < B.degree s)
  have eq:_z295 B s t=B:=by
    ext a b
    constructor
    · rintro (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
      · exact h
      · exact hadj
      · exact hadj.symm
    · exact Or.inl
  obtain ⟨a,d,step,run⟩:=rooted B s t hadj.ne (by omega)
    (by simpa only [eq] using ht.1) (by simpa only [eq] using ht.2) (by
      intro u v _ _ _ _ huv
      by_cases hu:u=r
      · exact Or.inr (hd v fun h=>huv (hu.trans h.symm))
      · exact Or.inl (hd u hu))
  refine ⟨a+2*d+1,d,step,?_⟩
  intro i hi
  obtain ⟨w,hw,hl,_⟩:=run (i+2) (by omega)
  let c:=w.cons hadj.symm
  have hlen:c.length=a+2*d+1+d*i:=by simp[c,hl]; ring
  refine ⟨_,c,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa[c] using hw,?_⟩,hlen⟩
  rw[hlen]
  rcases step with rfl|rfl <;> omega
theorem _z16 {q:ℕ} (hq:4≤ q)
    (rooted:_z162 (2*q-1)):_z96 q:=by
  intro V _ _ B _ _ hn x y hd
  classical
  obtain ⟨w,_,hw⟩:=exists_mem_notMem_of_card_lt_card (s:={x,y}) (t:=univ) (by
    have:=Finset.card_le_two (a:=x) (b:=y)
    rw[card_univ]
    omega)
  simp only[mem_insert,mem_singleton,not_or]at hw
  let U:=univ.erase x
  have hwU:w ∈ U:=mem_erase.mpr ⟨hw.1,mem_univ _⟩
  let C:=_z302 B U w
  let S:Set V:=C
  let D:=B.induce S
  have wc:w ∈ S:=_z186 hwU
  have hconn:D.Connected:=_z77 hwU
  have lower (v:S):B.degree v.val≤ D.degree v+1:=by
    let e:=Function.Embedding.subtype (· ∈ S)
    have sub:B.neighborFinset v.val ⊆ insert x ((D.neighborFinset v).map e):=by
      intro u hu
      by_cases h:u=x
      · exact mem_insert.mpr (Or.inl h)
      have adj:=(B.mem_neighborFinset _ _).mp hu
      have hc:u ∈ S:=by
        by_contra miss
        exact _z148 v.property (mem_erase.mpr ⟨h,mem_univ _⟩) miss adj
      exact mem_insert.mpr (Or.inr (mem_map.mpr ⟨⟨u,hc⟩,(D.mem_neighborFinset _ _).mpr adj,rfl⟩))
    have le1:=card_le_card sub
    have le2:=Finset.card_insert_le x ((D.neighborFinset v).map e)
    rw[card_map,card_neighborFinset_eq_degree]at le2
    rw[card_neighborFinset_eq_degree]at le1
    omega
  let r:S:=if h:y ∈ S then ⟨y,h⟩ else ⟨w,wc⟩
  have deg (v:S) (hv:v ≠ r):2*q-1≤ D.degree v:=by
    have vx:=(mem_erase.mp (_z221 v.property)).1
    have vy:v.val ≠ y:=by
      intro he
      have hy:y ∈ S:=he ▸ v.property
      exact hv (Subtype.ext (by simpa[r,hy] using he))
    have:=hd v.val vx vy
    have:=lower v
    omega
  have cardD:=D.degree_lt_card_verts ⟨w,wc⟩
  have hW:=lower ⟨w,wc⟩
  have hwdeg:=hd w hw.1 hw.2
  change B.degree w≤ _ at hW
  obtain ⟨W,inst,H,dec,rH,⟨e⟩,hs,ht,hdeg⟩ :=
    _z129 D (by omega:2≤ 2*q-1) r (by omega) hconn deg
  let _:=inst
  let _:=dec
  obtain ⟨a,d,hstep,run⟩:=_z183 H (by omega:q+3≤ 2*q-1) (by omega)
    rooted rH hs ht hdeg
  exact ⟨a,d,hstep,fun i hi=>DeanExceptions.cycleLengths_copy
    (show H ↪g B from e.trans (Embedding.induce S)).toCopy (run i hi)⟩
end DeanSeparations
namespace DeanReduction
open SimpleGraph DeanSeparations DeanProgressions DeanWeak
theorem _z139 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {q:ℕ} (hq:4≤ q)
    (rooted:_z162 (2*q-1)) (hw:_z300 G (2*q))
    (color:G.Coloring Bool):∃ m ∈ G.cycleLengths,2*q ∣ m:=by
  have size:4≤ Fintype.card V:=by
    rcases hw with ⟨h,_⟩|⟨z,x,y,_,_,h,_⟩
    · exact h.1
    · exact h.1.trans (Fintype.card_le_of_injective (fun w:_z293 z=>w.val) Subtype.val_injective)
  obtain ⟨r,deg⟩:=_z216 G hw
  exact _z128 color (by omega)
    (_z16 hq rooted G color size r r (fun w h _=>deg w h))
end DeanReduction
namespace DeanSeparations
open scoped Classical
open SimpleGraph DeanPolygons DeanProgressions DeanBlocks Finset
variable {V:Type} {G:SimpleGraph V}
private def Pair (G:SimpleGraph V) (S:Set V) (u v:V) (lower:ℕ):Prop :=
  ∃ a b,_z303 G S u v a ∧ _z303 G S u v b ∧ a%2 ≠ b%2 ∧ lower≤ a ∧ lower≤ b
private theorem Pair.rev {S u v l} (p:Pair G S u v l):Pair G S v u l:=by
  obtain ⟨a,b,x,y,hs,ha,hb⟩:=p
  exact ⟨a,b,x.rev,y.rev,hs,ha,hb⟩
private theorem Pair.mono {S U u v l m} (p:Pair G S u v l) (hs:S ⊆ U) (h:m≤ l) :
    Pair G U u v m:=by
  obtain ⟨a,b,x,y,hd,ha,hb⟩:=p
  exact ⟨a,b,x.enlarge hs,y.enlarge hs,hd,by omega,by omega⟩
private theorem Pair.prepend {S T u v w l m} (q:_z303 G T u v l)
    (p:Pair G S v w m) (meet:_z298 T S v):Pair G (T ∪ S) u w (l+m):=by
  obtain ⟨a,b,x,y,hd,ha,hb⟩:=p
  exact ⟨_,_,_z267 q x meet,_z267 q y meet,by omega,by omega,by omega⟩
private structure Ear (G:SimpleGraph V) (S:Set V) where
  n:ℕ
  f:ℕ → V
  size:2≤ n
  first:f 0 ∈ S
  last:f n ∈ S
  inj:∀ i≤ n,∀ j≤ n,f i=f j → i=j
  edge:∀ i<n,G.Adj (f i) (f (i+1))
  fresh:∀ i,0 < i → i<n → f i ∉ S
theorem _z290 [Fintype V] [DecidableEq V] (S:Finset V)
    (ht:IsTwoConn G) (hs:2≤ S.card) {t:V} (ht' : t ∉ S) :
    Nonempty (Ear G (S:Set V)):=by
  classical
  let U:=univ \ S
  let K:=_z302 G U t
  have tK:t ∈ K:=_z186 (mem_sdiff.mpr ⟨mem_univ _,ht'⟩)
  have out (a:V) (ha:a ∈ K):a ∉ S:=(mem_sdiff.mp (_z221 ha)).2
  have cross (a v:V) (ha:a ∈ K) (hv:v ∉ K) (e:G.Adj a v):v ∈ S:=by
    by_contra miss
    exact _z148 ha (mem_sdiff.mpr ⟨mem_univ _,miss⟩) hv e
  obtain ⟨z,hz⟩:=card_pos.mp (by omega:0<S.card)
  obtain ⟨w⟩:=ht.1 t z
  obtain ⟨a,ha,x,hx,e,_,_⟩:=_z271 K tK (fun h=>out _ h hz) w
  have xs:=cross a x ha hx e
  obtain ⟨y,hy,hne⟩:=exists_mem_ne hs x
  have tx:t ≠ x:=fun he=>ht' (he ▸ xs)
  obtain ⟨w',avoid⟩:=(_z116 (U:={v | v ≠ x}) tx hne).mp
    ((ht.2 x) ⟨t,tx⟩ ⟨y,hne⟩)
  obtain ⟨b,hb,v,hv,e',hv',_⟩:=_z271 K tK (fun h=>out _ h hy) w'
  have vs:=cross b v hb hv e'
  have vx:v ≠ x:=avoid _ hv'
  let A:(K:Set V) := ⟨a,ha⟩
  let B:(K:Set V) := ⟨b,hb⟩
  obtain ⟨q⟩:=(_z77 (G:=G) (show t ∈ U from mem_sdiff.mpr ⟨mem_univ _,ht'⟩)) A B
  let p:=q.toPath
  let emb:G.induce (K:Set V) ↪g G:=Embedding.induce _
  have pi:_z303 G (K:Set V) (emb A) (emb B) p.val.length:=by
    refine ⟨p.val.map emb.toHom,p.property.map emb.injective,by simp,?_⟩
    intro z h
    rw[Walk.support_map,List.mem_map]at h
    obtain ⟨d,_,rfl⟩:=h
    exact d.property
  obtain ⟨q',path,len,supp⟩:=DeanShortest.with_attachments pi e.symm e'.symm hx hv (Ne.symm vx)
  have hi:=path.getVert_injOn
  refine ⟨⟨q'.length,q'.getVert,by omega,by simpa using xs,by simpa using vs,
    fun i hi' j hj he=>hi hi' hj he,fun _ h=>q'.adj_getVert_succ h,?_⟩⟩
  intro i hp hn hin
  rcases supp _ (q'.getVert_mem_support i) with h|h|h
  · have:=hi (show i≤ q'.length by omega) (show 0≤ q'.length by omega)
      (show q'.getVert i=q'.getVert 0 by simpa using h)
    omega
  · have:=hi (show i≤ q'.length by omega) (show q'.length≤ q'.length from le_rfl) (show q'.getVert i=q'.getVert q'.length by simpa using h)
    omega
  · exact out _ h hin
def _z270 (G:SimpleGraph V) (C S:Set V):Prop :=
  ∀ u ∈ S,∀ v ∈ S,u≠v → Pair G S u v (if u ∈ C ∧ v ∈ C then 1 else 2)
theorem _z250 {S C:Set V} (E:Ear G S) (core:_z270 G C S) :
    _z270 G C (S ∪ E.f '' Set.Icc 0 E.n):=by
  classical
  let T:=S ∪ E.f '' Set.Icc 0 E.n
  have slice (i j:ℕ) (hij:i≤ j) (hj:j≤ E.n) :
      _z303 G (E.f '' Set.Icc i j) (E.f i) (E.f j) (j-i):=by
    have p:=_z224 (G:=G) (f:=E.f) (i:=i) (t:=j-i)
      (fun a _ ha b _ hb eq=>E.inj a (by omega) b (by omega) eq)
      (fun a _ ha=>E.edge a (by omega))
    rwa[Nat.add_sub_of_le hij]at p
  have incl (i j:ℕ) (hj:j≤ E.n):E.f '' Set.Icc i j ⊆ T:=by
    rintro _ ⟨a,⟨_,ha⟩,rfl⟩
    exact Or.inr ⟨a,⟨by omega,by omega⟩,rfl⟩
  have prefixMeet (i:ℕ) (hi:i<E.n):_z298 (E.f '' Set.Icc 0 i) S (E.f 0):=by
    rintro _ ⟨j,⟨_,hj⟩,rfl⟩ hs
    by_cases he:j=0
    · rw[he]
    · exact (E.fresh j (by omega) (by omega) hs).elim
  have suffixMeet (i:ℕ) (hi:0 < i):_z298 (E.f '' Set.Icc i E.n) S (E.f E.n):=by
    rintro _ ⟨j,⟨hj,hj'⟩,rfl⟩ hs
    by_cases he:j=E.n
    · rw[he]
    · exact (E.fresh j (by omega) (by omega) hs).elim
  have old {a b:V} (ha:a ∈ S) (hb:b ∈ S) (hne:a≠b):Pair G S a b 1:=by
    exact (core _ ha _ hb hne).mono Set.Subset.rfl (by split <;> omega)
  have newOld (i:ℕ) (hi:0 < i) (hi' : i<E.n) (z:V) (hz:z ∈ S):Pair G T (E.f i) z 2:=by
    by_cases he:E.f 0=z
    · have ne:E.f E.n ≠ z:=fun h=>by
        have:=E.inj _ le_rfl _ (Nat.zero_le _) (h.trans he.symm)
        have:=E.size
        omega
      have h:=(old E.last hz ne).prepend (slice i E.n (by omega) le_rfl) (suffixMeet i hi)
      exact h.mono (Set.union_subset (incl _ _ le_rfl) Set.subset_union_left) (by omega)
    · have h:=(old E.first hz he).prepend (slice 0 i (by omega) (by omega)).rev (prefixMeet i hi')
      exact h.mono (Set.union_subset (incl _ _ (by omega)) Set.subset_union_left) (by omega)
  have newNew {i j:ℕ} (hi:0 < i) (hij:i<j) (hj:j<E.n):Pair G T (E.f i) (E.f j) 2:=by
    have ne:E.f 0 ≠ E.f E.n:=fun h=>by
      have:=E.inj _ (Nat.zero_le _) _ le_rfl h
      omega
    have pref:=(old E.first E.last ne).prepend (slice 0 i (by omega) (by omega)).rev
      (prefixMeet i (by omega))
    have meet:_z298 (E.f '' Set.Icc j E.n) ((E.f '' Set.Icc 0 i) ∪ S) (E.f E.n):=by
      intro z hz hz'
      rcases hz' with hp|hs
      · obtain ⟨a,⟨ha,ha'⟩,rfl⟩:=hz
        obtain ⟨b,⟨_,hb⟩,eq⟩:=hp
        have:=E.inj b (by omega) a ha' eq
        omega
      · exact suffixMeet j (by omega) z hz hs
    have h:=pref.rev.prepend (slice j E.n (by omega) le_rfl) meet
    exact h.rev.mono (Set.union_subset (incl _ _ le_rfl)
      (Set.union_subset (incl _ _ (by omega)) Set.subset_union_left)) (by omega)
  intro u hu v hv ne
  have idx (a:V) (ha:a ∈ T) (hs:a ∉ S):∃ i,0 < i ∧ i<E.n ∧ E.f i=a:=by
    obtain ⟨i,⟨_,hi⟩,he⟩:=ha.resolve_left hs
    have hn:i ≠ E.n:=fun eq=>hs (he ▸ eq ▸ E.last)
    have h0:i ≠ 0:=fun eq=>hs (he ▸ eq ▸ E.first)
    exact ⟨i,by omega,by omega,he⟩
  by_cases us:u ∈ S <;> by_cases vs:v ∈ S
  · exact (core u us v vs ne).mono Set.subset_union_left le_rfl
  · obtain ⟨j,hj,hj',rfl⟩:=idx v hv vs
    exact (newOld j hj hj' u us).rev.mono Set.Subset.rfl (by split <;> omega)
  · obtain ⟨i,hi,hi',rfl⟩:=idx u hu us
    exact (newOld i hi hi' v vs).mono Set.Subset.rfl (by split <;> omega)
  · obtain ⟨i,hi,hi',rfl⟩:=idx u hu us
    obtain ⟨j,hj,hj',rfl⟩:=idx v hv vs
    have nij:i ≠ j:=fun h=>ne (congrArg _ h)
    have h:Pair G T (E.f i) (E.f j) 2:=(lt_or_gt_of_ne nij).elim
      (fun h=>newNew hi h hj') (fun h=>(newNew hj h hi').rev)
    exact h.mono Set.Subset.rfl (by split <;> omega)
theorem _z97 [Fintype V] (hc:G.Connected) :
    Nonempty (G.Coloring Bool) ∨ ∃ (x:V) (p:G.Walk x x),p.IsCycle ∧ Odd p.length:=by
  classical
  obtain ⟨B,sub,tree⟩:=hc.exists_isTree_le
  let c:=B.recolorOfEquiv finTwoEquiv tree.coloringTwo
  by_cases valid:∀ u v,G.Adj u v → c u ≠ c v
  · exact Or.inl ⟨⟨c,fun {u v} h=>valid u v h⟩⟩
  push Not at valid
  obtain ⟨u,v,e,eq⟩:=valid
  obtain ⟨w⟩:=tree.connected u v
  let q:=w.toPath
  have even:=(c.even_length_iff_congr q.val).mpr (by rw[eq])
  have pos:0 < q.val.length:=by
    have h:=Walk.not_nil_of_ne (p:=q.val) e.ne
    exact Walk.not_nil_iff_lt_length.mp h
  let f:=SimpleGraph.Hom.ofLE sub
  let p:=q.val.map f
  have hp:p.IsPath:=q.property.map (Function.injective_id)
  have hl:p.length=q.val.length:=Walk.length_map _ _
  let cy:=p.cons e.symm
  have len:cy.length=q.val.length+1:=by simp[cy,hl]
  exact Or.inr ⟨_,cy,Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa[cy] using hp,by obtain ⟨a,ha⟩:=even; omega⟩,
    Nat.odd_iff.mpr (by have:=Nat.even_iff.mp even; omega)⟩
theorem _z242 {x} (p:G.Walk x x) (hp:p.IsCycle) (ho:Odd p.length)
    {u v} (hu:u ∈ p.support) (hv:v ∈ p.support) (ne:u≠v) :
    Pair G {z | z ∈ p.support} u v 1:=by
  obtain ⟨a,b,ha,hb,hl,sa,sb⟩:=DeanShortest.complementary_arcs p hp hu hv ne
  have pos (w:G.Walk u v):1≤ w.length:=by
    cases w with
    | nil=>exact (ne rfl).elim
    | cons=>simp
  exact ⟨_,_,⟨a,ha,rfl,fun _ h=>sa h⟩,⟨b,hb,rfl,fun _ h=>sb h⟩,by
    have:=Nat.odd_iff.mp ho
    omega,pos a,pos b⟩
private theorem Pair.lift {H:SimpleGraph V} (le:G≤ H) {S u v lo}
    (p:Pair G S u v lo):Pair H S u v lo:=by
  have lift {l} (h:_z303 G S u v l):_z303 H S u v l:=by
    obtain ⟨w,hw,hl,hs⟩:=h
    let f:=SimpleGraph.Hom.ofLE le
    have h' : _z303 H S (f u) (f v) l:=by
      refine ⟨w.map f,hw.map Function.injective_id,by simpa using hl,?_⟩
      intro z hz
      rw[Walk.support_map,List.mem_map]at hz
      obtain ⟨a,ha,rfl⟩:=hz
      exact hs _ ha
    exact h'
  obtain ⟨a,b,ha,hb,ne,h₁,h₂⟩:=p
  exact ⟨a,b,lift ha,lift hb,ne,h₁,h₂⟩
theorem _z184 [Fintype V] [DecidableEq V] (ht:IsTwoConn G)
    (C:Finset V) (sz:2≤ C.card) (base:_z270 G C C) :
    _z270 G C Set.univ:=by
  classical
  let good:=fun S:Finset V=>C ⊆ S ∧ _z270 G C S
  let sets:=univ.filter good
  have seed:C ∈ sets:=mem_filter.mpr ⟨mem_univ _,Subset.rfl,base⟩
  obtain ⟨S,hS,maximal⟩:=sets.exists_max_image Finset.card ⟨C,seed⟩
  obtain ⟨sub,hs⟩:=(mem_filter.mp hS).2
  suffices eq:S=univ by simpa[eq] using hs
  by_contra bad
  obtain ⟨t,_,ht'⟩:=Finset.exists_mem_notMem_of_card_lt_card
    (s:=S) (t:=univ) (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,bad⟩))
  obtain ⟨ear⟩:=_z290 S ht (sz.trans (card_le_card sub)) ht'
  let U:=S ∪ (Finset.Icc 0 ear.n).image ear.f
  have eq:(U:Set V)=(S:Set V) ∪ ear.f '' Set.Icc 0 ear.n:=by ext; simp[U]
  have extend:_z270 G (C:Set V) (U:Set V):=eq ▸ _z250 ear hs
  have sub' : S ⊆ U:=subset_union_left
  have hU:U ∈ sets:=mem_filter.mpr ⟨mem_univ _,sub.trans sub',extend⟩
  have hlt:S.card < U.card:=by
    apply card_lt_card (ssubset_iff_of_subset sub' |>.mpr ?_)
    have size:=ear.size
    exact ⟨ear.f 1,mem_union_right _ (mem_image.mpr ⟨1,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩),
      ear.fresh 1 (by omega) (by omega)⟩
  exact (Nat.not_lt_of_ge (maximal U hU)) hlt
theorem _z200 {G:SimpleGraph V} {x y:V} {n:ℕ}
    (h:_z303 (_z295 G x y) Set.univ x y n) (hn:2≤ n) :
    n ∈ _z294 G x y Set.univ:=by
  obtain ⟨w,hw,hl,_⟩:=h
  have keep:∀ e ∈ w.edges,e ∈ G.edgeSet:=by
    rintro ⟨a,b⟩ he
    have ha:=w.edges_subset_edgeSet he
    rcases ha with ha | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ha
    · have:=hw.length_eq_one_of_mem_edges he
      omega
    · have:=hw.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
      omega
  exact ⟨w.transfer G keep,by simpa[Walk.isPath_def] using hw.support_nodup,
    by simpa using hl,by simp⟩
theorem _z259:_z157:=by
  classical
  intro V _ G x y hxy size hc del
  have conn:=DeanWeak.connected_before_root_edge G x y hxy (by omega) del
  rcases _z97 conn with color|⟨z,p,cycle,odd⟩
  · exact Or.inl color
  right
  let C:=p.support.toFinset
  let H:=_z295 G x y
  have sz:2≤ C.card:=by
    let v:=p.getVert 1
    have edge:G.Adj z v:=by
      simpa[v] using p.adj_getVert_succ (i:=0) (by have:=cycle.three_le_length; omega)
    have ne:=edge.ne
    have sub:({z,v} : Finset V) ⊆ C:=by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact List.mem_toFinset.mpr p.start_mem_support
      · obtain rfl:=mem_singleton.mp ht
        exact List.mem_toFinset.mpr (p.getVert_mem_support _)
    simpa[card_pair ne] using card_le_card sub
  have initial (u v:V) (hu:u ∈ C) (hv:v ∈ C) (h:u≠v):Pair G (C:Set V) u v 1:=by
    have h':=_z242 p cycle odd (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) h
    exact h'.mono (fun _ h=>List.mem_toFinset.mpr h) le_rfl
  by_cases both:x ∈ C ∧ y ∈ C
  · obtain ⟨a,b,⟨w,hw,hl,_⟩,⟨w',hw',hl',_⟩,h,_,_⟩:=initial _ _ both.1 both.2 hxy
    exact ⟨a,⟨w,hw,hl,by simp⟩,b,⟨w',hw',hl',by simp⟩,h⟩
  have core:_z270 H (C:Set V) C:=by
    intro u hu v hv h
    rw[if_pos ⟨hu,hv⟩]
    exact (initial _ _ hu hv h).lift (_z272 _ _ _)
  have paths:=_z184 (G:=H) ⟨hc,del⟩ C sz core x (Set.mem_univ _) y (Set.mem_univ _) hxy
  simp only[Finset.mem_coe,if_neg both]at paths
  obtain ⟨a,b,ha,hb,par,lo,lo'⟩:=paths
  exact ⟨a,_z200 ha lo,b,_z200 hb lo',par⟩
end DeanSeparations
namespace DeanReduction
open SimpleGraph DeanBlocks DeanWeak DeanSeparations DeanPolygons DeanProgressions
theorem even_target_from_rooted_and_weak
    (paths:∀ k,7≤ k → _z162 k)
    (weak:∀ {V:Type} [Fintype V] [DecidableEq V] (q:ℕ),4≤ q →
      ∀ (G:SimpleGraph V) [DecidableRel G.Adj],_z300 G (2*q) →
        ∃ m ∈ G.cycleLengths,(2*q) ∣ m) :
    OMA.R_Arxiv_2605_02731_dean_conjecture_variants_six_le_R1_H1_R1.H2 :=
  _z125 (fun q h=>paths (2*q) (by omega))
    (fun q h=>_z16 h (paths (2*q-1) (by omega))) _z259 weak
end DeanReduction
namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions DeanBlocks DeanWeak DeanSeparations
theorem even_weak_from_paths (paths:∀ j,5≤ j → _z162 j)
    {V:Type} [Fintype V] [DecidableEq V] (q:ℕ) (hq:4≤ q)
    (G:SimpleGraph V) [DecidableRel G.Adj] (weak:_z300 G (2*q)) :
    ∃ m ∈ G.cycleLengths,(2*q) ∣ m:=by
  classical
  have two:=_z219 G weak
  obtain ⟨r,high⟩:=_z216 G weak
  have four:4≤ Fintype.card V:=by
    rcases weak with ⟨h,_⟩|⟨z,x,y,_,_,h,_⟩
    · exact h.1
    · exact h.1.trans (Fintype.card_le_of_injective (fun w:_z293 z=>w.val) Subtype.val_injective)
  obtain ⟨v,vr⟩:=Fintype.exists_ne_of_one_lt_card (by omega:1 < Fintype.card V) r
  have size:=(high v vr).trans_lt (G.degree_lt_card_verts v)
  rcases _z97 two.1 with bip|⟨x,w,hw,wo⟩
  · exact _z139 G hq (paths _ (by omega)) weak bip.some
  by_cases tri:3 ∈ G.cycleLengths
  · by_contra miss
    obtain ⟨n,f,p,hn,nk,maximum⟩:=_z24 (by omega:3≤ 2*q) tri miss
    have large:5≤ n:=by
      by_contra! little
      exact miss (_z104 (by omega) paths weak (by omega) tri (fun g t=>by have:=maximum _ g t; omega))
    have max' (g:ℕ → V) (t:EarPolygon G 1 (n+1) g):False:=by have:=maximum _ g t; omega
    apply miss
    apply _z2 (by omega) p large nk max' paths r high two (Or.inl (by omega))
      (fun {_} dis {_ _} hu hw ne {_} hi e C hc ct heavy bound F=>_z52 p hq nk max' dis hu hw ne hi e C hc ct heavy bound F)
    intro M N dis sm sn F H
    exact _z142 (by omega) p.boundary (_z113 p (by omega)) dis sm sn
      (by omega) (by omega) (by omega) F H
  apply _z9 (by omega:7≤ 2*q) ⟨w.length,⟨x,w,hw,rfl⟩,wo⟩ tri
    (fun j _ hj=>paths _ (by omega)) r (_z212 (by omega) two r) high two
    (fun _=>_z55 (by omega))
  intro x p hp odd M N dis sm sn F H
  exact _z142 (by omega) (_z161 hp) (_z130 (_z161 hp) odd)
    dis sm sn (by omega) (by omega) (by omega) F H
end DeanReduction
open SimpleGraph DeanSeparations DeanProgressions
private theorem _z255 {V:Type} (H:SimpleGraph V) {x y:V} (xy:x ≠ y) :
    H ⊔ SimpleGraph.fromEdgeSet {s(x,y)} = _z295 H x y:=by
  ext a b
  change (H.Adj a b ∨ (SimpleGraph.edge x y).Adj a b) ↔
    H.Adj a b ∨ (x ≠ y ∧ ((a=x ∧ b=y) ∨ (a=y ∧ b=x)))
  rw[SimpleGraph.edge_adj]
  grind
theorem solution:OMA.R_Arxiv_2605_02731_dean_conjecture_variants_six_le_R1_H1_R1_H2_R1.H2:=by
  intro h
  have paths (k:ℕ) (hk:5≤ k):_z162 k:=by
    intro V _ _ H _ x y xy sz con cut high
    rw[← _z255 H xy]at con cut
    obtain ⟨a,d,hd,run⟩:=h k hk H x y xy sz con cut high
    refine ⟨a,d,hd,fun i hi=>?_⟩
    obtain ⟨p,hp,len⟩:=run i hi
    exact ⟨p,hp,len,by simp⟩
  apply DeanReduction.even_target_from_rooted_and_weak (fun k hk=>paths k (by omega))
  intro V _ _ q hq G _ hw
  exact DeanReduction.even_weak_from_paths paths q hq G hw
end ChildH2
theorem OMA.solution:OMA.R_Arxiv_2605_02731_dean_conjecture_variants_six_le_R1_H1_R1.H2 :=
  OMA.R_Arxiv_2605_02731_dean_conjecture_variants_six_le_R1_H1_R1_H2_R1.main ChildH1.solution ChildH2.solution
