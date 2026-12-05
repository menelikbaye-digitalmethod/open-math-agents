import OMAReductions.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1
import Mathlib

-- Ported from proofs/Arxiv.2605.02731.dean_conjecture.variants.six_le.R1.H2.R1.H1.lean of this repository,
-- written by @aliuyar1234 (pull request #43067) and shortened by @peyton-thalman (pull request #53065).
-- That step and this one have the same statement. Changed here: the import line, this note,
-- the name of the statement in the final theorem.

open Finset
section M0
namespace DeanK5
open SimpleGraph
def Kc0 {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧
    ∀ S : Finset V,S.card < k →
      (G.induce ((S : Set V)ᶜ)).Connected
def Rt0 {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V) : Prop :=
  x≠y∧Kc0 (G ⊔ SimpleGraph.edge x y) 2
def Adm0 {V : Type} (G : SimpleGraph V) (x y : V) (q : ℕ) : Prop :=
  ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
    ∀ i : Fin q,∃ p : G.Walk x y,p.IsPath∧p.length=a+i.val*d
def COY4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (z : Option V) (q : ℕ),
    1≤ q→ True→ Rt0 G x y →
    (∃ v : V,v≠x∧v≠y∧z≠some v) →
    (∀ v : V,v≠x→ v≠y→ z≠some v→ q+1≤ G.degree v) →
    Adm0 G x y q
variable {V W : Type} {G : SimpleGraph V}
theorem qb8 {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : (p.map f).IsPath :=
  (Walk.isPath_map_iff_of_injective hf).mpr hp
theorem qd3 (s : Set V) {u v : s} {p : (G.induce s).Walk u v}
    (hp : p.IsPath) :
    ∃ q : G.Walk u v,q.IsPath∧q.length=p.length ∧
      q.support=p.support.map Subtype.val∧∀ a∈q.support,a∈s:=by
  let e : G.induce s ↪g G:=SimpleGraph.Embedding.induce s
  obtain ⟨q,hq,hl,hs⟩ : ∃ q : G.Walk u v,q.IsPath∧q.length=p.length ∧
      q.support=p.support.map Subtype.val :=
    ⟨p.map e.toHom,qb8 _ e.injective hp,Walk.length_map _ _,
      Walk.support_map _ _⟩
  refine ⟨q,hq,hl,hs,fun a ha=>?_⟩
  rw [hs,List.mem_map] at ha
  obtain ⟨b,-,rfl⟩:=ha
  exact b.property
theorem qz1 {u v : V} (w : G.Walk u v) :
    ∃ p : G.Walk u v,p.IsPath∧p.support⊆w.support∧p.length≤ w.length:=by
  classical
  exact ⟨w.bypass,w.bypass_isPath,w.support_bypass_subset_support,
    w.length_bypass_le_length⟩
theorem qo4 [Fintype V] {x y : V} (h : Rt0 G x y) : Rt0 G y x:=by
  obtain ⟨hne,hk⟩:=h
  refine ⟨hne.symm,?_⟩
  rwa [SimpleGraph.edge_comm]
theorem qn4 {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u∉p.support.tail∧p.support.tail.Nodup:=by
  have h:=hp.support_nodup
  rw [← Walk.cons_tail_support] at h
  exact List.nodup_cons.mp h
theorem qd0 {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u∉p.support.tail :=
  (qn4 hp).1
theorem qa3 {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath) (hpq : ∀ a,a∈p.support→ a∈q.support→ a=v) :
    (p.append q).IsPath∧(p.append q).length=p.length+q.length ∧
      (p.append q).support=p.support ++ q.support.tail:=by
  refine ⟨?_,Walk.length_append p q,Walk.support_append p q⟩
  rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
  refine ⟨hp.support_nodup,(qn4 hq).2,?_⟩
  intro a ha hb
  have hav:=hpq a ha (List.mem_of_mem_tail hb)
  subst hav
  exact qd0 hq hb
theorem qf0 {u v w : V} (h : G.Adj u v) {p : G.Walk v w}
    (hp : p.IsPath) (hu : u∉p.support) :
    (Walk.cons h p).IsPath∧(Walk.cons h p).length=p.length+1 :=
  ⟨(Walk.cons_isPath_iff h p).mpr ⟨hp,hu⟩,Walk.length_cons h p⟩
theorem qn6 {u v w : V} {p : G.Walk u v} (hp : p.IsPath)
    (h : G.Adj v w) (hw : w∉p.support) :
    (p.concat h).IsPath∧(p.concat h).length=p.length+1 :=
  ⟨hp.concat hw h,Walk.length_concat p h⟩
theorem qai8 {p q d₁ d₂ : ℕ} (hp : 1≤ p) (hq : 1≤ q)
    (hd₁ : d₁=1∨d₁=2) (hd₂ : d₂=1∨d₂=2) :
    ∃ d : ℕ,(d=1∨d=2)∧∀ k : ℕ,k < p+q - 1 →
      ∃ i j : ℕ,i < p∧j < q∧i*d₁+j*d₂=k*d:=by
  rcases hd₁ with rfl|rfl <;> rcases hd₂ with rfl|rfl
  · refine ⟨1,Or.inl rfl,fun k hk=>?_⟩
    by_cases h : k < p
    · exact ⟨k,0,h,hq,by omega⟩
    · exact ⟨p - 1,k - (p - 1),by omega,by omega,by omega⟩
  · by_cases hp1 : p=1
    · subst hp1
      exact ⟨2,Or.inr rfl,fun k hk=>⟨0,k,by omega,by omega,by omega⟩⟩
    · refine ⟨1,Or.inl rfl,fun k hk=>?_⟩
      by_cases h : k / 2 < q
      · exact ⟨k % 2,k / 2,by omega,h,by omega⟩
      · exact ⟨k - 2*(q - 1),q - 1,by omega,by omega,by omega⟩
  · by_cases hq1 : q=1
    · subst hq1
      exact ⟨2,Or.inr rfl,fun k hk=>⟨k,0,by omega,by omega,by omega⟩⟩
    · refine ⟨1,Or.inl rfl,fun k hk=>?_⟩
      by_cases h : k / 2 < p
      · exact ⟨k / 2,k % 2,h,by omega,by omega⟩
      · exact ⟨p - 1,k - 2*(p - 1),by omega,by omega,by omega⟩
  · refine ⟨2,Or.inr rfl,fun k hk=>?_⟩
    by_cases h : k < p
    · exact ⟨k,0,h,hq,by omega⟩
    · exact ⟨p - 1,k - (p - 1),by omega,by omega,by omega⟩
theorem qi9 {p q d₁ d₂ : ℕ} (hp : 1≤ p) (hq : 1≤ q)
    (hd₁ : d₁=1∨d₁=2) (hd₂ : d₂=1∨d₂=2) (a₁ a₂ : ℕ) :
    ∃ a d : ℕ,a₁+a₂≤ a∧(d=1∨d=2) ∧
      ∀ k : Fin (p+q - 1),∃ (i : Fin p) (j : Fin q),
        (a₁+i.val*d₁)+(a₂+j.val*d₂)=a+k.val*d:=by
  obtain ⟨d,hd,h⟩:=qai8 hp hq hd₁ hd₂
  refine ⟨a₁+a₂,d,le_rfl,hd,fun k=>?_⟩
  obtain ⟨i,j,hi,hj,hij⟩:=h k.val k.isLt
  exact ⟨⟨i,hi⟩,⟨j,hj⟩,by dsimp only;omega⟩
theorem qg1 {x y : V} {q : ℕ} (h : Adm0 G x y q) :
    Adm0 G y x q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  exact ⟨p.reverse,hp.reverse,by rw [Walk.length_reverse,hl]⟩
theorem qc0 {x y : V} {q q' : ℕ} (hq : q'≤ q) (h : Adm0 G x y q) :
    Adm0 G x y q':=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  exact ⟨a,d,ha,hd,fun i=>hP (Fin.castLE hq i)⟩
theorem qj2 {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    {x y : V} {q : ℕ} (h : Adm0 G x y q) : Adm0 H (f x) (f y) q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  exact ⟨p.map f,qb8 f hf hp,by rw [Walk.length_map,hl]⟩
theorem qp2 {H : SimpleGraph V} (hle : H≤ G) {x y : V} {q : ℕ}
    (h : Adm0 H x y q) : Adm0 G x y q :=
  qj2 (SimpleGraph.Hom.ofLE hle) (fun _ _ hab=>hab) h
end DeanK5
end M0
section M2
namespace DeanK5
open SimpleGraph
variable {V W : Type}
section Rc0
variable {G : SimpleGraph V}
def Rc0 (G : SimpleGraph V) (t : Finset V) (u v : V) : Prop :=
  ∃ p : G.Walk u v,∀ a∈p.support,a∈t
def Lk0 (G : SimpleGraph V) (t : Finset V) : Prop :=
  ∀ u∈t,∀ v∈t,Rc0 G t u v
theorem Rc0.refl {t : Finset V} {u : V} (hu : u∈t) : Rc0 G t u u :=
  ⟨Walk.nil,fun a ha=>by rw [Walk.mem_support_nil_iff] at ha;exact ha ▸ hu⟩
theorem Rc0.symm {t : Finset V} {u v : V} (h : Rc0 G t u v) : Rc0 G t v u:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨p.reverse,fun a ha=>hp a (by simpa using ha)⟩
theorem Rc0.trans {t : Finset V} {u v w : V} (h₁ : Rc0 G t u v) (h₂ : Rc0 G t v w) :
    Rc0 G t u w:=by
  obtain ⟨p,hp⟩:=h₁
  obtain ⟨q,hq⟩:=h₂
  refine ⟨p.append q,fun a ha=>?_⟩
  rcases (Walk.mem_support_append_iff p q).mp ha with ha|ha
  exacts [hp a ha,hq a ha]
theorem Rc0.adj {t : Finset V} {u v : V} (hu : u∈t) (hv : v∈t) (h : G.Adj u v) :
    Rc0 G t u v :=
  ⟨Walk.cons h Walk.nil,fun a ha=>by
    simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl|rfl <;> assumption⟩
theorem Rc0.mono {s t : Finset V} {u v : V} (hst : s⊆t) (h : Rc0 G s u v) :
    Rc0 G t u v:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨p,fun a ha=>hst (hp a ha)⟩
theorem Rc0.left_mem {t : Finset V} {u v : V} (h : Rc0 G t u v) : u∈t :=
  h.elim fun p hp=>hp u p.start_mem_support
theorem Rc0.right_mem {t : Finset V} {u v : V} (h : Rc0 G t u v) : v∈t :=
  h.elim fun p hp=>hp v p.end_mem_support
theorem qai3 {H : SimpleGraph W} (f : V→ W) {u v : V} (p : G.Walk u v)
    (hf : ∀ a∈p.support,∀ b∈p.support,G.Adj a b→ f a=f b∨H.Adj (f a) (f b)) :
    ∃ q : H.Walk (f u) (f v),∀ c∈q.support,∃ a∈p.support,f a=c:=by
  induction p with
  | nil=>exact ⟨Walk.nil,fun c hc =>
      ⟨_,Walk.start_mem_support _,(Walk.mem_support_nil_iff.mp hc).symm⟩⟩
  | @cons a b w h p ih =>
    obtain ⟨q,hq⟩:=ih fun x hx y hy hxy=>hf x (by simp [hx]) y (by simp [hy]) hxy
    have hq' : ∀ c∈q.support,∃ x∈(Walk.cons h p).support,f x=c:=fun c hc=>by
      obtain ⟨x,hx,rfl⟩:=hq c hc
      exact ⟨x,by simp [hx],rfl⟩
    rcases hf a (by simp) b (by simp) h with he|he
    · exact ⟨q.copy he.symm rfl,fun c hc=>hq' c (by simpa using hc)⟩
    · refine ⟨Walk.cons he q,fun c hc=>?_⟩
      rw [Walk.support_cons,List.mem_cons] at hc
      rcases hc with rfl|hc
      exacts [⟨a,by simp,rfl⟩,hq' c hc]
theorem Rc0.proj {H : SimpleGraph W} (f : V→ W) {s : Finset V}
    {t : Finset W} {u v : V}
    (hf : ∀ a∈s,∀ b∈s,G.Adj a b→ f a=f b∨H.Adj (f a) (f b))
    (hst : ∀ a∈s,f a∈t) (h : Rc0 G s u v) : Rc0 H t (f u) (f v):=by
  obtain ⟨p,hp⟩:=h
  obtain ⟨q,hq⟩:=qai3 (H:=H) f p fun a ha b hb=>hf a (hp a ha) b (hp b hb)
  refine ⟨q,fun c hc=>?_⟩
  obtain ⟨a,ha,rfl⟩:=hq c hc
  exact hst a (hp a ha)
theorem Rc0.map {H : SimpleGraph W} (f : G →g H) {s : Finset V}
    {t : Finset W} {u v : V} (hst : ∀ a∈s,f a∈t) (h : Rc0 G s u v) :
    Rc0 H t (f u) (f v) :=
  h.proj f (fun _ _ _ _ hab=>Or.inr (f.map_adj hab)) hst
theorem Rc0.mono_graph {H : SimpleGraph V} (hle : G≤ H) {t : Finset V} {u v : V}
    (h : Rc0 G t u v) : Rc0 H t u v:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨p.mapLe hle,fun a ha=>hp a (by simpa using ha)⟩
theorem qa4 {t : Finset V} (c : V) (h : ∀ v∈t,Rc0 G t c v) : Lk0 G t :=
  fun u hu v hv=>(h u hu).symm.trans (h v hv)
theorem Lk0.mono_graph {H : SimpleGraph V} (hle : G≤ H) {t : Finset V}
    (h : Lk0 G t) : Lk0 H t :=
  fun u hu v hv=>(h u hu v hv).mono_graph hle
theorem qg2 (t : Finset V) {u : V} (hu : u∈t) :
    ∃ R⊆t,u∈R∧(∀ a∈R,∀ d∈t,G.Adj a d→ d∈R)∧∀ a∈R,Rc0 G t u a:=by
  classical
  refine ⟨t.filter (Rc0 G t u),filter_subset _ _,
    mem_filter.mpr ⟨hu,Rc0.refl hu⟩,fun a ha d hd had=>?_,
    fun a ha=>(mem_filter.mp ha).2⟩
  have ha':=mem_filter.mp ha
  exact mem_filter.mpr ⟨hd,ha'.2.trans (Rc0.adj ha'.1 hd had)⟩
theorem qg6 {t : Finset V} (h : ¬ Lk0 G t) :
    ∃ R⊆t,R.Nonempty∧(∃ v∈t,v∉R)∧∀ a∈R,∀ d∈t,G.Adj a d→ d∈R:=by
  simp only [Lk0,not_forall] at h
  obtain ⟨u,hu,v,hv,huv⟩:=h
  obtain ⟨R,hRt,huR,hcl,hreach⟩:=qg2 (G:=G) t hu
  exact ⟨R,hRt,⟨u,huR⟩,⟨v,hv,fun hvR=>huv (hreach v hvR)⟩,hcl⟩
theorem qb9 {C : Finset V} {D : V→ Prop}
    (hC : ∀ c∈C,∀ w,G.Adj c w→ w∈C∨D w) :
    ∀ {u v : V} (p : G.Walk u v),u∈C→ (∀ a∈p.support,¬ D a) →
      ∀ a∈p.support,a∈C:=by
  intro u v p
  induction p with
  | nil =>
    intro hu _ a ha
    rw [Walk.mem_support_nil_iff] at ha
    exact ha ▸ hu
  | @cons a b c h p ih =>
    intro hu hD x hx
    have hb : b∈C:=(hC a hu b h).resolve_right (hD b (by simp))
    rw [Walk.support_cons,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact hu
    · exact ih hb (fun y hy=>hD y (by simp [hy])) x hx
theorem qv2 {H : SimpleGraph W} (f : G ↪g H) :
    ∀ {a b : W} (p : H.Walk a b) (u v : V),f u=a→ f v=b →
      (∀ c∈p.support,c∈Set.range f) →
      ∃ q : G.Walk u v,q.length=p.length∧q.support.map f=p.support:=by
  intro a b p
  induction p with
  | nil =>
    intro u v hu hv _
    obtain rfl : u=v:=f.injective (hu.trans hv.symm)
    exact ⟨Walk.nil,rfl,by simp [hu]⟩
  | @cons a c b h p ih =>
    intro u v hu hv hr
    obtain ⟨t,rfl⟩:=hr c (by simp)
    obtain ⟨q,hl,hs⟩:=ih t v rfl hv fun x hx=>hr x (by simp [hx])
    subst hu
    exact ⟨Walk.cons (f.map_adj_iff.mp h) q,by simp [hl],by simp [hs]⟩
theorem qe9 (S : V→ Prop) :
    ∀ {u v : V} (p : G.Walk u v),S v→ ∃ r,S r∧∃ q : G.Walk u r,
      (∀ t∈q.support,t∈p.support)∧(∀ t∈q.support,S t→ t=r) ∧
      (p.IsPath→ q.IsPath):=by
  classical
  intro u v p
  induction p with
  | nil=>exact fun hv=>⟨_,hv,Walk.nil,fun t ht=>ht,fun t ht _=>by simpa using ht,
      fun _=>Walk.IsPath.nil⟩
  | @cons a b c h p ih =>
    intro hc
    by_cases ha : S a
    · exact ⟨a,ha,Walk.nil,fun t ht=>by simp_all,fun t ht _=>by simpa using ht,
        fun _=>Walk.IsPath.nil⟩
    obtain ⟨r,hr,q,hq,hqS,hqp⟩:=ih hc
    refine ⟨r,hr,Walk.cons h q,fun t ht=>?_,fun t ht hS=>?_,fun hp=>?_⟩
    · rw [Walk.support_cons,List.mem_cons] at ht ⊢
      exact ht.imp_right (hq t)
    · rw [Walk.support_cons,List.mem_cons] at ht
      rcases ht with rfl|ht
      exacts [absurd hS ha,hqS t ht hS]
    · rw [Walk.cons_isPath_iff] at hp ⊢
      exact ⟨hqp hp.1,fun hm=>hp.2 (hq a hm)⟩
theorem qg3 {s : Finset V} (h : (G.induce (s : Set V)).Connected) :
    Lk0 G s:=by
  intro u hu v hv
  obtain ⟨p⟩:=h ⟨u,hu⟩ ⟨v,hv⟩
  let e : G.induce (s : Set V) ↪g G:=Embedding.induce _
  refine ⟨p.map e.toHom,fun a ha=>?_⟩
  have ha' : a∈(p.map e.toHom).support:=ha
  rw [Walk.support_map,List.mem_map] at ha'
  obtain ⟨b,-,rfl⟩:=ha'
  exact b.2
theorem qd1 {s : Finset V} (hne : s.Nonempty) (h : Lk0 G s) :
    (G.induce (s : Set V)).Connected:=by
  obtain ⟨c,hc⟩:=hne
  have key : ∀ v : (s : Set V),(G.induce (s : Set V)).Reachable ⟨c,hc⟩ v:=fun v=>by
    obtain ⟨p,hp⟩:=h c hc v.1 v.2
    exact ⟨p.induce _ fun a ha=>mem_coe.mpr (hp a ha)⟩
  have : Nonempty (s : Set V):=⟨⟨c,hc⟩⟩
  exact ⟨fun u v=>(key u).symm.trans (key v)⟩
end Rc0
section KConnBasics
variable {G : SimpleGraph V}
theorem qf8 [Fintype V] (h : 2 < Fintype.card V) (u v : V) : ∃ w,w≠u∧w≠v:=by
  classical
  obtain ⟨w,-,hw⟩:=exists_mem_notMem_of_card_lt_card (s:={u,v})
    (t:=univ) (by rw [card_univ];exact lt_of_le_of_lt card_le_two h)
  simp only [mem_insert,mem_singleton,not_or] at hw
  exact ⟨w,hw.1,hw.2⟩
theorem qy6 [Fintype V] {k₁ k₂ : ℕ} (hk : k₁≤ k₂) (h : Kc0 G k₂) : Kc0 G k₁ :=
  ⟨lt_of_le_of_lt hk h.1,fun S hS=>h.2 S (lt_of_lt_of_le hS hk)⟩
theorem kConn_iff_linked [Fintype V] [DecidableEq V] {k : ℕ} :
    Kc0 G k↔k < Fintype.card V∧∀ S : Finset V,S.card < k→ Lk0 G Sᶜ:=by
  refine and_congr_right fun hk=>forall_congr' fun S=>imp_congr_right fun hS=>?_
  have hcoe : ((Sᶜ : Finset V) : Set V)=(S : Set V)ᶜ:=coe_compl S
  constructor
  · intro h
    apply qg3
    rw [hcoe]
    exact h
  · intro h
    have hne : (Sᶜ : Finset V).Nonempty:=by
      by_contra hne
      rw [not_nonempty_iff_eq_empty,compl_eq_empty_iff] at hne
      rw [hne,card_univ] at hS
      omega
    rw [← hcoe]
    exact qd1 hne h
theorem kConn_two_iff [Fintype V] [DecidableEq V] :
    Kc0 G 2↔2 < Fintype.card V∧∀ w : V,Lk0 G (univ.erase w):=by
  rw [kConn_iff_linked]
  refine and_congr_right fun hc=>⟨fun h w=>?_,fun h S hS=>?_⟩
  · have:=h {w} (by simp)
    rwa [compl_singleton] at this
  · rcases (by omega : S.card=0∨S.card=1) with h0|h1
    · rw [card_eq_zero] at h0
      subst h0
      intro u _ v _
      obtain ⟨w,hwu,hwv⟩:=qf8 hc u v
      exact (h w u (by simp [hwu.symm]) v (by simp [hwv.symm])).mono (by simp)
    · obtain ⟨w,rfl⟩:=card_eq_one.mp h1
      rw [compl_singleton]
      exact h w
theorem kConn_one_iff [Fintype V] : Kc0 G 1↔1 < Fintype.card V∧G.Connected:=by
  classical
  rw [kConn_iff_linked]
  refine and_congr_right fun hc=>⟨fun h=>?_,fun h S hS=>?_⟩
  · have hl:=h ∅ (by simp)
    rw [compl_empty] at hl
    have : Nonempty V:=Fintype.card_pos_iff.mp (by omega)
    exact ⟨fun u v=>(hl u (by simp) v (by simp)).elim fun p _=>⟨p⟩⟩
  · rw [Nat.lt_one_iff,card_eq_zero] at hS
    subst hS
    intro u _ v _
    obtain ⟨p⟩:=h.preconnected u v
    exact ⟨p,by simp⟩
theorem qc7 [Fintype V] (h : Kc0 G 2) : G.Connected :=
  (kConn_one_iff.mp (qy6 (by norm_num) h)).2
theorem qe8 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (h : Kc0 G k) (v : V) : k≤ G.degree v:=by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hk,hl⟩:=kConn_iff_linked.mp h
  have hN : (G.neighborFinset v).card < k:=by rwa [card_neighborFinset_eq_degree]
  obtain ⟨w,-,hw⟩:=exists_mem_notMem_of_card_lt_card
    (s:=insert v (G.neighborFinset v)) (t:=univ)
    (by rw [card_univ];exact lt_of_le_of_lt (card_insert_le _ _) (by omega))
  rw [mem_insert,not_or] at hw
  obtain ⟨p,hp⟩:=hl _ hN v (by simp) w (mem_compl.mpr hw.2)
  cases p with
  | nil=>exact hw.1 rfl
  | cons ha q =>
    exact mem_compl.mp (hp _ (by simp)) ((G.mem_neighborFinset _ _).mpr ha)
theorem qq9 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (h : Kc0 G k) {Q U : Finset V} (hQ : Q.Nonempty) (hU : U.Nonempty) (hQU : Disjoint Q U)
    (hno : ∀ q∈Q,∀ u∈U,¬ G.Adj q u) :
    k≤ ((Q.biUnion fun q=>G.neighborFinset q)\Q).card:=by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q,hq⟩:=hQ
  obtain ⟨u,hu⟩:=hU
  have huS : u∈((Q.biUnion fun q=>G.neighborFinset q)\Q)ᶜ:=mem_compl.mpr fun hm=>by
    obtain ⟨q',hq',hadj⟩:=mem_biUnion.mp (mem_sdiff.mp hm).1
    exact hno q' hq' u hu ((G.mem_neighborFinset _ _).mp hadj)
  obtain ⟨p,hp⟩:=(kConn_iff_linked.mp h).2 _ hlt q
    (mem_compl.mpr fun hm=>(mem_sdiff.mp hm).2 hq) u huS
  have hC : ∀ c∈Q,∀ w,G.Adj c w→ w∈Q∨w∈(Q.biUnion fun q=>G.neighborFinset q)\Q :=
    fun c hc w hw=>by
      by_cases hwQ : w∈Q
      · exact Or.inl hwQ
      · exact Or.inr (mem_sdiff.mpr
          ⟨mem_biUnion.mpr ⟨c,hc,(G.mem_neighborFinset _ _).mpr hw⟩,hwQ⟩)
  have:=qb9 hC p hq (fun a ha=>mem_compl.mp (hp a ha)) u p.end_mem_support
  exact disjoint_left.mp hQU this hu
theorem ql8 (hG : G.Connected) {Q S : Finset V} (hQ : Q.Nonempty) (hS : S.Nonempty)
    (hQS : Disjoint Q S) (hcl : ∀ q∈Q,∀ w,G.Adj q w→ w∈Q∨w∈S) :
    ∃ q∈Q,∃ s∈S,G.Adj q s:=by
  obtain ⟨q,hq⟩:=hQ
  obtain ⟨s,hs⟩:=hS
  obtain ⟨p⟩:=hG.preconnected q s
  obtain ⟨d,-,hd1,hd2⟩ :=
    p.exists_boundary_dart (Q : Set V) hq fun h=>disjoint_left.mp hQS h hs
  exact ⟨d.fst,hd1,d.snd,(hcl _ hd1 _ d.adj).resolve_left hd2,d.adj⟩
end KConnBasics
section Adjoin
variable {G : SimpleGraph V}
def av0 (G : SimpleGraph V) (Z : Finset V) : SimpleGraph (Option V) where
  Adj a b:=match a,b with
    | some u,some v=>G.Adj u v
    | none,some v=>v∈Z
    | some u,none=>u∈Z
    | none,none=>False
  symm:=⟨by
    rintro (_|a) (_|b) h
    exacts [h,h,h,h.symm]⟩
  loopless:=⟨by
    rintro (_|a) h
    exacts [h,G.irrefl h]⟩
@[simp] theorem adjoin_adj_some {Z : Finset V} {u v : V} :
    (av0 G Z).Adj (some u) (some v)↔G.Adj u v:=Iff.rfl
@[simp] theorem adjoin_adj_none_some {Z : Finset V} {v : V} :
    (av0 G Z).Adj none (some v)↔v∈Z:=Iff.rfl
@[simp] theorem adjoin_adj_some_none {Z : Finset V} {v : V} :
    (av0 G Z).Adj (some v) none↔v∈Z:=Iff.rfl
@[simp] theorem adjoin_not_adj_none {Z : Finset V} : ¬ (av0 G Z).Adj none none:=id
instance [DecidableEq V] [DecidableRel G.Adj] (Z : Finset V) :
    DecidableRel (av0 G Z).Adj:=fun a b =>
  match a,b with
  | some u,some v=>inferInstanceAs (Decidable (G.Adj u v))
  | none,some v=>inferInstanceAs (Decidable (v∈Z))
  | some u,none=>inferInstanceAs (Decidable (u∈Z))
  | none,none=>inferInstanceAs (Decidable False)
def qab2 (G : SimpleGraph V) (Z : Finset V) : G ↪g av0 G Z where
  toFun:=some
  inj':=Option.some_injective V
  map_rel_iff':=Iff.rfl
@[simp] theorem coe_someEmb {Z : Finset V} : ⇑(qab2 G Z)=some:=rfl
theorem qi2 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (Z : Finset V)
    (v : V) : (av0 G Z).degree (some v)=G.degree v+if v∈Z then 1 else 0:=by
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,
    neighborFinset_eq_filter,neighborFinset_eq_filter,card_filter,card_filter,
    Fintype.sum_option]
  simp [add_comm]
end Adjoin
section Induced
variable {G : SimpleGraph V}
theorem qg8 [DecidableEq V] (s : Finset V) (hc : 2 < s.card)
    (h : ∀ w∈s,Lk0 G (s.erase w)) : Kc0 (G.induce (s : Set V)) 2:=by
  classical
  refine kConn_two_iff.mpr ⟨by simpa using hc,fun w u hu v hv=>?_⟩
  obtain ⟨p,hp⟩:=h w.1 w.2 u.1
    (mem_erase.mpr ⟨fun h'=>ne_of_mem_erase hu (Subtype.ext h'),u.2⟩) v.1
    (mem_erase.mpr ⟨fun h'=>ne_of_mem_erase hv (Subtype.ext h'),v.2⟩)
  have hps : ∀ a∈p.support,a∈(s : Set V):=fun a ha =>
    mem_coe.mpr (mem_of_mem_erase (hp a ha))
  refine ⟨p.induce _ hps,fun a ha=>?_⟩
  have ha' : a∈(p.induce _ hps).support:=ha
  rw [Walk.support_induce,List.mem_attachWith] at ha'
  exact mem_erase.mpr
    ⟨fun h'=>ne_of_mem_erase (hp _ ha') (congrArg Subtype.val h'),mem_univ _⟩
theorem qac1 (s : Set V) {x y : V} (hx : x∈s) (hy : y∈s) :
    (G ⊔ edge x y).induce s=G.induce s ⊔ edge ⟨x,hx⟩ ⟨y,hy⟩:=by
  ext a b
  simp [edge_adj,Subtype.ext_iff]
theorem qb4 [DecidableEq V] {s : Finset V} {x y : V} (hxy : x≠y)
    (hc : 2 < s.card) (h : ∀ w∈s,Lk0 (G ⊔ edge x y) (s.erase w)) (hx : x∈s)
    (hy : y∈s) : Rt0 (G.induce (s : Set V)) ⟨x,hx⟩ ⟨y,hy⟩ :=
  ⟨fun h'=>hxy (congrArg Subtype.val h'),by
    rw [← qac1]
    exact qg8 s hc h⟩
def de0 (G : SimpleGraph V) (u v : V) : SimpleGraph V:=G\edge u v
theorem rooted_delEdge_iff [Fintype V] {x y : V} : Rt0 (de0 G x y) x y↔Rt0 G x y:=by
  unfold Rt0 de0
  rw [sdiff_sup_self]
theorem qe3 {x y : V} {t : Finset V} {u v : V} (hx : x∉t∨y∉t)
    (h : Rc0 (G ⊔ edge x y) t u v) : Rc0 G t u v :=
  h.proj (H:=G) id (fun a ha b hb hab=>by
    simp only [sup_adj,edge_adj] at hab
    rcases hab with hab|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,-⟩
    · exact Or.inr hab
    · exact (hx.elim (fun h=>h ha) (fun h=>h hb)).elim
    · exact (hx.elim (fun h=>h hb) (fun h=>h ha)).elim) (fun a ha=>ha)
theorem qu9 [Fintype V] [DecidableEq V] {x y : V} (h : Rt0 G x y) :
    G.Connected:=by
  obtain ⟨hc,hl⟩:=kConn_two_iff.mp h.2
  have hx : ∀ a,a≠y→ G.Reachable a x:=fun a ha =>
    (qe3 (Or.inr (notMem_erase y _))
      (hl y a (by simp [ha]) x (by simp [h.1]))).elim fun p _=>⟨p⟩
  have hy : ∀ a,a≠x→ G.Reachable a y:=fun a ha =>
    (qe3 (Or.inl (notMem_erase x _))
      (hl x a (by simp [ha]) y (by simp [h.1.symm]))).elim fun p _=>⟨p⟩
  obtain ⟨t,htx,hty⟩:=qf8 hc x y
  have hxy : G.Reachable x y:=(hx t hty).symm.trans (hy t htx)
  have : Nonempty V:=⟨x⟩
  have hall : ∀ a,G.Reachable a x:=fun a =>
    if hay : a=y then hay ▸ hxy.symm else hx a hay
  exact ⟨fun a b=>(hall a).trans (hall b).symm⟩
end Induced
section EndBlocks
variable {G : SimpleGraph V}
def Ieb0 (G : SimpleGraph V) (B : Finset V) (b : V) : Prop :=
  b∈B∧2≤ B.card∧(∀ v∈B,v≠b→ ∀ w,G.Adj v w→ w∈B) ∧
    (2=B.card∨Kc0 (G.induce (B : Set V)) 2)
theorem qc8 [DecidableEq V] :
    ∀ (C : Finset V) (b : V),b∉C→ C.Nonempty →
      (∀ c∈C,∀ w,G.Adj c w→ w∈C∨w=b) →
      ∃ B b',Ieb0 G B b'∧B.erase b'⊆C∧b'∈insert b C:=by
  intro C
  induction C using strongInduction with
  | H C ih =>
  intro b hb hne hcl
  have hBc : (insert b C).card=C.card+1:=card_insert_of_notMem hb
  have hC1 : 1≤ C.card:=hne.card_pos
  by_cases hgood : ∀ w∈insert b C,Lk0 G ((insert b C).erase w)
  · refine ⟨insert b C,b,⟨mem_insert_self b C,by omega,fun v hv hvb w hw=>?_,?_⟩,
      by rw [erase_insert hb],mem_insert_self b C⟩
    · rcases hcl v ((mem_insert.mp hv).resolve_left hvb) w hw with h'|rfl
      exacts [mem_insert_of_mem h',mem_insert_self _ _]
    · by_cases h2 : C.card=1
      · exact Or.inl (by omega)
      · exact Or.inr (qg8 _ (by omega) hgood)
  simp only [not_forall] at hgood
  obtain ⟨w,hw,hbad⟩:=hgood
  obtain ⟨R,hRs,hRne,⟨v,hvs,hvR⟩,hRcl⟩:=qg6 hbad
  have hmem : ∀ a∈(insert b C).erase w,a≠b→ a∈C:=fun a ha hab =>
    (mem_insert.mp (mem_of_mem_erase ha)).resolve_left hab
  have hnb : ∀ c∈C,∀ d,G.Adj c d→ d≠w→ d∈(insert b C).erase w:=fun c hc d hd hdw =>
    mem_erase.mpr ⟨hdw,by
      rcases hcl c hc d hd with h'|rfl
      exacts [mem_insert_of_mem h',mem_insert_self _ _]⟩
  suffices key : ∃ P ⊂ C,w∉P∧P.Nonempty∧∀ c∈P,∀ d,G.Adj c d→ d∈P∨d=w by
    obtain ⟨P,hPC,hwP,hPne,hPcl⟩:=key
    obtain ⟨B,b',hB,hsub,hb'⟩:=ih P hPC w hwP hPne hPcl
    refine ⟨B,b',hB,hsub.trans hPC.subset,?_⟩
    rcases mem_insert.mp hb' with rfl|h'
    exacts [hw,mem_insert_of_mem (hPC.subset h')]
  by_cases hbR : b∈R
  · have hwb : w≠b:=by
      rintro rfl
      exact notMem_erase w _ (hRs hbR)
    have hsub : (insert b C).erase w\R⊆C:=fun a ha=>hmem a (mem_sdiff.mp ha).1
      fun h'=>(mem_sdiff.mp ha).2 (h' ▸ hbR)
    refine ⟨_,(ssubset_iff_of_subset hsub).mpr ⟨w,hmem' hw hwb,fun h' =>
      notMem_erase w _ (mem_sdiff.mp h').1⟩,fun h' =>
      notMem_erase w _ (mem_sdiff.mp h').1,⟨v,mem_sdiff.mpr ⟨hvs,hvR⟩⟩,
      fun c hc d hd=>?_⟩
    by_cases hdw : d=w
    · exact Or.inr hdw
    · refine Or.inl (mem_sdiff.mpr ⟨hnb c (hsub hc) d hd hdw,fun hdR=>?_⟩)
      exact (mem_sdiff.mp hc).2 (hRcl d hdR c (mem_sdiff.mp hc).1 hd.symm)
  · have hsub : R⊆C:=fun a ha=>hmem a (hRs ha) fun h'=>hbR (h' ▸ ha)
    have hout : ∃ a∈C,a∉R:=by
      by_cases hwb : w=b
      · refine ⟨v,hmem v hvs ?_,hvR⟩
        subst hwb
        rintro rfl
        exact notMem_erase _ _ hvs
      · exact ⟨w,hmem' hw hwb,fun h'=>notMem_erase w _ (hRs h')⟩
    refine ⟨R,(ssubset_iff_of_subset hsub).mpr hout,
      fun h'=>notMem_erase w _ (hRs h'),hRne,fun c hc d hd=>?_⟩
    by_cases hdw : d=w
    · exact Or.inr hdw
    · exact Or.inl (hRcl c hc d (hnb c (hsub hc) d hd hdw) hd)
where
  hmem' {C : Finset V} {b w : V} (hw : w∈insert b C) (hwb : w≠b) : w∈C :=
    (mem_insert.mp hw).resolve_left hwb
end EndBlocks
section RootedSides
variable {G : SimpleGraph V}
def qar6 (G : SimpleGraph V) (b : V) : Prop :=
  ∃ u v,u≠b∧v≠b∧∀ p : G.Walk u v,b∈p.support
theorem qh7 [Fintype V] [DecidableEq V] (hc : 2 < Fintype.card V)
    (h : ¬ Kc0 G 2) : ∃ b,qar6 G b:=by
  by_contra hno
  refine h (kConn_two_iff.mpr ⟨hc,fun w u hu v hv=>?_⟩)
  by_contra hr
  refine hno ⟨w,u,v,ne_of_mem_erase hu,ne_of_mem_erase hv,fun p=>?_⟩
  by_contra hp
  exact hr ⟨p,fun a ha=>mem_erase.mpr ⟨fun h'=>hp (h' ▸ ha),mem_univ a⟩⟩
theorem qq0 [Fintype V] [DecidableEq V] {x y b : V} (h : Rt0 G x y)
    (hbx : b≠x) (hby : b≠y) {C : Finset V} (hxC : x∈C) (hyC : y∉C) (hbC : b∉C)
    (hcl : ∀ c∈C,∀ w,G.Adj c w→ w∈C∨w=b) (hlink : Lk0 G C) (hC : C≠{x})
    (hx : x∈insert b C) (hb : b∈insert b C) :
    Rt0 (G.induce ((insert b C : Finset V) : Set V)) ⟨x,hx⟩ ⟨b,hb⟩:=by
  obtain ⟨-,hl⟩:=kConn_two_iff.mp h.2
  have hcard : 2 < (insert b C).card:=by
    rw [card_insert_of_notMem hbC]
    have : 1 < C.card:=by
      by_contra h'
      exact hC (eq_singleton_iff_unique_mem.mpr
        ⟨hxC,fun a ha=>card_le_one.mp (by omega) a ha x hxC⟩)
    omega
  have hyB : y∉insert b C:=by simp [hby.symm,hyC]
  have key : ∀ a d,G.Adj a d→ a∈insert b C→ d∉insert b C→ a=b:=fun a d had ha hd=>by
    rcases mem_insert.mp ha with rfl|haC
    · rfl
    · rcases hcl a haC d had with h'|rfl
      · exact absurd (mem_insert_of_mem h') hd
      · exact absurd (mem_insert_self _ _) hd
  refine qb4 hbx.symm hcard (fun w hw=>?_) hx hb
  by_cases hwb : w=b
  · subst hwb
    rw [erase_insert hbC]
    exact hlink.mono_graph le_sup_left
  refine qa4 b fun v hv=>?_
  have hr:=hl w b (by simp [Ne.symm hwb]) v (by simp [ne_of_mem_erase hv])
  have hπ:=hr.proj (H:=G ⊔ edge x b) (t:=(insert b C).erase w)
    (fun a=>if a∈insert b C then a else b)
    (fun a _ d _ had=>?_) (fun a ha=>?_)
  · rwa [if_pos (mem_insert_self b C),if_pos (mem_of_mem_erase hv)] at hπ
  · simp only [sup_adj,edge_adj] at had
    rcases had with had|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,-⟩
    · split_ifs with ha hd hd
      · exact Or.inr (Or.inl had)
      · exact Or.inl (key a d had ha hd)
      · exact Or.inl (key d a had.symm hd ha).symm
      · exact Or.inl rfl
    · rw [if_pos hx,if_neg hyB]
      exact Or.inr (Or.inr (by simp [edge_adj,hbx,hbx.symm]))
    · rw [if_pos hx,if_neg hyB]
      exact Or.inr (Or.inr (by simp [edge_adj,hbx,hbx.symm]))
  · split_ifs with ha'
    · exact mem_erase.mpr ⟨ne_of_mem_erase ha,ha'⟩
    · exact mem_erase.mpr ⟨Ne.symm hwb,mem_insert_self b C⟩
theorem qm4 [Fintype V] [DecidableEq V] {x y b : V} (h : Rt0 G x y)
    (hb : qar6 G b) :
    b≠x∧b≠y∧∃ Cx Cy : Finset V,x∈Cx∧y∈Cy∧b∉Cx∧b∉Cy ∧
      Disjoint Cx Cy∧(∀ a,a≠b→ a∈Cx∨a∈Cy) ∧
      (∀ c∈Cx,∀ w,G.Adj c w→ w∈Cx∨w=b) ∧
      (∀ c∈Cy,∀ w,G.Adj c w→ w∈Cy∨w=b)∧Lk0 G Cx∧Lk0 G Cy ∧
      (Cx={x}∨∀ (h₁ : x∈insert b Cx) (h₂ : b∈insert b Cx),
        Rt0 (G.induce ((insert b Cx : Finset V) : Set V)) ⟨x,h₁⟩ ⟨b,h₂⟩) ∧
      (Cy={y}∨∀ (h₁ : b∈insert b Cy) (h₂ : y∈insert b Cy),
        Rt0 (G.induce ((insert b Cy : Finset V) : Set V)) ⟨b,h₁⟩ ⟨y,h₂⟩):=by
  classical
  obtain ⟨u₀,v₀,hu₀,hv₀,hsep⟩:=hb
  obtain ⟨-,hl⟩:=kConn_two_iff.mp h.2
  set t:=univ.erase b with ht
  have hmt : ∀ a,a≠b→ a∈t:=fun a ha=>mem_erase.mpr ⟨ha,mem_univ a⟩
  have hsep' : ¬ Rc0 G t u₀ v₀:=fun ⟨p,hp⟩=>notMem_erase b _ (hp b (hsep p))
  have hbx : b≠x:=by
    rintro rfl
    exact hsep' (qe3 (Or.inl (notMem_erase _ _))
      (hl b u₀ (hmt _ hu₀) v₀ (hmt _ hv₀)))
  have hby : b≠y:=by
    rintro rfl
    exact hsep' (qe3 (Or.inr (notMem_erase _ _))
      (hl b u₀ (hmt _ hu₀) v₀ (hmt _ hv₀)))
  have hxy_or : ∀ a∈t,Rc0 G t a x∨Rc0 G t a y:=fun a ha=>by
    obtain ⟨p,hp⟩:=hl b a ha x (hmt _ hbx.symm)
    obtain ⟨r,hr,q,hqs,hqS,-⟩:=qe9 (fun z=>z=x∨z=y) p (Or.inl rfl)
    obtain ⟨q',hq'⟩:=qai3 (H:=G) id q fun a' ha' d' hd' had=>by
      simp only [sup_adj] at had
      rcases had with had|had
      · exact Or.inr had
      · rw [edge_adj] at had
        obtain ⟨hh,-⟩:=had
        have h1:=hqS a' ha' (by rcases hh with ⟨rfl,-⟩|⟨rfl,-⟩ <;> simp)
        have h2:=hqS d' hd' (by rcases hh with ⟨-,rfl⟩|⟨-,rfl⟩ <;> simp)
        exact Or.inl (h1.trans h2.symm)
    have hreach : Rc0 G t a r:=⟨q',fun z hz=>by
      obtain ⟨z',hz',rfl⟩:=hq' z hz
      exact hp z' (hqs z' hz')⟩
    rcases hr with rfl|rfl
    exacts [Or.inl hreach,Or.inr hreach]
  have hnxy : ¬ Rc0 G t x y:=fun hxy=>hsep' (by
    have hx' : ∀ a∈t,Rc0 G t a x:=fun a ha =>
      (hxy_or a ha).elim id fun h'=>h'.trans hxy.symm
    exact (hx' u₀ (hmt _ hu₀)).trans (hx' v₀ (hmt _ hv₀)).symm)
  have side : ∀ r,r≠b→ r∈t.filter (Rc0 G t r)∧b∉t.filter (Rc0 G t r) ∧
      (∀ c∈t.filter (Rc0 G t r),∀ w,G.Adj c w→ w∈t.filter (Rc0 G t r)∨w=b) ∧
      Lk0 G (t.filter (Rc0 G t r)):=by
    intro r hrb
    set C:=t.filter (Rc0 G t r) with hC
    have hrC : r∈C:=mem_filter.mpr ⟨hmt _ hrb,Rc0.refl (hmt _ hrb)⟩
    have hcl : ∀ c∈C,∀ w,G.Adj c w→ w∈C∨w=b:=fun c hc w hw=>by
      by_cases hwb : w=b
      · exact Or.inr hwb
      · have hc':=mem_filter.mp hc
        exact Or.inl (mem_filter.mpr
          ⟨hmt _ hwb,hc'.2.trans (Rc0.adj hc'.1 (hmt _ hwb) hw)⟩)
    refine ⟨hrC,fun h'=>notMem_erase b _ (mem_filter.mp h').1,hcl,
      qa4 r fun a ha=>?_⟩
    obtain ⟨p,hp⟩:=(mem_filter.mp ha).2
    exact ⟨p,qb9 (D:=(·=b)) hcl p hrC
      (fun z hz hzb=>notMem_erase b _ (hzb ▸ hp z hz))⟩
  obtain ⟨hxC,hbCx,hclx,hlx⟩:=side x hbx.symm
  obtain ⟨hyC,hbCy,hcly,hly⟩:=side y hby.symm
  have hdisj : Disjoint (t.filter (Rc0 G t x)) (t.filter (Rc0 G t y)) :=
    disjoint_left.mpr fun a hax hay =>
      hnxy ((mem_filter.mp hax).2.trans (mem_filter.mp hay).2.symm)
  refine ⟨hbx,hby,_,_,hxC,hyC,hbCx,hbCy,hdisj,fun a hab=>?_,hclx,hcly,hlx,hly,
    ?_,?_⟩
  · rcases hxy_or a (hmt _ hab) with h'|h'
    · exact Or.inl (mem_filter.mpr ⟨hmt _ hab,h'.symm⟩)
    · exact Or.inr (mem_filter.mpr ⟨hmt _ hab,h'.symm⟩)
  · by_cases hCx : t.filter (Rc0 G t x)={x}
    · exact Or.inl hCx
    · exact Or.inr fun h₁ h₂=>qq0 h hbx hby hxC
        (disjoint_right.mp hdisj hyC) hbCx hclx hlx hCx h₁ h₂
  · by_cases hCy : t.filter (Rc0 G t y)={y}
    · exact Or.inl hCy
    · exact Or.inr fun h₁ h₂=>qo4 (qq0 (qo4 h) hby hbx hyC
        (disjoint_left.mp hdisj hxC) hbCy hcly hly hCy h₂ h₁)
end RootedSides
section Boundary
variable {Q : SimpleGraph W} {A₁ A₂ : Finset W}
theorem qa8 (i : Fin 2) : i=0∨i=1:=by
  revert i
  decide
def qm8 (A₁ A₂ : Finset W) (i : Fin 2) : Finset W:=if i=0 then A₁ else A₂
@[simp] theorem rootSet_zero : qm8 A₁ A₂ 0=A₁:=by simp [qm8]
@[simp] theorem rootSet_one : qm8 A₁ A₂ 1=A₂:=by simp [qm8]
def bg0 (Q : SimpleGraph W) (A₁ A₂ : Finset W) : SimpleGraph (Fin 2 ⊕ W) where
  Adj a b:=match a,b with
    | Sum.inr u,Sum.inr v=>Q.Adj u v
    | Sum.inl i,Sum.inr u=>u∈qm8 A₁ A₂ i
    | Sum.inr u,Sum.inl i=>u∈qm8 A₁ A₂ i
    | Sum.inl _,Sum.inl _=>False
  symm:=⟨by
    rintro (i|u) (j|v) h
    exacts [h,h,h,h.symm]⟩
  loopless:=⟨by
    rintro (i|u) h
    exacts [h,Q.irrefl h]⟩
@[simp] theorem bnd_adj_inr {u v : W} :
    (bg0 Q A₁ A₂).Adj (Sum.inr u) (Sum.inr v)↔Q.Adj u v:=Iff.rfl
@[simp] theorem bnd_adj_inl_inr {i : Fin 2} {u : W} :
    (bg0 Q A₁ A₂).Adj (Sum.inl i) (Sum.inr u)↔u∈qm8 A₁ A₂ i:=Iff.rfl
@[simp] theorem bnd_adj_inr_inl {i : Fin 2} {u : W} :
    (bg0 Q A₁ A₂).Adj (Sum.inr u) (Sum.inl i)↔u∈qm8 A₁ A₂ i:=Iff.rfl
@[simp] theorem bnd_not_adj_inl {i j : Fin 2} :
    ¬ (bg0 Q A₁ A₂).Adj (Sum.inl i) (Sum.inl j):=id
end Boundary
section Contract
variable {G : SimpleGraph V}
theorem qf4 {Z : Finset V} {v : V} {p : (av0 G Z).Walk none (some v)}
    (hp : p.IsPath) :
    ∃ a∈Z,∃ m : G.Walk a v,m.IsPath∧p.length=m.length+1 ∧
      p.support=none :: m.support.map some:=by
  cases p with
  | @cons _ c _ h q =>
    rw [Walk.cons_isPath_iff] at hp
    cases c with
    | none=>exact absurd h adjoin_not_adj_none
    | some a =>
      obtain ⟨m,hl,hs⟩:=qv2 (qab2 G Z) q a v rfl rfl fun c hc=>by
        cases c with
        | none=>exact absurd hc hp.2
        | some c=>exact ⟨c,rfl⟩
      have hs' : m.support.map some=q.support:=by simpa using hs
      refine ⟨a,h,m,?_,by simp [hl],by simp [hs']⟩
      have hnd:=hp.1.support_nodup
      rw [← hs'] at hnd
      exact Walk.IsPath.mk' (hnd.of_map _)
end Contract
section Links
variable {G : SimpleGraph V}
theorem qd2 {u v : V} (p : G.Walk u v) (h : u≠v) : 0 < p.length :=
  Nat.pos_of_ne_zero fun h0=>h (Walk.eq_of_length_eq_zero h0)
end Links
end DeanK5
end M2
section M6
namespace DeanK5
open SimpleGraph
variable {V : Type} {B : SimpleGraph V}
private structure Ep0 (B : SimpleGraph V) (x y : V) (S : Set V) where
  walk : B.Walk x y
  isPath : walk.IsPath
  inside : ∀ v∈walk.support,v∈S
private def Ep0.attach {x y u v : V} {S : Set V} (P : Ep0 B x y S)
    (hu : B.Adj u x) (hv : B.Adj y v) (huS : u∉S) (hvS : v∉S) (hne : u≠v) :
    Ep0 B u v (insert u (insert v S)) where
  walk:=(Walk.cons hu P.walk).concat hv
  isPath:=by
    refine (qn6
      (qf0 hu P.isPath (fun h=>huS (P.inside _ h))).1 hv ?_).1
    simp only [Walk.support_cons,List.mem_cons,not_or]
    exact ⟨hne.symm,fun h=>hvS (P.inside _ h)⟩
  inside:=by
    intro z hz
    simp only [Walk.support_concat,Walk.support_cons,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hz
    exact hz.elim (fun h=>h.elim Or.inl (fun h=>Or.inr (Or.inr (P.inside _ h))))
      (fun h=>Or.inr (Or.inl h))
end DeanK5
end M6
section M8
namespace DeanK5
open SimpleGraph
def Ch0 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (z : Option V) (q : ℕ) : Prop :=
  1≤ q∧Rt0 G x y ∧
  (∃ v : V,v≠x∧v≠y∧z≠some v) ∧
  (∀ v : V,v≠x→ v≠y→ z≠some v→ q+1≤ G.degree v)
def Cb0 (N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (z : Option V) (q : ℕ),
    True→ Fintype.card V+G.edgeFinset.card < N →
    Ch0 G x y z q→ Adm0 G x y q
def Ca0 (q N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (z : Option V),Fintype.card V+G.edgeFinset.card < N →
    Ch0 G x y z q→ Adm0 G x y q
theorem Ca0.mono {q N M : ℕ} (h : Ca0 q N) (hM : M≤ N) : Ca0 q M:=by
  intro V _ _ G _ x y z hlt hH
  exact h V G x y z (by omega) hH
theorem Cb0.toAt {N q : ℕ} (h : Cb0 N) (hq : True) : Ca0 q N:=by
  intro V _ _ G _ x y z hlt hH
  exact h V G x y z q hq hlt hH
variable {V W : Type}
theorem qu8 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {z : Option V} {q : ℕ} (h : Ch0 G x y z q) : Ch0 G y x z q :=
  ⟨h.1,qo4 h.2.1,h.2.2.1.imp fun _ hv=>⟨hv.2.1,hv.1,hv.2.2⟩,
    fun v h1 h2 h3=>h.2.2.2 v h2 h1 h3⟩
namespace Cb
section Generic
variable {G : SimpleGraph V}
theorem qh0 {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (f : W→ V) (hf : Function.Injective f) (hadj : ∀ a b,H.Adj a b→ G.Adj (f a) (f b)) :
    H.edgeFinset.card≤ G.edgeFinset.card:=by
  refine card_le_card_of_injOn (Sym2.map f) (fun e he=>?_)
    (Sym2.map.injective hf).injOn
  revert he
  refine Sym2.ind (fun a b=>?_) e
  intro he
  simp only [mem_coe,mem_edgeFinset,mem_edgeSet] at he ⊢
  exact hadj a b he
theorem card_edge_le_of_proj {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (π : V→ W) (h : ∀ a b,H.Adj a b→ ∃ u v,G.Adj u v∧π u=a∧π v=b) :
    H.edgeFinset.card≤ G.edgeFinset.card:=by
  classical
  refine le_trans (card_le_card fun e he=>?_)
    (card_image_le (s:=G.edgeFinset) (f:=Sym2.map π))
  revert he
  refine Sym2.ind (fun a b=>?_) e
  intro he
  rw [mem_edgeFinset,mem_edgeSet] at he
  obtain ⟨u,v,huv,rfl,rfl⟩:=h a b he
  exact mem_image.mpr ⟨s(u,v),by rwa [mem_edgeFinset,mem_edgeSet],rfl⟩
theorem qj6 {H : SimpleGraph W} {v : V} {w : W} [Fintype (G.neighborSet v)]
    [Fintype (H.neighborSet w)] (g : V→ W) (hg : ∀ u,G.Adj v u→ H.Adj w (g u))
    (hinj : ∀ u₁ u₂,G.Adj v u₁→ G.Adj v u₂→ g u₁=g u₂→ u₁=u₂) :
    G.degree v≤ H.degree w:=by
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn g (fun u hu=>?_) (fun u₁ h₁ u₂ h₂ h=>?_)
  · simp only [mem_coe,mem_neighborFinset] at hu ⊢
    exact hg u hu
  · simp only [mem_coe,mem_neighborFinset] at h₁ h₂
    exact hinj u₁ u₂ h₁ h₂ h
theorem qo9 [DecidableEq V] (s : Finset V) {u : V} (hu : u∈s)
    (hcl : ∀ w,G.Adj u w→ w∈s) [Fintype (G.neighborSet u)]
    [Fintype ((G.induce (s : Set V)).neighborSet ⟨u,hu⟩)] :
    G.degree u≤ (G.induce (s : Set V)).degree ⟨u,hu⟩ :=
  qj6 (fun w=>if h : w∈s then ⟨w,h⟩ else ⟨u,hu⟩)
    (fun w hw=>by simp only [dif_pos (hcl w hw)];exact hw)
    (fun w₁ w₂ h₁ h₂ h=>by
      simp only [dif_pos (hcl w₁ h₁),dif_pos (hcl w₂ h₂),Subtype.mk.injEq] at h
      exact h)
theorem qs9 {a b v : V} [Fintype (G.neighborSet v)]
    [Fintype ((de0 G a b).neighborSet v)] (hva : v≠a) (hvb : v≠b) :
    G.degree v≤ (de0 G a b).degree v :=
  qj6 id (fun w hw=>by
    simp only [de0,sdiff_adj,edge_adj,id]
    refine ⟨hw,?_⟩
    rintro ⟨⟨h,-⟩|⟨h,-⟩,-⟩
    exacts [hva h,hvb h]) (fun _ _ _ _ h=>h)
theorem qj8 {a b : V} [Fintype G.edgeSet] [Fintype (de0 G a b).edgeSet]
    (h : G.Adj a b) : (de0 G a b).edgeFinset.card < G.edgeFinset.card:=by
  refine card_lt_card (edgeFinset_ssubset_edgeFinset.mpr
    (lt_of_le_of_ne sdiff_le fun he=>?_))
  have h' : (de0 G a b).Adj a b:=by rw [he];exact h
  simp [de0,edge_adj,h.ne] at h'
theorem qaa6 [Fintype V] [DecidableEq V] {H : SimpleGraph V} (hle : G≤ H)
    {k : ℕ} (h : Kc0 G k) : Kc0 H k:=by
  obtain ⟨hk,hl⟩:=kConn_iff_linked.mp h
  exact kConn_iff_linked.mpr ⟨hk,fun S hS=>(hl S hS).mono_graph hle⟩
theorem card_lt_of_notMem [Fintype V] {s : Finset V} {a : V} (h : a∉s) :
    s.card < Fintype.card V:=by
  rw [← card_univ]
  exact card_lt_card ⟨subset_univ _,fun h'=>h (h' (mem_univ a))⟩
theorem exists_pull {ι : W→ V} (hι : Function.Injective ι) (z : Option V) :
    ∃ z' : Option W,∀ w,z'=some w↔z=some (ι w):=by
  by_cases h : ∃ w,z=some (ι w)
  · obtain ⟨w₀,hw₀⟩:=h
    refine ⟨some w₀,fun w=>⟨fun h'=>?_,fun h'=>?_⟩⟩
    · rw [Option.some.inj h'] at hw₀
      exact hw₀
    · rw [hw₀,Option.some.injEq] at h'
      rw [hι h']
  · exact ⟨none,fun w=>⟨fun h'=>absurd h' (by simp),fun h'=>absurd ⟨w,h'⟩ h⟩⟩
theorem map_some_iff {o : Option W} {a : W} : o.map some=some (some a)↔o=some a:=by
  cases o <;> simp
theorem qaj1 [Fintype V] [DecidableEq V] (z : Option V) (a b c : V)
    (h : 4 < Fintype.card V) : ∃ v,v≠a∧v≠b∧v≠c∧z≠some v:=by
  have key : ∀ s : Finset V,s.card≤ 4→ ∃ v,v∉s:=fun s hs=>by
    obtain ⟨v,-,hv⟩:=exists_mem_notMem_of_card_lt_card (s:=s) (t:=univ)
      (by rw [card_univ];omega)
    exact ⟨v,hv⟩
  cases z with
  | none =>
    obtain ⟨v,hv⟩:=key {a,b,c} (card_le_three.trans (by norm_num))
    simp only [mem_insert,mem_singleton,not_or] at hv
    exact ⟨v,hv.1,hv.2.1,hv.2.2,by simp⟩
  | some w =>
    obtain ⟨v,hv⟩:=key {a,b,c,w} card_le_four
    simp only [mem_insert,mem_singleton,not_or] at hv
    exact ⟨v,hv.1,hv.2.1,hv.2.2.1,fun h=>hv.2.2.2 (Option.some.inj h).symm⟩
theorem qr5 {a b u w : V} (h : (G ⊔ edge a b).Adj u w)
    (hn : ¬ (u=a∧w=b∨u=b∧w=a)) : G.Adj u w:=by
  rw [sup_adj,edge_adj] at h
  exact h.resolve_right fun h'=>hn h'.1
theorem exists_adj_ne [Fintype V] [DecidableEq V] (hK : Kc0 G 2) (u b : V) :
    ∃ w,G.Adj u w∧w≠b:=by
  classical
  have h:=qe8 hK u
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨w,hw,hwb⟩:=exists_mem_ne (by omega : 1 < (G.neighborFinset u).card) b
  exact ⟨w,(mem_neighborFinset _ _ _).mp hw,hwb⟩
theorem qr3 [Fintype V] [DecidableEq V] (hK : Kc0 G 2) {w r u : V} {R : Finset V}
    (hr : r∈R) (hu : u∉R) (hrw : r≠w) (huw : u≠w) :
    ∃ c∈R,∃ d,d∉R∧d≠w∧G.Adj c d:=by
  obtain ⟨p,hp⟩:=(kConn_two_iff.mp hK).2 w r (by simp [hrw]) u (by simp [huw])
  obtain ⟨d,hd,h1,h2⟩:=p.exists_boundary_dart (R : Set V) hr hu
  exact ⟨d.fst,h1,d.snd,h2,
    ne_of_mem_erase (hp _ (p.dart_snd_mem_support_of_mem_darts hd)),d.adj⟩
theorem qal1 (t : Finset V) {u : V} (hu : u∈t) :
    ∃ R⊆t,u∈R∧(∀ a∈R,∀ d,G.Adj a d→ d∈R∨d∉t)∧Lk0 G R:=by
  obtain ⟨R,hRt,huR,hcl,hr⟩:=qg2 (G:=G) t hu
  have hcl' : ∀ a∈R,∀ d,G.Adj a d→ d∈R∨d∉t:=fun a ha d hd=>by
    by_cases hdt : d∈t
    · exact Or.inl (hcl a ha d hdt hd)
    · exact Or.inr hdt
  refine ⟨R,hRt,huR,hcl',qa4 u fun v hv=>?_⟩
  obtain ⟨p,hp⟩:=hr v hv
  exact ⟨p,qb9 (D:=(·∉t)) hcl' p huR fun a ha h=>h (hp a ha)⟩
theorem qe6 [DecidableEq V] {D : Finset V} {t c : V} (hl : Lk0 G D) (hc : c∈D)
    (h : G.Adj t c) : Lk0 G (insert t D):=by
  refine qa4 t fun v hv=>?_
  rcases mem_insert.mp hv with rfl|hv
  · exact Rc0.refl (mem_insert_self _ _)
  · exact (Rc0.adj (mem_insert_self _ _) (mem_insert_of_mem hc) h).trans
      ((hl c hc v hv).mono (subset_insert _ _))
theorem adj_of_linked {C : Finset V} {y c : V} (hl : Lk0 G C) (hy : y∈C) (hc : c∈C)
    (hcy : c≠y) : ∃ w∈C,G.Adj y w:=by
  obtain ⟨p,hp⟩:=hl y hy c hc
  cases p with
  | nil=>exact absurd rfl hcy
  | cons h p=>exact ⟨_,hp _ (by simp),h⟩
theorem qah9 {x y : V} {P₁ P₂ : G.Walk x y} (h₁ : P₁.IsPath) (h₂ : P₂.IsPath)
    (hl : 2≤ P₁.length) (hd : P₂.length=P₁.length+1∨P₂.length=P₁.length+2) :
    Adm0 G x y 2:=by
  refine ⟨P₁.length,P₂.length - P₁.length,hl,by omega,fun i=>?_⟩
  rcases qa8 i with rfl|rfl
  · exact ⟨P₁,h₁,by rw [show ((0 : Fin 2) : ℕ)=0 from rfl];omega⟩
  · exact ⟨P₂,h₂,by rw [show ((1 : Fin 2) : ℕ)=1 from rfl];omega⟩
end Generic
section Calls
variable {G : SimpleGraph V}
def qan7 (G : SimpleGraph V) (s : Finset V) (x y : V) (q : ℕ) : Prop :=
  ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
    ∀ i : Fin q,∃ p : G.Walk x y,p.IsPath∧p.length=a+i.val*d∧∀ v∈p.support,v∈s
theorem qm2 {s : Finset V} {x y : V} {q : ℕ} (h : qan7 G s x y q) :
    Adm0 G x y q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  exact ⟨a,d,ha,hd,fun i=>(hP i).elim fun p hp=>⟨p,hp.1,hp.2.1⟩⟩
theorem qr4 {s : Finset V} {x r y : V} {q : ℕ} (h : qan7 G s x r q) (Q : G.Walk r y)
    (hQ : Q.IsPath) (hQs : ∀ a∈Q.support,a∈s→ a=r) : Adm0 G x y q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  refine ⟨a+Q.length,d,by omega,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl,hs⟩:=hP i
  obtain ⟨hpath,hlen,-⟩:=qa3 hp hQ fun b hb hb'=>hQs b hb' (hs b hb)
  exact ⟨p.append Q,hpath,by rw [hlen,hl];ring⟩
theorem induce_call {q N : ℕ} (ih : Ca0 q N) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (s : Finset V) {x r : V} (hx : x∈s) (hr : r∈s) (z : Option V) (hq : 1≤ q)
    (hR : Rt0 (G.induce (s : Set V)) ⟨x,hx⟩ ⟨r,hr⟩) (hN : s.card+G.edgeFinset.card < N)
    (hdeg : ∀ u∈s,u≠x→ u≠r→ z≠some u →
      q+1≤ G.degree u∧∀ w,G.Adj u w→ w∈s)
    (hwit : ∃ u∈s,u≠x∧u≠r∧z≠some u) : qan7 G s x r q:=by
  classical
  obtain ⟨z',hz'⟩:=exists_pull (W:=↥(s : Set V)) Subtype.val_injective z
  have hmeas : Fintype.card (s : Set V)+(G.induce (s : Set V)).edgeFinset.card < N:=by
    have h1 : Fintype.card (s : Set V)=s.card:=by simp
    have h2:=qh0 (G:=G) (H:=G.induce (s : Set V)) Subtype.val
      Subtype.val_injective fun _ _ h=>h
    omega
  have hwit' : ∃ u : (s : Set V),u≠⟨x,hx⟩∧u≠⟨r,hr⟩∧z'≠some u:=by
    obtain ⟨u,hu,hux,hur,huz⟩:=hwit
    exact ⟨⟨u,hu⟩,fun h=>hux (congrArg Subtype.val h),fun h=>hur (congrArg Subtype.val h),
      fun h=>huz ((hz' _).mp h)⟩
  have hdeg' : ∀ u : (s : Set V),u≠⟨x,hx⟩→ u≠⟨r,hr⟩→ z'≠some u →
      q+1≤ (G.induce (s : Set V)).degree u:=by
    intro u hux hur huz
    obtain ⟨hd,hcl⟩:=hdeg u.1 u.2 (fun h=>hux (Subtype.ext h)) (fun h=>hur (Subtype.ext h))
      (fun h=>huz ((hz' u).mpr h))
    exact hd.trans (qo9 s u.2 hcl)
  obtain ⟨a,d,ha,hd,hP⟩ :=
    ih _ (G.induce (s : Set V)) ⟨x,hx⟩ ⟨r,hr⟩ z' hmeas ⟨hq,hR,hwit',hdeg'⟩
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  obtain ⟨p',hp',hl',-,hs⟩:=qd3 (G:=G) (s : Set V) hp
  exact ⟨p',hp',hl'.trans hl,fun v hv=>hs v hv⟩
theorem rooted_adjoin [Fintype V] [DecidableEq V] {A : Finset V} (Z : Finset (A : Set V)) {r : V}
    (hr : r∈A) (hcard : 2≤ A.card) (hA : Lk0 G A)
    (hcut : ∀ w∈A,∀ v∈A.erase w,∃ c∈A.erase w,
      (c=r∨∃ h : c∈A,(⟨c,h⟩ : (A : Set V))∈Z)∧Rc0 G (A.erase w) c v) :
    Rt0 (av0 (G.induce (A : Set V)) Z) none (some ⟨r,hr⟩):=by
  classical
  obtain ⟨g,hg⟩ : ∃ g : V→ Option (A : Set V),∀ w (h : w∈A),g w=some ⟨w,h⟩ :=
    ⟨fun w=>if h : w∈A then some ⟨w,h⟩ else none,fun w h=>dif_pos h⟩
  have hproj : ∀ (t : Finset V) (T : Finset (Option (A : Set V))) (u v : V),t⊆A →
      (∀ a∈t,g a∈T)→ Rc0 G t u v →
      Rc0 (av0 (G.induce (A : Set V)) Z ⊔ edge none (some ⟨r,hr⟩)) T (g u) (g v) :=
    fun t T u v htA hT h=>h.proj g (fun a ha b hb hab=>Or.inr (Or.inl (by
      rw [hg a (htA ha),hg b (htA hb)];exact hab))) hT
  have hcA : Fintype.card (A : Set V)=A.card:=by simp
  refine ⟨by simp,kConn_two_iff.mpr ⟨by rw [Fintype.card_option,hcA];omega,fun w=>?_⟩⟩
  cases w with
  | none =>
    refine qa4 (some ⟨r,hr⟩) fun v hv=>?_
    obtain ⟨v,rfl⟩:=Option.ne_none_iff_exists'.mp (ne_of_mem_erase hv)
    have h:=hproj A (univ.erase none) r v.1 subset_rfl (fun a ha=>by simp [hg a ha])
      (hA r hr v.1 v.2)
    rwa [hg r hr,hg v.1 v.2] at h
  | some w =>
    refine qa4 none fun v hv=>?_
    cases v with
    | none=>exact Rc0.refl (by simp)
    | some v =>
      have hvw : v.1∈A.erase w.1:=mem_erase.mpr
        ⟨fun h=>ne_of_mem_erase hv (congrArg some (Subtype.ext h)),v.2⟩
      obtain ⟨c,hc,hcz,hcv⟩:=hcut w.1 w.2 v.1 hvw
      have hcA:=mem_of_mem_erase hc
      have hT : ∀ a∈A.erase w.1,g a∈univ.erase (some w):=fun a ha=>by
        rw [hg a (mem_of_mem_erase ha)]
        refine mem_erase.mpr ⟨fun h=>ne_of_mem_erase ha ?_,mem_univ _⟩
        exact congrArg Subtype.val (Option.some.inj h)
      have h2:=hproj _ _ c v.1 (erase_subset _ _) hT hcv
      rw [hg v.1 v.2] at h2
      have hcT:=hT c hc
      rw [hg c hcA] at h2 hcT
      refine Rc0.trans (Rc0.adj (by simp) hcT ?_) h2
      rcases hcz with hcr|⟨h,hcZ⟩
      · exact Or.inr (by simp [edge_adj,hcr])
      · exact Or.inl hcZ
theorem qae0 {q N : ℕ} (ih : Ca0 q N) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (A K : Finset V) {r : V} (hr : r∈A) (z : Option V) (hq : 1≤ q)
    (hKA : ∀ k∈K,k∉A) (hA : Lk0 G A) (hcard : 2≤ A.card)
    (hcut : ∀ w∈A,∀ R⊆A.erase w,R.Nonempty →
      (∀ c∈R,∀ d∈A.erase w,G.Adj c d→ d∈R)→ ∃ c∈R,c=r∨∃ k∈K,G.Adj c k)
    (hN : A.card+1+G.edgeFinset.card < N)
    (hdeg : ∀ u∈A,u≠r→ z≠some u→ q+1≤ G.degree u ∧
      (∀ w,G.Adj u w→ w∈A∨w∈K)∧∀ k₁∈K,∀ k₂∈K,G.Adj u k₁→ G.Adj u k₂→ k₁=k₂)
    (hwit : ∃ u∈A,u≠r∧z≠some u) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2)∧∀ i : Fin q,∃ k∈K,∃ p : G.Walk k r,
      p.IsPath∧p.length=a+i.val*d∧∀ v∈p.support.tail,v∈A:=by
  classical
  obtain ⟨Z,hZ⟩ : ∃ Z : Finset (A : Set V),∀ a,a∈Z↔∃ k∈K,G.Adj a.1 k :=
    ⟨univ.filter fun a=>∃ k∈K,G.Adj a.1 k,fun a=>by simp⟩
  obtain ⟨g,hg,hg'⟩ : ∃ g : V→ Option (A : Set V),(∀ w (h : w∈A),g w=some ⟨w,h⟩) ∧
      ∀ w,w∉A→ g w=none :=
    ⟨fun w=>if h : w∈A then some ⟨w,h⟩ else none,fun w h=>dif_pos h,fun w h=>dif_neg h⟩
  have hroot:=rooted_adjoin (G:=G) Z hr hcard hA fun w hw v hv=>by
    obtain ⟨R,hRs,hvR,hRcl,hRr⟩:=qg2 (G:=G) (A.erase w) hv
    obtain ⟨c,hc,hcz⟩:=hcut w hw R hRs ⟨v,hvR⟩ hRcl
    refine ⟨c,hRs hc,?_,(hRr c hc).symm⟩
    rcases hcz with h|⟨k,hk,hck⟩
    · exact Or.inl h
    · exact Or.inr ⟨mem_of_mem_erase (hRs hc),(hZ _).mpr ⟨k,hk,hck⟩⟩
  obtain ⟨z',hz'⟩:=exists_pull (W:=↥(A : Set V)) Subtype.val_injective z
  have hmeas : Fintype.card (Option (A : Set V)) +
      (av0 (G.induce (A : Set V)) Z).edgeFinset.card < N:=by
    have h1 : Fintype.card (A : Set V)=A.card:=by simp
    have h2:=card_edge_le_of_proj (G:=G) (H:=av0 (G.induce (A : Set V)) Z) g
      fun a b hab=>by
        cases a with
        | none =>
          cases b with
          | none=>exact absurd hab adjoin_not_adj_none
          | some b =>
            obtain ⟨k,hk,hbk⟩:=(hZ b).mp hab
            exact ⟨k,b.1,hbk.symm,hg' k (hKA k hk),hg b.1 b.2⟩
        | some a =>
          cases b with
          | none =>
            obtain ⟨k,hk,hak⟩:=(hZ a).mp hab
            exact ⟨a.1,k,hak,hg a.1 a.2,hg' k (hKA k hk)⟩
          | some b=>exact ⟨a.1,b.1,hab,hg a.1 a.2,hg b.1 b.2⟩
    rw [Fintype.card_option,h1]
    omega
  have hwit' : ∃ o : Option (A : Set V),o≠none∧o≠some ⟨r,hr⟩∧z'.map some≠some o:=by
    obtain ⟨u,hu,hur,huz⟩:=hwit
    exact ⟨some ⟨u,hu⟩,by simp,fun h=>hur (by simpa using h),
      fun h=>huz ((hz' _).mp (map_some_iff.mp h))⟩
  have hdeg' : ∀ o : Option (A : Set V),o≠none→ o≠some ⟨r,hr⟩→ z'.map some≠some o →
      q+1≤ (av0 (G.induce (A : Set V)) Z).degree o:=by
    intro o hon hor hoz
    cases o with
    | none=>exact absurd rfl hon
    | some u =>
      obtain ⟨hd,hcl,huniq⟩:=hdeg u.1 u.2 (fun h=>hor (congrArg some (Subtype.ext h)))
        fun h=>hoz (map_some_iff.mpr ((hz' u).mpr h))
      refine hd.trans (qj6 g (fun w hw=>?_) fun w₁ w₂ h₁ h₂ h=>?_)
      · by_cases hwA : w∈A
        · rw [hg w hwA]
          exact hw
        · rw [hg' w hwA]
          exact (hZ u).mpr ⟨w,(hcl w hw).resolve_left hwA,hw⟩
      · by_cases h₁A : w₁∈A <;> by_cases h₂A : w₂∈A
        · rw [hg _ h₁A,hg _ h₂A] at h
          simpa using h
        · rw [hg _ h₁A,hg' _ h₂A] at h
          exact absurd h (by simp)
        · rw [hg' _ h₁A,hg _ h₂A] at h
          exact absurd h (by simp)
        · exact huniq w₁ ((hcl w₁ h₁).resolve_left h₁A) w₂ ((hcl w₂ h₂).resolve_left h₂A) h₁ h₂
  obtain ⟨a,d,ha,hd,hP⟩:=ih _ (av0 (G.induce (A : Set V)) Z) none
    (some ⟨r,hr⟩) (z'.map some) hmeas ⟨hq,hroot,hwit',hdeg'⟩
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  obtain ⟨c,hc,m,hm,hml,-⟩:=qf4 hp
  obtain ⟨k,hk,hck⟩:=(hZ c).mp hc
  obtain ⟨m',hm',hml',-,hms⟩:=qd3 (G:=G) (A : Set V) hm
  refine ⟨k,hk,Walk.cons hck.symm m',
    (Walk.cons_isPath_iff _ _).mpr ⟨hm',fun h=>hKA k hk (hms k h)⟩,?_,fun v hv=>?_⟩
  · rw [Walk.length_cons,hml',← hml,hl]
  · rw [Walk.support_cons,List.tail_cons] at hv
    exact hms v hv
theorem qq1 [Fintype V] [DecidableEq V] (hK : Kc0 G 2) {R : Finset V} {x v : V}
    (hxv : x≠v) (hxR : x∉R) (hvR : v∉R)
    (hcl : ∀ c∈R,∀ w,G.Adj c w→ w∈R∨w=x∨w=v) (hc : 2 < Rᶜ.card) :
    Rt0 (G.induce ((Rᶜ : Finset V) : Set V)) ⟨x,mem_compl.mpr hxR⟩
      ⟨v,mem_compl.mpr hvR⟩:=by
  obtain ⟨-,hl⟩:=kConn_two_iff.mp hK
  refine qb4 hxv hc (fun w hw=>?_) _ _
  obtain ⟨ρ,hρR,hρw,hρxv⟩ : ∃ ρ,ρ∉R∧ρ≠w∧(ρ=x∨ρ=v):=by
    by_cases h : w=x
    · exact ⟨v,hvR,fun h'=>hxv (h ▸ h').symm,Or.inr rfl⟩
    · exact ⟨x,hxR,Ne.symm h,Or.inl rfl⟩
  have hedge : ∀ b,(b=x∨b=v)→ ρ=b∨(G ⊔ edge x v).Adj ρ b:=fun b hb=>by
    by_cases h : ρ=b
    · exact Or.inl h
    · refine Or.inr (Or.inr ?_)
      rw [edge_adj]
      refine ⟨?_,h⟩
      rcases hρxv with h1|h1 <;> rcases hb with h2|h2
      · exact absurd (h1.trans h2.symm) h
      · exact Or.inl ⟨h1,h2⟩
      · exact Or.inr ⟨h1,h2⟩
      · exact absurd (h1.trans h2.symm) h
  intro u hu u' hu'
  have hm : ∀ a,a∈Rᶜ.erase w→ a∈univ.erase w:=fun a ha =>
    mem_erase.mpr ⟨ne_of_mem_erase ha,mem_univ a⟩
  have h:=(hl w u (hm u hu) u' (hm u' hu')).proj (H:=G ⊔ edge x v) (t:=Rᶜ.erase w)
    (fun a=>if a∈R then ρ else a) (fun a _ b _ hab=>?_) (fun a ha=>?_)
  · have hu1 : u∉R:=mem_compl.mp (mem_of_mem_erase hu)
    have hu2 : u'∉R:=mem_compl.mp (mem_of_mem_erase hu')
    simp only [if_neg hu1,if_neg hu2] at h
    exact h
  · by_cases haR : a∈R <;> by_cases hbR : b∈R
    · left
      simp [haR,hbR]
    · rw [if_pos haR,if_neg hbR]
      exact hedge b ((hcl a haR b hab).resolve_left hbR)
    · rw [if_neg haR,if_pos hbR]
      exact (hedge a ((hcl b hbR a hab.symm).resolve_left haR)).imp Eq.symm fun h=>h.symm
    · rw [if_neg haR,if_neg hbR]
      exact Or.inr (Or.inl hab)
  · split_ifs with h'
    · exact mem_erase.mpr ⟨hρw,mem_compl.mpr hρR⟩
    · exact mem_erase.mpr ⟨ne_of_mem_erase ha,mem_compl.mpr h'⟩
end Calls
section Normalise
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
  {z : Option V} {q : ℕ}
theorem qq3 (ih : Ca0 q (Fintype.card V+G.edgeFinset.card))
    (hH : Ch0 G x y z q) (hf : ¬ Adm0 G x y q) : ¬ G.Adj x y:=by
  intro hxy
  classical
  have hlt:=qj8 (G:=G) hxy
  exact hf (qp2 (show de0 G x y≤ G from sdiff_le)
    (ih V (de0 G x y) x y z (by omega) ⟨hH.1,rooted_delEdge_iff.mpr hH.2.1,hH.2.2.1,
      fun v h1 h2 h3=>(hH.2.2.2 v h1 h2 h3).trans (qs9 h1 h2)⟩))
theorem qal7 {N : ℕ} (ih : Ca0 q N) (hq : 1≤ q) {b : V} {Cx Cy : Finset V}
    (hdeg : ∀ v,v≠x→ v≠y→ z≠some v→ q+1≤ G.degree v)
    (hxC : x∈Cx) (hyC : y∈Cy) (hbCy : b∉Cy) (hdisj : Disjoint Cx Cy)
    (hclx : ∀ c∈Cx,∀ w,G.Adj c w→ w∈Cx∨w=b)
    (hcly : ∀ c∈Cy,∀ w,G.Adj c w→ w∈Cy∨w=b) (hly : Lk0 G Cy)
    (hconn : G.Connected)
    (hrx : ∀ h₁ h₂,Rt0 (G.induce ((insert b Cx : Finset V) : Set V)) ⟨x,h₁⟩ ⟨b,h₂⟩)
    (hN : (insert b Cx).card+G.edgeFinset.card < N) {v : V} (hv : v∈Cx) (hvx : v≠x)
    (hvb : v≠b) (hvz : z≠some v) : Adm0 G x y q:=by
  have hxs : x∈insert b Cx:=mem_insert_of_mem hxC
  have hbs : b∈insert b Cx:=mem_insert_self b Cx
  have hdeg' : ∀ u∈insert b Cx,u≠x→ u≠b→ z≠some u →
      q+1≤ G.degree u∧∀ w,G.Adj u w→ w∈insert b Cx:=fun u hu hux hub huz=>by
    have huC:=(mem_insert.mp hu).resolve_left hub
    refine ⟨hdeg u hux (fun h=>disjoint_left.mp hdisj huC (h ▸ hyC)) huz,
      fun w hw=>?_⟩
    rcases hclx u huC w hw with h|h
    · exact mem_insert_of_mem h
    · exact h ▸ hbs
  have hA:=induce_call ih (insert b Cx) hxs hbs z hq (hrx hxs hbs) hN hdeg'
    ⟨v,mem_insert_of_mem hv,hvx,hvb,hvz⟩
  obtain ⟨c,hc,b',hb',hcb⟩:=ql8 hconn ⟨y,hyC⟩
    ⟨b,mem_singleton_self b⟩ (disjoint_singleton_right.mpr hbCy)
    fun c hc w hw=>(hcly c hc w hw).imp_right mem_singleton.mpr
  rw [mem_singleton.mp hb'] at hcb
  obtain ⟨p,hp⟩:=qe6 hly hc hcb.symm b (mem_insert_self _ _) y
    (mem_insert_of_mem hyC)
  refine qr4 hA p.bypass p.bypass_isPath fun a ha has=>?_
  rcases mem_insert.mp (hp a (p.support_bypass_subset_support ha)) with h|h
  · exact h
  · rcases mem_insert.mp has with h'|h'
    · exact h'
    · exact absurd h (disjoint_left.mp hdisj h')
theorem qaf4 (ih : Ca0 q (Fintype.card V+G.edgeFinset.card))
    (hH : Ch0 G x y z q) (hf : ¬ Adm0 G x y q) (h5 : 5≤ Fintype.card V) :
    Kc0 G 2:=by
  by_contra h2
  obtain ⟨b,hb⟩:=qh7 (by omega) h2
  obtain ⟨hbx,hby,Cx,Cy,hxC,hyC,hbCx,hbCy,hdisj,hcov,hclx,hcly,hlx,hly,hrx,hry⟩ :=
    qm4 hH.2.1 hb
  obtain ⟨v,hvx,hvy,hvb,hvz⟩:=qaj1 z x y b (by omega)
  have hconn:=qu9 hH.2.1
  have hyx : y∉insert b Cx:=by
    rw [Finset.mem_insert,not_or]
    exact ⟨Ne.symm hby,fun h=>disjoint_left.mp hdisj h hyC⟩
  have hxy : x∉insert b Cy:=by
    rw [Finset.mem_insert,not_or]
    exact ⟨Ne.symm hbx,fun h=>disjoint_right.mp hdisj h hxC⟩
  have h1:=card_lt_of_notMem hyx
  have h2:=card_lt_of_notMem hxy
  rcases hcov v hvb with hv|hv
  · exact hf (qal7 ih hH.1 hH.2.2.2 hxC hyC hbCy hdisj hclx hcly hly hconn
      (hrx.resolve_left fun h=>hvx (mem_singleton.mp (h ▸ hv))) (by omega) hv hvx hvb
      hvz)
  · exact hf (qg1 (qal7 ih hH.1 (fun u h1 h2 h3=>hH.2.2.2 u h2 h1 h3) hyC hxC
      hbCx hdisj.symm hcly hclx hlx hconn
      (fun h₁ h₂=>qo4
        ((hry.resolve_left fun h=>hvy (mem_singleton.mp (h ▸ hv))) h₂ h₁))
      (by omega) hv hvy hvb hvz))
end Normalise
theorem qan0 {q N : ℕ} (ih : Ca0 q N) (hq : 1≤ q) (n : ℕ) :
    ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x e y : W),Fintype.card W≤ n→ Fintype.card W+H.edgeFinset.card < N →
      Rt0 H x e→ y≠x→ y≠e→ ¬ H.Adj x y →
      (∀ v,v≠x→ v≠y→ v≠e→ q+1≤ H.degree v) →
      (∃ v,v≠x∧v≠y∧v≠e)→ Adm0 H x y q:=by
  induction n with
  | zero =>
    intro W _ _ H _ x e y hc
    exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
  | succ n ihn =>
    intro W _ _ H _ x e y hc hN hR hyx hye hxy hdeg hwit
    classical
    by_cases hRy : Rt0 H x y
    · exact ih W H x y (some e) hN ⟨hq,hRy,
        hwit.imp fun v ⟨h1,h2,h3⟩=>⟨h1,h2,fun h=>h3 (Option.some.inj h).symm⟩,
        fun v h1 h2 h3=>hdeg v h1 h2 fun h=>h3 (h ▸ rfl)⟩
    obtain ⟨c,hc'⟩:=qh7 hR.2.1 fun h=>hRy ⟨hyx.symm,h⟩
    have hcH : qar6 H c:=by
      obtain ⟨u,v,hu,hv,hp⟩:=hc'
      exact ⟨u,v,hu,hv,fun p=>by simpa using hp (p.mapLe le_sup_left)⟩
    obtain ⟨hcx,hce,Cx,Ce,hxC,heC,hcCx,hcCe,hdisj,hcov,hclx,-,hlx,hle,hrx,-⟩ :=
      qm4 hR hcH
    have hsub : ∀ C : Finset W,c∉C→ C⊆univ.erase c:=fun C hC b hb =>
      mem_erase.mpr ⟨fun h=>hC (h ▸ hb),mem_univ b⟩
    have hyCe : y∉Ce:=by
      intro hy
      obtain ⟨u,v,hu,hv,hp⟩:=hc'
      have hto : ∀ a,a≠c→ Rc0 (H ⊔ edge x y) (univ.erase c) a x:=fun a ha=>by
        rcases hcov a ha with h|h
        · exact ((hlx a h x hxC).mono (hsub _ hcCx)).mono_graph le_sup_left
        · refine (((hle a h y hy).mono (hsub _ hcCe)).mono_graph le_sup_left).trans ?_
          exact Rc0.adj (hsub _ hcCe hy) (hsub _ hcCx hxC) (Or.inr (by simp [edge_adj,hyx]))
      obtain ⟨p,hp'⟩:=(hto u hu).trans (hto v hv).symm
      exact notMem_erase c _ (hp' c (hp p))
    have heCx : e∉Cx:=fun h=>disjoint_left.mp hdisj h heC
    have hes : e∉insert c Cx:=by simp [Ne.symm hce,heCx]
    have hscard:=card_lt_of_notMem hes
    have hcs : c∈insert c Cx:=mem_insert_self c Cx
    have hxs : x∈insert c Cx:=mem_insert_of_mem hxC
    have hcl : ∀ u∈insert c Cx,u≠c→ ∀ w,H.Adj u w→ w∈insert c Cx :=
      fun u hu huc w hw=>by
        rcases hclx u ((mem_insert.mp hu).resolve_left huc) w hw with h|h
        · exact mem_insert_of_mem h
        · exact h ▸ hcs
    have hdC : ∀ u∈insert c Cx,u≠c→ u≠e:=fun u hu huc h =>
      heCx (h ▸ (mem_insert.mp hu).resolve_left huc)
    have hmeas : (insert c Cx).card+H.edgeFinset.card < N:=by omega
    by_cases hyc : y=c
    · subst hyc
      obtain ⟨w,hw,hwe⟩:=exists_adj_ne hR.2 x e
      have hxw : H.Adj x w:=qr5 hw (by rintro (⟨-,h⟩|⟨h,-⟩);exacts [hwe h,hR.1 h])
      have hwy : w≠y:=fun h=>hxy (h ▸ hxw)
      have hwC : w∈Cx:=(hclx x hxC w hxw).resolve_right hwy
      have hrx':=hrx.resolve_left fun h=>H.ne_of_adj hxw
        (mem_singleton.mp (h ▸ hwC)).symm
      exact qm2 (induce_call ih (insert y Cx) hxs hcs none hq (hrx' hxs hcs) hmeas
        (fun u hu hux huy _=>⟨hdeg u hux huy (hdC u hu huy),hcl u hu huy⟩)
        ⟨w,mem_insert_of_mem hwC,(H.ne_of_adj hxw).symm,hwy,by simp⟩)
    · have hyC : y∈Cx:=(hcov y hyc).resolve_right hyCe
      have hys : y∈insert c Cx:=mem_insert_of_mem hyC
      obtain ⟨w,hw,hwc⟩:=exists_adj_ne hR.2 y c
      have hyw : H.Adj y w:=qr5 hw (by rintro (⟨h,-⟩|⟨h,-⟩);exacts [hyx h,hye h])
      have hwC : w∈Cx:=(hclx y hyC w hyw).resolve_right hwc
      have hrx':=hrx.resolve_left fun h=>hyx (mem_singleton.mp (h ▸ hyC))
      have h1 : Fintype.card ((insert c Cx : Finset W) : Set W)=(insert c Cx).card:=by
        simp
      have h2:=qh0 (G:=H)
        (H:=H.induce ((insert c Cx : Finset W) : Set W)) Subtype.val
        Subtype.val_injective fun _ _ h=>h
      have hA:=ihn _ (H.induce ((insert c Cx : Finset W) : Set W)) ⟨x,hxs⟩ ⟨c,hcs⟩ ⟨y,hys⟩
        (by omega) (by omega)
        (hrx' hxs hcs) (fun h=>hyx (congrArg Subtype.val h))
        (fun h=>hyc (congrArg Subtype.val h)) hxy
        (fun v hvx hvy hvc=>(hdeg v.1 (fun h=>hvx (Subtype.ext h))
          (fun h=>hvy (Subtype.ext h)) (hdC v.1 v.2 fun h=>hvc (Subtype.ext h))).trans
          (qo9 _ v.2 (hcl v.1 v.2 fun h=>hvc (Subtype.ext h))))
        ⟨⟨w,mem_insert_of_mem hwC⟩,
          fun h=>hxy (by
            have h' : w=x:=congrArg Subtype.val h
            rw [h'] at hyw
            exact hyw.symm),
          fun h=>H.ne_of_adj hyw (congrArg Subtype.val h).symm,
          fun h=>hwc (congrArg Subtype.val h)⟩
      exact qj2 (Embedding.induce (G:=H) _).toHom
        (Embedding.induce (G:=H) _).injective hA
section Normalise2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
  {z : Option V} {q : ℕ}
theorem qh4 (ih : Ca0 q (Fintype.card V+G.edgeFinset.card))
    (hH : Ch0 G x y z q) (hf : ¬ Adm0 G x y q) (hK : Kc0 G 2) (hxy : ¬ G.Adj x y)
    {zv : V} (hz : z=some zv) (hzx : zv≠x) (hzy : zv≠y) : ¬ G.Adj x zv:=by
  intro hxz
  classical
  have hR : Rt0 (de0 G x zv) x zv :=
    rooted_delEdge_iff.mpr ⟨hzx.symm,qaa6 le_sup_left hK⟩
  have hlt:=qj8 (G:=G) hxz
  have hdeg : ∀ v,v≠x→ v≠y→ v≠zv→ q+1≤ (de0 G x zv).degree v :=
    fun v h1 h2 h3=>(hH.2.2.2 v h1 h2 (by rw [hz];exact fun h=>h3 (Option.some.inj h).symm)).trans
      (qs9 h1 h3)
  have hwit : ∃ v,v≠x∧v≠y∧v≠zv:=by
    obtain ⟨v,h1,h2,h3⟩:=hH.2.2.1
    exact ⟨v,h1,h2,fun h=>h3 (by rw [hz,h])⟩
  exact hf (qp2 (show de0 G x zv≤ G from sdiff_le)
    (qan0 ih hH.1 _ V (de0 G x zv) x zv y le_rfl (by omega) hR hH.2.1.1.symm
      hzy.symm (fun h=>hxy ((show de0 G x zv≤ G from sdiff_le) h)) hdeg hwit))
end Normalise2
section Routes
variable {G : SimpleGraph V} {x y : V}
theorem qar2 [Fintype V] [DecidableEq V] (hK : Kc0 G 2) (hne : x≠y)
    (hxy : ¬ G.Adj x y) {a b : V} (ha : G.Adj x a) (hb : G.Adj x b) (hab : G.Adj a b) : Adm0 G x y 2:=by
  obtain ⟨p,hp⟩:=(kConn_two_iff.mp hK).2 x y (by simp [hne.symm]) a
    (by simp [(G.ne_of_adj ha).symm])
  obtain ⟨r,hr,Q,hQs,hQS,hQp⟩ :=
    qe9 (fun t=>t=a∨t=b) p.bypass (Or.inl rfl)
  have hQ:=hQp p.bypass_isPath
  have hxQ : x∉Q.support:=fun h =>
    notMem_erase x _ (hp x (p.support_bypass_subset_support (hQs x h)))
  have hxr : G.Adj x r:=by rcases hr with h|h <;> rw [h] <;> assumption
  obtain ⟨s,hxs,hsr,hsQ⟩ : ∃ s,G.Adj x s∧G.Adj s r∧s∉Q.support:=by
    rcases hr with h|h
    · exact ⟨b,hb,by rw [h];exact hab.symm,
        fun h'=>G.ne_of_adj hab ((hQS b h' (Or.inr rfl)).trans h).symm⟩
    · exact ⟨a,ha,by rw [h];exact hab,
        fun h'=>G.ne_of_adj hab ((hQS a h' (Or.inl rfl)).trans h)⟩
  have hl:=qd2 Q fun h=>hxy (by rw [h];exact hxr)
  refine qah9 (P₁:=Walk.cons hxr Q.reverse)
    (P₂:=Walk.cons hxs (Walk.cons hsr Q.reverse)) ?_ ?_ (by simp;omega) (Or.inl (by simp))
  · exact (Walk.cons_isPath_iff _ _).mpr ⟨hQ.reverse,by simpa using hxQ⟩
  · refine (Walk.cons_isPath_iff _ _).mpr
      ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hQ.reverse,by simpa using hsQ⟩,?_⟩
    simp [hxQ,G.ne_of_adj hxs]
theorem qal5 {t t' v c : V} {P : G.Walk c y} (hP : P.IsPath) (hxt : G.Adj x t)
    (hxt' : G.Adj x t') (hvt : G.Adj v t) (hvt' : G.Adj v t') (htc : G.Adj t c) (htt' : t≠t')
    (hvx : v≠x) (hout : ∀ a∈P.support,a≠x∧a≠t∧a≠t'∧a≠v) :
    Adm0 G x y 2:=by
  have hx : x∉P.support:=fun h=>(hout x h).1 rfl
  have ht : t∉P.support:=fun h=>(hout t h).2.1 rfl
  have ht' : t'∉P.support:=fun h=>(hout t' h).2.2.1 rfl
  have hv : v∉P.support:=fun h=>(hout v h).2.2.2 rfl
  have h1:=G.ne_of_adj hxt
  have h2:=G.ne_of_adj hxt'
  have h3:=G.ne_of_adj hvt
  have h4:=G.ne_of_adj hvt'
  refine qah9 (P₁:=Walk.cons hxt (Walk.cons htc P))
    (P₂:=Walk.cons hxt' (Walk.cons hvt'.symm (Walk.cons hvt (Walk.cons htc P)))) ?_ ?_
    (by simp) (Or.inr (by simp only [Walk.length_cons]))
  · simp [Walk.cons_isPath_iff,hP,hx,ht,h1]
  · simp [Walk.cons_isPath_iff,hP,hx,ht,ht',hv,h1,h2,h3,h4.symm,htt'.symm,hvx.symm]
end Routes
section Small2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
  {z : Option V}
theorem qar8 (ih : Ca0 2 (Fintype.card V+G.edgeFinset.card)) (hH : Ch0 G x y z 2)
    (hK : Kc0 G 2) (hxy : ¬ G.Adj x y)
    (hz : ∀ zv,z=some zv→ zv≠x→ zv≠y→ ¬ G.Adj x zv) {v t₁ t₂ : V} (hvx : v≠x)
    (hvy : v≠y) (h₁ : G.Adj x t₁) (h₂ : G.Adj x t₂) (h₁₂ : t₁≠t₂) (hv₁ : G.Adj v t₁)
    (hv₂ : G.Adj v t₂) : Adm0 G x y 2:=by
  have hyt : ∀ t,G.Adj x t→ y≠t:=fun t ht h=>hxy (by rw [h];exact ht)
  have hyB : y∈({x,t₁,t₂,v} : Finset V)ᶜ:=by
    simp only [mem_compl,mem_insert,mem_singleton,not_or]
    exact ⟨hH.2.1.1.symm,hyt t₁ h₁,hyt t₂ h₂,hvy.symm⟩
  obtain ⟨R,hRB,hyR,hRcl,hRl⟩:=qal1 (G:=G) _ hyB
  have hnot : ∀ b,(b=x∨b=t₁∨b=t₂∨b=v)→ b∉R:=fun b hb h=>by
    have:=mem_compl.mp (hRB h)
    simp only [mem_insert,mem_singleton] at this
    exact this hb
  have hout : ∀ c∈R,∀ w,G.Adj c w→ w∈R∨w=x∨w=t₁∨w=t₂∨w=v :=
    fun c hc w hw=>by
      rcases hRcl c hc w hw with h|h
      · exact Or.inl h
      · simp only [mem_compl,not_not,mem_insert,mem_singleton] at h
        exact Or.inr h
  have hpath : ∀ c∈R,∃ P : G.Walk c y,P.IsPath∧∀ a∈P.support,a∈R:=fun c hc=>by
    obtain ⟨p,hp⟩:=hRl c hc y hyR
    exact ⟨p.bypass,p.bypass_isPath,fun a ha=>hp a (p.support_bypass_subset_support ha)⟩
  by_cases hat : ∃ c∈R,G.Adj c t₁∨G.Adj c t₂
  · obtain ⟨c,hc,hct⟩:=hat
    obtain ⟨P,hP,hPR⟩:=hpath c hc
    have hPo : ∀ a∈P.support,a≠x∧a≠t₁∧a≠t₂∧a≠v:=fun a ha =>
      ⟨fun h=>hnot a (Or.inl h) (hPR a ha),fun h=>hnot a (Or.inr (Or.inl h)) (hPR a ha),
        fun h=>hnot a (Or.inr (Or.inr (Or.inl h))) (hPR a ha),
        fun h=>hnot a (Or.inr (Or.inr (Or.inr h))) (hPR a ha)⟩
    rcases hct with h|h
    · exact qal5 hP h₁ h₂ hv₁ hv₂ h.symm h₁₂ hvx hPo
    · exact qal5 hP h₂ h₁ hv₂ hv₁ h.symm h₁₂.symm hvx fun a ha =>
        ⟨(hPo a ha).1,(hPo a ha).2.2.1,(hPo a ha).2.1,(hPo a ha).2.2.2⟩
  replace hat : ∀ c∈R,¬ G.Adj c t₁∧¬ G.Adj c t₂:=fun c hc =>
    not_or.mp fun h=>hat ⟨c,hc,h⟩
  have hcl : ∀ c∈R,∀ w,G.Adj c w→ w∈R∨w=x∨w=v:=fun c hc w hw=>by
    rcases hout c hc w hw with h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd (h ▸ hw) (hat c hc).1
    · exact absurd (h ▸ hw) (hat c hc).2
    · exact Or.inr (Or.inr h)
  have hxR:=hnot x (Or.inl rfl)
  have hvR:=hnot v (Or.inr (Or.inr (Or.inr rfl)))
  have ht₁R:=hnot t₁ (Or.inr (Or.inl rfl))
  have hc3 : 2 < Rᶜ.card:=two_lt_card_iff.mpr ⟨x,v,t₁,mem_compl.mpr hxR,
    mem_compl.mpr hvR,mem_compl.mpr ht₁R,hvx.symm,G.ne_of_adj h₁,
    G.ne_of_adj hv₁⟩
  have hRc : Rᶜ.card < Fintype.card V:=card_lt_of_notMem (notMem_compl.mpr hyR)
  have hA:=induce_call ih Rᶜ (mem_compl.mpr hxR) (mem_compl.mpr hvR) z
    (by norm_num) (qq1 hK hvx.symm hxR hvR hcl hc3) (by omega)
    (fun u hu hux huv huz=>⟨hH.2.2.2 u hux (fun h=>mem_compl.mp hu (h ▸ hyR)) huz,
      fun w hw=>mem_compl.mpr fun hwR=>by
        rcases hcl w hwR u hw.symm with h|h|h
        · exact mem_compl.mp hu h
        · exact hux h
        · exact huv h⟩)
    ⟨t₁,mem_compl.mpr ht₁R,(G.ne_of_adj h₁).symm,(G.ne_of_adj hv₁).symm,
      fun h=>hz t₁ h (G.ne_of_adj h₁).symm (hyt t₁ h₁).symm h₁⟩
  obtain ⟨c,hc,d,hdR,hdx,hcd⟩ :=
    qr3 hK hyR ht₁R hH.2.1.1.symm (G.ne_of_adj h₁).symm
  have hdv : d=v:=((hcl c hc d hcd).resolve_left hdR).resolve_left hdx
  rw [hdv] at hcd
  obtain ⟨P,hP,hPR⟩:=hpath c hc
  refine qr4 hA (Walk.cons hcd.symm P)
    ((Walk.cons_isPath_iff _ _).mpr ⟨hP,fun h=>hvR (hPR v h)⟩) fun a ha has=>?_
  rw [Walk.support_cons,List.mem_cons] at ha
  rcases ha with h|h
  · exact h
  · exact absurd (hPR a h) (mem_compl.mp has)
theorem qaq0 (hH : Ch0 G x y z 2) (h4 : Fintype.card V=4) : Adm0 G x y 2:=by
  obtain ⟨-,⟨hne,hK⟩,⟨u,hux,huy,huz⟩,hdeg⟩:=hH
  have hall : ∀ w,w≠u→ G.Adj u w:=by
    have he : G.neighborFinset u=univ.erase u:=eq_of_subset_of_card_le
      (fun w hw=>mem_erase.mpr
        ⟨(G.ne_of_adj ((mem_neighborFinset _ _ _).mp hw)).symm,mem_univ w⟩)
      (by
        rw [card_erase_of_mem (mem_univ u),card_univ,h4,
          card_neighborFinset_eq_degree]
        have:=hdeg u hux huy huz
        omega)
    intro w hw
    rw [← mem_neighborFinset,he]
    exact mem_erase.mpr ⟨hw,mem_univ w⟩
  obtain ⟨v,-,hv⟩:=exists_mem_notMem_of_card_lt_card (s:={x,y,u})
    (t:=univ) (by rw [card_univ,h4];exact card_le_three.trans_lt (by norm_num))
  simp only [mem_insert,mem_singleton,not_or] at hv
  obtain ⟨hvx,hvy,hvu⟩:=hv
  have huniv : ∀ w,w=x∨w=y∨w=u∨w=v:=by
    have h : ({x,y,u,v} : Finset V)=univ:=eq_univ_of_card _ (by
      rw [h4,card_insert_of_notMem (by simp [hne,Ne.symm hux,Ne.symm hvx]),
        card_insert_of_notMem (by simp [Ne.symm huy,Ne.symm hvy]),
        card_pair (Ne.symm hvu)])
    intro w
    have hw:=mem_univ w
    rw [← h] at hw
    simpa using hw
  obtain ⟨w,hw,hwu⟩:=exists_adj_ne hK v u
  have hvw : G.Adj v w:=qr5 hw (by rintro (⟨h,-⟩|⟨h,-⟩);exacts [hvx h,hvy h])
  have hxu : G.Adj x u:=(hall x (Ne.symm hux)).symm
  have huy' : G.Adj u y:=hall y (Ne.symm huy)
  have huv : G.Adj u v:=hall v hvu
  have hP₁ : (Walk.cons hxu (Walk.cons huy' Walk.nil)).IsPath:=by
    simp [Walk.cons_isPath_iff,hne,Ne.symm hux,huy]
  rcases huniv w with h|h|h|h
  · rw [h] at hvw
    refine qah9 hP₁ (P₂:=Walk.cons hvw.symm (Walk.cons huv.symm (Walk.cons huy' Walk.nil)))
      ?_ (by simp) (Or.inl (by simp))
    simp [Walk.cons_isPath_iff,hne,Ne.symm hux,huy,hvy,hvu,Ne.symm hvx]
  · rw [h] at hvw
    refine qah9 hP₁ (P₂:=Walk.cons hxu (Walk.cons huv (Walk.cons hvw Walk.nil)))
      ?_ (by simp) (Or.inl (by simp))
    simp [Walk.cons_isPath_iff,hne,Ne.symm hux,huy,hvy,Ne.symm hvu,Ne.symm hvx]
  · exact absurd h hwu
  · exact absurd (h ▸ hvw) (G.irrefl)
theorem qao7 (ih : Ca0 2 (Fintype.card V+G.edgeFinset.card)) (hH : Ch0 G x y z 2)
    (hf : ¬ Adm0 G x y 2) (hK : Kc0 G 2) (hxy : ¬ G.Adj x y)
    (hz : ∀ zv,z=some zv→ zv≠x→ zv≠y→ ¬ G.Adj x zv∧¬ G.Adj y zv)
    (hdxy : G.degree x≤ G.degree y) : False:=by
  have hne : x≠y:=hH.2.1.1
  have hdeg3:=hH.2.2.2
  have htri : ∀ a b,G.Adj x a→ G.Adj x b→ ¬ G.Adj a b:=fun a b ha hb hab =>
    hf (qar2 hK hne hxy ha hb hab)
  have hsq : ∀ v t₁ t₂,v≠x→ v≠y→ G.Adj x t₁→ G.Adj x t₂→ G.Adj v t₁→ G.Adj v t₂ →
      t₁=t₂:=fun v t₁ t₂ hvx hvy h₁ h₂ hv₁ hv₂=>by
    by_contra h₁₂
    exact hf (qar8 ih hH hK hxy (fun zv h h' h''=>(hz zv h h' h'').1) hvx hvy h₁ h₂ h₁₂
      hv₁ hv₂)
  obtain ⟨T,hT⟩ : ∃ T : Finset V,T=G.neighborFinset x:=⟨_,rfl⟩
  have hmT : ∀ t,t∈T↔G.Adj x t:=fun t=>by rw [hT,mem_neighborFinset]
  have hTc : T.card=G.degree x:=by rw [hT,card_neighborFinset_eq_degree]
  have hT2 : 2≤ T.card:=by rw [hTc];exact qe8 hK x
  have hxT : x∉T:=fun h=>G.irrefl ((hmT x).mp h)
  have hyT : y∉T:=fun h=>hxy ((hmT y).mp h)
  have hTne : ∀ t∈T,t≠x∧t≠y:=fun t ht =>
    ⟨fun h=>hxT (h ▸ ht),fun h=>hyT (h ▸ ht)⟩
  have hzT : ∀ t∈T,z≠some t:=fun t ht h =>
    (hz t h (hTne t ht).1 (hTne t ht).2).1 ((hmT t).mp ht)
  have hcardT : (insert x T).card=T.card+1:=card_insert_of_notMem hxT
  have hle:=card_le_univ (insert x T)
  have hyB : y∈(insert x T)ᶜ:=by
    rw [mem_compl,mem_insert,not_or]
    exact ⟨hne.symm,hyT⟩
  obtain ⟨C,hCB,hyC,hCcl,hCl⟩:=qal1 (G:=G) _ hyB
  have hCx : ∀ c∈C,c≠x∧c∉T:=fun c hc=>by
    have:=mem_compl.mp (hCB hc)
    rw [mem_insert,not_or] at this
    exact this
  have hCout : ∀ c∈C,∀ w,G.Adj c w→ w∈C∨w∈T:=fun c hc w hw=>by
    rcases hCcl c hc w hw with h|h
    · exact Or.inl h
    · rw [mem_compl,not_not,mem_insert] at h
      rcases h with h|h
      · exact absurd ((hmT c).mpr (h ▸ hw).symm) (hCx c hc).2
      · exact Or.inr h
  by_cases hCy : C={y}
  ·
    have hNy : ∀ w,G.Adj y w→ w∈T:=fun w hw=>(hCout y hyC w hw).resolve_left fun h=>by
      rw [hCy,mem_singleton] at h
      exact G.ne_of_adj hw h.symm
    have hNeq : G.neighborFinset y=T:=eq_of_subset_of_card_le
      (fun w hw=>hNy w ((mem_neighborFinset _ _ _).mp hw))
      (by rw [hTc,card_neighborFinset_eq_degree];exact hdxy)
    have hTy : ∀ t∈T,G.Adj y t:=fun t ht=>(mem_neighborFinset _ _ _).mp (hNeq ▸ ht)
    obtain ⟨t₀,ht₀⟩ : T.Nonempty:=card_pos.mp (by omega)
    obtain ⟨u₀,hu₀,hu₀n⟩:=exists_mem_notMem_of_card_lt_card (s:={x,y})
      (t:=G.neighborFinset t₀) (by
        rw [card_neighborFinset_eq_degree]
        have:=hdeg3 t₀ (hTne t₀ ht₀).1 (hTne t₀ ht₀).2 (hzT t₀ ht₀)
        exact card_le_two.trans_lt (by omega))
    rw [mem_neighborFinset] at hu₀
    simp only [mem_insert,mem_singleton,not_or] at hu₀n
    have hu₀T : u₀∉T:=fun h=>htri t₀ u₀ ((hmT _).mp ht₀) ((hmT _).mp h) hu₀
    obtain ⟨U,hU⟩ : ∃ U : Finset V,U=(insert y (insert x T))ᶜ:=⟨_,rfl⟩
    have hmU : ∀ w,w∈U↔w≠y∧w≠x∧w∉T:=fun w=>by
      rw [hU,mem_compl,mem_insert,mem_insert,not_or,not_or]
    have hu₀U : u₀∈U:=(hmU u₀).mpr ⟨hu₀n.2,hu₀n.1,hu₀T⟩
    have hUT : ∀ w∈U,∀ t,G.Adj w t→ t∈U∨t∈T:=fun w hw t hwt=>by
      by_cases htU : t∈U
      · exact Or.inl htU
      · right
        rw [hmU] at htU hw
        by_contra htT
        by_cases hty : t=y
        · exact hw.2.2 (hNy w (hty ▸ hwt).symm)
        · by_cases htx : t=x
          · exact hw.2.2 ((hmT w).mpr (htx ▸ hwt).symm)
          · exact htU ⟨hty,htx,htT⟩
    obtain ⟨u₁,hu₁U,hu₁z⟩ : ∃ u∈U,z≠some u:=by
      by_contra hno'
      have hno : ∀ u∈U,z=some u:=fun u hu=>by_contra fun h=>hno' ⟨u,hu,h⟩
      have hz₀:=hno u₀ hu₀U
      have hin : ∀ w,G.Adj u₀ w→ w∈T:=fun w hw=>by
        rcases hUT u₀ hu₀U w hw with h|h
        · exact absurd (Option.some.inj ((hno w h).symm.trans hz₀)) (G.ne_of_adj hw).symm
        · exact h
      obtain ⟨w₁,hw₁,w₂,hw₂,h12⟩:=one_lt_card.mp (by
        rw [card_neighborFinset_eq_degree]
        have:=qe8 hK u₀
        omega : 1 < (G.neighborFinset u₀).card)
      rw [mem_neighborFinset] at hw₁ hw₂
      exact h12 (hsq u₀ w₁ w₂ ((hmU u₀).mp hu₀U).2.1 ((hmU u₀).mp hu₀U).1
        ((hmT _).mp (hin w₁ hw₁)) ((hmT _).mp (hin w₂ hw₂)) hw₁ hw₂)
    obtain ⟨D,hDU,hu₁D,hDcl,hDl⟩:=qal1 (G:=G) U hu₁U
    have hDn : ∀ d∈D,d≠y∧d≠x∧d∉T:=fun d hd=>(hmU d).mp (hDU hd)
    have hDout : ∀ d∈D,∀ w,G.Adj d w→ w∈D∨w∈T:=fun d hd w hw=>by
      rcases hDcl d hd w hw with h|h
      · exact Or.inl h
      · exact Or.inr ((hUT d (hDU hd) w hw).resolve_left h)
    have hxD : x∉D:=fun h=>(hDn x h).2.1 rfl
    have hyD : y∉D:=fun h=>(hDn y h).1 rfl
    obtain ⟨c,hc,t,htD,-,hct⟩:=qr3 hK hu₁D hyD (hDn u₁ hu₁D).2.1 hne.symm
    have htT : t∈T:=(hDout c hc t hct).resolve_left htD
    have hcardU : D.card+2 < Fintype.card V:=by
      have h1 : D.card≤ U.card:=card_le_card hDU
      have h2 : U.card=Fintype.card V - (insert y (insert x T)).card:=by
        rw [hU,card_compl]
      have h3 : (insert y (insert x T)).card=T.card+2:=by
        rw [card_insert_of_notMem (by rw [mem_insert,not_or];exact ⟨hne.symm,hyT⟩),
          hcardT]
      have h4:=card_le_univ (insert y (insert x T))
      omega
    obtain ⟨a,d,ha,hd,hP⟩:=qae0 ih (insert t D) (T.erase t)
      (mem_insert_self t D) z (by norm_num)
      (fun k hk hkA=>by
        rcases mem_insert.mp hkA with h|h
        · exact ne_of_mem_erase hk h
        · exact (hDn k h).2.2 (mem_of_mem_erase hk))
      (qe6 hDl hc hct.symm)
      (by rw [card_insert_of_notMem htD];have:=card_pos.mpr ⟨u₁,hu₁D⟩;omega)
      (fun w hw R hRs ⟨r,hr⟩ hRcl=>by
        by_cases htR : t∈R
        · exact ⟨t,htR,Or.inl rfl⟩
        have hRD : ∀ a∈R,a∈D:=fun a ha=>by
          rcases mem_insert.mp (mem_of_mem_erase (hRs ha)) with h|h
          · exact absurd (h ▸ ha) htR
          · exact h
        have hxw : x≠w:=fun h=>by
          rcases mem_insert.mp (h ▸ hw) with h'|h'
          · exact hxT (h' ▸ htT)
          · exact hxD h'
        obtain ⟨c₁,hc₁,d₁,hd₁R,hd₁w,hcd₁⟩:=qr3 hK hr (u:=x)
          (fun h=>hxD (hRD x h)) (ne_of_mem_erase (hRs hr)) hxw
        refine ⟨c₁,hc₁,Or.inr ⟨d₁,?_,hcd₁⟩⟩
        rcases hDout c₁ (hRD c₁ hc₁) d₁ hcd₁ with h|h
        · exact absurd (hRcl c₁ hc₁ d₁ (mem_erase.mpr ⟨hd₁w,mem_insert_of_mem h⟩)
            hcd₁) hd₁R
        · refine mem_erase.mpr ⟨fun h'=>hd₁R (hRcl c₁ hc₁ d₁
            (mem_erase.mpr ⟨hd₁w,h' ▸ mem_insert_self t D⟩) hcd₁),h⟩)
      (by rw [card_insert_of_notMem htD];omega)
      (fun u hu hut huz=>by
        have huD:=(mem_insert.mp hu).resolve_left hut
        refine ⟨hdeg3 u (hDn u huD).2.1 (hDn u huD).1 huz,fun w hw=>?_,
          fun k₁ hk₁ k₂ hk₂ h₁ h₂=>hsq u k₁ k₂ (hDn u huD).2.1 (hDn u huD).1
            ((hmT _).mp (mem_of_mem_erase hk₁)) ((hmT _).mp (mem_of_mem_erase hk₂))
            h₁ h₂⟩
        rcases hDout u huD w hw with h|h
        · exact Or.inl (mem_insert_of_mem h)
        · by_cases hwt : w=t
          · exact Or.inl (hwt ▸ mem_insert_self t D)
          · exact Or.inr (mem_erase.mpr ⟨hwt,h⟩))
      ⟨u₁,mem_insert_of_mem hu₁D,fun h=>htD (h ▸ hu₁D),hu₁z⟩
    refine hf ⟨a+2,d,by omega,hd,fun i=>?_⟩
    obtain ⟨k,hk,p,hp,hl,hs⟩:=hP i
    have hkT:=mem_of_mem_erase hk
    have hnot : ∀ b,b=x∨b=y→ b∉p.support:=fun b hb h=>by
      rw [← Walk.cons_tail_support,List.mem_cons] at h
      have hbT : b∉T:=by rcases hb with rfl|rfl <;> assumption
      rcases h with h|h
      · exact hbT (h ▸ hkT)
      · rcases mem_insert.mp (hs b h) with h'|h'
        · exact hbT (h' ▸ htT)
        · rcases hb with rfl|rfl
          exacts [hxD h',hyD h']
    have hxp : x∉(p.concat (hTy t htT).symm).support:=by
      rw [Walk.support_concat,List.mem_append,List.mem_singleton,not_or]
      exact ⟨hnot x (Or.inl rfl),hne⟩
    exact ⟨Walk.cons ((hmT k).mp hkT) (p.concat (hTy t htT).symm),
      (Walk.cons_isPath_iff _ _).mpr ⟨hp.concat (hnot y (Or.inr rfl)) _,hxp⟩,
      by rw [Walk.length_cons,Walk.length_concat,hl];ring⟩
  obtain ⟨c₀,hc₀,hc₀y⟩ : ∃ c∈C,c≠y:=by
    by_contra hno'
    have hno : ∀ c∈C,c=y:=fun c hc=>by_contra fun h=>hno' ⟨c,hc,h⟩
    exact hCy (eq_singleton_iff_unique_mem.mpr ⟨hyC,hno⟩)
  obtain ⟨c,hc,hyc⟩:=adj_of_linked hCl hyC hc₀ hc₀y
  have hCc : C.card≤ (insert x T)ᶜ.card:=card_le_card hCB
  rw [card_compl] at hCc
  obtain ⟨a,d,ha,hd,hP⟩:=qae0 ih C T hyC z (by norm_num)
    (fun k hk hkC=>(hCx k hkC).2 hk) hCl
    (one_lt_card.mpr ⟨y,hyC,c,hc,G.ne_of_adj hyc⟩)
    (fun w hw R hRs ⟨r,hr⟩ hRcl=>by
      obtain ⟨c',hc',d',hdR,hdw,hcd⟩:=qr3 hK hr (u:=x)
        (fun h=>(hCx x (mem_of_mem_erase (hRs h))).1 rfl)
        (ne_of_mem_erase (hRs hr)) (hCx w hw).1.symm
      refine ⟨c',hc',Or.inr ⟨d',?_,hcd⟩⟩
      rcases hCout c' (mem_of_mem_erase (hRs hc')) d' hcd with h|h
      · exact absurd (hRcl c' hc' d' (mem_erase.mpr ⟨hdw,h⟩) hcd) hdR
      · exact h)
    (by omega)
    (fun u hu huy huz=>⟨hdeg3 u (hCx u hu).1 huy huz,hCout u hu,
      fun k₁ hk₁ k₂ hk₂ h₁ h₂=>hsq u k₁ k₂ (hCx u hu).1 huy ((hmT _).mp hk₁)
        ((hmT _).mp hk₂) h₁ h₂⟩)
    ⟨c,hc,(G.ne_of_adj hyc).symm,fun h=>(hz c h (hCx c hc).1 (G.ne_of_adj hyc).symm).2 hyc⟩
  refine hf ⟨a+1,d,by omega,hd,fun i=>?_⟩
  obtain ⟨k,hk,p,hp,hl,hs⟩:=hP i
  have hxp : x∉p.support:=by
    rw [← Walk.cons_tail_support,List.mem_cons,not_or]
    exact ⟨fun h=>hxT (h ▸ hk),fun h=>(hCx x (hs x h)).1 rfl⟩
  exact ⟨Walk.cons ((hmT k).mp hk) p,(Walk.cons_isPath_iff _ _).mpr ⟨hp,hxp⟩,
    by rw [Walk.length_cons,hl];ring⟩
end Small2
theorem qap7 : ∀ N,Ca0 2 N:=by
  intro N
  induction N with
  | zero =>
    intro V _ _ G _ x y z h
    exact absurd h (Nat.not_lt_zero _)
  | succ n ihn =>
    intro V _ _ G _ x y z hlt hH
    have ih : Ca0 2 (Fintype.card V+G.edgeFinset.card):=ihn.mono (by omega)
    by_contra hf
    obtain ⟨u,hux,huy,huz⟩:=hH.2.2.1
    have h4 : 4≤ Fintype.card V:=by
      have:=hH.2.2.2 u hux huy huz
      have:=G.degree_lt_card_verts u
      omega
    rcases Nat.lt_or_ge (Fintype.card V) 5 with h5|h5
    · exact hf (qaq0 hH (by omega))
    have hxy:=qq3 ih hH hf
    have hK:=qaf4 ih hH hf h5
    have hH':=qu8 hH
    have hf' : ¬ Adm0 G y x 2:=fun h=>hf (qg1 h)
    have hxz : ∀ zv,z=some zv→ zv≠x→ zv≠y→ ¬ G.Adj x zv :=
      fun zv h1 h2 h3=>qh4 ih hH hf hK hxy h1 h2 h3
    have hyz : ∀ zv,z=some zv→ zv≠x→ zv≠y→ ¬ G.Adj y zv :=
      fun zv h1 h2 h3=>qh4 ih hH' hf' hK (fun h=>hxy h.symm) h1 h3 h2
    rcases le_total (G.degree x) (G.degree y) with hd|hd
    · exact qao7 ih hH hf hK hxy (fun zv h1 h2 h3=>⟨hxz zv h1 h2 h3,hyz zv h1 h2 h3⟩) hd
    · exact qao7 ih hH' hf' hK (fun h=>hxy h.symm)
        (fun zv h1 h2 h3=>⟨hyz zv h1 h3 h2,hxz zv h1 h3 h2⟩) hd
end Cb
section Exported
open Cb
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
  {z : Option V} {q : ℕ}
theorem qas1 (h : Ch0 G x y z 1) : Adm0 G x y 1:=by
  obtain ⟨-,⟨hne,hK⟩,-,-⟩:=h
  obtain ⟨t,ht,hty⟩:=exists_adj_ne hK x y
  have hxt : G.Adj x t:=qr5 ht (by rintro (⟨-,h⟩|⟨h,-⟩);exacts [hty h,hne h])
  obtain ⟨p,hp⟩:=qe3 (Or.inl (notMem_erase x _))
    ((kConn_two_iff.mp hK).2 x t (by simp [(G.ne_of_adj hxt).symm]) y (by simp [hne.symm]))
  have hx : x∉p.bypass.support:=fun h' =>
    notMem_erase x _ (hp x (p.support_bypass_subset_support h'))
  have hl:=qd2 p.bypass hty
  refine ⟨p.bypass.length+1,1,by omega,Or.inl rfl,fun i=>⟨Walk.cons hxt p.bypass,
    (Walk.cons_isPath_iff _ _).mpr ⟨p.bypass_isPath,hx⟩,?_⟩⟩
  have:=i.2
  rw [Walk.length_cons]
  omega
theorem qas0 (h : Ch0 G x y z 2) : Adm0 G x y 2 :=
  qap7 _ V G x y z (Nat.lt_succ_self _) h
theorem qb6 (_ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q) : 3≤ q:=by
  by_contra h
  rcases (by have:=hHyp.1;omega : q=1∨q=2) with rfl|rfl
  · exact hfail (qas1 hHyp)
  · exact hfail (qas0 hHyp)
theorem qy8 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q) :
    5≤ Fintype.card V:=by
  have h3:=qb6 ih hHyp hq4 hfail
  obtain ⟨v,h1,h2,h3'⟩:=hHyp.2.2.1
  have:=hHyp.2.2.2 v h1 h2 h3'
  have:=G.degree_lt_card_verts v
  omega
theorem qb3 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q) : ¬ G.Adj x y :=
  qq3 (ih.toAt hq4) hHyp hfail
theorem qb7 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q) : Kc0 G 2 :=
  qaf4 (ih.toAt hq4) hHyp hfail (qy8 ih hHyp hq4 hfail)
theorem qm6 (_ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (_hq4 : True) (hfail : ¬ Adm0 G x y q) :
    Ch0 G y x z q∧¬ Adm0 G y x q :=
  ⟨qu8 hHyp,fun h=>hfail (qg1 h)⟩
theorem qf3 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q) (zv : V)
    (hz : z=some zv) (hzx : zv≠x) (hzy : zv≠y) : ¬ G.Adj x zv :=
  qh4 (ih.toAt hq4) hHyp hfail (qb7 ih hHyp hq4 hfail)
    (qb3 ih hHyp hq4 hfail) hz hzx hzy
theorem qd5 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q) (zv : V)
    (hz : z=some zv) (hzx : zv≠x) (hzy : zv≠y) : ¬ G.Adj y zv :=
  qh4 (ih.toAt hq4) (qu8 hHyp) (fun h=>hfail (qg1 h))
    (qb7 ih hHyp hq4 hfail) (fun h=>qb3 ih hHyp hq4 hfail h.symm)
    hz hzy hzx
end Exported
end DeanK5
end M8
section M9
namespace DeanK5
open SimpleGraph
variable {V : Type}
inductive Ck0
  | t1
  | t2
  | t3
  deriving DecidableEq
def Ck0.rank : Ck0→ ℕ
  | .t1=>1
  | .t2=>2
  | .t3=>3
def CliqueIn (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a∈A,∀ b∈A,a≠b→ G.Adj a b
def IndepIn (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a∈A,∀ b∈A,¬ G.Adj a b
def Cs0 (G : SimpleGraph V) (x : V) : Ck0→ Finset V→ Finset V→ Prop
  | .t1,S,T=>S=∅∧2≤ T.card∧(∀ t∈T,G.Adj x t)∧CliqueIn G T
  | .t2,S,T=>S.card=2∧2≤ T.card∧(∀ s∈S,G.Adj x s)∧IndepIn G S ∧
      CliqueIn G T∧∀ s∈S,∀ t∈T,G.Adj s t
  | .t3,S,T=>S.card+1≤ T.card∧2≤ T.card∧(∀ t∈T,G.Adj x t)∧IndepIn G S ∧
      IndepIn G T∧∀ s∈S,∀ t∈T,G.Adj s t
structure Cc0 (G : SimpleGraph V) (x y : V) where
  kind : Ck0
  S : Finset V
  T : Finset V
  x_ne_y : x≠y
  x_notMem_S : x∉S
  x_notMem_T : x∉T
  y_notMem_S : y∉S
  y_notMem_T : y∉T
  disj : Disjoint S T
  shape : Cs0 G x kind S T
namespace Cc0
variable {G : SimpleGraph V} {x y : V}
def verts [DecidableEq V] (H : Cc0 G x y) : Finset V:=insert x (H.S∪H.T)
def ell (H : Cc0 G x y) : ℕ :=
  match H.kind with
  | .t1=>H.T.card - 1
  | .t2=>H.T.card
  | .t3=>H.S.card
theorem shape1 (H : Cc0 G x y) (hk : H.kind=.t1) :
    H.S=∅∧2≤ H.T.card∧(∀ t∈H.T,G.Adj x t)∧CliqueIn G H.T:=by
  have h:=H.shape
  rw [hk] at h
  exact h
theorem shape2 (H : Cc0 G x y) (hk : H.kind=.t2) :
    H.S.card=2∧2≤ H.T.card∧(∀ s∈H.S,G.Adj x s)∧IndepIn G H.S ∧
      CliqueIn G H.T∧∀ s∈H.S,∀ t∈H.T,G.Adj s t:=by
  have h:=H.shape
  rw [hk] at h
  exact h
theorem shape3 (H : Cc0 G x y) (hk : H.kind=.t3) :
    H.S.card+1≤ H.T.card∧2≤ H.T.card∧(∀ t∈H.T,G.Adj x t)∧IndepIn G H.S ∧
      IndepIn G H.T∧∀ s∈H.S,∀ t∈H.T,G.Adj s t:=by
  have h:=H.shape
  rw [hk] at h
  exact h
theorem ell_t1 (H : Cc0 G x y) (hk : H.kind=.t1) : H.ell=H.T.card - 1:=by
  unfold ell
  rw [hk]
theorem ell_t2 (H : Cc0 G x y) (hk : H.kind=.t2) : H.ell=H.T.card:=by
  unfold ell
  rw [hk]
theorem ell_t3 (H : Cc0 G x y) (hk : H.kind=.t3) : H.ell=H.S.card:=by
  unfold ell
  rw [hk]
theorem ell_le_card [Fintype V] (H : Cc0 G x y) : H.ell≤ Fintype.card V:=by
  have h1:=card_le_univ H.S
  have h2:=card_le_univ H.T
  unfold ell
  split <;> omega
theorem two_le_T (H : Cc0 G x y) : 2≤ H.T.card:=by
  cases hk : H.kind
  exacts [(H.shape1 hk).2.1,(H.shape2 hk).2.1,(H.shape3 hk).2.1]
section Verts
variable [DecidableEq V]
theorem x_mem_verts (H : Cc0 G x y) : x∈H.verts:=mem_insert_self _ _
theorem S_subset_verts (H : Cc0 G x y) : H.S⊆H.verts:=fun _ h =>
  mem_insert_of_mem (mem_union_left _ h)
theorem T_subset_verts (H : Cc0 G x y) : H.T⊆H.verts:=fun _ h =>
  mem_insert_of_mem (mem_union_right _ h)
theorem y_notMem_verts (H : Cc0 G x y) : y∉H.verts:=by
  simp only [verts,mem_insert,mem_union,not_or]
  exact ⟨H.x_ne_y.symm,H.y_notMem_S,H.y_notMem_T⟩
theorem mem_verts {H : Cc0 G x y} {v : V} : v∈H.verts↔v=x∨v∈H.S∨v∈H.T:=by
  simp [verts]
end Verts
end Cc0
section Constructors
variable {G : SimpleGraph V} {x y : V}
theorem CliqueIn.mono {A B : Finset V} (h : CliqueIn G B) (hAB : A⊆B) : CliqueIn G A :=
  fun a ha b hb=>h a (hAB ha) b (hAB hb)
theorem IndepIn.mono {A B : Finset V} (h : IndepIn G B) (hAB : A⊆B) : IndepIn G A :=
  fun a ha b hb=>h a (hAB ha) b (hAB hb)
theorem qq8 {A B : Finset V} (h : ∀ a∈A,∀ b∈B,G.Adj a b) : Disjoint A B :=
  disjoint_left.mpr fun a ha hb=>G.irrefl (h a ha a hb)
theorem qa0 {A : Finset V} {a b : V} (ha : a∈A) (hb : b∉A) : a≠b :=
  fun h=>hb (h ▸ ha)
def Cc0.mk1 (hxy : x≠y) (T : Finset V) (hT : 2≤ T.card) (hxT : ∀ t∈T,G.Adj x t)
    (hK : CliqueIn G T) (hyT : y∉T) : Cc0 G x y where
  kind:=.t1
  S:=∅
  T:=T
  x_ne_y:=hxy
  x_notMem_S:=notMem_empty x
  x_notMem_T:=fun h=>G.irrefl (hxT x h)
  y_notMem_S:=notMem_empty y
  y_notMem_T:=hyT
  disj:=disjoint_empty_left T
  shape:=⟨rfl,hT,hxT,hK⟩
def Cc0.mk2 (hxy : x≠y) (S T : Finset V) (hS : S.card=2) (hT : 2≤ T.card)
    (hxS : ∀ s∈S,G.Adj x s) (hIS : IndepIn G S) (hKT : CliqueIn G T)
    (hST : ∀ s∈S,∀ t∈T,G.Adj s t) (hxT : x∉T) (hyS : y∉S) (hyT : y∉T) :
    Cc0 G x y where
  kind:=.t2
  S:=S
  T:=T
  x_ne_y:=hxy
  x_notMem_S:=fun h=>G.irrefl (hxS x h)
  x_notMem_T:=hxT
  y_notMem_S:=hyS
  y_notMem_T:=hyT
  disj:=qq8 hST
  shape:=⟨hS,hT,hxS,hIS,hKT,hST⟩
def Cc0.mk3 (hxy : x≠y) (S T : Finset V) (hc : S.card+1≤ T.card) (hT : 2≤ T.card)
    (hxT : ∀ t∈T,G.Adj x t) (hIS : IndepIn G S) (hIT : IndepIn G T)
    (hST : ∀ s∈S,∀ t∈T,G.Adj s t) (hxS : x∉S) (hyS : y∉S) (hyT : y∉T) :
    Cc0 G x y where
  kind:=.t3
  S:=S
  T:=T
  x_ne_y:=hxy
  x_notMem_S:=hxS
  x_notMem_T:=fun h=>G.irrefl (hxT x h)
  y_notMem_S:=hyS
  y_notMem_T:=hyT
  disj:=qq8 hST
  shape:=⟨hc,hT,hxT,hIS,hIT,hST⟩
@[simp] theorem Cc0.mk1_kind {hxy : x≠y} {T : Finset V} {hT hxT hK hyT} :
    (Cc0.mk1 (G:=G) hxy T hT hxT hK hyT).kind=.t1:=rfl
@[simp] theorem Cc0.mk2_kind {hxy : x≠y} {S T : Finset V} {hS hT hxS hIS hKT hST hxT hyS hyT} :
    (Cc0.mk2 (G:=G) hxy S T hS hT hxS hIS hKT hST hxT hyS hyT).kind=.t2:=rfl
@[simp] theorem Cc0.mk3_kind {hxy : x≠y} {S T : Finset V} {hc hT hxT hIS hIT hST hxS hyS hyT} :
    (Cc0.mk3 (G:=G) hxy S T hc hT hxT hIS hIT hST hxS hyS hyT).kind=.t3:=rfl
theorem Cc0.mk1_ell {hxy : x≠y} {T : Finset V} {hT hxT hK hyT} :
    (Cc0.mk1 (G:=G) hxy T hT hxT hK hyT).ell=T.card - 1:=rfl
theorem Cc0.mk2_ell {hxy : x≠y} {S T : Finset V} {hS hT hxS hIS hKT hST hxT hyS hyT} :
    (Cc0.mk2 (G:=G) hxy S T hS hT hxS hIS hKT hST hxT hyS hyT).ell=T.card:=rfl
theorem Cc0.mk3_ell {hxy : x≠y} {S T : Finset V} {hc hT hxT hIS hIT hST hxS hyS hyT} :
    (Cc0.mk3 (G:=G) hxy S T hc hT hxT hIS hIT hST hxS hyS hyT).ell=S.card:=rfl
theorem Cc0.mk3_T {hxy : x≠y} {S T : Finset V} {hc hT hxT hIS hIT hST hxS hyS hyT} :
    (Cc0.mk3 (G:=G) hxy S T hc hT hxT hIS hIT hST hxS hyS hyT).T=T:=rfl
def Cc0.sub3 (H : Cc0 G x y) (hk : H.kind=.t3) (S' T' : Finset V) (hS : S'⊆H.S)
    (hT : T'⊆H.T) (hc : S'.card+1≤ T'.card) (h2 : 2≤ T'.card) : Cc0 G x y :=
  have h:=H.shape3 hk
  Cc0.mk3 H.x_ne_y S' T' hc h2 (fun t ht=>h.2.2.1 t (hT ht)) (h.2.2.2.1.mono hS)
    (h.2.2.2.2.1.mono hT) (fun s hs t ht=>h.2.2.2.2.2 s (hS hs) t (hT ht))
    (fun h'=>H.x_notMem_S (hS h')) (fun h'=>H.y_notMem_S (hS h'))
    (fun h'=>H.y_notMem_T (hT h'))
variable [DecidableEq V]
theorem qa9' {P : V→ Prop} {a : V} {A : Finset V} (ha : P a) (hA : ∀ c∈A,P c) :
    ∀ c∈insert a A,P c:=fun c hc=>by
  rcases mem_insert.mp hc with rfl|hc
  exacts [ha,hA c hc]
theorem qb0 {P : V→ Prop} {a b : V} (ha : P a) (hb : P b) :
    ∀ c∈({a,b} : Finset V),P c :=
  qa9' ha fun _ hc=>(mem_singleton.mp hc) ▸ hb
theorem qa2' {a c : V} {A : Finset V} (h₁ : c≠a) (h₂ : c∉A) : c∉insert a A:=by
  simp [h₁,h₂]
theorem qf5 {a b c : V} (ha : c≠a) (hb : c≠b) : c∉({a,b} : Finset V):=by
  simp [ha,hb]
theorem qo7 {a b : V} (h : G.Adj a b) : CliqueIn G {a,b} :=
  qb0 (qb0 (fun h'=>absurd rfl h') fun _=>h)
    (qb0 (fun _=>h.symm) fun h'=>absurd rfl h')
theorem qai9 {a b : V} (h : ¬ G.Adj a b) : IndepIn G {a,b} :=
  qb0 (qb0 (G.irrefl) h) (qb0 (fun h'=>h h'.symm) G.irrefl)
theorem IndepIn.insert {A : Finset V} {a : V} (hA : IndepIn G A) (ha : ∀ c∈A,¬ G.Adj a c) :
    IndepIn G (insert a A) :=
  qa9' (qa9' G.irrefl ha)
    fun c hc=>qa9' (fun h=>ha c hc h.symm) (hA c hc)
end Constructors
section PathsIn
variable {G : SimpleGraph V}
def Pi0 (G : SimpleGraph V) (A : Finset V) (u v : V) (n : ℕ) : Prop :=
  ∃ p : G.Walk u v,p.IsPath∧p.length=n∧∀ c∈p.support,c∈A
theorem Pi0.mono {A B : Finset V} {u v : V} {n : ℕ} (h : Pi0 G A u v n) (hAB : A⊆B) :
    Pi0 G B u v n:=by
  obtain ⟨p,hp,hl,hs⟩:=h
  exact ⟨p,hp,hl,fun c hc=>hAB (hs c hc)⟩
theorem Pi0.len {A : Finset V} {u v : V} {n m : ℕ} (h : Pi0 G A u v n) (e : n=m) :
    Pi0 G A u v m :=
  e ▸ h
theorem Pi0.nil {A : Finset V} {u : V} (hu : u∈A) : Pi0 G A u u 0 :=
  ⟨Walk.nil,Walk.IsPath.nil,rfl,fun c hc=>by
    rw [Walk.support_nil,List.mem_singleton] at hc
    exact hc ▸ hu⟩
variable [DecidableEq V]
theorem Pi0.cons {A : Finset V} {u w v : V} {n : ℕ} (h : G.Adj u w) (hp : Pi0 G A w v n)
    (hu : u∉A) : Pi0 G (insert u A) u v (n+1):=by
  obtain ⟨p,hp,hl,hs⟩:=hp
  refine ⟨Walk.cons h p,(Walk.cons_isPath_iff h p).mpr ⟨hp,fun hm=>hu (hs u hm)⟩,
    by rw [Walk.length_cons,hl],fun c hc=>?_⟩
  rw [Walk.support_cons,List.mem_cons] at hc
  rcases hc with rfl|hc
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (hs c hc)
theorem Pi0.concat {A : Finset V} {u w v : V} {n : ℕ} (hp : Pi0 G A u w n)
    (h : G.Adj w v) (hv : v∉A) : Pi0 G (insert v A) u v (n+1):=by
  obtain ⟨p,hp,hl,hs⟩:=hp
  refine ⟨p.concat h,hp.concat (fun hm=>hv (hs v hm)) h,by rw [Walk.length_concat,hl],
    fun c hc=>?_⟩
  rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hc
  rcases hc with hc|rfl
  · exact mem_insert_of_mem (hs c hc)
  · exact mem_insert_self _ _
theorem Pi0.edge {u v : V} (h : G.Adj u v) : Pi0 G {u,v} u v 1 :=
  (Pi0.nil (mem_singleton_self v)).cons h (by simpa using h.ne)
theorem CliqueIn.insert {K : Finset V} {a : V} (hK : CliqueIn G K) (ha : ∀ t∈K,G.Adj a t) :
    CliqueIn G (insert a K):=by
  intro u hu v hv huv
  rw [mem_insert] at hu hv
  rcases hu with rfl|hu <;> rcases hv with rfl|hv
  · exact absurd rfl huv
  · exact ha v hv
  · exact (ha u hu).symm
  · exact hK u hu v hv huv
theorem qg9 : ∀ (j : ℕ) (K : Finset V),CliqueIn G K→ ∀ u∈K,∀ v∈K,u≠v →
    1≤ j→ j+1≤ K.card→ Pi0 G K u v j
  | 0,_,_,_,_,_,_,_,h,_=>absurd h (by norm_num)
  | 1,K,hK,u,hu,v,hv,huv,_,_ =>
    (Pi0.edge (hK u hu v hv huv)).mono (by
      intro c hc
      rw [mem_insert,mem_singleton] at hc
      rcases hc with rfl|rfl
      exacts [hu,hv])
  | j+2,K,hK,u,hu,v,hv,huv,_,hc=>by
    obtain ⟨w,hw,hwuv⟩:=exists_mem_notMem_of_card_lt_card (s:={u,v}) (t:=K)
      (lt_of_le_of_lt card_le_two (by omega))
    simp only [mem_insert,mem_singleton,not_or] at hwuv
    have hp:=qg9 (j+1) (K.erase u) (hK.mono (erase_subset u K)) w
      (mem_erase.mpr ⟨hwuv.1,hw⟩) v (mem_erase.mpr ⟨huv.symm,hv⟩) hwuv.2
      (by omega) (by rw [card_erase_of_mem hu];omega)
    refine ((hp.cons (hK u hu w hw (Ne.symm hwuv.1)) (notMem_erase u K)).mono ?_).len rfl
    rw [insert_erase hu]
theorem qk4 : ∀ (m : ℕ) (A B : Finset V),(∀ a∈A,∀ b∈B,G.Adj b a) →
    ∀ a∈A,∀ b∈B,m+1≤ A.card→ m+1≤ B.card→ Pi0 G (A∪B) b a (2*m+1)
  | 0,A,B,hAB,a,ha,b,hb,_,_ =>
    (Pi0.edge (hAB a ha b hb)).mono (by
      intro c hc
      rw [mem_insert,mem_singleton] at hc
      rcases hc with rfl|rfl
      exacts [mem_union_right _ hb,mem_union_left _ ha])
  | m+1,A,B,hAB,a,ha,b,hb,hA,hB=>by
    obtain ⟨a',ha',ha'a⟩:=exists_mem_ne (by omega : 1 < A.card) a
    obtain ⟨b',hb',hb'b⟩:=exists_mem_ne (by omega : 1 < B.card) b
    have hp:=qk4 m (A.erase a') (B.erase b) (fun c hc d hd =>
      hAB c (mem_of_mem_erase hc) d (mem_of_mem_erase hd)) a
      (mem_erase.mpr ⟨ha'a.symm,ha⟩) b' (mem_erase.mpr ⟨hb'b,hb'⟩)
      (by rw [card_erase_of_mem ha'];omega) (by rw [card_erase_of_mem hb];omega)
    have h1 : a'∉A.erase a'∪B.erase b:=by
      rw [mem_union,not_or]
      exact ⟨notMem_erase a' A,
        fun h=>G.irrefl (hAB a' ha' a' (mem_of_mem_erase h))⟩
    have h2 : b∉insert a' (A.erase a'∪B.erase b):=by
      rw [mem_insert,mem_union,not_or,not_or]
      refine ⟨fun h=>?_,fun h=>G.irrefl (hAB b (mem_of_mem_erase h) b hb),
        notMem_erase b B⟩
      subst h
      exact G.irrefl (hAB _ ha' _ hb)
    refine (((hp.cons (hAB a' ha' b' hb').symm h1).cons (hAB a' ha' b hb) h2).mono ?_).len
      (by ring)
    intro c hc
    simp only [mem_insert,mem_union,mem_erase] at hc
    rcases hc with rfl|rfl|⟨-,hc⟩|⟨-,hc⟩
    · exact mem_union_right _ hb
    · exact mem_union_left _ ha'
    · exact mem_union_left _ hc
    · exact mem_union_right _ hc
theorem qx5 (m : ℕ) {A B : Finset V} (hAB : ∀ a∈A,∀ b∈B,G.Adj b a)
    {b b' : V} (hb : b∈B) (hb' : b'∈B) (hne : b≠b') (hA : m+1≤ A.card)
    (hB : m+2≤ B.card) : Pi0 G (A∪B) b b' (2*m+2):=by
  obtain ⟨a,ha⟩:=card_pos.mp (by omega : 0 < A.card)
  have hp:=qk4 m A (B.erase b') (fun c hc d hd =>
    hAB c hc d (mem_of_mem_erase hd)) a ha b (mem_erase.mpr ⟨hne,hb⟩) hA
    (by rw [card_erase_of_mem hb'];omega)
  have h1 : b'∉A∪B.erase b':=by
    rw [mem_union,not_or]
    exact ⟨fun h=>G.irrefl (hAB b' h b' hb'),notMem_erase b' B⟩
  refine ((hp.concat (hAB a ha b' hb').symm h1).mono ?_).len rfl
  intro c hc
  simp only [mem_insert,mem_union,mem_erase] at hc
  rcases hc with rfl|hc|⟨-,hc⟩
  · exact mem_union_right _ hb'
  · exact mem_union_left _ hc
  · exact mem_union_right _ hc
end PathsIn
section CorePaths
variable {G : SimpleGraph V} [DecidableEq V] {x y : V}
theorem Cc0.subset_verts {H : Cc0 G x y} {A : Finset V}
    (h : ∀ c∈A,c=x∨c∈H.S∨c∈H.T) : A⊆H.verts :=
  fun c hc=>Cc0.mem_verts.mpr (h c hc)
theorem qx1 (H : Cc0 G x y) (hk : H.kind=.t1) {t : V} (ht : t∈H.T) :
    ∀ j∈Finset.Icc 1 (H.ell+1),Pi0 G H.verts x t j:=by
  intro j hj
  rw [mem_Icc,H.ell_t1 hk] at hj
  obtain ⟨hS,hT,hxT,hK⟩:=H.shape1 hk
  refine (qg9 j _ (hK.insert hxT) x (mem_insert_self _ _) t
    (mem_insert_of_mem ht) (fun h=>H.x_notMem_T (h ▸ ht)) hj.1 ?_).mono ?_
  · rw [card_insert_of_notMem H.x_notMem_T]
    omega
  · intro c hc
    rw [Cc0.verts,hS,empty_union]
    exact hc
theorem ql6 (H : Cc0 G x y) (hk : H.kind=.t2) {t : V} (ht : t∈H.T) :
    ∀ j∈Finset.Icc 2 (H.ell+2),Pi0 G H.verts x t j:=by
  intro j hj
  rw [mem_Icc,H.ell_t2 hk] at hj
  obtain ⟨hS,hT,hxS,-,hKT,hST⟩:=H.shape2 hk
  obtain ⟨s₁,hs₁,s₂,hs₂,hne⟩:=one_lt_card.mp (by omega : 1 < H.S.card)
  have hs₂T : s₂∉H.T:=disjoint_left.mp H.disj hs₂
  have hs₁K : s₁∉insert s₂ H.T:=by
    rw [Finset.mem_insert,not_or]
    exact ⟨hne,disjoint_left.mp H.disj hs₁⟩
  have hxK : x∉insert s₁ (insert s₂ H.T):=by
    simp only [Finset.mem_insert,not_or]
    exact ⟨(hxS s₁ hs₁).ne,(hxS s₂ hs₂).ne,H.x_notMem_T⟩
  have hsub : insert x (insert s₁ (insert s₂ H.T))⊆H.verts:=Cc0.subset_verts fun c hc=>by
    simp only [mem_insert] at hc
    rcases hc with rfl|rfl|rfl|hc
    exacts [Or.inl rfl,Or.inr (Or.inl hs₁),Or.inr (Or.inl hs₂),Or.inr (Or.inr hc)]
  rcases Nat.lt_or_ge j 3 with hj3|hj3
  · exact ((((Pi0.nil (mem_insert_of_mem ht)).cons (hST s₁ hs₁ t ht) hs₁K).cons
      (hxS s₁ hs₁) hxK).mono hsub).len (by omega)
  · obtain ⟨t',ht',ht't⟩:=exists_mem_ne (by omega : 1 < H.T.card) t
    have hp:=qg9 (j - 2) _ (hKT.insert (hST s₂ hs₂)) t' (mem_insert_of_mem ht')
      t (mem_insert_of_mem ht) ht't (by omega)
      (by rw [card_insert_of_notMem hs₂T];omega)
    exact (((hp.cons (hST s₁ hs₁ t' ht') hs₁K).cons (hxS s₁ hs₁) hxK).mono hsub).len (by omega)
theorem qh8 (H : Cc0 G x y) (hk : H.kind=.t2) {s : V} (hs : s∈H.S) :
    ∀ j∈insert 1 (Finset.Icc 3 (H.ell+2)),Pi0 G H.verts x s j:=by
  intro j hj
  obtain ⟨hS,hT,hxS,-,hKT,hST⟩:=H.shape2 hk
  rw [mem_insert,mem_Icc,H.ell_t2 hk] at hj
  rcases hj with rfl|hj
  · refine (Pi0.edge (hxS s hs)).mono (Cc0.subset_verts fun c hc=>?_)
    rw [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl
    exacts [Or.inl rfl,Or.inr (Or.inl hs)]
  obtain ⟨s',hs',hs's⟩:=exists_mem_ne (by omega : 1 < H.S.card) s
  obtain ⟨t',ht'⟩:=card_pos.mp (by omega : 0 < H.T.card)
  have hsT : s∉H.T:=disjoint_left.mp H.disj hs
  have hs'K : s'∉insert s H.T:=by
    rw [Finset.mem_insert,not_or]
    exact ⟨hs's,disjoint_left.mp H.disj hs'⟩
  have hxK : x∉insert s' (insert s H.T):=by
    simp only [Finset.mem_insert,not_or]
    exact ⟨(hxS s' hs').ne,(hxS s hs).ne,H.x_notMem_T⟩
  have hsub : insert x (insert s' (insert s H.T))⊆H.verts:=Cc0.subset_verts fun c hc=>by
    simp only [mem_insert] at hc
    rcases hc with rfl|rfl|rfl|hc
    exacts [Or.inl rfl,Or.inr (Or.inl hs'),Or.inr (Or.inl hs),Or.inr (Or.inr hc)]
  have hp:=qg9 (j - 2) _ (hKT.insert (hST s hs)) t' (mem_insert_of_mem ht') s
    (mem_insert_self _ _) (fun h=>hsT (h ▸ ht')) (by omega)
    (by rw [card_insert_of_notMem hsT];omega)
  exact (((hp.cons (hST s' hs' t' ht') hs'K).cons (hxS s' hs') hxK).mono hsub).len (by omega)
theorem ql4 (H : Cc0 G x y) (hk : H.kind=.t3) {A : Finset V}
    (hA : A⊆H.T) (hcard : H.ell+1≤ A.card) {t : V} (ht : t∈A) (i : Fin (H.ell+1)) :
    Pi0 G (insert x (H.S∪A)) x t (1+2*i.val):=by
  obtain ⟨-,-,hxT,-,-,hST⟩:=H.shape3 hk
  have hi:=i.isLt
  have hAB : ∀ a∈A,∀ b∈insert x H.S,G.Adj b a:=by
    intro a ha b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact hxT a (hA ha)
    · exact hST b hb a (hA ha)
  have hB : (insert x H.S).card=H.ell+1:=by
    rw [card_insert_of_notMem H.x_notMem_S,H.ell_t3 hk]
  refine ((qk4 i.val A _ hAB t ht x (mem_insert_self _ _) (by omega)
    (by omega)).mono ?_).len (by ring)
  intro c hc
  simp only [mem_union,mem_insert] at hc ⊢
  tauto
theorem ql5 (H : Cc0 G x y) (hk : H.kind=.t3) {t : V} (ht : t∈H.T) :
    ∀ i : Fin (H.ell+1),Pi0 G H.verts x t (1+2*i.val):=fun i =>
  ql4 H hk subset_rfl (by have:=(H.shape3 hk).1;rw [H.ell_t3 hk];omega) ht i
theorem qr0 (H : Cc0 G x y) (hk : H.kind=.t3) {s t₀ : V} (hs : s∈H.S)
    (ht₀ : t₀∈H.T) : ∀ i : Fin H.ell,Pi0 G (H.verts.erase t₀) x s (2+2*i.val):=by
  intro i
  obtain ⟨hc,-,hxT,-,-,hST⟩:=H.shape3 hk
  have hl:=H.ell_t3 hk
  have hi:=i.isLt
  have hAB : ∀ a∈H.T.erase t₀,∀ b∈insert x H.S,G.Adj b a:=by
    intro a ha b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact hxT a (mem_of_mem_erase ha)
    · exact hST b hb a (mem_of_mem_erase ha)
  have hB : (insert x H.S).card=H.ell+1:=by
    rw [card_insert_of_notMem H.x_notMem_S,hl]
  have hA : (H.T.erase t₀).card=H.T.card - 1:=card_erase_of_mem ht₀
  refine ((qx5 i.val hAB (mem_insert_self x H.S)
    (mem_insert_of_mem hs) (fun h=>H.x_notMem_S (h ▸ hs)) (by omega)
    (by omega)).mono ?_).len (by ring)
  intro c hc
  rw [mem_erase]
  simp only [mem_union,mem_insert,mem_erase] at hc
  rcases hc with ⟨hct,hcT⟩|rfl|hcS
  · exact ⟨hct,H.T_subset_verts hcT⟩
  · exact ⟨fun h=>H.x_notMem_T (h ▸ ht₀),H.x_mem_verts⟩
  · exact ⟨fun h=>disjoint_left.mp H.disj hcS (h ▸ ht₀),H.S_subset_verts hcS⟩
theorem qah5 (H : Cc0 G x y) {t : V} (ht : t∈H.T) :
    ∃ a d : ℕ,1≤ a∧(d=1∨d=2) ∧
      ∀ i : Fin (H.ell+1),Pi0 G H.verts x t (a+i.val*d):=by
  cases hk : H.kind
  · refine ⟨1,1,le_rfl,Or.inl rfl,fun i=>?_⟩
    have hi:=i.isLt
    exact qx1 H hk ht _ (mem_Icc.mpr ⟨by omega,by omega⟩)
  · refine ⟨2,1,by norm_num,Or.inl rfl,fun i=>?_⟩
    have hi:=i.isLt
    exact ql6 H hk ht _ (mem_Icc.mpr ⟨by omega,by omega⟩)
  · exact ⟨1,2,le_rfl,Or.inr rfl,fun i=>(ql5 H hk ht i).len (by ring)⟩
theorem qah6 (H : Cc0 G x y) {s : V} (hs : s∈H.S) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
      ∀ i : Fin H.ell,Pi0 G H.verts x s (a+i.val*d):=by
  cases hk : H.kind
  · rw [(H.shape1 hk).1] at hs
    exact absurd hs (notMem_empty s)
  · refine ⟨3,1,by norm_num,Or.inl rfl,fun i=>?_⟩
    have hi:=i.isLt
    exact qh8 H hk hs _
      (mem_insert_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩))
  · obtain ⟨t₀,ht₀⟩:=card_pos.mp (by have:=H.two_le_T;omega : 0 < H.T.card)
    exact ⟨2,2,le_rfl,Or.inr rfl,fun i =>
      ((qr0 H hk hs ht₀ i).mono (erase_subset _ _)).len (by ring)⟩
end CorePaths
section Fact3
variable {G : SimpleGraph V} {x y : V}
theorem qj9 {A : Finset V} {r : V} {n a d : ℕ} (hd : d=1∨d=2)
    (hP : ∀ i : Fin n,Pi0 G A x r (a+i.val*d)) {Q : G.Walk r y} (hQ : Q.IsPath)
    (hQA : ∀ c∈Q.support,c∈A→ c=r) (ha : 2≤ a+Q.length) : Adm0 G x y n:=by
  refine ⟨a+Q.length,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl,hs⟩:=hP i
  obtain ⟨h1,h2,-⟩:=qa3 hp hQ fun c hc1 hc2=>hQA c hc2 (hs c hc1)
  exact ⟨p.append Q,h1,by rw [h2,hl];ring⟩
variable [DecidableEq V]
theorem qu5 (H : Cc0 G x y) {q : ℕ} (hq : ¬ Adm0 G x y q) {r : V}
    (hr : r∈H.T) {Q : G.Walk r y} (hQ : Q.IsPath) (hQA : ∀ c∈Q.support,c∈H.verts→ c=r)
    (hQl : 1≤ Q.length) : H.ell+2≤ q:=by
  by_contra hlt
  obtain ⟨a,d,ha,hd,hP⟩:=qah5 H hr
  exact hq (qc0 (by omega) (qj9 hd hP hQ hQA (by omega)))
theorem qak8 (H : Cc0 G x y) {q : ℕ} (hq : ¬ Adm0 G x y q) {r : V}
    (hr : r∈H.S) {Q : G.Walk r y} (hQ : Q.IsPath) (hQA : ∀ c∈Q.support,c∈H.verts→ c=r)
    (hQl : 1≤ Q.length) : H.ell+1≤ q:=by
  by_contra hlt
  obtain ⟨a,d,ha,hd,hP⟩:=qah6 H hr
  exact hq (qc0 (by omega) (qj9 hd hP hQ hQA (by omega)))
variable [Fintype V]
theorem qah3 {A : Finset V} {c t : V} (hc : Rc0 G Aᶜ y c) (ht : t∈A)
    (hct : G.Adj c t) :
    ∃ Q : G.Walk t y,Q.IsPath∧(∀ v∈Q.support,v∈A→ v=t)∧1≤ Q.length:=by
  obtain ⟨w,hw⟩:=hc
  obtain ⟨p,hp,hps,-⟩:=qz1 w
  have hout : ∀ v∈p.reverse.support,v∉A:=fun v hv =>
    mem_compl.mp (hw v (hps (by simpa using hv)))
  refine ⟨Walk.cons hct.symm p.reverse,
    (Walk.cons_isPath_iff _ _).mpr ⟨hp.reverse,fun h=>hout t h ht⟩,fun v hv hvA=>?_,
    by simp⟩
  rw [Walk.support_cons,List.mem_cons] at hv
  rcases hv with rfl|hv
  · rfl
  · exact absurd hvA (hout v hv)
theorem qac6 (hG : Kc0 G 2) {A : Finset V} {u : V} (hx : x∈A) (hy : y∉A)
    (hu : u∈A) (hux : u≠x) :
    ∃ r∈A,r≠x∧∃ Q : G.Walk r y,Q.IsPath∧(∀ v∈Q.support,v∈A→ v=r) ∧
      1≤ Q.length:=by
  obtain ⟨-,hl⟩:=kConn_two_iff.mp hG
  have hyx : y≠x:=fun h=>hy (h ▸ hx)
  obtain ⟨w,hw⟩:=hl x y (by simp [hyx]) u (by simp [hux])
  obtain ⟨p,hp,hps,-⟩:=qz1 w
  obtain ⟨r,hr,q,hqs,hqA,hqp⟩:=qe9 (G:=G) (·∈A) p hu
  have hrx : r≠x:=fun h =>
    notMem_erase x _ (h ▸ hw r (hps (hqs r q.end_mem_support)))
  refine ⟨r,hr,hrx,q.reverse,(hqp hp).reverse,
    fun v hv hvA=>hqA v (by simpa using hv) hvA,?_⟩
  have:=qd2 q (fun h=>hy (h ▸ hr))
  rw [Walk.length_reverse]
  omega
theorem qak9 (hG : Kc0 G 2) (H : Cc0 G x y) {q : ℕ}
    (hq : ¬ Adm0 G x y q) : H.ell+1≤ q:=by
  obtain ⟨t,ht⟩:=card_pos.mp (by have:=H.two_le_T;omega : 0 < H.T.card)
  obtain ⟨r,hr,hrx,Q,hQ,hQA,hQl⟩:=qac6 hG H.x_mem_verts H.y_notMem_verts
    (H.T_subset_verts ht) (fun h=>H.x_notMem_T (h ▸ ht))
  rcases Cc0.mem_verts.mp hr with h|h|h
  · exact absurd h hrx
  · exact qak8 H hq h hQ hQA hQl
  · have:=qu5 H hq h hQ hQA hQl
    omega
theorem qj7 (H : Cc0 G x y) {q : ℕ} (hq : ¬ Adm0 G x y q) {c t : V}
    (hc : Rc0 G H.vertsᶜ y c) (ht : t∈H.T) (hct : G.Adj c t) : H.ell+2≤ q:=by
  obtain ⟨Q,hQ,hQA,hQl⟩:=qah3 hc (H.T_subset_verts ht) hct
  exact qu5 H hq ht hQ hQA hQl
theorem qt1 (hG : Kc0 G 2) (H : Cc0 G x y) (hk : H.kind=.t1) {q : ℕ}
    (hq : ¬ Adm0 G x y q) : H.ell+2≤ q:=by
  obtain ⟨t,ht⟩:=card_pos.mp (by have:=H.two_le_T;omega : 0 < H.T.card)
  obtain ⟨r,hr,hrx,Q,hQ,hQA,hQl⟩:=qac6 hG H.x_mem_verts H.y_notMem_verts
    (H.T_subset_verts ht) (fun h=>H.x_notMem_T (h ▸ ht))
  rcases Cc0.mem_verts.mp hr with h|h|h
  · exact absurd h hrx
  · rw [(H.shape1 hk).1] at h
    exact absurd h (notMem_empty r)
  · exact qu5 H hq h hQ hQA hQl
end Fact3
section Selection
def qr6 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : Option V) (a b : V) :
    Prop :=
  G.degree a≤ G.degree b ∧
    (G.degree a=G.degree b→ ∀ w,z=some w→ G.dist a w≤ G.dist b w)
variable {G : SimpleGraph V} {x y : V}
def Ibc0 (H : Cc0 G x y) : Prop :=
  (∀ H' : Cc0 G x y,H.kind.rank≤ H'.kind.rank) ∧
    ∀ H' : Cc0 G x y,H'.kind=H.kind →
      H'.ell≤ H.ell∧(H'.ell=H.ell→ H'.T.card≤ H.T.card)
def Ioc0 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (z : Option V)
    (H : Cc0 G x y) : Prop :=
  Ibc0 H∧(∀ H' : Cc0 G y x,H.kind.rank≤ H'.kind.rank) ∧
    ∀ H' : Cc0 G y x,H'.kind.rank=H.kind.rank→ qr6 G z x y
theorem Ibc0.ell_ge {H : Cc0 G x y} (hH : Ibc0 H) (H' : Cc0 G x y)
    (hk : H'.kind=H.kind) : H'.ell≤ H.ell :=
  (hH.2 H' hk).1
theorem Ibc0.rank_ge {H : Cc0 G x y} (hH : Ibc0 H) {k : Ck0}
    (hk : H.kind=k) (H' : Cc0 G x y) : k.rank≤ H'.kind.rank :=
  hk ▸ hH.1 H'
theorem qn9 {P : ℕ→ Prop} (B : ℕ) (hP : ∃ n,P n) (hB : ∀ n,P n→ n≤ B) :
    ∃ n,P n∧∀ m,P m→ m≤ n:=by
  classical
  obtain ⟨n,hn⟩:=hP
  exact ⟨Nat.findGreatest P B,Nat.findGreatest_spec (hB n hn) hn,
    fun m hm=>Nat.le_findGreatest (hB m hm) hm⟩
theorem qu4 [Fintype V] (k : Ck0) (h : ∃ H : Cc0 G x y,H.kind=k) :
    ∃ H : Cc0 G x y,H.kind=k∧∀ H' : Cc0 G x y,H'.kind=k →
      H'.ell≤ H.ell∧(H'.ell=H.ell→ H'.T.card≤ H.T.card):=by
  obtain ⟨m,⟨H₁,hk₁,hm₁⟩,hmax⟩ :=
    qn9 (P:=fun m=>∃ H : Cc0 G x y,H.kind=k∧H.ell=m)
      (Fintype.card V) (h.elim fun H hH=>⟨H.ell,H,hH,rfl⟩)
      (fun m ⟨H,_,hm⟩=>hm ▸ H.ell_le_card)
  obtain ⟨n,⟨H,hk,hm,hn⟩,hnmax⟩ :=
    qn9 (P:=fun n=>∃ H : Cc0 G x y,H.kind=k∧H.ell=m∧H.T.card=n)
      (Fintype.card V) ⟨_,H₁,hk₁,hm₁,rfl⟩ (fun n ⟨H,_,_,hn⟩=>hn ▸ card_le_univ _)
  refine ⟨H,hk,fun H' hk'=>⟨?_,fun he=>?_⟩⟩
  · rw [hm]
    exact hmax _ ⟨H',hk',rfl⟩
  · rw [hn]
    exact hnmax _ ⟨H',hk',he.trans hm,rfl⟩
variable [Fintype V] [DecidableRel G.Adj]
theorem qaa3 (z : Option V) (a b : V) : qr6 G z a b∨qr6 G z b a:=by
  rcases lt_trichotomy (G.degree a) (G.degree b) with h|h|h
  · exact Or.inl ⟨h.le,fun e=>absurd e h.ne⟩
  · cases z with
    | none=>exact Or.inl ⟨h.le,fun _ w hw=>by cases hw⟩
    | some w =>
      rcases le_total (G.dist a w) (G.dist b w) with h'|h'
      · exact Or.inl ⟨h.le,fun _ w' hw'=>by cases hw';exact h'⟩
      · exact Or.inr ⟨h.ge,fun _ w' hw'=>by cases hw';exact h'⟩
  · exact Or.inr ⟨h.le,fun e=>absurd e h.ne⟩
theorem qu3 [DecidableEq V] (hG : Kc0 G 2) (hxy : x≠y) (hadj : ¬ G.Adj x y) :
    Nonempty (Cc0 G x y):=by
  by_cases h : ∃ t∈G.neighborFinset x,∃ t'∈G.neighborFinset x,G.Adj t t'
  · obtain ⟨t,ht,t',ht',htt'⟩:=h
    rw [mem_neighborFinset] at ht ht'
    exact ⟨Cc0.mk1 hxy {t,t'} (card_pair htt'.ne).ge (qb0 ht ht')
      (qo7 htt') (qf5 (fun h=>hadj (h ▸ ht)) (fun h=>hadj (h ▸ ht')))⟩
  · simp only [not_exists,not_and] at h
    have hd:=qe8 hG x
    rw [← card_neighborFinset_eq_degree] at hd
    exact ⟨Cc0.mk3 hxy ∅ (G.neighborFinset x) (by rw [card_empty];omega) hd
      (fun t ht=>(mem_neighborFinset _ _ _).mp ht) (fun a ha=>absurd ha (notMem_empty a))
      h (fun s hs=>absurd hs (notMem_empty s)) (notMem_empty x)
      (notMem_empty y) (fun hy=>hadj ((mem_neighborFinset _ _ _).mp hy))⟩
theorem qj0 (z : Option V) (r₀ : ℕ) (h₁ : ∀ H : Cc0 G x y,r₀≤ H.kind.rank)
    (h₂ : ∀ H : Cc0 G y x,r₀≤ H.kind.rank) (H₀ : Cc0 G x y) (hH₀ : H₀.kind.rank=r₀)
    (hpref : ∀ H' : Cc0 G y x,H'.kind.rank=r₀→ qr6 G z x y) :
    ∃ H : Cc0 G x y,Ioc0 G x y z H:=by
  obtain ⟨H,hk,hbest⟩:=qu4 H₀.kind ⟨H₀,rfl⟩
  have hr : H.kind.rank=r₀:=by rw [hk,hH₀]
  refine ⟨H,⟨fun H'=>hr ▸ h₁ H',fun H' hk'=>hbest H' (hk'.trans hk)⟩,fun H'=>hr ▸ h₂ H',
    fun H' hH'=>hpref H' (hH'.trans hr)⟩
theorem qu2 [DecidableEq V] (hG : Kc0 G 2) (hxy : x≠y) (hadj : ¬ G.Adj x y)
    (z : Option V) :
    (∃ H : Cc0 G x y,Ioc0 G x y z H) ∨
      ∃ H : Cc0 G y x,Ioc0 G y x z H:=by
  classical
  obtain ⟨H₁⟩:=qu3 hG hxy hadj
  have hP : ∃ r,(∃ H : Cc0 G x y,H.kind.rank=r)∨∃ H : Cc0 G y x,H.kind.rank=r :=
    ⟨_,Or.inl ⟨H₁,rfl⟩⟩
  have hm₁ : ∀ H : Cc0 G x y,Nat.find hP≤ H.kind.rank:=fun H =>
    Nat.find_min' hP (Or.inl ⟨H,rfl⟩)
  have hm₂ : ∀ H : Cc0 G y x,Nat.find hP≤ H.kind.rank:=fun H =>
    Nat.find_min' hP (Or.inr ⟨H,rfl⟩)
  by_cases hB : ∃ H : Cc0 G y x,H.kind.rank=Nat.find hP
  · obtain ⟨H₂,hH₂⟩:=hB
    by_cases hA : ∃ H : Cc0 G x y,H.kind.rank=Nat.find hP
    · obtain ⟨H₀,hH₀⟩:=hA
      rcases qaa3 (G:=G) z x y with h|h
      · exact Or.inl (qj0 z _ hm₁ hm₂ H₀ hH₀ fun _ _=>h)
      · exact Or.inr (qj0 z _ hm₂ hm₁ H₂ hH₂ fun _ _=>h)
    · exact Or.inr (qj0 z _ hm₂ hm₁ H₂ hH₂ fun H' hH'=>absurd ⟨H',hH'⟩ hA)
  · obtain ⟨H₀,hH₀⟩:=(Nat.find_spec hP).resolve_right hB
    exact Or.inl (qj0 z _ hm₁ hm₂ H₀ hH₀ fun H' hH'=>absurd ⟨H',hH'⟩ hB)
end Selection
section Claim33
variable {G : SimpleGraph V} {x y : V}
theorem qe1 [DecidableRel G.Adj] {T : Finset V} {v : V}
    (h : 0 < (T.filter (G.Adj v)).card) : ∃ t∈T,G.Adj v t:=by
  obtain ⟨t,ht⟩:=card_pos.mp h
  exact ⟨t,(mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
variable [DecidableEq V]
theorem qg7 (hmin : ∀ H' : Cc0 G x y,2≤ H'.kind.rank) (hxy : x≠y) {v t : V}
    (hxv : G.Adj x v) (hxt : G.Adj x t) (hvt : G.Adj v t) (hvy : v≠y) (hty : t≠y) : False :=
  absurd (hmin (Cc0.mk1 hxy {v,t} (card_pair hvt.ne).ge (qb0 hxv hxt)
    (qo7 hvt) (qf5 hvy.symm hty.symm))) (by simp [Ck0.rank])
theorem qab5 (hmin : ∀ H' : Cc0 G x y,3≤ H'.kind.rank) (hxy : x≠y)
    {v s t₁ t₂ : V} (h12 : t₁≠t₂) (hn12 : ¬ G.Adj t₁ t₂) (hx₁ : G.Adj x t₁) (hx₂ : G.Adj x t₂)
    (hv₁ : G.Adj v t₁) (hv₂ : G.Adj v t₂) (hs₁ : G.Adj s t₁) (hs₂ : G.Adj s t₂) (hvs : G.Adj v s)
    (hxv : x≠v) (hxs : x≠s) (hvy : v≠y) (hsy : s≠y) (h1y : t₁≠y) (h2y : t₂≠y) :
    False :=
  absurd (hmin (Cc0.mk2 hxy {t₁,t₂} {v,s} (card_pair h12)
    (card_pair hvs.ne).ge (qb0 hx₁ hx₂) (qai9 hn12) (qo7 hvs)
    (qb0 (qb0 hv₁.symm hs₁.symm) (qb0 hv₂.symm hs₂.symm))
    (qf5 hxv hxs) (qf5 h1y.symm h2y.symm) (qf5 hvy.symm hsy.symm)))
    (by simp [Ck0.rank])
variable [DecidableRel G.Adj]
theorem qt4 (hmin : ∀ H' : Cc0 G x y,3≤ H'.kind.rank) {H : Cc0 G x y}
    (hk : H.kind=.t3) {v : V} (hv : v∉H.verts) (hvy : v≠y)
    (h2 : 2≤ (H.T.filter (G.Adj v)).card) : ∀ s∈H.S,¬ G.Adj v s:=by
  intro s hs hvs
  obtain ⟨-,-,hxT,-,hIT,hST⟩:=H.shape3 hk
  obtain ⟨t₁,ht₁,t₂,ht₂,h12⟩:=one_lt_card.mp (by omega :
    1 < (H.T.filter (G.Adj v)).card)
  rw [mem_filter] at ht₁ ht₂
  exact qab5 hmin H.x_ne_y h12 (hIT _ ht₁.1 _ ht₂.1) (hxT _ ht₁.1) (hxT _ ht₂.1)
    ht₁.2 ht₂.2 (hST s hs _ ht₁.1) (hST s hs _ ht₂.1) hvs (qa0 H.x_mem_verts hv)
    (qa0 hs H.x_notMem_S).symm hvy (qa0 hs H.y_notMem_S)
    (qa0 ht₁.1 H.y_notMem_T) (qa0 ht₂.1 H.y_notMem_T)
variable [Fintype V]
theorem qv0 (H : Cc0 G x y) (v : V) :
    (G.neighborFinset v∩H.verts).card ≤
      (if G.Adj v x then 1 else 0)+(H.S.filter (G.Adj v)).card+(H.T.filter (G.Adj v)).card:=by
  have e : G.neighborFinset v∩H.verts=(insert x (H.S∪H.T)).filter (G.Adj v):=by
    ext c
    simp [Cc0.verts,and_comm]
  rw [e,filter_insert,filter_union]
  have:=card_union_le (H.S.filter (G.Adj v)) (H.T.filter (G.Adj v))
  split_ifs
  · have:=card_insert_le x (H.S.filter (G.Adj v)∪H.T.filter (G.Adj v))
    omega
  · omega
theorem qw6 {H : Cc0 G x y} (hk : H.kind=.t3) {v : V}
    (h1 : G.Adj v x→ ∀ t∈H.T,¬ G.Adj v t)
    (h2 : 2≤ (H.T.filter (G.Adj v)).card→ ∀ s∈H.S,¬ G.Adj v s)
    (h3 : (H.T.filter (G.Adj v)).card≤ H.S.card+1)
    (h4 : G.Adj v x→ ¬ ∀ s∈H.S,G.Adj v s) :
    (G.neighborFinset v∩H.verts).card≤ H.ell+1 ∧
      ((G.neighborFinset v∩H.verts).card=H.ell+1→ ¬ G.Adj v x ∧
        ((H.S.filter (G.Adj v)).card=0∧(H.T.filter (G.Adj v)).card=H.ell+1 ∨
          (H.T.filter (G.Adj v)).card=1∧(H.S.filter (G.Adj v)).card=H.ell)):=by
  have hl:=H.ell_t3 hk
  have hc:=qv0 H v
  have hSf:=card_filter_le H.S (G.Adj v)
  by_cases hvx : G.Adj v x
  · rw [if_pos hvx,card_filter_eq_zero_iff.mpr (h1 hvx)] at hc
    have hlt : (H.S.filter (G.Adj v)).card < H.S.card :=
      lt_of_le_of_ne hSf fun he=>h4 hvx (card_filter_eq_iff.mp he)
    exact ⟨by omega,fun he=>absurd he (by omega)⟩
  · rw [if_neg hvx] at hc
    by_cases h2T : 2≤ (H.T.filter (G.Adj v)).card
    · have h0:=card_filter_eq_zero_iff.mpr (h2 h2T)
      exact ⟨by omega,fun he=>⟨hvx,Or.inl ⟨h0,by omega⟩⟩⟩
    · exact ⟨by omega,fun he=>⟨hvx,Or.inr ⟨by omega,by omega⟩⟩⟩
theorem qad0 {H : Cc0 G x y} (hH : Ibc0 H) (hk : H.kind=.t1) {v : V}
    (hv : v∉H.verts) (hvy : v≠y) :
    (G.neighborFinset v∩H.verts).card≤ H.ell+1 ∧
      ((G.neighborFinset v∩H.verts).card=H.ell+1→ ∃ t∈H.T,G.Adj v t):=by
  obtain ⟨hS,hT,hxT,hK⟩:=H.shape1 hk
  have hl:=H.ell_t1 hk
  have hc:=qv0 H v
  rw [hS,filter_empty,card_empty] at hc
  have hvT : v∉H.T:=fun h=>hv (H.T_subset_verts h)
  have hTf:=card_filter_le H.T (G.Adj v)
  refine ⟨?_,fun he=>qe1 ?_⟩
  · by_contra hlt
    have hvx : G.Adj v x:=by
      by_contra h
      rw [if_neg h] at hc
      omega
    rw [if_pos hvx] at hc
    have hall : ∀ t∈H.T,G.Adj v t:=card_filter_eq_iff.mp (by omega)
    have:=hH.ell_ge (Cc0.mk1 H.x_ne_y (insert v H.T)
      (by rw [card_insert_of_notMem hvT];omega) (qa9' hvx.symm hxT)
      (hK.insert hall) (qa2' hvy.symm H.y_notMem_T)) (by simp [hk])
    rw [Cc0.mk1_ell,card_insert_of_notMem hvT] at this
    omega
  · split_ifs at hc <;> omega
theorem qac9 {H : Cc0 G x y} (hH : Ibc0 H) (hk : H.kind=.t2) {v : V}
    (hv : v∉H.verts) (hvy : v≠y) :
    (G.neighborFinset v∩H.verts).card≤ H.ell+1 ∧
      ((G.neighborFinset v∩H.verts).card=H.ell+1→ ∃ t∈H.T,G.Adj v t):=by
  obtain ⟨hS2,hT,hxS,hIS,hKT,hST⟩:=H.shape2 hk
  have hl:=H.ell_t2 hk
  have hc:=qv0 H v
  have hvT : v∉H.T:=fun h=>hv (H.T_subset_verts h)
  have hSf:=card_filter_le H.S (G.Adj v)
  have hTf:=card_filter_le H.T (G.Adj v)
  have hx0 : G.Adj v x→ (H.S.filter (G.Adj v)).card=0:=fun hvx =>
    card_filter_eq_zero_iff.mpr fun s hs hvs=>qg7 (hH.rank_ge hk) H.x_ne_y
      hvx.symm (hxS s hs) hvs hvy (qa0 hs H.y_notMem_S)
  refine ⟨?_,fun he=>qe1 ?_⟩
  · by_contra hlt
    by_cases hvx : G.Adj v x
    · rw [if_pos hvx,hx0 hvx] at hc
      omega
    rw [if_neg hvx] at hc
    have hallS : ∀ s∈H.S,G.Adj v s:=card_filter_eq_iff.mp (by omega)
    have hallT : ∀ t∈H.T,G.Adj v t:=card_filter_eq_iff.mp (by omega)
    have:=hH.ell_ge (Cc0.mk2 H.x_ne_y H.S (insert v H.T) hS2
      (by rw [card_insert_of_notMem hvT];omega) hxS hIS (hKT.insert hallT)
      (fun s hs=>qa9' (hallS s hs).symm (hST s hs))
      (qa2' (qa0 H.x_mem_verts hv) H.x_notMem_T) H.y_notMem_S
      (qa2' hvy.symm H.y_notMem_T)) (by simp [hk])
    rw [Cc0.mk2_ell,card_insert_of_notMem hvT] at this
    omega
  · by_contra h0
    by_cases hvx : G.Adj v x
    · rw [if_pos hvx,hx0 hvx] at hc
      omega
    · rw [if_neg hvx] at hc
      omega
theorem qac8 {H : Cc0 G x y} (hH : Ibc0 H) (hk : H.kind=.t3) {v : V}
    (hv : v∉H.verts) (hvy : v≠y) :
    (G.neighborFinset v∩H.verts).card≤ H.ell+1 ∧
      ((G.neighborFinset v∩H.verts).card=H.ell+1→ ¬ G.Adj v x ∧
        ((H.S.filter (G.Adj v)).card=0∧(H.T.filter (G.Adj v)).card=H.ell+1 ∨
          (H.T.filter (G.Adj v)).card=1∧(H.S.filter (G.Adj v)).card=H.ell)):=by
  obtain ⟨hc3,hT2,hxT,hIS,hIT,hST⟩:=H.shape3 hk
  have hmin : ∀ H' : Cc0 G x y,3≤ H'.kind.rank:=hH.rank_ge hk
  have hxv : x≠v:=qa0 H.x_mem_verts hv
  have hvS : v∉H.S:=fun h=>hv (H.S_subset_verts h)
  have hvT : v∉H.T:=fun h=>hv (H.T_subset_verts h)
  have h1 : G.Adj v x→ ∀ t∈H.T,¬ G.Adj v t:=fun hvx t ht hvt =>
    qg7 (fun H'=>le_trans (by norm_num) (hmin H')) H.x_ne_y hvx.symm (hxT t ht) hvt
      hvy (qa0 ht H.y_notMem_T)
  have h2:=qt4 hmin hk hv hvy
  refine qw6 hk h1 h2 ?_ ?_
  · by_contra hlt
    have:=hH.ell_ge (Cc0.mk3 H.x_ne_y (insert v H.S) (H.T.filter (G.Adj v))
      (by rw [card_insert_of_notMem hvS];omega) (by omega)
      (fun t ht=>hxT t (mem_filter.mp ht).1) (hIS.insert (h2 (by omega)))
      (hIT.mono (filter_subset _ _))
      (qa9' (fun t ht=>(mem_filter.mp ht).2)
        fun s hs t ht=>hST s hs t (mem_filter.mp ht).1)
      (qa2' hxv H.x_notMem_S) (qa2' hvy.symm H.y_notMem_S)
      (fun h=>H.y_notMem_T (mem_filter.mp h).1)) (by simp [hk])
    rw [Cc0.mk3_ell,card_insert_of_notMem hvS,H.ell_t3 hk] at this
    omega
  · intro hvx hall
    have:=hH.2 (Cc0.mk3 H.x_ne_y H.S (insert v H.T)
      (by rw [card_insert_of_notMem hvT];omega)
      (by rw [card_insert_of_notMem hvT];omega) (qa9' hvx.symm hxT)
      hIS (hIT.insert (h1 hvx)) (fun s hs=>qa9' (hall s hs).symm (hST s hs))
      H.x_notMem_S H.y_notMem_S (qa2' hvy.symm H.y_notMem_T)) (by simp [hk])
    rw [Cc0.mk3_ell,Cc0.mk3_T,card_insert_of_notMem hvT,H.ell_t3 hk] at this
    have:=this.2 rfl
    omega
theorem ql7 {H : Cc0 G x y} (hH : Ibc0 H) {v : V} (hv : v∉H.verts)
    (hvy : v≠y) :
    (G.neighborFinset v∩H.verts).card≤ H.ell+1 ∧
      ((G.neighborFinset v∩H.verts).card=H.ell+1→ ∃ t∈H.T,G.Adj v t):=by
  cases hk : H.kind
  · exact qad0 hH hk hv hvy
  · exact qac9 hH hk hv hvy
  · obtain ⟨h1,h2⟩:=qac8 hH hk hv hvy
    refine ⟨h1,fun he=>qe1 ?_⟩
    rcases (h2 he).2 with ⟨-,h⟩|⟨h,-⟩ <;> omega
end Claim33
section Flat
variable {G : SimpleGraph V} {x y : V} [DecidableEq V]
def Ifo0 (H Hf : Cc0 G x y) (t₀ : V) : Prop :=
  H.kind=.t3∧t₀∈H.T∧Hf.kind=.t3∧Hf.T=H.T.erase t₀ ∧
    ((H.T.card=H.S.card+1∧∃ s₀∈H.S,Hf.S=H.S.erase s₀) ∨
      (H.S.card+2≤ H.T.card∧Hf.S=H.S))
theorem qak6 (H : Cc0 G x y) (hk : H.kind=.t3) {t₀ : V} (ht₀ : t₀∈H.T)
    (h3 : 3≤ H.T.card) : ∃ Hf : Cc0 G x y,Ifo0 H Hf t₀:=by
  have hc:=(H.shape3 hk).1
  have hTe : (H.T.erase t₀).card=H.T.card - 1:=card_erase_of_mem ht₀
  by_cases hM : H.T.card=H.S.card+1
  · obtain ⟨s₀,hs₀⟩:=card_pos.mp (by omega : 0 < H.S.card)
    have hSe : (H.S.erase s₀).card=H.S.card - 1:=card_erase_of_mem hs₀
    exact ⟨H.sub3 hk (H.S.erase s₀) (H.T.erase t₀) (erase_subset _ _)
      (erase_subset _ _) (by omega) (by omega),hk,ht₀,rfl,rfl,
      Or.inl ⟨hM,s₀,hs₀,rfl⟩⟩
  · exact ⟨H.sub3 hk H.S (H.T.erase t₀) subset_rfl (erase_subset _ _) (by omega)
      (by omega),hk,ht₀,rfl,rfl,Or.inr ⟨by omega,rfl⟩⟩
theorem Ifo0.S_subset {H Hf : Cc0 G x y} {t₀ : V} (hf : Ifo0 H Hf t₀) :
    Hf.S⊆H.S:=by
  rcases hf.2.2.2.2 with ⟨-,s₀,-,hS⟩|⟨-,hS⟩
  · rw [hS]
    exact erase_subset _ _
  · exact hS.subset
theorem Ifo0.T_subset {H Hf : Cc0 G x y} {t₀ : V} (hf : Ifo0 H Hf t₀) :
    Hf.T⊆H.T:=by
  rw [hf.2.2.2.1]
  exact erase_subset _ _
theorem Ifo0.verts_subset {H Hf : Cc0 G x y} {t₀ : V} (hf : Ifo0 H Hf t₀) :
    Hf.verts⊆H.verts :=
  insert_subset_insert x (union_subset_union hf.S_subset hf.T_subset)
theorem Ifo0.t₀_notMem {H Hf : Cc0 G x y} {t₀ : V} (hf : Ifo0 H Hf t₀) :
    t₀∉Hf.verts:=by
  rw [Cc0.mem_verts,hf.2.2.2.1]
  rintro (h|h|h)
  · exact H.x_notMem_T (h ▸ hf.2.1)
  · exact disjoint_left.mp H.disj (hf.S_subset h) hf.2.1
  · exact notMem_erase t₀ _ h
variable [Fintype V] [DecidableRel G.Adj]
def Ft0 (z : Option V) (H : Cc0 G x y) (t₀ : V) : Prop :=
  H.kind=.t3∧3≤ H.T.card∧(∀ c,Rc0 G H.vertsᶜ y c→ c=y) ∧
    G.neighborFinset x=H.T∧G.neighborFinset y=H.T∧t₀∈H.T ∧
    ∃ d d₀,Rc0 G H.vertsᶜ d d₀∧G.Adj d₀ t₀∧d≠y∧z≠some d
theorem qp4 {z : Option V} {H : Cc0 G x y} {t₀ : V}
    (htr : Ft0 z H t₀) : ∃ Hf : Cc0 G x y,Ifo0 H Hf t₀ :=
  qak6 H htr.1 htr.2.2.2.2.2.1 htr.2.1
theorem qac3 {H Hf : Cc0 G x y} {t₀ : V} (hH : Ibc0 H)
    (hNx : G.neighborFinset x=H.T) (hf : Ifo0 H Hf t₀) {v : V} (hv : v∉Hf.verts)
    (hvy : v≠y) (hvt : v≠t₀) :
    (G.neighborFinset v∩Hf.verts).card≤ Hf.ell+1 ∧
      ((G.neighborFinset v∩Hf.verts).card=Hf.ell+1→ ∃ t∈Hf.T,G.Adj v t):=by
  have hTsub:=hf.T_subset
  obtain ⟨hk,ht₀,hfk,hfT,hfS⟩:=hf
  obtain ⟨hc3,hT2,hxT,hIS,hIT,hST⟩:=H.shape3 hk
  have hmin : ∀ H' : Cc0 G x y,3≤ H'.kind.rank:=hH.rank_ge hk
  have hvx : ¬ G.Adj v x:=by
    intro h
    have hvT : v∈H.T:=by
      rw [← hNx]
      exact (mem_neighborFinset _ _ _).mpr h.symm
    refine hv (Hf.T_subset_verts ?_)
    rw [hfT]
    exact mem_erase.mpr ⟨hvt,hvT⟩
  have h2:=qt4 hmin hfk hv hvy
  have hTf:=card_filter_le Hf.T (G.Adj v)
  have hTe : Hf.T.card=H.T.card - 1:=by rw [hfT,card_erase_of_mem ht₀]
  have h3 : (Hf.T.filter (G.Adj v)).card≤ Hf.S.card+1:=by
    rcases hfS with ⟨hTS,s₀,hs₀,hS⟩|⟨hTS,hS⟩
    · have:=card_pos.mpr ⟨s₀,hs₀⟩
      rw [hS,card_erase_of_mem hs₀]
      omega
    · by_contra hlt
      rw [hS] at hlt
      have hvS : v∉H.S:=fun h=>hv (Hf.S_subset_verts (by rw [hS];exact h))
      have h2' : ∀ s∈H.S,¬ G.Adj v s:=by
        rw [← hS]
        exact h2 (by omega)
      have:=hH.ell_ge (Cc0.mk3 H.x_ne_y (insert v H.S) (Hf.T.filter (G.Adj v))
        (by rw [card_insert_of_notMem hvS];omega) (by omega)
        (fun t ht=>hxT t (hTsub (mem_filter.mp ht).1)) (hIS.insert h2')
        (hIT.mono ((filter_subset _ _).trans hTsub))
        (qa9' (fun t ht=>(mem_filter.mp ht).2) fun s hs t ht =>
          hST s hs t (hTsub (mem_filter.mp ht).1))
        (qa2' (qa0 Hf.x_mem_verts hv) H.x_notMem_S)
        (qa2' hvy.symm H.y_notMem_S)
        (fun h=>H.y_notMem_T (hTsub (mem_filter.mp h).1))) (by simp [hk])
      rw [Cc0.mk3_ell,card_insert_of_notMem hvS,H.ell_t3 hk] at this
      omega
  have key:=qw6 hfk (fun h=>absurd h hvx) h2 h3 (fun h=>absurd h hvx)
  refine ⟨key.1,fun he=>qe1 ?_⟩
  rcases (key.2 he).2 with ⟨-,h⟩|⟨h,-⟩ <;> omega
theorem qs0 {z : Option V} {H Hf : Cc0 G x y} {t₀ : V}
    (htr : Ft0 z H t₀) (hf : Ifo0 H Hf t₀) (hyz : ∀ w,z=some w→ ¬ G.Adj y w) :
    ∃ a b : V,a≠b∧a≠y∧b≠y∧z≠some a∧z≠some b ∧
      Rc0 G Hf.vertsᶜ y a∧Rc0 G Hf.vertsᶜ y b:=by
  obtain ⟨-,-,-,-,hNy,ht₀,d,d₀,hd,hd₀,hdy,hdz⟩:=htr
  have hcompl : H.vertsᶜ⊆Hf.vertsᶜ:=compl_subset_compl.mpr hf.verts_subset
  have ht₀f : t₀∈Hf.vertsᶜ:=mem_compl.mpr hf.t₀_notMem
  have hyt₀ : G.Adj y t₀:=by
    rw [← mem_neighborFinset,hNy]
    exact ht₀
  have hr₀ : Rc0 G Hf.vertsᶜ y t₀ :=
    Rc0.adj (mem_compl.mpr Hf.y_notMem_verts) ht₀f hyt₀
  refine ⟨t₀,d,qa0 (H.T_subset_verts ht₀) (mem_compl.mp hd.left_mem),
    qa0 ht₀ H.y_notMem_T,hdy,fun h=>hyz t₀ h hyt₀,hdz,hr₀,?_⟩
  exact (hr₀.trans (Rc0.adj ht₀f (hcompl hd.right_mem) hd₀.symm)).trans (hd.mono hcompl).symm
end Flat
end DeanK5
end M9
section M10
namespace DeanK5
open SimpleGraph
variable {V : Type}
section Components
variable [DecidableEq V] {G : SimpleGraph V} {Y : Finset V} {u v : V}
noncomputable def ci0 (G : SimpleGraph V) (Y : Finset V) (u : V) : Finset V:=by
  classical
  exact Y.filter (Rc0 G Y u)
omit [DecidableEq V] in
theorem mem_compIn : v∈ci0 G Y u↔Rc0 G Y u v:=by
  classical
  unfold ci0
  exact mem_filter.trans ⟨And.right,fun h=>⟨h.right_mem,h⟩⟩
omit [DecidableEq V] in
theorem qe7 : ci0 G Y u⊆Y :=
  fun _ h=>(mem_compIn.mp h).right_mem
theorem qo6 {a : V} (ha : u∈ci0 G Y v) (hb : G.Adj u a) :
    a∈ci0 G Y v∨a∉Y:=by
  by_cases h : a∈Y
  · exact Or.inl (mem_compIn.mpr ((mem_compIn.mp ha).trans
      (Rc0.adj (qe7 ha) h hb)))
  · exact Or.inr h
theorem qk3 : Lk0 G (ci0 G Y u):=by
  apply qa4 u
  intro a ha
  obtain ⟨p,hp⟩:=mem_compIn.mp ha
  have hu : u∈ci0 G Y u:=mem_compIn.mpr (Rc0.refl (hp u p.start_mem_support))
  exact ⟨p,qb9 (D:=(·∉Y)) (fun _ hb _ hc=>qo6 hb hc) p hu
    (fun b hb hc=>hc (hp b hb))⟩
end Components
namespace Cr
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
private theorem outside_mem {A : Finset V} {v : V} : v∈Aᶜ↔v∉A :=
  mem_compl
private theorem qt5 {H : Cc0 G x y}
    (hxy : ¬ G.Adj x y) (hC : ci0 G H.vertsᶜ y={y}) :
    G.neighborFinset y⊆H.S∪H.T:=by
  intro v hv
  have hyv:=(G.mem_neighborFinset y v).mp hv
  have hvH : v∈H.verts:=by
    by_contra hn
    have hm:=mem_compIn.mpr (Rc0.adj (outside_mem.mpr H.y_notMem_verts)
      (outside_mem.mpr hn) hyv)
    rw [hC,mem_singleton] at hm
    exact hyv.ne hm.symm
  exact mem_union.mpr ((Cc0.mem_verts.mp hvH).resolve_left
    (fun hvx=>hxy (hvx ▸ hyv.symm)))
omit [DecidableEq V] in
private theorem qab0 (H : Cc0 G x y) (hopt : Ioc0 G x y z H)
    (J : Cc0 G y x) (hk : J.kind=H.kind) {B : Finset V}
    (hy : G.neighborFinset y⊆B) (hx : B⊆G.neighborFinset x) :
    G.neighborFinset x=B∧G.neighborFinset y=B:=by
  have hdeg:=(hopt.2.2 J (congrArg Ck0.rank hk)).1
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree] at hdeg
  exact ⟨(eq_of_subset_of_card_le hx (hdeg.trans (card_le_card hy))).symm,
    eq_of_subset_of_card_le hy ((card_le_card hx).trans hdeg)⟩
private theorem singleton_twin (hK : Kc0 G 2) (hxy : ¬ G.Adj x y)
    (H : Cc0 G x y) (hopt : Ioc0 G x y z H)
    (hC : ci0 G H.vertsᶜ y={y}) :
    (H.kind=.t2→ G.neighborFinset x=H.S∧G.neighborFinset y=H.S) ∧
    (H.kind=.t1∨H.kind=.t3→ G.neighborFinset x=H.T∧G.neighborFinset y=H.T):=by
  have hsub:=qt5 hxy hC
  have h2 : 2≤ (G.neighborFinset y).card:=by
    rw [card_neighborFinset_eq_degree]
    exact qe8 hK y
  have hn : x∉G.neighborFinset y:=fun h=>hxy ((G.mem_neighborFinset y x).mp h).symm
  have hy : ∀ v∈G.neighborFinset y,G.Adj y v:=fun v=>(G.mem_neighborFinset y v).mp
  have hrank : ∀ J : Cc0 G y x,H.kind.rank≤ J.kind.rank:=hopt.2.1
  have htwin : ∀ (J : Cc0 G y x),J.kind=H.kind→ ∀ B : Finset V,
      G.neighborFinset y⊆B→ (∀ v∈B,G.Adj x v) →
      G.neighborFinset x=B∧G.neighborFinset y=B :=
    fun J hk B hb hx=>qab0 H hopt J hk hb fun v hv =>
      (G.mem_neighborFinset x v).mpr (hx v hv)
  constructor
  · intro hk
    obtain ⟨hs,ht,hxS,hIS,hKT,hST⟩:=H.shape2 hk
    have hyS : G.neighborFinset y⊆H.S:=by
      intro v hv
      rcases mem_union.mp (hsub hv) with hs'|ht'
      · exact hs'
      obtain ⟨w,hw,hwv⟩:=exists_mem_ne (by omega : 1 < (G.neighborFinset y).card) v
      have hvw : G.Adj v w:=(mem_union.mp (hsub hw)).elim
        (fun hwS=>(hST w hwS v ht').symm) (fun hwT=>hKT v ht' w hwT hwv.symm)
      exact (qg7 (fun J=>by simpa [hk,Ck0.rank] using hrank J)
        H.x_ne_y.symm (hy v hv) (hy w hw) hvw
        (qa0 hv hn) (qa0 hw hn)).elim
    have hS:=eq_of_subset_of_card_le hyS (by omega)
    let J:=Cc0.mk2 H.x_ne_y.symm H.S H.T hs ht
      (fun s h=>hy s (hS ▸ h)) hIS hKT hST H.y_notMem_T H.x_notMem_S H.x_notMem_T
    exact htwin J hk.symm H.S hyS hxS
  · rintro (hk|hk)
    · obtain ⟨hs,-,hxT,hKT⟩:=H.shape1 hk
      rw [hs,empty_union] at hsub
      let J:=Cc0.mk1 H.x_ne_y.symm (G.neighborFinset y) h2 hy (hKT.mono hsub) hn
      exact htwin J hk.symm H.T hsub hxT
    · obtain ⟨hc,-,hxT,hIS,hIT,hST⟩:=H.shape3 hk
      have hmin : ∀ J : Cc0 G y x,2≤ J.kind.rank:=fun J =>
        le_trans (by simp [hk,Ck0.rank]) (hrank J)
      have hside : G.neighborFinset y⊆H.S∨G.neighborFinset y⊆H.T:=by
        by_cases hs : G.neighborFinset y⊆H.S
        · exact Or.inl hs
        · right
          obtain ⟨t,hty,htS⟩:=not_subset.mp hs
          have htT:=(mem_union.mp (hsub hty)).resolve_left htS
          intro v hv
          refine (mem_union.mp (hsub hv)).resolve_left fun hvS=>?_
          exact qg7 hmin H.x_ne_y.symm (hy v hv) (hy t hty) (hST v hvS t htT)
            (qa0 hv hn) (qa0 hty hn)
      have hind:=hside.elim hIS.mono hIT.mono
      let J:=Cc0.mk3 H.x_ne_y.symm ∅ (G.neighborFinset y) (by rw [card_empty];omega) h2 hy
        (by simp [IndepIn]) hind (by simp) (by simp) (by simp) hn
      have hdeg:=(hopt.2.2 J (congrArg Ck0.rank hk.symm)).1
      have hcard : H.T.card≤ (G.neighborFinset y).card:=by
        rw [card_neighborFinset_eq_degree]
        exact (card_le_card (show H.T⊆G.neighborFinset x from fun t ht =>
          (G.mem_neighborFinset x t).mpr (hxT t ht))).trans (by simpa using hdeg)
      exact htwin J hk.symm H.T (hside.resolve_left fun hs=>by
        have:=card_le_card hs
        omega) hxT
end Cr
section Reduction
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem qb2 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G (univ\H.verts) y={y}) :
    (H.kind=.t2→ G.neighborFinset x=H.S∧G.neighborFinset y=H.S) ∧
    (H.kind=.t1∨H.kind=.t3→ G.neighborFinset x=H.T∧G.neighborFinset y=H.T) :=
  Cr.singleton_twin (qb7 ih hHyp hq4 hfail)
    (qb3 ih hHyp hq4 hfail) H hopt hC
end Reduction
namespace Cr
open Cb
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem qaf8 {A B : Finset V} {s t u : V} {m n : ℕ}
    (hP : Pi0 G A s t m) (hQ : Pi0 G B t u n)
    (hAB : ∀ v∈A,v∈B→ v=t) : ∃ p : G.Walk s u,p.IsPath∧p.length=m+n:=by
  obtain ⟨p,hp,hpl,hps⟩:=hP
  obtain ⟨r,hr,hrl,hrs⟩:=hQ
  have hh:=qa3 hp hr (fun v hv hw=>hAB v (hps v hv) (hrs v hw))
  exact ⟨p.append r,hh.1,by rw [hh.2.1,hpl,hrl]⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem qah0 {A : Finset V} {p n a b e d : ℕ}
    (hp : 1≤ p) (hn : 1≤ n) (hab : 2≤ a+b)
    (he : e=1∨e=2) (hd : d=1∨d=2)
    (hQ : ∀ j : Fin n,∃ t,∃ B : Finset V,Pi0 G B t y (b+j.val*d) ∧
      (∀ i : Fin p,Pi0 G A x t (a+i.val*e))∧∀ v∈A,v∈B→ v=t) :
    Adm0 G x y (p+n - 1):=by
  obtain ⟨c,f,hc,hf,hsum⟩:=qi9 hp hn he hd a b
  refine ⟨c,f,hab.trans hc,hf,fun k=>?_⟩
  obtain ⟨i,j,hij⟩:=hsum k
  obtain ⟨t,B,hB,hA,hAB⟩:=hQ j
  rw [← hij]
  exact qaf8 (hA i) hB hAB
omit [DecidableRel G.Adj] in
private theorem qx2 {H : Cc0 G x y} {d : V}
    {D : Finset V} (hD : D=ci0 G H.vertsᶜ d) :
    ∀ v∈D,∀ w,G.Adj v w→ w∈D∨w∈H.verts:=by
  subst D
  intro v hv w hadj
  exact (qo6 hv hadj).imp_right (fun h=>by simpa using h)
private theorem qad5 (hK : Kc0 G 2) {A D : Finset V} {v : V}
    (hv : v∉D) (hvA : v∉A) (hD : D.Nonempty)
    (hbound : ∀ c∈D,∀ w,G.Adj c w→ w∈D∨w∈A) :
    ∃ t∈A,∃ c∈D,G.Adj c t:=by
  have hcut:=qq9 hK hD (singleton_nonempty v)
    (disjoint_singleton_right.mpr hv) (by
      intro c hc w hw h
      have hwv:=mem_singleton.mp hw
      subst w
      exact (hbound c hc v h).elim hv hvA)
  obtain ⟨t,ht⟩:=card_pos.mp (by omega : 0 <
    ((D.biUnion fun c=>G.neighborFinset c)\D).card)
  obtain ⟨ht₁,ht₂⟩:=mem_sdiff.mp ht
  obtain ⟨c,hc,hct⟩:=mem_biUnion.mp ht₁
  have h:=(G.mem_neighborFinset c t).mp hct
  exact ⟨t,(hbound c hc t h).resolve_left ht₂,c,hc,h⟩
private theorem qj5 {A : Finset V} (hxy : x≠y) (hx : x∉A) (hy : y∉A) :
    A.card+2≤ Fintype.card V:=by
  have h:=card_le_univ (insert x (insert y A))
  rw [card_insert_of_notMem (qa2' hxy hx),card_insert_of_notMem hy] at h
  omega
private theorem qp0 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hK : Kc0 G 2)
    {D B : Finset V} {t c : V} {loss : ℕ}
    (hD : Lk0 G D) (hxD : x∉D) (hyD : y∉D)
    (hxB : x∉B) (hyB : y∉B) (hDB : Disjoint D B)
    (ht : t∈B) (hc : c∈D) (hct : G.Adj c t)
    (hcl : ∀ v∈D,∀ w,G.Adj v w→ w∈D∨w∈B)
    (hord : ∃ v∈D,z≠some v) (hloss : loss < q)
    (hcount : ∀ v∈D,(G.neighborFinset v∩B.erase t).card≤ loss+1) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2)∧∀ i : Fin (q - loss),∃ k∈B.erase t,
      Pi0 G (insert k (insert t D)) k t (a+i.val*d):=by
  classical
  let A:=insert t D
  let K:=B.erase t
  have htD:=disjoint_right.mp hDB ht
  have htA : t∈A:=mem_insert_self _ _
  have hKA : ∀ k∈K,k∉A:=by
    intro k hk
    obtain ⟨hnt,hkB⟩:=mem_erase.mp hk
    exact qa2' hnt (disjoint_right.mp hDB hkB)
  have hnd : D.Nonempty:=⟨c,hc⟩
  have hA : Lk0 G A:=qe6 hD hc hct.symm
  have hcard : 2≤ A.card:=by
    change 2≤ (insert t D).card
    rw [card_insert_of_notMem htD]
    exact Nat.succ_le_succ (card_pos.mpr hnd)
  have hxA : x∉A:=qa2' (fun h=>hxB (h ▸ ht)) hxD
  have hyA : y∉A:=qa2' (fun h=>hyB (h ▸ ht)) hyD
  have hsize:=qj5 hHyp.2.1.1 hxA hyA
  have hcut : ∀ w∈A,∀ v∈A.erase w,∃ u∈A.erase w,
      (u=t∨∃ k∈K,G.Adj u k)∧Rc0 G (A.erase w) u v:=by
    intro w hw v hv
    obtain ⟨R,hRA,hvR,hRcl,hR⟩:=qg2 (G:=G) (A.erase w) hv
    by_cases htR : t∈R
    · exact ⟨t,hRA htR,Or.inl rfl,(hR t htR).symm⟩
    obtain ⟨u,hu,k,hkR,hkw,huk⟩:=qr3 hK hvR (fun hx=>hxA (mem_of_mem_erase
      (hRA hx))) (ne_of_mem_erase hv) (fun h=>hxA (h ▸ hw))
    have huD : u∈D :=
      (mem_insert.mp (mem_of_mem_erase (hRA hu))).resolve_left (fun h=>htR (h ▸ hu))
    have hkA : k∉A:=fun hk=>hkR (hRcl u hu k (mem_erase.mpr ⟨hkw,hk⟩) huk)
    have hkB:=(hcl u huD k huk).resolve_left (fun hk=>hkA (mem_insert_of_mem hk))
    exact ⟨u,hRA hu,Or.inr ⟨k,mem_erase.mpr
      ⟨fun h=>hkA (h ▸ htA),hkB⟩,huk⟩,(hR u hu).symm⟩
  let Z : Finset (A : Set V):=univ.filter fun v=>∃ k∈K,G.Adj v.1 k
  have hZ (v : (A : Set V)) : v∈Z↔∃ k∈K,G.Adj v.1 k:=by
    simp [Z]
  let J:=av0 (G.induce (A : Set V)) Z
  let r : (A : Set V):=⟨t,htA⟩
  have hroot : Rt0 J none (some r) :=
    rooted_adjoin Z htA hcard hA (fun w hw v hv=>by
      obtain ⟨u,hu,h,hp⟩:=hcut w hw v hv
      exact ⟨u,hu,h.imp_right fun huK=>⟨mem_of_mem_erase hu,(hZ _).mpr huK⟩,hp⟩)
  let g : V→ Option (A : Set V):=fun v=>if h : v∈A then some ⟨v,h⟩ else none
  have hg (v : V) (hv : v∈A) : g v=some ⟨v,hv⟩:=dif_pos hv
  have hg' (v : V) (hv : v∉A) : g v=none:=dif_neg hv
  have hmeas : Fintype.card (Option (A : Set V))+J.edgeFinset.card <
      Fintype.card V+G.edgeFinset.card:=by
    have hedges : J.edgeFinset.card≤ G.edgeFinset.card:=by
      apply card_edge_le_of_proj g
      intro a b hab
      cases a <;> cases b
      · exact (adjoin_not_adj_none hab).elim
      · rename_i b
        obtain ⟨k,hk,hbk⟩:=(hZ b).mp hab
        exact ⟨k,b.1,hbk.symm,hg' k (hKA k hk),hg b.1 b.2⟩
      · rename_i a
        obtain ⟨k,hk,hak⟩:=(hZ a).mp hab
        exact ⟨a.1,k,hak,hg a.1 a.2,hg' k (hKA k hk)⟩
      · rename_i a b
        exact ⟨a.1,b.1,hab,hg a.1 a.2,hg b.1 b.2⟩
    have hAcard : Fintype.card (A : Set V)=A.card:=by simp
    rw [Fintype.card_option,hAcard]
    omega
  obtain ⟨z',hz'⟩:=exists_pull (W:=↥(A : Set V)) Subtype.val_injective z
  have hwit : ∃ o : Option (A : Set V),o≠none∧o≠some r∧z'.map some≠some o:=by
    obtain ⟨v,hv,hz⟩:=hord
    exact ⟨some ⟨v,mem_insert_of_mem hv⟩,by simp,
      fun h=>htD ((show v=t from congrArg Subtype.val (Option.some.inj h)) ▸ hv),
      fun h=>hz ((hz' _).mp (map_some_iff.mp h))⟩
  have hdeg : ∀ o : Option (A : Set V),o≠none→ o≠some r→ z'.map some≠some o →
      q - loss+1≤ J.degree o:=by
    intro o ho hr hz
    cases o with
    | none=>exact (ho rfl).elim
    | some v =>
      have hvt : v.1≠t:=fun h=>hr (congrArg some (Subtype.ext h))
      have hvD:=(mem_insert.mp v.2).resolve_left hvt
      have hdv:=hHyp.2.2.2 v.1 (qa0 hvD hxD) (qa0 hvD hyD)
        (fun h=>hz (map_some_iff.mpr ((hz' v).mpr h)))
      let U:=G.neighborFinset v.1
      have hsum:=card_sdiff_add_card_inter U K
      have hUd : U.card=G.degree v.1:=card_neighborFinset_eq_degree _ _
      have hcnt : (U∩K).card≤ loss+1:=hcount _ hvD
      have hin (w : V) (hw : w∈U\K) : w∈A :=
        (hcl _ hvD w ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1)).elim
          (fun h=>mem_insert_of_mem h)
          (fun h=>mem_insert.mpr (Or.inl (by
            by_contra h'
            exact (mem_sdiff.mp hw).2 (mem_erase.mpr ⟨h',h⟩))))
      have hkeep : ∀ M : Finset V,M⊆U →
          (∀ a∈M,∀ b∈M,a∈K→ b∈K→ a=b) →
          M.card≤ J.degree (some v):=by
        intro M hMU hone
        rw [← card_neighborFinset_eq_degree]
        apply card_le_card_of_injOn g
        · intro w hw
          change w∈M at hw
          change g w∈J.neighborFinset (some v)
          rw [mem_neighborFinset]
          have hvw:=(G.mem_neighborFinset _ _).mp (hMU hw)
          by_cases hwK : w∈K
          · rw [hg' w (hKA w hwK)]
            exact (hZ v).mpr ⟨w,hwK,hvw⟩
          · rw [hg w (hin w (mem_sdiff.mpr ⟨hMU hw,hwK⟩))]
            exact hvw
        · intro a ha b hb he
          change a∈M at ha
          change b∈M at hb
          by_cases haK : a∈K <;> by_cases hbK : b∈K
          · exact hone a ha b hb haK hbK
          · rw [hg' a (hKA a haK),hg b (hin b (mem_sdiff.mpr ⟨hMU hb,hbK⟩))] at he
            simp at he
          · rw [hg a (hin a (mem_sdiff.mpr ⟨hMU ha,haK⟩)),hg' b (hKA b hbK)] at he
            simp at he
          · rw [hg a (hin a (mem_sdiff.mpr ⟨hMU ha,haK⟩)),
              hg b (hin b (mem_sdiff.mpr ⟨hMU hb,hbK⟩))] at he
            simpa using he
      by_cases he : (U∩K).Nonempty
      · obtain ⟨w,hw⟩:=he
        have hwN : w∉U\K:=fun h=>(mem_sdiff.mp h).2 (mem_inter.mp hw).2
        have hk:=hkeep (insert w (U\K))
          (insert_subset_iff.mpr ⟨(mem_inter.mp hw).1,sdiff_subset⟩)
          (fun a ha b hb hak hbk=>by
            have ea:=(mem_insert.mp ha).resolve_right
              (fun h=>(mem_sdiff.mp h).2 hak)
            have eb:=(mem_insert.mp hb).resolve_right
              (fun h=>(mem_sdiff.mp h).2 hbk)
            exact ea.trans eb.symm)
        rw [card_insert_of_notMem hwN] at hk
        omega
      · have hk:=hkeep (U\K) sdiff_subset fun a ha _ _ hak _ =>
          ((mem_sdiff.mp ha).2 hak).elim
        have he' : U∩K=∅:=not_nonempty_iff_eq_empty.mp he
        rw [he',card_empty] at hsum
        omega
  obtain ⟨a,d,ha,hd,hP⟩ :=
    ih _ J none (some r) (z'.map some) (q - loss) (by omega) hmeas
      ⟨by omega,hroot,hwit,hdeg⟩
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hpl⟩:=hP i
  obtain ⟨v,hv,m,hm,hml,-⟩:=qf4 hp
  obtain ⟨k,hk,hvk⟩:=(hZ v).mp hv
  obtain ⟨m',hm',hml',-,hms⟩:=qd3 (G:=G) (A : Set V) hm
  have hIn : Pi0 G A v.1 t m'.length:=⟨m',hm',rfl,fun w hw=>hms w hw⟩
  exact ⟨k,hk,(hIn.cons hvk.symm (hKA k hk)).len (by rw [hml',← hml,hpl])⟩
end Cr
namespace Cr
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qaa7 (H : Cc0 G x y) (hk : H.kind=.t1∨H.kind=.t3)
    {t : V} (ht : t∈H.T) (m : ℕ) (hm : m≤ H.ell) (hmT : m+2≤ H.T.card) :
    ∃ e : ℕ,(e=1∨e=2)∧∀ k∈H.T.erase t,∀ i : Fin (m+1),
      Pi0 G (H.verts.erase t) x k (1+i.val*e):=by
  have hxt : x≠t:=fun h=>H.x_notMem_T (h ▸ ht)
  have hcard:=card_erase_of_mem ht
  rcases hk with hk|hk
  · obtain ⟨-,-,hxT,hKT⟩:=H.shape1 hk
    refine ⟨1,Or.inl rfl,fun k hk' i=>?_⟩
    have hkT:=mem_of_mem_erase hk'
    refine (qg9 _ _ ((hKT.mono (erase_subset t H.T)).insert
      (fun v hv=>hxT v (mem_of_mem_erase hv))) x (mem_insert_self _ _)
      k (mem_insert_of_mem hk') (fun h=>H.x_notMem_T (h ▸ hkT)) (by omega) ?_).mono ?_
    · rw [card_insert_of_notMem (fun h=>H.x_notMem_T (mem_of_mem_erase h))]
      have:=i.isLt
      omega
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact mem_erase.mpr ⟨hxt,H.x_mem_verts⟩
      · exact mem_erase.mpr ⟨ne_of_mem_erase hv,
          H.T_subset_verts (mem_of_mem_erase hv)⟩
  · obtain ⟨-,-,hxT,-,-,hST⟩:=H.shape3 hk
    have hS : (insert x H.S).card=H.ell+1:=by
      rw [card_insert_of_notMem H.x_notMem_S,H.ell_t3 hk]
    have hadj : ∀ k∈H.T.erase t,∀ v∈insert x H.S,G.Adj v k:=by
      intro k hk' v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact hxT k (mem_of_mem_erase hk')
      · exact hST v hv k (mem_of_mem_erase hk')
    refine ⟨2,Or.inr rfl,fun k hk' i=>?_⟩
    have hi:=i.isLt
    refine ((qk4 i.val _ _ hadj k hk' x (mem_insert_self _ _)
      (by omega) (by omega)).mono ?_).len (by ring)
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · exact mem_erase.mpr ⟨ne_of_mem_erase hv,
        H.T_subset_verts (mem_of_mem_erase hv)⟩
    rcases mem_insert.mp hv with rfl|hv
    · exact mem_erase.mpr ⟨hxt,H.x_mem_verts⟩
    · exact mem_erase.mpr ⟨qa0 hv (disjoint_right.mp H.disj ht),
        H.S_subset_verts hv⟩
private theorem other_hits (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hk : H.kind=.t1∨H.kind=.t3)
    {D : Finset V} {b : V} (hD : D=ci0 G H.vertsᶜ b) (hyD : y∉D)
    (hord : ∃ v∈D,z≠some v)
    (hx : ∀ v∈D,¬ G.Adj v x) (hy : ∀ t∈H.T,G.Adj y t)
    (hext : ∀ v∈D,(G.neighborFinset v∩H.verts).card≤ H.ell+1) :
    ∃ v∈D,∃ s∈H.S,G.Adj v s:=by
  classical
  by_contra! hno
  have hK:=qb7 ih hHyp hq4 hfail
  have hbound : ∀ v∈D,∀ w,G.Adj v w→ w∈D∨w∈H.T:=by
    intro v hv w hadj
    refine (qx2 hD v hv w hadj).imp_right fun hw=>?_
    rcases Cc0.mem_verts.mp hw with rfl|hs|ht
    · exact (hx v hv hadj).elim
    · exact (hno v hv w hs hadj).elim
    · exact ht
  have hne : D.Nonempty:=hord.imp fun _ h=>h.1
  obtain ⟨t,ht,c,hc,hct⟩:=qad5 hK hyD H.y_notMem_T hne hbound
  have hsub : D⊆H.vertsᶜ:=hD ▸ qe7
  have hxD : x∉D:=fun h=>outside_mem.mp (hsub h) H.x_mem_verts
  have hdis : Disjoint D H.T:=disjoint_left.mpr fun v hv hw =>
    outside_mem.mp (hsub hv) (H.T_subset_verts hw)
  have hell:=qj7 H hfail (Rc0.refl (outside_mem.mpr H.y_notMem_verts)) ht (hy t ht)
  have hcard : H.ell+1≤ H.T.card:=by
    rcases hk with h|h
    · rw [H.ell_t1 h]
      have:=H.two_le_T
      omega
    · rw [H.ell_t3 h]
      exact (H.shape3 h).1
  let m:=min H.ell (H.T.card - 2)
  have hm : m≤ H.ell:=min_le_left _ _
  have hmT : m+2≤ H.T.card:=by
    have h:=min_le_right H.ell (H.T.card - 2)
    have:=H.two_le_T
    omega
  have hcount : ∀ v∈D,(G.neighborFinset v∩H.T.erase t).card≤ m+1:=by
    intro v hv
    have h₁:=(card_le_card (inter_subset_right :
      G.neighborFinset v∩H.T.erase t⊆H.T.erase t))
    rw [card_erase_of_mem ht] at h₁
    have h₂:=(card_le_card (inter_subset_inter
      (show G.neighborFinset v⊆G.neighborFinset v from subset_rfl)
      ((erase_subset t H.T).trans H.T_subset_verts))).trans (hext v hv)
    by_cases hh : H.ell≤ H.T.card - 2
    · simpa [m,min_eq_left hh] using h₂
    · have hle : H.T.card - 2≤ H.ell:=by omega
      have hT:=H.two_le_T
      rw [show m=H.T.card - 2 by simp [m,min_eq_right hle]]
      omega
  obtain ⟨a,d,ha,hd,hP⟩:=qp0 ih hHyp hq4 hK (hD ▸ qk3)
    hxD hyD H.x_notMem_T H.y_notMem_T hdis ht hc hct hbound hord (show m < q by omega) hcount
  obtain ⟨e,he,hA⟩:=qaa7 H hk ht m hm hmT
  have hjoin : Adm0 G x y ((m+1)+(q - m) - 1):=by
    apply qah0 (A:=H.verts.erase t) (a:=1) (b:=a+1) (e:=e) (d:=d)
      (by omega) (by omega) (by omega) he hd
    intro j
    obtain ⟨k,hkt,hp⟩:=hP j
    have hyB : y∉insert k (insert t D):=qa2'
      (qa0 (mem_of_mem_erase hkt) H.y_notMem_T).symm
      (qa2' (qa0 ht H.y_notMem_T).symm hyD)
    refine ⟨k,_,(hp.concat (hy t ht).symm hyB).len (by ring),hA k hkt,?_⟩
    intro v hv hw
    simp only [mem_insert] at hw
    rcases hw with rfl|rfl|rfl|hw
    · exact (H.y_notMem_verts (mem_of_mem_erase hv)).elim
    · rfl
    · exact (notMem_erase _ _ hv).elim
    · exact (outside_mem.mp (hsub hw) (mem_of_mem_erase hv)).elim
  exact hfail (qc0 (by omega) hjoin)
end Cr
section Attachments
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem qo2 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G (univ\H.verts) y={y})
    (hk : H.kind=.t1∨H.kind=.t3)
    {D : Finset V} {b : V} (hD : D=ci0 G (univ\H.verts) b)
    (hyD : y∉D) (hord : ∃ v∈D,z≠some v) :
    ∃ v∈D,∃ s∈H.S,G.Adj v s:=by
  obtain ⟨hx,hy⟩:=(qb2 ih hHyp hq4 hfail hopt hC).2 hk
  have hsub : D⊆H.vertsᶜ:=hD ▸ qe7
  apply Cr.other_hits ih hHyp hq4 hfail hk hD hyD hord
  · intro v hv hvx
    have : v∈G.neighborFinset x:=(G.mem_neighborFinset _ _).mpr hvx.symm
    rw [hx] at this
    exact Cr.outside_mem.mp (hsub hv) (H.T_subset_verts this)
  · intro t ht
    exact (G.mem_neighborFinset _ _).mp (hy.symm ▸ ht)
  · intro v hv
    exact (ql7 hopt.1 (Cr.outside_mem.mp (hsub hv))
      (qa0 hv hyD)).1
end Attachments
namespace Cr
open Cb
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
private theorem qp6 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hK : Kc0 G 2)
    {s t : V} (hst : s≠t)
    (hx : G.neighborFinset x={s,t}) (hy : G.neighborFinset y={s,t})
    (hwit : ∃ v,v≠x∧v≠y∧v≠s∧v≠t∧z≠some v) :
    Adm0 G x y q:=by
  let R : Finset V:={x,y}
  let A:=Rᶜ
  have hxs : G.Adj x s:=(G.mem_neighborFinset _ _).mp (hx.symm ▸ mem_insert_self _ _)
  have hxt : G.Adj x t:=(G.mem_neighborFinset _ _).mp (hx.symm ▸ mem_insert_of_mem
    (mem_singleton_self _))
  have hys : G.Adj y s:=(G.mem_neighborFinset _ _).mp (hy.symm ▸ mem_insert_self _ _)
  have hyt : G.Adj y t:=(G.mem_neighborFinset _ _).mp (hy.symm ▸ mem_insert_of_mem
    (mem_singleton_self _))
  have hxA : x∉A:=by simp [A,R]
  have hyA : y∉A:=by simp [A,R]
  have hs : s∈A:=by simp [A,R,hxs.ne.symm,hys.ne.symm]
  have ht : t∈A:=by simp [A,R,hxt.ne.symm,hyt.ne.symm]
  obtain ⟨v,hvx,hvy,hvs,hvt,hvz⟩:=hwit
  have hv : v∈A:=by simp [A,R,hvx,hvy]
  have hcard : 2 < A.card:=by
    have hsub : ({v,s,t} : Finset V)⊆A:=insert_subset_iff.mpr
      ⟨hv,insert_subset_iff.mpr ⟨hs,singleton_subset_iff.mpr ht⟩⟩
    have h:=card_le_card hsub
    rw [card_insert_of_notMem (qf5 hvs hvt),card_pair hst] at h
    omega
  have hcl : ∀ c∈R,∀ w,G.Adj c w→ w∈R∨w=s∨w=t:=by
    intro c hc w hadj
    right
    have he : G.neighborFinset c={s,t}:=by
      rcases (show c=x∨c=y by simpa [R] using hc) with rfl|rfl
      exacts [hx,hy]
    have h:=(G.mem_neighborFinset c w).mpr hadj
    simpa [he] using h
  have hroot:=qq1 hK hst (outside_mem.mp hs) (outside_mem.mp ht) hcl hcard
  have hsize:=qj5 hHyp.2.1.1 hxA hyA
  obtain ⟨a,d,ha,hd,hP⟩:=induce_call (ih.toAt hq4) A hs ht z hHyp.1 hroot (by omega)
    (fun u hu hus hut huz=>⟨hHyp.2.2.2 u (qa0 hu hxA)
      (qa0 hu hyA) huz,fun w huw=>by
        apply outside_mem.mpr
        intro hw
        rcases (hcl w hw u huw.symm).resolve_left (outside_mem.mp hu) with h|h
        exacts [hus h,hut h]⟩) ⟨v,hv,hvs,hvt,hvz⟩
  refine ⟨a+2,d,by omega,hd,fun i=>?_⟩
  have hp : Pi0 G A s t (a+i.val*d):=hP i
  have h:=((hp.cons hxs hxA).concat hyt.symm (qa2' hHyp.2.1.1.symm hyA)).len
    (show (a+i.val*d)+1+1=(a+2)+i.val*d by ring)
  obtain ⟨p,hp,hl,-⟩:=h
  exact ⟨p,hp,hl⟩
omit [DecidableRel G.Adj] in
private theorem qk7 {H : Cc0 G x y}
    (hC : ci0 G H.vertsᶜ y={y}) {v : V} (hvy : v≠y) :
    y∉ci0 G H.vertsᶜ v:=by
  intro h
  have h':=mem_compIn.mpr (mem_compIn.mp h).symm
  rw [hC,mem_singleton] at h'
  exact hvy h'
private theorem qc9 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q) :
    ∀ v,z=some v→ ¬ G.Adj y v:=by
  intro v hz h
  by_cases hvx : v=x
  · exact qb3 ih hHyp hq4 hfail (hvx ▸ h.symm)
  · exact qd5 ih hHyp hq4 hfail v hz hvx h.ne.symm h
private theorem qp9 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G H.vertsᶜ y={y}) (hk : H.kind=.t1) : False:=by
  classical
  obtain ⟨hS,hT,hxT,hKT⟩:=H.shape1 hk
  obtain ⟨-,hy⟩:=(qb2 ih hHyp hq4 hfail hopt hC).2 (Or.inl hk)
  have hyT : ∀ t∈H.T,G.Adj y t:=fun t ht=>(G.mem_neighborFinset _ _).mp (hy.symm ▸ ht)
  have hzT : ∀ t∈H.T,z≠some t:=fun t ht hz =>
    qc9 ih hHyp hq4 hfail t hz (hyT t ht)
  have hall : ∀ v,v∉H.verts→ v≠y→ z=some v:=by
    intro v hv hvy
    by_contra hz
    obtain ⟨-,-,s,hs,-⟩:=qo2 ih hHyp hq4 hfail hopt hC (Or.inl hk)
      (b:=v) rfl (qk7 hC hvy)
      ⟨v,mem_compIn.mpr (Rc0.refl (outside_mem.mpr hv)),hz⟩
    simp [hS] at hs
  have hK:=qb7 ih hHyp hq4 hfail
  have hsmall:=qt1 hK H hk hfail
  rw [H.ell_t1 hk] at hsmall
  obtain ⟨s,hs,t,ht,hst⟩:=one_lt_card.mp (by omega : 1 < H.T.card)
  have hdeg : ∀ t∈H.T,q+1≤ G.degree t:=fun t ht =>
    hHyp.2.2.2 t (qa0 ht H.x_notMem_T) (qa0 ht H.y_notMem_T) (hzT t ht)
  have hord:=(hdeg t ht).trans_lt (degree_lt_card_verts (G:=G) t)
  have hbase : (insert y H.verts).card=H.T.card+2:=by
    rw [card_insert_of_notMem H.y_notMem_verts,Cc0.verts,hS,empty_union,
      card_insert_of_notMem H.x_notMem_T]
  obtain ⟨r,-,hr⟩:=exists_mem_notMem_of_card_lt_card
    (s:=insert y H.verts) (t:=univ) (by rw [card_univ,hbase];omega)
  obtain ⟨hry,hrH⟩:=not_or.mp (fun h=>hr (mem_insert.mpr h))
  have hz:=hall r hrH hry
  have hcov : (univ : Finset V)=insert r (insert y H.verts):=by
    refine eq_univ_of_forall (fun v=>?_) |>.symm
    by_cases h : v∈insert y H.verts
    · exact mem_insert_of_mem h
    · have hv:=not_or.mp (fun h'=>h (mem_insert.mpr h'))
      exact mem_insert.mpr (Or.inl (Option.some.inj ((hall v hv.2 hv.1).symm.trans hz)))
  have hvcard : Fintype.card V=H.T.card+3:=by
    rw [← card_univ,hcov,card_insert_of_notMem hr,hbase]
  have hTc : H.T.card=q - 1:=by omega
  have hrT : r∉H.T:=fun h=>hrH (H.T_subset_verts h)
  have hradj : ∀ t∈H.T,G.Adj r t:=by
    intro t ht
    have hsub : G.neighborFinset t⊆univ.erase t:=by
      intro w hw
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hw).ne.symm,mem_univ _⟩
    have hle : (univ.erase t).card≤ (G.neighborFinset t).card:=by
      rw [card_erase_of_mem (mem_univ t),card_univ,card_neighborFinset_eq_degree]
      have:=hdeg t ht
      omega
    have:=eq_of_subset_of_card_le hsub hle
    exact ((G.mem_neighborFinset t r).mp (this.symm ▸ mem_erase.mpr
      ⟨qa0 ht hrT |>.symm,mem_univ r⟩)).symm
  apply hfail
  refine ⟨2,1,le_rfl,Or.inl rfl,fun i=>?_⟩
  have hi:=i.isLt
  by_cases h : i.val+1≤ H.T.card
  · have hp:=qg9 (i.val+1) _ (hKT.insert hxT) x (mem_insert_self _ _)
      t (mem_insert_of_mem ht) (fun h'=>H.x_notMem_T (h' ▸ ht))
      (by omega) (by rw [card_insert_of_notMem H.x_notMem_T];omega)
    obtain ⟨p,hp,hl,-⟩:=(hp.concat (hyT t ht).symm
      (qa2' H.x_ne_y.symm H.y_notMem_T)).len (show i.val+1+1=2+i.val*1 by omega)
    exact ⟨p,hp,hl⟩
  · have hp:=qg9 H.T.card _ (hKT.insert hradj)
      s (mem_insert_of_mem hs) t (mem_insert_of_mem ht) hst (by omega)
      (by rw [card_insert_of_notMem hrT])
    have hxr : x≠r:=fun he=>hrH (he ▸ H.x_mem_verts)
    obtain ⟨p,hp,hl,-⟩:=((hp.cons (hxT s hs) (qa2' hxr H.x_notMem_T)).concat
      (hyT t ht).symm (qa2' H.x_ne_y.symm (qa2' (Ne.symm hry) H.y_notMem_T))).len
        (show H.T.card+1+1=2+i.val*1 by omega)
    exact ⟨p,hp,hl⟩
private theorem qp8 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G H.vertsᶜ y={y}) (hk : H.kind=.t2) : False:=by
  obtain ⟨hS,hT,-,-,-,-⟩:=H.shape2 hk
  obtain ⟨s,t,hst,hstS⟩:=card_eq_two.mp hS
  obtain ⟨hx,hy⟩:=(qb2 ih hHyp hq4 hfail hopt hC).1 hk
  rw [hstS] at hx hy
  obtain ⟨a,ha,b,hb,hab⟩:=one_lt_card.mp (by omega : 1 < H.T.card)
  have hw : ∃ v∈H.T,z≠some v:=by
    by_cases h : z=some a
    · exact ⟨b,hb,fun h'=>hab (Option.some.inj (h.symm.trans h'))⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨v,hv,hvz⟩:=hw
  have hn : v∉H.S:=disjoint_right.mp H.disj hv
  have hs : s∈H.S:=hstS.symm ▸ mem_insert_self _ _
  have ht : t∈H.S:=hstS.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  exact hfail (qp6 ih hHyp hq4 (qb7 ih hHyp hq4 hfail) hst hx hy
    ⟨v,qa0 hv H.x_notMem_T,qa0 hv H.y_notMem_T,
      (qa0 hs hn).symm,(qa0 ht hn).symm,hvz⟩)
end Cr
namespace Cr
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem qae9c {A B : Finset V} {p n a b d e : ℕ}
    (hp : 1≤ p) (hn : 1≤ n) (hab : 2≤ a+b)
    (hd : d=1∨d=2) (he : e=1∨e=2)
    (h : ∀ j : Fin n,∃ t,Pi0 G (insert t B) t y (b+j.val*e) ∧
      ∀ i : Fin p,Pi0 G A x t (a+i.val*d)) (hAB : Disjoint A B) :
    Adm0 G x y (p+n - 1):=by
  classical
  obtain ⟨c,f,hc,hf,hs⟩:=qi9 hp hn hd he a b
  refine ⟨c,f,hab.trans hc,hf,fun k=>?_⟩
  obtain ⟨i,j,hij⟩:=hs k
  obtain ⟨t,⟨Q,hQ,hlQ,hsQ⟩,hP⟩:=h j
  obtain ⟨P,hP,hlP,hsP⟩:=hP i
  have hj:=qa3 hP hQ fun v hv hw =>
    (mem_insert.mp (hsQ v hw)).resolve_right (disjoint_left.mp hAB (hsP v hv))
  exact ⟨P.append Q,hj.1,by rw [hj.2.1,hlP,hlQ,hij]⟩
private theorem qag5g (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hK : Kc0 G 2)
    {H : Cc0 G x y} (hk : H.kind=.t3) (hell : H.S.card+2≤ q)
    (hTS : H.T.card=H.S.card+1)
    (hy : ∀ t∈H.T,G.Adj y t)
    {D : Finset V} (hD : Lk0 G D) (hsub : D⊆H.vertsᶜ) (hyD : y∉D)
    (hord : ∃ v∈D,z≠some v)
    (hcl : ∀ v∈D,∀ w,G.Adj v w→ w∈D∨w∈H.S)
    {r : V} (hrH : r∉H.verts) (hrD : r∉D) (hry : r≠y) (hrT : ∀ t∈H.T,G.Adj r t)
    {s c : V} (hs : s∈H.S) (hc : c∈D) (hcs : G.Adj c s) : Adm0 G x y q:=by
  classical
  obtain ⟨-,-,hxT,-,-,hST⟩:=H.shape3 hk
  obtain ⟨t₂,ht₂⟩:=Finset.card_pos.mp (by omega : 0 < H.T.card)
  have hdis : Disjoint D H.S:=Finset.disjoint_left.mpr fun _ hv hw =>
    outside_mem.mp (hsub hv) (H.S_subset_verts hw)
  have hxD : x∉D:=fun h=>outside_mem.mp (hsub h) H.x_mem_verts
  have hSc : 1≤ H.S.card:=Finset.card_pos.mpr ⟨s,hs⟩
  obtain ⟨a,d,ha,hd,hP⟩:=qp0 ih hHyp hq4 hK hD hxD hyD
    H.x_notMem_S H.y_notMem_S hdis hs hc hcs hcl hord (loss:=H.S.card - 1) (by omega)
    (fun v _=>by
      have h:=Finset.card_le_card (Finset.inter_subset_right :
        G.neighborFinset v∩H.S.erase s⊆H.S.erase s)
      rw [Finset.card_erase_of_mem hs] at h
      omega)
  have hrS : r∉H.S:=fun h=>hrH (H.S_subset_verts h)
  have hrT' : r∉H.T:=fun h=>hrH (H.T_subset_verts h)
  have ht₂D : t₂∉D:=fun h=>outside_mem.mp (hsub h) (H.T_subset_verts ht₂)
  have ht₂S : t₂∉H.S:=Finset.disjoint_right.mp H.disj ht₂
  let A₁ : Finset V:=H.T.erase t₂
  let A₂ : Finset V:=insert x (insert r (H.S.erase s))
  let Bs : Finset V:=insert y (insert t₂ (insert s D))
  have hAB : Disjoint (A₁∪A₂) Bs:=by
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [A₁,A₂,Bs,Finset.mem_union,Finset.mem_insert,Finset.mem_erase] at hu hu'
    rcases hu with ⟨hne,huT⟩|rfl|rfl|⟨hne,huS⟩
    · rcases hu' with rfl|rfl|rfl|huD
      · exact H.y_notMem_T huT
      · exact hne rfl
      · exact Finset.disjoint_left.mp H.disj hs huT
      · exact outside_mem.mp (hsub huD) (H.T_subset_verts huT)
    · rcases hu' with h|h|h|huD
      · exact H.x_ne_y h
      · exact H.x_notMem_T (h ▸ ht₂)
      · exact H.x_notMem_S (h ▸ hs)
      · exact hxD huD
    · rcases hu' with h|h|h|huD
      · exact hry h
      · exact hrT' (h ▸ ht₂)
      · exact hrS (h ▸ hs)
      · exact hrD huD
    · rcases hu' with rfl|rfl|rfl|huD
      · exact H.y_notMem_S huS
      · exact ht₂S huS
      · exact hne rfl
      · exact Finset.disjoint_left.mp hdis huD huS
  have hA₁ : A₁.card=H.S.card:=by
    simp only [A₁]
    rw [Finset.card_erase_of_mem ht₂]
    omega
  have hxA : x∉insert r (H.S.erase s):=by
    rw [Finset.mem_insert,not_or]
    exact ⟨fun h=>hrH (h ▸ H.x_mem_verts),fun h=>H.x_notMem_S (Finset.mem_of_mem_erase h)⟩
  have hA₂ : A₂.card=H.S.card+1:=by
    simp only [A₂]
    rw [Finset.card_insert_of_notMem hxA,
      Finset.card_insert_of_notMem (fun h=>hrS (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hs]
    omega
  have hadj : ∀ u∈A₁,∀ w∈A₂,G.Adj w u:=by
    intro u hu w hw
    have huT:=Finset.mem_of_mem_erase hu
    simp only [A₂,Finset.mem_insert] at hw
    rcases hw with rfl|rfl|hw
    · exact hxT u huT
    · exact hrT u huT
    · exact hST w (Finset.mem_of_mem_erase hw) u huT
  have h:=qae9c (G:=G) (x:=x) (y:=y) (A:=A₁∪A₂) (B:=Bs) (p:=H.S.card) (n:=q - (H.S.card - 1)) (a:=2)
    (b:=a+2) (d:=2) (e:=d) hSc (by omega) (by omega) (Or.inr rfl) hd (fun j=>?_) hAB
  · exact (show H.S.card+(q - (H.S.card - 1)) - 1=q by omega) ▸ h
  obtain ⟨k,hk',hp⟩:=hP j
  have hkS:=Finset.mem_of_mem_erase hk'
  have hks : k≠s:=Finset.ne_of_mem_erase hk'
  have hkD : k∉D:=fun h=>Finset.disjoint_left.mp hdis h hkS
  refine ⟨k,?_,fun i=>?_⟩
  · have h1 : t₂∉insert k (insert s D):=by
      simp only [Finset.mem_insert,not_or]
      exact ⟨fun h=>ht₂S (h ▸ hkS),fun h=>ht₂S (h ▸ hs),ht₂D⟩
    have h2 : y∉insert t₂ (insert k (insert s D)):=by
      simp only [Finset.mem_insert,not_or]
      exact ⟨fun h=>H.y_notMem_T (h ▸ ht₂),fun h=>H.y_notMem_S (h ▸ hkS),
        fun h=>H.y_notMem_S (h ▸ hs),hyD⟩
    refine (((hp.concat (hST s hs t₂ ht₂) h1).concat (hy t₂ ht₂).symm h2).mono ?_).len
      (by ring)
    intro u hu
    simp only [Bs,Finset.mem_insert] at hu ⊢
    tauto
  · have hi:=i.isLt
    refine (qx5 i.val hadj (Finset.mem_insert_self x _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk'))
      (fun h=>H.x_notMem_S (h ▸ hkS)) (by omega) (by omega)).len (by ring)
end Cr
open Cr in
theorem qo0 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {z : Option V} {q : ℕ}
    (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G (univ\H.verts) y={y}) (hk : H.kind=.t3) :
    ∃ t∈H.T,∃ v w,Rc0 G H.vertsᶜ v w∧G.Adj w t∧v≠y∧z≠some v:=by
  classical
  obtain ⟨hx,hy⟩:=(qb2 ih hHyp hq4 hfail hopt hC).2 (Or.inr hk)
  obtain ⟨hSTc,hT2,hxT,hIS,hIT,hST⟩:=H.shape3 hk
  have hyT : ∀ t∈H.T,G.Adj y t:=fun t ht=>(G.mem_neighborFinset _ _).mp (hy.symm ▸ ht)
  have hzT : ∀ t∈H.T,z≠some t:=fun t ht hz =>
    qc9 ih hHyp hq4 hfail t hz (hyT t ht)
  have hdT : ∀ t∈H.T,q+1≤ G.degree t:=fun t ht =>
    hHyp.2.2.2 t (qa0 ht H.x_notMem_T) (qa0 ht H.y_notMem_T) (hzT t ht)
  have hK:=qb7 ih hHyp hq4 hfail
  obtain ⟨t,ht⟩:=card_pos.mp (by omega : 0 < H.T.card)
  have hell:=qj7 H hfail (Rc0.refl (outside_mem.mpr H.y_notMem_verts)) ht (hyT t ht)
  rw [H.ell_t3 hk] at hell
  by_contra hno
  let B:=insert x (insert y H.S)
  have hB : B.card=H.S.card+2:=by
    change (insert x (insert y H.S)).card=_
    rw [card_insert_of_notMem (qa2' H.x_ne_y H.x_notMem_S),
      card_insert_of_notMem H.y_notMem_S]
  have hout : ∀ t∈H.T,∀ v,G.Adj t v→ v∉B→ v∉H.verts∧z=some v:=by
    intro u hu v huv hv
    have hvx : v≠x:=fun e=>hv (e ▸ mem_insert_self _ _)
    have hvy : v≠y:=fun e=>hv (e ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hvS : v∉H.S:=fun h=>hv (mem_insert_of_mem (mem_insert_of_mem h))
    have hvT : v∉H.T:=fun h=>hIT u hu v h huv
    have hvH : v∉H.verts:=fun h =>
      (Cc0.mem_verts.mp h).elim hvx (fun h=>h.elim hvS hvT)
    exact ⟨hvH,Classical.byContradiction fun hz =>
      hno ⟨u,hu,v,v,Rc0.refl (outside_mem.mpr hvH),huv.symm,hvy,hz⟩⟩
  have hlt : B.card < (G.neighborFinset t).card:=by
    rw [hB,card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt hell (Nat.lt_of_succ_le (hdT t ht))
  obtain ⟨r,hr,hrB⟩:=exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hrH,hz⟩:=hout t ht r ((G.mem_neighborFinset _ _).mp hr) hrB
  have hry : r≠y:=fun h=>hrB (h ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hrx : r≠x:=qa0 H.x_mem_verts hrH |>.symm
  have hBc : (insert r B).card=H.S.card+3:=by
    rw [card_insert_of_notMem hrB,hB]
  have heq : ∀ t∈H.T,G.neighborFinset t=insert r B:=by
    intro t ht
    apply eq_of_subset_of_card_le
    · intro v hv
      by_cases hvB : v∈B
      · exact mem_insert_of_mem hvB
      · have h:=(hout t ht v ((G.mem_neighborFinset _ _).mp hv) hvB).2
        exact mem_insert.mpr (Or.inl (Option.some.inj (h.symm.trans hz)))
    · rw [hBc,card_neighborFinset_eq_degree]
      have:=hdT t ht
      omega
  have hrT : ∀ t∈H.T,G.Adj r t:=fun t ht =>
    ((G.mem_neighborFinset t r).mp ((heq t ht).symm ▸ mem_insert_self _ _)).symm
  have hSpos : 0 < H.S.card:=by
    have hd:=hdT t ht
    rw [← card_neighborFinset_eq_degree,heq t ht,hBc] at hd
    have:=qb6 ih hHyp hq4 hfail
    omega
  have hrS : ∀ s∈H.S,¬ G.Adj r s:=by
    apply qt4 (hopt.1.rank_ge hk) hk hrH hry
    rw [filter_true_of_mem hrT]
    exact hT2
  have hNr : G.neighborFinset r=H.T:=by
    ext v
    rw [mem_neighborFinset]
    refine ⟨fun h=>?_,hrT v⟩
    by_cases hv : v∈H.verts
    · rcases Cc0.mem_verts.mp hv with rfl|hs|ht
      · exact (qf3 ih hHyp hq4 hfail r hz hrx hry h.symm).elim
      · exact (hrS v hs h).elim
      · exact ht
    · have hvy : v≠y:=fun e =>
        qc9 ih hHyp hq4 hfail r hz (e ▸ h.symm)
      have hvz : z≠some v:=fun e=>h.ne (Option.some.inj (hz.symm.trans e))
      exact (hno ⟨t,ht,v,r,Rc0.adj (outside_mem.mpr hv) (outside_mem.mpr hrH) h.symm,
        hrT t ht,hvy,hvz⟩).elim
  have hTsmall : H.T.card=H.S.card+1:=by
    by_contra hcard
    have hrSn : r∉H.S:=fun h=>hrH (H.S_subset_verts h)
    let J:=Cc0.mk3 H.x_ne_y (insert r H.S) H.T
      (by rw [card_insert_of_notMem hrSn];omega) hT2 hxT
      (hIS.insert hrS) hIT (qa9' hrT hST)
      (qa2' hrx.symm H.x_notMem_S) (qa2' hry.symm H.y_notMem_S) H.y_notMem_T
    have h:=hopt.1.ell_ge J hk.symm
    change (insert r H.S).card≤ H.ell at h
    rw [card_insert_of_notMem hrSn,H.ell_t3 hk] at h
    omega
  obtain ⟨s,hs⟩:=card_pos.mp hSpos
  have hsord : z≠some s:=fun h=>hrH (Option.some.inj (hz.symm.trans h) ▸ H.S_subset_verts hs)
  have hds:=hHyp.2.2.2 s (qa0 hs H.x_notMem_S)
    (qa0 hs H.y_notMem_S) hsord
  obtain ⟨v,hv,hvT⟩:=exists_mem_notMem_of_card_lt_card
    (s:=H.T) (t:=G.neighborFinset s) (by rw [card_neighborFinset_eq_degree];omega)
  have hsv:=(G.mem_neighborFinset _ _).mp hv
  have hvx : v≠x:=fun h=>(disjoint_left.mp H.disj hs)
    (hx ▸ (G.mem_neighborFinset x s).mpr (h ▸ hsv.symm))
  have hvy : v≠y:=fun h=>(disjoint_left.mp H.disj hs)
    (hy ▸ (G.mem_neighborFinset y s).mpr (h ▸ hsv.symm))
  have hvz : z≠some v:=fun h=>(disjoint_left.mp H.disj hs)
    (hNr ▸ (G.mem_neighborFinset r s).mpr (Option.some.inj (hz.symm.trans h) ▸ hsv.symm))
  have hvH : v∉H.verts:=fun h=>(Cc0.mem_verts.mp h).elim hvx
    (fun h=>h.elim (fun hvS=>hIS s hs v hvS hsv) hvT)
  let D:=ci0 G H.vertsᶜ v
  have hvD : v∈D:=mem_compIn.mpr (Rc0.refl (outside_mem.mpr hvH))
  have hyD : y∉D:=qk7 hC hvy
  have hbound : ∀ d∈D,∀ w,G.Adj d w→ w∈D∨w∈H.S:=by
    intro d hd w hdw
    refine (qx2 (D:=D) rfl d hd w hdw).imp_right fun hw=>?_
    rcases Cc0.mem_verts.mp hw with hwx|hs'|ht'
    · subst w
      have hdT : d∈H.T:=hx ▸ (G.mem_neighborFinset x d).mpr hdw.symm
      exact (outside_mem.mp (qe7 hd) (H.T_subset_verts hdT)).elim
    · exact hs'
    · exact (hno ⟨w,ht',v,d,mem_compIn.mp hd,hdw,hvy,hvz⟩).elim
  have hrD : r∉D:=fun h=>hno ⟨t,ht,v,r,mem_compIn.mp h,hrT t ht,hvy,hvz⟩
  exact hfail (qag5g ih hHyp hq4 hK hk hell hTsmall hyT qk3 qe7
    hyD ⟨v,hvD,hvz⟩ hbound hrH hrD hry hrT hs hvD hsv.symm)
open Cr in
theorem qo1 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {z : Option V} {q : ℕ}
    (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G (univ\H.verts) y={y}) : ∃ t,Ft0 z H t:=by
  cases hk : H.kind
  · exact (qp9 ih hHyp hq4 hfail hopt hC hk).elim
  · exact (qp8 ih hHyp hq4 hfail hopt hC hk).elim
  · obtain ⟨t,ht,v,w,hvw,hwt,hvy,hvz⟩:=qo0 ih hHyp hq4 hfail hopt hC hk
    obtain ⟨hx,hy⟩:=(qb2 ih hHyp hq4 hfail hopt hC).2 (Or.inr hk)
    by_cases hT : 3≤ H.T.card
    · refine ⟨t,hk,hT,fun c hc=>?_,hx,hy,ht,v,w,hvw,hwt,hvy,hvz⟩
      have h : c∈ci0 G (univ\H.verts) y:=mem_compIn.mpr hc
      rwa [hC,mem_singleton] at h
    · obtain ⟨s₁,s₂,hs,hS⟩:=card_eq_two.mp (by have:=H.two_le_T;omega : H.T.card=2)
      rw [hS] at hx hy
      have hvH:=outside_mem.mp hvw.left_mem
      have h₁ : s₁∈H.T:=hS.symm ▸ mem_insert_self _ _
      have h₂ : s₂∈H.T:=hS.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      exact (hfail (qp6 ih hHyp hq4 (qb7 ih hHyp hq4 hfail) hs hx hy
        ⟨v,(qa0 H.x_mem_verts hvH).symm,hvy,
          (qa0 (H.T_subset_verts h₁) hvH).symm,
          (qa0 (H.T_subset_verts h₂) hvH).symm,hvz⟩)).elim
structure Wc0 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (z : Option V) where
  base : Cc0 G x y
  hopt : Ioc0 G x y z base
  core : Cc0 G x y
  isFlat : Option V
  h_mode : match isFlat with
    | none=>core=base∧ci0 G (univ\base.verts) y≠{y}
    | some t=>Ifo0 base core t∧Ft0 z base t
  hK : Kc0 G 2
  C : Finset V
  hC_eq : C=ci0 G (univ\core.verts) y
  hC_nontriv : ∃ v∈C,v≠y∧z≠some v
  h_ext_deg : ∀ v∉core.verts,v≠y→ isFlat≠some v →
    (G.neighborFinset v∩core.verts).card≤ core.ell+1 ∧
      ((G.neighborFinset v∩core.verts).card=core.ell+1→ ∃ t∈core.T,G.Adj v t)
  h_flat_large : ∀ t,isFlat=some t→ 2≤ (C.filter (fun v=>v≠y∧z≠some v)).card
namespace Wc0
open Cr
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem h_ell_le (W : Wc0 G x y z) (hfail : ¬ Adm0 G x y q) :
    W.core.ell≤ q - 1:=by
  have:=qak9 W.hK W.core hfail
  omega
theorem h_ell_le_tight (W : Wc0 G x y z) (hfail : ¬ Adm0 G x y q)
    (h : W.core.kind=.t1∨∃ v∈W.C,∃ t∈W.core.T,G.Adj v t) :
    W.core.ell≤ q - 2:=by
  have hb : W.core.ell+2≤ q:=by
    rcases h with hk|⟨v,hv,t,ht,hvt⟩
    · exact qt1 W.hK W.core hk hfail
    · rw [W.hC_eq] at hv
      exact qj7 W.core hfail (mem_compIn.mp hv) ht hvt
  omega
end Wc0
namespace Cr
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
private theorem working_of_optimal (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H) : Nonempty (Wc0 G x y z):=by
  classical
  have hK:=qb7 ih hHyp hq4 hfail
  have hyz:=qc9 ih hHyp hq4 hfail
  by_cases hC : ci0 G H.vertsᶜ y={y}
  · obtain ⟨t,htr⟩:=qo1 ih hHyp hq4 hfail hopt hC
    obtain ⟨Hf,hf⟩:=qp4 htr
    let C:=ci0 G Hf.vertsᶜ y
    obtain ⟨a,b,hab,hay,hby,haz,hbz,ha,hb⟩:=qs0 htr hf hyz
    have haC : a∈C:=mem_compIn.mpr ha
    have hbC : b∈C:=mem_compIn.mpr hb
    have hcount : 2≤ (C.filter (fun v=>v≠y∧z≠some v)).card :=
      Nat.succ_le_of_lt (one_lt_card.mpr
        ⟨a,mem_filter.mpr ⟨haC,hay,haz⟩,b,mem_filter.mpr ⟨hbC,hby,hbz⟩,hab⟩)
    exact ⟨{ base:=H
             hopt:=hopt
             core:=Hf
             isFlat:=some t
             h_mode:=⟨hf,htr⟩
             hK:=hK
             C:=C
             hC_eq:=rfl
             hC_nontriv:=⟨a,haC,hay,haz⟩
             h_ext_deg:=fun v hv hvy hvt=>qac3 hopt.1 htr.2.2.2.1 hf hv hvy
               (fun h=>hvt (congrArg some h.symm))
             h_flat_large:=fun _ _=>hcount }⟩
  · let C:=ci0 G H.vertsᶜ y
    have hy : y∈C:=mem_compIn.mpr (Rc0.refl (outside_mem.mpr H.y_notMem_verts))
    have hex : ∃ v∈C,v≠y:=by
      by_contra! h
      exact hC (eq_singleton_iff_unique_mem.mpr ⟨hy,h⟩)
    obtain ⟨v,hv,hvy⟩:=hex
    obtain ⟨w,hw,hyw⟩:=Cb.adj_of_linked qk3 hy hv hvy
    exact ⟨{ base:=H
             hopt:=hopt
             core:=H
             isFlat:=none
             h_mode:=⟨rfl,hC⟩
             hK:=hK
             C:=C
             hC_eq:=rfl
             hC_nontriv:=⟨w,hw,hyw.ne.symm,fun h=>hyz w h hyw⟩
             h_ext_deg:=fun _ hv hvy _=>ql7 hopt.1 hv hvy
             h_flat_large:=fun _ h=>by cases h }⟩
end Cr
theorem qu1 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {z : Option V} {q : ℕ}
    (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q) :
    Nonempty (Wc0 G x y z)∨Nonempty (Wc0 G y x z):=by
  rcases qu2 (qb7 ih hHyp hq4 hfail) hHyp.2.1.1
    (qb3 ih hHyp hq4 hfail) z with ⟨H,hH⟩|⟨H,hH⟩
  · exact Or.inl (Cr.working_of_optimal ih hHyp hq4 hfail hH)
  · obtain ⟨hh,hf⟩:=qm6 ih hHyp hq4 hfail
    exact Or.inr (Cr.working_of_optimal ih hh hq4 hf hH)
end DeanK5
end M10
section M11
namespace DeanK5
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y : V} {z : Option V} {q : ℕ}
namespace Fa
open Cb
omit [Fintype V] [DecidableRel G.Adj] in
theorem qae9 {A B : Finset V} {p n a b d e : ℕ}
    (hp : 1≤ p) (hn : 1≤ n) (hab : 2≤ a+b)
    (hd : d=1∨d=2) (he : e=1∨e=2)
    (h : ∀ j : Fin n,∃ t,Pi0 G (insert t B) t y (b+j.val*e) ∧
      ∀ i : Fin p,Pi0 G A x t (a+i.val*d)) (hAB : Disjoint A B) :
    Adm0 G x y (p+n - 1):=by
  classical
  obtain ⟨c,f,hc,hf,hs⟩:=qi9 hp hn hd he a b
  refine ⟨c,f,hab.trans hc,hf,fun k=>?_⟩
  obtain ⟨i,j,hij⟩:=hs k
  obtain ⟨t,⟨Q,hQ,hlQ,hsQ⟩,hP⟩:=h j
  obtain ⟨P,hP,hlP,hsP⟩:=hP i
  have hj:=qa3 hP hQ fun v hv hw =>
    (mem_insert.mp (hsQ v hw)).resolve_right (disjoint_left.mp hAB (hsP v hv))
  exact ⟨P.append Q,hj.1,by rw [hj.2.1,hlP,hlQ,hij]⟩
theorem qa1 (W : Wc0 G x y z) {v : V} (hv : v∈W.C) :
    v∉W.core.verts :=
  (mem_sdiff.mp (qe7 (W.hC_eq ▸ hv))).2
theorem qc2 (W : Wc0 G x y z) : y∈W.C:=by
  rw [W.hC_eq]
  exact mem_compIn.mpr (Rc0.refl (mem_sdiff.mpr ⟨mem_univ _,W.core.y_notMem_verts⟩))
theorem linked (W : Wc0 G x y z) : Lk0 G W.C :=
  W.hC_eq.symm ▸ qk3
theorem qh9 (W : Wc0 G x y z) {v w : V} (hv : v∈W.C) (h : G.Adj v w) :
    w∈W.C∨w∈W.core.verts:=by
  rw [W.hC_eq] at hv ⊢
  exact (qo6 hv h).imp_right fun h=>by simpa using h
theorem mem_neighbors_in {C : Finset V} {u v : V} :
    v∈G.neighborFinset u∩C↔G.Adj u v∧v∈C:=by
  rw [mem_inter,mem_neighborFinset]
private theorem qab6 (W : Wc0 G x y z) {v : V} (hv : v∈W.C) : v≠x :=
  (qa0 W.core.x_mem_verts (qa1 W hv)).symm
theorem qj4 (W : Wc0 G x y z) {v : V} (hv : v∈W.C) :
    G.degree v=(G.neighborFinset v∩W.C).card+(G.neighborFinset v∩W.core.verts).card:=by
  have hd : Disjoint (G.neighborFinset v∩W.C) (G.neighborFinset v∩W.core.verts) :=
    disjoint_left.mpr fun _ h h' =>
      qa1 W (mem_inter.mp h).2 (mem_inter.mp h').2
  have hu : (G.neighborFinset v∩W.C)∪(G.neighborFinset v∩W.core.verts) =
      G.neighborFinset v:=by
    ext w
    simp only [mem_union,mem_inter,mem_neighborFinset]
    exact ⟨fun h=>h.elim And.left And.left,
      fun h=>(qh9 W hv h).elim (fun hw=>Or.inl ⟨h,hw⟩) (fun hw=>Or.inr ⟨h,hw⟩)⟩
  rw [← card_neighborFinset_eq_degree,← card_union_of_disjoint hd,hu]
theorem qt2 (W : Wc0 G x y z) {u v : V} (hu : u∈W.C) (hv : v∈W.C) :
    ∃ n,Pi0 G W.C u v n:=by
  classical
  obtain ⟨P,hP⟩:=linked W u hu v hv
  exact ⟨_,P.bypass,P.bypass_isPath,rfl,fun a ha=>hP a (P.support_bypass_subset_support ha)⟩
omit [DecidableRel G.Adj] in
private theorem qy3 {D : Finset V} {s : V} (hK : Kc0 G 2)
    (hxs : x≠s) (hx : x∈Dᶜ) (hs : s∈Dᶜ) (hc : 2 < Dᶜ.card)
    (hout : ∀ v∈D,∀ w,G.Adj v w→ w∈D∨w=x∨w=s) :
    Rt0 (G.induce (Dᶜ : Finset V)) ⟨x,hx⟩ ⟨s,hs⟩:=by
  classical
  refine qb4 hxs hc (fun w _ u hu v hv=>?_) hx hs
  let r:=if w=x then s else x
  have hr : r∈Dᶜ.erase w:=by
    by_cases he : w=x
    · simpa [r,he,hxs.symm] using hs
    · simpa [r,he,Ne.symm he] using hx
  let f:=fun a : V=>if a∈D then r else a
  have houtside (a : V) (ha : a∈Dᶜ.erase w) : f a=a :=
    if_neg (mem_compl.mp (mem_of_mem_erase ha))
  have hedge (a : V) (ha : a∈D) (b : V) (hb : b∉D) (hbw : b≠w) (hab : G.Adj a b) :
      f a=f b∨(G ⊔ edge x s).Adj (f a) (f b):=by
    simp only [f,if_pos ha,if_neg hb]
    rcases (hout a ha b hab).resolve_left hb with rfl|rfl
    · exact Or.inl (if_neg (Ne.symm hbw))
    · by_cases he : w=x
      · exact Or.inl (if_pos he)
      · exact Or.inr (Or.inr (by simp [r,he,edge_adj,hxs]))
  have hreach:=(kConn_two_iff.mp hK).2 w u (by simp [ne_of_mem_erase hu]) v
    (by simp [ne_of_mem_erase hv])
  have hproj : Rc0 (G ⊔ edge x s) (Dᶜ.erase w) (f u) (f v):=by
    apply hreach.proj f
    · intro a ha b hb hab
      by_cases haD : a∈D <;> by_cases hbD : b∈D
      · exact Or.inl (by simp [f,haD,hbD])
      · exact hedge a haD b hbD (ne_of_mem_erase hb) hab
      · exact (hedge b hbD a haD (ne_of_mem_erase ha) hab.symm).elim
          (Or.inl ∘ Eq.symm) (Or.inr ∘ Adj.symm)
      · simpa [f,haD,hbD] using
          (Or.inr (Or.inl hab) : a=b∨(G ⊔ edge x s).Adj a b)
    · intro a ha
      by_cases haD : a∈D
      · simpa [f,haD] using hr
      · simp [f,haD,ne_of_mem_erase ha]
  rwa [houtside u hu,houtside v hv] at hproj
end Fa
open Fa Cb in
theorem qp5 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z) (hS : W.core.S.card=1) :
    ∃ v∈W.C,∃ t∈W.core.T,G.Adj v t:=by
  classical
  by_contra hT
  obtain ⟨s,hs⟩:=card_eq_one.mp hS
  have hsS : s∈W.core.S:=hs.symm ▸ mem_singleton_self s
  have hxs : x≠s:=fun e=>W.core.x_notMem_S (e ▸ hsS)
  have hsub : W.core.verts⊆W.Cᶜ:=fun v hv =>
    mem_compl.mpr fun hc=>qa1 W hc hv
  have hx:=hsub W.core.x_mem_verts
  have hs':=hsub (W.core.S_subset_verts hsS)
  have hout (v : V) (hv : v∈W.C) (w : V) (h : G.Adj v w) :
      w∈W.C∨w=x∨w=s:=by
    refine (qh9 W hv h).imp_right fun hw=>?_
    rw [Cc0.mem_verts,hs,mem_singleton] at hw
    exact hw.elim Or.inl fun hw=>Or.inr (hw.resolve_right fun ht=>hT ⟨v,hv,w,ht,h⟩)
  have hTc:=W.core.two_le_T
  have hTs : W.core.T⊆W.Cᶜ:=fun _ ht=>hsub (W.core.T_subset_verts ht)
  have hc : 2 < W.Cᶜ.card:=by
    have hle:=card_le_card (insert_subset hx hTs)
    rw [card_insert_of_notMem W.core.x_notMem_T] at hle
    omega
  have hsize:=card_lt_of_notMem (s:=W.Cᶜ) (notMem_compl.mpr (qc2 W))
  obtain ⟨t₁,ht₁,t₂,ht₂,hne⟩:=one_lt_card.mp (by omega : 1 < W.core.T.card)
  have ht (t : V) (ht : t∈W.core.T) : t≠x∧t≠s :=
    ⟨qa0 ht W.core.x_notMem_T,fun e=>disjoint_left.mp W.core.disj hsS (e ▸ ht)⟩
  have hwit : ∃ t∈W.Cᶜ,t≠x∧t≠s∧z≠some t:=by
    by_cases ht₁z : z=some t₁
    · exact ⟨t₂,hTs ht₂,(ht _ ht₂).1,(ht _ ht₂).2,
        fun e=>hne (Option.some.inj (ht₁z.symm.trans e))⟩
    · exact ⟨t₁,hTs ht₁,(ht _ ht₁).1,(ht _ ht₁).2,ht₁z⟩
  have hA:=induce_call (ih.toAt hq4) W.Cᶜ hx hs' z hHyp.1
    (qy3 W.hK hxs hx hs' hc hout) (by omega) (fun u hu hux hus huz =>
      ⟨hHyp.2.2.2 u hux (qa0 (qc2 W) (mem_compl.mp hu)).symm huz,
        fun w huw=>mem_compl.mpr fun hw =>
          ((hout w hw u huw.symm).resolve_left (mem_compl.mp hu)).elim hux hus⟩) hwit
  obtain ⟨c,hc,d,hd,hdx,hcd⟩:=qr3 W.hK (qc2 W)
    (qa1 W · (W.core.T_subset_verts ht₁))
    (fun e=>qa1 W (qc2 W) (e ▸ W.core.x_mem_verts))
    (ht _ ht₁).1
  have hds:=((hout c hc d hcd).resolve_left hd).resolve_left hdx
  subst d
  obtain ⟨n,hP⟩:=qt2 W hc (qc2 W)
  obtain ⟨Q,hQ,-,hQs⟩:=hP.cons hcd.symm (mem_compl.mp hs')
  exact hfail (qr4 hA Q hQ fun v hv hv' =>
    (mem_insert.mp (hQs v hv)).resolve_right (mem_compl.mp hv'))
namespace Fa
omit [Fintype V] [DecidableRel G.Adj] in
theorem qaf0 (H : Cc0 G x y) :
    ∃ a d : ℕ,1≤ a∧(d=1∨d=2) ∧
      ∀ t∈H.T,∀ i : Fin (H.ell+1),Pi0 G H.verts x t (a+i.val*d):=by
  cases hk : H.kind
  · refine ⟨1,1,le_rfl,Or.inl rfl,fun t ht i=>qx1 H hk ht _ ?_⟩
    exact mem_Icc.mpr ⟨by omega,by have:=i.isLt;omega⟩
  · refine ⟨2,1,by omega,Or.inl rfl,fun t ht i=>ql6 H hk ht _ ?_⟩
    exact mem_Icc.mpr ⟨by omega,by have:=i.isLt;omega⟩
  · exact ⟨1,2,le_rfl,Or.inr rfl,fun t ht i=>(ql5 H hk ht i).len (by ring)⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem qaf1 (H : Cc0 G x y) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
      ∀ s∈H.S,∀ i : Fin H.ell,Pi0 G H.verts x s (a+i.val*d):=by
  cases hk : H.kind
  · refine ⟨2,1,le_rfl,Or.inl rfl,fun s hs _=>?_⟩
    rw [(H.shape1 hk).1] at hs
    exact (notMem_empty s hs).elim
  · refine ⟨3,1,by omega,Or.inl rfl,fun s hs i=>qh8 H hk hs _ ?_⟩
    exact mem_insert_of_mem (mem_Icc.mpr ⟨by omega,by have:=i.isLt;omega⟩)
  · obtain ⟨t,ht⟩:=card_pos.mp (by have:=H.two_le_T;omega : 0 < H.T.card)
    exact ⟨2,2,le_rfl,Or.inr rfl,fun s hs i =>
      ((qr0 H hk hs ht i).mono (erase_subset _ _)).len (by ring)⟩
theorem qag4 (W : Wc0 G x y z) {n b e : ℕ} (hn : 1≤ n) (hb : 1≤ b)
    (he : e=1∨e=2)
    (h : ∀ j : Fin n,∃ t∈W.core.T,Pi0 G (insert t W.C) t y (b+j.val*e)) :
    Adm0 G x y (W.core.ell+1+n - 1):=by
  obtain ⟨a,d,ha,hd,hP⟩:=qaf0 W.core
  exact qae9 (by omega) hn (by omega) hd he
    (fun j=>(h j).imp fun t ⟨ht,hQ⟩=>⟨hQ,hP t ht⟩)
    (disjoint_left.mpr fun _ hv hc=>qa1 W hc hv)
theorem qal6 (W : Wc0 G x y z) {n b e : ℕ} (hn : 1≤ n) (hp : 1≤ W.core.ell)
    (he : e=1∨e=2)
    (h : ∀ j : Fin n,∃ s∈W.core.S,Pi0 G (insert s W.C) s y (b+j.val*e)) :
    Adm0 G x y (W.core.ell+n - 1):=by
  obtain ⟨a,d,ha,hd,hP⟩:=qaf1 W.core
  exact qae9 hp hn (by omega) hd he
    (fun j=>(h j).imp fun s ⟨hs,hQ⟩=>⟨hQ,hP s hs⟩)
    (disjoint_left.mpr fun _ hv hc=>qa1 W hc hv)
private theorem qac2 (W : Wc0 G x y z) {t : V} (ht : W.isFlat=some t) :
    Ifo0 W.base W.core t∧Ft0 z W.base t:=by
  simpa only [ht] using W.h_mode
private theorem qaq8 (W : Wc0 G x y z) {t : V} (ht : W.isFlat=some t) :
    G.neighborFinset y∩W.C={t}:=by
  obtain ⟨hf,htr⟩:=qac2 W ht
  have hNy:=htr.2.2.2.2.1
  ext v
  rw [mem_inter,mem_singleton,hNy]
  constructor
  · rintro ⟨hv,hvC⟩
    by_contra hne
    apply qa1 W hvC
    exact W.core.T_subset_verts (hf.2.2.2.1.symm ▸ mem_erase.mpr ⟨hne,hv⟩)
  · rintro rfl
    have hyt : G.Adj y v:=(mem_neighborFinset _ _ _).mp (hNy.symm ▸ hf.2.1)
    exact ⟨hf.2.1,W.hC_eq.symm ▸ mem_compIn.mpr (Rc0.adj
      (by simp [W.core.y_notMem_verts]) (by simp [hf.t₀_notMem]) hyt)⟩
private theorem qap2 (W : Wc0 G x y z) {t s : V} (ht : W.isFlat=some t)
    (hs : s∈W.base.S) (hS : W.core.S=W.base.S.erase s) :
    3≤ (G.neighborFinset t∩W.C).card:=by
  obtain ⟨hf,htr⟩:=qac2 W ht
  have hyt:=mem_neighbors_in.mp
    ((qaq8 W ht).symm ▸ mem_singleton_self t)
  have hts:=(W.base.shape3 hf.1).2.2.2.2.2 s hs t hf.2.1
  have hsH : s∉W.core.verts:=by
    rw [Cc0.mem_verts,hS]
    exact fun h=>h.elim (qa0 hs W.base.x_notMem_S) fun h =>
      h.elim (notMem_erase _ _) (fun h=>disjoint_left.mp W.base.disj hs (hf.T_subset h))
  obtain ⟨d,d₀,hD,hd₀,hdy,-⟩:=htr.2.2.2.2.2.2
  have hd₀H : d₀∉W.base.verts:=mem_compl.mp hD.right_mem
  have hd₀y : d₀≠y:=fun e=>hdy (htr.2.2.1 d (e ▸ hD.symm))
  have hin (v : V) (hv : G.Adj t v) (hvH : v∉W.core.verts) :
      v∈G.neighborFinset t∩W.C :=
    mem_neighbors_in.mpr ⟨hv,(qh9 W hyt.2 hv).resolve_right hvH⟩
  have hy:=hin y hyt.1.symm W.core.y_notMem_verts
  have hsub : ({y,s,d₀} : Finset V)⊆G.neighborFinset t∩W.C :=
    insert_subset hy (insert_subset (hin s hts.symm hsH)
      (singleton_subset_iff.mpr (hin d₀ hd₀.symm (fun h=>hd₀H (hf.verts_subset h)))))
  have hcard:=card_le_card hsub
  have hsd : s≠d₀:=qa0 (W.base.S_subset_verts hs) hd₀H
  rw [card_insert_of_notMem (qf5
    (qa0 hs W.base.y_notMem_S).symm hd₀y.symm),card_pair hsd] at hcard
  exact hcard
private theorem qy9 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z) {b zv : V} (hz : z=some zv) (hzC : zv∈W.C) (hzy : zv≠y)
    (hleaf : G.neighborFinset zv∩W.C={b})
    (hT : ∀ t∈W.core.T,¬ G.Adj zv t) : ∃ s∈W.core.S,G.Adj zv s:=by
  have hzx:=qab6 W hzC
  obtain ⟨v,hv,hvb⟩:=Cb.exists_adj_ne W.hK zv b
  have hv' : v∉W.C:=fun hvC=>hvb (mem_singleton.mp (hleaf ▸
    mem_neighbors_in.mpr ⟨hv,hvC⟩))
  rcases Cc0.mem_verts.mp ((qh9 W hzC hv).resolve_left hv') with rfl|hs|ht
  · exact (qf3 ih hHyp hq4 hfail zv hz hzx hzy hv.symm).elim
  · exact ⟨v,hs,hv⟩
  · exact (hT v ht hv).elim
omit [Fintype V] [DecidableRel G.Adj] in
theorem qv1 {A D : Finset V} {c v : V} (hc : c∉D) (hv : v∉D)
    (hD : ∀ a∈D,∀ w∈A,G.Adj a w→ w∈D∨w=c)
    {P : G.Walk c v} (hP : P.IsPath) (hA : ∀ a∈P.support,a∈A) :
    ∀ a∈P.support,a∉D:=by
  cases P with
  | nil=>simpa using hc
  | cons h Q =>
    rw [Walk.cons_isPath_iff] at hP
    intro a ha haD
    rw [Walk.support_cons,List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact hc haD
    · apply hv
      apply qb9 (D:=fun w=>w∉A∨w=c)
        (fun u hu w huw=>by
          by_cases hw : w∈A
          · exact (hD u hu w hw huw).imp_right Or.inr
          · exact Or.inr (Or.inl hw)) (Q.dropUntil a ha) haD _ _ (Walk.end_mem_support _)
      intro w hw
      have hwQ:=Q.support_dropUntil_subset_support ha hw
      exact fun e=>e.elim (fun e=>e (hA w (by simp [hwQ]))) (fun e=>hP.2 (e ▸ hwQ))
theorem qap1 (W : Wc0 G x y z) {b zv : V} (hbC : b∈W.C)
    (hzC : zv∈W.C) (hby : b≠y) (hzy : zv≠y) (hleaf : G.neighborFinset zv∩W.C={b})
    (hb2 : (G.neighborFinset b∩W.C).card=2) :
    ∃ c∈W.C,∃ n,G.Adj b zv∧G.Adj b c∧c≠zv ∧
      G.neighborFinset b∩W.C={zv,c}∧Pi0 G ((W.C.erase zv).erase b) c y n:=by
  classical
  have hzb:=(mem_neighbors_in.mp (hleaf.symm ▸ mem_singleton_self b)).1
  have hzm:=mem_neighbors_in.mpr ⟨hzb.symm,hzC⟩
  obtain ⟨c,hc,hcz⟩:=exists_mem_ne (by omega : 1 < (G.neighborFinset b∩W.C).card) zv
  have he:=eq_of_subset_of_card_le
    (insert_subset hzm (singleton_subset_iff.mpr hc))
    (by rw [hb2,card_pair hcz.symm])
  obtain ⟨hbc,hcC⟩:=mem_neighbors_in.mp hc
  obtain ⟨n,P,hP,hl,hPs⟩:=qt2 W hcC (qc2 W)
  have hav (a : V) (ha : a∈P.support) : a∉({b,zv} : Finset V) :=
    qv1 (by simp [hbc.ne.symm,hcz]) (by simp [hby.symm,hzy.symm])
      (fun u hu w hw huw=>by
        rcases mem_insert.mp hu with rfl|hu
        · have hw':=mem_insert.mp (he.symm ▸ mem_neighbors_in.mpr ⟨huw,hw⟩)
          exact hw'.elim (fun e=>Or.inl (by simp [e])) (fun e=>Or.inr (mem_singleton.mp e))
        · rw [mem_singleton.mp hu] at huw
          have e:=mem_singleton.mp (hleaf ▸ mem_neighbors_in.mpr ⟨huw,hw⟩)
          exact Or.inl (by simp [e])) hP hPs a ha
  exact ⟨c,hcC,n,hzb.symm,hbc,hcz,he.symm,P,hP,hl,
    fun a ha=>by simpa [and_assoc] using And.intro (hav a ha) (hPs a ha)⟩
private theorem qk8 (W : Wc0 G x y z) {b : V}
    (h : ∀ v∈W.C,v=y∨v=b∨z=some v) :
    (W.C.filter (fun v=>v≠y∧z≠some v)).card≤ 1:=by
  simpa using (card_le_card (t:={b}) fun v hv=>by
    obtain ⟨hvC,hvy,hvz⟩:=mem_filter.mp hv
    exact mem_singleton.mpr ((h v hvC).resolve_left hvy |>.resolve_right hvz) :
      (W.C.filter (fun v=>v≠y∧z≠some v)).card≤ ({b} : Finset V).card)
private theorem qy0 (W : Wc0 G x y z)
    (h : (W.C.filter (fun v=>v≠y∧z≠some v)).card≤ 1) :
    W.isFlat=none∧W.core=W.base:=by
  cases hf : W.isFlat with
  | none=>exact ⟨rfl,(show W.core=W.base∧_ by simpa only [hf] using W.h_mode).1⟩
  | some t =>
    have:=W.h_flat_large t hf
    omega
private theorem qr9 (W : Wc0 G x y z) {b zv c : V}
    (hz : z=some zv) (hzy : zv≠y)
    (hleaf : G.neighborFinset zv∩W.C={b})
    (hpair : G.neighborFinset b∩W.C={zv,c}) : W.isFlat≠some b:=by
  classical
  intro hf
  have hy:=qaq8 W hf
  have hyb:=(mem_neighbors_in.mp (hy.symm ▸ mem_singleton_self b)).1
  have hc : c=y:=by
    have h:=mem_insert.mp (hpair ▸ mem_neighbors_in.mpr ⟨hyb.symm,qc2 W⟩)
    exact (mem_singleton.mp (h.resolve_left hzy.symm)).symm
  subst c
  have hsub : W.C⊆{y,b,zv}:=by
    intro v hv
    obtain ⟨P,hP⟩:=linked W y (qc2 W) v hv
    refine qb9 (D:=fun w=>w∉W.C) (fun a ha w haw=>?_)
      P (mem_insert_self _ _) (fun a ha h=>h (hP a ha)) v P.end_mem_support
    by_cases hw : w∈W.C
    · left
      have h:=mem_neighbors_in.mpr ⟨haw,hw⟩
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;>
        simp_all only [mem_insert,mem_singleton] <;> tauto
    · exact Or.inr hw
  have hord (v : V) (hv : v∈W.C) : v=y∨v=b∨z=some v:=by
    have hm : v=y∨v=b∨v=zv:=by simpa using hsub hv
    rcases hm with rfl|rfl|rfl <;> simp [hz]
  simp [(qy0 W (qk8 W hord)).1] at hf
private theorem qw0 (W : Wc0 G x y z) {b c : V}
    (hbC : b∈W.C) (hby : b≠y) (hbc : G.Adj b c) (hbflat : W.isFlat≠some b)
    (he : (G.neighborFinset b∩W.core.verts).card=W.core.ell+1)
    (hc2 : (G.neighborFinset c∩W.C).card < 3) : W.isFlat≠some c:=by
  classical
  intro hc
  obtain ⟨hf,_⟩:=qac2 W hc
  rcases hf.2.2.2.2 with ⟨_,s,hs,hS⟩|⟨_,hS⟩
  · have:=qap2 W hc hs hS
    omega
  have hcB : c∈W.base.verts:=W.base.T_subset_verts hf.2.1
  have hbB : b∉W.base.verts:=by
    intro hb
    apply qa1 W hbC
    rcases Cc0.mem_verts.mp hb with rfl|hb|hb
    · exact W.core.x_mem_verts
    · exact W.core.S_subset_verts (hS.symm ▸ hb)
    · exact W.core.T_subset_verts (hf.2.2.2.1.symm ▸
        mem_erase.mpr ⟨fun e=>hbflat (e ▸ hc),hb⟩)
  have hh:=(ql7 W.hopt.1 hbB hby).1
  have hsub : insert c (G.neighborFinset b∩W.core.verts)⊆G.neighborFinset b∩W.base.verts :=
    insert_subset (mem_neighbors_in.mpr ⟨hbc,hcB⟩)
      (fun _ h=>mem_inter.mpr ⟨(mem_inter.mp h).1,hf.verts_subset (mem_inter.mp h).2⟩)
  have hcard:=card_le_card hsub
  rw [card_insert_of_notMem (fun h=>hf.t₀_notMem (mem_inter.mp h).2),he] at hcard
  rw [W.base.ell_t3 hf.1,← hS,← W.core.ell_t3 hf.2.2.1] at hh
  omega
end Fa
open Fa in
theorem qh2 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z) {b zv : V} (hz : z=some zv) (hzC : zv∈W.C)
    (hzy : zv≠y) (hbC : b∈W.C) (hby : b≠y)
    (hleaf : G.neighborFinset zv∩W.C={b}) (hb2 : (G.neighborFinset b∩W.C).card=2) :
    W.core.ell=q - 2 ∧
    (G.neighborFinset b∩W.core.verts).card=W.core.ell+1 ∧
    (∃ t∈W.core.T,G.Adj b t)∧(∃ s∈W.core.S,G.Adj zv s) ∧
    (∀ t∈W.core.T,¬ G.Adj zv t) ∧
    ∃ c∈W.C,c≠zv∧G.neighborFinset b∩W.C={zv,c} ∧
      (∀ t∈W.core.T,¬ G.Adj c t)∧(c≠y→ 3≤ (G.neighborFinset c∩W.C).card):=by
  classical
  have h3:=qb6 ih hHyp hq4 hfail
  obtain ⟨c,hcC,n,hbz,hbc,hcz,hpair,hP⟩:=qap1 W hbC hzC hby hzy hleaf hb2
  have hbflat:=qr9 W hz hzy hleaf hpair
  have hbx:=qab6 W hbC
  have hd:=hHyp.2.2.2 b hbx hby fun h=>hbz.ne (Option.some.inj (h.symm.trans hz))
  have hs:=qj4 W hbC
  rw [hb2] at hs
  obtain ⟨hbnd,heq⟩:=W.h_ext_deg b (qa1 W hbC) hby hbflat
  have hPC:=hP.mono ((erase_subset _ _).trans (erase_subset _ _))
  have hB:=hP.cons hbc (notMem_erase _ _)
  have hBC:=hB.mono (insert_subset hbC ((erase_subset _ _).trans (erase_subset _ _)))
  have hZC:=((hB.cons hbz.symm (by simp [hbz.ne.symm])).mono
    (insert_subset hzC (insert_subset hbC
      ((erase_subset _ _).trans (erase_subset _ _))))).len (by omega : n+1+1=n+2)
  have htb' : ∃ t∈W.core.T,G.Adj b t:=by
    by_contra hT
    have hle:=W.h_ell_le hfail
    have hlt : (G.neighborFinset b∩W.core.verts).card < W.core.ell+1 :=
      lt_of_le_of_ne hbnd (fun e=>hT (heq e))
    have hno (v : V) (hv : v∈W.C) (t : V) (ht : t∈W.core.T) : ¬ G.Adj v t :=
      fun h=>by have:=W.h_ell_le_tight hfail (Or.inr ⟨v,hv,t,ht,h⟩);omega
    obtain ⟨sz,hsz,hzs⟩:=qy9 ih hHyp hq4 hfail W hz hzC hzy hleaf (hno zv hzC)
    obtain ⟨s,hs,hbs⟩ : ∃ s∈W.core.S,G.Adj b s:=by
      by_contra hn
      have hc:=card_le_card (s:=G.neighborFinset b∩W.core.verts) (t:={x})
        (fun v hv=>by
          obtain ⟨hv,hvH⟩:=mem_inter.mp hv
          have ha:=(mem_neighborFinset _ _ _).mp hv
          exact mem_singleton.mpr ((Cc0.mem_verts.mp hvH).resolve_right fun h =>
            h.elim (fun h=>hn ⟨v,h,ha⟩) (fun h=>hno b hbC v h ha)))
      simp at hc
      omega
    apply hfail (qc0 (by omega : q≤ W.core.ell+2 - 1) ?_)
    apply qal6 W (b:=n+2) (e:=1) (by omega) (by omega) (Or.inl rfl)
    intro j
    rcases qa8 j with rfl|rfl
    · exact ⟨s,hs,(hBC.cons hbs.symm (fun h=>qa1 W h (W.core.S_subset_verts hs))).len
        (by simp)⟩
    · exact ⟨sz,hsz,(hZC.cons hzs.symm (fun h=>qa1 W h (W.core.S_subset_verts hsz))).len
        (by simp)⟩
  obtain ⟨tb,htb,hbt⟩:=htb'
  have htight:=W.h_ell_le_tight hfail (Or.inr ⟨b,hbC,tb,htb,hbt⟩)
  have hell : W.core.ell=q - 2:=by omega
  have he : (G.neighborFinset b∩W.core.verts).card=W.core.ell+1:=by omega
  have htout (t : V) (ht : t∈W.core.T) : t∉W.C :=
    fun h=>qa1 W h (W.core.T_subset_verts ht)
  have hTb:=hBC.cons hbt.symm (htout tb htb)
  have hnz (t : V) (ht : t∈W.core.T) (hzt : G.Adj zv t) : False:=by
    apply hfail (qc0 (by omega : q≤ W.core.ell+1+2 - 1) ?_)
    apply qag4 W (b:=n+2) (e:=1) (by omega) (by omega) (Or.inl rfl)
    intro j
    rcases qa8 j with rfl|rfl
    · exact ⟨tb,htb,hTb.len (by simp)⟩
    · exact ⟨t,ht,(hZC.cons hzt.symm (htout t ht)).len (by simp)⟩
  have hnc (t : V) (ht : t∈W.core.T) (hct : G.Adj c t) : False:=by
    apply hfail (qc0 (by omega : q≤ W.core.ell+1+2 - 1) ?_)
    apply qag4 W (b:=n+1) (e:=1) (by omega) (by omega) (Or.inl rfl)
    intro j
    rcases qa8 j with rfl|rfl
    · exact ⟨t,ht,(hPC.cons hct.symm (htout t ht)).len (by simp)⟩
    · exact ⟨tb,htb,hTb.len (by simp)⟩
  refine ⟨hell,he,⟨tb,htb,hbt⟩,qy9 ih hHyp hq4 hfail W hz hzC hzy hleaf hnz,
    hnz,c,hcC,hcz,hpair,hnc,fun hcy=>?_⟩
  by_contra hc2
  have hcf:=qw0 W hbC hby hbc hbflat he (by omega)
  obtain ⟨hcbd,hce⟩:=W.h_ext_deg c (qa1 W hcC) hcy hcf
  have hcne : (G.neighborFinset c∩W.core.verts).card≠W.core.ell+1 :=
    fun e=>(hce e).elim fun t ⟨ht,hct⟩=>hnc t ht hct
  have hcz' : z≠some c:=fun e=>hcz (Option.some.inj (e.symm.trans hz))
  have hcx:=qab6 W hcC
  have:=hHyp.2.2.2 c hcx hcy hcz'
  have:=qj4 W hcC
  omega
namespace Fa
private theorem qal9 (hHyp : Ch0 G x y z q) (hfail : ¬ Adm0 G x y q)
    (hq : 2≤ q) (W : Wc0 G x y z) {b : V} (hby : b≠y) (hbz : z≠some b)
    (hbC : b∈W.C) (hsub : W.C⊆{y,b}) : False:=by
  classical
  have hflat:=(qy0 W (qk8 W fun v hv=>by simpa using
    (Or.imp_right Or.inl (show v=y∨v=b by simpa using hsub hv) :
      v=y∨v=b∨z=some v))).1
  have hext:=W.h_ext_deg b (qa1 W hbC) hby (by simp [hflat])
  have hle:=W.h_ell_le hfail
  have hc : (G.neighborFinset b∩W.C).card≤ 1:=by
    simpa using (card_le_card (t:={y}) fun v hv=>by
      obtain ⟨hv,hvC⟩:=mem_inter.mp hv
      have hm : v=y∨v=b:=by simpa using hsub hvC
      exact mem_singleton.mpr (hm.resolve_right (mem_neighborFinset G b v |>.mp hv |>.ne.symm)))
  have hd:=hHyp.2.2.2 b (qab6 W hbC) hby hbz
  have hs:=qj4 W hbC
  obtain ⟨t,ht,hbt⟩:=hext.2 (by have:=hext.1;omega)
  have:=W.h_ell_le_tight hfail (Or.inr ⟨b,hbC,t,ht,hbt⟩)
  have:=hext.1
  omega
private theorem qaa5 (W : Wc0 G x y z) {b zv : V}
    (he : W.C={y,b,zv}) (hby : b≠y) (hzy : zv≠y) (hbz : b≠zv)
    (hyz : ¬ G.Adj y zv) :
    G.Adj b y∧G.Adj b zv ∧
      G.neighborFinset zv∩W.C={b}∧G.neighborFinset b∩W.C={zv,y}:=by
  have hbC : b∈W.C:=by simp [he]
  have hzC : zv∈W.C:=by simp [he]
  obtain ⟨u,huC,hyu⟩:=Cb.adj_of_linked (linked W) (qc2 W) hbC hby
  have hby' : G.Adj b y:=by
    have hu : u=y∨u=b∨u=zv:=by simpa [he] using huC
    rcases hu with rfl|rfl|rfl
    · exact (hyu.ne rfl).elim
    · exact hyu.symm
    · exact (hyz hyu).elim
  obtain ⟨u,huC,hzu⟩:=Cb.adj_of_linked (linked W) hzC hbC hbz
  have hbz' : G.Adj b zv:=by
    have hu : u=y∨u=b∨u=zv:=by simpa [he] using huC
    rcases hu with rfl|rfl|rfl
    · exact (hyz hzu.symm).elim
    · exact hzu.symm
    · exact (hzu.ne rfl).elim
  refine ⟨hby',hbz',?_,?_⟩ <;> ext v <;>
    simp only [he,mem_inter,mem_neighborFinset,mem_insert,mem_singleton]
  · constructor
    · rintro ⟨h,(rfl|rfl|rfl)⟩
      · exact (hyz h.symm).elim
      · rfl
      · exact (h.ne rfl).elim
    · rintro rfl
      exact ⟨hbz'.symm,Or.inr (Or.inl rfl)⟩
  · constructor
    · rintro ⟨h,(rfl|rfl|rfl)⟩ <;> simp_all
    · rintro (rfl|rfl) <;> simp_all
private theorem qaa2 (W : Wc0 G x y z)
    (hfail : ¬ Adm0 G x y q) (hk : W.core.kind=.t2) (hell : W.core.ell=q - 2)
    {b zv t s : V} (hbC : b∈W.C) (hzC : zv∈W.C)
    (ht : t∈W.core.T) (hs : s∈W.core.S)
    (hbt : G.Adj b t) (hzs : G.Adj zv s) (hbz : G.Adj b zv) (hby : G.Adj b y)
    (hzy : zv≠y) : False:=by
  have h3 : 2≤ W.core.ell:=by rw [W.core.ell_t2 hk];exact W.core.two_le_T
  have hB:=qa1 W hbC
  have hZ:=qa1 W hzC
  have hy:=W.core.y_notMem_verts
  have hQ:=qh8 W.core hk hs (W.core.ell+2)
    (mem_insert_of_mem (mem_Icc.mpr ⟨by omega,le_rfl⟩))
  have hQ':=((hQ.concat hzs.symm hZ).concat hbz.symm (by simp [hbz.ne,hB])).concat hby
    (by simp [hby.ne.symm,hzy.symm,hy])
  refine hfail ⟨4,1,by omega,Or.inl rfl,fun i=>?_⟩
  have hi:=i.isLt
  by_cases h : i.val≤ W.core.ell
  · have hp:=ql6 W.core hk ht (2+i.val) (mem_Icc.mpr ⟨by omega,by omega⟩)
    obtain ⟨P,hP,hl,_⟩:=(hp.concat hbt.symm hB).concat hby (by simp [hby.ne.symm,hy])
    exact ⟨P,hP,by omega⟩
  · obtain ⟨P,hP,hl,_⟩:=hQ'
    exact ⟨P,hP,by omega⟩
end Fa
open Fa in
theorem qg0 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z) : ¬ ∃ b zv,z=some zv∧W.C={y,b,zv}:=by
  classical
  rintro ⟨b,zv,hz,he⟩
  obtain ⟨w,hw,hwy,hwz⟩:=W.hC_nontriv
  have hw' : w=y∨w=b∨w=zv:=by simpa [he] using hw
  have hwb:=(hw'.resolve_left hwy).resolve_right (fun e=>hwz (e ▸ hz))
  subst w
  have hbz : b≠zv:=fun e=>hwz (e ▸ hz)
  by_cases hzy : zv=y
  · apply qal9 hHyp hfail (Nat.le_of_succ_le (qb6 ih hHyp hq4 hfail)) W hwy hwz hw
    intro v hv
    simpa [he,hzy,or_comm] using hv
  have hzC : zv∈W.C:=by simp [he]
  have hzx:=qab6 W hzC
  have hyz:=qd5 ih hHyp hq4 hfail zv hz hzx hzy
  obtain ⟨hby,hbz',hleaf,hpair⟩:=qaa5 W he hwy hzy hbz hyz
  obtain ⟨hell,_,⟨t,ht,hbt⟩,⟨s,hs,hzs⟩,hnz,c,_,hcz,hc,hnc,_⟩ :=
    qh2 ih hHyp hq4 hfail W hz hzC hzy hw hwy hleaf
      (by rw [hpair,card_pair hzy])
  have hcy : c=y:=by
    have hm : c∈({zv,y} : Finset V):=hpair ▸ hc.symm ▸ mem_insert_of_mem
      (mem_singleton_self c)
    simpa [hcz] using hm
  subst c
  have hk : W.core.kind=.t3:=by
    cases hk : W.core.kind
    · rw [(W.core.shape1 hk).1] at hs
      exact (notMem_empty _ hs).elim
    · exact (qaa2 W hfail hk hell hw hzC ht hs hbt hzs hbz' hby hzy).elim
    · rfl
  have hord : ∀ v∈W.C,v=y∨v=b∨z=some v:=by
    intro v hv
    have hm : v=y∨v=b∨v=zv:=by simpa [he] using hv
    rcases hm with rfl|rfl|rfl <;> simp [hz]
  have hcore:=(qy0 W (qk8 W hord)).2
  have hopt : Ioc0 G x y z W.core:=hcore.symm ▸ W.hopt
  have hxy:=qb3 ih hHyp hq4 hfail
  obtain ⟨H⟩:=qu3 W.hK W.core.x_ne_y.symm (fun h=>hxy h.symm)
  have hr:=hopt.2.1 H
  have hr' : H.kind.rank=W.core.kind.rank:=by
    rw [hk] at hr ⊢
    cases hk' : H.kind <;> simp [hk',Ck0.rank] at hr ⊢
  obtain ⟨hdeg,hdist⟩:=hopt.2.2 H hr'
  have hNy : G.neighborFinset y⊆insert b W.core.S:=by
    intro v hv
    have hyv:=(mem_neighborFinset _ _ _).mp hv
    rcases qh9 W (qc2 W) hyv with hC|hH
    · rcases hord v hC with rfl|rfl|hvz
      · exact (hyv.ne rfl).elim
      · exact mem_insert_self _ _
      · exact (hyz (Option.some.inj (hvz.symm.trans hz) ▸ hyv)).elim
    · rcases Cc0.mem_verts.mp hH with rfl|hs|ht
      · exact (hxy hyv.symm).elim
      · exact mem_insert_of_mem hs
      · exact (hnc v ht hyv).elim
  have hTy : G.degree y≤ W.core.ell+1:=by
    have h:=card_le_card hNy
    rw [card_neighborFinset_eq_degree,card_insert_of_notMem
      (fun h=>qa1 W hw (W.core.S_subset_verts h)),← W.core.ell_t3 hk] at h
    omega
  have hTx : W.core.T⊆G.neighborFinset x:=fun t ht =>
    (mem_neighborFinset _ _ _).mpr ((W.core.shape3 hk).2.2.1 t ht)
  have hcard:=card_le_card hTx
  rw [card_neighborFinset_eq_degree] at hcard
  have hCT:=(W.core.shape3 hk).1
  rw [← W.core.ell_t3 hk] at hCT
  have hNx:=eq_of_subset_of_card_le hTx (by rw [card_neighborFinset_eq_degree];omega)
  have hd:=hdist (by omega) zv hz
  have hdy:=G.dist_le (Walk.cons hby.symm (Walk.cons hbz' Walk.nil))
  have hdx : G.dist x zv≤ 2:=by simpa using hd.trans hdy
  have hxz:=qf3 ih hHyp hq4 hfail zv hz hzx hzy
  have hconn:=qc7 W.hK
  have hpos:=hconn.one_lt_dist_of_ne_of_not_adj hzx.symm hxz
  obtain ⟨P,hP⟩:=hconn.exists_walk_length_eq_dist x zv
  have hlen : P.length=2:=by omega
  cases P with
  | nil=>simp at hlen
  | cons h P =>
    cases P with
    | nil=>simp at hlen
    | cons h' P =>
      have hnil : P.length=0:=by simpa using hlen
      cases P with
      | nil=>exact hnz _ (hNx ▸ (mem_neighborFinset _ _ _).mpr h) h'.symm
      | cons _ _=>simp at hnil
open Fa in
theorem qn3 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z) : 2≤ (W.C.filter (fun v=>v≠y∧z≠some v)).card:=by
  classical
  by_contra h
  obtain ⟨b,hb,hby,hbz⟩:=W.hC_nontriv
  have huniq (v : V) (hv : v∈W.C) : v=y∨v=b∨z=some v:=by
    by_contra! hn
    have h2 : 1 < (W.C.filter (fun v=>v≠y∧z≠some v)).card :=
      one_lt_card.mpr ⟨v,mem_filter.mpr ⟨hv,hn.1,hn.2.2⟩,
      b,mem_filter.mpr ⟨hb,hby,hbz⟩,hn.2.1⟩
    omega
  by_cases hz : ∃ zv∈W.C,z=some zv
  · obtain ⟨zv,hzC,hz⟩:=hz
    apply qg0 ih hHyp hq4 hfail W
    refine ⟨b,zv,hz,Finset.Subset.antisymm (fun v hv=>?_)
      (insert_subset (qc2 W) (insert_subset hb (singleton_subset_iff.mpr hzC)))⟩
    rcases huniq v hv with rfl|rfl|e
    · simp
    · simp
    · simp [Option.some.inj (e.symm.trans hz)]
  · apply qal9 hHyp hfail (Nat.le_of_succ_le (qb6 ih hHyp hq4 hfail)) W hby hbz hb
    intro v hv
    simpa using (huniq v hv).imp_right (fun h=>h.resolve_right (fun e=>hz ⟨v,hv,e⟩))
end DeanK5
end M11
section M12
namespace DeanK5
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y : V} {z : Option V} {q : ℕ}
def Ici0 (G : SimpleGraph V) (C : Finset V) (v : V) : Prop :=
  v∈C∧¬ Lk0 G (C.erase v)
structure Ibo0 (G : SimpleGraph V) (C B : Finset V) : Prop where
  subset : B⊆C
  card : 2≤ B.card
  linked : Lk0 G B
  erase_linked : ∀ v∈B,Lk0 G (B.erase v)
  separates : ∀ v∈C,v∉B→ ∃ c∈B,∀ w∈B,¬ Rc0 G (C.erase c) v w
def Bb0 (G : SimpleGraph V) (C B : Finset V) (v : V) : Prop :=
  ∃ u∈C,u∉B∧G.Adj v u
structure Fb0 (G : SimpleGraph V) (C : Finset V) (y : V) (z : Option V)
    (B : Finset V) (b : V) : Prop where
  block : Ibo0 G C B
  exit_mem : b∈B
  exit_reach : Rc0 G (C\B.erase b) b y
  exception : ∃ e : Option V,
    (∀ v∈B.erase b,(Ici0 G C v∨v=y∨z=some v)→ e=some v) ∧
      ∃ v∈B.erase b,e≠some v
namespace Fb
open Cb Fa
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qe5 {A : Finset V} {u v : V} (h : Rc0 G A u v) :
    ∃ n,Pi0 G A u v n:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨_,p.bypass,p.bypass_isPath,rfl,fun w hw=>hp w (p.support_bypass_subset_support hw)⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem qi4 {A : Finset V} {u v : V} (h : Rc0 G A u v) (hne : u≠v) :
    ∃ a∈A,G.Adj u a:=by
  obtain ⟨p,hp⟩:=h
  cases p with
  | nil=>exact (hne rfl).elim
  | cons had p=>exact ⟨_,hp _ (by simp),had⟩
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qi5 {A B : Finset V} {u v : V} (h : Rc0 G A u v) (hv : v∈B) :
    ∃ a∈B,Rc0 G (A\B.erase a) u a:=by
  obtain ⟨p,hp⟩:=h
  obtain ⟨a,ha,r,hrs,hr,-⟩:=qe9 (·∈B) p hv
  exact ⟨a,ha,r,fun t ht=>mem_sdiff.mpr
    ⟨hp t (hrs t ht),fun h=>(ne_of_mem_erase h) (hr t ht (mem_of_mem_erase h))⟩⟩
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qr1 {A P : Finset V} {w u v : V}
    (_ : P⊆A.erase w) (hcl : ∀ c∈P,∀ d∈A.erase w,G.Adj c d→ d∈P)
    (hu : u∈P) (hv : v∉P) (r : Rc0 G (A.erase w) u v) : False:=by
  obtain ⟨p,hp⟩:=r
  exact hv (qb9 (D:=fun d=>d∉A.erase w)
    (fun c hc d h=>or_iff_not_imp_right.mpr fun hn=>hcl c hc d (not_not.mp hn) h)
    p hu (fun a ha h=>h (hp a ha)) v p.end_mem_support)
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qaj9 {A P : Finset V} {w : V} (hA : Lk0 G A) (hw : w∈A)
    (hP : P⊆A.erase w) (hne : P.Nonempty)
    (hcl : ∀ c∈P,∀ d∈A.erase w,G.Adj c d→ d∈P) (hl : Lk0 G P) :
    Lk0 G (insert w P):=by
  obtain ⟨v,hv⟩:=hne
  obtain ⟨c,hc,r⟩:=qi5 (hA w hw v (mem_of_mem_erase (hP hv))) hv
  obtain ⟨a,ha,had⟩:=qi4 r.symm (ne_of_mem_erase (hP hc))
  have haw : a=w:=by
    by_contra h
    exact (mem_sdiff.mp ha).2 (mem_erase.mpr ⟨had.ne.symm,
      hcl c hc a (mem_erase.mpr ⟨h,(mem_sdiff.mp ha).1⟩) had⟩)
  subst a
  have hcw : Rc0 G (insert w P) w c :=
    Rc0.adj (mem_insert_self _ _) (mem_insert_of_mem hc) had.symm
  refine qa4 w fun a ha=>?_
  rcases mem_insert.mp ha with rfl|ha
  · exact Rc0.refl (mem_insert_self _ _)
  · exact hcw.trans ((hl c hc a ha).mono (subset_insert _ _))
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qah8 {A P B : Finset V} {w : V} (hw : w∈A)
    (hP : P⊆A.erase w) (hcl : ∀ c∈P,∀ d∈A.erase w,G.Adj c d→ d∈P)
    (hB : Ibo0 G (insert w P) B) : Ibo0 G A B:=by
  classical
  have hsub : insert w P⊆A:=insert_subset_iff.mpr
    ⟨hw,hP.trans (erase_subset _ _)⟩
  refine ⟨hB.subset.trans hsub,hB.card,hB.linked,hB.erase_linked,?_⟩
  intro v hv hvB
  let f : V→ V:=fun a=>if a∈P then a else w
  have hfix (a : V) (ha : a∈insert w P) : f a=a:=by
    rcases mem_insert.mp ha with rfl|ha
    · simp [f]
    · simp [f,ha]
  by_cases hgate : w∈B∧v∉P
  · refine ⟨w,hgate.1,fun a ha r=>?_⟩
    have haP:=(mem_insert.mp (hB.subset ha)).resolve_left (ne_of_mem_erase r.right_mem)
    exact qr1 hP hcl haP hgate.2 r.symm
  have hfB : f v∉B:=by
    by_cases hvP : v∈P
    · simpa [f,hvP] using hvB
    · simpa [f,hvP] using fun hwB=>hgate ⟨hwB,hvP⟩
  have hgoal (c : V) (hc : c∈B)
      (hs : ∀ a∈B,¬ Rc0 G ((insert w P).erase c) (f v) a) :
      ∀ a∈B,¬ Rc0 G (A.erase c) v a:=by
    intro a ha r
    by_cases hcw : c=w
    · subst w
      have haP:=(mem_insert.mp (hB.subset ha)).resolve_left (ne_of_mem_erase r.right_mem)
      obtain ⟨p,hp⟩:=r.symm
      have hstay:=qb9 (D:=fun d=>d∉A.erase c)
        (fun d hd e he=>or_iff_not_imp_right.mpr fun hn=>hcl d hd e (not_not.mp hn) he)
        p haP (fun d hd hn=>hn (hp d hd))
      have hvP:=hstay _ p.end_mem_support
      apply hs a ha
      simp only [f,if_pos hvP]
      exact Rc0.symm ⟨p,fun d hd=>mem_erase.mpr
        ⟨ne_of_mem_erase (hp d hd),mem_insert_of_mem (hstay d hd)⟩⟩
    · have hproj:=r.proj (H:=G) (t:=(insert w P).erase c) f
        (fun d hd e he hed=>by
          have hadj : ∀ i∈P,∀ j∈A,j∉P→ G.Adj i j→ j=w :=
            fun i hi j hj hjP hij=>by
              by_contra hjw
              exact hjP (hcl i hi j (mem_erase.mpr ⟨hjw,hj⟩) hij)
          by_cases hdP : d∈P <;> by_cases heP : e∈P
          · exact Or.inr (by simpa [f,hdP,heP] using hed)
          · simpa [f,hdP,heP,hadj d hdP e (mem_of_mem_erase he) heP hed] using
              (Or.inr hed : d=e∨G.Adj d e)
          · simpa [f,hdP,heP,hadj e heP d (mem_of_mem_erase hd) hdP hed.symm] using
              (Or.inr hed : d=e∨G.Adj d e)
          · exact Or.inl (by simp [f,hdP,heP]))
        (fun d hd=>by
          by_cases hdP : d∈P
          · change (if d∈P then d else w)∈(insert w P).erase c
            rw [if_pos hdP]
            exact mem_erase.mpr ⟨ne_of_mem_erase hd,mem_insert.mpr (Or.inr hdP)⟩
          · change (if d∈P then d else w)∈(insert w P).erase c
            rw [if_neg hdP]
            exact mem_erase.mpr ⟨Ne.symm hcw,mem_insert_self w P⟩)
      exact hs a ha (hfix a (hB.subset ha) ▸ hproj)
  have hfv : f v∈insert w P:=by by_cases h : v∈P <;> simp [f,h]
  obtain ⟨c,hc,hs⟩:=hB.separates (f v) hfv hfB
  exact ⟨c,hc,hgoal c hc hs⟩
private def qm3 (G : SimpleGraph V) (A M : Finset V) : Prop :=
  ∃ B,Ibo0 G A B∧∃ E : Finset V,E⊆B∧E.card≤ 2∧(B\E).Nonempty ∧
    ∀ v∈B,(v∈M∨Bb0 G A B v)→ v∈E
private def Side (G : SimpleGraph V) (A : Finset V) (w : V) (P : Finset V) : Prop :=
  P⊆A.erase w∧P.Nonempty∧Lk0 G P ∧
    ∀ c∈P,∀ d∈A.erase w,G.Adj c d→ d∈P
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qag6 {A : Finset V} {w v : V} (hv : v∈A.erase w) :
    ∃ P,v∈P∧Side G A w P:=by
  obtain ⟨P,hP,hvP,hcl,hreach⟩:=qg2 (G:=G) _ hv
  refine ⟨P,hvP,hP,⟨v,hvP⟩,fun a ha b hb=>?_,hcl⟩
  have hin (u : V) (hu : u∈P) : Rc0 G P v u:=by
    obtain ⟨p,hp⟩:=hreach u hu
    exact ⟨p,qb9 (D:=fun d=>d∉A.erase w)
      (fun c hc d h=>or_iff_not_imp_right.mpr fun hn=>hcl c hc d (not_not.mp hn) h)
      p hvP (fun d hd hn=>hn (hp d hd))⟩
  exact (hin a ha).symm.trans (hin b hb)
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qo3 {A P Q : Finset V} {w : V}
    (hP : Side G A w P) (hQ : Side G A w Q) (h : P≠Q) : Disjoint P Q:=by
  refine disjoint_left.mpr fun a ha hqa=>h (Finset.Subset.antisymm ?_ ?_)
  · intro b hb
    by_contra hqb
    exact qr1 hQ.1 hQ.2.2.2 hqa hqb ((hP.2.2.1 a ha b hb).mono hP.1)
  · intro b hb
    by_contra hpb
    exact qr1 hP.1 hP.2.2.2 ha hpb ((hQ.2.2.1 a hqa b hb).mono hQ.1)
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qak4 {A M P : Finset V} {w : V} (hw : w∈A)
    (hP : Side G A w P) (h : qm3 G (insert w P) (insert w (M∩P))) :
    qm3 G A M:=by
  obtain ⟨B,hB,E,hEB,hc,hne,hE⟩:=h
  refine ⟨B,qah8 hw hP.1 hP.2.2.2 hB,E,hEB,hc,hne,fun v hv hm=>?_⟩
  apply hE v hv
  rcases mem_insert.mp (hB.subset hv) with rfl|hvP
  · exact Or.inl (mem_insert_self _ _)
  rcases hm with hm|⟨u,hu,huB,had⟩
  · exact Or.inl (mem_insert_of_mem (mem_inter.mpr ⟨hm,hvP⟩))
  · refine Or.inr ⟨u,?_,huB,had⟩
    by_cases huw : u=w
    · exact huw ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (hP.2.2.2 v hvP u (mem_erase.mpr ⟨huw,hu⟩) had)
private theorem qs3 {A P : Finset V} {w v : V} (hP : Side G A w P)
    (hw : w∈A) (hv : v∈P) :
    G.neighborFinset v∩A=G.neighborFinset v∩insert w P:=by
  ext a
  simp only [mem_neighbors_in,mem_insert]
  refine and_congr_right fun ha=>⟨fun haA=>?_,fun h=>h.elim (· ▸ hw) fun h =>
    mem_of_mem_erase (hP.1 h)⟩
  by_cases haw : a=w
  · exact Or.inl haw
  · exact Or.inr (hP.2.2.2 v hv a (mem_erase.mpr ⟨haw,haA⟩) ha)
private theorem qy5 (A M : Finset V) (hM : M⊆A) (hm : M.card≤ 2)
    (hc : 2≤ A.card) (hl : Lk0 G A) (hn : ¬ qm3 G A M) :
    M.card=2∧∀ v∈A,(G.neighborFinset v∩A).card=if v∈M then 1 else 2:=by
  classical
  induction A using strongInduction generalizing M with
  | H A ih =>
    by_cases hcut : ∃ w∈A,¬ Lk0 G (A.erase w)
    · obtain ⟨w,hw,hb⟩:=hcut
      obtain ⟨R,hR,⟨u,hu⟩,⟨v,hv,hvR⟩,hRcl⟩:=qg6 hb
      obtain ⟨P,huP,hP⟩:=qag6 (hR hu)
      obtain ⟨Q,hvQ,hQ⟩:=qag6 hv
      have hPQ : P≠Q:=by
        rintro rfl
        exact qr1 hR hRcl hu hvR ((hP.2.2.1 u huP v hvQ).mono hP.1)
      have hdis:=qo3 hP hQ hPQ
      have proper (D : Finset V) (hD : Side G A w D) (e : ∃ a∈A.erase w,a∉D) :
          insert w D ⊂ A:=by
        have hsub:=insert_subset_iff.mpr ⟨hw,hD.1.trans (erase_subset _ _)⟩
        obtain ⟨a,ha,haD⟩:=e
        exact (ssubset_iff_of_subset hsub).mpr ⟨a,mem_of_mem_erase ha,
          fun h=>(mem_insert.mp h).elim (ne_of_mem_erase ha) haD⟩
      have recSide (D : Finset V) (hD : Side G A w D) (hD' : insert w D ⊂ A)
          (hDc : (M∩D).card≤ 1) :
          (M∩D).card=1∧∀ a∈insert w D,
            (G.neighborFinset a∩insert w D).card=if a∈insert w (M∩D) then 1 else 2:=by
        have hcn : (insert w (M∩D)).card=(M∩D).card+1 :=
          card_insert_of_notMem fun hwD =>
            notMem_erase w _ (hD.1 (mem_inter.mp hwD).2)
        have hcard : (insert w D).card=D.card+1 :=
          card_insert_of_notMem fun hwD=>notMem_erase w _ (hD.1 hwD)
        have hp:=hD.2.1.card_pos
        obtain ⟨hc',hdegs⟩:=ih (insert w D) hD' (insert w (M∩D))
          (insert_subset_insert w inter_subset_right) (by omega) (by omega)
          (qaj9 hl hw hD.1 hD.2.1 hD.2.2.2 hD.2.2.1)
          (fun h=>hn (qak4 hw hD h))
        exact ⟨by omega,hdegs⟩
      have hP':=proper P hP ⟨v,hv,disjoint_right.mp hdis hvQ⟩
      have hQ':=proper Q hQ ⟨u,hR hu,disjoint_left.mp hdis huP⟩
      have hsum : (M∩P).card+(M∩Q).card≤ M.card:=by
        rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right
          inter_subset_right hdis)]
        exact card_le_card (union_subset inter_subset_left inter_subset_left)
      have hpc : (M∩P).card≤ 1:=by
        by_contra h
        have hh:=(recSide Q hQ hQ' (by omega)).1
        omega
      have hqc : (M∩Q).card≤ 1:=by
        by_contra h
        have hh:=(recSide P hP hP' (by omega)).1
        omega
      obtain ⟨hpm,hpd⟩:=recSide P hP hP' hpc
      obtain ⟨hqm,hqd⟩:=recSide Q hQ hQ' hqc
      have hmcover : (M∩P)∪(M∩Q)=M:=by
        apply eq_of_subset_of_card_le
          (union_subset inter_subset_left inter_subset_left)
        rw [card_union_of_disjoint (Disjoint.mono inter_subset_right
          inter_subset_right hdis)]
        omega
      have hcover : ∀ a∈A.erase w,a∈P∨a∈Q:=by
        intro a ha
        by_contra h
        obtain ⟨D,haD,hD⟩:=qag6 ha
        have hdp : D≠P:=fun e=>h (Or.inl (e ▸ haD))
        have hdq : D≠Q:=fun e=>h (Or.inr (e ▸ haD))
        have hdP:=qo3 hD hP hdp
        have hdQ:=qo3 hD hQ hdq
        have he : M∩D=∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro c hc
          obtain ⟨hcm,hcD⟩:=mem_inter.mp hc
          rcases mem_union.mp (hmcover.symm ▸ hcm) with hcp|hcq
          · exact disjoint_left.mp hdP hcD (mem_inter.mp hcp).2
          · exact disjoint_left.mp hdQ hcD (mem_inter.mp hcq).2
        have hd:=(recSide D hD (proper D hD ⟨u,hR hu,disjoint_right.mp hdP huP⟩)
          (by simp [he])).1
        simp [he] at hd
      have hwn : w∉M:=by
        rw [← hmcover]
        simp [show w∉P from fun h=>notMem_erase _ _ (hP.1 h),
          show w∉Q from fun h=>notMem_erase _ _ (hQ.1 h)]
      refine ⟨by omega,fun a ha=>?_⟩
      by_cases haw : a=w
      · subst a
        have hnp : G.neighborFinset w∩insert w P=G.neighborFinset w∩P:=by
          ext c
          simp only [mem_neighbors_in,mem_insert]
          exact and_congr_right fun hj=>or_iff_right hj.ne.symm
        have hnq : G.neighborFinset w∩insert w Q=G.neighborFinset w∩Q:=by
          ext c
          simp only [mem_neighbors_in,mem_insert]
          exact and_congr_right fun hj=>or_iff_right hj.ne.symm
        have hu : G.neighborFinset w∩A =
            (G.neighborFinset w∩P)∪(G.neighborFinset w∩Q):=by
          ext c
          simp only [mem_neighbors_in,mem_union]
          exact ⟨fun ⟨hj,hc⟩=>(hcover c (mem_erase.mpr ⟨hj.ne.symm,hc⟩)).imp
              (fun h=>⟨hj,h⟩) (fun h=>⟨hj,h⟩),
            fun h=>h.elim (fun ⟨hj,h⟩=>⟨hj,mem_of_mem_erase (hP.1 h)⟩)
              (fun ⟨hj,h⟩=>⟨hj,mem_of_mem_erase (hQ.1 h)⟩)⟩
        have h1:=hpd w (mem_insert_self _ _)
        have h2:=hqd w (mem_insert_self _ _)
        rw [hnp,if_pos (mem_insert_self _ _)] at h1
        rw [hnq,if_pos (mem_insert_self _ _)] at h2
        rw [hu,card_union_of_disjoint (Disjoint.mono inter_subset_right
          inter_subset_right hdis),h1,h2,if_neg hwn]
      · rcases hcover a (mem_erase.mpr ⟨haw,ha⟩) with hp|hq
        · rw [qs3 hP hw hp,hpd a (mem_insert_of_mem hp)]
          simp [haw,hp]
        · rw [qs3 hQ hw hq,hqd a (mem_insert_of_mem hq)]
          simp [haw,hq]
    · have hdel : ∀ w∈A,Lk0 G (A.erase w):=fun w hw=>not_not.mp fun h=>hcut ⟨w,hw,h⟩
      have he : A=M:=by
        apply Finset.Subset.antisymm ?_ hM
        by_contra h
        exact hn ⟨A,⟨subset_rfl,hc,hl,hdel,fun _ hv hv'=>(hv' hv).elim⟩,
          M,hM,hm,sdiff_nonempty.mpr h,fun v _ hv=>hv.elim id
            (fun ⟨u,hu,hu',_⟩=>(hu' hu).elim)⟩
      have h₂ : A.card=2:=by rw [he] at hc ⊢;omega
      refine ⟨he ▸ h₂,fun a ha=>?_⟩
      obtain ⟨v,hv,hva⟩:=exists_mem_notMem_of_card_lt_card
        (show ({a} : Finset V).card < A.card by simp [h₂])
      have hne : v≠a:=by simpa using hva
      have hset : A={a,v}:=(eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hv⟩)
        (by rw [h₂,card_pair (Ne.symm hne)])).symm
      have hAdj : G.Adj a v:=by
        obtain ⟨c,hc,hadj⟩:=qi4 (hl a ha v hv) (Ne.symm hne)
        have hcv : c=v:=(show c=a∨c=v by simpa [hset] using hc).resolve_left hadj.ne.symm
        exact hcv ▸ hadj
      have hN : G.neighborFinset a∩A={v}:=by
        ext c
        simp [hset,hAdj]
      simp [hN,← he,ha]
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qi8 {A B : Finset V} {u a : V}
    (hr : Rc0 G (A\B.erase a) u a) (hu : u≠a) : Bb0 G A B a:=by
  obtain ⟨d,hd,had⟩:=qi4 hr.symm (Ne.symm hu)
  exact ⟨d,(mem_sdiff.mp hd).1,fun h=>(mem_sdiff.mp hd).2
    (mem_erase.mpr ⟨had.ne.symm,h⟩),had⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem qa7 {A B : Finset V} {a : V} (hA : Lk0 G A)
    (hB : Ibo0 G A B) (ha : a∈B) : Bb0 G A B a↔Ici0 G A a:=by
  classical
  constructor
  · rintro ⟨v,hv,hvB,hav⟩
    obtain ⟨c,hc,hsep⟩:=hB.separates v hv hvB
    have hca : c=a:=by
      by_contra h
      exact hsep a ha (Rc0.adj (mem_erase.mpr ⟨fun e=>hvB (e.symm ▸ hc),hv⟩)
        (mem_erase.mpr ⟨Ne.symm h,hB.subset ha⟩) hav.symm)
    subst c
    refine ⟨hB.subset ha,fun hl=>?_⟩
    have hcard:=card_erase_add_one ha
    obtain ⟨d,hd⟩:=card_pos.mp (show 0 < (B.erase a).card by have:=hB.card;omega)
    exact hsep d (mem_of_mem_erase hd)
      (hl v (mem_erase.mpr ⟨hav.ne.symm,hv⟩) d
        (mem_erase.mpr ⟨ne_of_mem_erase hd,hB.subset (mem_of_mem_erase hd)⟩))
  · intro haCut
    by_contra hn
    have hl:=hB.erase_linked a ha
    have hsub : B.erase a⊆A.erase a:=erase_subset_erase _ hB.subset
    have hcard:=card_erase_add_one ha
    obtain ⟨d,hd⟩:=card_pos.mp (show 0 < (B.erase a).card by have:=hB.card;omega)
    apply haCut.2 (qa4 d fun v hv=>?_)
    by_cases hvB : v∈B
    · exact (hl d hd v (mem_erase.mpr ⟨ne_of_mem_erase hv,hvB⟩)).mono hsub
    · obtain ⟨c,hc,hvc⟩:=qi5
        (hA v (mem_of_mem_erase hv) d (hB.subset (mem_of_mem_erase hd)))
        (mem_of_mem_erase hd)
      have hca : c≠a:=fun e=>hn (e ▸ qi8 hvc (fun f=>hvB (f.symm ▸ hc)))
      refine ((hl d hd c (mem_erase.mpr ⟨hca,hc⟩)).mono hsub).trans (hvc.symm.mono ?_)
      exact fun u hu=>mem_erase.mpr ⟨fun e=>(mem_sdiff.mp hu).2
        (e.symm ▸ mem_erase.mpr ⟨Ne.symm hca,ha⟩),(mem_sdiff.mp hu).1⟩
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qag8 {A M : Finset V} (hA : Lk0 G A) (hy : y∈A)
    (hM : ∀ v∈A,(v=y∨z=some v)→ v∈M) (hm : qm3 G A M) :
    ∃ B b,Fb0 G A y z B b:=by
  classical
  obtain ⟨B,hB,E,hEB,hEc,hne,hmark⟩:=hm
  obtain ⟨u,hu⟩:=hne
  obtain ⟨b,hb,hr⟩:=qi5
    (hA y hy u (hB.subset (mem_sdiff.mp hu).1)) (mem_sdiff.mp hu).1
  have hbE : b∈E:=by
    by_cases hby : b=y
    · exact hmark b hb (Or.inl (hM b (hB.subset hb) (Or.inl hby)))
    · exact hmark b hb (Or.inr (qi8 hr (Ne.symm hby)))
  have hc:=card_erase_add_one hbE
  have hs : (E.erase b).card≤ 1:=by omega
  have hu' : u∈B.erase b:=mem_erase.mpr
    ⟨fun e=>(mem_sdiff.mp hu).2 (e.symm ▸ hbE),(mem_sdiff.mp hu).1⟩
  refine ⟨B,b,hB,hb,hr.symm,?_⟩
  have hcover (v : V) (hv : v∈B.erase b) (h : Ici0 G A v∨v=y∨z=some v) :
      v∈E.erase b:=mem_erase.mpr ⟨ne_of_mem_erase hv,
    hmark v (mem_of_mem_erase hv) (h.elim
      (fun h=>Or.inr ((qa7 hA hB (mem_of_mem_erase hv)).mpr h))
      (fun h=>Or.inl (hM v (hB.subset (mem_of_mem_erase hv)) h)))⟩
  by_cases h : (E.erase b).Nonempty
  · obtain ⟨v,hv⟩:=h
    refine ⟨some v,fun w hw hm=>congrArg some (card_le_one.mp hs v hv w (hcover w hw hm)),
      u,hu',fun e=>(mem_sdiff.mp hu).2 (Option.some.inj e ▸ mem_of_mem_erase hv)⟩
  · exact ⟨none,fun w hw hm=>(h ⟨w,hcover w hw hm⟩).elim,u,hu',by simp⟩
omit [Fintype V] in
private theorem qan3 (C : Finset V) (y : V) (z : Option V)
    [DecidablePred (fun v=>v=y∨z=some v)] :
    (C.filter (fun v=>v=y∨z=some v)).card≤ 2:=by
  cases z with
  | none =>
    refine (card_le_card (t:={y}) fun v hv=>?_).trans (by simp)
    simpa using (mem_filter.mp hv).2
  | some zv =>
    exact (card_le_card (t:={y,zv}) fun v hv=>by
      have h:=(mem_filter.mp hv).2
      simpa [Option.some.injEq,eq_comm (a:=zv)] using h).trans (by simpa using card_insert_le y ({zv} : Finset V))
private theorem qh3 {C : Finset V} {v b : V}
    (hc : (G.neighborFinset v∩C).card=1) (hb : b∈C) (h : G.Adj v b) :
    G.neighborFinset v∩C={b} :=
  (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_neighbors_in.mpr ⟨h,hb⟩))
    (by rw [hc,card_singleton])).symm
end Fb
open Fa Fb
variable (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z)
include ih hHyp hq4 hfail W in
theorem qb1 : ∃ B b,Fb0 G W.C y z B b:=by
  classical
  let M:=W.C.filter (fun v=>v=y∨z=some v)
  have hy:=qc2 W
  have hl:=linked W
  by_cases hm : qm3 G W.C M
  · exact qag8 hl hy (fun v hv h=>mem_filter.mpr ⟨hv,h⟩) hm
  have hlow:=qn3 ih hHyp hq4 hfail W
  have hh:=hlow.trans (card_filter_le W.C _)
  obtain ⟨hcM,hdeg⟩:=qy5 W.C M (filter_subset _ _)
    (qan3 W.C y z) hh hl hm
  obtain ⟨zv,hz,hzC,hzy⟩ : ∃ zv,z=some zv∧zv∈W.C∧zv≠y:=by
    have hyM : y∈M:=mem_filter.mpr ⟨hy,Or.inl rfl⟩
    obtain ⟨v,hv,hvy⟩:=exists_mem_notMem_of_card_lt_card
      (show ({y} : Finset V).card < M.card by simp [hcM])
    have hne : v≠y:=by simpa using hvy
    exact ⟨v,(mem_filter.mp hv).2.resolve_left hne,(mem_filter.mp hv).1,hne⟩
  have hzM : zv∈M:=mem_filter.mpr ⟨hzC,Or.inr hz⟩
  obtain ⟨b,hbC,hzb⟩:=qi4 (hl zv hzC y hy) hzy
  have hby : b≠y:=by
    intro e
    exact qd5 ih hHyp hq4 hfail zv hz
      (fun f=>qa1 W hzC (f.symm ▸ W.core.x_mem_verts)) hzy (e ▸ hzb.symm)
  have hbz : b≠zv:=hzb.ne.symm
  have hbM : b∉M:=fun h=>(mem_filter.mp h).2.elim hby
    (fun e=>hbz (Option.some.inj (e.symm.trans hz)))
  have hz1 : (G.neighborFinset zv∩W.C).card=1:=by simpa [hzM] using hdeg zv hzC
  have hb2 : (G.neighborFinset b∩W.C).card=2:=by simpa [hbM] using hdeg b hbC
  obtain ⟨c,hc,hcz,hpair,-,hc3⟩ :=
    (qh2 ih hHyp hq4 hfail W hz hzC hzy hbC hby
      (qh3 hz1 hbC hzb) hb2).2.2.2.2.2
  have hcy : c=y:=by
    by_contra h
    have hd:=hc3 h
    have he:=hdeg c hc
    split at he <;> omega
  subst c
  have hbyAdj : G.Adj b y:=mem_neighbors_in.mp
    (hpair.symm ▸ mem_insert_of_mem (mem_singleton_self y)) |>.1
  have hyM : y∈M:=mem_filter.mpr ⟨hy,Or.inl rfl⟩
  have hy1 : (G.neighborFinset y∩W.C).card=1:=by simpa [hyM] using hdeg y hy
  have hyN:=qh3 hy1 hbC hbyAdj.symm
  have hzN:=qh3 hz1 hbC hzb
  exfalso
  apply qg0 ih hHyp hq4 hfail W
  refine ⟨b,zv,hz,Finset.Subset.antisymm ?_ (insert_subset_iff.mpr
    ⟨hy,insert_subset_iff.mpr ⟨hbC,singleton_subset_iff.mpr hzC⟩⟩)⟩
  intro a ha
  obtain ⟨p,hp⟩:=hl y hy a ha
  exact qb9 (C:={y,b,zv}) (D:=fun d=>d∉W.C)
    (fun v hv u had=>by
      apply or_iff_not_imp_right.mpr
      intro hu
      have huN:=mem_neighbors_in.mpr ⟨had,not_not.mp hu⟩
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · rw [hyN] at huN
        exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp huN)))
      · rw [hpair] at huN
        rcases mem_insert.mp huN with rfl|h
        · simp
        · rw [mem_singleton] at h
          exact h ▸ mem_insert_self _ _
      · rw [hzN] at huN
        exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp huN))))
    p (by simp) (fun d hd hn=>hn (hp d hd)) a p.end_mem_support
namespace Fb
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem qad8 {A D E : Finset V} {u v w : V} {m n : ℕ}
    (p : Pi0 G A u v m) (r : Pi0 G D v w n) (hAD : ∀ a∈A,a∈D→ a=v)
    (hA : A⊆E) (hD : D⊆E) :
    Pi0 G E u w (m+n):=by
  obtain ⟨P,hP,hPl,hPs⟩:=p
  obtain ⟨R,hR,hRl,hRs⟩:=r
  have h:=qa3 hP hR fun a ha hb=>hAD a (hPs a ha) (hRs a hb)
  refine ⟨P.append R,h.1,by rw [h.2.1,hPl,hRl],fun a ha=>?_⟩
  exact ((Walk.mem_support_append_iff _ _).mp ha).elim (fun ha=>hA (hPs a ha))
    fun ha=>hD (hRs a ha)
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qp1 {A B : Finset V} {b u : V} (hB : Fb0 G A y z B b)
    (hu : u∈B) (hr : Rc0 G (A.erase b) y u) : False:=by
  have hyb:=ne_of_mem_erase hr.left_mem
  have hyB : y∉B:=fun hy =>
    (mem_sdiff.mp hB.exit_reach.right_mem).2 (mem_erase.mpr ⟨hyb,hy⟩)
  obtain ⟨c,hc,hsep⟩:=hB.block.separates y (mem_of_mem_erase hr.left_mem) hyB
  by_cases hcb : c=b
  · exact hsep u hu (hcb.symm ▸ hr)
  · apply hsep b hB.exit_mem
    exact hB.exit_reach.symm.mono fun a ha=>mem_erase.mpr
      ⟨fun e=>(mem_sdiff.mp ha).2 (e.symm ▸ mem_erase.mpr ⟨hcb,hc⟩),
        (mem_sdiff.mp ha).1⟩
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qr2 {C B : Finset V} {b v : V} {e : Option V}
    (he : ∀ u∈B.erase b,(Ici0 G C u∨u=y∨z=some u)→ e=some u)
    (hv : v∈B) (hvb : v≠b) (hve : e≠some v) :
    ¬ Ici0 G C v∧v≠y∧z≠some v:=by
  have hh:=fun h=>hve (he v (mem_erase.mpr ⟨hvb,hv⟩) h)
  exact ⟨fun h=>hh (Or.inl h),fun h=>hh (Or.inr (Or.inl h)),fun h=>hh (Or.inr (Or.inr h))⟩
private theorem qah1 {t : V} (ht : W.isFlat=some t) :
    Ici0 G W.C t:=by
  have hmode : Ifo0 W.base W.core t∧Ft0 z W.base t:=by
    simpa only [ht] using W.h_mode
  obtain ⟨hf,htr⟩:=hmode
  have hyt : G.Adj y t:=by rw [← mem_neighborFinset,htr.2.2.2.2.1];exact hf.2.1
  have hmem:=mem_compIn.mpr (Rc0.adj
    (mem_sdiff.mpr ⟨mem_univ y,W.core.y_notMem_verts⟩)
    (mem_sdiff.mpr ⟨mem_univ t,hf.t₀_notMem⟩) hyt)
  rw [← W.hC_eq] at hmem
  refine ⟨hmem,fun hl=>?_⟩
  obtain ⟨u,hu,huy,hut⟩ : ∃ u∈W.C,u≠y∧u≠t:=by
    have h:=W.h_flat_large t ht
    obtain ⟨u,hu,hut⟩:=exists_mem_notMem_of_card_lt_card
      (show ({t} : Finset V).card < (W.C.filter (fun v=>v≠y∧z≠some v)).card by
        simp only [card_singleton];omega)
    exact ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2.1,by simpa using hut⟩
  obtain ⟨a,ha,hya⟩:=qi4 (hl y (mem_erase.mpr ⟨hyt.ne,qc2 W⟩)
    u (mem_erase.mpr ⟨hut,hu⟩)) (Ne.symm huy)
  have haT : a∈W.base.T:=by rwa [← htr.2.2.2.2.1,mem_neighborFinset]
  have haT' : a∈W.core.T:=by
    rw [hf.2.2.2.1]
    exact mem_erase.mpr ⟨ne_of_mem_erase ha,haT⟩
  exact qa1 W (mem_of_mem_erase ha) (W.core.T_subset_verts haT')
private theorem qv8 {B : Finset V} {b v : V}
    (hB : Fb0 G W.C y z B b) (hv : v∈B) (hc : ¬ Ici0 G W.C v) :
    G.neighborFinset v∩W.C=G.neighborFinset v∩B:=by
  ext w
  simp only [mem_neighbors_in]
  refine and_congr_right fun hw=>⟨fun hwC=>?_,fun h=>hB.block.subset h⟩
  by_contra hwB
  exact hc ((qa7 (linked W) hB.block hv).mp ⟨w,hwC,hwB,hw⟩)
private theorem qx4 {B : Finset V} (hB : B⊆W.C) :
    B.card+1 < Fintype.card V:=by
  obtain ⟨t,ht⟩:=card_pos.mp (show 0 < W.core.T.card by have:=W.core.two_le_T;omega)
  have hx : x∉B:=fun hx=>qa1 W (hB hx) W.core.x_mem_verts
  have ht' : t∉insert x B:=fun h=>(mem_insert.mp h).elim
    (fun e=>W.core.x_notMem_T (e ▸ ht)) (fun h=>qa1 W (hB h) (W.core.T_subset_verts ht))
  simpa [card_insert_of_notMem hx] using Cb.card_lt_of_notMem ht'
private theorem qae4 {B : Finset V} (v : (B : Set V)) :
    (G.induce (B : Set V)).degree v=(G.neighborFinset v.1∩B).card:=by
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun w _=>w.1) (fun w hw=>?_) (fun _ _ _ _ h=>Subtype.ext h) ?_
  · exact mem_neighbors_in.mpr ⟨((G.induce (B : Set V)).mem_neighborFinset v w).mp hw,w.2⟩
  · intro w hw
    obtain ⟨had,hwB⟩:=mem_neighbors_in.mp hw
    exact ⟨⟨w,hwB⟩,((G.induce (B : Set V)).mem_neighborFinset v _).mpr had,rfl⟩
end Fb
include ih W in
theorem qd6 {B K : Finset V} {b : V} (hB : Fb0 G W.C y z B b)
    (e : Option V) {n : ℕ} (hn : 1≤ n) (hn4 : n≤ n) (hK : Disjoint K B)
    (hattach : ∃ u∈B.erase b,∃ k∈K,G.Adj u k)
    (hwit : ∃ u∈B.erase b,e≠some u)
    (hdeg : ∀ v∈B.erase b,e≠some v→ n+1≤ (G.neighborFinset v∩B).card +
      if (G.neighborFinset v∩K).Nonempty then 1 else 0) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
      ∀ i : Fin n,∃ k∈K,Pi0 G (insert k B) k b (a+i.val*d):=by
  classical
  let I:=G.induce (B : Set V)
  let Z : Finset (B : Set V):=univ.filter fun v=>(G.neighborFinset v.1∩K).Nonempty
  have hZ : ∀ v : (B : Set V),v∈Z↔∃ k∈K,G.Adj v.1 k:=by
    intro v
    simp only [Z,mem_filter_univ,Finset.Nonempty,mem_neighbors_in]
    exact ⟨fun ⟨k,hk,ha⟩=>⟨k,ha,hk⟩,fun ⟨k,hk,ha⟩=>⟨k,ha,hk⟩⟩
  let J:=av0 I Z
  let r : (B : Set V):=⟨b,hB.exit_mem⟩
  have hroot : Rt0 J none (some r) :=
    Cb.rooted_adjoin Z hB.exit_mem hB.block.card hB.block.linked fun w hw v hv=>by
      by_cases hwb : w=b
      · subst w
        obtain ⟨u,hu,k,hk,ha⟩:=hattach
        exact ⟨u,hu,Or.inr ⟨mem_of_mem_erase hu,(hZ _).mpr ⟨k,hk,ha⟩⟩,
          hB.block.erase_linked b hw u hu v hv⟩
      · have hb:=mem_erase.mpr ⟨Ne.symm hwb,hB.exit_mem⟩
        exact ⟨b,hb,Or.inl rfl,hB.block.erase_linked w hw b hb v hv⟩
  let π (v : V) : Option (B : Set V):=if hv : v∈B then some ⟨v,hv⟩ else none
  have hπi (v : (B : Set V)) : π v.1=some v:=dif_pos v.2
  have hπo (v : V) (hv : v∈K) : π v=none:=dif_neg (disjoint_left.mp hK hv)
  have hedge : J.edgeFinset.card≤ G.edgeFinset.card :=
    Cb.card_edge_le_of_proj π (fun a c hac=>by
      cases a <;> cases c
      · exact (adjoin_not_adj_none hac).elim
      · rename_i v
        obtain ⟨k,hk,h⟩:=(hZ v).mp hac
        exact ⟨k,v.1,h.symm,hπo k hk,hπi v⟩
      · rename_i v
        obtain ⟨k,hk,h⟩:=(hZ v).mp hac
        exact ⟨v.1,k,h,hπi v,hπo k hk⟩
      · rename_i u v
        exact ⟨u.1,v.1,hac,hπi u,hπi v⟩)
  have hm:=qx4 W hB.block.subset
  have hcard : Fintype.card (Option (B : Set V))=B.card+1:=by simp
  obtain ⟨e',he'⟩:=Cb.exists_pull (W:=(B : Set V)) Subtype.val_injective e
  have hh : Ch0 J none (some r) (e'.map some) n:=by
    refine ⟨hn,hroot,?_,?_⟩
    · obtain ⟨v,hv,he⟩:=hwit
      exact ⟨some ⟨v,mem_of_mem_erase hv⟩,by simp,by simpa [r] using ne_of_mem_erase hv,
        fun h=>he ((he' _).mp (Cb.map_some_iff.mp h))⟩
    · intro v hv hvr hve
      cases v with
      | none=>exact (hv rfl).elim
      | some v =>
        have hvb : v.1≠b:=fun h=>hvr (congrArg some (Subtype.ext h))
        have he : e≠some v.1:=fun h=>hve (Cb.map_some_iff.mpr ((he' _).mpr h))
        rw [show J.degree (some v)=I.degree v+if v∈Z then 1 else 0 from qi2 Z v,
          qae4]
        have hZ' : v∈Z↔(G.neighborFinset v.1∩K).Nonempty:=by
          simp only [Z,mem_filter_univ]
        rw [ite_congr (propext hZ') (fun _=>rfl) (fun _=>rfl)]
        exact hdeg v.1 (mem_erase.mpr ⟨hvb,v.2⟩) he
  obtain ⟨a,d,ha,hd,hp⟩:=ih _ J none (some r) (e'.map some) n trivial (by rw [hcard];omega) hh
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp',hpl⟩:=hp i
  obtain ⟨v,hv,m,hmp,hml,-⟩:=qf4 hp'
  obtain ⟨k,hk,had⟩:=(hZ v).mp hv
  obtain ⟨P,hP,hPl,-,hPs⟩:=qd3 (G:=G) (B : Set V) hmp
  exact ⟨k,hk,((show Pi0 G B v.1 b m.length from ⟨P,hP,hPl,hPs⟩).cons had.symm
    (disjoint_left.mp hK hk)).len (hml.symm.trans hpl)⟩
namespace Fb
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qj3 {B K A : Finset V}
    {b : V} (hBA : B⊆A)
    (hKA : Disjoint K A) {n a d : ℕ}
    (hP : ∀ i : Fin n,∃ k∈K,Pi0 G (insert k B) k b (a+i.val*d))
    (r : ℕ) (hR : Pi0 G (A\B.erase b) b y r) :
    ∀ i : Fin n,∃ k∈K,Pi0 G (insert k A) k y (a+r+i.val*d):=by
  intro i
  obtain ⟨k,hk,hp⟩:=hP i
  refine ⟨k,hk,(qad8 hp hR ?_ (insert_subset_insert k hBA)
    (sdiff_subset.trans (subset_insert _ _))).len (by omega)⟩
  intro v hv hvR
  have hvB:=(mem_insert.mp hv).resolve_left
    (fun e=>disjoint_left.mp hKA hk (e ▸ (mem_sdiff.mp hvR).1))
  exact Classical.byContradiction fun h=>(mem_sdiff.mp hvR).2 (mem_erase.mpr ⟨h,hvB⟩)
private theorem qd8 :
    Disjoint W.core.verts W.C :=
  disjoint_left.mpr fun _ h h'=>qa1 W h' h
private theorem qag1 {v : V} (hv : v∈W.core.verts) :
    ∃ a,Pi0 G W.core.verts x v a:=by
  rcases Cc0.mem_verts.mp hv with rfl|hs|ht
  · exact ⟨0,Pi0.nil W.core.x_mem_verts⟩
  · have hp : 0 < W.core.ell:=by
      cases hk : W.core.kind
      · rw [(W.core.shape1 hk).1] at hs
        exact (notMem_empty _ hs).elim
      · rw [W.core.ell_t2 hk];have:=W.core.two_le_T;omega
      · rw [W.core.ell_t3 hk];exact card_pos.mpr ⟨v,hs⟩
    obtain ⟨a,d,-,-,hP⟩:=qaf1 W.core
    exact ⟨_,hP v hs ⟨0,hp⟩⟩
  · obtain ⟨a,d,-,-,hP⟩:=qaf0 W.core
    exact ⟨_,hP v ht ⟨0,by omega⟩⟩
private theorem qm9 {B : Finset V} {b v : V}
    (hB : Fb0 G W.C y z B b) (hv : v∈B) (hc : ¬ Ici0 G W.C v) :
    G.degree v=(G.neighborFinset v∩B).card+(G.neighborFinset v∩W.core.verts).card:=by
  rw [qj4 W (hB.block.subset hv),qv8 W hB hv hc]
private theorem qs8 {B K : Finset V} (hB : B⊆W.C)
    (hK : K⊆W.core.verts) : Disjoint K B :=
  Disjoint.mono hK hB (qd8 W)
include ih hHyp hq4 hfail W in
private theorem no_T {B : Finset V} {b : V} (hB : Fb0 G W.C y z B b) :
    ∀ u∈B.erase b,∀ t∈W.core.T,¬ G.Adj u t:=by
  classical
  intro u hu t ht h
  obtain ⟨e,he,hwit⟩:=hB.exception
  have hell:=W.h_ell_le_tight hfail
    (Or.inr ⟨u,hB.block.subset (mem_of_mem_erase hu),t,ht,h⟩)
  have hk : Disjoint W.core.T W.C:=Disjoint.mono W.core.T_subset_verts subset_rfl (qd8 W)
  have hq:=hHyp.1
  obtain ⟨a,d,ha,hd,hP⟩:=qd6 ih W hB e
    (n:=q - W.core.ell) (by omega) (by omega) (Disjoint.mono_right hB.block.subset hk)
    ⟨u,hu,t,ht,h⟩ hwit (fun v hv hve=>by
      have hvB:=mem_of_mem_erase hv
      have hvC:=hB.block.subset hvB
      obtain ⟨hcut,hvy,hvz⟩:=qr2 he hvB (ne_of_mem_erase hv) hve
      have hflat : W.isFlat≠some v:=fun h=>hcut (qah1 W h)
      have hdg:=hHyp.2.2.2 v (fun e=>qa1 W hvC (e.symm ▸ W.core.x_mem_verts)) hvy hvz
      have hsplit:=qm9 W hB hvB hcut
      obtain ⟨hlim,hh⟩:=W.h_ext_deg v (qa1 W hvC) hvy hflat
      split
      · omega
      · rename_i hn
        have hlt : (G.neighborFinset v∩W.core.verts).card≠W.core.ell+1:=by
          intro heq
          obtain ⟨k,hk,hvk⟩:=hh heq
          exact hn ⟨k,mem_neighbors_in.mpr ⟨hvk,hk⟩⟩
        omega)
  obtain ⟨r,hR⟩:=qe5 hB.exit_reach
  have hh:=qag4 W (n:=q - W.core.ell) (b:=a+r) (by omega) (by omega) hd
    (qj3 hB.block.subset hk hP r hR)
  exact hfail ((show W.core.ell+1+(q - W.core.ell) - 1=q by omega) ▸ hh)
def qc5 (G : SimpleGraph V) (B K : Finset V) (b : V)
    [DecidablePred (fun k=>∃ u∈B.erase b,G.Adj u k)] : Finset V :=
  K.filter fun k=>∃ u∈B.erase b,G.Adj u k
private theorem qv6 {b : V} {P : Finset V}
    (hb : b∈W.C) (hP : Side G W.C b P) :
    ∃ k∈W.core.verts,∃ u∈P,G.Adj k u:=by
  obtain ⟨v,hv⟩:=hP.2.1
  have hx : x∉P:=fun h=>qa1 W (mem_of_mem_erase (hP.1 h)) W.core.x_mem_verts
  have hxb : x≠b:=fun e=>qa1 W hb (e ▸ W.core.x_mem_verts)
  obtain ⟨u,hu,hr⟩:=qi5 ((kConn_two_iff.mp W.hK).2 b x (by simpa using hxb)
    v (by simpa using ne_of_mem_erase (hP.1 hv))) hv
  obtain ⟨k,hk,had⟩:=qi4 hr.symm (fun e=>hx (e ▸ hu))
  have hkP : k∉P:=fun hkP=>(mem_sdiff.mp hk).2 (mem_erase.mpr ⟨had.ne.symm,hkP⟩)
  refine ⟨k,(qh9 W (mem_of_mem_erase (hP.1 hu)) had).resolve_left ?_,u,hu,had.symm⟩
  exact fun h=>hkP (hP.2.2.2 u hu k (mem_erase.mpr
    ⟨ne_of_mem_erase (mem_sdiff.mp hk).1,h⟩) had)
include ih hHyp hq4 hfail W in
private theorem qr8 {B : Finset V} {b : V} (hB : Fb0 G W.C y z B b)
    (h0 : ∀ u∈B.erase b,∀ k∈W.core.verts,¬ G.Adj u k) : False:=by
  classical
  obtain ⟨e,he,u,hu,hue⟩:=hB.exception
  have huB:=mem_of_mem_erase hu
  have huC : u∈W.C.erase b:=mem_erase.mpr ⟨ne_of_mem_erase hu,hB.block.subset huB⟩
  obtain ⟨P,huP,hP⟩:=qag6 huC
  have hyP : y∉P:=fun h=>qp1 hB huB ((hP.2.2.1 y h u huP).mono hP.1)
  have hbP : b∉P:=fun h=>notMem_erase _ _ (hP.1 h)
  have hcl : ∀ a∈P,∀ v∈W.C,G.Adj a v→ v∈P∨v=b:=fun a ha v hv had=>by
    by_cases h : v=b
    · exact Or.inr h
    · exact Or.inl (hP.2.2.2 a ha v (mem_erase.mpr ⟨h,hv⟩) had)
  obtain ⟨r,R,hR,hRl,hRs⟩:=qe5 hB.exit_reach
  have hRC : ∀ a∈R.support,a∈W.C:=fun a ha=>(mem_sdiff.mp (hRs a ha)).1
  have hRP:=qv1 hbP hyP hcl hR hRC
  obtain ⟨k,hk,v,hv,hkv⟩:=qv6 W (hB.block.subset hB.exit_mem) hP
  have hj : Rc0 G (insert k P) k u :=
    (Rc0.adj (mem_insert_self _ _) (mem_insert_of_mem hv) hkv).trans
      ((hP.2.2.1 v hv u huP).mono (subset_insert _ _))
  obtain ⟨c,hc,hkc⟩:=qi5 hj huB
  have hkB : k∉B:=fun h=>qa1 W (hB.block.subset h) hk
  have hck : c≠k:=fun h=>hkB (h ▸ hc)
  have hcP:=(mem_insert.mp (mem_sdiff.mp hkc.right_mem).1).resolve_left hck
  have hcb : c≠b:=fun h=>hbP (h ▸ hcP)
  have hce : e=some c:=by
    by_contra hn
    obtain ⟨hcut,-,-⟩:=qr2 he hc hcb hn
    obtain ⟨w,hw,hcw⟩:=qi4 hkc.symm hck
    have hwB : w∉B:=fun h=>(mem_sdiff.mp hw).2 (mem_erase.mpr ⟨hcw.ne.symm,h⟩)
    rcases mem_insert.mp (mem_sdiff.mp hw).1 with rfl|hwP
    · exact h0 c (mem_erase.mpr ⟨hcb,hc⟩) _ hk hcw
    · exact hcut ((qa7 (linked W) hB.block hc).mp
        ⟨w,mem_of_mem_erase (hP.1 hwP),hwB,hcw⟩)
  have huc : u≠c:=fun h=>hue (h.symm ▸ hce)
  have hcard : 2 < B.card:=by
    have hs : ({u,c,b} : Finset V)⊆B:=insert_subset_iff.mpr
      ⟨huB,insert_subset_iff.mpr ⟨hc,singleton_subset_iff.mpr hB.exit_mem⟩⟩
    have hh:=card_le_card hs
    rw [card_insert_of_notMem (by simpa using And.intro huc (ne_of_mem_erase hu)),
      card_pair hcb] at hh
    omega
  have hroot:=qb4 hcb hcard
    (fun w hw=>(hB.block.erase_linked w hw).mono_graph le_sup_left) hc hB.exit_mem
  obtain ⟨a,d,ha,hd,hPaths⟩:=Cb.induce_call (ih.toAt hq4) B hc hB.exit_mem none hHyp.1
    hroot (by have:=qx4 W hB.block.subset;omega)
    (fun w hw hwc hwb _=>by
      have hwe : e≠some w:=fun f=>hwc (Option.some.inj (f.symm.trans hce))
      obtain ⟨hcut,hwy,hwz⟩:=qr2 he hw hwb hwe
      have hwC:=hB.block.subset hw
      refine ⟨hHyp.2.2.2 w (fun e=>qa1 W hwC (e.symm ▸ W.core.x_mem_verts)) hwy hwz,
        fun v hv=>?_⟩
      rcases qh9 W hwC hv with hvC|hvC
      · by_contra h
        exact hcut ((qa7 (linked W) hB.block hw).mp ⟨v,hvC,h,hv⟩)
      · exact (h0 w (mem_erase.mpr ⟨hwb,hw⟩) v hvC hv).elim)
    ⟨u,huB,huc,ne_of_mem_erase hu,by simp⟩
  obtain ⟨j,hJ⟩:=qe5 hkc
  obtain ⟨i,hI⟩:=qag1 W hk
  have hQ : Pi0 G ((W.core.verts∪P)\B.erase c) x c (i+j) :=
    qad8 hI hJ (fun v hv h=>(mem_insert.mp (mem_sdiff.mp h).1).resolve_right
      (fun h=>qa1 W (mem_of_mem_erase (hP.1 h)) hv))
      (fun v hv=>mem_sdiff.mpr ⟨mem_union_left _ hv,
        fun h=>qa1 W (hB.block.subset (mem_of_mem_erase h)) hv⟩)
      (fun v hv=>mem_sdiff.mpr ⟨(mem_insert.mp (mem_sdiff.mp hv).1).elim
        (fun e=>mem_union_left _ (e.symm ▸ hk)) (mem_union_right _),
        (mem_sdiff.mp hv).2⟩)
  refine hfail ⟨i+j+a+r,d,by omega,hd,fun l=>?_⟩
  obtain ⟨p,hp,hpl,hps⟩:=hPaths l
  obtain ⟨Q,hQp,hQl,hQs⟩:=hQ
  have h1:=qa3 hQp hp fun v hv hv'=>by
    by_contra h
    exact (mem_sdiff.mp (hQs v hv)).2 (mem_erase.mpr ⟨h,hps v hv'⟩)
  have h2:=qa3 h1.1 hR fun v hv hv'=>by
    rcases (Walk.mem_support_append_iff _ _).mp hv with h|h
    · exact ((mem_union.mp (mem_sdiff.mp (hQs v h)).1).elim
        (qa1 W (hRC v hv')) (hRP v hv')).elim
    · by_contra hn
      exact (mem_sdiff.mp (hRs v hv')).2 (mem_erase.mpr ⟨hn,hps v h⟩)
  exact ⟨(Q.append p).append R,h2.1,by rw [h2.2.1,h1.2.1,hQl,hpl,hRl];omega⟩
private theorem qx6 {B : Finset V} {b : V}
    (hT : ∀ u∈B.erase b,∀ t∈W.core.T,¬ G.Adj u t) {u k : V}
    (hu : u∈B.erase b) (hk : k∈W.core.verts) (had : G.Adj u k) :
    k=x∨k∈W.core.S :=
  (Cc0.mem_verts.mp hk).elim Or.inl fun h=>Or.inr (h.resolve_right fun ht=>hT u hu k ht had)
include ih hHyp hq4 hfail W in
private theorem qr7 {B : Finset V} {b k : V} (hB : Fb0 G W.C y z B b)
    (hk : k∈W.core.verts) (ha : ∃ u∈B.erase b,G.Adj u k)
    (honly : ∀ u∈B.erase b,∀ w∈W.core.verts,G.Adj u w→ w=k) : False:=by
  classical
  obtain ⟨e,he,hwit⟩:=hB.exception
  have hsub : ({k} : Finset V)⊆W.core.verts:=singleton_subset_iff.mpr hk
  obtain ⟨a,d,ha',hd,hP⟩:=qd6 ih W hB e hHyp.1 le_rfl
    (qs8 W hB.block.subset hsub) (by simpa using ha) hwit (fun u hu hue=>by
      have huB:=mem_of_mem_erase hu
      have huC:=hB.block.subset huB
      obtain ⟨hcut,huy,huz⟩:=qr2 he huB (ne_of_mem_erase hu) hue
      have hdeg:=hHyp.2.2.2 u (fun e=>qa1 W huC (e.symm ▸ W.core.x_mem_verts)) huy huz
      have hsplit:=qm9 W hB huB hcut
      have hN : G.neighborFinset u∩W.core.verts⊆G.neighborFinset u∩{k}:=by
        intro v hv
        obtain ⟨had,hv⟩:=mem_neighbors_in.mp hv
        exact mem_neighbors_in.mpr ⟨had,mem_singleton.mpr (honly u hu v hv had)⟩
      split
      · have hcard:=(card_le_card hN).trans (card_le_card inter_subset_right)
        simp only [card_singleton] at hcard
        omega
      · rename_i h
        have hc:=card_le_card hN
        rw [not_nonempty_iff_eq_empty.mp h,card_empty] at hc
        omega)
  obtain ⟨r,hR⟩:=qe5 hB.exit_reach
  obtain ⟨i,hI⟩:=qag1 W hk
  have hp:=qj3 hB.block.subset (Disjoint.mono_left hsub (qd8 W)) hP r hR
  have hh:=qae9 (p:=1) (n:=q) (a:=i) (b:=a+r) (d:=1) (e:=d)
    le_rfl hHyp.1 (by omega) (Or.inl rfl) hd (fun j=>by
      obtain ⟨v,hv,h⟩:=hp j
      obtain rfl:=mem_singleton.mp hv
      exact ⟨v,h,fun l=>by simpa [show l.val=0 by omega] using hI⟩) (qd8 W)
  exact hfail ((show 1+q - 1=q by omega) ▸ hh)
end Fb
include ih hHyp hq4 hfail W in
theorem qa6 {B : Finset V} {b : V} (hB : Fb0 G W.C y z B b) :
    (∀ u∈B.erase b,∀ t∈W.core.T,¬ G.Adj u t) ∧
    (∀ u∈B.erase b,∀ k∈W.core.verts,G.Adj u k→ k=x∨k∈W.core.S) ∧
    2≤ (qc5 G B (insert x W.core.S) b).card:=by
  classical
  have hT:=no_T ih hHyp hq4 hfail W hB
  have hA:=fun u hu k hk had=>qx6 W hT (u:=u) (k:=k) hu hk had
  refine ⟨hT,hA,?_⟩
  let K:=qc5 G B (insert x W.core.S) b
  have hm {k : V} : k∈K↔(k=x∨k∈W.core.S)∧∃ u∈B.erase b,G.Adj u k:=by
    simp only [K,qc5,mem_filter,mem_insert]
  change 2≤ K.card
  by_contra hn
  have hc : K.card≤ 1:=by omega
  by_cases hne : K.Nonempty
  · obtain ⟨k,hk⟩:=hne
    obtain ⟨hk',ha⟩:=hm.mp hk
    have hkH : k∈W.core.verts:=hk'.elim (fun e=>e.symm ▸ W.core.x_mem_verts)
      (fun h=>W.core.S_subset_verts h)
    exact qr7 ih hHyp hq4 hfail W hB hkH ha (fun u hu v hv had =>
      card_le_one.mp hc v (hm.mpr ⟨hA u hu v hv had,u,hu,had⟩) k hk)
  · exact qr8 ih hHyp hq4 hfail W hB (fun u hu k hk had =>
      hne ⟨k,hm.mpr ⟨hA u hu k hk had,u,hu,had⟩⟩)
include ih hHyp hq4 hfail W in
theorem qu7 : W.core.kind≠.t1:=by
  classical
  intro hk
  obtain ⟨B,b,hB⟩:=qb1 ih hHyp hq4 hfail W
  have h:=(qa6 ih hHyp hq4 hfail W hB).2.2
  rw [(W.core.shape1 hk).1] at h
  have h':=card_filter_le (insert x (∅ : Finset V)) (fun k=>∃ u∈B.erase b,G.Adj u k)
  have hc : (insert x (∅ : Finset V)).card=1:=by simp
  unfold qc5 at h
  omega
namespace Fb
private theorem qao2 {B : Finset V} {b : V}
    (h : 2≤ (qc5 G B (insert x W.core.S) b).card) :
    ∃ u∈B.erase b,∃ s∈W.core.S,G.Adj u s:=by
  by_contra hn
  have hs : qc5 G B (insert x W.core.S) b⊆{x}:=by
    intro k hk
    obtain ⟨hk,u,hu,had⟩:=mem_filter.mp hk
    exact mem_singleton.mpr ((mem_insert.mp hk).resolve_right
      fun hs=>hn ⟨u,hu,k,hs,had⟩)
  have hc:=card_le_card hs
  simp only [card_singleton] at hc
  omega
private theorem qz6 {B : Finset V} {b v : V}
    (hB : Fb0 G W.C y z B b) (hv : v∈B.erase b) (hcut : ¬ Ici0 G W.C v)
    (hT : ∀ t∈W.core.T,¬ G.Adj v t) {loss : ℕ} (hpos : 1≤ loss)
    (hbound : (G.neighborFinset v∩W.core.verts).card≤ loss+1) :
    G.degree v≤ (G.neighborFinset v∩B).card +
      (if (G.neighborFinset v∩W.core.S).Nonempty then 1 else 0)+loss:=by
  rw [qm9 W hB (mem_of_mem_erase hv) hcut]
  split
  · omega
  · rename_i hS
    have hs : G.neighborFinset v∩W.core.verts⊆{x}:=by
      intro w hw
      obtain ⟨had,hw⟩:=mem_neighbors_in.mp hw
      rcases Cc0.mem_verts.mp hw with h|h|h
      · exact mem_singleton.mpr h
      · exact (hS ⟨w,mem_neighbors_in.mpr ⟨had,h⟩⟩).elim
      · exact (hT w h had).elim
    have hs':=card_le_card hs
    simp only [card_singleton] at hs'
    omega
private theorem qz8 : W.core.kind=W.base.kind:=by
  cases h : W.isFlat with
  | none =>
    have hh:=W.h_mode
    simp only [h] at hh
    rw [hh.1]
  | some v =>
    have hh : Ifo0 W.base W.core v∧Ft0 z W.base v:=by
      simpa only [h] using W.h_mode
    exact hh.1.2.2.1.trans hh.1.1.symm
end Fb
include ih hHyp hq4 hfail W in
theorem qu6 : W.core.kind≠.t2:=by
  classical
  intro hk
  have hk':=(qz8 W).symm.trans hk
  have htri : ∀ H : Cc0 G x y,2≤ H.kind.rank :=
    fun H=>(show 2≤ Ck0.t2.rank by decide).trans (W.hopt.1.rank_ge hk' H)
  obtain ⟨B,b,hB⟩:=qb1 ih hHyp hq4 hfail W
  obtain ⟨hT,hA,hAS⟩:=qa6 ih hHyp hq4 hfail W hB
  obtain ⟨e,he,hwit⟩:=hB.exception
  have hcl:=W.core.shape2 hk
  have hq:=qb6 ih hHyp hq4 hfail
  have hs : Disjoint W.core.S W.C:=Disjoint.mono_left W.core.S_subset_verts (qd8 W)
  obtain ⟨a,d,ha,hd,hP⟩:=qd6 ih W hB e (n:=q - 1) (by omega)
    (by omega) (Disjoint.mono_right hB.block.subset hs) (qao2 W hAS) hwit (fun v hv hve=>by
      have hvB:=mem_of_mem_erase hv
      have hvC:=hB.block.subset hvB
      obtain ⟨hc,hvy,hvz⟩:=qr2 he hvB (ne_of_mem_erase hv) hve
      have hdg:=hHyp.2.2.2 v (fun e=>qa1 W hvC (e.symm ▸ W.core.x_mem_verts)) hvy hvz
      have hbound : (G.neighborFinset v∩W.core.verts).card≤ 1+1:=by
        by_cases hx : G.Adj x v
        · have hsub : G.neighborFinset v∩W.core.verts⊆{x}:=by
            intro k h
            obtain ⟨had,h⟩:=mem_neighbors_in.mp h
            exact mem_singleton.mpr ((hA v hv k h had).resolve_right fun hk =>
              qg7 htri W.core.x_ne_y hx (hcl.2.2.1 k hk) had hvy
                (fun e=>W.core.y_notMem_S (e ▸ hk)))
          exact (card_le_card hsub).trans (by simp)
        · have hsub : G.neighborFinset v∩W.core.verts⊆W.core.S:=by
            intro k h
            obtain ⟨had,h⟩:=mem_neighbors_in.mp h
            exact (hA v hv k h had).resolve_left fun e=>hx (e ▸ had.symm)
          exact (card_le_card hsub).trans (by omega)
      have h:=qz6 W hB hv hc (hT v hv) le_rfl hbound
      omega)
  obtain ⟨r,hR⟩:=qe5 hB.exit_reach
  have hQ:=qj3 hB.block.subset hs hP r hR
  have h:=qae9 (A:=W.core.verts) (B:=W.C) (p:=2) (n:=q - 1) (a:=1)
    (b:=a+r) (d:=2) (e:=d) (by omega) (by omega) (by omega) (Or.inr rfl) hd
    (fun j=>by
      obtain ⟨s,hs,h⟩:=hQ j
      refine ⟨s,h,fun i=>qh8 W.core hk hs _ ?_⟩
      rcases qa8 i with rfl|rfl
      · exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_Icc.mpr ⟨by decide,?_⟩)
        have:=W.core.two_le_T
        rw [W.core.ell_t2 hk]
        change 3≤ W.core.T.card+2
        omega) (qd8 W)
  exact hfail ((show 2+(q - 1) - 1=q by omega) ▸ h)
namespace Fb
include ih hHyp hq4 hfail W in
private theorem qap8 {B : Finset V} {b : V} (hB : Fb0 G W.C y z B b)
    {loss : ℕ} (hpos : 1≤ loss) (hsmall : loss < q) (hell : W.core.ell≤ loss+1) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
      ∀ i : Fin (q - loss),∃ s∈W.core.S,Pi0 G (insert s B) s b (a+i.val*d):=by
  obtain ⟨hT,-,hAS⟩:=qa6 ih hHyp hq4 hfail W hB
  obtain ⟨e,he,hwit⟩:=hB.exception
  refine qd6 ih W hB e (by omega) (by omega)
    (qs8 W hB.block.subset W.core.S_subset_verts) (qao2 W hAS) hwit ?_
  intro v hv hve
  have hvB:=mem_of_mem_erase hv
  have hvC:=hB.block.subset hvB
  obtain ⟨hc,hvy,hvz⟩:=qr2 he hvB (ne_of_mem_erase hv) hve
  have hdg:=hHyp.2.2.2 v (fun e=>qa1 W hvC (e.symm ▸ W.core.x_mem_verts)) hvy hvz
  have hm : W.isFlat≠some v:=fun h=>hc (qah1 W h)
  obtain ⟨hle,hsat⟩:=W.h_ext_deg v (qa1 W hvC) hvy hm
  have hbound : (G.neighborFinset v∩W.core.verts).card≤ W.core.ell:=by
    by_contra hn
    obtain ⟨t,ht,hvt⟩:=hsat (by omega)
    exact hT v hv t ht hvt
  have hd:=qz6 W hB hv hc (hT v hv) hpos (hbound.trans hell)
  omega
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qak5 {C B : Finset V} {b v : V} (hB : Fb0 G C y z B b)
    (hv : v∉B) (hvy : v≠y) (hdel : Lk0 G (C.erase v)) :
    ∃ r,Pi0 G ((C.erase v)\B.erase b) b y r:=by
  have hy : y∈C:=(mem_sdiff.mp hB.exit_reach.right_mem).1
  obtain ⟨c,hc,hr⟩:=qi5
    (hdel y (mem_erase.mpr ⟨Ne.symm hvy,hy⟩) b
      (mem_erase.mpr ⟨fun e=>hv (e ▸ hB.exit_mem),hB.block.subset hB.exit_mem⟩)) hB.exit_mem
  have hcb : c=b:=by
    by_contra hn
    apply qp1 hB hc (hr.mono ?_)
    exact fun u hu=>mem_erase.mpr ⟨fun e=>(mem_sdiff.mp hu).2
      (e.symm ▸ mem_erase.mpr ⟨Ne.symm hn,hB.exit_mem⟩),
      mem_of_mem_erase (mem_sdiff.mp hu).1⟩
  subst c
  exact qe5 hr.symm
end Fb
include ih hHyp hq4 hfail W in
theorem qc6 : W.core.kind=.t3∧W.core.ell=1:=by
  classical
  have h1:=qu7 ih hHyp hq4 hfail W
  have h2:=qu6 ih hHyp hq4 hfail W
  have hk : W.core.kind=.t3:=by
    cases h : W.core.kind
    · exact (h1 h).elim
    · exact (h2 h).elim
    · rfl
  refine ⟨hk,?_⟩
  obtain ⟨B,b,hB⟩:=qb1 ih hHyp hq4 hfail W
  obtain ⟨u,hu,s,hs,hus⟩:=qao2 W
    (qa6 ih hHyp hq4 hfail W hB).2.2
  have hpos : 1≤ W.core.ell:=W.core.ell_t3 hk ▸ card_pos.mpr ⟨s,hs⟩
  have hmax:=W.h_ell_le hfail
  by_contra hne
  obtain ⟨a,d,ha,hd,hP⟩:=qap8 ih hHyp hq4 hfail W hB
    (loss:=W.core.ell - 1) (by omega) (by omega) (by omega)
  obtain ⟨r,hR⟩:=qe5 hB.exit_reach
  have hdis:=Disjoint.mono_left W.core.S_subset_verts (qd8 W)
  have h:=qal6 W (n:=q - (W.core.ell - 1)) (b:=a+r) (by omega) hpos hd
    (qj3 hB.block.subset hdis hP r hR)
  exact hfail ((show W.core.ell+(q - (W.core.ell - 1)) - 1=q by omega) ▸ h)
namespace Fb
include ih hHyp hq4 hfail W in
private theorem qq6 {v s : V} (hv : v∈W.C) (hvy : v≠y)
    (hcut : ¬ Ici0 G W.C v) (hS : W.core.S={s}) (ht : ∃ t∈W.core.T,G.Adj v t)
    (d : ℕ) (hd : d=1∨d=2)
    (hP : ∀ i : Fin 2,Pi0 G (insert v W.core.verts) x s (2+i.val*d)) : False:=by
  classical
  have hq:=qb6 ih hHyp hq4 hfail
  have hell:=(qc6 ih hHyp hq4 hfail W).2
  obtain ⟨B,b,hB⟩:=qb1 ih hHyp hq4 hfail W
  have hT:=(qa6 ih hHyp hq4 hfail W hB).1
  have hvB : v∉B:=by
    intro hvB
    by_cases hvb : v=b
    · subst v
      exact hcut ((qa7 (linked W) hB.block hB.exit_mem).mp
        (qi8 hB.exit_reach.symm (Ne.symm hvy)))
    · obtain ⟨t,ht,had⟩:=ht
      exact hT v (mem_erase.mpr ⟨hvb,hvB⟩) t ht had
  obtain ⟨r,hR⟩:=qak5 hB hvB hvy (by
    by_contra hn
    exact hcut ⟨hv,hn⟩)
  obtain ⟨a,e,ha,he,hQ⟩:=qap8 ih hHyp hq4 hfail W hB
    (loss:=1) le_rfl (by omega) (by omega)
  have hds : Disjoint (insert v W.core.verts) (W.C.erase v):=by
    refine disjoint_left.mpr fun u hu huc=>?_
    exact (mem_insert.mp hu).elim (ne_of_mem_erase huc)
      (qa1 W (mem_of_mem_erase huc))
  have hbsub : B⊆W.C.erase v:=fun u hu =>
    mem_erase.mpr ⟨fun e=>hvB (e ▸ hu),hB.block.subset hu⟩
  have hdp : Disjoint W.core.S (W.C.erase v):=Disjoint.mono
    W.core.S_subset_verts (erase_subset _ _) (qd8 W)
  have hL:=qj3 hbsub hdp hQ r hR
  have hh:=qae9 (p:=2) (n:=q - 1) (a:=2) (b:=a+r) (d:=d) (e:=e)
    (by omega) (by omega) (by omega) hd he
    (fun j=>by
      obtain ⟨w,hw,h⟩:=hL j
      have hw' : w=s:=mem_singleton.mp (hS ▸ hw)
      subst w
      exact ⟨s,h,hP⟩) hds
  exact hfail ((show 2+(q - 1) - 1=q by omega) ▸ hh)
end Fb
include ih hHyp hq4 hfail W in
theorem qn2 {v : V} (hv : v∈W.C) (hvy : v≠y) (_hvz : z≠some v)
    (hcut : ¬ Ici0 G W.C v) :
    (G.neighborFinset v∩W.core.T).card≤ 1 ∧
      ((∃ s∈W.core.S,G.Adj v s)→ ∀ t∈W.core.T,¬ G.Adj v t):=by
  classical
  obtain ⟨hk,hell⟩:=qc6 ih hHyp hq4 hfail W
  obtain ⟨s,hS⟩:=card_eq_one.mp ((W.core.ell_t3 hk).symm.trans hell)
  have hs : s∈W.core.S:=hS.symm ▸ mem_singleton_self s
  have hshape:=W.core.shape3 hk
  have hvH:=qa1 W hv
  have two (t : V) (ht : t∈W.core.T) : Pi0 G (insert v W.core.verts) x s 2:=by
    have h:=(Pi0.edge (hshape.2.2.1 t ht)).concat (hshape.2.2.2.2.2 s hs t ht).symm
      (by simp [show s≠x from fun e=>W.core.x_notMem_S (e ▸ hs),
        show s≠t from fun e=>disjoint_left.mp W.core.disj hs (e.symm ▸ ht)])
    apply h.mono
    simp [insert_subset_iff,W.core.x_mem_verts,W.core.T_subset_verts ht,
      W.core.S_subset_verts hs]
  constructor
  · by_contra hn
    obtain ⟨t,ht,u,hu,htu⟩:=one_lt_card.mp (show 1 < (G.neighborFinset v∩W.core.T).card by omega)
    obtain ⟨hvt,ht⟩:=mem_neighbors_in.mp ht
    obtain ⟨hvu,hu⟩:=mem_neighbors_in.mp hu
    have htH:=W.core.T_subset_verts ht
    have huH:=W.core.T_subset_verts hu
    have hvx : v≠x:=fun e=>hvH (e.symm ▸ W.core.x_mem_verts)
    have hvt' : v≠t:=hvt.ne
    have hvu' : v≠u:=hvu.ne
    have hutx : u≠x:=fun e=>W.core.x_notMem_T (e ▸ hu)
    have hst : s≠t:=fun e=>disjoint_left.mp W.core.disj hs (e.symm ▸ ht)
    have hsu : s≠u:=fun e=>disjoint_left.mp W.core.disj hs (e.symm ▸ hu)
    have hsx : s≠x:=fun e=>W.core.x_notMem_S (e ▸ hs)
    have hsv : s≠v:=fun e=>hvH (e ▸ W.core.S_subset_verts hs)
    apply qq6 ih hHyp hq4 hfail W hv hvy hcut hS ⟨t,ht,hvt⟩ 2 (Or.inr rfl)
    intro i
    rcases qa8 i with rfl|rfl
    · exact two t ht
    · have p:=(Pi0.edge (hshape.2.2.1 t ht)).concat hvt.symm (by simp [hvx,hvt'])
      have p':=p.concat hvu (by simp [Ne.symm hvu',hutx,Ne.symm htu])
      have p'':=p'.concat (hshape.2.2.2.2.2 s hs u hu).symm (by simp [hsu,hsv,hsx,hst])
      exact p''.mono (by simp [insert_subset_iff,htH,huH,W.core.x_mem_verts,
        W.core.S_subset_verts hs])
  · rintro ⟨u,hu,hvu⟩ t ht hvt
    have hus : u=s:=mem_singleton.mp (hS ▸ hu)
    subst u
    have hvx : v≠x:=fun e=>hvH (e.symm ▸ W.core.x_mem_verts)
    have hsx : s≠x:=fun e=>W.core.x_notMem_S (e ▸ hs)
    have hst : s≠t:=fun e=>disjoint_left.mp W.core.disj hs (e.symm ▸ ht)
    apply qq6 ih hHyp hq4 hfail W hv hvy hcut hS ⟨t,ht,hvt⟩ 1 (Or.inl rfl)
    intro i
    rcases qa8 i with rfl|rfl
    · exact two t ht
    · have p:=(Pi0.edge (hshape.2.2.1 t ht)).concat hvt.symm (by simp [hvx,hvt.ne])
      have p':=p.concat hvu (by simp [hvu.ne.symm,hsx,hst])
      exact p'.mono (by simp [insert_subset_iff,W.core.T_subset_verts ht,W.core.x_mem_verts,
        W.core.S_subset_verts hs])
include ih hHyp hq4 hfail W in
theorem qd7 :
    (∃ s,W.core.S={s}) ∧
    ∀ v∈W.C,v≠y→ z≠some v→ ¬ Ici0 G W.C v →
      (G.neighborFinset v∩W.core.verts).card≤ 1:=by
  classical
  obtain ⟨hk,hell⟩:=qc6 ih hHyp hq4 hfail W
  refine ⟨card_eq_one.mp ((W.core.ell_t3 hk).symm.trans hell),?_⟩
  intro v hv hvy hvz hc
  obtain ⟨hle,hsat⟩:=W.h_ext_deg v (qa1 W hv) hvy (fun h=>hc (qah1 W h))
  by_contra hn
  obtain ⟨t,ht,hvt⟩:=hsat (by omega)
  obtain ⟨hT,hST⟩:=qn2 ih hHyp hq4 hfail W hv hvy hvz hc
  have hk':=(qz8 W).symm.trans hk
  have htri : ∀ H : Cc0 G x y,2≤ H.kind.rank :=
    fun H=>(show 2≤ Ck0.t3.rank by decide).trans (W.hopt.1.rank_ge hk' H)
  have hx : ¬ G.Adj v x:=fun h =>
    qg7 htri W.core.x_ne_y h.symm ((W.core.shape3 hk).2.2.1 t ht) hvt hvy
      (fun e=>W.core.y_notMem_T (e ▸ ht))
  have hsub : G.neighborFinset v∩W.core.verts⊆G.neighborFinset v∩W.core.T:=by
    intro u hu
    obtain ⟨had,hu⟩:=mem_neighbors_in.mp hu
    rcases Cc0.mem_verts.mp hu with rfl|hu|hu
    · exact (hx had).elim
    · exact (hST ⟨u,hu,had⟩ t ht hvt).elim
    · exact mem_neighbors_in.mpr ⟨had,hu⟩
  exact hn ((card_le_card hsub).trans hT)
end DeanK5
end M12
section M13
namespace DeanK5
namespace Cf
open SimpleGraph Finset Cb Fa Fb
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y : V} {z : Option V} {q : ℕ}
section Graph
variable {A B P : Finset V} {a b c v w : V}
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem route (h : Rc0 G A a b) : ∃ n,Pi0 G A a b n:=by
  classical
  obtain ⟨p,hp⟩:=h
  exact ⟨_,p.bypass,p.bypass_isPath,rfl,fun t ht=>hp t (p.support_bypass_subset_support ht)⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem qi6 (h : Rc0 G A a b) (hne : a≠b) : ∃ c∈A,G.Adj a c:=by
  obtain ⟨p,hp⟩:=h
  cases p with
  | nil=>exact (hne rfl).elim
  | cons h p=>exact ⟨_,hp _ (by simp),h⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem stay (hcl : ∀ a∈P,∀ b∈A,G.Adj a b→ b∈P)
    (ha : a∈P) (h : Rc0 G A a b) : Rc0 G P a b:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨p,qb9 (D:=(·∉A))
    (fun u hu v had=>or_iff_not_imp_right.mpr fun hn=>hcl u hu v (not_not.mp hn) had)
    p ha (fun v hv hn=>hn (hp v hv))⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem qz0 {H : SimpleGraph V} {f : V→ V}
    (h : Rc0 G A a b) (hm : ∀ v∈A,f v∈B)
    (he : ∀ u∈A,∀ v∈A,G.Adj u v→ Rc0 H B (f u) (f v)) :
    Rc0 H B (f a) (f b):=by
  obtain ⟨p,hp⟩:=h
  induction p with
  | nil=>exact Rc0.refl (hm _ (hp _ (by simp)))
  | cons had p ih =>
    exact (he _ (hp _ (by simp)) _ (hp _ (by simp)) had).trans (ih fun v hv=>hp v (by simp [hv]))
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem qai7 {D : Finset V} {m n : ℕ} (h : Pi0 G A a b m)
    (h' : Pi0 G B b c n) (hi : ∀ v∈A,v∈B→ v=b)
    (hA : A⊆D) (hB : B⊆D) : Pi0 G D a c (m+n):=by
  obtain ⟨p,hp,hl,hs⟩:=h
  obtain ⟨r,hr,hl',hs'⟩:=h'
  have hj:=qa3 hp hr fun v hv hv'=>hi v (hs v hv) (hs' v hv')
  refine ⟨p.append r,hj.1,by rw [hj.2.1,hl,hl'],fun v hv=>?_⟩
  rw [Walk.support_append,List.mem_append] at hv
  exact hv.elim (fun hv=>hA (hs v hv)) (fun hv=>hB (hs' v (List.mem_of_mem_tail hv)))
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem qah2 {D : Finset V} {n k : ℕ} (h : qan7 G A a b n)
    (r : Pi0 G B b c k) (hi : ∀ v∈A,v∈B→ v=b)
    (hA : A⊆D) (hB : B⊆D) : qan7 G D a c n:=by
  classical
  obtain ⟨l,d,hl,hd,hP⟩:=h
  refine ⟨l+k,d,by omega,hd,fun i=>?_⟩
  exact (qai7 (show Pi0 G A a b (l+i.val*d) from hP i) r hi hA hB).len (by omega)
end Graph
section Blocks
variable {A B P : Finset V} {a b c v w : V}
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qv5 (hc : 2 < B.card) (a b : V) :
    ∃ v∈B,v≠a∧v≠b:=by
  classical
  obtain ⟨v,hv,h⟩:=exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < B.card from (card_insert_le _ _).trans_lt (by simpa using hc))
  exact ⟨v,hv,by simpa using h⟩
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qz9 (hA : Lk0 G A) (hBA : B⊆A) (hb : b∈B) (hc : 2≤ B.card)
    (he : ∀ w∈B,Lk0 G (B.erase w))
    (hcl : ∀ u∈B.erase b,∀ v∈A,G.Adj u v→ v∈B) : Ibo0 G A B:=by
  classical
  have hstay (u : V) (hu : u∈B.erase b) (v : V) (hv : v∈A.erase b) (h : Rc0 G (A.erase b) u v) :
      v∈B.erase b :=
    (stay (fun p hp t ht h=>mem_erase.mpr
      ⟨ne_of_mem_erase ht,hcl p hp t (mem_of_mem_erase ht) h⟩) hu h).right_mem
  refine ⟨hBA,hc,?_,he,fun v hv hvB=>⟨b,hb,fun u hu h=>?_⟩⟩
  · intro u hu v hv
    by_cases h : 2 < B.card
    · obtain ⟨w,hw,hwu,hwv⟩:=qv5 h u v
      exact (he w hw u (mem_erase.mpr ⟨hwu.symm,hu⟩)
        v (mem_erase.mpr ⟨hwv.symm,hv⟩)).mono (erase_subset _ _)
    · obtain ⟨t,ht,htb⟩:=exists_mem_ne (by omega : 1 < B.card) b
      have hBt : B={b,t}:=(eq_of_subset_of_card_le
        (insert_subset hb (singleton_subset_iff.mpr ht))
        (by rw [card_pair htb.symm];omega)).symm
      obtain ⟨r,hr,htr⟩:=qi6 (hA t (hBA ht) b (hBA hb)) htb
      have hrB:=hcl t (mem_erase.mpr ⟨htb,ht⟩) r hr htr
      have hrb : r=b:=((by simpa [hBt] using hrB : r=b∨r=t)).resolve_right htr.ne.symm
      have htb':=Rc0.adj ht hb (hrb ▸ htr)
      exact qa4 b (fun v hv=>by
        have hv' : v=b∨v=t:=by simpa [hBt] using hv
        rcases hv' with rfl|rfl
        · exact Rc0.refl hb
        · exact htb'.symm) u hu v hv
  · exact hvB (mem_of_mem_erase (hstay u
      (mem_erase.mpr ⟨ne_of_mem_erase h.right_mem,hu⟩) v h.left_mem h.symm))
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qz4 (hA : Lk0 G A) (hw : w∈A) (hP : P⊆A.erase w)
    (hne : P.Nonempty) (hcl : ∀ u∈P,∀ v∈A.erase w,G.Adj u v→ v∈P) :
    ∃ B b,Ibo0 G A B∧b∈B∧B⊆insert w P∧B.erase b⊆P ∧
      ∀ u∈B.erase b,∀ v∈A,G.Adj u v→ v∈B:=by
  classical
  let J : SimpleGraph V :=
    { Adj:=fun u v=>G.Adj u v∧u∈A∧v∈A
      symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.2,h.2.1⟩⟩
      loopless:=⟨fun _ h=>G.irrefl h.1⟩ }
  obtain ⟨B,b,hB,hBP,hbP⟩:=qc8 (G:=J) P w
    (fun h=>notMem_erase _ _ (hP h)) hne (fun u hu v hv=>by
      by_cases hvw : v=w
      · exact Or.inr hvw
      · exact Or.inl (hcl u hu v (mem_erase.mpr ⟨hvw,hv.2.2⟩) hv.1))
  have hbA : b∈A:=(mem_insert.mp hbP).elim (· ▸ hw)
    (fun h=>mem_of_mem_erase (hP h))
  have hBA : B⊆A:=fun v hv=>by
    by_cases h : v=b
    · exact h.symm ▸ hbA
    · exact mem_of_mem_erase (hP (hBP (mem_erase.mpr ⟨h,hv⟩)))
  have hC (u : V) (hu : u∈B.erase b) (v : V) (hv : v∈A) (had : G.Adj u v) : v∈B :=
    hB.2.2.1 u (mem_of_mem_erase hu) (ne_of_mem_erase hu) v
      ⟨had,hBA (mem_of_mem_erase hu),hv⟩
  have hBi : B⊆insert w P:=fun v hv=>by
    by_cases h : v=b
    · exact h.symm ▸ hbP
    · exact mem_insert_of_mem (hBP (mem_erase.mpr ⟨h,hv⟩))
  refine ⟨B,b,qz9 hA hBA hB.1 hB.2.1 (fun v hv=>?_) hC,hB.1,hBi,hBP,hC⟩
  rcases hB.2.2.2 with h₂|hK
  · intro u hu t ht
    have hcard:=card_erase_add_one hv
    have e:=card_le_one.mp (by omega : (B.erase v).card≤ 1) u hu t ht
    exact e ▸ Rc0.refl (G:=G) hu
  · intro u hu t ht
    have hmem (u : V) (hu : u∈B.erase v) :
        (⟨u,mem_of_mem_erase hu⟩ : (B : Set V)) ∈
          univ.erase (⟨v,hv⟩ : (B : Set V)):=by
      apply mem_erase.mpr
      exact ⟨fun h=>ne_of_mem_erase hu (congrArg Subtype.val h),mem_univ _⟩
    exact ((kConn_two_iff.mp hK).2 ⟨v,hv⟩ _ (hmem u hu) _ (hmem t ht)).map
      (⟨Subtype.val,fun h=>h.1⟩ : J.induce (B : Set V) →g G) (fun d hd =>
        mem_erase.mpr ⟨fun e=>ne_of_mem_erase hd (Subtype.ext e),d.2⟩)
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qad7 (hA : Lk0 G A) (hb : b∈A) (hv : v∈A)
    (hout : v∉B.erase b) (hcl : ∀ u∈B.erase b,∀ v∈A,G.Adj u v→ v∈B) :
    Rc0 G (A\B.erase b) b v:=by
  obtain ⟨n,p,hp,_,hps⟩:=route (hA b hb v hv)
  exact ⟨p,fun t ht=>mem_sdiff.mpr ⟨hps t ht,
    qv1 (notMem_erase _ _) hout (fun u hu v hv had=>by
      by_cases e : v=b
      · exact Or.inr e
      · exact Or.inl (mem_erase.mpr ⟨e,hcl u hu v hv had⟩)) hp hps t ht⟩⟩
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qag9 (hA : Lk0 G A) (hB : Ibo0 G A B)
    (hcl : ∀ u∈B.erase b,∀ v∈A,G.Adj u v→ v∈B) :
    ∀ u∈B.erase b,¬ Ici0 G A u:=by
  intro u hu hcut
  obtain ⟨v,hv,hvB,had⟩:=(qa7 hA hB (mem_of_mem_erase hu)).mpr hcut
  exact hvB (hcl u hu v hv had)
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qi0 (hb : b∈B) (hc : 2≤ B.card) : (B.erase b).Nonempty:=by
  have:=card_erase_add_one hb
  exact card_pos.mp (by omega)
end Blocks
section Chain
variable {A B : Finset V} {a b c u v w : V}
omit [Fintype V] [DecidableRel G.Adj] in
private def qx9 (G : SimpleGraph V) (A : Finset V) (a b : V) : Prop :=
  ∀ w∈A,¬ Lk0 G (A.erase w)→ ∀ v∈A.erase w,
    Rc0 G (A.erase w) v a∨Rc0 G (A.erase w) v b
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qx0 (h : qx9 G A a b) (hw : w∈A)
    (hc : ¬ Lk0 G (A.erase w)) : w≠a∧w≠b∧¬ Rc0 G (A.erase w) a b:=by
  have hno {r : V} (hr : ∀ v∈A.erase w,Rc0 G (A.erase w) v r) : False :=
    hc (qa4 r fun v hv=>(hr v hv).symm)
  refine ⟨fun e=>hno (r:=b) (fun v hv=>(h w hw hc v hv).resolve_left
    (fun r=>ne_of_mem_erase r.right_mem e.symm)),fun e=>hno (r:=a) (fun v hv =>
    (h w hw hc v hv).resolve_right (fun r=>ne_of_mem_erase r.right_mem e.symm)),?_⟩
  exact fun r=>hno (r:=a) fun v hv=>(h w hw hc v hv).elim id (fun h=>h.trans r.symm)
private structure Terminal (G : SimpleGraph V) (A : Finset V) (a b : V)
    (B : Finset V) (c : V) : Prop where
  block : Ibo0 G A B
  entry : c∈B
  root : b∈B.erase c
  upstream : a∉B.erase c
  closed : ∀ u∈B.erase c,∀ v∈A,G.Adj u v→ v∈B
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qal4 (hA : Lk0 G A) (ha : a∈A) (hb : b∈A) (hab : a≠b)
    (h : qx9 G A a b) : ∃ B c,Terminal G A a b B c:=by
  classical
  by_cases her : ∀ w∈A,Lk0 G (A.erase w)
  · have hcard:=one_lt_card.mpr ⟨a,ha,b,hb,hab⟩
    exact ⟨A,a,⟨qz9 hA subset_rfl ha (by omega) her
      (fun _ _ _ hv _=>hv),ha,mem_erase.mpr ⟨hab.symm,hb⟩,
      notMem_erase _ _,fun _ _ _ hv _=>hv⟩⟩
  push Not at her
  obtain ⟨w,hw,hc⟩:=her
  obtain ⟨hwa,hwb,hn⟩:=qx0 h hw hc
  obtain ⟨P,hPA,hbP,hcl,hr⟩:=qg2 (G:=G) (A.erase w)
    (mem_erase.mpr ⟨hwb.symm,hb⟩)
  obtain ⟨B,c,hB,hcB,hBP,hi,hC⟩:=qz4 hA hw hPA ⟨b,hbP⟩ hcl
  have haB : a∉B:=fun haB=>(mem_insert.mp (hBP haB)).elim hwa.symm
    (fun haP=>hn (hr a haP).symm)
  obtain ⟨u,hu⟩:=qi0 hcB hB.card
  have huA:=erase_subset_erase _ hB.subset hu
  have hcA:=hB.subset hcB
  have hclose : ∀ u∈B.erase c,∀ v∈A.erase c,G.Adj u v→ v∈B.erase c :=
    fun u hu v hv h=>mem_erase.mpr ⟨ne_of_mem_erase hv,
      hC u hu v (mem_of_mem_erase hv) h⟩
  have hcut : ¬ Lk0 G (A.erase c):=fun hl=>haB (mem_of_mem_erase
    (stay hclose hu (hl u huA a (mem_erase.mpr ⟨fun e=>haB (e.symm ▸ hcB),ha⟩))).right_mem)
  have hreach:=(h c hcA hcut u huA).resolve_left
    (fun r=>haB (mem_of_mem_erase (stay hclose hu r).right_mem))
  exact ⟨B,c,⟨hB,hcB,(stay hclose hu hreach).right_mem,fun h=>haB (mem_of_mem_erase h),hC⟩⟩
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qz3 (hby : b≠y) (hb : b∈A)
    (hleaf : ∀ v∈A,G.Adj y v→ v=b) (hw : w≠b)
    (h : Rc0 G (A.erase w) u v) :
    Rc0 G ((A.erase y).erase w) (if u=y then b else u) (if v=y then b else v):=by
  classical
  let f (v : V):=if v=y then b else v
  have hmem (v : V) (hv : v∈A.erase w) : f v∈(A.erase y).erase w:=by
    by_cases he : v=y
    · exact mem_erase.mpr ⟨by simpa [f,he] using hw.symm,
        by simpa [f,he] using mem_erase.mpr ⟨hby,hb⟩⟩
    · exact mem_erase.mpr ⟨by simpa [f,he] using ne_of_mem_erase hv,
        by simpa [f,he] using mem_erase.mpr ⟨he,mem_of_mem_erase hv⟩⟩
  refine qz0 (f:=f) h hmem ?_
  intro u hu v hv had
  by_cases huy : u=y
  · subst u
    have e:=hleaf v (mem_of_mem_erase hv) had
    exact (show f y=f v by simp [f,e]) ▸ Rc0.refl (G:=G) (hmem y hu)
  by_cases hvy : v=y
  · subst v
    have e:=hleaf u (mem_of_mem_erase hu) had.symm
    exact (show f y=f u by simp [f,e]) ▸ Rc0.refl (G:=G) (hmem y hv)
  exact Rc0.adj (hmem u hu) (hmem v hv) (by simpa [f,huy,hvy] using had)
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qk2 (hby : b≠y) (hb : b∈A)
    (hleaf : ∀ v∈A,G.Adj y v→ v=b) (hu : u≠y) (hv : v≠y)
    (h : Rc0 G (A.erase w) u v) : Rc0 G ((A.erase y).erase w) u v:=by
  classical
  by_cases he : w=b
  · subst w
    exact stay (A:=A.erase b) (P:=(A.erase y).erase b)
      (fun i hi j hj had=>mem_erase.mpr ⟨ne_of_mem_erase hj,mem_erase.mpr
        ⟨fun e=>ne_of_mem_erase hi (hleaf i (mem_of_mem_erase (mem_of_mem_erase hi)) (e ▸ had.symm)),
          mem_of_mem_erase hj⟩⟩)
      (mem_erase.mpr ⟨ne_of_mem_erase h.left_mem,
        mem_erase.mpr ⟨hu,mem_of_mem_erase h.left_mem⟩⟩) h
  · simpa [hu,hv] using qz3 hby hb hleaf he h
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qaj8 (hby : b≠y) (hb : b∈A)
    (hleaf : ∀ v∈A,G.Adj y v→ v=b) (h : qx9 G A a y) (hay : a≠y) :
    qx9 G (A.erase y) a b:=by
  classical
  intro w hw hc
  have hsub : (A.erase y).erase w⊆A.erase w:=erase_subset_erase _ (erase_subset _ _)
  have hc' : ¬ Lk0 G (A.erase w):=fun hl=>hc fun v hv u hu =>
    qk2 hby hb hleaf (ne_of_mem_erase (mem_of_mem_erase hv))
      (ne_of_mem_erase (mem_of_mem_erase hu)) (hl v (hsub hv) u (hsub hu))
  have hall:=h w (mem_of_mem_erase hw) hc'
  have hwb : w≠b:=by
    rintro rfl
    apply hc (qa4 a fun v hv=>?_)
    rcases hall v (hsub hv) with hr|hr
    · exact (qk2 hby hb hleaf (ne_of_mem_erase (mem_of_mem_erase hv)) hay hr).symm
    · obtain ⟨d,hd,had⟩:=qi6 hr.symm (ne_of_mem_erase (mem_of_mem_erase hv)).symm
      exact (ne_of_mem_erase hd (hleaf d (mem_of_mem_erase hd) had)).elim
  intro v hv
  rcases hall v (hsub hv) with hr|hr
  · exact Or.inl (qk2 hby hb hleaf (ne_of_mem_erase (mem_of_mem_erase hv)) hay hr)
  · exact Or.inr (by
      simpa [ne_of_mem_erase (mem_of_mem_erase hv)] using qz3 hby hb hleaf hwb hr)
omit [Fintype V] [DecidableRel G.Adj] in
private theorem qab9 (hby : b≠y) (hb : b∈B) (hB : Ibo0 G (A.erase y) B)
    (hleaf : ∀ v∈A,G.Adj y v→ v=b) : Ibo0 G A B:=by
  refine ⟨hB.subset.trans (erase_subset _ _),hB.card,hB.linked,hB.erase_linked,?_⟩
  have hbA:=mem_of_mem_erase (hB.subset hb)
  intro v hv hvB
  by_cases h : v=y
  · subst v
    refine ⟨b,hb,fun u hu r=>?_⟩
    obtain ⟨d,hd,had⟩:=qi6 r (ne_of_mem_erase (hB.subset hu)).symm
    exact ne_of_mem_erase hd (hleaf d (mem_of_mem_erase hd) had)
  · obtain ⟨w,hw,hs⟩:=hB.separates v (mem_erase.mpr ⟨h,hv⟩) hvB
    exact ⟨w,hw,fun u hu r=>hs u hu
      (qk2 hby hbA hleaf h (ne_of_mem_erase (hB.subset hu)) r)⟩
end Chain
section Counterexample
variable (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hH : Ch0 G x y z q) (hq : True) (hf : ¬ Adm0 G x y q)
    (W : Wc0 G x y z)
include W
private theorem qj1 {v : V} (hv : v∈W.C) : v≠x :=
  fun e=>qa1 W hv (e.symm ▸ W.core.x_mem_verts)
private theorem qaj5 (hk : W.core.kind=.t3) : W.base.kind=.t3:=by
  have h:=W.h_mode
  cases he : W.isFlat with
  | none=>rw [he] at h;exact h.1 ▸ hk
  | some t=>rw [he] at h;exact h.1.1
include ih hH hq hf in
private theorem qi1 {B : Finset V} {b s : V} (hs : W.core.S={s})
    (hB : Fb0 G W.C y z B b) :
    (∀ u∈B.erase b,∀ t∈W.core.T,¬ G.Adj u t) ∧
    (∃ u∈B.erase b,G.Adj u x)∧(∃ u∈B.erase b,G.Adj u s):=by
  classical
  obtain ⟨hT,-,hc⟩:=qa6 ih hH hq hf W hB
  let K:=qc5 G B (insert x W.core.S) b
  have hK : K=insert x W.core.S :=
    eq_of_subset_of_card_le (filter_subset _ _) (by
      rw [hs]
      exact (card_insert_le x {s}).trans (by simpa using hc))
  exact ⟨hT,(mem_filter.mp (hK.symm ▸ mem_insert_self x W.core.S : x∈K)).2,
    (mem_filter.mp (hK.symm ▸ mem_insert_of_mem
      (hs.symm ▸ mem_singleton_self s) : s∈K)).2⟩
include hH in
private theorem qk9 {v : V} (hv : v∈W.C) (hy : v≠y) (hz : z≠some v) :
    q+1≤ G.degree v :=
  hH.2.2.2 v (qj1 W hv) hy hz
include ih hH hq hf in
private theorem qam4 {s zv : V} (hs : W.core.S={s}) (hk : W.core.kind=.t3)
    (hz : z=some zv) (hzC : zv∈W.C) (hzy : zv≠y) :
    ∃ v∈W.C.erase y,∃ t∈W.core.T,G.Adj v t:=by
  classical
  by_contra hn
  let D:=W.C.erase y
  let A:=Dᶜ
  let H:=G ⊔ edge x y
  have hcore : W.core.verts⊆A:=fun v hv =>
    mem_compl.mpr fun h=>qa1 W (mem_of_mem_erase h) hv
  have hx:=hcore W.core.x_mem_verts
  have hy : y∈A:=mem_compl.mpr (notMem_erase _ _)
  have hsS : s∈W.core.S:=hs.symm ▸ mem_singleton_self s
  have hS:=hcore (W.core.S_subset_verts hsS)
  have hout : ∀ a∈D,∀ b,G.Adj a b→ b∉D→ b=x∨b=y∨b=s:=by
    intro a ha b hab hb
    rcases qh9 W (mem_of_mem_erase ha) hab with hbC|hbK
    · exact Or.inr (Or.inl (by simpa [D,hbC] using hb))
    · rw [Cc0.mem_verts,hs,mem_singleton] at hbK
      rcases hbK with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact (hn ⟨a,ha,b,h,hab⟩).elim
  obtain ⟨v,hv,t,ht,hvt⟩:=qp5 ih hH hq hf W (by simp [hs])
  have hyt : G.Adj y t:=by
    by_cases he : v=y
    · exact he ▸ hvt
    · exact (hn ⟨v,mem_erase.mpr ⟨he,hv⟩,t,ht,hvt⟩).elim
  have hT : W.core.T⊆A:=fun _ ht=>hcore (W.core.T_subset_verts ht)
  have htS : ∀ t∈W.core.T,t≠s:=fun t ht e =>
    disjoint_left.mp W.core.disj hsS (e ▸ ht)
  have htY : ∀ t∈W.core.T,t≠y:=fun _ ht e=>W.core.y_notMem_T (e ▸ ht)
  have htX : ∀ t∈W.core.T,t≠x:=fun _ ht e=>W.core.x_notMem_T (e ▸ ht)
  have hc : 2 < A.card:=by
    have h:=card_le_card (insert_subset hx hT)
    rw [card_insert_of_notMem W.core.x_notMem_T] at h
    have:=W.core.two_le_T
    omega
  have hlinked (w : V) (_ : w∈A) : Lk0 H (A.erase w):=by
    let r:=if x=w then y else x
    have hr : r∈A.erase w:=by
      by_cases e : x=w
      · simpa [r,e] using (mem_erase.mpr ⟨fun h=>W.core.x_ne_y (e.trans h.symm),hy⟩ : y∈A.erase w)
      · simp [r,e,hx]
    have hgate (b : V) (hb : b∈A.erase w) (he : b=x∨b=y∨b=s) :
        Rc0 H (A.erase w) r b:=by
      rcases he with rfl|rfl|rfl
      · have e:=ne_of_mem_erase hb
        simpa [r,e] using (Rc0.refl (G:=H) hb)
      · by_cases e : x=w
        · simpa [r,e] using (Rc0.refl (G:=H) hb)
        · exact Rc0.adj (by simpa [r,e] using hr) hb
            (by simp [H,r,e,edge_adj,W.core.x_ne_y])
      · by_cases e : x=w
        · have htt : t∈A.erase w:=mem_erase.mpr ⟨by simpa [← e] using htX t ht,hT ht⟩
          exact (Rc0.adj hr htt (by simpa [r,e,H] using (Or.inl hyt :
            G.Adj y t∨(edge x y).Adj y t))).trans
            (Rc0.adj htt hb (Or.inl ((W.core.shape3 hk).2.2.2.2.2 b hsS t ht).symm))
        · obtain ⟨u,hu,huw⟩:=exists_mem_ne
            (by have:=W.core.two_le_T;omega : 1 < W.core.T.card) w
          have hu':=mem_erase.mpr ⟨huw,hT hu⟩
          exact (Rc0.adj hr hu' (by simpa [r,e,H] using (Or.inl
            ((W.core.shape3 hk).2.2.1 u hu) : G.Adj x u∨(edge x y).Adj x u))).trans
            (Rc0.adj hu' hb (Or.inl ((W.core.shape3 hk).2.2.2.2.2 b hsS u hu).symm))
    let f (v : V):=if v∈D then r else v
    have hkeep (v : V) (hv : v∈univ.erase w) (h : v∉D) : v∈A.erase w :=
      mem_erase.mpr ⟨ne_of_mem_erase hv,mem_compl.mpr h⟩
    intro a ha b hb
    have hab:=(kConn_two_iff.mp W.hK).2 w a (by simp [ne_of_mem_erase ha])
      b (by simp [ne_of_mem_erase hb])
    have h:=qz0 (H:=H) (B:=A.erase w) (f:=f) hab
      (fun v hv=>by
        by_cases h : v∈D
        · simpa [f,h] using hr
        · simpa [f,h] using hkeep v hv h)
      (fun u hu v hv huv=>by
        by_cases h₁ : u∈D <;> by_cases h₂ : v∈D
        · simpa [f,h₁,h₂] using (Rc0.refl (G:=H) hr)
        · simpa [f,h₁,h₂] using hgate v (hkeep v hv h₂) (hout u h₁ v huv h₂)
        · simpa [f,h₁,h₂] using (hgate u (hkeep u hu h₁) (hout v h₂ u huv.symm h₁)).symm
        · simpa [f,h₁,h₂] using Rc0.adj (G:=H) (hkeep u hu h₁) (hkeep v hv h₂) (Or.inl huv))
    simpa [f,mem_compl.mp (mem_of_mem_erase ha),
      mem_compl.mp (mem_of_mem_erase hb)] using h
  have hzD : zv∈D:=mem_erase.mpr ⟨hzy,hzC⟩
  have hm:=card_lt_of_notMem (s:=A) (notMem_compl.mpr hzD)
  apply hf (qm2 (induce_call (ih.toAt hq) A hx hy (some s) hH.1
    (qb4 W.core.x_ne_y hc hlinked hx hy) (by omega) ?_
    ⟨t,hT ht,htX t ht,htY t ht,by simpa using (htS t ht).symm⟩))
  intro u hu hux huy hus
  have hus' : u≠s:=fun e=>hus (congrArg some e.symm)
  have huz : z≠some u:=fun e=>mem_compl.mp hu ((Option.some.inj (hz.symm.trans e)) ▸ hzD)
  refine ⟨hH.2.2.2 u hux huy huz,fun v huv=>mem_compl.mpr fun hv=>?_⟩
  rcases hout v hv u huv.symm (mem_compl.mp hu) with h|h|h
  exacts [hux h,huy h,hus' h]
omit W [Fintype V] [DecidableRel G.Adj] in
private theorem qag7 {A : Finset V} {r b : V} (hr : r∉A) (hb : b∈A)
    (hc : 2≤ A.card) (hl : Lk0 G A) (her : ∀ w∈A,Lk0 G (A.erase w))
    (ha : ∃ u∈A.erase b,G.Adj u r) :
    Rt0 (G.induce (↑(insert r A) : Set V))
      ⟨r,mem_insert_self _ _⟩ ⟨b,mem_insert_of_mem hb⟩:=by
  classical
  refine qb4 (s:=insert r A) (x:=r) (y:=b) (fun e=>hr (e.symm ▸ hb))
    (by rw [card_insert_of_notMem hr];omega) (fun w hw=>?_) _ _
  by_cases he : w=r
  · subst w
    simpa [erase_insert hr] using hl.mono_graph (H:=G ⊔ edge r b) le_sup_left
  have hwA:=(mem_insert.mp hw).resolve_left he
  have hD:=(her w hwA).mono_graph (H:=G ⊔ edge r b) le_sup_left
  rw [erase_insert_of_ne (Ne.symm he)]
  by_cases hwb : w=b
  · subst w
    obtain ⟨u,hu,had⟩:=ha
    exact qe6 hD hu (Or.inl had.symm)
  · exact qe6 hD (mem_erase.mpr ⟨Ne.symm hwb,hb⟩)
      (Or.inr (by simp [edge_adj,show r≠b from fun e=>hr (e.symm ▸ hb)]))
include ih hH hq hf in
private theorem qam3 {B : Finset V} {b s : V} (hs : W.core.S={s})
    (hB : Fb0 G W.C y z B b)
    (hclosed : ∀ u∈B.erase b,¬ Ici0 G W.C u)
    (hy : y∉B.erase b) (hz : ∀ u∈B.erase b,z≠some u) : False:=by
  classical
  obtain ⟨hT,hxA,hsA⟩:=qi1 ih hH hq hf W hs hB
  have hq3:=qb6 ih hH hq hf
  have hsS : s∈W.core.S:=hs.symm ▸ mem_singleton_self s
  have hnv (u : V) (hu : u∈B.erase b) (v : V) (had : G.Adj u v) :
      v∈B∨v=x∨v=s:=by
    rcases qh9 W (hB.block.subset (mem_of_mem_erase hu)) had with hv|hv
    · exact Or.inl (by
        by_contra hn
        exact hclosed u hu ((qa7 (linked W) hB.block
          (mem_of_mem_erase hu)).mp ⟨v,hv,hn,had⟩))
    · rw [Cc0.mem_verts,hs,mem_singleton] at hv
      exact Or.inr (hv.imp_right (fun h=>h.resolve_right fun ht=>hT u hu v ht had))
  have hdeg (u : V) (hu : u∈B.erase b) : q+1≤ G.degree u :=
    qk9 hH W (hB.block.subset (mem_of_mem_erase hu)) (fun e=>hy (e ▸ hu)) (hz u hu)
  have hxB : x∉B:=fun h=>qa1 W (hB.block.subset h) W.core.x_mem_verts
  have hsB : s∉B:=fun h=>qa1 W (hB.block.subset h) (W.core.S_subset_verts hsS)
  obtain ⟨u,hu,hux⟩:=hxA
  have h3 : 2 < B.card:=by
    have hsub : G.neighborFinset u⊆insert x (insert s (B.erase u)):=by
      intro v hv
      have had:=(G.mem_neighborFinset _ _).mp hv
      rcases hnv u hu v had with h|rfl|rfl
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨had.ne.symm,h⟩))
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
    have hc:=card_le_card hsub
    rw [card_neighborFinset_eq_degree] at hc
    have h₁:=card_insert_le x (insert s (B.erase u))
    have h₂:=card_insert_le s (B.erase u)
    have h₃:=card_erase_add_one (mem_of_mem_erase hu)
    have:=hdeg u hu
    omega
  obtain ⟨t,ht⟩:=card_pos.mp (show 0 < W.core.T.card by have:=W.core.two_le_T;omega)
  have hxne : x≠s:=fun e=>W.core.x_notMem_S (e ▸ hsS)
  have htX : t≠x:=fun e=>W.core.x_notMem_T (e ▸ ht)
  have htS : t≠s:=fun e=>disjoint_left.mp W.core.disj hsS (e ▸ ht)
  have htB : t∉B:=fun h=>qa1 W (hB.block.subset h) (W.core.T_subset_verts ht)
  obtain ⟨n,p,hp,-,hps⟩:=route hB.exit_reach
  have finish (A : Finset V) (hBA : B⊆A) (hA : A⊆insert s B)
      (hAl : Lk0 G A) (hAe : ∀ w∈A,Lk0 G (A.erase w)) (e : Option V)
      (hdeg' : ∀ u∈insert x A,u≠x→ u≠b→ e≠some u →
        q+1≤ G.degree u∧∀ v,G.Adj u v→ v∈insert x A)
      (hw : ∃ u∈B.erase b,e≠some u) : False:=by
    have hxA' : x∉A:=fun h=>(mem_insert.mp (hA h)).elim hxne hxB
    have hc : 2≤ A.card:=hB.block.card.trans (card_le_card hBA)
    have hxE : ∃ u∈A.erase b,G.Adj u x:=by
      exact ⟨u,erase_subset_erase _ hBA hu,hux⟩
    have hm : (insert x A).card < Fintype.card V:=card_lt_of_notMem (fun h =>
      (mem_insert.mp h).elim htX (fun h=>(mem_insert.mp (hA h)).elim htS htB))
    obtain ⟨v,hv,hve⟩:=hw
    have hP:=induce_call (ih.toAt hq) (insert x A) (mem_insert_self _ _)
      (mem_insert_of_mem (hBA hB.exit_mem)) e hH.1
      (qag7 hxA' (hBA hB.exit_mem) hc hAl hAe hxE) (by omega) hdeg'
      ⟨v,mem_insert_of_mem (hBA (mem_of_mem_erase hv)),
        qj1 W (hB.block.subset (mem_of_mem_erase hv)),
        ne_of_mem_erase hv,hve⟩
    exact hf (qr4 hP p hp fun v hv hvi=>by
      have hh:=mem_sdiff.mp (hps v hv)
      rcases mem_insert.mp hvi with rfl|hvA
      · exact (qa1 W hh.1 W.core.x_mem_verts).elim
      · rcases mem_insert.mp (hA hvA) with rfl|hvB
        · exact (qa1 W hh.1 (W.core.S_subset_verts hsS)).elim
        · exact not_not.mp (fun h=>hh.2 (mem_erase.mpr ⟨h,hvB⟩)))
  by_cases hS : 2≤ (G.neighborFinset s∩B).card
  · have hAl : Lk0 G (insert s B):=by
      obtain ⟨u,hu,had⟩:=hsA
      exact qe6 hB.block.linked (mem_of_mem_erase hu) had.symm
    have hAe : ∀ w∈insert s B,Lk0 G ((insert s B).erase w):=by
      intro w hw
      by_cases he : w=s
      · subst w
        simpa [erase_insert hsB] using hB.block.linked
      · have hwB:=(mem_insert.mp hw).resolve_left he
        obtain ⟨v,hv,hvw⟩:=exists_mem_ne (by omega :
          1 < (G.neighborFinset s∩B).card) w
        obtain ⟨had,hvB⟩:=mem_neighbors_in.mp hv
        rw [erase_insert_of_ne (Ne.symm he)]
        exact qe6 (hB.block.erase_linked w hwB) (mem_erase.mpr ⟨hvw,hvB⟩) had
    refine finish (insert s B) (subset_insert _ _) subset_rfl hAl hAe (some s) ?_
      ⟨u,hu,by simpa using (qa0 (mem_of_mem_erase hu) hsB).symm⟩
    intro v hv hvx hvb hvs
    have hvB:=(mem_insert.mp ((mem_insert.mp hv).resolve_left hvx)).resolve_left
      (fun e=>hvs (congrArg some e.symm))
    have hv':=mem_erase.mpr ⟨hvb,hvB⟩
    exact ⟨hdeg v hv',fun w had=>by
      rcases hnv v hv' w had with h|rfl|rfl
      · exact mem_insert_of_mem (mem_insert_of_mem h)
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)⟩
  · obtain ⟨v,hv,hva⟩:=hsA
    have hvN:=mem_neighbors_in.mpr ⟨hva.symm,mem_of_mem_erase hv⟩
    have hc:=card_erase_add_one hB.exit_mem
    obtain ⟨w,hw,hwv⟩:=exists_mem_ne (by omega : 1 < (B.erase b).card) v
    refine finish B subset_rfl (subset_insert _ _) hB.block.linked hB.block.erase_linked
      (some v) ?_ ⟨w,hw,by simpa using hwv.symm⟩
    intro a ha hax hab hav
    have haB:=(mem_insert.mp ha).resolve_left hax
    have ha':=mem_erase.mpr ⟨hab,haB⟩
    refine ⟨hdeg a ha',fun w had=>?_⟩
    rcases hnv a ha' w had with h|rfl|he
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
    · subst w
      exact (hav (congrArg some (card_le_one.mp (by omega :
        (G.neighborFinset s∩B).card≤ 1) v hvN a (mem_neighbors_in.mpr ⟨had.symm,haB⟩)))).elim
include ih hH hq hf in
private theorem qad4 {s : V} (hs : W.core.S={s}) (hk : W.core.kind=.t3) :
    ∃ v∈W.C,z=some v∧v≠y∧qx9 G W.C v y:=by
  classical
  have hy:=qc2 W
  have hL:=linked W
  obtain ⟨u,hu,huy,huz⟩:=W.hC_nontriv
  have hC : 2≤ W.C.card:=one_lt_card.mpr ⟨u,hu,y,hy,huy⟩
  have hcut : ∃ w∈W.C,¬ Lk0 G (W.C.erase w):=by
    by_contra hn
    push Not at hn
    have hB : Fb0 G W.C y z W.C y :=
      ⟨⟨subset_rfl,hC,hL,hn,fun _ hv hn=>(hn hv).elim⟩,hy,
       Rc0.refl (mem_sdiff.mpr ⟨hy,notMem_erase _ _⟩),
       z,fun v hv hm=>(hm.resolve_left (fun h=>h.2 (hn v h.1))).resolve_left (ne_of_mem_erase hv),
       u,mem_erase.mpr ⟨huy,hu⟩,huz⟩
    by_cases hz : ∃ v∈W.C.erase y,z=some v
    · obtain ⟨v,hv,hz⟩:=hz
      obtain ⟨w,hw,t,ht,had⟩:=qam4 ih hH hq hf W hs hk hz
        (mem_of_mem_erase hv) (ne_of_mem_erase hv)
      exact (qi1 ih hH hq hf W hs hB).1 w hw t ht had
    · exact qam3 ih hH hq hf W hs hB (fun v _ h=>h.2 (hn v h.1))
        (notMem_erase _ _) (fun v hv e=>hz ⟨v,hv,e⟩)
  have hcover (w : V) (hw : w∈W.C) (a : V) (ha : a∈W.C.erase w) :
      Rc0 G (W.C.erase w) a y∨∃ v,z=some v∧Rc0 G (W.C.erase w) a v:=by
    by_contra hn
    obtain ⟨P,hP,haP,hcl,hr⟩:=qg2 (G:=G) _ ha
    obtain ⟨B,b,hB,hb,_,hi,hclose⟩:=qz4 hL hw hP ⟨a,haP⟩ hcl
    have hyB : y∉B.erase b:=fun hy=>hn (Or.inl (hr y (hi hy)))
    have hzB : ∀ v∈B.erase b,z≠some v :=
      fun v hv e=>hn (Or.inr ⟨v,e,hr v (hi hv)⟩)
    have hncut:=qag9 hL hB hclose
    obtain ⟨v,hv⟩:=qi0 hb hB.card
    have hF : Fb0 G W.C y z B b :=
      ⟨hB,hb,qad7 hL (hB.subset hb) hy hyB hclose,none,
        fun u hu e=>(e.elim (hncut u hu) (fun e =>
          e.elim (fun e=>hyB (e ▸ hu)) (hzB u hu))).elim,v,hv,by simp⟩
    exact qam3 ih hH hq hf W hs hF hncut hyB hzB
  obtain ⟨w,hw,hbad⟩:=hcut
  have hreach : ∃ a∈W.C.erase w,¬ Rc0 G (W.C.erase w) a y:=by
    by_contra! hn
    exact hbad (qa4 y fun a ha=>(hn a ha).symm)
  obtain ⟨a,ha,hn⟩:=hreach
  obtain ⟨v,hz,hv⟩:=(hcover w hw a ha).resolve_left hn
  refine ⟨v,mem_of_mem_erase hv.right_mem,hz,fun e=>?_,?_⟩
  · exact hn (e ▸ hv)
  · intro c hc _ u hu
    rcases hcover c hc u hu with hr|⟨v',hz',hr⟩
    · exact Or.inr hr
    · exact Or.inl ((Option.some.inj (hz'.symm.trans hz)) ▸ hr)
omit W in
private theorem qac7 {B : Finset V} (u : ↥(B : Set V)) :
    (G.induce (B : Set V)).degree u=(G.neighborFinset u.1∩B).card:=by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun v _=>v.1) (fun v hv=>?_) (fun _ _ _ _ h=>Subtype.ext h) ?_
  · exact mem_neighbors_in.mpr ⟨((G.induce (B : Set V)).mem_neighborFinset u v).mp hv,v.2⟩
  · intro v hv
    obtain ⟨h,hvB⟩:=mem_neighbors_in.mp hv
    exact ⟨⟨v,hvB⟩,((G.induce (B : Set V)).mem_neighborFinset u _).mpr h,rfl⟩
include ih hH hq hf in
private theorem qaq4 {A B : Finset V} {a b v t : V} {k : ℕ}
    (hk : W.core.kind=.t3) (hell : W.core.ell=1)
    (hA : A⊆W.C) (hyA : y∈A→ y=b)
    (hB : Ibo0 G W.C B) (hc : 2 < B.card)
    (ha : a∈B) (hb : b∈B) (hab : a≠b)
    (hord : ∀ u∈B,u≠a→ u≠b→ u≠y∧z≠some u∧¬ Ici0 G W.C u)
    (hS : Pi0 G ({b,y} : Finset V) b y k) (hyB : y∈B→ y=b)
    (hR : Rc0 G (A\B.erase a) v a) (ht : t∈W.core.T) (hvt : G.Adj v t) : False:=by
  classical
  let I:=G.induce (B : Set V)
  let a' : ↥(B : Set V):=⟨a,ha⟩
  let b' : ↥(B : Set V):=⟨b,hb⟩
  have hroot : Rt0 I a' b':=qb4 hab hc
    (fun w hw=>(hB.erase_linked w hw).mono_graph le_sup_left) ha hb
  obtain ⟨w,hw,hwa,hwb⟩:=qv5 hc a b
  have hcard : Fintype.card ↥(B : Set V)=B.card:=by simp
  have hm : B.card < Fintype.card V:=card_lt_of_notMem
    (fun hx=>qa1 W (hB.subset hx) W.core.x_mem_verts)
  have he:=qh0 (G:=G) (H:=I) Subtype.val Subtype.val_injective (fun _ _ h=>h)
  have hq3:=qb6 ih hH hq hf
  have hd:=(qd7 ih hH hq hf W).2
  have hI : Ch0 I a' b' none (q - 1):=by
    refine ⟨by omega,hroot,⟨⟨w,hw⟩,fun e=>hwa (congrArg Subtype.val e),
      fun e=>hwb (congrArg Subtype.val e),by simp⟩,?_⟩
    intro u hua hub _
    obtain ⟨huy,huz,hcut⟩:=hord u.1 u.2 (fun e=>hua (Subtype.ext e)) (fun e=>hub (Subtype.ext e))
    have hsub : G.neighborFinset u.1∩W.C⊆G.neighborFinset u.1∩B:=by
      intro p hp
      obtain ⟨had,hpC⟩:=mem_neighbors_in.mp hp
      exact mem_neighbors_in.mpr ⟨had,by
        by_contra hn
        exact hcut ((qa7 (linked W) hB u.2).mp ⟨p,hpC,hn,had⟩)⟩
    have hc':=card_le_card hsub
    have hdeg:=qk9 hH W (hB.subset u.2) huy huz
    have hsplit:=qj4 W (hB.subset u.2)
    have hExt:=hd u.1 (hB.subset u.2) huy huz hcut
    rw [qac7]
    omega
  obtain ⟨l,d,hl,hstep,hP⟩:=ih _ I a' b' none (q - 1) (by omega) (by rw [hcard];omega) hI
  have hFam : qan7 G B a b (q - 1):=⟨l,d,hl,hstep,fun i=>by
    obtain ⟨p,hp,hpl⟩:=hP i
    obtain ⟨p',hp',hl',-,hs⟩:=qd3 (G:=G) (B : Set V) hp
    exact ⟨p',hp',hl'.trans hpl,fun u hu=>hs u hu⟩⟩
  have hFam':=qah2 hFam hS
    (fun u hu hu'=>by
      rcases mem_insert.mp hu' with h|h
      · exact h
      · have e:=mem_singleton.mp h
        exact e.trans (hyB (e ▸ hu)))
    (subset_insert y B) (insert_subset (mem_insert_of_mem hb)
      (singleton_subset_iff.mpr (mem_insert_self _ _)))
  obtain ⟨l',d',hl',hstep',hQ⟩:=hFam'
  obtain ⟨n,hn⟩:=route hR
  have htn : t∉A\B.erase a:=fun h =>
    qa1 W (hA (mem_sdiff.mp h).1) (W.core.T_subset_verts ht)
  have htPath:=hn.cons hvt.symm htn
  let U:=W.core.verts∪(A\B.erase a)
  let D:=(insert y B).erase a
  have hdis : Disjoint U D:=disjoint_left.mpr fun u hu hd=>by
    have hD:=mem_of_mem_erase hd
    rcases mem_union.mp hu with h|h
    · exact qa1 W ((mem_insert.mp hD).elim (· ▸ qc2 W) (fun h=>hB.subset h)) h
    · have h':=mem_sdiff.mp h
      have huB:=(mem_insert.mp hD).elim (fun e=>(e.trans (hyA (e ▸ h'.1))).symm ▸ hb) id
      exact h'.2 (mem_erase.mpr ⟨ne_of_mem_erase hd,huB⟩)
  have hCore (i : Fin 2) : Pi0 G U x a (1+(n+1)+i.val*2):=by
    have hi:=ql5 W.core hk ht (Fin.cast (by omega : 2=W.core.ell+1) i)
    have hi' : Pi0 G W.core.verts x t (1+2*i.val):=by simpa using hi
    refine (qai7 hi' htPath (fun u hu hu'=>(mem_insert.mp hu').resolve_right fun h =>
      qa1 W (hA (mem_sdiff.mp h).1) hu) subset_union_left ?_).len (by omega)
    exact insert_subset (mem_union_left _ (W.core.T_subset_verts ht)) subset_union_right
  apply hf
  have hjoin : Adm0 G x y (2+(q - 1) - 1):=qae9 (G:=G) (x:=x) (y:=y) (p:=2) (n:=q - 1)
    (a:=1+(n+1)) (d:=2) (b:=l') (e:=d') (by omega) (by omega)
    (by omega) (Or.inr rfl) hstep' (fun i=>⟨a,by
      rw [show insert a D=insert y B from insert_erase (mem_insert_of_mem ha)]
      exact hQ i,hCore⟩) hdis
  exact qc0 (by omega) hjoin
include ih hH hq hf in
private theorem qs2 {s : V} {A B : Finset V} {zv a b : V} {k : ℕ}
    (hs : W.core.S={s}) (hk : W.core.kind=.t3) (hell : W.core.ell=1)
    (hz : z=some zv) (hAs : A⊆W.C) (hAl : Lk0 G A) (hyA : y∈A→ y=b)
    (hcl : ∀ u∈A,u≠b→ ∀ v∈W.C,G.Adj u v→ v∈A)
    (hB : Terminal G A zv b B a) (hBC : Ibo0 G W.C B) (hc : 2 < B.card)
    (hpath : Pi0 G ({b,y} : Finset V) b y k) :
    ∀ v∈A.erase b,∀ t∈W.core.T,¬ G.Adj v t:=by
  classical
  have hb:=mem_of_mem_erase hB.root
  have hba:=ne_of_mem_erase hB.root
  have hyB : y∈B→ y=b:=fun h=>hyA (hB.block.subset h)
  have hord (u : V) (hu : u∈B) (hua : u≠a) (hub : u≠b) :
      u≠y∧z≠some u∧¬ Ici0 G W.C u:=by
    refine ⟨fun h=>hub (h.trans (hyB (h ▸ hu))),fun h=>?_,fun h=>?_⟩
    · exact hB.upstream ((Option.some.inj (h.symm.trans hz)) ▸ mem_erase.mpr ⟨hua,hu⟩)
    · obtain ⟨v,hv,hvB,had⟩:=(qa7 (linked W) hBC hu).mpr h
      exact hvB (hB.closed u (mem_erase.mpr ⟨hua,hu⟩) v (hcl u (hB.block.subset hu) hub v hv had) had)
  obtain ⟨u,hu,hua,hub⟩:=qv5 hc a b
  have hFB : Fb0 G W.C y z B b:=by
    refine ⟨hBC,hb,?_,some a,fun v hv hm=>?_,u,mem_erase.mpr ⟨hub,hu⟩,
      fun e=>hua (Option.some.inj e).symm⟩
    · obtain ⟨p,-,-,hp⟩:=hpath
      refine ⟨p,fun v hv=>?_⟩
      rcases mem_insert.mp (hp v hv) with rfl|h
      · exact mem_sdiff.mpr ⟨hBC.subset hb,notMem_erase _ _⟩
      · obtain rfl:=mem_singleton.mp h
        exact mem_sdiff.mpr ⟨qc2 W,fun h =>
          ne_of_mem_erase h (hyB (mem_of_mem_erase h))⟩
    · by_cases e : v=a
      · exact congrArg some e.symm
      · obtain ⟨hy,hz,hc⟩:=hord v (mem_of_mem_erase hv) e (ne_of_mem_erase hv)
        exact (hm.elim hc (fun h=>h.elim hy hz)).elim
  intro v hv t ht had
  by_cases hvB : v∈B
  · exact (qi1 ih hH hq hf W hs hFB).1 v
      (mem_erase.mpr ⟨ne_of_mem_erase hv,hvB⟩) t ht had
  · exact qaq4 ih hH hq hf W hk hell hAs hyA hBC hc hB.entry hb hba.symm hord hpath hyB
      (qad7 hAl (hB.block.subset hB.entry) (mem_of_mem_erase hv)
        (fun h=>hvB (mem_of_mem_erase h)) hB.closed).symm ht had
omit W [Fintype V] [DecidableRel G.Adj] in
private theorem qp7 {A B : Finset V} {zv a b : V} (hB : Terminal G A zv b B a)
    (hc : B.card≤ 2) : G.Adj b a∧∀ v∈A,G.Adj b v→ v=a:=by
  have hb:=mem_of_mem_erase hB.root
  have hba:=ne_of_mem_erase hB.root
  have hEq : B={a,b}:=(eq_of_subset_of_card_le
    (insert_subset hB.entry (singleton_subset_iff.mpr hb))
    (by rw [card_pair hba.symm];exact hc)).symm
  have h (v : V) (hv : v∈B) (had : G.Adj b v) : v=a :=
    (show v=a∨v=b by simpa [hEq] using hv).resolve_right had.ne.symm
  obtain ⟨v,hv,had⟩:=qi6 (hB.block.linked b hb a hB.entry) hba
  exact ⟨h v hv had ▸ had,fun v hv had=>h v (hB.closed b hB.root v hv had) had⟩
omit W [Fintype V] [DecidableRel G.Adj] in
private theorem qm0 {A B : Finset V} {b c : V} (hB : Ibo0 G A B)
    (hb : b∈B) (h : ∀ v∈B,G.Adj b v→ v=c) : B.card≤ 2:=by
  by_contra! hcard
  obtain ⟨v,hv,hvb,hvc⟩:=qv5 hcard b c
  obtain ⟨w,hw,hbw⟩:=qi6 (hB.linked b hb v hv) hvb.symm
  have hwc:=h w hw hbw
  have hc : c∈B:=hwc ▸ hw
  obtain ⟨d,hd,hbd⟩:=qi6
    (hB.erase_linked c hc b (mem_erase.mpr ⟨hwc ▸ hbw.ne,hb⟩)
      v (mem_erase.mpr ⟨hvc,hv⟩)) hvb.symm
  exact ne_of_mem_erase hd (h d (mem_of_mem_erase hd) hbd)
include ih hH hq hf in
private theorem qt0 : False:=by
  classical
  obtain ⟨hk,hell⟩:=qc6 ih hH hq hf W
  obtain ⟨s,hs⟩:=(qd7 ih hH hq hf W).1
  obtain ⟨zv,hzC,hz,hzy,hchain⟩:=qad4 ih hH hq hf W hs hk
  have hT:=qam4 ih hH hq hf W hs hk hz hzC hzy
  obtain ⟨B₁,b,hB₁⟩:=qal4 (linked W) hzC (qc2 W) hzy hchain
  by_cases h₁ : 2 < B₁.card
  · obtain ⟨v,hv,t,ht,had⟩:=hT
    exact qs2 ih hH hq hf W hs hk hell hz subset_rfl (linked W)
      (fun _=>rfl) (fun _ _ _ _ h _=>h) hB₁ hB₁.block h₁
      (Pi0.nil (mem_insert_self _ _)) v hv t ht had
  obtain ⟨hyb,hleaf⟩:=qp7 hB₁ (by omega)
  have hbC:=hB₁.block.subset hB₁.entry
  have hby:=hyb.ne.symm
  have hbz : b≠zv:=fun e=>qd5 ih hH hq hf zv hz
    (qj1 W hzC) hzy (e ▸ hyb)
  have hnxy:=qb3 ih hH hq hf
  have hrank (J : Cc0 G y x) : 3≤ J.kind.rank:=by
    have h:=W.hopt.2.1 J
    simpa [qaj5 W hk,Ck0.rank] using h
  obtain ⟨J⟩:=qu3 W.hK W.core.x_ne_y.symm (fun h=>hnxy h.symm)
  have hJ : J.kind=.t3:=by
    have h:=hrank J
    cases hj : J.kind <;> simp_all [Ck0.rank]
  have hdegxy:=(W.hopt.2.2 J (by rw [hJ,qaj5 W hk])).1
  obtain ⟨B,r,hFB⟩:=qb1 ih hH hq hf W
  obtain ⟨_,⟨u,hu,hux⟩,_⟩:=qi1 ih hH hq hf W hs hFB
  have huC:=hFB.block.subset (mem_of_mem_erase hu)
  have huT : u∉W.core.T:=fun h=>qa1 W huC (W.core.T_subset_verts h)
  have hxS : insert u W.core.T⊆G.neighborFinset x:=by
    refine insert_subset ((G.mem_neighborFinset _ _).mpr hux.symm) (fun t ht=>?_)
    exact (G.mem_neighborFinset _ _).mpr ((W.core.shape3 hk).2.2.1 t ht)
  have hdx:=card_le_card hxS
  rw [card_insert_of_notMem huT,card_neighborFinset_eq_degree] at hdx
  have hdy : W.core.T.card+1≤ G.degree y:=hdx.trans hdegxy
  have hY (v : V) (h : G.Adj y v) : v=b∨v=s∨v∈W.core.T:=by
    rcases qh9 W (qc2 W) h with hv|hv
    · exact Or.inl (hleaf v hv h)
    · rw [Cc0.mem_verts,hs,mem_singleton] at hv
      exact Or.inr (hv.resolve_left fun e=>hnxy (e ▸ h.symm))
  have hnoTri (v t : V) (hv : v≠x) (ht : t≠x)
      (h : G.Adj y v) (h' : G.Adj y t) (h'' : G.Adj v t) : False :=
    qg7 (fun J=>(by decide : 2≤ 3).trans (hrank J)) W.core.x_ne_y.symm h h' h'' hv ht
  have hys : ¬ G.Adj y s:=by
    intro h
    have hYt : ∃ t∈W.core.T,G.Adj y t:=by
      by_contra hn
      have hsub : G.neighborFinset y⊆({b,s} : Finset V):=fun v hv=>by
        have had:=(G.mem_neighborFinset _ _).mp hv
        exact mem_insert.mpr ((hY v had).imp_right fun h =>
          mem_singleton.mpr (h.resolve_right fun ht=>hn ⟨v,ht,had⟩))
      have hc:=card_le_card hsub
      rw [card_neighborFinset_eq_degree] at hc
      have h₂:=card_insert_le b ({s} : Finset V)
      rw [card_singleton] at h₂
      have:=W.core.two_le_T
      omega
    obtain ⟨t,ht,hyt⟩:=hYt
    have hsS : s∈W.core.S:=hs.symm ▸ mem_singleton_self s
    exact hnoTri s t (fun e=>W.core.x_notMem_S (e ▸ hsS)) (fun e=>W.core.x_notMem_T (e ▸ ht))
      h hyt ((W.core.shape3 hk).2.2.2.2.2 s hsS t ht)
  have hYs : G.neighborFinset y⊆insert b W.core.T:=by
    intro v hv
    have had:=(G.mem_neighborFinset _ _).mp hv
    exact mem_insert.mpr ((hY v had).imp_right fun h=>h.resolve_left fun e=>hys (e ▸ had))
  have hbT : b∉W.core.T:=fun h=>qa1 W hbC (W.core.T_subset_verts h)
  have hYeq : G.neighborFinset y=insert b W.core.T:=eq_of_subset_of_card_le hYs (by
    rwa [card_insert_of_notMem hbT,card_neighborFinset_eq_degree])
  have hyDeg : G.degree y=W.core.T.card+1:=by
    rw [← card_neighborFinset_eq_degree,hYeq,card_insert_of_notMem hbT]
  have hbnoT (t : V) (ht : t∈W.core.T) : ¬ G.Adj b t:=fun h =>
    hnoTri b t (qj1 W hbC) (fun e=>W.core.x_notMem_T (e ▸ ht)) hyb
      ((G.mem_neighborFinset _ _).mp (hYeq.symm ▸ mem_insert_of_mem ht)) h
  let A:=W.C.erase y
  have hAl : Lk0 G A:=by
    by_contra hn
    exact (qx0 hchain (qc2 W) hn).2.1 rfl
  have hbA : b∈A:=mem_erase.mpr ⟨hby,hbC⟩
  obtain ⟨B₂,c,hB₂⟩:=qal4 hAl (mem_erase.mpr ⟨hzy,hzC⟩) hbA hbz.symm
    (qaj8 hby hbC hleaf hchain hzy)
  by_cases h₂ : 2 < B₂.card
  · have hcutT:=qs2 ih hH hq hf W hs hk hell hz (erase_subset _ _) hAl
      (fun h=>(notMem_erase _ _ h).elim)
      (fun v hv hvb w hw had=>mem_erase.mpr ⟨fun e=>hvb (hleaf v
        (mem_of_mem_erase hv) (e ▸ had.symm)),hw⟩)
      hB₂ (qab9 hby (mem_of_mem_erase hB₂.root) hB₂.block hleaf)
      h₂ (Pi0.edge hyb.symm)
    obtain ⟨v,hv,t,ht,had⟩:=hT
    by_cases e : v=b
    · exact hbnoT t ht (e ▸ had)
    · exact hcutT v (mem_erase.mpr ⟨e,hv⟩) t ht had
  obtain ⟨hbc,hnext⟩:=qp7 hB₂ (by omega)
  have hcC:=mem_of_mem_erase (hB₂.block.subset hB₂.entry)
  have hcy:=ne_of_mem_erase (hB₂.block.subset hB₂.entry)
  have hcutb : Ici0 G W.C b:=⟨hbC,fun hl=>by
    obtain ⟨v,hv,had⟩:=qi6 (hl y (mem_erase.mpr ⟨hyb.ne,qc2 W⟩)
        c (mem_erase.mpr ⟨hbc.ne.symm,hcC⟩)) hcy.symm
    exact ne_of_mem_erase hv (hleaf v (mem_of_mem_erase hv) had)⟩
  have hub : u≠b:=by
    rintro rfl
    obtain ⟨e,he,v,hv,hv'⟩:=hFB.exception
    have heq:=he u hu (Or.inl hcutb)
    have huv : u≠v:=fun h=>hv' (heq.trans (congrArg some h))
    have hc₀:=one_lt_card.mpr ⟨u,hu,v,hv,huv⟩
    have hc₁:=card_erase_add_one hFB.exit_mem
    have hc₂ : B.card≤ 2:=by
      by_cases hyB : y∈B
      · exact qm0 hFB.block hyB (fun v hv=>hleaf v (hFB.block.subset hv))
      · exact qm0 hFB.block (mem_of_mem_erase hu) (fun v hv =>
          hnext v (mem_erase.mpr ⟨fun e=>hyB (e ▸ hv),hFB.block.subset hv⟩))
    omega
  have hXeq : G.neighborFinset x=insert u W.core.T:=(eq_of_subset_of_card_le hxS (by
    rw [card_insert_of_notMem huT,card_neighborFinset_eq_degree,← hyDeg]
    exact hdegxy)).symm
  have hbnoX : ¬ G.Adj b x:=fun h=>by
    have h':=(G.mem_neighborFinset x b).mpr h.symm
    rw [hXeq,mem_insert] at h'
    exact h'.elim hub.symm hbT
  have hbdeg:=qk9 hH W hbC hby
    (fun e=>hbz (Option.some.inj (e.symm.trans hz)))
  have hbN : G.neighborFinset b⊆({y,c,s} : Finset V):=by
    intro v hv
    have had:=(G.mem_neighborFinset _ _).mp hv
    rcases qh9 W hbC had with hvC|hvK
    · by_cases hvy : v=y
      · exact mem_insert.mpr (Or.inl hvy)
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr
          (Or.inl (hnext v (mem_erase.mpr ⟨hvy,hvC⟩) had))))
    · rw [Cc0.mem_verts,hs,mem_singleton] at hvK
      rcases hvK with rfl|rfl|ht
      · exact (hbnoX had).elim
      · simp
      · exact (hbnoT v ht had).elim
  have hbcard:=card_le_card hbN
  rw [card_neighborFinset_eq_degree] at hbcard
  have h₃:=card_insert_le y ({c,s} : Finset V)
  have h₄:=card_insert_le c ({s} : Finset V)
  rw [card_singleton] at h₄
  have:=qb6 ih hH hq hf
  omega
end Counterexample
private theorem coy_bound (N : ℕ) : Cb0 N:=by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ _ G _ x y z q hq hm hH
    by_contra hf
    have hsmall:=ih _ hm
    rcases qu1 hsmall hH hq hf with ⟨⟨W⟩⟩|⟨⟨W⟩⟩
    · exact qt0 hsmall hH hq hf W
    · obtain ⟨hH',hf'⟩:=qm6 hsmall hH hq hf
      exact qt0 hsmall hH' hq hf' W
end Cf
theorem coy4 : COY4:=by
  intro V _ _ G _ x y z q hq hq4 hR hw hd
  exact Cf.coy_bound (Fintype.card V+G.edgeFinset.card+1)
    V G x y z q hq4 (Nat.lt_succ_self _) ⟨hq,hR,hw,hd⟩
end DeanK5
end M13

theorem OMA.solution : OMA.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1.H2 := by
  intro k hk V _ _ H _ x y xy sz con cut high
  classical
  obtain ⟨z, hz⟩ : ∃ z : Option V, ∀ v, v ≠ x → v ≠ y → z ≠ some v → k ≤ H.degree v := by
    by_cases h : ∃ u, u ≠ x ∧ u ≠ y ∧ H.degree u < k
    · obtain ⟨u, ux, uy, hu⟩ := h
      refine ⟨some u, fun v vx vy hv => ?_⟩
      rcases high u v ux uy vx vy (fun e => hv (congrArg some e)) with h | h <;> omega
    · push_neg at h
      exact ⟨none, fun v vx vy _ => h v vx vy⟩
  have hK : ∀ S : Finset V, S.card < 2 →
      ((H ⊔ SimpleGraph.edge x y).induce ((S : Set V)ᶜ)).Connected := by
    intro S hS
    rcases Nat.lt_succ_iff.1 hS |>.lt_or_eq with h0 | h1
    · rw [card_eq_zero.1 (by omega : S.card = 0), coe_empty, Set.compl_empty]
      exact (SimpleGraph.induceUnivIso _).connected_iff.2 con
    · obtain ⟨r, rfl⟩ := card_eq_one.1 h1
      have e : (({r} : Finset V) : Set V)ᶜ = {v | v ≠ r} := by ext; simp
      rw [e]; exact cut r
  have hw : ∃ v, v ≠ x ∧ v ≠ y ∧ z ≠ some v := by
    by_contra hc
    push_neg at hc
    have hs : univ ⊆ ({x, y} ∪ z.toFinset : Finset V) := fun v _ => by
      by_cases vx : v = x
      · simp [vx]
      by_cases vy : v = y
      · simp [vy]
      simp [hc v vx vy]
    have h4 := card_le_card hs
    rw [card_univ] at h4
    have := card_union_le ({x, y} : Finset V) z.toFinset
    have := card_le_two (a := x) (b := y)
    have : z.toFinset.card ≤ 1 := by rcases z with _ | u <;> simp
    omega
  obtain ⟨a, d, -, hd, run⟩ := DeanK5.coy4 V H x y z (k-1) (by omega) trivial
    ⟨xy, by omega, hK⟩ hw (fun v vx vy hv => by have := hz v vx vy hv; omega)
  exact ⟨a, d, hd, fun i hi => by
    obtain ⟨p, hp, hl⟩ := run ⟨i, hi⟩
    exact ⟨p, hp, by rw [hl] <;> ring⟩⟩
