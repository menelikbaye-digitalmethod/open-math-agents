import OMAStatements.S_tarski_finite_basis_semigroups
abbrev Z:=Bool
abbrev J:=List
abbrev F:=Fin
abbrev W:=List ℕ
abbrev O {α β} [Primcodable α] [Primcodable β] (f:α→β):=Primrec f
section
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
lemma A37:O (fun _:α=>(0:ℕ)):=Primrec.const 0
lemma A38:O (fun _:α=>(1:ℕ)):=Primrec.const 1
lemma A39:O (fun _:α=>true):=Primrec.const true
lemma A42:O (fun _:α=>false):=Primrec.const false
lemma A43:O (fun _:α=>([]:J β)):=Primrec.const []
lemma A44:O (fun _:α=>(none:Option β)):=Primrec.const none
lemma A45:O (fun x:α×β×γ=>x.2.2):=Primrec.snd.comp Primrec.snd
lemma A46:O (fun x:α×β×γ=>x.2.1):=Primrec.fst.comp Primrec.snd
lemma A47:O (fun x:(α×β)×γ=>x.1.2):=Primrec.snd.comp Primrec.fst
lemma A48:O (fun x:(α×β)×γ=>x.1.1):=Primrec.fst.comp Primrec.fst
end
lemma Primrec.c:type_of%@Primrec.comp:=@Primrec.comp
lemma Primrec.p:type_of%@Primrec.pair:=@Primrec.pair
lemma Primrec.q:type_of%@Primrec.of_eq:=@Primrec.of_eq
lemma Primrec₂.c:type_of%@Primrec₂.comp:=@Primrec₂.comp
lemma Primrec₂.q:type_of%@Primrec₂.of_eq:=@Primrec₂.of_eq
lemma PrimrecRel.c:type_of%@PrimrecRel.comp:=@PrimrecRel.comp
lemma PrimrecPred.d:type_of%@PrimrecPred.decide:=@PrimrecPred.decide
lemma PrimrecPred.q:type_of%@PrimrecPred.of_eq:=@PrimrecPred.of_eq
lemma Computable.c:type_of%@Computable.comp:=@Computable.comp
lemma Computable₂.c:type_of%@Computable₂.comp:=@Computable₂.comp
lemma Partrec.c:type_of%@Partrec.comp:=@Partrec.comp
lemma Eq.s:type_of%@Eq.symm:=@Eq.symm
lemma Eq.t:type_of%@Eq.trans:=@Eq.trans
lemma Iff.s:type_of%@Iff.symm:=@Iff.symm
lemma Iff.t:type_of%@Iff.trans:=@Iff.trans
lemma Ne.s:type_of%@Ne.symm:=@Ne.symm
lemma And.s:type_of%@And.symm:=@And.symm
lemma Or.s:type_of%@Or.symm:=@Or.symm
lemma List.Perm.s:type_of%@List.Perm.symm:=@List.Perm.symm
section
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
lemma Ξ {f:α→β×γ} (h:O f):O (fun x=>(f x).2):=Primrec.snd.comp h
lemma Ω {f:α→β×γ} (h:O f):O (fun x=>(f x).1):=Primrec.fst.comp h
lemma Ψ {f g:α→β} (a:O f) (b:O g):PrimrecPred (fun x=>f x=g x):=Primrec.eq.comp a b
lemma S2 {f g:α→Z} (a:O f) (b:O g):O (fun x=>f x&&g x):=Primrec.and.comp a b
lemma S3 {f:α→β} {g:α→J β} (a:O f) (b:O g):O (fun x=>f x::g x):=Primrec.list_cons.comp a b
lemma S4 {f g:α→J β} (a:O f) (b:O g):O (fun x=>f x++g x):=Primrec.list_append.comp a b
lemma S5 {f g:α→ℕ} (a:O f) (b:O g):O (fun x=>f x+g x):=Primrec.nat_add.comp a b
lemma S6 {f:α→J β} (h:O f):O (fun x=>(f x).length):=Primrec.list_length.comp h
lemma S7 {f:α→β} (h:O f):O (fun x=>some (f x)):=Primrec.option_some.comp h
lemma S8 {f:α→Option β} {g} (a:O f) (b:O g):O (fun x=>Option.getD (f x) (g x)):=Primrec.option_getD.comp a b
lemma S9 {f g:α→ℕ} (a:O f) (b:O g):O (fun x=>f x - g x):=Primrec.nat_sub.comp a b
lemma T0 {f g:α→ℕ} (a:O f) (b:O g):O (fun x=>f x*g x):=Primrec.nat_mul.comp a b
lemma T1 {f g:α→Z} (a:O f) (b:O g):O (fun x=>f x||g x):=Primrec.or.comp a b
lemma T2 {f:α→Z} (h:O f):O (fun x=>!(f x)):=Primrec.not.comp h
end
lemma Δ:type_of%@Primrec.fst:=@Primrec.fst
lemma Θ:type_of%@Primrec.snd:=@Primrec.snd
lemma T5:type_of%@List.count_cons:=@List.count_cons
lemma T6:type_of%@Classical.byContradiction:=@Classical.byContradiction
lemma T7:type_of%@List.append_assoc:=@List.append_assoc
lemma T8:type_of%@Primrec.const:=@Primrec.const
lemma Φ:type_of%@congrArg:=@congrArg
lemma U0:type_of%@List.flatMap_cons:=@List.flatMap_cons
lemma U1:type_of%@List.mem_flatMap:=@List.mem_flatMap
lemma U2:type_of%@List.mem_map:=@List.mem_map
lemma U3:type_of%@List.mem_cons_self:=@List.mem_cons_self
lemma U4:type_of%@List.mem_cons:=@List.mem_cons
lemma U5:type_of%@List.count_pos_iff:=@List.count_pos_iff
lemma U6:type_of%@List.mem_cons_of_mem:=@List.mem_cons_of_mem
lemma U7:type_of%@List.count_eq_zero:=@List.count_eq_zero
lemma U8:type_of%@List.count_append:=@List.count_append
lemma U9:type_of%@decide_eq_true_eq:=@decide_eq_true_eq
lemma V0:type_of%@Primrec₂.mk:=@Primrec₂.mk
lemma V1:type_of%@Bool.false_eq_true:=@Bool.false_eq_true
lemma V2:type_of%@Ne.symm:=@Ne.symm
lemma V3:type_of%@PrimrecPred.and:=@PrimrecPred.and
lemma V4:type_of%@List.flatMap_append:=@List.flatMap_append
lemma V5:type_of%@Primrec.list_map:=@Primrec.list_map
lemma V6:type_of%@Bool.and_eq_true:=@Bool.and_eq_true
lemma V7:type_of%@List.not_mem_nil:=@List.not_mem_nil
lemma V8:type_of%@Primrec.list_flatMap:=@Primrec.list_flatMap
lemma V9:type_of%@List.mem_range:=@List.mem_range
lemma W0:type_of%@List.nil_append:=@List.nil_append
lemma W1:type_of%@List.nodup_cons:=@List.nodup_cons
lemma W2:type_of%@List.mem_filter:=@List.mem_filter
lemma W3:type_of%@Function.comp_def:=@Function.comp_def
lemma W4:type_of%@List.mem_map_of_mem:=@List.mem_map_of_mem
lemma W5:type_of%@List.map_map:=@List.map_map
lemma W6:type_of%@Primrec.ite:=@Primrec.ite
lemma W7:type_of%@Option.some.inj:=@Option.some.inj
lemma W8:type_of%@Primrec.pair:=@Primrec.pair
lemma W9:type_of%@List.replicate_succ:=@List.replicate_succ
lemma X0:type_of%@List.cons_append:=@List.cons_append
lemma X1:type_of%@Primrec.list_range:=@Primrec.list_range
lemma X2:type_of%@List.mem_append:=@List.mem_append
lemma X3:type_of%@List.map_congr_left:=@List.map_congr_left
lemma X4:type_of%@List.map_cons:=@List.map_cons
lemma X5:type_of%@Nat.add_comm:=@Nat.add_comm
lemma X6:type_of%@List.idxOf_lt_length_of_mem:=@List.idxOf_lt_length_of_mem
lemma X7:type_of%@List.any_eq_true:=@List.any_eq_true
lemma X8:type_of%@List.append_nil:=@List.append_nil
lemma X9:type_of%@Primrec.id:=@Primrec.id
lemma Y0:type_of%@List.sublist_append_right:=@List.sublist_append_right
lemma Y1:type_of%@PrimrecPred.not:=@PrimrecPred.not
lemma Y2:type_of%@List.filter_congr:=@List.filter_congr
lemma Y3:type_of%@List.all_eq_true:=@List.all_eq_true
lemma Y4:type_of%@Nat.add_assoc:=@Nat.add_assoc
lemma Y5:type_of%@List.filter_append:=@List.filter_append
lemma Y6:type_of%@List.mem_singleton:=@List.mem_singleton
lemma Y7:type_of%@Bool.eq_iff_iff:=@Bool.eq_iff_iff
lemma Y8:type_of%@List.getElem?_eq_getElem:=@List.getElem?_eq_getElem
lemma Y9:type_of%@List.filter_eq_self:=@List.filter_eq_self
lemma Z0:type_of%@List.filter_sublist:=@List.filter_sublist
lemma Z1:type_of%@List.length_append:=@List.length_append
lemma Z2:type_of%@Primrec.nat_lt:=@Primrec.nat_lt
lemma Z3:type_of%@Nat.add_left_comm:=@Nat.add_left_comm
lemma Z4:type_of%@Primrec.list_getElem?:=@Primrec.list_getElem?
lemma Z5:type_of%@Primrec.of_equiv_symm:=@Primrec.of_equiv_symm
lemma Z6:type_of%@List.sublist_append_left:=@List.sublist_append_left
lemma Z7:type_of%@List.cons.injEq:=@List.cons.injEq
lemma Z8:type_of%@List.mem_append_left:=@List.mem_append_left
lemma Z9:type_of%@Bool.or_eq_true:=@Bool.or_eq_true
lemma A00:type_of%@Classical.choose_spec:=@Classical.choose_spec
lemma A01:type_of%@List.flatMap_assoc:=@List.flatMap_assoc
lemma A02:type_of%@Primrec.list_foldr:=@Primrec.list_foldr
lemma A03:type_of%@Nat.le_trans:=@Nat.le_trans
lemma A04:type_of%@List.cons.inj:=@List.cons.inj
lemma A05:type_of%@Bool.not_false:=@Bool.not_false
lemma A06:type_of%@List.map_append:=@List.map_append
lemma A07:type_of%@List.idxOf_cons:=@List.idxOf_cons
lemma A08:type_of%@List.perm_iff_count:=@List.perm_iff_count
lemma A09:type_of%@List.nodup_range:=@List.nodup_range
lemma A10:type_of%@List.length_cons:=@List.length_cons
lemma A11:type_of%@List.filter_cons:=@List.filter_cons
lemma A12:type_of%@List.map_flatMap:=@List.map_flatMap
lemma A13:type_of%@List.exists_cons_of_ne_nil:=@List.exists_cons_of_ne_nil
lemma A14:type_of%@Nat.lt_of_lt_of_le:=@Nat.lt_of_lt_of_le
lemma A15:type_of%@Fin.ext:=@Fin.ext
lemma A16:type_of%@Primrec.succ:=@Primrec.succ
lemma A17:type_of%@Nat.mul_le_mul_left:=@Nat.mul_le_mul_left
lemma A18:type_of%@Primrec.of_equiv:=@Primrec.of_equiv
lemma A19:type_of%@List.singleton_sublist:=@List.singleton_sublist
lemma A20:type_of%@Option.map_eq_some_iff:=@Option.map_eq_some_iff
lemma A21:type_of%@List.mem_append_right:=@List.mem_append_right
lemma A22:type_of%@Primrec.list_cons:=@Primrec.list_cons
lemma A23:type_of%@Option.some.injEq:=@Option.some.injEq
lemma A24:type_of%@List.ext_getElem:=@List.ext_getElem
lemma A25:type_of%@List.map_nil:=@List.map_nil
lemma A26:type_of%@List.sublist_append_of_sublist_right:=@List.sublist_append_of_sublist_right
lemma A27:type_of%@Primrec.nat_mod:=@Primrec.nat_mod
lemma A28:type_of%@List.length_range:=@List.length_range
lemma A29:type_of%@Nat.mul_le_mul_right:=@Nat.mul_le_mul_right
lemma A30:type_of%@List.getElem?_append_right:=@List.getElem?_append_right
lemma A31:type_of%@List.getElem_range:=@List.getElem_range
lemma A32:type_of%@Prod.ext:=@Prod.ext
lemma A33:type_of%@Primrec.option_casesOn:=@Primrec.option_casesOn
lemma A34:type_of%@Nat.mod_lt:=@Nat.mod_lt
lemma A35:type_of%@Primrec.nat_div:=@Primrec.nat_div
lemma A36:type_of%@List.length_map:=@List.length_map
abbrev A40:=@DecidableEq
abbrev A41:=@Primcodable
lemma bg (n):(List.finRange n).map Fin.val=List.range n:=by
 apply A24<;>simp
namespace D2
inductive dk | left | stay | right
 deriving DecidableEq
structure wZ (A Q:Type) where
 state:Q
 bH:A
 aI:dk
 deriving DecidableEq
structure a9j (A Q:Type) where
 sE:A
 head:Option Q
 deriving DecidableEq
def eZ (d:Q→A→wZ A Q) (c:a9j A Q):=c.head.map fun q=>d q c.sE
def sV (i:wZ A Q) (d:dk):Option Q:=if i.aI=d then some i.state else none
def update (d:Q→A→wZ A Q) (l:Option (a9j A Q)) (c:a9j A Q) (r:Option (a9j A Q)):Option (a9j A Q):=
 match l.bind (eZ d),eZ d c,r.bind (eZ d) with
 | none,none,none=>some ⟨c.sE,none⟩
 | some a,none,none=>some ⟨c.sE,sV a .right⟩
 | none,none,some a=>some ⟨c.sE,sV a .left⟩
 | none,some a,none=>
   if (a.aI=.left∧l.isNone=true)∨(a.aI=.right∧r.isNone=true) then none
   else some ⟨a.bH,sV a .stay⟩
 | _,_,_=>none
def h8 (tape:ℕ→A) (p:ℕ) (q:Q) (x:ℕ):a9j A Q:=
 ⟨tape x,if x=p then some q else none⟩
def os (u0:ℕ→α) (x:ℕ):=if x=0 then none else some (u0 (x-1))
def kF (u0:ℕ→α) (w x:ℕ):=if x+1=w then none else some (u0 (x+1))
def oE (aI:dk) (w p:ℕ):Prop:=
 (aI=.left∧p=0)∨(aI=.right∧p+1=w)
instance (aI:dk) (w p:ℕ):Decidable (oE aI w p):=by unfold oE;infer_instance
def jS (aI:dk) (p:ℕ):ℕ:=
 match aI with | .left=>p-1 | .stay=>p | .right=>p+1
def y3 (tape:ℕ→A) (p:ℕ) (a:A) (x:ℕ):=if x=p then a else tape x
lemma lN (d:Q→A→wZ A Q) (tape:ℕ→A) (p:ℕ) (q:Q) (x:ℕ):eZ d (h8 tape p q x)=if x=p then some (d q (tape p)) else none:=by
 by_cases e:x=p<;>simp [eZ,h8,e]
lemma a3h (d:Q→A→wZ A Q) (tape:ℕ→A) (p:ℕ) (q:Q) (x:ℕ):(os (h8 tape p q) x).bind (eZ d)=if x=p+1 then some (d q (tape p)) else none:=by grind [os,lN]
lemma zI (d:Q→A→wZ A Q) (tape:ℕ→A) (p w:ℕ) (h:p < w) (q:Q) (x:ℕ):(kF (h8 tape p q) w x).bind (eZ d)=if x+1=p then some (d q (tape p)) else none:=by grind [kF,lN]
lemma wF (u0:ℕ→α) (x:ℕ):(os u0 x).isNone=true↔x=0:=by
 by_cases e:x=0<;>simp [os,e]
lemma uG (u0:ℕ→α) (w x:ℕ):(kF u0 w x).isNone=true↔x+1=w:=by
 by_cases e:x+1=w<;>simp [kF,e]
lemma a4g (d:Q→A→wZ A Q) (tape:ℕ→A) (w p:ℕ) (q:Q) (h:p < w):update d (os (h8 tape p q) p) (h8 tape p q p) (kF (h8 tape p q) w p)=none↔oE (d q (tape p)).aI w p:=by grind [a3h,lN,wF,uG,update,zI,oE]
lemma b7v (d:Q→A→wZ A Q) (tape:ℕ→A) (w p:ℕ) (q:Q) (k:p < w) (iG:¬oE (d q (tape p)).aI w p) (x:ℕ) (m:x < w):
   let i:=d q (tape p)
   update d (os (h8 tape p q) x) (h8 tape p q x) (kF (h8 tape p q) w x)=
     some (h8 (y3 tape p i.bH) (jS i.aI p) i.state x):=by
 dsimp only
 unfold update
 rw [a3h,zI _ _ _ _ k,lN]
 by_cases h:x=p
 · subst x
   simp only [if_neg (show p≠p+1 by omega),if_neg (show p+1≠p by omega)]
   change (if ((d q (tape p)).aI=.left∧(os (h8 tape p q) p).isNone=true)∨((d q (tape p)).aI=.right∧(kF (h8 tape p q) w p).isNone=true) then none else some (a9j.mk (d q (tape p)).bH (sV (d q (tape p)) .stay)))=_
   simp only [wF,uG]
   change (if oE (d q (tape p)).aI w p then _ else _)=_
   rw [if_neg iG]
   cases aI:(d q (tape p)).aI with
   | left=>
     let pos:p≠0:=by simpa [oE,aI] using iG
     simp [sV,aI,h8,y3,jS,show p≠p-1 by omega]
   | stay=>simp [sV,aI,h8,y3,jS]
   | right=>simp [sV,aI,h8,y3,jS]
 · by_cases l:x=p+1
   · let r:x+1≠p:=by omega
     simp only [if_pos l,if_neg h,if_neg r]
     cases aI:(d q (tape p)).aI<;>
       simp [sV,aI,h8,y3,jS,show x≠p-1 by omega,l,show p+1≠p-1 by omega]
   · by_cases r:x+1=p
     · simp only [if_neg l,if_neg h,if_pos r]
       cases aI:(d q (tape p)).aI<;>
         simp [sV,aI,h8,y3,jS,show x=p-1 by omega,show p-1≠p by omega,show p-1≠p+1 by omega]
     · simp only [if_neg l,if_neg h,if_neg r]
       cases aI:(d q (tape p)).aI<;>
         simp [h8,y3,jS,h,l,show x≠p-1 by omega]
end D2
namespace A0
abbrev d1 (α:Type):=J α
inductive m5 {α:Type} (s:α→α→Prop):α→α→Prop
 | refl (a):m5 s a a
 | aF {a b c}:m5 s a b→s b c→m5 s a c
namespace m5
lemma trans {s:α→α→Prop} (h:m5 s x y) (k:m5 s y z):m5 s x z:=by
 induction k with
 | refl=>exact h
 | aF _ step d=>exact .aF d step
lemma symm {s:α→α→Prop} (d:∀{x y},s x y→s y x) (h:m5 s x y):m5 s y x:=by
 induction h with
 | refl=>exact .refl _
 | aF _ step k=>exact (m5.aF (.refl _) (d step)).trans k
lemma y0 {s:α→α→Prop} {P:α→Prop} (h:m5 s x y) (d:P x) (step:∀{u v},s u v→P u→P v):P y:=by induction h<;>grind
end m5
section
variable {α : Type} [A40 α]
def g7 (r:ℕ) (u:(d1 α)):Prop:=∀a:α,u.count a≤r
structure eJ (α:Type) [A40 α] where
 r:ℕ
 step:d1 α→d1 α→Prop
 reverse:∀{u v},step u v→step v u
 cT:∀{u v},step u v→∀a,u.count a=v.count a
 n8:∀{u v},step u v→∀l t,g7 r (l++u++t)→
   step (l++u++t) (l++v++t)
variable (R : eJ α)
abbrev nA (T v:(d1 α)):=m5 R.step T v
def eO (u v:(d1 α)):=∃l t:d1 α,v=l++u++t
def cM (T u:(d1 α)):=∃v,nA R T v∧eO u v
lemma eN {u v:(d1 α)} (h:m5 R.step u v) (a):u.count a=v.count a:=by
 induction h with
 | refl=>rfl
 | aF _ step d=>exact d.trans (R.cT step a)
lemma sO {u v} (h:m5 R.step u v) (l t) (d:g7 R.r (l++u++t)):m5 R.step (l++u++t) (l++v++t):=by
 induction h with
 | refl=>exact .refl _
 | aF aE k m=>
   apply m5.aF m (R.n8 k l t ?_)
   intro a
   have eq:=eN R aE a
   have bound:=d a
   simp at*
   omega
lemma zM {T u v} (d:g7 R.r T) (h:m5 R.step u v) (l t):cM R T (l++u++t)↔cM R T (l++v++t):=by
 suffices f:∀{x y},m5 R.step x y→cM R T (l++x++t)→cM R T (l++y++t) from
   ⟨f h,f (h.symm R.reverse)⟩
 intro x y k3 ⟨variant,eR,left,right,eq⟩
 subst variant
 have bound:g7 R.r ((left++l)++x++(t++right)):=by
   intro a
   have e:=eN R eR a
   simp at*
   have:=d a
   omega
 let ext:=sO R k3 (left++l) (t++right) bound
 simp at eR ext ⊢
 exact⟨_,eR.trans ext,left,right,by simp⟩
lemma qN {T u} (d:g7 R.r T) (h:cM R T u):g7 R.r u:=by
 obtain⟨_,eR,l,t,rfl⟩:=h
 intro a
 let e:=eN R eR a
 let b:=d a
 simp at e
 omega
lemma b41 {T u v} (g:cM R T v) (f:eO u v):cM R T u:=by
 let ⟨w,k3,l,t,h⟩:=g
 let ⟨l',t',d⟩:=f
 exact⟨w,k3,l++l',t'++t,by simp [h,d]⟩
abbrev dm (α:Type):=Option (d1 α)
def fj:dm α→dm α→dm α
 | some u,some v=>some (u++v)
 | _,_=>none
def b43 (T:(d1 α)):dm α→Prop
 | none=>False
 | some u=>cM R T u
def Rel (T:(d1 α)) (x y:dm α):Prop:=
 (¬b43 R T x∧¬b43 R T y)∨
 ∃u v:(d1 α),x=some u∧y=some v∧cM R T u∧cM R T v∧m5 R.step u v
lemma a79 (T x):Rel R T x x:=by
 by_cases h:b43 R T x
 · cases x with
   | none=>exact h.elim
   | some u=>exact Or.inr ⟨u,u,rfl,rfl,h,h,.refl _⟩
 · exact Or.inl ⟨h,h⟩
lemma a6j {T x y}:Rel R T x y→Rel R T y x:=by
 rintro (⟨a,b⟩ | ⟨u,v,rfl,rfl,k,d,h⟩)
 · exact Or.inl ⟨b,a⟩
 · exact Or.inr ⟨v,u,rfl,rfl,d,k,h.symm R.reverse⟩
lemma nJ {T x y z}:Rel R T x y→Rel R T y z→Rel R T x z:=by
 rintro (⟨a,b⟩ | ⟨u,v,rfl,rfl,o,d,h⟩) k
 · rcases k with ⟨_,c⟩ | ⟨v,w,rfl,rfl,d,_,_⟩
   · exact Or.inl ⟨a,c⟩
   · exact (b d).elim
 · rcases k with ⟨b,_⟩ | ⟨v',w,e,rfl,_,m,h'⟩
   · exact (b d).elim
   · cases e
     exact Or.inr ⟨u,w,rfl,rfl,o,m,h.trans h'⟩
def b7s (T : (d1 α)) : Setoid (dm α) where
  r := Rel R T
  iseqv := ⟨a79 R T, a6j R, nJ R⟩
abbrev Q (T:(d1 α)):=Quotient (b7s R T)
def a52 (l t:d1 α):dm α→dm α
 | none=>none
 | some u=>some (l++u++t)
lemma zy {T x} (d:¬b43 R T x) (l t):¬b43 R T (a52 l t x):=by
 cases x with
 | none=>exact id
 | some u=>exact fun g=>d (b41 R g ⟨l,t,rfl⟩)
lemma a3l {T} (m:g7 R.r T) {x y} (h:Rel R T x y) (l t):Rel R T (a52 l t x) (a52 l t y):=by
 rcases h with ⟨a,b⟩ | ⟨u,v,rfl,rfl,_,_,k3⟩
 · exact Or.inl ⟨zy R a l t,zy R b l t⟩
 · let d:=zM R m k3 l t
   by_cases k:cM R T (l++u++t)
   · exact Or.inr ⟨_,_,rfl,rfl,k,d.mp k,sO R k3 l t (qN R m k)⟩
   · exact Or.inl ⟨k,fun o=>k (d.mpr o)⟩
lemma b7y {T} (d:g7 R.r T) {x y z t} (h:Rel R T x y) (k:Rel R T z t):Rel R T (fj x z) (fj y t):=by
 apply nJ R (y:=fj y z)
 · cases z with
   | none=>cases x<;>cases y<;>exact a79 R _ _
   | some w=>
     let e:=a3l R d h [] w
     cases x<;>cases y<;>exact e
 · cases y with
   | none=>exact a79 R _ _
   | some w=>
     let e:=a3l R d k w []
     cases z<;>cases t<;>simpa [a52,fj,X8] using e
def tH (T:(d1 α)) (x:dm α):Q R T:=Quotient.mk _ x
def mul {T:(d1 α)} (d:g7 R.r T) (x y:Q R T):Q R T:=
 Quotient.liftOn₂ x y (fun a b=>tH R T (fj a b))
  (fun _ _ _ _ h k=>Quotient.sound (b7y R d h k))
def zero (T:(d1 α)):Q R T:=tH R T none
def j4 (T u:(d1 α)):Q R T:=tH R T (some u)
lemma mul_assoc {T:(d1 α)} (d:g7 R.r T) (x y z:Q R T):mul R d (mul R d x y) z=mul R d x (mul R d y z):=by
 induction x using Quotient.inductionOn with | _ a=>
  induction y using Quotient.inductionOn with | _ b=>
   induction z using Quotient.inductionOn with | _ c=>
    apply Φ (tH R T)
    cases a<;>cases b<;>cases c<;>simp [fj]
lemma df {T} (d q):mul R d (j4 R T []) q=q∧mul R d q (j4 R T [])=q:=by
 refine Quotient.inductionOn
  (motive:=fun a:Q R T=>mul R d (j4 R T []) a=a∧mul R d a (j4 R T [])=a)
  q ?_
 intro a
 change tH R T (fj (some []) a)=tH R T a∧tH R T (fj a (some []))=tH R T a
 cases a<;>simp [fj,and_self]
lemma b0m {T} (d q):mul R d (zero R T) q=zero R T∧mul R d q (zero R T)=zero R T:=by
 induction q using Quotient.inductionOn with | _ a=>
  cases a<;>exact⟨rfl,rfl⟩
lemma dc {T u}:j4 R T u≠zero R T↔cM R T u:=by
 constructor
 · intro h
   by_cases o6:cM R T u
   · exact o6
   · exact (h (Quotient.sound (Or.inl ⟨o6,id⟩:Rel R T (some u) none))).elim
 · intro o6 eq
   let e:=Quotient.exact eq
   rcases e with ⟨d,_⟩ | ⟨_,_,_,e,_,_,_⟩
   · exact d o6
   · contradiction
lemma aJ {T u v} (g:cM R T u):j4 R T u=j4 R T v↔cM R T v∧m5 R.step u v:=by
 constructor
 · intro e
   let h:=Quotient.exact e
   rcases h with ⟨d,_⟩ | ⟨_,_,o,m,_,k,k3⟩
   · exact (d g).elim
   · cases o
     cases m
     exact⟨k,k3⟩
 · rintro⟨k,k3⟩
   exact Quotient.sound (Or.inr ⟨u,v,rfl,rfl,g,k,k3⟩:Rel R T (some u) (some v))
lemma z5 {T} (q) (d:q≠zero R T):∃u,cM R T u∧j4 R T u=q:=by
 induction q using Quotient.inductionOn with | _ a=>
   cases a with
   | none=>exact (d rfl).elim
   | some u=>exact⟨u,(dc R).mp d,rfl⟩
def eval {T:(d1 α)} (d:g7 R.r T) (a:β→Q R T):J β→Q R T
 | []=>j4 R T []
 | x::xs=>mul R d (a x) (eval d a xs)
lemma bV {T} (m a) (v:J β) (h) (d:∀x∈v,j4 R T (h x)=a x):eval R m a v=j4 R T (v.flatMap h):=by
 induction v with
 | nil=>rfl
 | cons x u k=>
   rw [eval,←d x (by simp),k (fun y o=>d y (by simp [o]))]
   rfl
lemma iA {T} (m a) (v:J β) (h) (k:∀x∈v,j4 R T (h x)=a x):eval R m a v≠zero R T↔∃d l t,nA R T d∧d=l++v.flatMap h++t:=by
 rw [bV R m a v h k,dc]
 constructor
 · rintro⟨z,k3,l,t,e⟩;exact⟨z,l,t,k3,e⟩
 · rintro⟨z,l,t,k3,e⟩;exact⟨z,k3,l,t,e⟩
lemma mw {T:(d1 α)} (d:g7 R.r T) (a:β→Q R T) (v:J β) (m:eval R d a v≠zero R T):∀x∈v,a x≠zero R T:=by
 induction v with
 | nil=>simp
 | cons y w o=>
   let z:a y≠zero R T:=fun h=>m (by rw [eval,h,(b0m R d _).1])
   let u:eval R d a w≠zero R T:=fun h=>m (by rw [eval,h,(b0m R d _).2])
   intro x k
   rcases U4.mp k with e | k
   · exact e▸z
   · exact o u x k
lemma b98 {T} (m a) (v:J β) (h) (k:∀x∈v,j4 R T (h x)=a x) (o:eval R m a v≠zero R T) (P:d1 α→Prop) (f8:P T) (one:∀{x y},R.step x y→P x→P y):∃d l t,nA R T d∧d=l++v.flatMap h++t∧P d:=by
 let ⟨z,l,t,k3,eq⟩:=(iA R m a v h k).mp o
 exact⟨z,l,t,k3,eq,k3.y0 f8 one⟩
end
end A0
namespace A6.e6
abbrev d1:=J ℕ
abbrev q4:=ℕ×ℕ
def c8 (n:ℕ→ℕ) (w:d1):ℕ→ℕ:=
 fun a=>n a+w.count a
def g9 (n:ℕ→ℕ):d1→J q4
 | []=>[]
 | a::w=>(a,n a)::g9 (c8 n [a]) w
def e9 (w:d1):=g9 (fun _=>0) w
lemma oI (n u v):c8 (c8 n u) v=c8 n (u++v):=by
 funext a
 simp [c8,Y4]
lemma w9 (n u v):g9 n (u++v)=g9 n u++g9 (c8 n u) v:=by
 induction u generalizing n with
 | nil=>
   let d:c8 n []=n:=by funext a;simp [c8]
   simp [g9,d]
 | cons a u h=>
   simp [g9,h]
   rw [oI]
   rfl
lemma qJ (n m) (u:d1) (w:u.Nodup) (k:∀a∈u,n a=m):g9 n u=u.map (fun a=>(a,m)):=by
 induction u generalizing n with
 | nil=>rfl
 | cons a u v=>
   let ⟨d,y2⟩:=W1.mp w
   simp only [g9,X4]
   rw [k a (by simp),v _ y2]
   intro b o
   let h:a≠b:=by intro eq;exact d (eq▸o)
   simp [c8,h,k b (by simp [o])]
structure y4 (m:ℕ) where
 aE:d1
 p:d1
 q:d1
 w7:d1
 dp:p.Nodup
 dq:q.Nodup
 bB:∀a∈p,a∉q
 vg:∀a∈p,aE.count a=m
 uV:∀a∈q,aE.count a=m
def aG {m:ℕ} (s:y4 m):=s.aE++(s.p++(s.q++s.w7))
def kB {m:ℕ} (s:y4 m):=s.aE++(s.q++(s.p++s.w7))
def rS (m:ℕ) (w:d1):J q4:=w.map (fun a=>(a,m))
lemma b47 {m} (s:y4 m):∃x v:J q4,e9 (aG s)=x++(rS m s.p++(rS m s.q++v))∧e9 (kB s)=x++(rS m s.q++(rS m s.p++v)):=by
 let n:=fun a=>s.aE.count a
 let w:c8 (fun _=>0) s.aE=n:=by funext a;simp [c8,n]
 let k:g9 n s.p=rS m s.p:=qJ _ _ _ s.dp s.vg
 let u:g9 n s.q=rS m s.q:=qJ _ _ _ s.dq s.uV
 let hp':g9 (c8 n s.q) s.p=rS m s.p:=by
   apply qJ _ _ _ s.dp
   intro a o
   simp [c8,U7.mpr (s.bB a o),n,s.vg a o]
 let hq':g9 (c8 n s.p) s.q=rS m s.q:=by
   apply qJ _ _ _ s.dq
   intro a o
   let h:a∉s.p:=fun k=>s.bB a k o
   simp [c8,U7.mpr h,n,s.uV a o]
 let d:c8 (c8 n s.p) s.q=c8 (c8 n s.q) s.p:=by
   funext a
   simp [c8,Nat.add_right_comm]
 refine⟨e9 s.aE,g9 (c8 (c8 n s.q) s.p) s.w7,?_,?_⟩
 · simp [e9,aG,w9,w]
   rw [k,hq',d]
 · simp [e9,kB,w9,w]
   rw [u,hp']
def a0 {α:Type} [A40 α] (keep w:J α):J α:=
 w.filter (fun e=>decide (e∈keep))
lemma f3 {α:Type} [A40 α] (d u v:J α):a0 d (u++v)=a0 d u++a0 d v:=Y5 ..
lemma cC {α:Type} [A40 α] (d w:J α) (h:∀a∈w,a∉d):a0 d w=[]:=by
 apply List.filter_eq_nil_iff.mpr
 simpa using h
lemma pZ {α:Type} [A40 α] (d k p q m:J α) (o:(∀a∈p,a∉d)∨(∀a∈q,a∉d)):a0 d (k++(p++(q++m)))=a0 d (k++(q++(p++m))):=by
 rcases o with h | h
 · simp [f3,cC d p h]
 · simp [f3,cC d q h]
lemma gT {m:ℕ} (s:y4 m) (d:J ℕ) (h:(∀a∈s.p,a∉d)∨(∀a∈s.q,a∉d)):a0 d (aG s)=a0 d (kB s):=
 pZ d _ _ _ _ h
lemma a42 {m:ℕ} (s:y4 m) (d:J q4) (k:(∀a∈s.p,(a,m)∉d)∨(∀a∈s.q,(a,m)∉d)):a0 d (e9 (aG s))=a0 d (e9 (kB s)):=by
 let ⟨o,u,h,h'⟩:=b47 s
 rw [h,h']
 apply pZ
 simpa [rS] using k
def ae (w:d1) (d:J q4):=d.Sublist (e9 w)
lemma mR {α:Type} [A40 α] (t w:J α):t.Sublist (a0 t w)↔t.Sublist w:=by
 constructor
 · intro h
   exact h.trans (Z0 ..)
 · intro h
   let k:=h.filter (fun x=>decide (x∈t))
   let d:t.filter (fun x=>decide (x∈t))=t:=by
     apply Y9.mpr
     simp
   rwa [d] at k
lemma oQ {m} (s:y4 m) (t) (d:(∀a∈s.p,(a,m)∉t)∨(∀a∈s.q,(a,m)∉t)):ae (aG s) t↔ae (kB s) t:=by
 unfold ae
 rw [←mR t (e9 (aG s)),←mR t (e9 (kB s)),a42 s t d]
lemma zY {m:ℕ} (s:y4 m) (t:J q4) (h:∀e∈t,e.2≠m):ae (aG s) t↔ae (kB s) t:=by
 apply oQ
 left
 exact fun a _ d=>h (a,m) d rfl
lemma a4q {m} (s:y4 m) (a2 i j) (e:q4) (u:i≠m) (o:j≠m):ae (aG s) [(a2,i),e,(a2,j)]↔ae (kB s) [(a2,i),e,(a2,j)]:=by
 apply oQ
 by_cases h:e.1∈s.p
 · right
   intro a k
   let d:(a,m)≠e:=by
     intro eq
     have:a=e.1:=Φ Prod.fst eq
     exact s.bB e.1 h (this▸k)
   simp [d,V2 u,V2 o]
 · grind
def j2 (i:ℕ):Prop:=
 i=0∨i=1∨i=3∨i=5∨i=7∨i=9∨i=11
def f2 (w:d1) (a2 i a:ℕ):Prop:=
 ∃j,ae w [(a2,i),(a,j),(a2,i+1)]
def pair (a b:ℕ) (c5:Z):d1:=if c5 then [b,a] else [a,b]
def f6 (a b:ℕ) (b5:J Z):d1:=
 [a,a,b,a,b,b]++(List.replicate 5 [a,b,a,b]).flatten++
  b5.flatMap (pair a b)++[a,b]
def d5 (a b:ℕ) (b5:J Z) (c5:Z):d1:=
 f6 a b b5++(pair a b c5++[a,b])
def be (w:d1) (a b:ℕ) (b5:J Z):Prop:=
 ∃c5,a0 [a,b] w=d5 a b b5 c5
lemma b95 (a b) (b5:J Z):(b5.flatMap (pair a b)).length=2*b5.length:=by induction b5<;>grind [pair]
lemma dH (a b) (b5:J Z):(f6 a b b5).length=2*(14+b5.length):=by
 unfold f6
 simp only [Z1,b95]
 change 6+20+(2*b5.length)+2=_
 omega
lemma jm (a b) (d:a≠b) (w:d1):(a0 [a,b] w).length=w.count a+w.count b:=by induction w<;>grind [a0]
lemma pB (a b:ℕ) (w:d1) (y:w.Nodup) (o:a∈w) (m:b∉w):a0 [a,b] w=[a]:=by
 induction w with
 | nil=>simp at o
 | cons c w z=>
   let ⟨u,ε⟩:=W1.mp y
   by_cases k:c=a
   · subst c
     let d:a0 [a,b] w=[]:=by
       apply cC
       intro x v
       simp [or_false,not_or]
       exact⟨fun e=>u (e▸v),fun e=>m (by simp [e▸v])⟩
     simpa [a0,A11] using Φ (List.cons a) d
   · grind [a0]
lemma v7 (a b:ℕ) (w:d1):a0 [b,a] w=a0 [a,b] w:=by
 unfold a0
 apply Y2
 intro x _
 simp [or_comm]
lemma zl (a b) (k m o2 tail:d1) (u:k.length=o2.length) (c5):(∃b',k++(pair a b c5++m)=o2++(pair a b b'++tail))→(∃b',k++(pair a b (!c5)++m)=o2++(pair a b b'++tail)):=by
 rintro⟨iL,h⟩
 have o:=by
   simpa [u] using (Φ (List.take k.length) h)
 subst o2
 let d:=by
   let w:=Φ (List.drop 2) (List.append_cancel_left h)
   cases c5<;>cases iL<;>simpa [pair] using w
 exact⟨!c5,by rw [d]⟩
lemma zU {m:ℕ} (s:y4 m) (a b:ℕ) (b5:J Z) (η:a≠b) (ξ:m=14+b5.length):be (aG s) a b b5→be (kB s) a b b5:=by
 let d:=[a,b]
 by_cases μ:∀x∈s.p,x∉d
 · grind [be,gT]
 by_cases y:∀x∈s.q,x∉d
 · grind [be,gT]
 let ut:(a∈s.p∧b∈s.q)∨(b∈s.p∧a∈s.q):=by
   by_cases o:a∈s.p
   · left
     refine⟨o,?_⟩
     apply T6
     intro k
     apply y
     intro x h
     simp only [d,U4,V7,or_false,not_or]
     exact⟨fun eq=>s.bB a o (eq▸h),fun eq=>k (eq▸h)⟩
   · let w:b∈s.p:=by
       apply T6
       intro k
       apply μ
       intro x h
       simp only [d,U4,V7,or_false,not_or]
       exact⟨fun eq=>o (eq▸h),fun eq=>k (eq▸h)⟩
     right
     refine⟨w,?_⟩
     apply T6
     intro ζ
     apply y
     intro x h
     simp only [d,U4,V7,or_false,not_or]
     exact⟨fun eq=>ζ (eq▸h),fun eq=>s.bB b w (eq▸h)⟩
 obtain⟨c5,z,ι,ν,π⟩:
     ∃c5:Z,a0 [a,b] s.p++a0 [a,b] s.q=pair a b c5∧
       a0 [a,b] s.q++a0 [a,b] s.p=pair a b (!c5)∧
       s.aE.count a=m∧s.aE.count b=m:=by
   rcases ut with ⟨v,ε⟩ | ⟨u,θ⟩
   · let p':=pB a b s.p s.dp v (fun u=>s.bB b u ε)
     let q':=pB b a s.q s.dq ε (s.bB a v)
     rw [v7] at q'
     exact⟨false,by rw [p',q'];rfl,by rw [p',q'];rfl,s.vg a v,s.uV b ε⟩
   · let p':=pB b a s.p s.dp u (fun v=>s.bB a v θ)
     rw [v7] at p'
     let q':=pB a b s.q s.dq θ (s.bB b u)
     exact⟨true,by rw [p',q'];rfl,by rw [p',q'];rfl,s.uV a θ,s.vg b u⟩
 let κ:(a0 [a,b] s.aE).length=(f6 a b b5).length:=by
   rw [jm a b η,ν,π,ξ,dH];omega
 unfold be aG kB d5
 simp only [f3]
 rw [←T7 (a0 [a,b] s.p),z,←T7 (a0 [a,b] s.q),ι]
 exact zl a b _ _ _ _ κ c5
end A6.e6
section
namespace A1
universe u
variable {α : Type u} [A40 α]
def g7 (r:ℕ) (w:J α):Prop:=∀a,w.count a≤r
def v5 (b:Z):J Z:=[b,!b]
def r2 (b5:J Z):J Z:=
 (List.replicate 5 [false,true,false,true]).flatten++b5.flatMap v5++v5 false
structure d7 (α:Type u) where
 kU:α
 tY:J α
 uT:J α
 qR:α
 b5:J Z
 b1:J (J α×Z)
 j9:J α
 o3:J α
 p8:J α
namespace d7
variable (f : d7 α)
def p:=f.kU::f.tY
def q:=f.uT++[f.qR]
def pair (b:Z):=if b then f.q++f.p else f.p++f.q
def j6:=f.p++f.p++f.q++f.p++f.q++f.q
def fD:=f.b1.flatMap fun e=>e.1++(if e.2 then f.q else f.p)
def r8 (b:Z):=f.j6++f.fD++f.j9++f.pair b++
 f.o3++f.p++f.p8++f.q
def c4 (r:ℕ) (Allowed:J Z→Prop) (Mark:α→α→Prop):Prop:=
 r=16+f.b5.length∧Allowed f.b5∧f.b1.map Prod.snd=r2 f.b5∧
 f.p.Nodup∧f.q.Nodup∧(∀a∈f.p,a∉f.q)∧
 (∀a∈f.p,∀b∈f.q,¬Mark a b∧¬Mark b a)∧
 (∀a,a∈f.p∨a∈f.q→(f.r8 false).count a=r)
lemma hL (a b):(f.r8 b).count a=(f.r8 (!b)).count a:=by
 cases b<;>simp [r8,pair]<;>omega
omit [A40 α] in
lemma b6x (b):∃tail,f.r8 b=f.kU::tail:=by
 simp [r8,j6,p]
lemma a43 (b5:J Z) (d2):(b5.flatMap v5).count d2=b5.length:=by
 induction b5 with
 | nil=>rfl
 | cons b d h=>
   cases b<;>cases d2<;>simp_all [v5]
lemma a2n (b5:J Z) (d2):(r2 b5).count d2=11+b5.length:=by
 cases d2<;>simp [r2,a43,v5,X5,W9]<;>omega
lemma vG (p q a d2) (h:1≤(if d2 then q else p).count a) (d:J (J α×Z)):(d.map Prod.snd).count d2≤(d.flatMap fun e=>e.1++(if e.2 then q else p)).count a:=by induction d<;>grind [V1]
lemma uR {r} (z:r=16+f.b5.length) (d:f.b1.map Prod.snd=r2 f.b5) (c5 l t) (v:g7 r (l++f.r8 c5++t)) (a) (w:a∈f.p∨a∈f.q):(l++f.j6++f.fD++f.j9).count a=14+f.b5.length:=by
 let k:=v a
 let m:1≤f.p.count a∨1≤f.q.count a:=w.imp U5.mpr U5.mpr
 let y:11+f.b5.length≤f.fD.count a:=by
   rcases m with u | o
   · let h:=vG f.p f.q a false (by simpa using u) f.b1
     simpa [d,a2n,fD] using h
   · let h:=vG f.p f.q a true (by simpa using o) f.b1
     simpa [d,a2n,fD] using h
 let x:3≤f.j6.count a:=by simp [j6];omega
 let ε:1≤(f.pair c5).count a:=by cases c5<;>simp [pair]<;>omega
 simp [r8] at k ⊢
 omega
lemma a8p {r} {Allowed:J Z→Prop} {Mark:α→α→Prop} (d:f.c4 r Allowed Mark) (c5 l t) (h:g7 r (l++f.r8 c5++t)) (a) (k:a∈f.p∨a∈f.q):(l++f.j6++f.fD++f.j9).count a=14+f.b5.length:=f.uR d.1 d.2.2.1 c5 l t h a k
lemma wx {r} (v:r=16+f.b5.length) (h:f.b1.map Prod.snd=r2 f.b5) (c5 l t) (k:g7 r (l++f.r8 c5++t)) (a) (m:a∈f.p∨a∈f.q):(f.r8 false).count a=r:=by
 let hc':g7 r ([]++f.r8 false++[]):=by
   intro z
   have w:=k z
   have o:(f.r8 c5).count z=(f.r8 false).count z:=by
     cases c5 with
     | false=>rfl
     | true=>exact f.hL z true
   simp [o] at*
   omega
 let d:=f.uR v h false [] [] hc' a m
 let bound:=hc' a
 let u:1≤f.p.count a∨1≤f.q.count a:=
   m.imp U5.mpr U5.mpr
 simp at d bound
 simp [r8,pair] at d bound ⊢
 omega
lemma dG {r} {Allowed:J Z→Prop} {Mark:α→α→Prop} (k:r=16+f.b5.length) (v:Allowed f.b5) (o8:f.b1.map Prod.snd=r2 f.b5) (u:f.p.Nodup) (m:f.q.Nodup) (h:∀a∈f.p,a∉f.q) (d:∀a∈f.p,∀b∈f.q,¬Mark a b∧¬Mark b a) (c5 l t) (o:g7 r (l++f.r8 c5++t)):f.c4 r Allowed Mark:=
 ⟨k,v,o8,u,m,h,d,f.wx k o8 c5 l t o⟩
def mo (b5:J Z) (c5:Z):J Z:=
 [false,false,true,false,true,true]++r2 b5++v5 c5++v5 false
def bY (x y:α) (b5:J Z) (c5:Z):J α:=
 (mo b5 c5).map (fun b=>if b then y else x)
omit [A40 α] in
lemma b2j (p q) {x y} (h:x∈p) (k:y∈q) (d:J (J α×Z)):((d.map Prod.snd).map (fun b=>if b then y else x)).Sublist (d.flatMap fun e=>e.1++if e.2 then q else p):=by
 induction d with
 | nil=>exact .slnil
 | cons e d m=>
   let ⟨w,b⟩:=e
   let one:[if b then y else x].Sublist (w++(if b then q else p)):=by
     apply A26
     cases b<;>simp [h,k]
   exact one.append m
omit [A40 α] in
lemma a96 (c5 x y) (v:x∈f.p) (w:y∈f.q) (o8:f.b1.map Prod.snd=r2 f.b5):(bY x y f.b5 c5).Sublist (f.r8 c5):=by
 let k:=A19.mpr v
 let m:=A19.mpr w
 let z:=((((k.append k).append m).append k).append m).append m
 let u:=b2j f.p f.q v w f.b1
 rw [o8] at u
 let d:((v5 c5).map (fun b=>if b then y else x)).Sublist (f.pair c5):=by
   cases c5 with
   | false=>exact k.append m
   | true=>exact m.append k
 let o:=(z.append u).append (List.nil_sublist f.j9)
 let h:=(((((o.append d).append (List.nil_sublist f.o3)).append k).append
   (List.nil_sublist f.p8)).append m)
 simpa [bY,mo,r8,j6,A06,X8,v5,X4,A25,V1,if_false,if_true,T7,X0,W0,fD,A05] using h
omit [A40 α] in
lemma a8b (x y:α) (b5:J Z) (c5:Z):(bY x y b5 c5).length=2*(16+b5.length):=by
 let d:(b5.flatMap v5).length=2*b5.length:=by
   induction b5 with
   | nil=>rfl
   | cons b t h=>simp [v5,h];omega
 simp [bY,mo,r2,v5,W9,d]
 omega
lemma a9s (x y) (w:J α):(w.filter (fun a=>decide (a=x∨a=y))).length≤w.count x+w.count y:=by induction w<;>grind [T5]
lemma kZ {r} {Allowed:J Z→Prop} {Mark:α→α→Prop} (u:f.c4 r Allowed Mark) (c5 l t) (o:g7 r (l++f.r8 c5++t)) (x y) (v:x∈f.p) (w:y∈f.q):(l++f.r8 c5++t).filter (fun a=>decide (a=x∨a=y))=bY x y f.b5 c5:=by
 let tr':(bY x y f.b5 c5).Sublist (l++f.r8 c5++t):=
   List.sublist_append_of_sublist_left (A26 (f.a96 c5 x y v w u.2.2.1))
 let d:=fun (a:α)=>decide (a=x∨a=y)
 let k:(bY x y f.b5 c5).filter d=bY x y f.b5 c5:=by
   apply Y9.mpr
   intro a z
   obtain⟨b,_,rfl⟩:=U2.mp z
   cases b<;>simp [d]
 let m:=tr'.filter d
 rw [k] at m
 apply Eq.symm
 apply m.eq_of_length_le
 let h:=a9s x y (l++f.r8 c5++t)
 let ζ:=o x
 let ε:=o y
 let η:=u.1
 change ((l++f.r8 c5++t).filter (fun a=>decide (a=x∨a=y))).length≤_
 rw [a8b]
 omega
end d7
def y4 (r:ℕ) (Allowed:J Z→Prop) (Mark:α→α→Prop) (u v:J α):Prop:=
 ∃(f:d7 α) (b:Z) (l t:J α),
  f.c4 r Allowed Mark∧u=l++f.r8 b++t∧
  v=l++f.r8 (!b)++t∧g7 r u
variable {r : Nat} {Allowed : List Bool → Prop} {Mark : α → α → Prop} {u v : List α}
namespace y4
lemma count_eq (h:y4 r Allowed Mark u v) (a):u.count a=v.count a:=by
 let ⟨f,b,l,t,_,d,k,_⟩:=h
 rw [d,k]
 simp [f.hL a b]
lemma c2x (h:y4 r Allowed Mark u v):g7 r u:=by
 let ⟨_,_,_,_,_,_,_,d⟩:=h
 exact d
lemma vT (h:y4 r Allowed Mark u v):g7 r v:=by
 intro a
 rw [←h.count_eq]
 exact h.c2x a
lemma symm (h:y4 r Allowed Mark u v):y4 r Allowed Mark v u:=by
 let k:=h.vT
 let ⟨f,b,l,t,o,d,m,_⟩:=h
 exact⟨f,!b,l,t,o,m,by simpa using d,k⟩
lemma xl (h:y4 r Allowed Mark u v) (l t) (k:g7 r (l++u++t)):y4 r Allowed Mark (l++u++t) (l++v++t):=by
 let ⟨f,b,i,j,o,d,m,_⟩:=h
 refine⟨f,b,l++i,j++t,o,?_,?_,k⟩<;>simp [d,m]
end y4
end A1
end
namespace A5
abbrev d1:=J ℕ
def gh (a:ℕ):d1→ℕ
 | []=>0
 | b::w=>(if a=b then 1 else 0)+gh a w
def b9 (r:ℕ) (w:d1):Prop:=∀a,gh a w≤r
def gI (x y:ℕ) (left right:Option ℕ):ℕ:=
 if left=some x∧right=some y then 1 else 0
def d8 (x y:ℕ):d1→ℕ
 | []=>0
 | a::w=>gI x y (some a) w.head?+d8 x y w
def l3 (r:ℕ) (w:d1) (x y:ℕ):Prop:=d8 x y w=r
lemma xV (a u v):gh a (u++v)=gh a u+gh a v:=by induction u<;>grind [gh,Y4]
lemma r6 (x y) (u v:d1):d8 x y (u++v)=d8 x y u+d8 x y v+gI x y u.getLast? v.head?:=by
 induction u with
 | nil=>simp [d8,gI]
 | cons a u d=>
   cases u with
   | nil=>simp [d8,gI,X5]
   | cons b w=>
     change gI x y (some a) (some b)+d8 x y ((b::w)++v)=_
     rw [d]
     simp [d8,List.getLast?_cons_cons,Z3,X5]
lemma ce (x y z) (d:y≠z) (w):d8 x y w+d8 x z w≤gh x w:=by
 induction w with
 | nil=>simp [d8,gh]
 | cons a w h=>
   simp [d8,gh]
   unfold gI
   split<;>split<;>split<;>simp_all<;>omega
lemma kj (x z y) (d:x≠z) (w:d1):d8 x y w+d8 z y w≤gh y w.tail:=by
 induction w with
 | nil=>simp [d8,gh]
 | cons a w h=>
   cases w with
   | nil=>simp [d8,gI,gh]
   | cons b w=>
     change gI x y (some a) (some b)+d8 x y (b::w)+
       (gI z y (some a) (some b)+d8 z y (b::w))≤gh y (b::w)
     simp [List.tail_cons] at h
     simp [gh]
     unfold gI
     split<;>split<;>split<;>simp_all<;>omega
lemma gP (a) (w:d1):gh a w.tail≤gh a w:=by
 cases w<;>simp [gh]
def eO (u w:d1):Prop:=∃l t,w=l++u++t
lemma rQ (x y) {u w} (d:eO u w) (h:0 < d8 x y u):0 < d8 x y w:=by
 obtain⟨l,t,rfl⟩:=d
 rw [r6,r6]
 omega
def fX (p q:d1):=p++p++q++p++q++q
lemma xu {p q w:d1} {i j s t} (d:eO (fX p q) w) (k:p.head?=some i) (h:q.head?=some j) (m:p.getLast?=some s) (eq:q.getLast?=some t):0 < d8 s i w∧0 < d8 s j w∧0 < d8 t i w∧0 < d8 t j w:=by
 let u:p≠[]:=by intro e;simp [e] at k
 let o:q≠[]:=by intro e;simp [e] at h
 refine⟨rQ _ _ d ?_,rQ _ _ d ?_,rQ _ _ d ?_,rQ _ _ d ?_⟩<;>
   simp [fX,r6,m,eq,k,h]<;>
   simp [gI]
lemma b11 {p q w:d1} {i j s t x y r} (ζ:b9 r w) (ξ:eO (fX p q) w) (μ:p.head?=some i) (ι:q.head?=some j) (π:p.getLast?=some s) (eq:q.getLast?=some t) (θ:i≠j) (η:s≠t) (k:l3 r w x y):x≠s∧x≠t∧y≠i∧y≠j:=by
 let ⟨v,u,ε,o⟩:=xu ξ μ ι π eq
 have m (a:ℕ) (hai:0 < d8 a i w) (haj:0 < d8 a j w):x≠a:=by
   intro h;subst a
   by_cases ν:y=i
   · subst y
     let b:=ce x i j θ w
     let c:=ζ x
     unfold l3 at k
     omega
   · let b:=ce x y i ν w
     let c:=ζ x
     unfold l3 at k
     omega
 have z (a:ℕ) (hsa:0 < d8 s a w) (hta:0 < d8 t a w):y≠a:=by
   intro h;subst a
   by_cases κ:x=s
   · grind
   · let b:=kj x s y κ w
     let c:=ζ y
     let d:=gP y w
     unfold l3 at k
     omega
 exact⟨m s v u,m t ε o,z i v ε,z j u o⟩
lemma sQ {p q:d1} {i j s t x y} (l u) (v:p.head?=some i) (d:q.head?=some j) (z:p.getLast?=some s) (eq:q.getLast?=some t) (h:x≠s∧x≠t∧y≠i∧y≠j):d8 x y (l++p++q++u)=d8 x y (l++q++p++u):=by
 let ⟨w,o,m,k⟩:=h
 simp [r6,z,eq,v,d]
 simp [gI,V2 w,V2 o,V2 m,V2 k]
 omega
lemma a0v {p q:d1} {i j s t r:ℕ} (l u) (o:p.head?=some i) (m:q.head?=some j) (v:p.getLast?=some s) (eq:q.getLast?=some t) (k:i≠j) (d:s≠t) (w:b9 r (l++p++q++u)) (ζ:eO (fX p q) (l++p++q++u)) (ε:eO (fX p q) (l++q++p++u)) (x y):l3 r (l++p++q++u) x y↔l3 r (l++q++p++u) x y:=by
 let z:b9 r (l++q++p++u):=by
   intro a
   let b:=w a
   simp [xV] at b ⊢
   omega
 constructor
 · intro h
   let o6:=b11 w ζ o m v eq k d h
   exact (sQ l u o m v eq o6).s.trans h
 · intro h
   exact (sQ l u o m v eq (b11 z ε o m v eq k d h)).trans h
inductive y9 (iM:ℕ→ℕ→Prop):ℕ→ℕ→Prop where
 | refl (x):y9 iM x x
 | n8 {x y z}:y9 iM x y→(iM y z∨iM z y)→y9 iM x z
def n4 (r:ℕ) (w:d1) (x y:ℕ):Prop:=
 gh x w=r∧gh y w=r∧y9 (l3 r w) x y
lemma b6z {r x y w u} (f:eO u w) (k:b9 r w) (h:l3 r u x y):l3 r w x y:=by
 let bound:=ce x y (y+1) (by omega) w
 let d:=k x
 obtain⟨l,t,rfl⟩:=f
 unfold l3 at*
 rw [r6,r6] at bound ⊢
 omega
lemma b01 {e d:ℕ→ℕ→Prop} {a b} (h:∀x y,e x y→d x y) (j:y9 e a b):y9 d a b:=by
 induction j with
 | refl=>exact .refl _
 | n8 x9 last k=>
   exact .n8 k (last.imp (h _ _) (h _ _))
lemma qW {r x y w u} (f:eO u w) (d:b9 r w) (h:n4 r u x y):n4 r w x y:=by
 let ⟨v,z,m⟩:=h
 refine⟨?_,?_,b01 (fun _ _ o=>b6z f d o) m⟩
 all_goals
   obtain⟨l,t,rfl⟩:=f
   let k:=d x
   let by':=d y
   simp [xV] at k by' ⊢
   omega
end A5
section
universe u v
variable {α : Type u} {β : Type v} [A40 α] [A40 β]
lemma eV (h:α→J β) (w:J α) (x:α) (s:β):(w.flatMap h).count s=w.count x*(h x).count s+((w.filter (fun a=>decide (a≠x))).flatMap h).count s:=by induction w<;>grind [Nat.add_mul,X5,Y4,Z3]
lemma aL (h:α→J β) (w:J α) (x:α) (s:β) (r:ℕ) (ε:0 < r) (v:w.count x=r) (mem:s∈h x) (bound:(w.flatMap h).count s≤r):(h x).count s=1∧(∀y∈w,y≠x→s∉h y)∧(w.flatMap h).count s=r:=by
 let k:=eV h w x s
 rw [v] at k
 let pos:=U5.mpr mem
 let one:(h x).count s=1:=by
   apply T6
   intro o
   let two:2≤(h x).count s:=by omega
   let u:=A17 r two
   rw [Nat.mul_two] at u
   omega
 rw [one,Nat.mul_one] at k
 let none:s∉(w.filter (fun a=>decide (a≠x))).flatMap h:=
   U7.mp (by omega)
 refine⟨one,?_,by omega⟩
 intro y z m d
 apply none
 exact U1.mpr ⟨y,W2.mpr ⟨z,by simpa using m⟩,d⟩
lemma ql (h:α→J β) (w u:J α) (x:α) (s:β) (d:∀y∈u,y∈w) (single:(h x).count s=1) (aL:∀y∈w,y≠x→s∉h y):(u.flatMap h).count s=u.count x:=by
 induction u with
 | nil=>simp
 | cons a u m=>
   let y2:=m (fun y k=>d y (by simp [k]))
   by_cases eq:a=x
   · subst a;simp [single,y2,X5]
   · grind
lemma uv (h:α→J β) (U L I R:J α) (x:α) (s:β) (p q:J β) (r:ℕ) (rW:U=L++[x]++I++[x]++R) (k:x∉I) (fK:h x=p++[s]++q) (hQ:U.count x=r) (m:(U.flatMap h).count s≤r):(∀y∈U,y≠x→s∉h y)∧s∉p∧s∉q∧s∉q++I.flatMap h++p∧U.flatMap h=(L.flatMap h++p)++[s]++(q++I.flatMap h++p)++[s]++(q++R.flatMap h)∧(L.flatMap h++p).count s=L.count x∧(U.flatMap h).count s=r:=by
 let ζ:0 < r:=by
   rw [←hQ]
   exact U5.mpr (by simp [rW])
 let ε:s∈h x:=by simp [fK]
 let ⟨single,d,b2u⟩:=aL h U x s r ζ hQ ε m
 let single':=single
 simp [fK] at single'
 let u:s∉p:=U7.mp (by omega)
 let w:s∉q:=U7.mp (by omega)
 let o:=ql h U I x s
   (fun y v=>by simp [rW,v]) single d
 let z:=U7.mp (o.trans (U7.mpr k))
 let left:=ql h U L x s (fun y v=>by simp [rW,v]) single d
 exact⟨d,u,w,by simp [u,w,z],by simp [rW,fK],
   by simp [left,U7.mpr u],b2u⟩
omit [A40 α] [A40 β] in
lemma zG (h:α→J β) (I:J α) (x:α) (s t:β) (p q:J β) (fK:h x=p++[s]++q) (f2:t∈q++I.flatMap h++p) (kV:t∉h x):∃y∈I,t∈h y:=by
 let d:=kV
 grind
lemma zg (F left right:J β) (s r) (hQ:F.count s=r) (lh:(left++F++right).count s≤r):s∉left∧s∉right:=by grind
end
section
namespace L8
open Turing Turing.PartrecToTM2
def pos:J Z→PosNum
 | []=>.one
 | true::xs=>.bit1 (pos xs)
 | false::xs=>.bit0 (pos xs)
def sC (d:J Z):ℕ:=pos d.reverse
def s0:Z→Γ' | false=>.bit0 | true=>.bit1
lemma c6d (d:J Z):trPosNum (pos d)=d.map s0++[.bit1]:=by
 induction d with
 | nil=>rfl
 | cons b d h=>cases b<;>simp [pos,trPosNum,s0,h]
lemma c39 (d:J Z):(trList [sC d]).reverse=.cons::.bit1::d.map s0:=by
 simp [sC,trNat,trNum,c6d,←List.map_reverse]
lemma a8l:Function.Injective pos:=by
 intro d
 induction d with
 | nil=>rintro (_|⟨_ | _,_⟩) h<;>simp [pos] at*
 | cons b d k=>
   rintro (_ | ⟨c,m⟩) h
   · cases b<;>simp [pos] at h
   · cases b<;>cases c<;>simp [pos] at h ⊢<;>exact k h
lemma a7y:Function.Injective sC:=by
 intro x y h
 let d:=Φ (fun n:ℕ=>(n:Num)) h
 simp [sC,Num.pos.injEq] at d
 simpa using Φ List.reverse (a8l d)
def op (b:Z) (n:ℕ):=if b=true then (n+n)+1 else n+n
lemma c2e (d:J Z):(pos d:ℕ)=d.foldr op 1:=by
 induction d with
 | nil=>rfl
 | cons b d h=>cases b<;>simp [pos,op,List.foldr,PosNum.cast_bit0,PosNum.cast_bit1,h]
lemma b15:O sC:=by
 let h:=by
   exact W6 (Ψ Δ A39)
     (S5 (S5 Θ Θ) A38)
     (S5 Θ Θ)
 exact (A02 Primrec.list_reverse A38 (h.c Θ).to₂).q
   fun d=>(c2e d.reverse).s
def vY (n:ℕ):=(Encodable.decode (α:=J Z) n).getD []
def a7v (z n:ℕ):Option (J Z):=
 if sC (vY n)=z then some (vY n) else none
lemma b7r:Primrec₂ a7v:=by
 let h:O vY:=S8 Primrec.decode A43
 exact (W6 (Ψ (b15.c (h.c Θ)) Δ) (S7 (h.c Θ)) A44).to₂
lemma c19 (x):x∈Nat.rfindOpt (a7v (sC x)):=by
 let m:a7v (sC x) (Encodable.encode x)=some x:=by simp [a7v,vY]
 let h:=Part.get_mem (Nat.rfindOpt_dom.mpr ⟨_,x,m⟩)
 let ⟨n,k⟩:=Nat.rfindOpt_spec h
 unfold a7v at k
 split at k
 next ht=>exact Eq.mp (Φ (fun b=>b∈Nat.rfindOpt (a7v (sC x))) ((W7 k).s.trans (a7y ht))) h
 next=>contradiction
lemma aB {f} (k:Computable f):∃c:ToPartrec.Code,∀x,[sC (f x)]∈c.eval [sC x]:=by
 let F:ℕ→. ℕ:=fun n=>(Nat.rfindOpt (a7v n)).map (fun x=>sC (f x))
 let h:=(Partrec.rfindOpt b7r.to_comp).map (((b15.to_comp.c k).c Computable.snd).to₂)
 let ⟨c,d⟩:=ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr h)
 refine⟨c,fun x=>?_⟩
 let v:List.Vector ℕ 1:=⟨[sC x],rfl⟩
 rw [show c.eval [sC x]=_ from d v]
 exact (Part.mem_map_iff _).mpr ⟨_,(Part.mem_map_iff _).mpr ⟨_,c19 x,rfl⟩,rfl⟩
end L8
end
section
namespace N7
open Turing
variable {K : Type} {G : K → Type} {L V : Type} [A40 K]
abbrev iS:=TM2to1.Γ' K G
def iG:TM1.Stmt (iS (G:=G)) L V→Prop
 | .move _ s | .load _ s=>iG s
 | .write w s=>(∀a v,(w a v).1=a.1)∧iG s
 | .branch _ p q=>iG p∧iG q
 | .goto _ | .halt=>True
omit [A40 K] in
lemma wK (s:TM2.Stmt G L V):iG (TM2to1.trNormal s):=by
 induction s<;>simp_all [TM2to1.trNormal,iG]
lemma c4v (M:L→TM2.Stmt G L V) (q):iG (TM2to1.tr M q):=by
 cases q with
 | normal=>exact wK _
 | ret=>exact⟨wK _,True.intro⟩
 | go k s q=>cases s<;>simp [TM2to1.tr,TM2to1.trStAct,iG]
variable [Inhabited L] [Inhabited V]
variable (M : L → TM1.Stmt (iS (G := G)) L V)
def nL (q:TM1to0.Λ' M):=∀p∈q.1,iG p
def rh (a:iS (G:=G)):TM0.Stmt (iS (G:=G))→Prop
 | .move _=>True
 | .write b=>b.1=a.1
variable (hm : ∀ l, iG (M l))
include hm
omit [A40 K] [Inhabited L] [Inhabited V] in
lemma a8i (a:iS (G:=G)) (p:TM1.Stmt (iS (G:=G)) L V)
   (d:iG p) (v):
   nL M (TM1to0.trAux M a p v).1∧rh a (TM1to0.trAux M a p v).2:=by
 induction p generalizing v with
 | move _ q=>simpa [TM1to0.trAux,nL,rh,iG] using d
 | write w q=>exact⟨fun _ h=>W7 h▸d.2,d.1 _ _⟩
 | load _ _ k=>exact k d _
 | branch b p q ih₁ ih₂=>
   cases e:b a v<;>simp [TM1to0.trAux,e,cond]<;>first | exact ih₁ d.1 v | exact ih₂ d.2 v
 | goto l=>simpa [TM1to0.trAux,nL,rh] using hm (l a v)
 | halt=>simp [TM1to0.trAux,nL,rh]
omit [A40 K] in
lemma c56 {S:Finset (TM1to0.Λ' M)} (m:TM0.Supports (TM1to0.tr M) ↑S):∃U:Finset (TM1to0.Λ' M),TM0.Supports (TM1to0.tr M) ↑U∧∀q∈U,∀a q' b,(TM1to0.tr M) q a=some (q',.write b)→b.1=a.1:=by
 classical
 refine⟨S.filter (nL M),⟨?_,?_⟩,?_⟩
 · apply Finset.mem_filter.mpr
   refine⟨m.1,?_⟩
   intro p k
   exact (W7 k)▸hm default
 · rintro⟨_ | p,v⟩ a q' s step o6
   · contradiction
   let ⟨mem,d⟩:=Finset.mem_filter.mp o6
   let k:=d p rfl
   let h:=(a8i M hm a p k v).1
   exact Finset.mem_filter.mpr ⟨m.2 step mem,(Φ (nL M) (Φ Prod.fst (W7 step))).mp h⟩
 · rintro⟨_ | p,v⟩ o6 a q' b step
   · contradiction
   exact (Φ (rh a) (Φ Prod.snd (W7 step))).mp ((a8i M hm a p ((Finset.mem_filter.mp o6).2 p rfl) v).2)
end N7
end
section
namespace A1.y4
open A6
variable {r : Nat} {Allowed : List Bool → Prop} {Mark : Nat → Nat → Prop}
 {u v:List Nat}
lemma oO (h : A1.y4 r Allowed Mark u v) :
    ∃ s : e6.y4 (r-2), u = e6.aG s ∧ v = e6.kB s ∧
      (∀ a ∈ s.p, ∀ b ∈ s.q, ¬ Mark a b ∧ ¬ Mark b a) ∧ 16 ≤ r := by
  let ⟨f,c5,l,t,w,k,z,ζ⟩ := h
  let κ := w.1
  let d : ∀ x, x ∈ f.p ∨ x ∈ f.q →
      (l ++ f.j6 ++ f.fD ++ f.j9).count x = r-2 := by
    intro x d
    let ι := f.a8p w c5 l t (k ▸ ζ) x d
    omega
  let ⟨_,_,_,ε,θ,o,s7,_⟩ := w
  let s : e6.y4 (r-2) :=
    { aE := l ++ f.j6 ++ f.fD ++ f.j9
      p := f.p
      q := f.q
      w7 := f.o3 ++ f.p ++ f.p8 ++ f.q ++ t
      dp := ε
      dq := θ
      bB := o
      vg := fun x m => d x (.inl m)
      uV := fun x m => d x (.inr m) }
  cases c5 with
  | false =>
    refine ⟨s,?_,?_,s7,by omega⟩ <;>
      simp [s, k, z, e6.aG, e6.kB, d7.r8, d7.pair]
  | true =>
    let t' : e6.y4 (r-2) :=
      { aE := s.aE
        p := s.q
        q := s.p
        w7 := s.w7
        dp := s.dq
        dq := s.dp
        bB := fun x d hx' => s.bB x hx' d
        vg := s.uV
        uV := s.vg }
    refine ⟨t',?_,?_,(fun x d y η => (s7 y η x d).symm),by omega⟩ <;>
      simp [s, t', k, z, e6.aG, e6.kB, d7.r8, d7.pair]
lemma b0t (h:A1.y4 r Allowed Mark u v) (d) (k:∀e∈d,e.2≠r-2):e6.ae u d↔e6.ae v d:=by
 obtain⟨s,rfl,rfl,_⟩:=oO h
 exact e6.zY s d k
lemma vo (h:A1.y4 r Allowed Mark u v) (a2 i a) (d:e6.j2 i):e6.f2 u a2 i a↔e6.f2 v a2 i a:=by
 obtain⟨s,rfl,rfl,_,o⟩:=oO h
 let m:i≠r-2:=by unfold e6.j2 at d;omega
 let k:i+1≠r-2:=by unfold e6.j2 at d;omega
 exact exists_congr (fun j=>e6.a4q s a2 i (i+1) (a,j) m k)
lemma pJ (h:A1.y4 r Allowed Mark u v) (a b) (o:Mark a b):e6.a0 [a,b] u=e6.a0 [a,b] v:=by
 obtain⟨s,rfl,rfl,s7,_⟩:=oO h
 apply e6.gT
 by_cases k:a∈s.p
 · right
   intro x d
   simp [or_false,not_or]
   exact⟨fun eq=>s.bB a k (eq▸d),fun eq=>(s7 a k b (eq▸d)).1 o⟩
 · by_cases m:b∈s.p
   · right
     intro x d
     simp [or_false,not_or]
     exact⟨fun eq=>(s7 b m a (eq▸d)).2 o,fun eq=>s.bB b m (eq▸d)⟩
   · grind
lemma a1j (h:A1.y4 r Allowed Mark u v) (a b) (b5:J Z) (d:a≠b) (k:b5.length+16=r):e6.be u a b b5↔e6.be v a b b5:=by
 constructor
 · obtain⟨s,rfl,rfl,_⟩:=oO h
   exact e6.zU s a b b5 d (by omega)
 · let ⟨s,m,o,_⟩:=oO h.symm
   rw [m,o]
   exact e6.zU s a b b5 d (by omega)
end A1.y4
end
section
namespace A9
def d9 (r : ℕ) (d : J Z → Prop) (a1 : ℕ → ℕ → Prop) :
    A0.eJ ℕ where
  r := r
  step := A1.y4 r d a1
  reverse := A1.y4.symm
  cT := A1.y4.count_eq
  n8 h l t := A1.y4.xl h l t
open A0
def g2 (d:J α):ℕ→J (J α)
 | 0=>[[]]
 | n+1=>[]::d.flatMap (fun a=>(g2 d n).map (List.cons a))
lemma o1 (a n) (w:J α) (d:w.length≤n) (a5:∀x∈w,x∈a):w∈g2 a n:=by
 induction n generalizing w with
 | zero=>
   cases w<;>simp_all [g2]
 | succ n k=>
   cases w with
   | nil=>simp [g2]
   | cons x w=>
     let o:=a5 x (by simp)
     let u:w.length≤n:=by simpa using d
     let h:=k w u (fun z m=>a5 z (by simp [m]))
     apply U6
     apply U1.mpr
     exact⟨x,o,U2.mpr ⟨w,h,rfl⟩⟩
lemma b7c [A40 α] (R) (T w:d1 α) (o6:cM R T w):w.length≤T.length∧∀x∈w,x∈T:=by
 let ⟨v,k3,l,t,k⟩:=o6
 let d:=A08.mpr (eN R k3)
 let h:=d.length_eq
 refine⟨?_,?_⟩
 · simp [k] at h
   omega
 · intro x m
   apply d.mem_iff.mpr
   simp [k,m]
def a56 [A40 α] (R:eJ α) (T:d1 α):J (Q R T):=
 zero R T::(g2 T T.length).map (j4 R T)
lemma qj [A40 α] (R) (T:d1 α) (q):q∈a56 R T:=by
 by_cases d:q=zero R T
 · simp [a56,d]
 · let ⟨w,o6,e⟩:=z5 R q d
   let ⟨h,a5⟩:=b7c R T w o6
   exact U6 _ (U2.mpr ⟨w,o1 T T.length w h a5,e⟩)
end A9
end
section
open A1
open A5
lemma n2 (a) (w:J ℕ):gh a w=w.count a:=by induction w<;>grind [gh,X5]
def a07 (f:d7 ℕ) (l:J ℕ):=
 l++f.j6++f.fD++f.j9
def vQ (f:d7 ℕ) (t:J ℕ):=
 f.o3++f.p++f.p8++f.q++t
lemma b42 (f:d7 ℕ) (l t):l++f.r8 false++t=a07 f l++f.p++f.q++vQ f t:=by
 simp [a07,vQ,d7.r8,d7.pair]
lemma b7f (f:d7 ℕ) (l t):l++f.r8 true++t=a07 f l++f.q++f.p++vQ f t:=by
 simp [a07,vQ,d7.r8,d7.pair]
lemma a0x (f:d7 ℕ) (l t b):eO (fX f.p f.q) (l++f.r8 b++t):=by
 refine⟨l,f.fD++f.j9++f.pair b++f.o3++f.p++f.p8++f.q++t,?_⟩
 simp [d7.r8,d7.j6,fX]
lemma b0x {r} {k:J Z→Prop} {a1:ℕ→ℕ→Prop} (f:d7 ℕ) (l t) (ν:f.c4 r k a1) (π:g7 r (l++f.r8 false++t)) (x y):l3 r (l++f.r8 false++t) x y↔l3 r (l++f.r8 true++t) x y:=by
 let κ:f.p≠[]:=by simp [d7.p]
 let η:f.q≠[]:=by simp [d7.q]
 let i:=f.kU
 let j:=f.q.head η
 let s:=f.p.getLast κ
 let z:=f.qR
 let ξ:f.p.head?=some i:=rfl
 let μ:f.q.head?=some j:=List.head?_eq_some_head η
 let ρ:f.p.getLast?=some s:=List.getLast?_eq_some_getLast κ
 let eq:f.q.getLast?=some z:=by simp [d7.q,z]
 let d:=ν.2.2.2.2.2.1
 let v:i∈f.p:=by simp [i,d7.p]
 let o:j∈f.q:=List.head_mem _
 let m:s∈f.p:=List.getLast_mem _
 let u:z∈f.q:=by simp [z,d7.q]
 let ε:i≠j:=fun h=>d i v (h▸o)
 let w:s≠z:=fun h=>d s m (h▸u)
 let ζ:b9 r (l++f.r8 false++t):=by
   intro a
   rw [n2]
   exact π a
 let θ:=a0x f l t false
 let ι:=a0x f l t true
 rw [b42] at ζ θ ⊢
 rw [b7f] at ι ⊢
 exact a0v _ _ ξ μ ρ eq ε w ζ θ ι x y
lemma wj {r} {d:J Z→Prop} {a1:ℕ→ℕ→Prop} {u v} (h:y4 r d a1 u v) (x y):l3 r u x y↔l3 r v x y:=by
 let o:=h.vT
 obtain⟨f,b,l,t,k,rfl,rfl,m⟩:=h
 cases b
 · exact b0x f l t k m x y
 · exact (b0x f l t k o x y).symm
lemma a6k {r} {d:J Z→Prop} {a1:ℕ→ℕ→Prop} {u v} (h:y4 r d a1 u v) (x y):n4 r u x y↔n4 r v x y:=by
 let k:=funext fun a=>funext fun b=>propext (wj h a b)
 simp [n4,k,n2,h.count_eq]
end
section
namespace P8
open Turing PartrecToTM2 L8
abbrev iS:=TM2to1.Γ' K' (fun _=>Γ')
instance stackFinite:Fintype K':=
 ⟨{.main,.rev,.aux,.stack},fun k=>by cases k<;>simp⟩
def af (f4:Z) (s:Γ'):iS:=
 (f4,Function.update (fun _=>none) K'.main (some s))
def fK (x:J Z):J iS:=
 af true .cons::af false .bit1::x.map (fun b=>af false (s0 b))
lemma b73 (x:J Z):TM2to1.trInit (Γ:=fun _=>Γ') K'.main (trList [sC x])=fK x:=by
 unfold TM2to1.trInit
 rw [c39]
 let f (a:Γ'):Z×(K'→Option Γ'):=
   (false,Function.update (fun _=>none) K'.main (some a))
 change (true,(f .cons).2)::f .bit1::(List.map f (x.map s0))=
   (true,(f .cons).2)::f .bit1::x.map (fun b=>f (s0 b))
 simp [W3]
lemma b9i {K:Type} {G:K→Type} {L V:Type} {u:TM2.Cfg G L V} {a b} (d:TM2to1.TrCfg u a) (v:TM2to1.TrCfg u b):a=b:=by
 cases d with
 | mk t o=>
   cases v with
   | mk s m=>
     have eq:t=s:=by
       apply ListBlank.ext
       intro n
       funext k
       simpa only [proj_map_nth] using (Φ (fun z=>ListBlank.nth z n) ((o k).trans (m k).s))
     subst s
     rfl
lemma b2v {K:Type} {G:K→Type} {L V:Type} {u:TM2.Cfg G L V} {a} (h:TM2to1.TrCfg u a) (val:V):TM2to1.TrCfg ⟨(none:Option L),val,u.stk⟩ ⟨none,val,a.Tape⟩:=by
 cases h with
 | mk t d=>exact .mk t d
lemma a0b (x):Function.update (fun _:K'=>([]:J Γ')) .main x=K'.elim x [] [] []:=by
 funext k
 cases k<;>simp [K'.elim,Function.update]
lemma c1e {f:J Z→J Z} (ε:Computable f):∃(L:Type) (_:Inhabited L) (M:TM0.Machine iS L) (S:Finset L),TM0.Supports M (S:Set L)∧(∀q∈S,∀a q' b,M q a=some (q',.write b)→b.1=a.1)∧∀x,∃q,(⟨q,Tape.mk₁ (fK (f x))⟩:TM0.Cfg iS L)∈StateTransition.eval (TM0.step M) (TM0.init (fK x)):=by
 classical
 let ⟨c,y⟩:=aB ε
 letI:Inhabited PartrecToTM2.Λ':=⟨trNormal c .halt⟩
 let M₁:=TM2to1.tr PartrecToTM2.tr
 let M₀:=TM1to0.tr M₁
 let ⟨S,o,a1⟩:=N7.c56 M₁ (N7.c4v _)
   (TM1to0.tr_supports M₁ (TM2to1.tr_supports _ (PartrecToTM2.tr_supports c .halt)))
 refine⟨_,inferInstance,M₀,S,o,a1,?_⟩
 intro x
 let v:=[sC x]
 let w:=[sC (f x)]
 let run:PartrecToTM2.halt w∈StateTransition.eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init c v):=by
   rw [PartrecToTM2.tr_eval]
   exact (Part.mem_map_iff _).mpr ⟨_,y x,rfl⟩
 have e (u:J ℕ):PartrecToTM2.init c u=TM2.init (Λ:=PartrecToTM2.Λ') (σ:=Option Γ') K'.main (trList u):=by
   simp [PartrecToTM2.init,TM2.init,a0b]
   rfl
 rw [e] at run
 let ⟨b,z,m⟩:=StateTransition.tr_eval (TM2to1.tr_respects PartrecToTM2.tr)
   (TM2to1.trCfg_init (Γ:=fun _:K'=>Γ') (Λ:=PartrecToTM2.Λ') (σ:=Option Γ') K'.main (trList v)) run
 have fr:=b2v (TM2to1.trCfg_init (Γ:=fun _:K'=>Γ') (Λ:=PartrecToTM2.Λ') (σ:=Option Γ') K'.main (trList w)) (none:Option Γ')
 simp [TM2.init,a0b,TM1.init] at fr
 have eq:=b9i z fr
 subst b
 obtain⟨d,ζ,k⟩:=StateTransition.tr_eval (TM1to0.tr_respects M₁) rfl m
 subst d
 refine⟨(none,none),?_⟩
 dsimp only [v,w] at k
 rw [b73,b73] at k
 change (⟨(none,none),Tape.mk₁ (fK (f x))⟩:TM0.Cfg iS (TM1to0.Λ' M₁))∈
   StateTransition.eval (TM0.step (TM1to0.tr M₁))
     ⟨(some (M₁ default),none),Tape.mk₁ (fK x)⟩
 exact k
end P8
end
namespace A6.e6
def xd (n:ℕ→ℕ) (e:q4):q4:=(e.1,n e.1+e.2)
def a5e (n:ℕ→ℕ) (e:q4):q4:=(e.1,e.2 - n e.1)
lemma b63 (d n w):g9 (fun x=>d x+n x) w=(g9 n w).map (xd d):=by
 induction w generalizing n with
 | nil=>rfl
 | cons a w k=>
   let h:c8 (fun x=>d x+n x) [a]=
     (fun x=>d x+c8 n [a] x):=by funext x;simp [c8,Y4]
   simp [g9,h,k,xd]
lemma gi (n w):(g9 n w).map Prod.fst=w:=by
 induction w generalizing n with
 | nil=>rfl
 | cons a w d=>simp [g9,d]
lemma n0 (n w) (e:q4) (h:e∈g9 n w):e.1∈w:=by
 rw [←gi n w]
 exact W4 h
lemma hP (l f t:d1):e9 (l++f++t)=e9 l++((e9 f).map (xd (fun a=>l.count a))++g9 (fun a=>l.count a+f.count a) t):=by
 let h:c8 (fun _=>0) l=(fun a=>l.count a):=by funext a;simp [c8]
 let d:=b63 (fun a=>l.count a) (fun _=>0) f
 simp at d
 simp [e9,w9,h,d]
 rfl
lemma b0n {α:Type} {a:α} {d u v:J α} (k:a∉u) (h:(a::d).Sublist (u++v)):(a::d).Sublist v:=by induction u<;>grind
lemma a6h {α:Type} {a e b:α} {l f t:J α} (d:a∉l) (k:b∉t):[a,e,b].Sublist (l++(f++t))↔[a,e,b].Sublist f:=by
 constructor
 · intro h
   let h':=(b0n d h).reverse
   simp [List.reverse_append,List.reverse_cons,List.reverse_nil] at h'
   let m:=(b0n (by simpa using k:b∉t.reverse) h').reverse
   simpa using m
 · grind
lemma a4p (l f t:d1) (a2 i a) (w:a2∉l) (y:a2∉t):f2 (l++f++t) a2 i a↔f2 f a2 i a:=by
 let o:=U7.mpr w
 let left:(a2,i)∉e9 l:=fun u=>w (n0 _ _ _ u)
 let right:(a2,i+1)∉g9 (fun x=>l.count x+f.count x) t:=
   fun u=>y (n0 _ _ _ u)
 let n:=fun x=>l.count x
 let m:∀j,a5e n (a2,j)=(a2,j):=by simp [a5e,n,o]
 let d:∀j,xd n (a2,j)=(a2,j):=by simp [xd,n,o]
 constructor
 · rintro⟨k,h⟩
   unfold ae at h
   rw [hP] at h
   let v:=((a6h left right).mp h).map (a5e n)
   refine⟨k-n a,?_⟩
   simpa [ae,W5,W3,Nat.add_sub_cancel_left,m,a5e,xd,n,o] using v
 · rintro⟨k,h⟩
   refine⟨n a+k,?_⟩
   unfold ae
   rw [hP]
   apply (a6h left right).mpr
   simpa [d,xd,n,o] using (h.map (xd n))
lemma oY (l f t:d1) (a2 i a r) (b9:A1.g7 r (l++f++t)) (uq:f.count a2=r):f2 (l++f++t) a2 i a↔f2 f a2 i a:=by
 let h:=b9 a2
 simp [uq] at h
 exact a4p l f t a2 i a
   (U7.mp (by omega)) (U7.mp (by omega))
end A6.e6
section
namespace C5
open A1 A9
abbrev a6m:=ℕ→ℕ→Prop
def d2 (f:d7 ℕ) (l k:W) (c5:Z):=l++f.r8 c5++k
def oU (a1:a6m) (h:ℕ→W) (x y:ℕ):Prop:=
 ∀a∈h x,∀b∈h y,¬a1 a b∧¬a1 b a
lemma tk (w:W) (h:∀a∈w,w.count a≤1):w.Nodup:=by grind
lemma b6c {r A M} (f:d7 ℕ) (b3:f.c4 r A M) (c5 a) (mem:a∈f.p∨a∈f.q):(f.r8 c5).count a=r:=by
 let u1:=b3.2.2.2.2.2.2.2 a mem
 cases c5
 · exact u1
 · exact (f.hL a true).trans u1
def mu (f : d7 ℕ) (h : ℕ → W) (kU : ℕ) (tY uT : W)
    (qR : ℕ) : d7 ℕ where
  kU := kU
  tY := tY
  uT := uT
  qR := qR
  b5 := f.b5
  b1 := f.b1.map (fun e => (e.1.flatMap h, e.2))
  j9 := f.j9.flatMap h
  o3 := f.o3.flatMap h
  p8 := f.p8.flatMap h
lemma c0h (f : d7 ℕ) (h d m o k)
    (v : f.p.flatMap h = d :: m) (u : f.q.flatMap h = o ++ [k]) :
    f.fD.flatMap h = (mu f h d m o k).fD := by
  simp [d7.fD,mu,A01,List.flatMap_map]
  congr 1
  funext z
  let ⟨w,b⟩ := z
  cases b <;> simp [    v, u] <;> rfl
lemma b8d (f : d7 ℕ) (h d m o k)
    (v : f.p.flatMap h = d :: m) (u : f.q.flatMap h = o ++ [k]) (c5) :
    (f.r8 c5).flatMap h = (mu f h d m o k).r8 c5 := by
  cases c5 <;> simp only [d7.r8,d7.j6,d7.pair,V1,if_false,if_true,
    V4, (c0h f h d m o k v u), v, u] <;> rfl
lemma wH {r o a1} (f : d7 ℕ) (l k : W) (c5 : Z) (x y : ℕ)
    (τ : f.p = [x]) (ν : f.q = [y]) (b3 : f.c4 r o (fun _ _ => False))
    (h : ℕ → W) (clear : oU a1 h x y)
    (b9 : g7 r ((d2 f l k c5).flatMap h)) :
    (d2 f l k c5).flatMap h = (d2 f l k (!c5)).flatMap h ∨
    y4 r o a1 ((d2 f l k c5).flatMap h) ((d2 f l k (!c5)).flatMap h) := by
  let w : f.p.flatMap h = h x := by simp [τ]
  let v : f.q.flatMap h = h y := by simp [ν]
  by_cases m : h x = [] ∨ h y = []
  · left
    rcases m with hx | hy <;> cases c5 <;>
      simp [d2,d7.r8,d7.pair,V4,w,v, *]
  right
  let ξ : h x ≠ [] := fun e => m (Or.inl e)
  let σ : h y ≠ [] := fun e => m (Or.inr e)
  obtain ⟨η,pt,p⟩ : ∃ a t, h x = a :: t := by cases hv : h x <;> simp_all
  obtain ⟨ψ,ζ,q⟩ : ∃ t a, h y = t ++ [a] := by
    cases hv : (h y).reverse with
    | nil => have e := Φ List.reverse hv; simp_all
    | cons a t => exact ⟨t.reverse,a,by simpa using Φ List.reverse hv⟩
  let g := mu f h η pt ψ ζ
  let κ : g.p = h x := p.symm
  let ι : g.q = h y := q.symm
  have eq (b : Z) :
      (d2 f l k b).flatMap h = l.flatMap h ++ g.r8 b ++ k.flatMap h := by
    simp [d2,V4,b8d f h _ _ _ _ (w.trans p) (v.trans q),g]
  let d : g7 r ((f.r8 c5).flatMap h) := by
    intro a; have hh := b9 a; simp [d2,V4,U8] at hh; omega
  let ρ : x ∈ f.p := by simp [τ]
  let υ : y ∈ f.q := by simp [ν]
  let φ : x ≠ y := fun e => b3.2.2.2.2.2.1 x ρ (e ▸ υ)
  let μ : 0 < r := by have := b3.1; omega
  let π := b6c f b3 c5 y (.inr υ)
  let ε : y ∈ f.r8 c5 := U5.mp (π.symm ▸ μ)
  have z (a : ℕ) (θ : a ∈ h x) :=
    aL h (f.r8 c5) x a r μ (b6c f b3 c5 x (.inl ρ)) θ (d a)
  let χ : g.c4 r o a1 := by
    apply g.dG b3.1 b3.2.1 _ _ _ _ _ c5 (l.flatMap h) (k.flatMap h) (eq c5 ▸ b9)
    · simpa [g,mu,W5,W3] using b3.2.2.1
    · rw [κ]; apply tk
      exact fun a θ => Nat.le_of_eq (z a θ).1
    · rw [ι]; apply tk
      exact fun a θ => Nat.le_of_eq (aL h (f.r8 c5) y a r μ π θ (d a)).1
    · rw [κ,ι]; exact fun a θ => (z a θ).2.1 y ε φ.symm
    · simpa [κ,ι,oU] using clear
  exact ⟨g,c5,l.flatMap h,k.flatMap h,χ,eq c5,eq (!c5),b9⟩
lemma ty {r d a1 T} (o : A0.g7 r T)
    (f : d7 ℕ) (l k c5 x y)
    (v : f.p = [x]) (u : f.q = [y]) (b3 : f.c4 r d (fun _ _ => False))
    (h) (clear : oU a1 h x y)
    (o6 : A0.cM (d9 r d a1) T ((d2 f l k c5).flatMap h)) :
    A0.j4 (d9 r d a1) T ((d2 f l k c5).flatMap h) =
      A0.j4 (d9 r d a1) T ((d2 f l k (!c5)).flatMap h) := by
  let R := d9 r d a1
  let b9 := A0.qN R o o6
  rcases wH f l k c5 x y v u b3 h clear b9 with e | move
  · rw [e]
  · let k3 := A0.m5.aF (s := R.step) (.refl _) move
    let m := A0.zM R o k3 [] []
    simp at m
    exact (A0.aJ R o6).mpr ⟨m.mp o6,k3⟩
lemma tu {r d a1 T} (o:A0.g7 r T) (f:d7 ℕ) (l k c5 x y) (v:f.p=[x]) (u:f.q=[y]) (b3:f.c4 r d (fun _ _=>False)) (h) (clear:oU a1 h x y):A0.j4 (d9 r d a1) T ((d2 f l k c5).flatMap h)=A0.j4 (d9 r d a1) T ((d2 f l k (!c5)).flatMap h):=by
 let R:=d9 r d a1
 by_cases g:A0.cM R T ((d2 f l k c5).flatMap h)
 · exact ty o f l k c5 x y v u b3 h clear g
 by_cases g':A0.cM R T ((d2 f l k (!c5)).flatMap h)
 · simpa using (ty o f l k (!c5) x y v u b3 h clear g').symm
 have m (w:W) (h:¬A0.cM R T w):
     A0.j4 R T w=A0.zero R T:=by
   apply T6
   intro z;exact h ((A0.dc R).mp z)
 exact (m _ g).trans (m _ g').s
lemma jY (f:d7 ℕ) (l k c5 a):a∈d2 f l k c5↔a∈d2 f l k (!c5):=by
 let c:=f.hL a c5
 grind [d2,U8,U5]
lemma uw {r d a1 T} (m) (f:d7 ℕ) (l k c5 x y) (v:f.p=[x]) (u:f.q=[y]) (b3:f.c4 r d (fun _ _=>False)) (val h) (o:∀a∈d2 f l k c5,A0.j4 (d9 r d a1) T (h a)=val a) (clear:oU a1 h x y):A0.eval (d9 r d a1) m val (d2 f l k c5)=A0.eval (d9 r d a1) m val (d2 f l k (!c5)):=by
 rw [A0.bV (d9 r d a1) m val (d2 f l k c5) h o,A0.bV (d9 r d a1) m val (d2 f l k (!c5)) h (fun a w=>o a ((jY f l k c5 a).mpr w))]
 exact tu m f l k c5 x y v u b3 h clear
lemma yf {r d a1 T} (m:A0.g7 r T) (f:d7 ℕ) (l k:W) (c5:Z) (x y:ℕ) (ε:f.p=[x]) (z:f.q=[y]) (b3:f.c4 r d (fun _ _=>False)) (val:ℕ→A0.Q (d9 r d a1) T) (h:ℕ→W) (u:∀a∈d2 f l k c5,A0.j4 (d9 r d a1) T (h a)=val a) (o:A0.eval (d9 r d a1) m val (d2 f l k c5)≠A0.eval (d9 r d a1) m val (d2 f l k (!c5))):∃a∈h x,∃b∈h y,a1 a b∨a1 b a:=by
 apply T6
 intro none
 apply o
 apply uw m f l k c5 x y ε z b3 val h u
 intro a v b w
 exact⟨fun e=>none ⟨a,v,b,w,Or.inl e⟩,fun e=>none ⟨a,v,b,w,Or.inr e⟩⟩
lemma eQ {r d a1 T} (m:A0.g7 r T) (f:d7 ℕ) (l k:W) (val:ℕ→A0.Q (d9 r d a1) T) (v:A0.eval (d9 r d a1) m val (d2 f l k false)≠A0.eval (d9 r d a1) m val (d2 f l k true)):∃c5:Z,A0.eval (d9 r d a1) m val (d2 f l k c5)≠A0.zero (d9 r d a1) T∧(∃h:ℕ→W,∀a∈d2 f l k c5,A0.cM (d9 r d a1) T (h a)∧A0.j4 (d9 r d a1) T (h a)=val a)∧(∀h:ℕ→W,(∀a∈d2 f l k c5,A0.j4 (d9 r d a1) T (h a)=val a)→∃V left right,A0.nA (d9 r d a1) T V∧V=left++(d2 f l k c5).flatMap h++right):=by
 classical
 let R:=d9 r d a1
 let hR:∃c5,A0.eval R m val (d2 f l k c5)≠A0.zero R T:=by
   by_cases o:A0.eval R m val (d2 f l k false)≠A0.zero R T
   · exact⟨false,o⟩
   · exact⟨true,fun z=>v ((Classical.not_not.mp o).trans z.s)⟩
 let ⟨c5,o⟩:=hR
 refine⟨c5,o,?_,?_⟩
 · have f1 (a) (u:a∈d2 f l k c5):=
     A0.z5 R (val a) (A0.mw R m val _ o a u)
   let h (a:ℕ):=if u:a∈d2 f l k c5 then (f1 a u).choose else []
   refine⟨h,fun a u=>?_⟩
   simpa [h,dif_pos u] using (f1 a u).choose_spec
 · intro h w
   exact (A0.iA R m val _ h w).mp o
end C5
end
section
namespace H9
open A0
variable {α : Type} [A40 α]
def via (r7:α→α→Z):J α→α→α→Z
 | [],x,y=>decide (x=y)||r7 x y
 | z::zs,x,y=>via r7 zs x y||(via r7 zs x z&&via r7 zs z y)
lemma f8 (e:α→α→Z) (s:J α) {a b:α} (h:a=b∨e a b=true):via e s a b=true:=by induction s<;>grind [via]
lemma c5s (e:α→α→Z) (s:J α) {a b c:α} (mem:b∈s) (p:via e s a b=true) (q:via e s b c=true):via e s a c=true:=by
 induction s generalizing a b c with
 | nil=>simp at mem
 | cons z u d=>
   simp [via] at p q ⊢
   rcases U4.mp mem with rfl|tail
   · exact Or.inr ⟨p.elim id (·.1),q.elim id (·.2)⟩
   · rcases p with p|⟨h,o⟩<;>rcases q with q|⟨m,k⟩
     · exact .inl (d tail p q)
     · exact .inr ⟨d tail p m,k⟩
     · exact .inr ⟨h,d tail o q⟩
     · exact .inr ⟨h,k⟩
lemma sound {d:α→α→Prop} (e) (m:∀x y,e x y=true→d x y) (s) {a b} (h:via e s a b=true):m5 d a b:=by
 induction s generalizing a b with
 | nil=>
   simp [via] at h
   rcases h with rfl|h
   · exact .refl _
   · exact .aF (.refl _) (m _ _ h)
 | cons z o k=>
   simp [via] at h
   exact h.elim k (fun ⟨p,q⟩=>(k p).trans (k q))
lemma eC {d:α→α→Prop} (e:α→α→Z) (h:∀x y,d x y→e x y=true) (s:J α) {a b:α} (fI:∀x,m5 d a x→x∈s) (p:m5 d a b):via e s a b=true:=by
 induction p with
 | refl=>exact f8 _ _ (.inl rfl)
 | aF p step k=>exact c5s _ _ (fI _ p) k (f8 _ _ (.inr (h _ _ step)))
end H9
end
section
namespace A2
open A6.e6
abbrev r0:=J Z
abbrev k0:=ℕ→ℕ→Prop
inductive w1 where
 | o2 (p:Prop)
 | count (a n:ℕ)
 | l9 (a:ℕ)
 | l4 (a b:ℕ) (b5:r0)
 | lI (a b:ℕ) (b5:r0) (c5:Z)
 | o8 (pattern:J q4)
 | r1 (a2 i a:ℕ)
 | aX (a b:ℕ)
 | z6 (x y:w1)
 | jU (x y:w1)
def a4 (r:ℕ) (d:r0→Prop) (a1:k0) (w:W):w1→Prop
 | .o2 p=>p
 | .count a n=>w.count a=n
 | .l9 a=>w.count a < r
 | .l4 a b b5=>a≠b∧b5.length+16=r∧d b5∧be w a b b5
 | .lI a b b5 c5=>a≠b∧b5.length+16=r∧d b5∧(a1 a b∨a1 b a)∧
       a0 [a,b] w=d5 a b b5 c5
 | .o8 h=>(∀e∈h,e.2≠r - 2)∧ae w h
 | .r1 o i a=>j2 i∧f2 w o i a
 | .aX a b=>¬A5.n4 r w a b
 | .z6 x y=>a4 r d a1 w x∧a4 r d a1 w y
 | .jU x y=>a4 r d a1 w x∨a4 r d a1 w y
lemma mf {r d a1 u v} (h:A1.y4 r d a1 u v) (a b:ℕ) (k:a1 a b∨a1 b a):a0 [a,b] u=a0 [a,b] v:=by
 rcases k with eH | reverse
 · exact h.pJ a b eH
 · simpa [v7 b a] using h.pJ b a reverse
lemma bj {r d a1 u v} (h:A1.y4 r d a1 u v) (q:w1):a4 r d a1 u q↔a4 r d a1 v q:=by
 induction q with
 | o2=>rfl
 | count a n=>simp only [a4,h.count_eq a]
 | l9 a=>simp only [a4,h.count_eq a]
 | l4 a b b5=>
   simp only [a4]
   constructor<;>rintro⟨w,k,y,t⟩
   · exact⟨w,k,y,(h.a1j a b b5 w k).mp t⟩
   · exact⟨w,k,y,(h.a1j a b b5 w k).mpr t⟩
 | lI a b b5 c5=>
   simp only [a4]
   constructor<;>rintro⟨w,k,y,mk,t⟩
   · exact⟨w,k,y,mk,(mf h a b mk)▸t⟩
   · exact⟨w,k,y,mk,(mf h a b mk).symm▸t⟩
 | o8 x=>
   constructor<;>rintro⟨m,t⟩
   · exact⟨m,(h.b0t x m).mp t⟩
   · exact⟨m,(h.b0t x m).mpr t⟩
 | r1 o i a=>
   constructor<;>rintro⟨z,t⟩
   · exact⟨z,(h.vo o i a z).mp t⟩
   · exact⟨z,(h.vo o i a z).mpr t⟩
 | aX a b=>exact not_congr (a6k h a b)
 | z6 _ _ ε ζ=>exact and_congr ε ζ
 | jU _ _ ε ζ=>exact or_congr ε ζ
def dJ:J w1→w1
 | []=>.o2 True
 | q::qs=>.z6 q (dJ qs)
def fe (b:Z) (q:w1):w1:=if b then q else .o2 True
structure h7 where
 a2:ℕ
 a7:ℕ
 b5:r0
 deriving DecidableEq
def e5 (n:h7):=w1.l4 n.a2 n.a7 n.b5
def o5 (n:h7) (b:Z):=w1.lI n.a2 n.a7 n.b5 b
def aA (a i b j:ℕ):=w1.o8 [(a,i),(b,j)]
def r3 (d h:W):=dJ (d.flatMap fun x=>h.map fun y=>aA x 2 y 0)
def o4 (d h:W):=w1.jU (r3 d h) (r3 h d)
inductive k8 where
 | l4 (b5:r0) (reverseRoles:Z)
 | y7 (t9:F 5) (reverseOrder:Z)
def r9 (r a b:ℕ):k8→w1
 | .l4 b5 d=>if d then .l4 b a b5 else .l4 a b b5
 | .y7 y7 d=>
   let i:=3+2*y7.val
   let x:=if d then b else a
   let y:=if d then a else b
   dJ [.o2 (a≠b),.count a r,.count b r,o4 [a] [b],.o8 [(x,i),(y,i),(x,i+1),(y,i+1)]]
def mW (r c6:ℕ) (q1:J (ℕ×k8)) (cJ:ℕ→w1):w1:=
 match q1 with
 | []=>cJ c6
 | (b,c)::y2=>.z6 (r9 r c6 b c) (mW r b y2 cJ)
inductive q9 where
 | l9 (a:ℕ)
 | x7 (jB:J ℕ)
def u9:W→w1
 | []=>.o2 True
 | a::xs=>.z6 (dJ (xs.map (w1.aX a))) (u9 xs)
def i7 (r a2 i:ℕ):q9→w1
 | .l9 a=>.z6 (.r1 a2 i a) (.l9 a)
 | .x7 d=>
   dJ [.o2 (d.length=5),u9 (a2::d),dJ (d.map fun a=>.z6 (.count a r) (.r1 a2 i a))]
structure d4 where
 a8:h7
 c5:Z
 w2:Z
 q1:J (ℕ×k8)
 g3:ℕ
 z8:q9
def d4.g1 (s:d4) (r:ℕ):w1:=
 let c6:=if s.w2 then s.a8.a7 else s.a8.a2
 dJ [o5 s.a8 s.c5,.o2 (s.q1.length≤6),mW r c6 s.q1 (fun o=>i7 r o s.g3 s.z8)]
structure j3 where
  k5 : r0 → r0 → Prop
  s5 : r0 → r0 → Prop
  left : r0 → Z
  right : r0 → Z
  iH : r0 → Z
  f4 : r0 → Z
  m1 : r0 → Z
  n9 : r0 → Z
def j5 (t9:ℕ) (a b:h7):w1:=
 let i:=3+2*t9
 let x:=a.a2;let y:=a.a7;let z:=b.a2;let t:=b.a7
 dJ [e5 a,e5 b,o4 [x,y] [z,t],.o8 [(x,i),(y,i),(z,i),(t,i),(x,i+1),(y,i+1),(z,i+1),(t,i+1)]]
inductive Dir | right | left | r5 | up
def j7 (d : j3) (a b : h7) :=
  dJ [.o2 (d.k5 a.b5 b.b5), j5 (if d.m1 a.b5 then 1 else 0) a b,
        aA a.a2 (13+a.b5.length) b.a2 (13+a.b5.length)]
def s6 (d : j3) (a b : h7) : w1 :=
  .z6 (.o2 (d.s5 a.b5 b.b5))
    (j5 (if d.n9 a.b5 then 3 else 2) a b)
def w6 (d:j3) (a b:h7):Dir→w1
 | .right=>j7 d a b
 | .left=>j7 d b a
 | .r5=>s6 d a b
 | .up=>s6 d b a
structure b0 where
 a8:h7
 c5:Z
 b:h7
 c:h7
 aI:Dir
 g4:Z
def b0.g1 (f:b0) (d:j3):=
 let w8:=fun n:h7=>if f.g4 then n.a7 else n.a2
 dJ [o5 f.a8 f.c5,w6 d f.a8 f.b f.aI,w6 d f.a8 f.c f.aI,.aX (w8 f.b) (w8 f.c)]
structure a3 where
 a:h7
 b:h7
 right:h7
 left:h7
 r5:h7
 up:h7
 p3:h7
def n5 (d : j3) (a : h7) :=
  if d.n9 a.b5 then d.left a.b5 else d.right a.b5
def ag (d : j3) (e : a3) :=
  let a := e.a
  dJ [fe (!d.right a.b5) (j7 d a e.right),
        fe (!d.left a.b5) (j7 d e.left a),
        fe (!d.f4 a.b5) (s6 d a e.r5),
        fe (!d.iH a.b5) (s6 d e.up a),
        fe (!d.right a.b5 && !d.f4 a.b5)
          (.z6 (s6 d e.right e.p3) (j7 d e.r5 e.p3))]
def g5 (d : j3) (e : a3) : w1 :=
  let a := e.a; let b := e.b
  if n5 d a && d.f4 a.b5 then
    dJ [.o2 ((d.iH b.b5 && d.left b.b5 && !d.n9 b.b5 && !d.m1 b.b5) = true),
          .jU (j5 4 a b) (j5 4 b a), aA b.a2 0 a.a2 0]
  else
    let next := if n5 d a then e.r5 else if d.n9 a.b5 then e.left else e.right
    .z6 (.o2 (next = b)) (aA a.a2 0 b.a2 0)
def a3.g1 (e:a3) (d:j3):=
 dJ [o5 e.a true,o5 e.b false,ag d e,g5 d e]
inductive k9 where
 | r1 (s:d4)
 | v8 (f:b0)
 | r7 (e:a3)
def k9.g1 (c:k9) (r:ℕ) (d:j3):=
 match c with
 | .r1 s=>s.g1 r
 | .v8 f=>f.g1 d
 | .r7 e=>e.g1 d
abbrev d9:=A9.d9
lemma pc {r d a1 T} (b9)
    {β : Type} (val) (v : J β)
    (h) (k : ∀ x ∈ v, A0.j4 (d9 r d a1) T (h x) = val x)
    (hR : A0.eval (d9 r d a1) b9 val v ≠ A0.zero (d9 r d a1) T)
    (c : k9) (m) (f8 : a4 r d a1 T (c.g1 r m)) :
    ∃ w l t, A0.nA (d9 r d a1) T w ∧
      w = l ++ v.flatMap h ++ t ∧ a4 r d a1 w (c.g1 r m) := by
  apply A0.b98 (d9 r d a1) b9 val v h k hR _ f8
  exact fun o iL => (bj o _).mp iL
end A2
end
section
namespace N3
open A5
lemma a4w {β:Type} [A40 β] (h x a) (d:a∈h x) (v:J β):v.count x≤gh a (v.flatMap h):=by
 let pos:0 < gh a (h x):=by
   rw [n2]
   exact U5.mpr d
 induction v with
 | nil=>simp [gh]
 | cons b v k=>
   simp [xV]
   by_cases e:b=x
   · subst b;simp;omega
   · simp [e];omega
lemma a8k {β:Type} [A40 β] (h x a b) (d:0 < d8 a b (h x)) (v:J β):v.count x≤d8 a b (v.flatMap h):=by induction v<;>grind [d8,U0,r6]
lemma ur {e:ℕ→ℕ→Prop} {a b c} (h:y9 e a b) (d:y9 e b c):y9 e a c:=by
 induction d with
 | refl=>exact h
 | n8 _ z k=>exact .n8 k z
lemma b8n {e:ℕ→ℕ→Prop} {a b} (h:y9 e a b):y9 e b a:=by
 induction h with
 | refl=>exact .refl _
 | n8 _ z d=>exact ur (.n8 (.refl _) z.s) d
lemma wP (r F a t) (k:∀i j,0 < d8 i j (a::t)→l3 r F i j):∀b∈a::t,y9 (l3 r F) a b:=by
 induction t generalizing a with
 | nil=>
   intro b m
   have:=Y6.mp m
   subst b;exact .refl _
 | cons c t o=>
   intro b m
   rcases U4.mp m with h | m
   · subst b;exact .refl _
   · let u:l3 r F a c:=k a c (by simp [d8,gI])
     let d:∀i j,0 < d8 i j (c::t)→l3 r F i j:=by
       intro i j pos
       apply k
       change 0 < gI i j (some a) (some c)+d8 i j (c::t)
       omega
     exact ur (.n8 (.refl _) (.inl u)) (o c d b m)
lemma b0w {β:Type} [A40 β] {r} (v:J β) (h x) (z:v.count x=r) (y:∀a,(v.flatMap h).count a≤r) (a b) (u:a∈h x) (w:b∈h x):n4 r (v.flatMap h) a b:=by
 let b9':b9 r (v.flatMap h):=by
   intro j;rw [n2];exact y j
 have uq (i:ℕ) (hi:i∈h x):gh i (v.flatMap h)=r:=by
   let k:=a4w h x i hi v
   let m:=b9' i
   omega
 have d (i j:ℕ) (ij:0 < d8 i j (h x)):l3 r (v.flatMap h) i j:=by
   let k:=a8k h x i j ij v
   let m:=ce i j (j+1) (by omega) (v.flatMap h)
   let o:=b9' i
   unfold l3
   omega
 refine⟨uq a u,uq b w,?_⟩
 cases eq:h x with
 | nil=>simp [eq] at u
 | cons c t=>
   rw [eq] at u w d
   exact ur (b8n (wP r _ c t d a u))
     (wP r _ c t d b w)
end N3
end
section
namespace Q2
open Turing P8
lemma a6x {f} (u:Computable f):∃(Q:Type) (_:Fintype Q) (_:Inhabited Q) (M:TM0.Machine iS Q),(∀q a q' b,M q a=some (q',.write b)→b.1=a.1)∧∀x,∃q,(⟨q,Tape.mk₁ (fK (f x))⟩:TM0.Cfg iS Q)∈StateTransition.eval (TM0.step M) (TM0.init (fK x)):=by
 classical
 let ⟨L,I,M,S,m,m7,run⟩:=c1e u
 let Q:={q:L // q∈S}
 letI:Inhabited Q:=⟨⟨default,m.1⟩⟩
 let js (q:L):Q:=if h:q∈S then ⟨q,h⟩ else default
 have v6 (q:L) (h:q∈S):(js q).val=q:=by simp [js,h]
 let sE:PointedMap iS iS:=⟨id,rfl⟩
 let N:=M.map sE sE js Subtype.val
 refine⟨Q,inferInstance,inferInstance,N,?_,?_⟩
 · intro q a q' b step
   obtain⟨⟨r,s⟩,hr,he⟩:=A20.mp step
   cases s with
   | move d=>
     cases he
   | write z=>
     let eq:z=b:=TM0.Stmt.write.inj (Φ Prod.snd he)
     exact eq▸m7 q.val q.property a r z hr
 · intro x
   let ⟨r,k⟩:=run x
   let o:=TM0.Machine.map_respects M sE sE (⟨js,Subtype.ext (v6 _ m.1)⟩:PointedMap L Q)
     Subtype.val m (fun _=>rfl) v6
   have a3u (q:L) (xs:J iS):
       TM0.Cfg.map sE js (⟨q,Tape.mk₁ xs⟩:TM0.Cfg iS L)=⟨js q,Tape.mk₁ xs⟩:=by
     simp [TM0.Cfg.map,Tape.map_mk₁,sE]
   let eq:TM0.Cfg.map sE js (TM0.init (Λ:=L) (fK x))=TM0.init (Λ:=Q) (fK x):=by
     unfold TM0.init
     rw [a3u]
     exact Φ (fun q=>TM0.Cfg.mk q (Tape.mk₁ (fK x))) (Subtype.ext (v6 _ m.1))
   obtain⟨b,⟨_,equ⟩,ok⟩:=StateTransition.tr_eval o ⟨m.1,eq⟩ k
   subst b
   rw [a3u] at ok
   exact⟨_,ok⟩
end Q2
end
section
open A6.e6
lemma kI (n) (w:d1) (a j) (k:(a,j)∈g9 n w):n a≤j∧j < n a+w.count a:=by
 induction w generalizing n with
 | nil=>simp [g9] at k
 | cons b w m=>
   rcases U4.mp k with d | d
   · obtain⟨rfl,rfl⟩:=Prod.mk.inj d
     simp
   · grind [c8,T5,List.count_nil]
lemma um (w:d1) (x i) (k:i < w.count x):∃l t,w=l++x::t∧l.count x=i:=by
 induction w generalizing i with
 | nil=>simp at k
 | cons a w m=>
   by_cases h:a=x
   · subst a
     cases i with
     | zero=>exact⟨[],w,rfl,rfl⟩
     | succ i=>
       let c:i < w.count x:=by simpa [T5] using k
       let ⟨l,t,e,d⟩:=m i c
       exact⟨x::l,t,by simp [e],by simp [d]⟩
   · let c:i < w.count x:=by simpa [T5,h,V2 h] using k
     let ⟨l,t,e,d⟩:=m i c
     exact⟨a::l,t,by simp [e],by simp [h,d]⟩
lemma a5j (w:d1) (x i) (d:i+1 < w.count x):∃l fD t,w=l++[x]++fD++[x]++t∧l.count x=i∧x∉fD:=by
 let ⟨l,lE,e,h⟩:=um w x i (by omega)
 let m:x∈lE:=by grind
 let ⟨fD,t,o,k⟩:=List.eq_append_cons_of_mem m
 exact⟨l,fD,t,by simp [e,o],h,k⟩
lemma a67 {α:Type} (a:α) (d l v:J α) (h:a∉l) (sub:(a::d).Sublist (l++v)):(a::d).Sublist v:=by induction l<;>grind
lemma a8j {α:Type} (l m t:J α) (a b y:α) (h:a∉l) (o:b∉t):[a,y,b].Sublist (l++(a::m++[b])++t)↔y∈m:=by
 constructor
 · intro sub
   rw [T7] at sub
   let d:=(a67 a _ l _ h sub).reverse
   simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,W0,X0] at d
   rw [T7] at d
   let gN:=(a67 b _ t.reverse _ (by simpa using o) d).reverse
   let fD:[a,y,b].Sublist (a::(m++[b])):=by simpa using gN
   let last:([y]++[b]).Sublist (m++[b]):=List.cons_sublist_cons.mp fD
   simpa using (List.append_sublist_append_right [b]).mp last
 · intro k
   let sub:([y]:J α).Sublist m:=by simpa using k
   have sub₂:=(List.append_sublist_append_right [b]).mpr sub
   exact List.sublist_append_of_sublist_left (A26 (sub₂.cons₂ a))
lemma gd (l fD t:d1) (x y) (d:x∉fD):f2 (l++[x]++fD++[x]++t) x (l.count x) y↔y∈fD:=by
 let n:=c8 (fun _=>0) (l++[x])
 let n':=c8 (fun _=>0) (l++[x]++fD++[x])
 let z:(c8 n fD) x=l.count x+1:=by
   simp [n,c8,U7.mpr d]
 let w:n' x=l.count x+2:=by
   simp [n',c8,U7.mpr d]
 let eq:e9 (l++[x]++fD++[x]++t)=
     e9 l++((x,l.count x)::g9 n fD++[(x,l.count x+1)])++g9 n' t:=by
   unfold e9
   simp only [w9,g9,n,n']
   simp [c8,U7.mpr d]
 let k:(x,l.count x)∉e9 l:=by
   intro h
   let v:=(kI (fun _=>0) l x _ h).2
   omega
 let o:(x,l.count x+1)∉g9 n' t:=by
   intro h
   let v:=(kI n' t x _ h).1
   omega
 unfold f2 ae
 rw [eq]
 constructor
 · rintro⟨j,u⟩
   exact n0 n fD (y,j) ((a8j _ _ _ _ _ _ k o).mp u)
 · intro m
   rw [←gi n fD] at m
   obtain⟨⟨a,j⟩,he,rfl⟩:=U2.mp m
   exact⟨j,(a8j _ _ _ _ _ _ k o).mpr he⟩
lemma a5m (v:d1) (h:ℕ→d1) (l k:d1) (x s t i r:ℕ) (ν:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (z:v.count x=r) (ε:s∈h x) (d:t∉h x) (κ:f2 (l++v.flatMap h++k) s i t) (m7:∀y,f2 v x i y→v.count y=r):∃y,f2 v x i y∧t∈h y∧v.count y=r∧x≠y:=by
 let ζ:(v.flatMap h).count s≤r:=by
   let c:=b9 s
   simp at c
   omega
 let u:=(oY l (v.flatMap h) k s i t r b9 ((aL h v x s r ν z ε ζ).2.2)).mp κ
 let bound:i+1 < v.count x:=by
   let ⟨j,μ⟩:=u
   let η:(s,i+1)∈e9 (v.flatMap h):=μ.mem (by simp)
   let π:=(kI (fun _=>0) _ s _ η).2
   omega
 let ⟨L,I,R,rW,o,cons⟩:=a5j v x i bound
 let ⟨p,q,split,_⟩:=List.eq_append_cons_of_mem ε
 let fK:h x=p++[s]++q:=by simpa [T7] using split
 obtain⟨_,_,_,w,θ,ι,_⟩:=
   uv h v L I R x s p q r rW cons fK z ζ
 let gI:t∈q++I.flatMap h++p:=by
   rw [←o,←ι,θ] at u
   exact (gd _ _ _ _ _ w).mp u
 let ⟨y,ξ,m⟩:=zG h I x s t p q fK gI d
 let gh:f2 v x i y:=by
   rw [rW,←o]
   exact (gd _ _ _ _ _ cons).mpr ξ
 exact⟨y,gh,m,m7 y gh,fun eq=>d (eq▸m)⟩
lemma uz (v:d1) (h l k x s t i r) (o:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (d:v.count x=r) (u:s∈h x) (m:f2 (l++v.flatMap h++k) s i t) (m7:∀y,f2 v x i y→v.count y=r):t∈h x∨∃y,f2 v x i y∧t∈h y∧v.count y=r∧x≠y:=by
 by_cases bound:t∈h x
 · exact .inl bound
 · exact .inr (a5m v h l k x s t i r o b9 d u bound m m7)
end
section
namespace F6
open A0 A9
def m2 (u:W):=g2 u u.length
lemma lO {u v:W} (s:u.Sublist v):u∈m2 v:=o1 v v.length u s.length_le s.subset
def a5d (u v:W):=(m2 v).any (fun l=>(m2 v).any (fun t=>decide (v=l++u++t)))
lemma b8r (u v):a5d u v=true↔eO u v:=by
 simp only [a5d,X7,U9]
 constructor
 · rintro⟨l,_,t,_,h⟩;exact⟨l,t,h⟩
 · rintro⟨l,t,rfl⟩
   exact⟨l,lO ((Z6 l u).trans (Z6 _ t)),t,lO (Y0 _ _),rfl⟩
def a7n (e:W→W→Z) (u v:W):=H9.via e (m2 u) u v
lemma b4f (R:eJ ℕ) (e) (h:∀u v,e u v=true↔R.step u v) (u v):a7n e u v=true↔m5 R.step u v:=by
 constructor
 · exact H9.sound _ (fun x y=>(h x y).mp) _
 · intro k3
   apply H9.eC _ (fun x y=>(h x y).mpr) _ _ k3
   intro x eR
   let d:=A08.mpr (eN R eR)
   exact o1 _ _ _ (Nat.le_of_eq d.length_eq.s) (fun _ m=>d.mem_iff.mpr m)
def vd (e:W→W→Z) (T u:W):=
 (m2 T).any fun v=>a7n e T v&&a5d u v
lemma b67 (R:eJ ℕ) (e) (h:∀u v,e u v=true↔R.step u v) (T u):vd e T u=true↔cM R T u:=by
 simp [vd,b4f R e h,b8r]
 constructor
 · rintro⟨v,_,p,f⟩;exact⟨v,p,f⟩
 · rintro⟨v,p,f⟩
   let d:=A08.mpr (eN R p)
   exact⟨v,o1 _ _ _ (Nat.le_of_eq d.length_eq.s) (fun _ m=>d.mem_iff.mpr m),p,f⟩
def a7x (e:W→W→Z) (T:W):dm ℕ→Z
 | none=>false
 | some u=>vd e T u
def b37 (e:W→W→Z) (T:W):dm ℕ→dm ℕ→Z
 | some u,some v=>vd e T u&&vd e T v&&a7n e u v
 | _,_=>false
def a71 (e:W→W→Z) (T:W) (a b:dm ℕ):=
 ((!a7x e T a)&&(!a7x e T b))||b37 e T a b
lemma a5g (R:eJ ℕ) (e) (d:∀u v,e u v=true↔R.step u v) (T a b):a71 e T a b=true↔Rel R T a b:=by
 have hR (x:dm ℕ):a7x e T x=true↔b43 R T x:=by
   cases x with
   | none=>simp [a7x,b43]
   | some u=>exact b67 R e d T u
 have no (x:dm ℕ):(!a7x e T x)=true↔¬b43 R T x:=by
   rw [←hR];cases a7x e T x<;>decide
 simp [a71,no,A0.Rel]
 apply or_congr_right
 cases a<;>cases b<;>simp [b37,b67 R e d,b4f R e d,and_assoc]
def eqB (R:eJ ℕ) (e:W→W→Z) (k:∀u v,e u v=true↔R.step u v) (T:W) (x y:Q R T):Z:=
 Quotient.liftOn₂ x y (a71 e T) (by
  intro a b c d h m
  apply Y7.mpr
  rw [a5g R e k,a5g R e k]
  exact⟨fun o=>nJ R (a6j R h) (nJ R o m),fun w=>nJ R h (nJ R w (a6j R m))⟩)
lemma eq_iff (R:eJ ℕ) (e) (d:∀u v,e u v=true↔R.step u v) (T x y):eqB R e d T x y=true↔x=y:=by
 induction x,y using Quotient.inductionOn₂ with | _ a b=>
  exact (a5g R e d T a b).trans ⟨fun h=>Quotient.sound (s:=b7s R T) h,fun h=>Quotient.exact h⟩
def b3r (R:eJ ℕ) (e:W→W→Z) (d:∀u v,e u v=true↔R.step u v) (T:W):A40 (Q R T):=
 fun x y=>decidable_of_bool _ (eq_iff R e d T x y)
end F6
end
section
namespace B0
open A2
structure pO (n:ℕ) where
 left:Z
 right:Z
 iH:Z
 f4:Z
 n9:Z
 m1:Z
 l:Option (F n)
 c:F n
 r:Option (F n)
 b:F n
 deriving DecidableEq
def c02 (n k:ℕ):r0:=List.replicate k true++List.replicate (n-k) false
def s0:Option (F n)→ℕ
 | none=>0
 | some a=>a.val+1
def iC {n:ℕ} (s:Option (F n)):=c02 (n+1) (s0 s)
def s9 (p:pO n):r0:=
 p.left::p.right::p.iH::p.f4::p.n9::p.m1::
  (iC p.l++(iC (some p.c)++(iC p.r++iC (some p.b))))
def p6 (n:ℕ):=6+4*(n+1)
lemma fY (s:Option (F n)):(iC s).length=n+1:=by
 let yP:s0 s≤n+1:=by cases s with
   | none=>simp [s0]
   | some a=>simp only [s0];have:=a.isLt;omega
 simp [iC,c02];omega
lemma tZ (p:pO n):(s9 p).length=p6 n:=by
 simp [s9,p6,fY];omega
lemma wk {a b:Option (F n)} (eq:iC a=iC b):a=b:=by
 let d:=Φ (List.count true) eq
 have zero (k:ℕ):(List.replicate k false).count true=0:=by grind
 simp [iC,c02,zero] at d
 cases a<;>cases b<;>simp_all [s0,Fin.ext_iff]
lemma qP {p q:pO n} (eq:s9 p=s9 q):p=q:=by
 cases p with
 | mk l r t b u0 d w x v o=>
   cases q with
   | mk l' r' t' b' u0' col' ll' cc' rr' bb'=>
     simp [s9] at eq
     obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,eq⟩:=eq
     let ⟨h,e⟩:=List.append_inj eq ((fY _).trans (fY _).s)
     let ⟨m,e⟩:=List.append_inj e ((fY _).trans (fY _).s)
     let ⟨k,u⟩:=List.append_inj e ((fY _).trans (fY _).s)
     have z:=wk h;have ζ:=W7 (wk m)
     have ε:=wk k;have y:=W7 (wk u)
     subst_vars;rfl
structure b2 (n:ℕ) where
 c7:F n→Z
 f8:Z→F n
 accept:F n
 e0:f8 true≠accept
 next:Option (F n)→F n→Option (F n)→Option (F n)
def kH (M:b2 n) (p:pO n):=
 M.next p.l p.c p.r=some p.b∧
 p.left=p.l.isNone∧p.right=p.r.isNone∧M.c7 p.c=p.left∧
 (p.left=true→p.m1=false)∧
 (p.iH=true→p.n9=false∧p.c=M.f8 p.left)∧
 (p.f4=true→p.left=true→p.c=M.accept)
def d3 (M:b2 n) (b5:r0):=∃p,s9 p=b5∧kH M p
def kY (p q:pO n):=
 p.right=false∧q.left=false∧p.iH=q.iH∧p.f4=q.f4∧
 p.n9=q.n9∧p.m1≠q.m1∧q.l=some p.c∧p.r=some q.c
def ro (p q:pO n):=
 p.f4=false∧q.iH=false∧p.left=q.left∧p.right=q.right∧
 p.m1=q.m1∧p.n9≠q.n9∧p.b=q.c
def e7 (n : ℕ) : j3 where
  k5 := fun x y => ∃ p q : pO n, s9 p = x ∧ s9 q = y ∧ kY p q
  s5 := fun x y => ∃ p q : pO n, s9 p = x ∧ s9 q = y ∧ ro p q
  left := fun t => t[0]?.getD false
  right := fun t => t[1]?.getD false
  iH := fun t => t[2]?.getD false
  f4 := fun t => t[3]?.getD false
  n9 := fun t => t[4]?.getD false
  m1 := fun t => t[5]?.getD false
def gC (u0:ℕ→F n) (x:ℕ):=if x=0 then none else some (u0 (x-1))
def cZ (u0:ℕ→F n) (w x:ℕ):=if x+1=w then none else some (u0 (x+1))
def au (i:ℕ):Z:=decide (i%2=1)
structure Run (M : b2 n) (w s : ℕ) where
  k1 : 0 < w
  l7 : ℕ → ℕ → F n
  c6 : ∀ x, x < w → l7 0 x = M.f8 (decide (x = 0))
  s7 : ∀ y, y ≤ s → ∀ x, x < w → M.c7 (l7 y x) = decide (x = 0)
  q1 : ∀ y, y < s → ∀ x, x < w →
    M.next (gC (l7 y) x) (l7 y x) (cZ (l7 y) w x) = some (l7 (y+1) x)
  accept : l7 s 0 = M.accept
  c4g : ∀ x, x < w →
    M.next (gC (l7 s) x) (l7 s x) (cZ (l7 s) w x) = some (l7 s x)
variable {n w s : Nat} {M : b2 n}
lemma a9r (R : Run M w s) : 0 < s := by
  cases s with
  | zero =>
    exact False.elim (M.e0 (by simpa using ((R.c6 0 R.k1).symm.trans R.accept)))
  | succ => omega
def ff (R : Run M w s) (d y x : ℕ) : pO n where
  left := decide (x = 0)
  right := decide (x+1 = w)
  iH := decide (y = 0)
  f4 := decide (y = s+d)
  n9 := au y
  m1 := au x
  l := gC (R.l7 (min y s)) x
  c := R.l7 (min y s) x
  r := cZ (R.l7 (min y s)) w x
  b := R.l7 (min (y+1) s) x
lemma b59 (R : Run M w s) (d y x : ℕ) (k : x < w) :
    kH M (ff R d y x) := by
  refine ⟨?_,?_,?_,R.s7 _ (Nat.min_le_right ..) _ k,?_,?_,?_⟩
  · by_cases h : y < s
    · simpa [ff,Nat.min_eq_left (by omega : y ≤ s),Nat.min_eq_left (by omega : y+1 ≤ s)] using R.q1 y h x k
    · simpa [ff,Nat.min_eq_right (by omega : s ≤ y),Nat.min_eq_right (by omega : s ≤ y+1)] using R.c4g x k
  · by_cases e : x = 0 <;> simp [ff,gC,e]
  · by_cases e : x+1 = w <;> simp [ff,cZ,e]
  · intro h; have e : x = 0 := of_decide_eq_true h; simp [ff,au,e]
  · intro h; have e : y = 0 := of_decide_eq_true h; simpa [ff,au,e] using R.c6 x k
  · intro a b
    simpa [ff,(of_decide_eq_true b),(of_decide_eq_true a),Nat.min_eq_right (by omega : s ≤ s+d)] using R.accept
lemma b3y (x:ℕ):au x≠au (x+1):=by grind [au]
lemma k5 (R : Run M w s) (d y x : ℕ) (h : x+1 < w) :
    kY (ff R d y x) (ff R d y (x+1)) := by
  refine ⟨?_,?_,rfl,rfl,rfl,b3y _,?_,?_⟩
  · simp [ff,show x+1≠w by omega]
  · simp [ff]
  · simp [ff,gC]
  · simp [ff,cZ,show x+1≠w by omega]
lemma s5 (R : Run M w s) (d y x : ℕ) (h : y < s+d) :
    ro (ff R d y x) (ff R d (y+1) x) := by
  refine ⟨?_,?_,rfl,rfl,rfl,b3y _,rfl⟩
  · simp [ff,show y≠s+d by omega]
  · simp [ff]
structure i6 (M : b2 n) (y1 cS : ℕ) where
  jP : 0 < y1
  gx : 0 < cS
  b5 : ℕ → ℕ → r0
  dA : ∀ y, y < cS → ∀ x, x < y1 → d3 M (b5 y x)
  al : ∀ y, y < cS → ∀ x, x < y1 →
    (e7 n).left (b5 y x) = decide (x = 0) ∧ (e7 n).right (b5 y x) = decide (x+1 = y1) ∧
    (e7 n).iH (b5 y x) = decide (y = 0) ∧ (e7 n).f4 (b5 y x) = decide (y+1 = cS) ∧
    (e7 n).n9 (b5 y x) = au y ∧ (e7 n).m1 (b5 y x) = au x
  right : ∀ y, y < cS → ∀ x, x+1 < y1 → (e7 n).k5 (b5 y x) (b5 y (x+1))
  r5 : ∀ y, y+1 < cS → ∀ x, x < y1 → (e7 n).s5 (b5 y x) (b5 (y+1) x)
def c0u (R : Run M w s) (d : ℕ) : i6 M w (s+d+1) where
  jP := R.k1
  gx := by omega
  b5 := fun y x => s9 (ff R d y x)
  dA := fun y _ x h => ⟨_,rfl,b59 R d y x h⟩
  al := by
    intro y _ x _
    simp [e7,s9,ff]
  right := fun y _ x h => ⟨_,_,rfl,rfl,k5 R d y x h⟩
  r5 := fun y k x _ => ⟨_,_,rfl,rfl,s5 R d y x (by omega)⟩
lemma a28 (R : Run M w s) (k) :
    ∃ h, 1 < h ∧ k < 2*(w*h) ∧ Nonempty (i6 M w h) := by
  have d := a9r R
  let h := s+k+1
  have size : h ≤ w*h := by simpa using A29 h R.k1
  exact ⟨h,by dsimp [h]; omega,by dsimp [h] at *; omega,⟨c0u R k⟩⟩
end B0
end
section
open A2 A6.e6
abbrev bG:=ℕ×k8
def aj (r:ℕ) (d:r0→Prop) (a1:k0) (w:W) (s:ℕ):J bG→Prop
 | []=>True
 | (b,c)::y2=>a4 r d a1 w (r9 r s b c)∧aj r d a1 w b y2
def f9 (s:ℕ):J bG→ℕ
 | []=>s
 | (b,_)::y2=>f9 b y2
lemma jJ {r d a1 w} (s p f):a4 r d a1 w (mW r s p f)↔aj r d a1 w s p∧a4 r d a1 w (f (f9 s p)):=by
 induction p generalizing s with
 | nil=>simp [mW,aj,f9]
 | cons p k h=>rcases p with ⟨b,c⟩;simp [mW,a4,aj,f9,h,and_assoc]
def eI (r:ℕ) (d:r0→Prop) (a1:k0) (w:W) (s b J:ℕ):Prop:=
 ∃p,aj r d a1 w s p∧f9 s p=b∧p.length≤J
lemma dj {r allow a1 w} (s J):eI r allow a1 w s s J:=
 ⟨[],True.intro,rfl,Nat.zero_le _⟩
lemma qO {r d a1 w s t} (c) (h:a4 r d a1 w (r9 r s t c)):eI r d a1 w s t 1:=
 ⟨[(t,c)],⟨h,True.intro⟩,rfl,Nat.le_refl _⟩
lemma gm {r d a1 w s b n m} (h : eI r d a1 w s b n) (o : n ≤ m) :
    eI r d a1 w s b m := by
  let ⟨p,v,e,k⟩ := h; exact ⟨p,v,e,A03 k o⟩
lemma b68 {r d a1 w} (a p q):aj r d a1 w a (p++q)↔aj r d a1 w a p∧aj r d a1 w (f9 a p) q:=by
 induction p generalizing a with
 | nil=>simp [aj,f9]
 | cons k p h=>obtain⟨b,c⟩:=k;simp [aj,f9,h,and_assoc]
lemma a4y (a p q):f9 a (p++q)=f9 (f9 a p) q:=by
 induction p generalizing a with
 | nil=>rfl
 | cons h p d=>exact d h.1
lemma fO {r d a1 w a b c i j} (h:eI r d a1 w a b i) (g:eI r d a1 w b c j):eI r d a1 w a c (i+j):=by
 let ⟨p,o,k,u⟩:=h
 let ⟨q,m,eq,v⟩:=g
 exact⟨p++q,(b68 ..).mpr ⟨o,k.symm▸m⟩,
        by rw [a4y,k,eq],by simp;omega⟩
abbrev V (r:ℕ) (d:r0→Prop) (a1:k0) (w:W):=a4 r d a1 w
lemma oC {r d a1 w} (h):V r d a1 w (dJ h)↔∀q∈h,V r d a1 w q:=by induction h<;>grind [dJ,a4]
lemma hO {r d a1 w} (s:d4) (h:V r d a1 w (s.g1 r)):
 let a:=if s.w2 then s.a8.a7 else s.a8.a2
 s.q1.length≤6∧aj r d a1 w a s.q1∧
 V r d a1 w (i7 r (f9 a s.q1) s.g3 s.z8):=by grind [d4.g1,dJ,a4,jJ]
lemma aq {r h a1 w a b b5} (bound:A1.g7 r w) (d:V r h a1 w (.l4 a b b5)):w.count a=r∧w.count b=r:=by
 let ⟨k,m,_,c5,eq⟩:=d
 let n:=Φ List.length eq
 simp [jm a b k,d5,dH] at n
 let u:=bound a;have o:=bound b
 cases c5<;>simp [pair] at n<;>omega
lemma po {r h a1 w} {n:h7} (d:V r h a1 w (e5 n)):eI r h a1 w n.a2 n.a7 1∧eI r h a1 w n.a7 n.a2 1:=
 ⟨qO (.l4 n.b5 false) d,qO (.l4 n.b5 true) d⟩
lemma b69 (n w a i)
    (h : (a,i) ∈ g9 n w) : n a ≤ i := by
  induction w generalizing n with
  | nil => simp [g9] at h
  | cons b w m =>
    rcases U4.mp h with d|k
    · cases d; exact Nat.le_refl _
    · let z := m (c8 n [b]) k; simp [c8] at z; omega
lemma hZ (n w) : (g9 n w).Nodup := by
  induction w generalizing n with
  | nil => simp [g9]
  | cons a w k =>
    apply W1.mpr
    refine ⟨fun d => ?_, k _⟩
    let h := b69 (c8 n [a]) w a (n a) d
    simp [c8] at h 
lemma b5i {r d a1 w} (a b:h7) (j6:V r d a1 w (o4 [a.a2,a.a7] [b.a2,b.a7])):V r d a1 w (o4 [a.a2] [b.a2]):=by
 rcases j6 with h|h
 · left;exact⟨h.1,True.intro⟩
 · right;exact⟨h.1,True.intro⟩
lemma b9e {r d a1 w} (b9:A1.g7 r w) (p:F 5) (a b:h7) (z:V r d a1 w (j5 p a b)):V r d a1 w (r9 r a.a2 b.a2 (.y7 p false))∧V r d a1 w (r9 r b.a2 a.a2 (.y7 p true)):=by
 let ⟨y,ε,j6,o8,_⟩:=z
 let i:=3+2*p.val
 let k:=[(a.a2,i),(b.a2,i),(a.a2,i+1),(b.a2,i+1)]
 let sub:k.Sublist [(a.a2,i),(a.a7,i),(b.a2,i),(b.a7,i),
           (a.a2,i+1),(a.a7,i+1),(b.a2,i+1),(b.a7,i+1)]:=by
   exact .cons₂ _ (.cons _ (.cons₂ _ (.cons _ (.cons₂ _ (.cons _ (.cons₂ _ (List.nil_sublist _)))))))
 let h:V r d a1 w (.o8 k):=
   ⟨fun e x=>o8.1 e (sub.subset x),sub.trans o8.2⟩
 let ζ:=(hZ (fun _=>0) w).sublist h.2
 let v:a.a2≠b.a2:=by grind
 let u:=(aq b9 y).1
 let o:=(aq b9 ε).1
 let m:=b5i a b j6
 exact⟨⟨v,u,o,m,h,True.intro⟩,⟨V2 v,o,u,m.s,h,True.intro⟩⟩
def y9 (r:ℕ) (d:r0→Prop) (a1:k0) (w:W) (a b:h7):=
 eI r d a1 w a.a2 b.a2 1∧eI r d a1 w b.a2 a.a2 1
lemma pF {r d a1 w} (b9:A1.g7 r w) (n) (k:n < 5) {a b} (h:V r d a1 w (j5 n a b)):y9 r d a1 w a b:=by
 let ⟨f,g⟩:=b9e b9 ⟨n,k⟩ a b h
 exact⟨qO _ f,qO _ g⟩
lemma gL {r d a1 w k a b} (b9 : A1.g7 r w)
    (h : V r d a1 w (j7 k a b)) : y9 r d a1 w a b :=
  pF b9 _ (by split <;> decide) h.2.1
lemma lL {r d a1 w k a b} (b9 : A1.g7 r w)
    (h : V r d a1 w (s6 k a b)) : y9 r d a1 w a b :=
  pF b9 _ (by split <;> decide) h.2
lemma vF {r h a1 w m a b} (b9 : A1.g7 r w) (d)
    (k : V r h a1 w (w6 m a b d)) : y9 r h a1 w a b := by
  cases d with
  | right => exact gL b9 k
  | left => exact (gL b9 k).s
  | r5 => exact lL b9 k
  | up => exact (lL b9 k).s
lemma h9 {r h a1 w m a b d}
    (k : V r h a1 w (w6 m a b d)) : V r h a1 w (e5 b) := by
  cases d with
  | right => exact k.2.1.2.1
  | left => exact k.2.1.1
  | r5 => exact k.2.2.1
  | up => exact k.2.1
lemma aw {r d a1 w a c5} (m:V r d a1 w (o5 a c5)):V r d a1 w (e5 a):=⟨m.1,m.2.1,m.2.2.1,c5,m.2.2.2.2⟩
end
section
open A6.e6 A2
lemma wT (d w) (n n':ℕ→ℕ) (uE:∀a∈d,n a=n' a):g9 n (a0 d w)=(g9 n' w).filter (fun e=>decide (e.1∈d)):=by
 induction w generalizing n n' with
 | nil=>rfl
 | cons a w m=>
   by_cases h:a∈d
   · grind [a0,A11,g9,c8]
   · grind [a0,A11,V1,g9,c8]
lemma pX (d w):(e9 (a0 d w)).Sublist (e9 w):=by
 rw [e9,wT d w (fun _=>0) (fun _=>0) (fun _ _=>rfl)]
 exact Z0 ..
lemma a4v {a b} (d:a≠b) (b5 c5):[(a,0),(a,1),(b,0),(a,2),(b,1),(b,2)].Sublist (e9 (d5 a b b5 c5)):=by
 let ut:∃t:d1,d5 a b b5 c5=[a,a,b,a,b,b]++t:=by
   unfold d5 f6
   simp only [T7]
   exact⟨_,rfl⟩
 let ⟨t,e⟩:=ut
 rw [e,e9,w9]
 let aE:g9 (fun _=>0) [a,a,b,a,b,b]=[(a,0),(a,1),(b,0),(a,2),(b,1),(b,2)]:=by
   simp [g9,c8,d,V2 d]
 rw [aE]
 exact Z6 ..
lemma tn {z a b b5} (h:a≠b) (d:be z a b b5):f2 z a 1 b∧f2 z b 0 a∧ae z [(a,1),(b,0)]:=by
 let ⟨c5,eq⟩:=d
 let f8:=a4v h b5 c5
 rw [←eq] at f8
 let sub:=f8.trans (pX [a,b] z)
 refine⟨⟨0,?_⟩,⟨2,?_⟩,?_⟩
 · exact (List.Sublist.cons _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _))))).trans sub
 · exact (List.Sublist.cons _ (.cons _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _)))))).trans sub
 · exact (List.Sublist.cons _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _)))).trans sub
lemma zC {r d a1 z a b c} (u:a4 r d a1 z (r9 r a b c)):(∃i,j2 i∧f2 z a i b)∧(∃i,0 < i∧(ae z [(a,i),(b,0)]∨ae z [(b,i),(a,0)])):=by
 cases c with
 | l4 b5 o=>
   cases o
   · let ⟨v,_,_,k⟩:=u
     let ⟨r1,_,h⟩:=tn v k
     exact⟨⟨1,by simp [j2],r1⟩,⟨1,by decide,.inl h⟩⟩
   · let ⟨x,_,_,k⟩:=u
     let ⟨_,r1,h⟩:=tn x k
     exact⟨⟨0,by simp [j2],r1⟩,⟨1,by decide,.inr h⟩⟩
 | y7 t9 o=>
   let i:=3+2*t9.val
   let w:j2 i:=by have:=t9.isLt;unfold i j2;omega
   let j6:a4 r d a1 z (o4 [a] [b]):=u.2.2.2.1
   let h:ae z [(a,2),(b,0)]∨ae z [(b,2),(a,0)]:=by
     rcases j6 with e | e
     · exact .inl e.1.2
     · exact .inr e.1.2
   refine⟨⟨i,w,?_⟩,⟨2,by decide,h⟩⟩
   cases o
   · let m:=u.2.2.2.2.1.2
     exact⟨i,(List.Sublist.cons_cons _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _)))).trans m⟩
   · let m:=u.2.2.2.2.1.2
     exact⟨i+1,(List.Sublist.cons _ (.refl _)).trans m⟩
lemma sn {r d a1 z a b c} (h:a4 r d a1 z (r9 r a b c)):∃i,j2 i∧f2 z a i b:=(zC h).1
lemma eF (n) (w : d1) {a i} (h : (a,i) ∈ g9 n w) :
    n a ≤ i ∧ i < n a + w.count a := by
  induction w generalizing n with
  | nil => simp [g9] at h
  | cons b w d =>
    rcases U4.mp h with head | tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj head
      simp
    · let z := d _ tail
      by_cases e : b = a
      · subst b; simp [c8] at z ⊢; omega
      · simp [c8,e] at z ⊢; omega
lemma a1p {z f t : d1} {a b i} (eq : z = f ++ t)
    (o : f.count a ≤ i) (k1 : 0 < f.count b) : ¬ ae z [(a,i),(b,0)] := by
  intro e
  let h : [(a,i),(b,0)].Sublist (e9 f ++ g9 (c8 (fun _ => 0) f) t) := by
    simpa [ae, eq, e9, w9] using e
  let first : (a,i) ∉ e9 f := by
    intro mem
    let m := (eF (fun _ => 0) f mem).2
    simp at m
    omega
  let last : (b,0) ∉ g9 (c8 (fun _ => 0) f) t := by
    intro mem
    have := eF (c8 (fun _ => 0) f) t mem
    simp [c8] at this
    omega
  have d {α : Type} {x y : α} {l k : J α} (n : x ∉ l)
      (s : [x,y].Sublist (l ++ k)) : [x,y].Sublist k := by
    induction l with
    | nil => exact s
    | cons j l u =>
      cases s with
      | cons _ y2 => exact u (fun e => n (by simp [e])) y2
      | cons_cons _ _ => exact (n (by simp)).elim
  exact last ((d first h).subset (by simp))
lemma uX (x:ℕ) (v:d1) (gh:x∈v):∃l t,v=l++x::t∧x∉l:=by
 induction v with
 | nil=>simp at gh
 | cons a v h=>
   by_cases e:a=x
   · subst a;exact⟨[],v,rfl,by simp⟩
   · grind
lemma eU {r : ℕ} {v : d1} {h : ℕ → d1}
    {l t : d1} {x a b i : ℕ} (u : 0 < r)
    (bound : A1.g7 r (l ++ v.flatMap h ++ t))
    (o : v.count x = r) (η : a ∈ h x) (θ : b ∈ h x) (κ : 0 < i) :
    ¬ ae (l ++ v.flatMap h ++ t) [(a,i),(b,0)] := by
  let ζ : x ∈ v := U5.mp (o ▸ u)
  let ⟨aE,w7,rW,k⟩ := uX x v ζ
  have d (j : ℕ) (mem : j ∈ h x) : (l ++ aE.flatMap h ++ h x).count j = 1 := by
    let ι := bound j
    simp at ι
    let ⟨one,aL,uq⟩ := aL h v x j r u o mem (by omega)
    let m : j ∉ aE.flatMap h := by
      intro z
      let ⟨y,w,ε⟩ := U1.mp z
      exact aL y (by simp [rW,w]) (fun e => k (e ▸ w)) ε
    let left : l.count j = 0 := by omega
    simp [left,U7.mpr m,one]
  let eq : l ++ v.flatMap h ++ t = (l ++ aE.flatMap h ++ h x) ++ (w7.flatMap h ++ t) := by
    simp [rW]
  exact a1p eq (by rw [d a η]; omega) (by rw [d b θ]; decide)
lemma kd {r k a1} {v:d1} {h l t x a b c} (u:0 < r) (bound:A1.g7 r (l++v.flatMap h++t)) (o:v.count x=r) (w:a∈h x) (z:a4 r k a1 (l++v.flatMap h++t) (r9 r a b c)):b∉h x:=by
 intro y
 let ⟨i,m,d⟩:=(zC z).2
 rcases d with d | d
 · exact eU u bound o w y m d
 · exact eU u bound o y w m d
end
section
open A6.e6 A2
def cI (d:ℕ→ℕ) (e:q4):q4:=(d e.1,e.2)
lemma uj (d w) (n n':ℕ→ℕ) (h:∀a∈d,n a=n' a):(g9 n w).filter (fun e=>decide (e.1∈d))=g9 n' (a0 d w):=by
 induction w generalizing n n' with
 | nil=>rfl
 | cons a w o=>
   by_cases k:a∈d
   · grind [g9,a0,A11,c8]
   · grind [g9,a0,A11,V1,c8]
lemma fJ (d w) (k:J q4) (h:∀e∈k,e.1∈d) (o:ae w k):ae (a0 d w) k:=by
 let bU:=o.filter (fun e=>decide (e.1∈d))
 let m:k.filter (fun e=>decide (e.1∈d))=k:=by
   apply Y9.mpr;simpa using h
 rw [m] at bU
 unfold ae e9 at*
 rw [uj d w _ (fun _=>0) (fun _ _=>rfl)] at bU
 exact bU
lemma uJ (h w k) (d:ae (a0 h w) k):ae w k:=by
 unfold ae e9 at*
 rw [←uj h w (fun _=>0) _ (fun _ _=>rfl)] at d
 exact d.trans (Z0 ..)
lemma b0f (d) (w k:W) (n n':ℕ→ℕ) (h:∀a∈w,a∈k) (o:∀a∈k,∀b∈k,d a=d b→a=b) (m:∀a∈k,n a=n' (d a)):(g9 n w).map (cI d)=g9 n' (w.map d):=by
 induction w generalizing n n' with
 | nil=>rfl
 | cons a w x=>
   let v:=h a (by simp)
   simp [g9,cI,m a v,true_and]
   apply x _ _ (fun b u=>h b (by simp [u]))
   intro b u
   by_cases eq:a=b
   · subst b;simp [c8,m a v]
   · grind [c8]
lemma mX {r:ℕ} {v l k:W} {h:ℕ→W} (υ:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (m:W) (d:ℕ→ℕ) (i0:∀a∈m,v.count (d a)=r∧a∈h (d a)) (η:∀a∈m,∀b∈m,d a=d b→a=b):(a0 m (l++v.flatMap h++k)).map d=a0 (m.map d) v:=by
 have aL (a) (u:a∈m):=
   aL h v (d a) a r υ (i0 a u).1 (i0 a u).2
     (by have:=b9 a;simp only [U8] at this;omega)
 have bB (a) (u:a∈m):=zg
   (v.flatMap h) l k a r (aL a u).2.2 (b9 a)
 rw [f3,f3,(cC m l (fun a ι u=>(bB a u).1 ι)),(cC m k (fun a ι u=>(bB a u).2 ι)),W0,X8]
 have a2 (x) (hx:x∈v) (a) (u:a∈m) (o:a∈h x):d a=x:=by
   by_cases eq:x=d a
   · exact eq.s
   · exact ((aL a u).2.1 x hx eq o).elim
 have θ (x) (hx:x∈v):
     (a0 m (h x)).map d=a0 (m.map d) [x]:=by
   by_cases mem:x∈m.map d
   · let ⟨a,u,eq⟩:=U2.mp mem
     have y (b) (ε:b∈a0 m (h x)):b=a:=by
       let ⟨o,z⟩:=W2.mp ε
       let ν:b∈m:=by simpa using z
       exact η b ν a u ((a2 x hx b ν o).trans eq.s)
     let ρ:(a0 m (h x)).count a=1:=by
       rw [a0,List.count_filter (by simpa using u),←eq,(aL a u).1]
     let μ:=List.count_eq_length.mpr (fun b ε=>(y b ε).s)
     let one:a0 m (h x)=List.replicate 1 a:=
       List.eq_replicate_iff.mpr ⟨μ.symm.trans ρ,y⟩
     rw [one]
     simp only [a0,A11,mem,decide_true,if_true,List.filter_nil,W9,List.replicate_zero,X4,A25,eq]
   · let none:=cC m (h x) (fun a o u=>
       mem (U2.mpr ⟨a,u,a2 x hx a u o⟩))
     rw [none]
     simp only [a0,A11,mem,decide_false,V1,if_false,List.filter_nil,A25]
 have κ (w:W) (sub:∀x∈w,x∈v):
     (a0 m (w.flatMap h)).map d=a0 (m.map d) w:=by
   induction w with
   | nil=>rfl
   | cons a ξ τ=>
     change (a0 m (h a++ξ.flatMap h)).map d=a0 (m.map d) ([a]++ξ)
     rw [f3,A06,f3,θ a (sub a (by simp)),
       τ (fun b ε=>sub b (by simp [ε]))]
 exact κ v (fun _ ζ=>ζ)
lemma a8w {r} {v l k:W} {h} (z:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (m:W) (d) (i0:∀a∈m,v.count (d a)=r∧a∈h (d a)) (x:∀a∈m,∀b∈m,d a=d b→a=b) (u:J q4) (w:∀e∈u,e.1∈m) (y:ae (l++v.flatMap h++k) u):ae v (u.map (cI d)):=by
 let o:=fJ m _ u w y
 apply uJ (m.map d)
 let c0a:=o.map (cI d)
 unfold ae e9 at*
 rw [b0f d _ m _ (fun _=>0) (fun a ε=>by have:=(W2.mp ε).2;simpa using this) x (fun _ _=>rfl),
   mX z b9 m d i0 x] at c0a
 exact c0a
lemma jM (d a b) (b5:r0) (c5):(d5 a b b5 c5).map d=d5 (d a) (d b) b5 c5:=by
 have h (c:Z):(pair a b c).map d=pair (d a) (d b) c:=by cases c<;>rfl
 let k:(b5.flatMap (pair a b)).map d=b5.flatMap (pair (d a) (d b)):=by
   induction b5 with
   | nil=>rfl
   | cons c b5 m=>simp [h,m]
 simp only [d5,f6,A06,h,k]
 rfl
lemma a7l {r:ℕ} {v l k:W} {h:ℕ→W} {x y s t:ℕ} (ι:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (z:v.count x=r) (w:v.count y=r) (u:x≠y) (ε:s∈h x) (η:t∈h y):∃d:ℕ→ℕ,d s=x∧d t=y∧(∀a∈[s,t],v.count (d a)=r∧a∈h (d a))∧(∀a∈[s,t],∀b∈[s,t],d a=d b→a=b):=by
 let hy':y∈v:=U5.mp (by omega)
 let o:s≠t:=by
   intro eq
   let m:=aL h v x s r ι z ε
     (by have:=b9 s;simp at this;omega)
   exact m.2.1 y hy' (V2 u) (eq▸η)
 let d:=fun a=>if a=s then x else y
 let p:d s=x:=by simp [d]
 let q:d t=y:=by simp [d,V2 o]
 refine⟨d,p,q,?_,?_⟩
 · intro a mem
   simp [or_false] at mem
   rcases mem with rfl | rfl
   · exact p.symm▸And.intro z ε
   · exact q.symm▸And.intro w η
 · grind
lemma mM {r} {v l k:W} {h x y s t} (o:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (u:v.count x=r) (z:v.count y=r) (m:x≠y) (w:s∈h x) (ε:t∈h y) (b5 c5) (eq:a0 [s,t] (l++v.flatMap h++k)=d5 s t b5 c5):a0 [x,y] v=d5 x y b5 c5:=by
 let ⟨d,p,q,i0,inj⟩:=a7l o b9 u z m w ε
 let e:=mX o b9 [s,t] d i0 inj
 rw [eq,jM] at e
 simpa [X4,A25,p,q] using e.s
lemma mT {r:ℕ} {v l k:W} {h:ℕ→W} {o:r0→Prop} {a1:k0} (ζ:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (m:W) (d:ℕ→ℕ) (i0:∀a∈m,v.count (d a)=r∧a∈h (d a)) (x:∀a∈m,∀b∈m,d a=d b→a=b) (u:J q4) (w:∀e∈u,e.1∈m) (y:a4 r o a1 (l++v.flatMap h++k) (.o8 u)):a4 r o a1 v (.o8 (u.map (cI d))):=by
 let ⟨z,o8⟩:=y
 refine⟨?_,a8w ζ b9 m d i0 x u w o8⟩
 rintro e ε
 obtain⟨a,η,rfl⟩:=U2.mp ε
 exact z a η
lemma tg {r:ℕ} {m:r0→Prop} {a1:k0} {v l k:W} {h:ℕ→W} {x y s t:ℕ} (η:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (ζ:v.count x=r) (θ:v.count y=r) (w:x≠y) (ι:s∈h x) (κ:t∈h y) (c:k8):a4 r m a1 (l++v.flatMap h++k) (r9 r s t c)→a4 r m a1 v (r9 r x y c):=by
 cases c with
 | l4 b5 z=>
   cases z
   · rintro⟨_,ε,s9,c5,eq⟩
     exact⟨w,ε,s9,c5,mM η b9 ζ θ w ι κ b5 c5 eq⟩
   · rintro⟨_,ε,s9,c5,eq⟩
     exact⟨V2 w,ε,s9,c5,mM η b9 θ ζ (V2 w) κ ι b5 c5 eq⟩
 | y7 t9 z=>
   let ⟨d,p,q,i0,inj⟩:=a7l η b9 ζ θ w ι κ
   let pQ:=@mT r v l k h m a1 η b9 [s,t] d i0 inj
   have left (i j:ℕ) (sig:a4 r m a1 (l++v.flatMap h++k) (aA s i t j)):
       a4 r m a1 v (aA x i y j):=by
     let o:=pQ [(s,i),(t,j)] (by simp) sig
     simpa [cI,p,q,aA] using o
   have right (i j:ℕ) (sig:a4 r m a1 (l++v.flatMap h++k) (aA t i s j)):
       a4 r m a1 v (aA y i x j):=by
     let o:=pQ [(t,i),(s,j)] (by simp) sig
     simpa [cI,p,q,aA] using o
   intro r8
   let ⟨_,_,_,j6,u,_⟩:=r8
   refine⟨w,ζ,θ,?_,?_,True.intro⟩
   · rcases j6 with ⟨o,_⟩ | ⟨o,_⟩
     · exact Or.inl ⟨left 2 0 o,True.intro⟩
     · exact Or.inr ⟨right 2 0 o,True.intro⟩
   · let i:=3+2*t9.val
     cases z with
     | false=>
       let o:=pQ [(s,i),(t,i),(s,i+1),(t,i+1)] (by simp) u
       simpa [cI,p,q,i] using o
     | true=>
       let o:=pQ [(t,i),(s,i),(t,i+1),(s,i+1)] (by simp) u
       simpa [cI,p,q,i] using o
end
section
namespace E4
open A6.e6 A2
def c4m (v:d1) (h:ℕ→d1) (x i r:ℕ):q9→Prop
 | .l9 _=>False
 | .x7 k=>∃d:ℕ→ℕ,k.length=5∧(x::k.map d).Nodup∧
     ∀a∈k,f2 v x i (d a)∧a∈h (d a)∧v.count (d a)=r
lemma iv {r d a1 z} (h):a4 r d a1 z (dJ h)↔∀q∈h,a4 r d a1 z q:=by induction h<;>grind [dJ,a4]
lemma aN {r d a1 z} (h:J ℕ):a4 r d a1 z (u9 h)↔h.Pairwise (fun a b=>¬A5.n4 r z a b):=by induction h<;>simp_all [u9,a4,iv,List.pairwise_cons]
lemma cJ (v:d1) (h:ℕ→d1) (l k:d1) (x s i r:ℕ) (hr:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (σ:v.count x=r) (φ:s∈h x) (m7:∀y,f2 v x i y→v.count y=r) {u a1} (d:q9) (ν:a4 r u a1 (l++v.flatMap h++k) (i7 r s i d)):c4m v h x i r d:=by
 let z:=l++v.flatMap h++k
 let μ:∀j,(v.flatMap h).count j≤r:=by
   intro a
   let c:=b9 a
   simp at c
   omega
 have κ (a y:ℕ) (ρ:v.count y=r) (o:a∈h y):z.count a=r:=by
   have b2u:=(aL h v y a r hr ρ o (μ a)).2.2
   have c:=b9 a
   simp [z] at*
   omega
 have mG (y a b:ℕ) (ρ:v.count y=r) (o:a∈h y) (υ:b∈h y):
     A5.n4 r z a b:=by
   let π:A5.b9 r z:=by
     intro c
     rw [n2]
     exact b9 c
   exact A5.qW ⟨l,k,rfl⟩ π
     (N3.b0w v h y ρ μ a b o υ)
 cases d with
 | l9 a=>
   obtain⟨⟨_,gh⟩,bad⟩:=ν
   change z.count a < r at bad
   rcases uz v h l k x s a i r hr b9 σ φ gh m7 with
       χ | ⟨y,_,ay,ρ,_⟩
   · have:=κ a x σ χ
     omega
   · have:=κ a y ρ ay
     omega
 | x7 ι=>
   change a4 r u a1 z (dJ _) at ν
   let ω:=(iv _).mp ν
   let len:ι.length=5:=ω (.o2 _) (by simp)
   let ψ:=(aN (s::ι)).mp (ω _ (by simp))
   let ⟨ε,ζ⟩:=List.pairwise_cons.mp ψ
   let y2:∀a∈ι,f2 z s i a:=by
     intro a o
     let ξ:a4 r u a1 z
         (dJ (ι.map fun a=>.z6 (.count a r) (.r1 s i a))):=ω _ (by simp)
     let τ:=(iv _).mp ξ (.z6 (.count a r) (.r1 s i a)) (U2.mpr ⟨a,o,rfl⟩)
     exact τ.2.2
   classical
   have w (a:ℕ) (o:a∈ι):
       ∃y,f2 v x i y∧a∈h y∧v.count y=r∧x≠y:=
     a5m v h l k x s a i r hr b9 σ φ
       (fun η=>ε a o (mG x s a σ φ η)) (y2 a o) m7
   let m:=fun a=>if o:a∈ι then (w a o).choose else x
   have rV (a:ℕ) (o:a∈ι):
       f2 v x i (m a)∧a∈h (m a)∧v.count (m a)=r∧x≠m a:=by
     simpa [m,o] using (w a o).choose_spec
   let nodup:(ι.map m).Nodup:=by
     apply List.pairwise_map.mpr
     apply ζ.imp_of_mem
     intro a b o υ e0 e
     let A:=rV a o
     let B:=rV b υ
     exact e0 (mG (m a) a b A.2.2.1 A.2.1 (e▸B.2.1))
   refine⟨m,len,W1.mpr ⟨?_,nodup⟩,?_⟩
   · grind
   · grind
end E4
end
section
namespace F0
open A1 F6
def b3h (r:ℕ) (u:W):=u.all fun a=>decide (u.count a≤r)
lemma a0o (r u):b3h r u=true↔g7 r u:=by
 simp [b3h,g7]
 constructor
 · intro h a;by_cases m:a∈u
   · exact h a m
   · simp [List.count_eq_zero_of_not_mem m]
 · exact fun h a _=>h a
def a1w (r:ℕ) (k2:J (J Z)) (s7:ℕ→ℕ→Z) (f:d7 ℕ):=
 decide (r=16+f.b5.length∧f.b5∈k2∧f.b1.map Prod.snd=r2 f.b5∧f.p.Nodup∧f.q.Nodup∧(∀a∈f.p,a∉f.q)∧(∀a∈f.p,∀b∈f.q,s7 a b=false∧s7 b a=false)∧(∀a∈f.p++f.q,(f.r8 false).count a=r))
lemma nC {k2 s7 h a1} (m:∀t,t∈k2↔h t) (k:∀a b,s7 a b=true↔a1 a b) (r) (f:d7 ℕ):a1w r k2 s7 f=true↔f.c4 r h a1:=by
 have d (a b):s7 a b=false↔¬a1 a b:=by
  rw [←k];cases s7 a b<;>decide
 simp [a1w,d7.c4,m,d]
def ga (u:W):=(m2 u).flatMap (fun g=>[(g,false),(g,true)])
def a1n (k2:J (J Z)) (u:W):J (d7 ℕ):=
 k2.flatMap fun t=>u.flatMap fun a=>(m2 u).flatMap fun p=>
 (m2 u).flatMap fun q=>u.flatMap fun z=>
 (A9.g2 (ga u) (r2 t).length).flatMap fun d=>
 (m2 u).flatMap fun m=>(m2 u).flatMap fun l=>
 (m2 u).map fun n=>⟨a,p,q,z,t,d,m,l,n⟩
lemma left {u a b:W} (h:u.Sublist a):u.Sublist (a++b):=
 h.trans (Z6 _ _)
lemma right {u a b:W} (h:u.Sublist b):u.Sublist (a++b):=
 h.trans (Y0 _ _)
lemma c0m {k2 d r a1} (k:∀t,t∈k2↔d t) (f:d7 ℕ) (b l t) (w:f.c4 r d a1):f∈a1n k2 (l++f.r8 b++t):=by
 let u:=l++f.r8 b++t
 let r8:(f.r8 b).Sublist u:=left (right (List.Sublist.refl _))
 have oJ (s:W) (hs:s.Sublist (f.r8 b)):s.Sublist u:=hs.trans r8
 let j6:f.j6.Sublist u:=oJ _ (left (left (left (left (left (left (left (.refl _))))))))
 let o:f.p.Sublist u:=
   (show f.p.Sublist f.j6 from left (left (left (left (left (.refl _)))))).trans j6
 let x:f.q.Sublist u:=(right (.refl _):f.q.Sublist f.j6).trans j6
 let a:f.kU∈u:=o.subset (by simp [d7.p])
 let z:f.qR∈u:=x.subset (by simp [d7.q])
 let y:f.tY∈m2 u:=lO ((List.sublist_cons_self ..).trans o)
 let ζ:f.uT∈m2 u:=lO ((Z6 ..).trans x)
 let fD:f.fD.Sublist u:=oJ _ (left (left (left (left (left (left (right (.refl _))))))))
 let m:f.j9∈m2 u:=lO (oJ _ (left (left (left (left (left (right (.refl _))))))))
 let p:f.o3∈m2 u:=lO (oJ _ (left (left (left (right (.refl _))))))
 let n:f.p8∈m2 u:=lO (oJ _ (left (right (.refl _))))
 let η:f.b1∈A9.g2 (ga u) (r2 f.b5).length:=by
   apply A9.o1 _ _ _ (by simpa using Nat.le_of_eq (Φ List.length w.2.2.1))
   rintro⟨g,v⟩ mem
   let h:g.Sublist f.fD:=by
     let B:=fun e:W×Z=>e.1++(if e.2 then f.q else f.p)
     let h:(B (g,v)).Sublist ((f.b1.map B).flatten):=
       List.sublist_flatten_of_mem (W4 mem)
     exact (Z6 g _).trans (by simpa [d7.fD,List.flatMap_def,B] using h)
   apply U1.mpr
   exact⟨g,(lO (h.trans fD)),by cases v<;>simp⟩
 change f∈a1n k2 u
 simp [a1n,U2]
 exact⟨f.b5,(k _).mpr w.2.1,f.kU,a,f.tY,y,f.uT,ζ,f.qR,z,f.b1,η,f.j9,m,f.o3,p,f.p8,n,rfl⟩
lemma b78 {r d} {a1:ℕ→ℕ→Prop} {u v:W} (h:y4 r d a1 u v):r≤u.length:=by
 obtain⟨f,b,l,t,b3,rfl,_,_⟩:=h
 let uq:=b3.2.2.2.2.2.2.2 f.kU (.inl (by simp [d7.p]))
 let count:(f.r8 b).count f.kU=r:=by
   cases b with
   | false=>exact uq
   | true=>exact (f.hL f.kU true).trans uq
 let k:=List.count_le_length (a:=f.kU) (l:=f.r8 b)
 simp
 omega
def b0r (r:ℕ) (k2:J (J Z)) (s7:ℕ→ℕ→Z) (u v:W):=
 decide (r≤u.length)&&b3h r u&&(a1n k2 u).any fun f=>a1w r k2 s7 f&&[false,true].any fun b=>
  (m2 u).any fun l=>(m2 u).any fun t=>
   decide (u=l++f.r8 b++t∧v=l++f.r8 (!b)++t)
lemma c48 {k2 s7 k a1} (d:∀t,t∈k2↔k t) (m:∀a b,s7 a b=true↔a1 a b) (r u v):b0r r k2 s7 u v=true↔y4 r k a1 u v:=by
 simp only [b0r,V6,X7,U9,a0o,nC d m]
 constructor
 · rintro⟨⟨_,b9⟩,f,_,o,b,_,l,_,t,_,w,x⟩;exact⟨f,b,l,t,o,w,x,b9⟩
 · intro h
   let y:=b78 h
   obtain⟨f,b,l,t,o,rfl,rfl,z⟩:=h
   exact⟨⟨y,z⟩,f,c0m d f b l t o,o,b,by cases b<;>simp,l,
     lO (left (left (.refl _))),t,lO (right (.refl _)),rfl,rfl⟩
end F0
end
section
namespace Q3
open F6
variable {α : Type} [A40 α]
def yB (k:α) (m:J (α×α)):=m++m.flatMap fun p=>
 if p.2=k then m.filterMap (fun q=>if q.1=k then some (p.1,q.2) else none) else []
lemma b85 (k a b:α) (m:J (α×α)):(a,b)∈yB k m↔(a,b)∈m∨((a,k)∈m∧(k,b)∈m):=by grind [yB,X2,U1,List.mem_filterMap]
def f8 (d:J α) (r7:α→α→Z):=d.flatMap fun a=>
 (d.filter fun b=>decide (a=b)||r7 a b).map fun b=>(a,b)
lemma b6y {d:J α} (r7:α→α→Z) {a b:α} (k:a∈d) (m:b∈d):(a,b)∈f8 d r7↔a=b∨r7 a b=true:=by
 simp only [f8,U1,U2,W2,Z9,U9,Prod.mk.injEq]
 constructor
 · rintro⟨x,_,y,⟨_,e⟩,rfl,rfl⟩;exact e
 · intro h;exact⟨a,k,b,⟨m,h⟩,rfl,rfl⟩
lemma c3k {d:J α} (e:α→α→Z) (m:J α) (w:∀x∈m,x∈d) {a b:α} (u:a∈d) (v:b∈d):(a,b)∈m.foldr yB (f8 d e)↔H9.via e m a b=true:=by
 induction m generalizing a b with
 | nil=>simpa [H9.via] using b6y e u v
 | cons k y o=>
   let mem:=w k U3
   let y2:∀x∈y,x∈d:=fun x h=>w x (U6 _ h)
   simp [List.foldr_cons,b85,H9.via,o y2 u v,o y2 u mem,o y2 mem v]
def x9 (e:W→W→Z) (u v:W):=
 let d:=m2 u
 decide ((u,v)∈d.foldr yB (f8 (u::v::d) e))
lemma c50 (e u v):x9 e u v=a7n e u v:=by
 apply Y7.mpr
 simp [x9,a7n]
 exact c3k e _ (fun x h=>by simp [h]) (by simp) (by simp)
end Q3
end
section
namespace B0
open A2
variable {n w h : Nat} {M : b2 n}
lemma c4u {v} (d:0 < v) (k):min k (v-1) < v:=by
 have:=Nat.min_le_right k (v-1)
 omega
noncomputable def eB (R : i6 M w h) (y x : ℕ) : pO n :=
  (R.dA (min y (h-1)) (c4u R.gx _) (min x (w-1)) (c4u R.jP _)).choose
lemma ak (R : i6 M w h) (y x) (m : y < h) (k : x < w) :
    s9 (eB R y x) = R.b5 y x ∧ kH M (eB R y x) := by
  let d := (R.dA (min y (h-1)) (c4u R.gx _) (min x (w-1)) (c4u R.jP _)).choose_spec
  refine ⟨?_,d.2⟩
  change s9 (eB R y x) = R.b5 (min y (h-1)) (min x (w-1)) ∧ _ at d
  simpa [Nat.min_eq_left (by omega : y ≤ h-1),Nat.min_eq_left (by omega : x ≤ w-1)] using d.1
lemma rK (R : i6 M w h) (y x) (k : y < h) (d : x < w) :
    (eB R y x).left = decide (x = 0) ∧ (eB R y x).right = decide (x+1 = w) ∧
    (eB R y x).iH = decide (y = 0) ∧ (eB R y x).f4 = decide (y+1 = h) := by
  let f := R.al y k x d
  rw [← (ak R y x k d).1] at f
  exact ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1⟩
lemma sN (R : i6 M w h) (y x : ℕ) (d : y < h) (k : x+1 < w) :
    kY (eB R y x) (eB R y (x+1)) := by
  let ⟨a,b,u,o,H⟩ := R.right y d x k
  grind [qP, ak]
lemma a8v (R : i6 M w h) (y x : ℕ) (k : y+1 < h) (d : x < w) :
    ro (eB R y x) (eB R (y+1) x) := by
  let ⟨a,b,u,o,V⟩ := R.r5 y k x d
  grind [qP, ak]
noncomputable def yZ (R : i6 M w h) (y x : ℕ) := (eB R y x).c
lemma b4r (R : i6 M w h) (y x : ℕ) (k : y < h) (m : x < w) :
    (eB R y x).l = gC (yZ R y) x ∧
    (eB R y x).r = cZ (yZ R y) w x := by
  let d := (ak R y x k m).2
  let f := rK R y x k m
  constructor
  · by_cases e : x = 0
    · let b := d.2.1.s.trans f.1
      simp [e] at b
      simpa [gC,e] using b
    · let p := (sN R y (x-1) k (by omega)).2.2.2.2.2.2.1
      simpa [gC,e,yZ,show x-1+1 = x by omega] using p
  · by_cases e : x+1 = w
    · let b := d.2.2.1.s.trans f.2.1
      simp [e] at b
      simpa [cZ,e] using b
    · let p := (sN R y x k (by omega)).2.2.2.2.2.2.2
      simpa [cZ,e,yZ] using p
structure ah (M : b2 n) (w s : ℕ) where
  k1 : 0 < w
  l7 : ℕ → ℕ → F n
  c6 : ∀ x, x < w → l7 0 x = M.f8 (decide (x = 0))
  s7 : ∀ y, y ≤ s → ∀ x, x < w → M.c7 (l7 y x) = decide (x = 0)
  q1 : ∀ y, y < s → ∀ x, x < w →
    M.next (gC (l7 y) x) (l7 y x) (cZ (l7 y) w x) = some (l7 (y+1) x)
  accept : l7 s 0 = M.accept
noncomputable def b9h (R : i6 M w h) : ah M w (h-1) where
  k1 := R.jP
  l7 := yZ R
  c6 := by
    intro x m
    let d := (ak R 0 x R.gx m).2
    let f := rK R 0 x R.gx m
    exact ((d.2.2.2.2.2.1 (by simpa using f.2.2.1)).2).trans (Φ M.f8 f.1)
  s7 := by
    intro y v x m
    let u : y < h := by have := R.gx; omega
    exact (ak R y x u m).2.2.2.2.1.trans (rK R y x u m).1
  q1 := by
    intro y v x m
    let u : y < h := by omega
    let o := (ak R y x u m).2.1
    let k := b4r R y x u m
    rw [k.1,k.2] at o
    exact o.trans (Φ some (a8v R y x (by omega) m).2.2.2.2.2.2)
  accept := by
    let v : h-1 < h := by have := R.gx; omega
    let e : h-1+1 = h := by have := R.gx; omega
    let f := rK R (h-1) 0 v R.jP
    exact (ak R (h-1) 0 v R.jP).2.2.2.2.2.2.2
      (by simpa [e] using f.2.2.2) (by simpa using f.1)
end B0
end
section
open A2
inductive gU (ts : j3) (e : a3) : h7 → Prop
  | a8 : gU ts e e.a
  | cg : gU ts e e.b
  | right : ts.right e.a.b5 = false → gU ts e e.right
  | left : ts.left e.a.b5 = false → gU ts e e.left
  | r5 : ts.f4 e.a.b5 = false → gU ts e e.r5
  | up : ts.iH e.a.b5 = false → gU ts e e.up
  | p3 : ts.right e.a.b5 = false → ts.f4 e.a.b5 = false → gU ts e e.p3
lemma vM {r allow a1 w n label} (d:V r allow a1 w (e5 n)) (w8:label=n.a2∨label=n.a7):eI r allow a1 w n.a2 label 1:=by
 rcases w8 with h|h
 · simpa [h] using (dj (r:=r) (allow:=allow) (a1:=a1) (w:=w) n.a2 1)
 · exact h▸(po d).1
lemma wl {r d a1 w} (b9 : A1.g7 r w)
    (m) (f : b0) (k : V r d a1 w (f.g1 m))
    {n : h7} {label} (kt : n = f.a8 ∨ n = f.b ∨ n = f.c)
    (w8 : label = n.a2 ∨ label = n.a7) : eI r d a1 w f.a8.a2 label 2 := by
  rcases kt with h|h|h <;> subst n
  · exact gm (vM (aw k.1) w8) (by decide)
  · let y7 := k.2.1
    exact fO (vF b9 f.aI y7).1 (vM (h9 y7) w8)
  · let y7 := k.2.2.1
    exact fO (vF b9 f.aI y7).1 (vM (h9 y7) w8)
lemma a0g {r d a1 w b q} (k:b=false) (h:V r d a1 w (fe (!b) q)):V r d a1 w q:=by
 simpa [fe,k] using h
lemma uM {r d a1 w k e} (h : V r d a1 w (ag k e))
    (b : k.right e.a.b5 = false) : V r d a1 w (j7 k e.a e.right) :=
  a0g b h.1
lemma a81 {r d a1 w k e} (h : V r d a1 w (ag k e))
    (b : k.left e.a.b5 = false) : V r d a1 w (j7 k e.left e.a) :=
  a0g b h.2.1
lemma a6i {r d a1 w k e} (h : V r d a1 w (ag k e))
    (b : k.f4 e.a.b5 = false) : V r d a1 w (s6 k e.a e.r5) :=
  a0g b h.2.2.1
lemma c3c {r d a1 w k e} (h : V r d a1 w (ag k e))
    (b : k.iH e.a.b5 = false) : V r d a1 w (s6 k e.up e.a) :=
  a0g b h.2.2.2.1
lemma b3m {r k a1 w m e} (h : V r k a1 w (ag m e))
    (b : m.right e.a.b5 = false) (d : m.f4 e.a.b5 = false) :
    V r k a1 w (s6 m e.right e.p3) ∧
    V r k a1 w (j7 m e.r5 e.p3) := by
  simpa [fe,b,d,V,a4] using h.2.2.2.2.1
lemma rl {r d a1 w} {h : j3} {e : a3} (b9 : A1.g7 r w)
    (m : V r d a1 w (e.g1 h)) : y9 r d a1 w e.a e.b := by
  let k := m.2.2.1
  let succ := m.2.2.2.1
  unfold g5 at succ
  dsimp only at succ
  split at succ
  next ret =>
    rcases succ.2.1 with f|b
    · exact pF b9 4 (by decide) f
    · exact (pF b9 4 (by decide) b).symm
  next noReturn =>
    let eq := succ.1
    cases u0 : n5 h e.a with
    | true =>
      let f4 : h.f4 e.a.b5 = false := by simpa [u0] using noReturn
      let fr : e.r5 = e.b := by simpa [u0,A2.a4] using eq
      exact fr ▸ lL b9 (a6i k f4)
    | false =>
      cases au : h.n9 e.a.b5 with
      | true =>
        let left : h.left e.a.b5 = false := by simpa [n5,au] using u0
        let fr : e.left = e.b := by simpa [u0,au,A2.a4] using eq
        exact fr ▸ (gL b9 (a81 k left)).symm
      | false =>
        let right : h.right e.a.b5 = false := by simpa [n5,au] using u0
        let fr : e.right = e.b := by simpa [u0,au,A2.a4] using eq
        exact fr ▸ gL b9 (uM k right)
lemma rz {r h a1 w} (b9 : A1.g7 r w)
    (o) (e : a3) (m : V r h a1 w (e.g1 o))
    {n : h7} (i1 : gU o e n) :
    eI r h a1 w e.a.a2 n.a2 2 ∧ V r h a1 w (e5 n) := by
  let k := m.2.2.1
  cases i1 with
  | a8 => exact ⟨dj _ _,aw m.1⟩
  | cg => exact ⟨gm (rl b9 m).1 (by decide),aw m.2.1⟩
  | right b =>
    let p := uM k b
    exact ⟨gm (gL b9 p).1 (by decide),h9 (d := .right) p⟩
  | left b =>
    let p := a81 k b
    exact ⟨gm (gL b9 p).2 (by decide),h9 (d := .left) p⟩
  | r5 b =>
    let p := a6i k b
    exact ⟨gm (lL b9 p).1 (by decide),h9 (d := .r5) p⟩
  | up b =>
    let p := c3c k b
    exact ⟨gm (lL b9 p).2 (by decide),h9 (d := .up) p⟩
  | p3 u v =>
    let q := (b3m k u v).1
    exact ⟨fO (gL b9 (uM k u)).1 (lL b9 q).1,h9 (d := .r5) q⟩
lemma a7f {r d a1 w} (b9 : A1.g7 r w)
    (k) (e : a3) (m : V r d a1 w (e.g1 k))
    {n : h7} {label} (i1 : gU k e n) (w8 : label = n.a2 ∨ label = n.a7) :
    eI r d a1 w e.a.a2 label 4 ∧ eI r d a1 w e.b.a2 label 4 := by
  let ⟨eR,h⟩ := rz b9 k e m i1
  let first := fO eR (vM h w8)
  exact ⟨gm first (by decide),fO (rl b9 m).2 first⟩
end
section
open A6.e6 A2
def p4 (v:W) (h:ℕ→W) (r x s:ℕ):=v.count x=r∧s∈h x
noncomputable def cK (v:W) (h:ℕ→W) (r s:ℕ):ℕ:=by
 classical
 exact if hs:∃x,p4 v h r x s then hs.choose else 0
lemma hJ {v l k:W} {h:ℕ→W} {r:ℕ} (b9:A1.g7 r (l++v.flatMap h++k)):A1.g7 r (v.flatMap h):=by
 intro s;have d:=b9 s;simp at d;omega
lemma cN {v h r x s} (o:0 < r) (b9:A1.g7 r (v.flatMap h)) (k:p4 v h r x s):cK v h r s=x:=by
 classical
 let d:∃y,p4 v h r y s:=⟨x,k⟩
 let kV:=d.choose_spec
 unfold cK;rw [dif_pos d]
 exact T6 (fun u=>((aL h v x s r o k.1 k.2 (b9 s)).2.1) _ (U5.mp (kV.1.symm▸o)) u kV.2)
def bh (r:ℕ) (d:r0→Prop) (a1:k0) (v:W) (h J:ℕ):Prop:=
 ∀x,eI r d a1 v h x J→∀i,j2 i→
  ∀y,f2 v x i y→v.count y=r
lemma b1e {r m a1 v h l k x s t} (o:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (d:p4 v h r x s) (m7:∀i,j2 i→∀y,f2 v x i y→v.count y=r) (c:k8) (u:a4 r m a1 (l++v.flatMap h++k) (r9 r s t c)):
   let y:=cK v h r t
   p4 v h r y t∧x≠y∧a4 r m a1 v (r9 r x y c):=by
 let ⟨i,r1,gh⟩:=sn u
 let ⟨y,_,ε,z,w⟩:=a5m v h l k x s t i r o b9 d.1 d.2 (kd o b9 d.1 d.2 u) gh (m7 i r1)
 let g:p4 v h r y t:=⟨z,ε⟩
 simpa [cN o (hJ b9) g] using And.intro g (And.intro w (tg o b9 d.1 z w d.2 ε c u))
def q5 (d:ℕ→ℕ) (p:J bG):=p.map fun h=>(d h.1,h.2)
lemma bJ (d s p):f9 (d s) (q5 d p)=d (f9 s p):=by
 induction p generalizing s with
 | nil=>rfl
 | cons head p h=>exact h head.1
lemma a9k {r d a1 v h l k m J} (y : 0 < r)
    (b9 : A1.g7 r (l ++ v.flatMap h ++ k)) (m7 : bh r d a1 v m J)
    (s) (p : List bG) (n) (u : p4 v h r (cK v h r s) s)
    (jw : eI r d a1 v m (cK v h r s) n) (bound : n+p.length ≤ J)
    (x9 : aj r d a1 (l ++ v.flatMap h ++ k) s p) :
    aj r d a1 v (cK v h r s) (q5 (cK v h r) p) ∧
    p4 v h r (cK v h r (f9 s p)) (f9 s p) := by
  induction p generalizing n s with
  | nil => exact ⟨True.intro,u⟩
  | cons z y2 x =>
    let ⟨b,c⟩ := z
    let w : n+1+y2.length ≤ J := by simpa [Y4,X5 1 y2.length] using bound
    let g := m7 _ (gm jw (by omega))
    let ⟨next,_,r7⟩ := b1e y b9 u g c x9.1
    let ⟨tail,last⟩ := x b (n+1) next (fO jw (qO c r7)) w x9.2
    exact ⟨⟨r7,tail⟩,last⟩
lemma nI {r d a1 v h l k s m J} (o:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (c6:p4 v h r m s) (m7:bh r d a1 v m J) (p:List bG) (bound:p.length≤J) (x9:aj r d a1 (l++v.flatMap h++k) s p):aj r d a1 v m (q5 (cK v h r) p)∧p4 v h r (cK v h r (f9 s p)) (f9 s p):=by
 let eq:=cN o (hJ b9) c6
 simpa [eq] using a9k o b9 m7 s p 0 (eq.symm▸c6)
   (eq.symm▸dj m 0) (by simpa using bound) x9
lemma nG {r d a1 v h l k s m J a n} (x:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (c6:p4 v h r m s) (m7:bh r d a1 v m J) (bound:n≤J) (jw:eI r d a1 (l++v.flatMap h++k) s a n):p4 v h r (cK v h r a) a∧eI r d a1 v m (cK v h r a) n:=by
 let ⟨p,w,y,u⟩:=jw
 let ⟨z,o⟩:=nI x b9 c6 m7 p (A03 u bound) w
 rw [y] at o
 refine⟨o,q5 (cK v h r) p,z,?_,by simpa [q5] using u⟩
 rw [←(cN x (hJ b9) c6),bJ,y]
end
section
namespace C9
open A6.e6 A2
def a9 (a:h7):W:=[a.a2,a.a7]
def e8 (d:ℕ→ℕ) (a:h7):h7:=⟨d a.a2,d a.a7,a.b5⟩
def v9 (r:ℕ) (v:W) (h:ℕ→W) (d:ℕ→ℕ) (k:W):=
 ∀a∈k,v.count (d a)=r∧a∈h (d a)
lemma iv {r d a1 w} (h):a4 r d a1 w (dJ h)↔∀q∈h,a4 r d a1 w q:=by induction h<;>simp_all [dJ,a4]
lemma s4 {r d a1 w} (u o):a4 r d a1 w (r3 u o)↔∀a∈u,∀b∈o,a4 r d a1 w (aA a 2 b 0):=by grind [r3,iv,U1,U2]
section Uniform
variable {r : Nat} {v l k : W} {h : Nat → W} {d : Nat → Nat}
 {allow:r0→Prop} {a1:k0}
lemma gD (u:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (a:h7) (i0:v9 r v h d (a9 a)) (m:a4 r allow a1 (l++v.flatMap h++k) (e5 a)):d a.a2≠d a.a7:=by
 intro eq
 let ⟨o,w⟩:=i0 a.a2 (by simp [a9])
 let ⟨_,x⟩:=i0 a.a7 (by simp [a9])
 let y:=kd u b9 o w
   (c:=.l4 a.b5 false) (b:=a.a7) m
 exact y (eq▸x)
lemma pG (o:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (a:h7) (i0:v9 r v h d (a9 a)) (m:a4 r allow a1 (l++v.flatMap h++k) (e5 a)):a4 r allow a1 v (e5 (e8 d a)):=by
 let ⟨u,w⟩:=i0 a.a2 (by simp [a9])
 let ⟨x,y⟩:=i0 a.a7 (by simp [a9])
 exact tg o b9 u x (gD o b9 a i0 m)
   w y (.l4 a.b5 false) m
lemma fM (x:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (a:h7) (c5) (i0:v9 r v h d (a9 a)) (m) (cW:m (d a.a2) (d a.a7)∨m (d a.a7) (d a.a2)) (o:a4 r allow a1 (l++v.flatMap h++k) (o5 a c5)):a4 r allow m v (o5 (e8 d a) c5):=by
 let ⟨z,w,s9,_,eq⟩:=o
 let rec':a4 r allow a1 (l++v.flatMap h++k) (e5 a):=
   ⟨z,w,s9,c5,eq⟩
 let ⟨y,ε⟩:=i0 a.a2 (by simp [a9])
 let ⟨ζ,η⟩:=i0 a.a7 (by simp [a9])
 let u:=gD x b9 a i0 rec'
 exact⟨u,w,s9,cW,mM x b9 y ζ u ε η a.b5 c5 eq⟩
lemma a5r (ε:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (a b t9) (i0:v9 r v h d (a9 a++a9 b)) (y7:a4 r allow a1 (l++v.flatMap h++k) (j5 t9 a b)):∀s∈a9 a++a9 b,∀t∈a9 a++a9 b,d s=d t→s=t:=by
 have w (n:h7) (uni:v9 r v h d (a9 n))
     (recProof:a4 r allow a1 (l++v.flatMap h++k) (e5 n)):
     ∀z∈a9 n,∀t∈a9 n,d z=d t→z=t:=by
   have e0:=gD ε b9 n uni recProof
   intro z η t m eq
   simp [a9] at η m
   rcases η with rfl | rfl<;>rcases m with rfl | rfl<;>simp_all
 let θ:v9 r v h d (a9 a):=fun x y=>i0 x (by simp [y])
 let κ:v9 r v h d (a9 b):=fun x y=>i0 x (by simp [y])
 have o (s) (u:s∈a9 a) (t) (m:t∈a9 b):d s≠d t:=by
   intro eq
   let ⟨y,ι⟩:=θ s u
   let ⟨_,ζ⟩:=κ t m
   rw [←eq] at ζ
   let j6:=y7.2.2.1
   rcases j6 with e | e
   · exact eU ε b9 y ι ζ (by decide:0 < 2)
       (((s4 _ _).mp e s u t m).2)
   · exact eU ε b9 y ζ ι (by decide:0 < 2)
       (((s4 _ _).mp e t m s u).2)
 intro s u t m eq
 rcases X2.mp u with u | u<;>rcases X2.mp m with m | m
 · exact w a θ y7.1 s u t m eq
 · exact (o s u t m eq).elim
 · exact (o t m s u eq.s).elim
 · exact w b κ y7.2.1 s u t m eq
lemma it (u:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (a b:h7) (t9:ℕ) (i0:v9 r v h d (a9 a++a9 b)) (y7:a4 r allow a1 (l++v.flatMap h++k) (j5 t9 a b)) (o:J q4) (m:∀e∈o,e.1∈a9 a++a9 b) (o8:a4 r allow a1 (l++v.flatMap h++k) (.o8 o)):a4 r allow a1 v (.o8 (o.map (cI d))):=
 mT u b9 _ d i0 (a5r u b9 a b t9 i0 y7)
  o m o8
lemma nB (ε:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (a b:h7) (t9:ℕ) (i0:v9 r v h d (a9 a++a9 b)) (y7:a4 r allow a1 (l++v.flatMap h++k) (j5 t9 a b)):a4 r allow a1 v (j5 t9 (e8 d a) (e8 d b)):=by
 let κ:v9 r v h d (a9 a):=fun x y=>i0 x (by simp [y])
 let ν:v9 r v h d (a9 b):=fun x y=>i0 x (by simp [y])
 let m:=it ε b9 a b t9 i0 y7
 have j6 (xs ys:W) (oJ:∀z∈xs++ys,z∈a9 a++a9 b)
     (o8:a4 r allow a1 (l++v.flatMap h++k) (r3 xs ys)):
     a4 r allow a1 v (r3 (xs.map d) (ys.map d)):=by
   apply (s4 _ _).mpr
   intro u ι v' μ
   obtain⟨i,η,rfl⟩:=U2.mp ι
   obtain⟨j,θ,rfl⟩:=U2.mp μ
   let o:=m [(i,2),(j,0)] (by
     intro e ζ
     simp [or_false] at ζ
     rcases ζ with rfl | rfl
     · exact oJ i (by simp [η])
     · exact oJ j (by simp [θ]))
     ((s4 _ _).mp o8 i η j θ)
   simpa [cI,aA] using o
 refine⟨pG ε b9 a κ y7.1,pG ε b9 b ν y7.2.1,?_,?_,True.intro⟩
 · rcases y7.2.2.1 with e | e
   · exact Or.inl (j6 (a9 a) (a9 b) (fun _ w=>w) e)
   · exact Or.inr (j6 (a9 b) (a9 a) (fun z w=>by simpa [or_comm] using w) e)
 · let i:=3+2*t9
   let o:=m [(a.a2,i),(a.a7,i),(b.a2,i),(b.a7,i),
     (a.a2,i+1),(a.a7,i+1),(b.a2,i+1),(b.a7,i+1)] (by simp [a9]) y7.2.2.2.1
   simpa [cI,e8,i] using o
lemma ew (o:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (m:j3) (a b:h7) (i0:v9 r v h d (a9 a++a9 b)) (aI:a4 r allow a1 (l++v.flatMap h++k) (j7 m a b)):a4 r allow a1 v (j7 m (e8 d a) (e8 d b)):=by
 let o8:=it o b9 a b _ i0 aI.2.1
   [(a.a2,13+a.b5.length),(b.a2,13+a.b5.length)] (by simp [a9]) aI.2.2.1
 exact⟨aI.1,nB o b9 a b _ i0 aI.2.1,
   by simpa [e8,cI,aA] using o8,True.intro⟩
lemma fh (o : 0 < r) (b9 : A1.g7 r (l ++ v.flatMap h ++ k))
    (m a b) (i0 : v9 r v h d (a9 a ++ a9 b))
    (aI : a4 r allow a1 (l ++ v.flatMap h ++ k) (s6 m a b)) :
    a4 r allow a1 v (s6 m (e8 d a) (e8 d b)) :=
  ⟨aI.1,nB o b9 a b _ i0 aI.2⟩
lemma qg (u : 0 < r) (b9 : A1.g7 r (l ++ v.flatMap h ++ k))
    (m a b aI) (i0 : v9 r v h d (a9 a ++ a9 b))
    (y7 : a4 r allow a1 (l ++ v.flatMap h ++ k) (w6 m a b aI)) :
    a4 r allow a1 v (w6 m (e8 d a) (e8 d b) aI) := by
  let o : v9 r v h d (a9 b ++ a9 a) := fun x w =>
    i0 x (by simpa [or_comm] using w)
  cases aI
  · exact ew u b9 m a b i0 y7
  · exact ew u b9 m b a o y7
  · exact fh u b9 m a b i0 y7
  · exact fh u b9 m b a o y7
end Uniform
def p2:w1→Z
 | .lI ..=>false
 | .z6 x y | .jU x y=>p2 x&&p2 y
 | _=>true
lemma mD {r w allow z ε q} (m:p2 q=true) (holds:a4 r allow z w q):a4 r allow ε w q:=by
 induction q with
 | o2 | count | l9 | l4 | o8 | r1 | aX=>exact holds
 | lI=>cases m
 | z6 x y o u=>
   let z6:=Bool.and_eq_true_iff.mp m
   exact⟨o z6.1 holds.1,u z6.2 holds.2⟩
 | jU x y o u=>
   let z6:=Bool.and_eq_true_iff.mp m
   exact holds.elim (fun a=>Or.inl (o z6.1 a)) (fun b=>Or.inr (u z6.2 b))
lemma wI (m a b aI) :
    p2 (w6 m a b aI) = true := by cases aI <;> rfl
lemma dW {r w allow m dst o a b aI}
    (holds : a4 r allow m w (w6 o a b aI)) : a4 r allow dst w (w6 o a b aI) :=
  mD (wI o a b aI) holds
end C9
end
section
namespace B9
open F6 Q3
variable {A B C : Type} [A41 A] [A41 B] [A41 C]
lemma filter {l:A→J B} {p:A→B→Z} (m:O l) (d:Primrec₂ p):O fun a=>(l a).filter (p a):=by
 let k:=(W6 (show PrimrecPred (fun z:A×B=>p z.1 z.2=true) by
     simpa [PrimrecPred,Primrec₂] using d) (S7 Θ) A44).to₂
 apply (Primrec.listFilterMap m k).q
 intro a
 induction l a with
 | nil=>rfl
 | cons b u o=>cases h:p a b<;>simp [h,o]
lemma c0g [A40 B]:Primrec₂ (@yB B _):=by
 apply V0
 apply S4 Θ
 apply V8 Θ
 apply V0
 apply W6 (Ψ A45 A48)
 · apply Primrec.listFilterMap A47
   apply V0
   apply W6 (Ψ A46 (Ω A48))
   · exact S7 (W8 (Ω A47) A45)
   · exact .const none
 · exact .const []
lemma c24 [A40 B] {p:A→J B} {s:A→J (B×B)} (d:O p) (k:O s):O fun a=>(p a).foldr yB (s a):=by
 exact A02 (h:=fun _ (ks:B×J (B×B))=>yB ks.1 ks.2) d k
  (((c0g.c Δ Θ).c Θ).to₂)
lemma g2:Primrec₂ (@A9.g2 B):=by
 let step (l:J B) (x:ℕ×J (J B)):=
   []::l.flatMap (fun a=>x.2.map (List.cons a))
 let d:Primrec₂ step:=by
   apply V0
   apply S3 A43
   apply V8 Δ
   apply V0
   apply V5 (Ξ A47)
   exact (S3 A47 Θ).to₂
 apply (Primrec.nat_rec (T8 [[]]) d).q
 intro l n
 induction n with
 | zero=>rfl
 | succ n h=>simp [A9.g2,step,h]
lemma kq:O m2:=(g2.c X9 Primrec.list_length)
lemma b4j [A40 B] {e:A→B→B→Z} (k:O (fun x:A×(B×B)=>e x.1 x.2.1 x.2.2)) {d:A→J B} (h:O d):O fun a=>f8 (d a) (e a):=by
 apply V8 h
 apply V0
 apply V5
 · apply filter (h.c Δ)
   apply V0
   apply T1
   · let n7:PrimrecPred (fun z:(A×B)×B=>z.1.2=z.2):=
       (Primrec.eq (α:=B)).c A47 Θ
     classical
     exact n7.d
   · exact k.c (W8 A48 (W8 A47 Θ))
 · exact (W8 A47 Θ).to₂
lemma uy [A40 B] {v:A→B} {h:A→J B} (k:O v) (d:O h):O fun a=>decide (v a∈h a):=by
 apply ((Z2.c (Primrec.list_idxOf.c k d) (S6 d)).d).q
 intro a;simp [List.idxOf_lt_length_iff]
lemma b0e {e:A→W→W→Z} (m:O (fun x:A×(W×W)=>e x.1 x.2.1 x.2.2)) {u v:A→W} (h:O u) (k:O v):O fun a=>a7n (e a) (u a) (v a):=by
 let d:=kq.c h
 exact (uy (h.pair k) (c24 d (b4j m (S3 h (S3 k d))))).q (fun a=>by
   rw [←c50 (e a) (u a) (v a)]
   apply Y7.mpr
   simp [x9])
lemma oH {l:A→J B} {p:A→B→Z} (h:O l) (d:Primrec₂ p):O fun a=>(l a).any (p a):=by
 apply (A02 h A42 (T1 (d.c Δ A46) A45).to₂).q
 intro a
 induction l a with
 | nil=>rfl
 | cons b m k=>simp [k]
lemma sG {u v:A→W} (h:O u) (d:O v):O fun a=>a5d (u a) (v a):=by
 apply oH (kq.c d)
 apply V0
 apply oH (kq.c (d.c Δ))
 apply V0
 exact (Ψ (d.c A48) (S4 (S4 A47 (h.c A48)) Θ)).d
lemma o6 {e:A→W→W→Z} (k:O (fun x:A×(W×W)=>e x.1 x.2.1 x.2.2)) {t u:A→W} (d:O t) (h:O u):O fun a=>vd (e a) (t a) (u a):=by
 apply oH (kq.c d)
 apply V0
 exact S2
  (b0e (A:=A×W) (e:=fun p=>e p.1) (k.c (W8 A48 Θ)) (d.c Δ) Θ)
  (sG (h.c Δ) Θ)
end B9
end
section
namespace C8
open D2 B0
structure TM (g q:ℕ) where
 c7:F g
 blank:F g
 bS:blank≠c7
 c6:F q
 accept:F q
 e0:c6≠accept
 l5:F q→F g→wZ (F g) (F q)
 ox:∀z a,(l5 z a).bH=c7↔a=c7
 dw:∀z,(l5 z c7).aI≠.left
 jj:l5 accept c7=⟨accept,c7,.stay⟩
abbrev C (g q:ℕ):=a9j (F g) (F q)
def jH (p:Option (F q)):ℕ:=match p with | none=>0 | some x=>x.val+1
def jR (c:C g q):F (g*(q+1)):=
 ⟨g*jH c.head+c.sE.val,by
   let v:=c.sE.isLt
   let z:jH c.head≤q:=by cases hh:c.head with
     | none=>simp [jH]
     | some s=>change s.val+1≤q;exact s.isLt
   let m:=A17 g z
   rw [Nat.mul_add,Nat.mul_one];omega⟩
def dec (M : TM g q) (x : F (g*(q+1))) : C g q :=
  let h := x.val/g
  let bH := x.val%g
  let head := if e : 0 < h then some (⟨h-1,by
    let d := M.c7.isLt
    let pos : 0 < g := by omega
    let div := (Nat.div_lt_iff_lt_mul pos).mpr (calc x.val < g*(q+1) := x.isLt
                                                     _ = _ := Nat.mul_comm ..)
    dsimp [h] at *; omega⟩ : F q) else none
  ⟨⟨bH,A34 _ (by have := M.c7.isLt; omega)⟩,head⟩
lemma wi (M:TM g q) (c:C g q):dec M (jR c)=c:=by
 let ⟨s,h⟩:=c
 let d:0 < g:=by have:=s.isLt;omega
 cases h with
 | none=>simp [dec,jR,jH,Nat.div_eq_of_lt s.isLt,Nat.mod_eq_of_lt s.isLt]
 | some p=>
   simp [dec,jR,jH,Nat.mul_add_div d,Nat.div_eq_of_lt s.isLt,Nat.mod_eq_of_lt s.isLt]
lemma c0b (M:TM g q) {a b:C g q} (e:jR a=jR b):a=b:=by
 simpa [wi] using Φ (dec M) e
def aB (M : TM g q) : b2 (g*(q+1)) where
  c7 := fun v=>decide ((dec M v).sE = M.c7)
  f8 := fun left=>if left then jR ⟨M.c7,some M.c6⟩ else jR ⟨M.blank,none⟩
  accept := jR ⟨M.c7,some M.accept⟩
  e0 := by
    intro eq
    exact M.e0 (W7 (Φ a9j.head (c0b M eq)))
  next := fun l c r => (update M.l5 (l.map (dec M)) (dec M c) (r.map (dec M))).map jR
structure r4 (g q:ℕ) where
 tape:ℕ→F g
 pos:ℕ
 state:F q
def init (M:TM g q):r4 g q:=⟨(fun i=>if i=0 then M.c7 else M.blank),0,M.c6⟩
def step (M:TM g q) (c:r4 g q):r4 g q:=
 let d:=M.l5 c.state (c.tape c.pos)
 ⟨y3 c.tape c.pos d.bH,jS d.aI c.pos,d.state⟩
def run (M : TM g q) : ℕ → r4 g q
  | 0 => init M
  | t+1 => step M (run M t)
def u0 (M : TM g q) (t x : ℕ) := jR (h8 (run M t).tape (run M t).pos (run M t).state x)
lemma gQ (M : TM g q) (t x) : (run M t).tape x = M.c7 ↔ x = 0 := by
  induction t with
  | zero => by_cases e : x = 0 <;> simp [run,init,e,M.bS]
  | succ t d =>
    change y3 _ _ _ x = M.c7 ↔ x = 0
    by_cases e : x = (run M t).pos
    · rw [y3,if_pos e,M.ox,←e]; exact d
    · simpa [y3,e] using d
lemma a60 (M : TM g q) (t) : (run M t).pos ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t h =>
    change jS (_ : wZ (F g) (F q)).aI (run M t).pos ≤ t+1
    cases d : (M.l5 (run M t).state ((run M t).tape (run M t).pos)).aI <;>
      simp [jS] <;> omega
lemma a9c {t w} (M : TM g q) (k : t+1 < w) :
    ¬ oE (M.l5 (run M t).state ((run M t).tape (run M t).pos)).aI w (run M t).pos := by
  intro d
  rcases d with ⟨left,h⟩|⟨_,r7⟩
  · grind [gQ, M.dw]
  · have := a60 M t; omega
lemma b55 (M : TM g q) (t x : ℕ) :
    (gC (u0 M t) x).map (dec M) = os (h8 (run M t).tape (run M t).pos (run M t).state) x := by
  by_cases e : x = 0 <;> simp [gC,os,e,u0,wi]
lemma b10 (M : TM g q) (t x w : ℕ) :
    (cZ (u0 M t) w x).map (dec M) = kF (h8 (run M t).tape (run M t).pos (run M t).state) w x := by
  by_cases e : x+1 = w <;> simp [cZ,kF,e,u0,wi]
lemma vt (M : TM g q) (t w x : ℕ) (head : (run M t).pos < w)
    (iG : ¬oE (M.l5 (run M t).state ((run M t).tape (run M t).pos)).aI w (run M t).pos)
    (d : x < w) :
    (aB M).next (gC (u0 M t) x) (u0 M t x) (cZ (u0 M t) w x) = some (u0 M (t+1) x) := by
  change (update M.l5 _ (dec M (jR _)) _).map jR = _
  rw [b55,b10,wi,b7v _ _ _ _ _ head iG _ d]
  rfl
end C8
end
section
namespace K0
open A6.e6 A2
structure l1 (v:W) (e:ℕ→W) (q6:ℕ→Prop):Prop where
 p1:∀x∈v,q6 x→e x=[x]
 re:∀g∈v,¬q6 g→v.count g=1∧e g≠[]∧∀a∈e g,¬q6 a
lemma l1.wh {v e q6} (m:l1 v e q6) (s d:W) (sub:∀a∈s,a∈v) (w:∀a∈d,q6 a):a0 d (s.flatMap e)=a0 d s:=by
 induction s with
 | nil=>rfl
 | cons x y ε=>
   let u:=sub x (by simp)
   let z:=ε (fun a o=>sub a (by simp [o]))
   change a0 d (e x++y.flatMap e)=a0 d ([x]++y)
   rw [f3,f3,z]
   by_cases k:q6 x
   · rw [m.p1 x u k]
   · let oW:=m.re x u k
     rw [cC d (e x) (fun a o ζ=>oW.2.2 a o (w a ζ))]
     let no:x∉d:=fun h=>k (w x h)
     simp [a0,no]
lemma l1.count_eq {v e q6} (d:l1 v e q6) (s:W) (sub:∀a∈s,a∈v) (x) (k:q6 x):(s.flatMap e).count x=s.count x:=by
 let h:=Φ (List.count x) (d.wh s [x] sub (by simpa using k))
 simpa [a0] using h
lemma l1.a2a {v e q6 r} (d:l1 v e q6) (m:1 < r) (b9:A1.g7 r (v.flatMap e)):A1.g7 r v:=by
 intro x
 by_cases use:x∈v
 · by_cases k:q6 x
   · rw [←d.count_eq v (fun _ h=>h) x k];exact b9 x
   · rw [(d.re x use k).1];omega
 · rw [U7.mpr use];omega
lemma uZ {r d a1 v x y c} (b9:A1.g7 r v) (h:a4 r d a1 v (r9 r x y c)):v.count x=r∧v.count y=r:=by
 cases c with
 | l4 b5 k=>
   cases k
   · exact aq b9 h
   · exact (aq b9 h).s
 | y7 t9 k=>exact⟨h.2.1,h.2.2.1⟩
lemma l1.r9 {v e q6 r d a1 x y} (m:l1 v e q6) (μ:1 < r) (b9:A1.g7 r (v.flatMap e)) (c) (r7:a4 r d a1 v (A2.r9 r x y c)):a4 r d a1 (v.flatMap e) (A2.r9 r x y c):=by
 let ⟨ι,θ⟩:=uZ (m.a2a μ b9) r7
 have eY (a) (count:v.count a=r):q6 a:=by
   apply T6
   intro k
   let κ:a∈v:=U5.mp (by omega)
   have:=(m.re a κ k).1;omega
 let ε:=eY x ι
 let ζ:=eY y θ
 have eq (a b) (ξ:q6 a) (hb:q6 b):a0 [a,b] (v.flatMap e)=a0 [a,b] v:=
   m.wh v [a,b] (fun _ h=>h) (by simpa using And.intro ξ hb)
 have o (pat:J q4) (inside:∀a∈pat,a.1∈[x,y])
     (iL:a4 r d a1 v (.o8 pat)):a4 r d a1 (v.flatMap e) (.o8 pat):=by
   refine⟨iL.1,uJ [x,y] _ pat ?_⟩
   rw [eq x y ε ζ]
   exact fJ _ _ _ inside iL.2
 cases c with
 | l4 b5 u=>
   cases u with
   | false=>
     let ⟨z,w,b5,c5,η⟩:=r7
     exact⟨z,w,b5,c5,(eq x y ε ζ).trans η⟩
   | true=>
     let ⟨z,w,b5,c5,η⟩:=r7
     exact⟨z,w,b5,c5,(eq y x ζ ε).trans η⟩
 | y7 y7 u=>
   let ⟨z,_,_,j6,o8,_⟩:=r7
   refine⟨z,(m.count_eq _ (fun _ h=>h) x ε).trans ι,(m.count_eq _ (fun _ h=>h) y ζ).trans θ,?_,?_,True.intro⟩
   · rcases j6 with l|ν
     · exact .inl ⟨o _ (by simp) l.1,True.intro⟩
     · exact .inr ⟨o _ (by simp) ν.1,True.intro⟩
   · cases u<;>exact o _ (by simp) o8
lemma l1.x9 {v e q6 r d a1} (h:l1 v e q6) (m:1 < r) (b9:A1.g7 r (v.flatMap e)) (s p) (x9:aj r d a1 v s p):aj r d a1 (v.flatMap e) s p:=by
 induction p generalizing s with
 | nil=>exact True.intro
 | cons step o k=>exact⟨h.r9 m b9 step.2 x9.1,k _ x9.2⟩
lemma l1.jw {v e q6 r d a1} (k:l1 v e q6) (m:1 < r) (b9:A1.g7 r (v.flatMap e)) {s t J} (jw:eI r d a1 v s t J):eI r d a1 (v.flatMap e) s t J:=by
 let ⟨p,h,o,u⟩:=jw
 exact⟨p,k.x9 m b9 s p h,o,u⟩
lemma l1.ld {v e q6} (k:l1 v e q6) (x i y) (w:q6 x) (η:f2 v x i y) (a) (θ:a∈e y):f2 (v.flatMap e) x i a:=by
 let ⟨j,z⟩:=η
 let ε:(x,i+1)∈e9 v:=z.mem (by simp)
 let bound:i+1 < v.count x:=by simpa using (kI (fun _=>0) _ x _ ε).2
 let ⟨L,I,R,rW,u,cons⟩:=a5j v x i bound
 let ι:=by
   apply (gd L I R x y cons).mp
   rw [←rW,u];exact⟨j,z⟩
 let ζ:(I.flatMap e).count x=I.count x:=k.count_eq I (fun a h=>by simp [rW,h]) x w
 let o:=k.count_eq L (fun a h=>by simp [rW,h]) x w
 let κ:=k.p1 x (by simp [rW]) w
 let d:v.flatMap e=
     (L.flatMap e)++[x]++I.flatMap e++[x]++R.flatMap e:=by
   simp [rW,κ]
 rw [d,←u,←o]
 exact (gd _ _ _ _ _ (U7.mp (ζ.trans (U7.mpr cons)))).mpr (U1.mpr ⟨y,ι,θ⟩)
lemma l1.b8p {v e q6 r} (d:l1 v e q6) (x i) (u:q6 x) (f5:∀a,f2 (v.flatMap e) x i a→q6 a∧(v.flatMap e).count a=r):∀y,f2 v x i y→v.count y=r:=by
 intro y z
 let ⟨j,m⟩:=z
 let eY:y∈v:=n0 _ _ (y,j) (m.mem (by simp))
 by_cases o:q6 y
 · let mem:y∈e y:=by rw [d.p1 y eY o];simp
   exact (d.count_eq v (fun _ h=>h) y o).s.trans ((f5 y (d.ld x i y u ⟨j,m⟩ y mem)).2)
 · let oW:=d.re y eY o
   obtain⟨a,w⟩:∃a,a∈e y:=by
     cases he:e y with
     | nil=>exact (oW.2.1 he).elim
     | cons a y2=>exact⟨a,by simp⟩
   exact (oW.2.2 a w (f5 a (d.ld x i y u ⟨j,m⟩ a w)).1).elim
lemma l1.m7 {v e q6 r d a1 h J} (k:l1 v e q6) (u:1 < r) (b9:A1.g7 r (v.flatMap e)) (f5:∀x,eI r d a1 (v.flatMap e) h x J→q6 x∧∀i,j2 i→∀y,f2 (v.flatMap e) x i y→q6 y∧(v.flatMap e).count y=r):bh r d a1 v h J:=by
 intro x jw i m
 let ⟨o,a3r⟩:=f5 x (k.jw u b9 jw)
 exact k.b8p x i o (a3r i m)
end K0
end
section
namespace A7
open A2 C9 A6.e6
def m8 (a:h7):k0:=fun x y=>x=a.a2∧y=a.a7
def u5 (s:d4):=if s.w2 then s.a8.a7 else s.a8.a2
def ck (d:ℕ→ℕ):q9→q9
 | .l9 a=>.l9 (d a)
 | .x7 h=>.x7 (h.map d)
def p5 (d:ℕ→ℕ) (s:d4):d4:=
 {s with a8:=e8 d s.a8,q1:=q5 d s.q1,z8:=ck d s.z8}
def lX (d:ℕ→ℕ) (f:b0):b0:=
 {f with a8:=e8 d f.a8,b:=e8 d f.b,c:=e8 d f.c}
def d0 (r:ℕ) (v:W):=∀a b,¬A5.l3 r v a b
lemma bT {r v} (dT:d0 r v) {a b} (h:a≠b):¬A5.n4 r v a b:=by
 intro n7
 let xQ:=n7.2.2
 cases xQ with
 | refl=>exact h rfl
 | n8 _ d=>rcases d with f|b<;>exact dT _ _ (by assumption)
lemma a61 {r d a1 k w a b} (c) (m:V r d a1 w (r9 r a b c)):V r d k w (r9 r a b c):=by
 apply mD _ m
 cases c with
 | l4 b5 h=>cases h<;>rfl
 | y7 t9 h=>rfl
lemma hA {r d a1 k w} (a p) (h:aj r d a1 w a p):aj r d k w a p:=by
 induction p generalizing a with
 | nil=>exact True.intro
 | cons pair p m=>exact⟨a61 pair.2 h.1,m pair.1 h.2⟩
lemma yh {r k a1 w o i} (d) (q:V r k a1 w (i7 r o i d)):j2 i:=by
 cases d with
 | l9 a=>exact q.1.1
 | x7 m=>
   cases m with
   | nil=>have h:([]:J ℕ).length=5:=q.1;contradiction
   | cons a _=>exact q.2.2.1.1.2.1
lemma mS {r v u h x i} (d a) (r1:j2 i) (dT:d0 r u) (o:∀{a y},p4 v h r y a→d a=y) (m:∀y,f2 v x i y→v.count y=r→f2 u x i y∧u.count y=r) {w a1} (k:E4.c4m v h x i r a):a4 r w a1 u (i7 r x i (ck d a)):=by
 cases a with
 | l9 s=>exact k.elim
 | x7 ζ=>
   let ⟨f,η,π,rV⟩:=k
   have eq (a:ℕ) (inxs:a∈ζ):d a=f a:=
     o ⟨(rV a inxs).2.2,(rV a inxs).2.1⟩
   let ε:ζ.map d=ζ.map f:=X3 eq
   let ν:(x::ζ.map d).Pairwise (fun a b=>¬A5.n4 r u a b):=by
     rw [ε];exact π.imp (fun ξ=>bT dT ξ)
   refine⟨by simpa [A2.a4] using η,(E4.aN _).mpr ν,?_,True.intro⟩
   apply (oC _).mpr
   intro q κ
   obtain⟨z,μ,rfl⟩:=U2.mp κ
   obtain⟨a,ι,rfl⟩:=U2.mp μ
   let θ:=rV a ι
   let out:=m (f a) θ.1 θ.2.2
   exact eq a ι▸And.intro out.2 (And.intro r1 out.1)
lemma a2b {r v h x i} (d a) (r1:j2 i) (dT:d0 r v) (k:∀{a y},p4 v h r y a→d a=y) {u a1} (m:E4.c4m v h x i r a):a4 r u a1 v (i7 r x i (ck d a)):=
 mS d a r1 dT k (fun _ o w=>⟨o,w⟩) m
def a87 (r:ℕ) (k:r0→Prop) (v:W) (h:ℕ→W) (o:ℕ) (s:d4):Prop:=
 let d:=cK v h r
 let s':=p5 d s
 let m:=m8 s'.a8
 a4 r k m v (o5 s'.a8 s.c5)∧
 aj r k m v o s'.q1∧
 E4.c4m v h (d (f9 (u5 s) s.q1)) s.g3 r s.z8∧
 (d0 r v→a4 r k m v (s'.g1 r))
lemma b5b {r o a1 v h l k y} (μ:0 < r) (b9:A1.g7 r (l++v.flatMap h++k)) (s:d4) (τ:V r o a1 (l++v.flatMap h++k) (s.g1 r)) (c6:p4 v h r y (u5 s)) (m7:bh r o a1 v y 6):a87 r o v h y s:=by
 let d:=cK v h r
 let m:=m8 (e8 d s.a8)
 let θ:d (u5 s)=y:=cN μ (hJ b9) c6
 let ι:V r o a1 (l++v.flatMap h++k) (o5 s.a8 s.c5):=τ.1
 let a3d:=po (aw ι)
 let η:v9 r v h d (a9 s.a8):=by
   intro u mem
   let ξ:eI r o a1 (l++v.flatMap h++k) (u5 s) u 1:=by
     rcases (show u=s.a8.a2∨u=s.a8.a7 by simpa [a9] using mem) with rfl|rfl
     · cases z:s.w2<;>simp only [u5,z,V1,if_false,if_true]
       · exact dj _ _
       · exact a3d.2
     · cases z:s.w2<;>simp only [u5,z,V1,if_false,if_true]
       · exact a3d.1
       · exact dj _ _
   exact (nG μ b9 c6 m7 (by decide:1≤6) ξ).1
 let c5:=fM μ b9 s.a8 s.c5 η m (.inl ⟨rfl,rfl⟩) ι
 let ⟨κ,x,cJ⟩:=hO s τ
 let ν:=nI μ b9 c6 m7 s.q1 κ x
 let w:=f9 (u5 s) s.q1
 let ext:eI r o a1 (l++v.flatMap h++k) (u5 s) w 6:=
   ⟨s.q1,x,rfl,κ⟩
 let ⟨π,ε⟩:=nG μ b9 c6 m7 (Nat.le_refl _) ext
 let r1:=yh s.z8 cJ
 let ρ:=E4.cJ v h l k (d w) w s.g3 r
   μ b9 π.1 π.2 (m7 (d w) ε s.g3 r1) s.z8 cJ
 let σ:aj r o m v y (q5 d s.q1):=hA _ _ ν.1
 refine⟨c5,σ,ρ,?_⟩
 intro dT
 let term:V r o m v (i7 r (d w) s.g3 (ck d s.z8)):=
   a2b d s.z8 r1 dT (fun υ=>cN μ (hJ b9) υ) ρ
 let ζ:u5 (p5 d s)=d (u5 s):=by
   cases z:s.w2<;>simp [u5,p5,e8,z]
 refine⟨c5,by simpa [p5,q5,A2.a4] using κ,?_,True.intro⟩
 apply (jJ ..).mpr
 change aj r o m v (u5 (p5 d s)) (q5 d s.q1)∧
   V r o m v (i7 r (f9 (u5 (p5 d s)) (q5 d s.q1)) s.g3 (ck d s.z8))
 rw [ζ,bJ]
 exact⟨θ.symm▸σ,term⟩
def ju (b:Z) (n:h7):=if b then n.a7 else n.a2
def a83 (r:ℕ) (d:r0→Prop) (k:j3) (v:W) (h:ℕ→W) (f:b0):Prop:=
 let f':=lX (cK v h r) f
 let m:=m8 f'.a8
 a4 r d m v (o5 f'.a8 f'.c5)∧
 a4 r d m v (w6 k f'.a8 f'.b f'.aI)∧
 a4 r d m v (w6 k f'.a8 f'.c f'.aI)∧
 ju f'.g4 f'.b≠ju f'.g4 f'.c∧
 (d0 r v→a4 r d m v (f'.g1 k))
lemma uB {r u a1 v h l k x} (η : 0 < r)
    (b9 : A1.g7 r (l ++ v.flatMap h ++ k)) (z) (f : b0)
    (ζ : V r u a1 (l ++ v.flatMap h ++ k) (f.g1 z))
    (c6 : p4 v h r x f.a8.a2) (m7 : bh r u a1 v x 6) :
    a83 r u z v h f := by
  let d := cK v h r
  let m := m8 (e8 d f.a8)
  have o (n : h7) (use : n = f.a8 ∨ n = f.b ∨ n = f.c) : v9 r v h d (a9 n) := by
    intro a θ
    let eR := wl b9 z f ζ use
      (show a = n.a2 ∨ a = n.a7 by simpa [a9] using θ)
    exact (nG η b9 c6 m7 (by decide : 2 ≤ 6) eR).1
  have w (n : h7) (use : n = f.a8 ∨ n = f.b ∨ n = f.c) :
      v9 r v h d (a9 f.a8 ++ a9 n) := by
    intro a θ
    rcases X2.mp θ with ν|μ
    · exact o _ (.inl rfl) _ ν
    · exact o n use _ μ
  let c5 := fM η b9 f.a8 f.c5 (o _ (.inl rfl)) m (.inl ⟨rfl,rfl⟩) ζ.1
  let b := dW (dst := m) (qg η b9 z f.a8 f.b f.aI (w _ (.inr (.inl rfl))) ζ.2.1)
  let c := dW (dst := m) (qg η b9 z f.a8 f.c f.aI (w _ (.inr (.inr rfl))) ζ.2.2.1)
  have ι (n : h7) : ju f.g4 n ∈ a9 n := by
    cases e : f.g4 <;> simp [ju,a9]
  let κ := o f.b (.inr (.inl rfl)) _ (ι f.b)
  let ξ := o f.c (.inr (.inr rfl)) _ (ι f.c)
  let y : d (ju f.g4 f.b) ≠ d (ju f.g4 f.c) := by
    intro eq
    let n7 := N3.b0w v h _ κ.1 (hJ b9) _ _ κ.2 (eq.symm ▸ ξ.2)
    apply ζ.2.2.2.1
    exact A5.qW ⟨l,k,rfl⟩
      (fun a => by rw [n2]; exact b9 a) n7
  have a21 (n : h7) : ju f.g4 (e8 d n) = d (ju f.g4 n) := by
    cases f.g4 <;> rfl
  let ε : ju f.g4 (e8 d f.b) ≠ ju f.g4 (e8 d f.c) := by
    simpa [a21] using y
  exact ⟨c5,b,c,ε,fun dT => ⟨c5,b,c,bT dT ε,True.intro⟩⟩
end A7
end
section
open A2 C9
def bX (d:ℕ→ℕ) (e:a3):a3:=
 ⟨e8 d e.a,e8 d e.b,e8 d e.right,e8 d e.left,e8 d e.r5,e8 d e.up,e8 d e.p3⟩
def bO (d:ℕ→ℕ) (e:a3) (s t:ℕ):Prop:=
 (s=d e.a.a2∧t=d e.a.a7)∨(s=d e.b.a2∧t=d e.b.a7)
lemma qE {r d a1 w b q} (f:b=true→a4 r d a1 w q):a4 r d a1 w (fe b q):=by
 cases b
 · exact True.intro
 · exact f rfl
lemma gJ {r d a1 w b q} (h:b=true) (f:a4 r d a1 w (fe b q)):a4 r d a1 w q:=by simpa [fe,h] using f
lemma b00 {r d a1 w} (k : j3) (e : a3)
    (h : a4 r d a1 w (e.g1 k)) :
    ∃ p, a4 r d a1 w (j5 p e.a e.b) ∨
         a4 r d a1 w (j5 p e.b e.a) := by
  let m := h.2.2.1
  let succ := h.2.2.2.1
  unfold g5 at succ
  dsimp only at succ
  split at succ
  next ret => exact ⟨4,succ.2.1⟩
  next noReturn =>
    let eq := succ.1
    cases u0 : n5 k e.a with
    | true =>
      let r5 : k.f4 e.a.b5 = false := by simpa [u0] using noReturn
      let fr : e.r5 = e.b := by simpa [u0,A2.a4] using eq
      let h := gJ (by simp [r5]) m.2.2.1
      exact ⟨_,.inl (fr ▸ h.2)⟩
    | false =>
      cases au : k.n9 e.a.b5 with
      | true =>
        let left : k.left e.a.b5 = false := by simpa [n5,au] using u0
        let fr : e.left = e.b := by simpa [u0,au,A2.a4] using eq
        let h := gJ (by simp [left]) m.2.1
        exact ⟨_,.inr (fr ▸ h.2.1)⟩
      | false =>
        let right : k.right e.a.b5 = false := by simpa [n5,au] using u0
        let fr : e.right = e.b := by simpa [u0,au,A2.a4] using eq
        let h := gJ (by simp [right]) m.1
        exact ⟨_,.inl (fr ▸ h.2.1)⟩
lemma vj {r w a1 v h l k d} (μ : 0 < r)
    (b9 : A1.g7 r (l ++ v.flatMap h ++ k)) (o : j3) (e : a3)
    (x : ∀ n, gU o e n → v9 r v h d (a9 n))
    (π : a4 r w a1 (l ++ v.flatMap h ++ k) (e.g1 o)) :
    a4 r w (bO d e) v ((bX d e).g1 o) := by
  have z6 {n m} (an : gU o e n) (am : gU o e m) :
      v9 r v h d (a9 n ++ a9 m) := by
    intro y ω
    rcases X2.mp ω with h|h
    · exact x n an y h
    · exact x m am y h
  have z (ν : o.right e.a.b5 = false) :=
    gJ (by simp [ν]) π.2.2.1.1
  have θ (φ : o.left e.a.b5 = false) :=
    gJ (by simp [φ]) π.2.2.1.2.1
  have η (κ : o.f4 e.a.b5 = false) :=
    gJ (by simp [κ]) π.2.2.1.2.2.1
  have ξ (υ : o.iH e.a.b5 = false) :=
    gJ (by simp [υ]) π.2.2.1.2.2.2.1
  have ε (ν : o.right e.a.b5 = false) (κ : o.f4 e.a.b5 = false) :=
    gJ (by simp [ν,κ]) π.2.2.1.2.2.2.2.1
  let χ : a4 r w (bO d e) v (ag o (bX d e)) := by
    refine ⟨qE (fun b => ?_),qE (fun b => ?_),qE (fun b => ?_),
            qE (fun b => ?_),qE (fun b => ?_),True.intro⟩
    · let ν : o.right e.a.b5 = false := by simpa [bX,e8] using b
      exact ew μ b9 o _ _ (z6 .a8 (.right ν)) (z ν)
    · let φ : o.left e.a.b5 = false := by simpa [bX,e8] using b
      exact ew μ b9 o _ _ (z6 (.left φ) .a8) (θ φ)
    · let κ : o.f4 e.a.b5 = false := by simpa [bX,e8] using b
      exact fh μ b9 o _ _ (z6 .a8 (.r5 κ)) (η κ)
    · let υ : o.iH e.a.b5 = false := by simpa [bX,e8] using b
      exact fh μ b9 o _ _ (z6 (.up υ) .a8) (ξ υ)
    · obtain ⟨ν,κ⟩ : o.right e.a.b5 = false ∧ o.f4 e.a.b5 = false := by
        simpa [bX,e8] using b
      exact ⟨fh μ b9 o _ _ (z6 (.right ν) (.p3 ν κ)) (ε ν κ).1,
             ew μ b9 o _ _ (z6 (.r5 κ) (.p3 ν κ)) (ε ν κ).2⟩
  let ρ := fM μ b9 e.a true (x _ .a8) (bO d e)
    (Or.inl (Or.inl ⟨rfl,rfl⟩)) π.1
  let σ := fM μ b9 e.b false (x _ .cg) (bO d e)
    (Or.inl (Or.inr ⟨rfl,rfl⟩)) π.2.1
  refine ⟨ρ,σ,χ,?_,True.intro⟩
  have τ (pat) (mem : ∀ u ∈ pat, u.1 ∈ a9 e.a ++ a9 e.b) (ι :
      a4 r w a1 (l ++ v.flatMap h ++ k) (.o8 pat)) :
      a4 r w a1 v (.o8 (pat.map (cI d))) := by
    obtain ⟨p,eH|gN⟩ := b00 o e π
    · exact it μ b9 _ _ p (z6 .a8 .cg) eH pat mem ι
    · exact it μ b9 _ _ p (z6 .cg .a8) gN pat
        (fun u ψ => by have := mem u ψ; simpa [or_comm] using this) ι
  let ζ := π.2.2.2.1
  unfold g5 at ζ ⊢
  dsimp only [bX,e8] at ζ ⊢
  change a4 r w _ v (if n5 o e.a && o.f4 e.a.b5 then _ else _)
  split at ζ
  next ret =>
    rw [if_pos ret]
    let ι := τ [(e.b.a2,0),(e.a.a2,0)] (by simp [a9]) ζ.2.2.1
    refine ⟨ζ.1,?_,ι,True.intro⟩
    rcases ζ.2.1 with f|b
    · exact .inl (nB μ b9 _ _ _ (z6 .a8 .cg) f)
    · exact .inr (nB μ b9 _ _ _ (z6 .cg .a8) b)
  next noReturn =>
    rw [if_neg noReturn]
    let ι := τ [(e.a.a2,0),(e.b.a2,0)] (by simp [a9]) ζ.2
    refine ⟨?_,ι⟩
    change (if n5 o e.a then e8 d e.r5 else
      if o.n9 e.a.b5 then e8 d e.left else e8 d e.right) = e8 d e.b
    let eq := ζ.1
    cases u0 : n5 o e.a <;> cases parity : o.n9 e.a.b5 <;>
      simp [u0,parity] at eq ⊢ <;>
      exact Φ (e8 d) eq
lemma mU {r m a1 v h l k u J} (x : 0 < r)
    (b9 : A1.g7 r (l ++ v.flatMap h ++ k)) (w : j3) (e : a3)
    (z : a4 r m a1 (l ++ v.flatMap h ++ k) (e.g1 w))
    (d : Z)
    (c6 : p4 v h r u (if d then e.b.a2 else e.a.a2))
    (m7 : bh r m a1 v u J) (o : 4 ≤ J) :
    a4 r m (bO (cK v h r) e) v ((bX (cK v h r) e).g1 w) := by
  apply vj x b9 w e _ z
  intro n i1 y ε
  let w8 : y = n.a2 ∨ y = n.a7 := by simpa [a9] using ε
  let ⟨a,b⟩ := a7f b9 w e z i1 w8
  let jw : eI r m a1 (l ++ v.flatMap h ++ k)
      (if d then e.b.a2 else e.a.a2) y 4 := by cases d <;> assumption
  exact (nG x b9 c6 m7 o jw).1
lemma tF {r u a1 v h l k w J} (ε : 0 < r)
    (b9 : A1.g7 r (l ++ v.flatMap h ++ k)) (x : j3) (e : a3)
    (z : a4 r u a1 (l ++ v.flatMap h ++ k) (e.g1 x))
    (d o : Z)
    (c6 :
             let a := if d then e.b else e.a
             p4 v h r w (if o then a.a7 else a.a2))
    (m7 : bh r u a1 v w J) (m : (if o then 5 else 4) ≤ J) :
    a4 r u (bO (cK v h r) e) v ((bX (cK v h r) e).g1 x) := by
  cases o with
  | false =>
    cases d
    · exact mU ε b9 x e z false c6 m7 m
    · exact mU ε b9 x e z true c6 m7 m
  | true =>
    apply vj ε b9 x e _ z
    intro n i1 y ζ
    let w8 : y = n.a2 ∨ y = n.a7 := by simpa [a9] using ζ
    let ⟨a,b⟩ := a7f b9 x e z i1 w8
    cases d
    · let step := (po (aw z.1)).2
      exact (nG ε b9 c6 m7 m (fO step a)).1
    · let step := (po (aw z.2.1)).2
      exact (nG ε b9 c6 m7 m (fO step b)).1
end
section
open F6 B9
variable {A : Type} [A41 A]
abbrev dm:=Option W
lemma hR {e:A→W→W→Z} (k:O (fun x:A×(W×W)=>e x.1 x.2.1 x.2.2)) {T:A→W} {z:A→dm} (o:O T) (m:O z):O fun a=>a7x (e a) (T a) (z a):=by
 let h (a:A) (w:W):=vd (e a) (T a) w
 let d:Primrec₂ h:=
   V0 (o6 (A:=A×W) (e:=fun q=>e q.1) (k.c (W8 A48 Θ)) (o.c Δ) Θ)
 exact (A33 m A42 d).q
   (fun a=>by cases z a<;>rfl)
lemma c0l {e:A→W→W→Z} (o:O (fun x:A×(W×W)=>e x.1 x.2.1 x.2.2)) {T:A→W} {x y:A→dm} (m:O T) (w:O x) (ε:O y):O fun a=>b37 (e a) (T a) (x a) (y a):=by
 let d (a:A) (u v:W):=vd (e a) (T a) u&&vd (e a) (T a) v&&a7n (e a) u v
 let k:O (fun p:((A×W)×W)×(W×W)=>e p.1.1.1 p.2.1 p.2.2):=
   o.c (W8 (Ω A48) Θ)
 let z:O (fun p:(A×W)×W=>d p.1.1 p.1.2 p.2):=
   S2 (S2 (o6 (A:=(A×W)×W) (e:=fun p=>e p.1.1) k (m.c A48) A47) (o6 (A:=(A×W)×W) (e:=fun p=>e p.1.1) k (m.c A48) Θ))
     (b0e (A:=(A×W)×W) (e:=fun p=>e p.1.1) k A47 Θ)
 let tail (a:A) (u:W):Z:=Option.casesOn (y a) false (d a u)
 let tr:Primrec₂ tail:=V0
   (A33 (ε.c Δ) A42 z.to₂)
 exact (A33 w A42 tr).q
   (fun a=>by cases x a<;>cases h:y a<;>simp [tail,d,h,b37])
lemma oy {e:A→W→W→Z} (d:O (fun x:A×(W×W)=>e x.1 x.2.1 x.2.2)) {T:A→W} {x y:A→dm} (h:O T) (m:O x) (k:O y):O fun a=>a71 (e a) (T a) (x a) (y a):=
 T1 (S2 (T2 (hR d h m)) (T2 (hR d h k)))
  (c0l d h m k)
end
section
namespace E0
open A1 F6 B9
abbrev r0:=J Z
abbrev a6m:=J (ℕ×ℕ)
abbrev a5l:=J (J ℕ×Z)
abbrev b04:=ℕ×W×W×ℕ×r0×a5l×W×W×W
def zR : d7 ℕ ≃ b04 where
  toFun f := (f.kU,f.tY,f.uT,f.qR,f.b5,f.b1,f.j9,f.o3,f.p8)
  invFun d := ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2.1,d.2.2.2.2.2.2.1,
    d.2.2.2.2.2.2.2.1,d.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance framePrimcodable:A41 (d7 ℕ):=Primcodable.ofEquiv _ zR
lemma rp:O zR:=A18
lemma tX:O zR.symm:=Z5
variable {A B C : Type} [A41 A] [A41 B] [A41 C]
lemma rB {l:A→J B} {p:A→B→Z} (h:O l) (d:Primrec₂ p):O fun a=>(l a).all (p a):=by
 apply (T2 (oH h (Primrec.not.comp₂ d))).q
 intro a;simp [List.not_any_eq_all_not,Bool.not_not]
lemma b7b {z:A→ℕ} {l:A→W} (h:O z) (d:O l):O fun a=>(l a).count (z a):=by
 apply (S6 (B9.filter d ((Primrec.beq.c Θ (h.c Δ)).to₂))).q
 intro a
 simp [List.count_eq_countP,List.countP_eq_length_filter]
lemma nodup {l:A→W} (d:O l):O fun a=>decide (l a).Nodup:=by
 apply (rB d ((Ψ (b7b Θ (d.c Δ)) A38).d.to₂)).q
 intro a
 apply Y7.mpr
 simp [List.nodup_iff_count_eq_one]
lemma hV {v:A→B} (d:O v):O fun a=>[v a]:=S3 d A43
lemma dx:O v5:=
 S3 X9 (hV Primrec.not)
lemma iE:O r2:=
 S4 (S4 (.const _) (V8 X9 (dx.comp₂ .right))) (.const _)
lemma kU:O (@d7.kU ℕ):=(Ω rp)
lemma tY:O (@d7.tY ℕ):=(Ω (Ξ rp))
lemma uT:O (@d7.uT ℕ):=(Ω (Ξ (Ξ rp)))
lemma qR:O (@d7.qR ℕ):=(Ω (Ξ (Ξ (Ξ rp))))
lemma b5:O (@d7.b5 ℕ):=(Ω (Ξ (Ξ (Ξ (Ξ rp)))))
lemma b1:O (@d7.b1 ℕ):=(Ω (Ξ (Ξ (Ξ (Ξ (Ξ rp))))))
lemma j9:O (@d7.j9 ℕ):=(Ω (Ξ (Ξ (Ξ (Ξ (Ξ (Ξ rp)))))))
lemma o3:O (@d7.o3 ℕ):=(Ω (Ξ (Ξ (Ξ (Ξ (Ξ (Ξ (Ξ rp))))))))
lemma p8:O (@d7.p8 ℕ):=(Ξ (Ξ (Ξ (Ξ (Ξ (Ξ (Ξ (Ξ rp))))))))
lemma p:O (@d7.p ℕ):=S3 kU tY
lemma q:O (@d7.q ℕ):=S4 uT (hV qR)
lemma j6:O (@d7.j6 ℕ):=
 S4 (S4 (S4 (S4 (S4 p p) q) p) q) q
lemma fD:O (@d7.fD ℕ):=V8 b1 <| V0 <|
 S4 A46
  (W6 (Ψ A45 A39) (q.c Δ) (p.c Δ))
lemma c4c:Primrec₂ (@d7.pair ℕ):=V0 <|
 W6 (Ψ Θ A39)
  (S4 (q.c Δ) (p.c Δ))
  (S4 (p.c Δ) (q.c Δ))
lemma r8:Primrec₂ (@d7.r8 ℕ):=V0 <|
 (S4 (S4 (S4 (S4 (S4 (S4 (S4 (j6.c Δ) (fD.c Δ)) (j9.c Δ)) (c4c.c Δ Θ)) (o3.c Δ)) (p.c Δ)) (p8.c Δ)) (q.c Δ))
end E0
end
section
namespace C8
open D2 B0
lemma a7c {u v:ℕ→F n} {w x:ℕ} (d:x < w) (eq:∀j,j < w→u j=v j):gC u x=gC v x:=by grind [gC]
lemma a35 {u v:ℕ→F n} {w x:ℕ} (d:x < w) (eq:∀j,j < w→u j=v j):cZ u w x=cZ v w x:=by grind [cZ]
lemma b6m {d:dk} {p w:ℕ} (h:p < w) (iG:¬oE d w p):jS d p < w:=by
 cases d<;>simp [oE,jS] at*<;>omega
lemma c2d (M : TM g q) {w s : ℕ} (T : ah (aB M) w s) :
    ∀ t,t ≤ s → (run M t).pos < w ∧ ∀ x,x < w → T.l7 t x = u0 M t x := by
  intro t; induction t with
  | zero =>
    intro _
    refine ⟨T.k1,?_⟩
    intro x h
    rw [T.c6 x h]
    by_cases e : x = 0 <;> simp [aB,u0,run,init,h8,e]
  | succ t o =>
    intro u
    let ⟨k,eq⟩ := o (by omega)
    have a0f (x : ℕ) (h : x < w) :=
      T.q1 t (by omega) x h
    have d (x : ℕ) (h : x < w) :
        (aB M).next (gC (u0 M t) x) (u0 M t x) (cZ (u0 M t) w x) = some (T.l7 (t+1) x) := by
      simpa [a7c h eq,a35 h eq,eq x h] using a0f x h
    let p := (run M t).pos
    let z := (run M t).state
    let tape := (run M t).tape
    let iG : ¬oE (M.l5 z (tape p)).aI w p := by
      intro m
      let aW := d p k
      change (update M.l5 _ (dec M (jR _)) _).map jR = _ at aW
      rw [b55,b10,wi] at aW
      rw [((a4g M.l5 tape w p z k).mpr m)] at aW
      contradiction
    refine ⟨b6m k iG,?_⟩
    intro x h
    exact W7 ((d x h).s.trans (vt M t w x k iG h))
def sI (M : TM g q) (t : ℕ) := (run M t).pos = 0 ∧ (run M t).state = M.accept
lemma qX (M : TM g q) {w s : ℕ} (T : ah (aB M) w s) : sI M s := by
  let eq := ((c2d M T s (by omega)).2 0 T.k1).s.trans T.accept
  let head := Φ a9j.head (c0b M eq)
  by_cases e : (run M s).pos = 0
  · exact ⟨e,by simpa [h8,e] using head⟩
  · simp [h8,V2 e] at head
lemma b1u (M : TM g q) {s} (d : sI M s) : run M (s+1) = run M s := by
  have h (c : r4 g q) (at0 : c.pos = 0) (state : c.state = M.accept) (eq0 : c.tape 0 = M.c7) :
      step M c = c := by
    cases c with
    | mk tape pos k =>
      change pos = 0 at at0; change k = M.accept at state
      subst pos; subst k
      change tape 0 = M.c7 at eq0
      let o2 : y3 tape 0 M.c7 = tape := by funext x; by_cases e : x = 0 <;> simp [y3,e,eq0]
      simp [step,eq0,M.jj,jS,o2]
  exact h (run M s) d.1 d.2 ((gQ M s 0).mpr rfl)
lemma b80 (M : TM g q) {s : ℕ} (d : sI M s) (x : ℕ) :
    u0 M (s+1) x = u0 M s x := by unfold u0; rw [b1u M d]
lemma a5t (M : TM g q) {w s : ℕ} (T : ah (aB M) w s) :
    ∀ x,x < w → (aB M).next (gC (T.l7 s) x) (T.l7 s x) (cZ (T.l7 s) w x) = some (T.l7 s x) := by
  have ⟨hp,eq⟩ := c2d M T s (by omega)
  let g := qX M T
  let iG : ¬oE (M.l5 (run M s).state ((run M s).tape (run M s).pos)).aI w (run M s).pos := by
    simp [g.1,g.2,(gQ M s 0).mpr rfl,M.jj,oE]
  intro x d
  rw [a7c d eq,a35 d eq,eq x d,vt M s w x hp iG d,b80 M g]
lemma a27 (M : TM g q) {s : ℕ} (g : sI M s) : Nonempty (ah (aB M) (s+2) s) := by
  refine ⟨⟨by omega,u0 M,?_,?_,?_,?_⟩⟩
  · intro x _; by_cases e : x = 0 <;> simp [u0,run,init,h8,aB,e]
  · intro y _ x _; simp [aB,u0,wi,h8]
    by_cases e : x = 0
    · simp [e,(gQ M y 0).mpr rfl]
    · let f : (run M y).tape x ≠ M.c7 := fun h=>e ((gQ M y x).mp h)
      simp [e,f]
  · intro y k x d; exact vt M _ _ _ (by have := a60 M y; omega) (a9c M (by omega)) d
  · simp [u0,aB,h8,g.1,g.2,(gQ M s 0).mpr rfl]
lemma c0r (M : TM g q) : (∃ t,sI M t) ↔ ∃ w s, Nonempty (ah (aB M) w s) := by
  constructor
  · rintro ⟨s,g⟩; exact ⟨_,s,a27 M g⟩
  · rintro ⟨w,s,⟨T⟩⟩; exact ⟨s,qX M T⟩
end C8
end
section
open A6.e6 A2 K0
def gn (r:ℕ) (d:r0→Prop) (a1:k0) (u:W) (q6:ℕ→Prop) (h J:ℕ):Prop:=
 ∀x,eI r d a1 u h x J→
  q6 x∧∀i,j2 i→∀y,f2 u x i y→q6 y∧u.count y=r
lemma ao {v e q6 r o a1 m J h l k s} (ε:l1 v e q6) (θ:1 < r) (x:A1.g7 r (v.flatMap e)) (f5:gn r o a1 (v.flatMap e) q6 m J) (z:A1.g7 r (l++v.flatMap h++k)) (c6:p4 v h r m s) (p:List bG) (ζ:p.length≤J) (x9:aj r o a1 (l++v.flatMap h++k) s p):
   let d:=cK v h r
   let y:=d (f9 s p)
   aj r o a1 (v.flatMap e) m (q5 d p)∧
     f9 m (q5 d p)=y∧(q5 d p).length=p.length∧q6 y∧
     p4 v h r y (f9 s p)∧p4 (v.flatMap e) h r y (f9 s p):=by
 let d:=cK v h r
 let pos:0 < r:=by omega
 let ⟨k6,u⟩:=nI pos z c6 (ε.m7 θ x f5) p ζ x9
 let w:=ε.x9 θ x m _ k6
 let κ:f9 m (q5 d p)=d (f9 s p):=by rw [←(cN pos (hJ z) c6),bJ]
 let η:(q5 d p).length=p.length:=by simp [q5]
 let eR:eI r o a1 (v.flatMap e) m (d (f9 s p)) J:=
   ⟨q5 d p,w,κ,η▸ζ⟩
 let ι:=(f5 _ eR).1
 exact⟨w,κ,η,ι,u,(ε.count_eq v (fun _ h=>h) _ ι).trans u.1,u.2⟩
end
section
namespace K3
open A6.e6 A2 K0 C9
section
variable {r : Nat} {v : W} {e : Nat → W} {q6 : Nat → Prop}
 {allow:r0→Prop} {a1:k0}
lemma jn (h:l1 v e q6) (o:1 < r) (b9:A1.g7 r (v.flatMap e)) {a:h7} (d:a4 r allow a1 v (e5 a)):∀x∈a9 a,q6 x:=by
 let ⟨k,cn'⟩:=aq (h.a2a o b9) d
 intro x m
 let w:v.count x=r:=by
   rcases (show x=a.a2∨x=a.a7 by simpa [a9] using m) with eq|eq
   · exact eq▸k
   · exact eq▸cn'
 apply T6
 intro oW
 have:=(h.re x (U5.mp (by omega)) oW).1
 omega
lemma gH (k:l1 v e q6) (m:1 < r) (b9:A1.g7 r (v.flatMap e)) {a c5} (d:a4 r allow a1 v (o5 a c5)):a4 r allow a1 (v.flatMap e) (o5 a c5):=by
 let eq:=k.wh v (a9 a) (fun _ h=>h) (jn k m b9 (aw d))
 exact⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,eq.trans d.2.2.2.2⟩
lemma qk (h:l1 v e q6) (k:1 < r) (b9:A1.g7 r (v.flatMap e)) {a:h7} (d:a4 r allow a1 v (e5 a)):a4 r allow a1 (v.flatMap e) (e5 a):=
 h.r9 k b9 (.l4 a.b5 false) d
lemma yT (o:l1 v e q6) {p:J q4} (j1:∀ev∈p,q6 ev.1) (d:a4 r allow a1 v (.o8 p)):a4 r allow a1 (v.flatMap e) (.o8 p):=by
 let k:=p.map Prod.fst
 let all:∀a∈k,q6 a:=by grind
 refine⟨d.1,uJ k _ p ?_⟩
 rw [o.wh v k (fun _ h=>h) all]
 exact fJ k _ p (fun ev m=>W4 m) d.2
lemma kM (d:l1 v e q6) {a i b j} (k:q6 a) (m:q6 b) (h:a4 r allow a1 v (aA a i b j)):a4 r allow a1 (v.flatMap e) (aA a i b j):=
 yT d (by simp [k,m]) h
lemma pu (d:l1 v e q6) (u:1 < r) (b9:A1.g7 r (v.flatMap e)) {p} {a b:h7} (y7:a4 r allow a1 v (j5 p a b)):a4 r allow a1 (v.flatMap e) (j5 p a b):=by
 let ⟨x,w,j6,o8,_⟩:=y7
 let o:=jn d u b9 x
 let m:=jn d u b9 w
 have k {xs ys:W} (kx:∀a∈xs,q6 a) (ky:∀a∈ys,q6 a)
     (obs:a4 r allow a1 v (r3 xs ys)):
     a4 r allow a1 (v.flatMap e) (r3 xs ys):=by
   apply (s4 _ _).mpr
   exact fun a y b z=>kM d (kx a y) (ky b z) ((s4 _ _).mp obs a y b z)
 refine⟨qk d u b9 x,qk d u b9 w,?_,?_,True.intro⟩
 · exact j6.elim (fun h=>Or.inl (k o m h)) (fun h=>Or.inr (k m o h))
 · let ka':q6 a.a2∧q6 a.a7:=by simpa [a9] using o
   let kb':q6 b.a2∧q6 b.a7:=by simpa [a9] using m
   exact yT d (by simp [ka'.1,ka'.2,kb'.1,kb'.2]) o8
lemma kf (d : l1 v e q6) (h : 1 < r) (b9 : A1.g7 r (v.flatMap e))
    {k a b} (q : a4 r allow a1 v (j7 k a b)) :
    a4 r allow a1 (v.flatMap e) (j7 k a b) := by
  let p := q.2.1
  exact ⟨q.1,pu d h b9 p,kM d (jn d h b9 p.1 _ (by simp [a9]))
    (jn d h b9 p.2.1 _ (by simp [a9])) q.2.2.1,True.intro⟩
lemma lY (d : l1 v e q6) (k : 1 < r) (b9 : A1.g7 r (v.flatMap e))
    {h a b} (q : a4 r allow a1 v (s6 h a b)) :
    a4 r allow a1 (v.flatMap e) (s6 h a b) := ⟨q.1,pu d k b9 q.2⟩
lemma tm (h : l1 v e q6) (k : 1 < r) (b9 : A1.g7 r (v.flatMap e))
    {m a b} (d) (q : a4 r allow a1 v (w6 m a b d)) :
    a4 r allow a1 (v.flatMap e) (w6 m a b d) := by
  cases d with
  | right => exact kf h k b9 q
  | left => exact kf h k b9 q
  | r5 => exact lY h k b9 q
  | up => exact lY h k b9 q
lemma eL {b q} (f:a4 r allow a1 v q→a4 r allow a1 (v.flatMap e) q) (h:a4 r allow a1 v (fe b q)):a4 r allow a1 (v.flatMap e) (fe b q):=by
 cases b
 · exact True.intro
 · exact f h
lemma b4t (h : l1 v e q6) (m : 1 < r) (b9 : A1.g7 r (v.flatMap e))
    {u : j3} {r7 : a3} (g1 : a4 r allow a1 v (r7.g1 u)) :
    a4 r allow a1 (v.flatMap e) (r7.g1 u) := by
  let ⟨a,b,k,succ,_⟩ := g1
  refine ⟨gH h m b9 a,gH h m b9 b,?_,?_,True.intro⟩
  · exact ⟨eL (kf h m b9) k.1,eL (kf h m b9) k.2.1,
      eL (lY h m b9) k.2.2.1,eL (lY h m b9) k.2.2.2.1,
      eL (fun ⟨d,r⟩ => ⟨lY h m b9 d,kf h m b9 r⟩) k.2.2.2.2.1,
      True.intro⟩
  · let w : q6 r7.a.a2 := jn h m b9 (aw a) _ (by simp [a9])
    let o : q6 r7.b.a2 := jn h m b9 (aw b) _ (by simp [a9])
    unfold g5 at succ ⊢
    dsimp only at succ ⊢
    split at succ
    next ret =>
      rw [if_pos ret]
      exact ⟨succ.1,succ.2.1.elim (fun f => Or.inl (pu h m b9 f))
        (fun b => Or.inr (pu h m b9 b)),kM h o w succ.2.2.1,True.intro⟩
    next notRet =>
      rw [if_neg notRet]
      exact ⟨succ.1,kM h w o succ.2⟩
end
end K3
end
section
namespace F9
open A2 K0
inductive eP where
 | p1 (a:ℕ)
 | oW (w:W)
 deriving DecidableEq
def a3x:eP→W | .p1 a=>[a] | .oW w=>w
def aT (a:ℕ):J eP→J eP
 | .oW w::tail=>.oW (a::w)::tail
 | cs=>.oW [a]::cs
def z9 (a5:W):W→J eP
 | []=>[]
 | a::u=>
   let y2:=z9 a5 u
   if a∈a5 then .p1 a::y2 else aT a y2
def o6 (a5:W):eP→Prop
 | .p1 a=>a∈a5
 | .oW w=>w≠[]∧∀a∈w,a∉a5
def rD:J eP→Prop
 | .oW _::.oW _::_=>False
 | _::tail=>rD tail
 | []=>True
lemma b1w (a) (d:J eP):(aT a d).flatMap a3x=a::d.flatMap a3x:=by
 cases d with
 | nil=>rfl
 | cons p tail=>cases p<;>rfl
lemma a06 (a5 u):(z9 a5 u).flatMap a3x=u:=by induction u<;>grind [z9,a3x,b1w]
lemma b1y {a k a5} (d:a∉a5) (all:∀c∈k,o6 a5 c):∀c∈aT a k,o6 a5 c:=by
 cases k with
 | nil=>simp [aT,o6,d]
 | cons p tail=>
   cases p with
   | p1 b=>simp [aT,o6,d] at*;exact all
   | oW w=>
     let h:=all (.oW w) (by simp)
     simp only [o6] at h
     simp only [aT,List.forall_mem_cons,o6]
     exact⟨⟨by simp,d,h.2⟩,fun c m=>all c (by simp [m])⟩
lemma jK (a5 u):∀c∈z9 a5 u,o6 a5 c:=by
 induction u with
 | nil=>simp [z9]
 | cons a u d=>
   by_cases k:a∈a5
   · simp [z9,if_pos k]
     exact⟨k,d⟩
   · simpa [z9,if_neg k] using b1y k d
lemma b6s {d} (a) (h:rD d):rD (aT a d):=by
 cases d with
 | nil=>exact True.intro
 | cons p tail=>
   cases p with
   | p1 b=>exact h
   | oW w=>cases tail with
     | nil=>exact True.intro
     | cons p' y2=>cases p'<;>exact h
lemma b9u (a5 u):rD (z9 a5 u):=by
 induction u with
 | nil=>exact True.intro
 | cons a u d=>
   by_cases k:a∈a5
   · simpa [z9,if_pos k,rD] using d
   · simpa [z9,if_neg k] using b6s a d
def u1 (u a5:W):=u.sum+a5.sum+1
lemma b77 {a} {w:W} (d:a∈w):a≤w.sum:=by induction w<;>grind [List.sum_cons]
def s9:ℕ→J eP→W
 | _,[]=>[]
 | n,.p1 a::cs=>a::s9 (n+1) cs
 | n,.oW _::cs=>n::s9 (n+1) cs
def bW:ℕ→J eP→ℕ→W
 | _,[],a=>[a]
 | n,.p1 _::cs,a=>bW (n+1) cs a
 | n,.oW w::cs,a=>if a=n then w else bW (n+1) cs a
def k6 (u a5:W):=s9 (u1 u a5) (z9 a5 u)
def bD (u a5:W):=bW (u1 u a5) (z9 a5 u)
lemma b16 (d a n) (h:a < n):bW n d a=[a]:=by
 induction d generalizing n with
 | nil=>rfl
 | cons p d k=>
   cases p<;>simp [bW,show a≠n by omega,k (n+1) (by omega)]
lemma b4i (d a5) (all:∀c∈d,o6 a5 c) (a n) (k:a < n) (use:a∈s9 n d):a∈a5:=by
 induction d generalizing n with
 | nil=>cases use
 | cons c d m=>
   let y2:=m (fun c h=>all c (by simp [h])) (n+1) (by omega)
   cases c with
   | p1 b=>
     rcases U4.mp use with eq|mem
     · obtain rfl:=eq;exact all (.p1 a) (by simp)
     · exact y2 mem
   | oW w=>
     rcases U4.mp use with eq|mem
     · omega
     · exact y2 mem
lemma jF (m:J eP) (a5 n) (all:∀c∈m,o6 a5 c) (o:∀a∈a5,a < n):(s9 n m).flatMap (bW n m)=m.flatMap a3x:=by
 induction m generalizing n with
 | nil=>rfl
 | cons c m y=>
   have k (p) (hp:p∈m):o6 a5 p:=all _ (by simp [hp])
   let tail:=y (n+1) k (fun a x=>by have:=o a x;omega)
   cases c with
   | p1 a=>
     let z:=o a (all (.p1 a) (by simp))
     simp [s9,bW,b16 m a (n+1) (by omega),a3x,tail]
   | oW w=>
     let u:n∉s9 (n+1) m:=by
       intro h
       have:=o n (b4i m a5 k n (n+1) (by omega) h)
       omega
     let eq:(s9 (n+1) m).flatMap (bW n (.oW w::m))=
         (s9 (n+1) m).flatMap (bW (n+1) m):=by
       simp [List.flatMap_def]
       apply Φ List.flatten
       exact X3 (fun a x=>by
         let v:a≠n:=fun d=>u (d▸x)
         simp [bW,v])
     change bW n (.oW w::m) n++(s9 (n+1) m).flatMap _=w++m.flatMap a3x
     rw [eq,tail]
     simp [bW]
lemma c41 (o a5 n) (all:∀c∈o,o6 a5 c) (x:∀a∈a5,a < n):∀g∈s9 n o,g∉a5→(s9 n o).count g=1∧bW n o g≠[]∧∀a∈bW n o g,a∉a5:=by
 induction o generalizing n with
 | nil=>simp [s9]
 | cons c o z=>
   intro g use h
   have k (p) (hp:p∈o):o6 a5 p:=all _ (by simp [hp])
   let tail:=z (n+1) k (fun a ζ=>by have:=x a ζ;omega) g
   cases c with
   | p1 a=>
     let v:g≠a:=fun d=>h (d▸all (.p1 a) (by simp))
     let m:g∈s9 (n+1) o:=by simpa [s9,v] using use
     simpa [s9,bW,T5,v,V2 v] using tail m h
   | oW w=>
     by_cases n7:g=n
     · subst g
       let y:n∉s9 (n+1) o:=fun u=>
         h (b4i o a5 k n (n+1) (by omega) u)
       let ε:=all (.oW w) (by simp)
       simpa [s9,bW,T5,U7.mpr y,o6] using ε
     · let m:g∈s9 (n+1) o:=by simpa [s9,n7] using use
       simpa [s9,bW,T5,n7,V2 n7] using tail m h
lemma eT (u a5):(k6 u a5).flatMap (bD u a5)=u:=
 (jF (z9 a5 u) a5 (u1 u a5) (jK a5 u) (fun a h=>by have:=b77 h;unfold u1;omega)).trans (a06 a5 u)
lemma dV (u a5) : l1 (k6 u a5) (bD u a5) (fun a => a ∈ a5) where
  p1 x _ q6 := b16 _ _ _ (by have := b77 q6; unfold u1; omega)
  re := c41 (z9 a5 u) a5 (u1 u a5) (jK a5 u)
    (fun a h => by have := b77 h; unfold u1; omega)
lemma iY (u a5:W) (x) (d:x∈a5):(k6 u a5).count x=u.count x:=by
 let c:=(dV u a5).count_eq (k6 u a5) (fun _ h=>h) x d
 rw [eT] at c
 exact c.s
end F9
end
section
namespace D3
open A2 A7 A6.e6
lemma bI (k d u:W) (v:∀a∈d,a∈k):a0 d (a0 k u)=a0 d u:=by induction u<;>grind [a0]
lemma w5 (d u:W) (a) (mem:a∈d):(a0 d u).count a=u.count a:=
 List.count_filter (by simpa using mem)
lemma l2 {r u} (d:W) (b9:A1.g7 r u):A1.g7 r (a0 d u):=by
 intro a
 by_cases mem:a∈d
 · simpa [w5 d u _ mem] using b9 a
 · let h:a∉a0 d u:=by simp [a0,mem]
   simp [U7.mpr h]
lemma cP {r d a1 u} (h k) (o:∀e∈k,e.1∈h) (m:a4 r d a1 u (.o8 k)):a4 r d a1 (a0 h u) (.o8 k):=
 ⟨m.1,fJ h u k o m.2⟩
lemma iK {r h a1 u} (d:W) (n:h7) (b:Z) (v:n.a2∈d) (o:n.a7∈d) (k:a4 r h a1 u (o5 n b)):a4 r h a1 (a0 d u) (o5 n b):=by
 let ⟨w,m,b5,mk,eq⟩:=k
 refine⟨w,m,b5,mk,(bI d [n.a2,n.a7] u ?_).trans eq⟩
 simpa using And.intro v o
lemma lS {r h a1 u} (d:W) (a b:ℕ) (b5:r0) (v:a∈d) (w:b∈d) (k:a4 r h a1 u (.l4 a b b5)):a4 r h a1 (a0 d u) (.l4 a b b5):=by
 let ⟨o,m,x,c5,eq⟩:=k
 exact⟨o,m,x,c5,(bI d [a,b] u (by simpa using And.intro v w)).trans eq⟩
lemma a8c {r h a1 u} (d a b c) (o:a∈d) (v:b∈d) (k:a4 r h a1 u (r9 r a b c)):a4 r h a1 (a0 d u) (r9 r a b c):=by
 cases c with
 | l4 b5 m=>
   cases m with
   | false=>exact lS d a b b5 o v k
   | true=>exact lS d b a b5 v o k
 | y7 t9 m=>
   let ⟨x,z,y,j6,o8,w⟩:=k
   refine⟨x,(w5 d u a o).trans z,(w5 d u b v).trans y,?_,?_,w⟩
   · rcases j6 with ⟨f,_⟩|⟨f,_⟩
     · exact .inl ⟨cP d _ (by simpa using And.intro o v) f,True.intro⟩
     · exact .inr ⟨cP d _ (by simpa using And.intro v o) f,True.intro⟩
   · cases m<;>apply cP d _ _ o8<;>simp [o,v]
lemma a3a {r k a1 u} (d a p) (z:a∈d) (o:∀m∈p,m.1∈d) (w:aj r k a1 u a p):aj r k a1 (a0 d u) a p:=by
 induction p generalizing a with
 | nil=>trivial
 | cons y y2 x=>
   let ⟨b,c⟩:=y
   let v:=o (b,c) (by simp)
   exact⟨a8c d a b c z v w.1,x b v (fun s h=>o s (by simp [h])) w.2⟩
lemma wJ (d:W) (a:ℕ) (p:J bG) (v:a∈d) (o:∀m∈p,m.1∈d):f9 a p∈d:=by
 induction p generalizing a with
 | nil=>exact v
 | cons k p u=>exact u k.1 (o k (by simp)) (fun s h=>o s (by simp [h]))
lemma a3m {u} (d t i b) (m:t∈d) (o:b∈d) (k:f2 u t i b):f2 (a0 d u) t i b:=by
 let ⟨j,h⟩:=k
 exact⟨j,fJ d u _ (by simp [o,m]) h⟩
lemma wu {r k a1 u} (b9:A1.g7 r u) (n:h7) (c5 d2:Z) (t i h:ℕ) (a8:a4 r k (m8 n) u (o5 n c5)) (jw:eI r k a1 u (if d2 then n.a7 else n.a2) t 6) (r1:j2 i) (gh:f2 u t i h) (l9:u.count h < r):∃(d:W) (s:d4),d.length≤9∧n.a2∈d∧n.a7∈d∧h∈d∧s.z8=.l9 h∧s.a8=n∧s.c5=c5∧A1.g7 r (a0 d u)∧a4 r k (m8 n) (a0 d u) (s.g1 r):=by
 let a:=if d2 then n.a7 else n.a2
 let ⟨p,w,ε,y⟩:=jw
 let d:=n.a2::n.a7::h::p.map Prod.fst
 let x:n.a2∈d:=by simp [d]
 let v:n.a7∈d:=by simp [d]
 let z:h∈d:=by simp [d]
 let c6:a∈d:=by cases d2<;>simp [a,x,v]
 let o:∀m∈p,m.1∈d:=fun m ζ=>by simp [d,W4 ζ]
 let s:d4:=⟨n,c5,d2,p,i,.l9 h⟩
 refine⟨d,s,by simp [d]<;>omega,x,v,z,rfl,rfl,rfl,
   l2 d b9,iK d n c5 x v a8,y,?_,True.intro⟩
 apply (jJ ..).mpr
 refine⟨hA _ _ (a3a d a p c6 o w),?_⟩
 change (j2 i∧f2 (a0 d u) (f9 a p) i h)∧(a0 d u).count h < r
 rw [show f9 a p=t from ε,w5 d u h z]
 exact⟨⟨r1,a3m d t i h (ε▸wJ d a p c6 o) z gh⟩,l9⟩
end D3
end
section
namespace A8
abbrev Sub:=ℕ→W
def bG (G:W→W→Prop) (A B:W):Prop:=
 ∃(u v p q:W) (h:Sub),(G u v∨G v u)∧u≠[]∧v≠[]∧
  (∀x,h x≠[])∧A=p++u.flatMap h++q∧B=p++v.flatMap h++q
abbrev m3 (G:W→W→Prop):=A0.m5 (bG G)
lemma b36 {G:W→W→Prop} {A B} (d:A≠B) (two:∀w,m3 G A w→w=A∨w=B) (k3:m3 G A B):bG G A B:=by
 suffices go:∀w,m3 G A w→w=A∨bG G A B by
   exact (go B k3).resolve_left d.symm
 intro w x9
 induction x9 with
 | refl=>exact Or.inl rfl
 | @aF v w prev step ih=>
   rcases ih with h | done
   · rcases two w (.aF prev step) with f | f
     · exact Or.inl f
     · exact Or.inr (h▸f▸step)
   · exact Or.inr done
def v6 (a b:ℕ) (w:W):W:=w.filter (fun x=>decide (x=a∨x=b))
lemma vi (a b p q):v6 a b (p++q)=v6 a b p++v6 a b q:=Y5 p q
lemma a0r (f a) (w:W):(w.erase a).filter f=(w.filter f).erase a:=by grind
lemma uX {a v} (mem:a∈v):∃L R:W,v=L++a::R∧a∉L:=by
 induction v with
 | nil=>simp at mem
 | cons z h d=>
   by_cases e:z=a
   · subst z;exact⟨[],h,rfl,by simp⟩
   · grind
lemma b4c {a z L} (n:a∉L) (m:z∈L):∃t,v6 a z L=z::t:=by induction L<;>grind [v6]
lemma a3w (g:Sub) (a:ℕ) (L:W) (d:∀z∈L,g a++g z=g z++g a):g a++L.flatMap g=L.flatMap g++g a:=by induction L<;>grind [U0,T7]
lemma a3f {u v : W} (g : Sub) (cT : ∀ x, u.count x = v.count x)
    (dx : ∀ i j, g i ++ g j ≠ g j ++ g i → v6 i j u = v6 i j v) :
    u.flatMap g = v.flatMap g := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b t => simpa using cT b
  | cons a u ζ =>
    let m : a ∈ v := U5.mp (by rw [← cT]; simp)
    obtain ⟨L,R,rfl,n⟩ := uX m
    have d (z) (mz : z ∈ L) : g a ++ g z = g z ++ g a := by
      apply T6
      intro h
      let pair := dx a z h
      let ⟨t,eq⟩ := b4c n mz
      rw [vi,eq] at pair
      let y : a = z := by simpa [v6] using Φ List.head? pair
      exact n (y ▸ mz)
    let ε : (L ++ a :: R).erase a = L ++ R := by
      rw [List.erase_append_right _ n, List.erase_cons_head]
    have o (x) : u.count x = (L ++ R).count x := by
      let k := cT x
      simp [T5] at k ⊢
      omega
    have y2 (i j) (h : g i ++ g j ≠ g j ++ g i) : v6 i j u = v6 i j (L ++ R) := by grind [a0r, List.erase_cons_head, v6]
    let sub := ζ o y2
    simp at sub ⊢
    calc
      _ = g a ++ (L.flatMap g ++ R.flatMap g) := by rw [sub]
      _ = _ := by rw [← T7, a3w g a L d, T7]
structure lH (r:ℕ) (u v:W):Prop where
 tT:∀x,min (u.count x) (r+1)=min (v.count x) (r+1)
 cQ:A0.g7 r u→A0.g7 r v→
   ∀i j,v6 i j u≠v6 i j v→u.count i=r∧u.count j=r
lemma c34 {r:ℕ} {p q u:W} {h:Sub} (d:∀x,h x≠[]) (b9:A0.g7 r (p++u.flatMap h++q)):A0.g7 r u:=by
 intro x
 obtain⟨a,k⟩:∃a,a∈h x:=by
   cases e:h x with
   | nil=>exact False.elim (d x e)
   | cons a t=>exact⟨a,U3⟩
 let mul:=A17 (u.count x) (U5.mpr k)
 let m:=eV h u x a
 let bound:=b9 a
 simp at bound
 simp at mul
 omega
lemma b1l (h x a b) (pos:0 < A5.d8 a b (h x)) (u:W):u.count x≤A5.d8 a b (u.flatMap h):=by induction u<;>grind [A5.d8,U0,A5.r6]
lemma hV {r} {p q u:W} {h} (m:∀x,h x≠[]) (b9:A0.g7 r (p++u.flatMap h++q)) (bF:A7.d0 r (p++u.flatMap h++q)) {x} (uq:u.count x=r):∃a,h x=[a]:=by
 cases e:h x with
 | nil=>exact False.elim (m x e)
 | cons a t=>
   cases t with
   | nil=>exact⟨a,rfl⟩
   | cons b tail=>
     let r7:0 < A5.d8 a b (h x):=by
       rw [e];simp [A5.d8,A5.gI]
     let o:=b1l h x a b r7 u
     let U:=p++u.flatMap h++q
     let k:r≤A5.d8 a b U:=by
       dsimp [U];rw [A5.r6,A5.r6];omega
     let d:=A5.ce a b (b+1) (by omega) U
     rw [n2] at d
     let v:U.count a≤r:=b9 a
     exact False.elim (bF a b (by change A5.d8 a b U=r;omega))
lemma a6a (a b) (u:W) (h):v6 a b (u.flatMap h)=u.flatMap (fun x=>v6 a b (h x)):=by
 induction u with
 | nil=>rfl
 | cons x u d=>simp [vi,d]
lemma oP (a b c d) (o:c≠a) (h:d≠a):v6 a b [c]++v6 a b [d]=v6 a b [d]++v6 a b [c]:=by grind [v6]
lemma b1i {r:ℕ} (ζ:0 < r) {p q u v:W} {h:Sub} (y:∀x,h x≠[]) (b9:A0.g7 r (p++u.flatMap h++q)) (bF:A7.d0 r (p++u.flatMap h++q)) (m:lH r u v) (a b:ℕ) (o0:v6 a b (p++u.flatMap h++q)≠v6 a b (p++v.flatMap h++q)):∃x∈u,h x=[a]:=by
 let w:=c34 y b9
 have cT (x):u.count x=v.count x:=by
   let eq:=m.tT x
   let bound:=w x
   omega
 let ι:A0.g7 r v:=fun x=>cT x▸w x
 let g:Sub:=fun x=>v6 a b (h x)
 apply T6
 intro k
 apply o0
 simp [vi,a6a]
 have pair (i j) (bad:g i++g j≠g j++g i):v6 i j u=v6 i j v:=by
   apply T6
   intro o
   let ⟨θ,η⟩:=m.cQ w ι i j o
   let ⟨c,z⟩:=hV y b9 bF θ
   let ⟨d,ε⟩:=hV y b9 bF η
   let ξ:c≠a:=fun e=>k ⟨i,(U5.mp (θ▸ζ)),z.trans (e▸rfl)⟩
   let ν:d≠a:=fun e=>k ⟨j,(U5.mp (η▸ζ)),ε.trans (e▸rfl)⟩
   apply bad
   simpa [g,z,ε] using oP a b c d ξ ν
 rw [show u.flatMap (fun x=>v6 a b (h x))=v.flatMap (fun x=>v6 a b (h x)) from a3f g cT pair]
lemma kp {D C:W} (h:D.Nodup) (sub:∀a∈D,a∈C):D.length≤C.length:=by
 induction D generalizing C with
 | nil=>simp
 | cons a t m=>
   let ⟨d,tail⟩:=W1.mp h
   have u:=m tail (C:=C.erase a) (fun x k=>(List.mem_erase_of_ne (a:=x) (b:=a) (fun e=>d (e▸k))).mpr (sub x (U6 _ k)))
   have o:=List.length_erase_of_mem (sub a U3)
   have pos:0 < C.length:=by cases C<;>simp_all
   simp
   omega
lemma a9p {r} (y:0 < r) {p q u v D C:W} {h} (w:∀x,h x≠[]) (b9:A0.g7 r (p++u.flatMap h++q)) (bF:A7.d0 r (p++u.flatMap h++q)) (o:lH r u v) (k:D.Nodup) (fI:∀x∈u,x∈C) (d:∀a∈D,∃b,v6 a b (p++u.flatMap h++q)≠v6 a b (p++v.flatMap h++q)):D.length≤C.length:=by
 have sub (a) (ma:a∈D):a∈C.map (fun x=>(h x).headD 0):=by
   let ⟨b,m⟩:=d a ma
   let ⟨x,z,e⟩:=b1i y w b9 bF o a b m
   exact U2.mpr ⟨x,fI x z,by simp [e]⟩
 simpa using kp k sub
def a5:W→W
 | []=>[]
 | x::w=>if x∈w then a5 w else x::a5 w
@[simp] theorem mem_names (a:ℕ) (w:W):a∈a5 w↔a∈w:=by
 induction w with
 | nil=>simp [a5]
 | cons x w ih=>
   by_cases e:x∈w
   · simp only [a5,if_pos e,ih,U4]
     exact⟨Or.inr,fun h=>h.elim (fun eq=>eq▸e) id⟩
   · simp [a5,e,ih]
lemma ar (w):(a5 w).Nodup:=by
 induction w with
 | nil=>simp [a5]
 | cons x w d=>by_cases e:x∈w<;>simp [a5,e,d]
def jT (u v:W):=(a5 (u++v)).length
lemma b0b (u v):jT u v=jT v u:=by
 apply Nat.le_antisymm
 · apply kp (ar _)
   simp [Or.comm]
 · apply kp (ar _)
   simp [Or.comm]
structure q3 (A:Type) where
 op:A→A→A
 kJ:A
 fH:∀x y z,op (op x y) z=op x (op y z)
 wE:∀x,op kJ x=x
 wD:∀x,op x kJ=x
namespace q3
variable {A : Type} (M : q3 A)
def eval (f:ℕ→A):W→A
 | []=>M.kJ
 | x::xs=>M.op (f x) (eval f xs)
def c4 (u v:W):=∀f,M.eval f u=M.eval f v
lemma a3g (f u v):M.eval f (u++v)=M.op (M.eval f u) (M.eval f v):=by induction u<;>grind [eval,M.wE,M.fH]
lemma iO (f h) (w:W):M.eval f (w.flatMap h)=M.eval (fun x=>M.eval f (h x)) w:=by induction w<;>grind [eval,a3g]
lemma a72 {G:W→W→Prop} (b3:∀u v,G u v→M.c4 u v) {U V} (s:bG G U V):M.c4 U V:=by
 obtain⟨u,v,p,q,h,yg,_,_,_,rfl,rfl⟩:=s
 intro f
 simp [M.a3g,M.iO]
 rcases yg with g | g
 · rw [b3 u v g]
 · rw [b3 v u g]
lemma xf {G:W→W→Prop} (b3:∀u v,G u v→M.c4 u v) {U V} (x9:m3 G U V):M.c4 U V:=by
 induction x9 with
 | refl=>intro _;rfl
 | aF _ d h=>exact fun f=>(h f).trans (M.a72 b3 d f)
end q3
structure jQ {A:Type} (M:q3 A) (r:ℕ) (U V D:W):Prop where
 y6:U≠[]∧V≠[]
 bf:U≠V
 t0:M.c4 U V
 two:∀w,M.c4 U w→w=U∨w=V
 b9:A0.g7 r U
 bF:A7.d0 r U
 e0:D.Nodup
 nk:∀a∈D,∃b,v6 a b U≠v6 a b V
lemma c1c {A:Type} {M:q3 A} {r} (μ:0 < r) {U V D:W} (o:jQ M r U V D) (w:∀u v,M.c4 u v→lH r u v) {G:W→W→Prop} (b3:∀u v,G u v→M.c4 u v) {T} (s:bG G U T) (z:U≠T):∃u v,G u v∧D.length≤jT u v:=by
 have ζ:=(o.two T (M.a72 b3 s)).resolve_left z.symm
 subst T
 let ⟨u,v,p,q,h,d,_,_,κ,y,η⟩:=s
 have fI (x) (m:x∈u):x∈a5 (u++v):=by simp [m]
 let bound:=by
   apply a9p μ κ (y▸o.b9) (y▸o.bF) (w _ _ (d.elim (b3 u v) (fun θ f=>(b3 v u θ f).symm)))
     o.e0 fI
   simpa [←y,←η] using o.nk
 rcases d with eH | k
 · exact⟨u,v,eH,bound⟩
 · exact⟨v,u,k,b0b u v▸bound⟩
lemma a41 {A:Type} {M:q3 A} {r} (k:0 < r) {U V D:W} (h:jQ M r U V D) (d:∀u v,M.c4 u v→lH r u v) {G:W→W→Prop} (b3:∀u v,G u v→M.c4 u v) (k3:m3 G U V):∃u v,G u v∧D.length≤jT u v:=
 c1c k h d b3 (b36 h.bf (fun w x9=>h.two w (M.xf b3 x9)) k3) h.bf
lemma mC {A : Type} (M : q3 A) (r) (θ : 0 < r)
    (y : ∀ u v, M.c4 u v → lH r u v)
    (o : ∀ k : ℕ, ∃ U V D, jQ M r U V D ∧ k < D.length)
    (G : J (W × W)) (b3 : ∀ u v, (u,v) ∈ G → M.c4 u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ M.c4 U V ∧ ¬ m3 (fun u v => (u,v) ∈ G) U V := by
  let h := G.map (fun t => jT t.1 t.2)
  let ⟨U,V,D,w,ζ⟩ := o h.sum
  refine ⟨U,V,w.y6.1,w.y6.2,w.t0,?_⟩
  intro d
  let ⟨u,v,mem,bound⟩ := a41 θ w y b3 d
  let x : jT u v ∈ h := U2.mpr ⟨(u,v),mem,rfl⟩
  have ε (s : J ℕ) (n) (m : n ∈ s) : n ≤ s.sum := by
    induction s with
    | nil => simp at m
    | cons z t η =>
      simp [List.sum_cons]
      rcases U4.mp m with e | m
      · omega
      · have := η m; omega
  have := ε h (jT u v) x
  omega
end A8
end
section
namespace L1
open A1 F6 B9 E0
open F0 (b3h a1n ga a1w b0r)
variable {A B : Type} [A41 A] [A41 B]
lemma pS {p:Prop} (a b):@decide p a=@decide p b:=by
 rw [Subsingleton.elim a b]
lemma zO {l:A→J B} {h:A→B→Prop} [d:∀a,DecidablePred (h a)] (m:O l) (k:Primrec₂ fun a b=>decide (h a b)):PrimrecPred fun a=>∀b∈l a,h a b:=by
 apply Primrec.primrecPred
 apply (rB m k).q
 intro a
 apply Y7.mpr
 simp
lemma ve {r:A→ℕ} {w:A→W} (h:O r) (d:O w):O fun a=>b3h (r a) (w a):=by
 apply rB d
 exact (Primrec.nat_le.c (b7b Θ (d.c Δ)) (h.c Δ)).d.to₂
lemma c3u {r:A→ℕ} {k2:A→J r0} {s7:A→a6m} {f:A→d7 ℕ} (o:O r) (z:O k2) (u:O s7) (m:O f):O fun a=>a1w (r a) (k2 a) (fun x y=>decide ((x,y)∈s7 a)) (f a):=by
 unfold a1w
 apply PrimrecPred.decide
 let Fp:=E0.p.c m
 let Fq:=E0.q.c m
 let Ft:=E0.b5.c m
 let Fm:=E0.b1.c m
 let k:PrimrecPred (fun a=>∀x∈(f a).p,x∉(f a).q):=by
   apply zO Fp
   exact (Y1 (uy Θ (Fq.c Δ)).primrecPred).d.to₂
 let d:PrimrecPred (fun a=>∀x∈(f a).p,∀y∈(f a).q,
     decide ((x,y)∈s7 a)=false∧decide ((y,x)∈s7 a)=false):=by
   apply zO Fp
   apply V0
   apply PrimrecPred.decide
   apply zO (Fq.c Δ)
   apply V0
   let iL:O (fun s:(A×ℕ)×ℕ=>s7 s.1.1):=(u.c Δ).c Δ
   let w:O (fun s:(A×ℕ)×ℕ=>decide ((s.1.2,s.2)∈s7 s.1.1)):=
     (uy (W8 A47 Θ) iL).q (fun _=>pS _ _)
   let v:O (fun s:(A×ℕ)×ℕ=>decide ((s.2,s.1.2)∈s7 s.1.1)):=
     (uy (W8 Θ A47) iL).q (fun _=>pS _ _)
   exact (V3 (Ψ w A42) (Ψ v A42)).d
 let hQ:PrimrecPred (fun a=>∀x∈(f a).p++(f a).q,((f a).r8 false).count x=r a):=by
   apply zO (S4 Fp Fq)
   exact (Ψ (b7b Θ ((E0.r8.c m A42).c Δ)) (o.c Δ)).d.to₂
 apply V3 (Ψ o (S5 (.const 16) (S6 Ft)))
 let h:O (fun a=>decide ((f a).b5∈k2 a)):=(uy Ft z).q (fun _=>pS _ _)
 apply V3 h.primrecPred
 apply V3 (Ψ (V5 Fm (Θ.comp₂ Primrec₂.right)) (iE.c Ft))
 apply V3 (nodup Fp).primrecPred
 apply V3 (nodup Fq).primrecPred
 apply V3 k
 apply V3 d
 exact hQ
lemma b88 {w:A→W} (d:O w):O fun a=>ga (w a):=by
 apply V8 (kq.c d)
 apply V0
 exact S3 (W8 Θ A42)
  (hV (W8 Θ A39))
def i3 {X Y:Type} (d:J X) (h:J Y):J (X×Y):=
 d.flatMap fun x=>h.map fun y=>(x,y)
lemma mB {X Y Z:Type} (d:J X) (h:J Y) (f:X×Y→Z):(i3 d h).map f=d.flatMap fun x=>h.map fun y=>f (x,y):=by
 simp [i3,A12,W3]
lemma gR {X Y:Type} [A41 X] [A41 Y] {d:A→J X} {h:A→J Y} (k:O d) (m:O h):O fun a=>i3 (d a) (h a):=by
 apply V8 k
 apply V0
 apply V5 (m.c Δ)
 exact (W8 A47 Θ).to₂
abbrev c5n:=ℕ×W×W×ℕ×a5l×W×W×W
def a24 (t:r0) (b:c5n):b04:=
 (b.1,b.2.1,b.2.2.1,b.2.2.2.1,t,b.2.2.2.2)
lemma b76:Primrec₂ a24:=by
 apply V0
 let h:O (fun s:r0×c5n=>s.2.2):=Ξ Θ
 let d:=Ξ h
 let k:=Ξ d
 exact W8 A46 (W8 (Ω h) (W8 (Ω d) (W8 (Ω k) (W8 Δ (Ξ k)))))
lemma c0w {k2:A→J r0} {w:A→W} (u:O k2) (m:O w):O fun a=>a1n (k2 a) (w a):=by
 apply V8 u
 apply V0
 let U:(A×r0)→W:=fun s=>w s.1
 let S:(A×r0)→J W:=fun s=>F6.m2 (U s)
 let E:(A×r0)→J a5l:=fun s=>
   A9.g2 (ga (U s)) (r2 s.2).length
 let k:O U:=m.c Δ
 let h:=kq.c k
 let o:=g2.c (b88 k) (S6 (iE.c Θ))
 let d:=gR k (gR h (gR h (gR k
   (gR o (gR h (gR h h))))))
 let attach:Primrec₂ (fun (s:A×r0) (b:c5n)=>zR.symm (a24 s.2 b)):=
   tX.comp₂ (b76.comp₂ (Θ.comp₂ Primrec₂.left) Primrec₂.right)
 apply (V5 d attach).q
 intro s
 simp [mB,a24,zR]
 rfl
lemma b3v {r:A→ℕ} {k2:A→J r0} {s7:A→a6m} {u v:A→W} (h:O r) (k:O k2) (m:O s7) (d:O u) (o:O v):O fun a=>b0r (r a) (k2 a) (fun x y=>decide ((x,y)∈s7 a)) (u a) (v a):=by
 apply S2 (S2 (Primrec.nat_le.c h (S6 d)).d (ve h d))
 apply oH (c0w k d)
 apply V0
 apply S2 (c3u (h.c Δ) (k.c Δ) (m.c Δ) Θ)
 apply oH (T8 [false,true])
 apply V0
 apply oH (kq.c ((d.c Δ).c Δ))
 apply V0
 apply oH (kq.c (((d.c Δ).c Δ).c Δ))
 apply V0
 let C:=((((A×d7 ℕ)×Z)×W)×W)
 let f:O (fun x:C=>x.1.1.1.2):=((A47.c Δ).c Δ)
 let b:O (fun x:C=>x.1.1.2):=(A47.c Δ)
 let l:O (fun x:C=>x.1.2):=A47
 let t:O (fun x:C=>x.2):=Θ
 apply PrimrecPred.decide
 exact V3
   (Ψ ((((d.c Δ).c Δ).c Δ).c Δ) (S4 (S4 l (E0.r8.c f b)) t))
   (Ψ ((((o.c Δ).c Δ).c Δ).c Δ) (S4 (S4 l (E0.r8.c f (T2 b))) t))
end L1
end
section
namespace B5
open D2 C8 B0
structure a6 (g q:ℕ) where
 c7:F g
 blank:F g
 bS:blank≠c7
 c6:F q
 l5:F q→F g→Option (wZ (F g) (F q))
 ox:∀z a ins,l5 z a=some ins→(ins.bH=c7↔a=c7)
 dw:∀z ins,l5 z c7=some ins→ins.aI≠.left
def iL (z:F q):F (q+2):=⟨z.val,by have:=z.isLt;omega⟩
def dC (q:ℕ):F (q+2):=⟨q,by omega⟩
def gY (q:ℕ):F (q+2):=⟨q+1,by omega⟩
def n8 (d:wZ (F g) (F q)):wZ (F g) (F (q+2)):=
 ⟨iL d.state,d.bH,d.aI⟩
def trans (M:a6 g q) (z:F (q+2)) (a:F g):wZ (F g) (F (q+2)):=
 if h:z.val < q then
   match M.l5 ⟨z.val,h⟩ a with
   | none=>⟨dC q,a,.stay⟩
   | some i=>n8 i
 else if z.val=q then
   if a=M.c7 then ⟨gY q,a,.stay⟩ else ⟨dC q,a,.left⟩
 else ⟨gY q,a,.stay⟩
lemma b56 (M:a6 g q) (z:F q) (a:F g):trans M (iL z) a=
 match M.l5 z a with
 | none=>⟨dC q,a,.stay⟩
 | some i=>n8 i:=by simp [trans,iL,z.isLt]
lemma xY (M:a6 g q) (a:F g):trans M (dC q) a=if a=M.c7 then ⟨gY q,a,.stay⟩ else ⟨dC q,a,.left⟩:=by
 simp [trans,dC]
def g6 (M : a6 g q) : TM g (q+2) where
  c7 := M.c7
  blank := M.blank
  bS := M.bS
  c6 := iL M.c6
  accept := gY q
  e0 := by intro e; have v := Φ Fin.val e; change M.c6.val = q+1 at v; have := M.c6.isLt; omega
  l5 := trans M
  ox := by
    intro z a
    unfold trans
    split
    next bound =>
      cases e : M.l5 ⟨z.val,bound⟩ a with
      | none => rfl
      | some i => exact M.ox _ _ _ e
    next =>
      split
      · split <;> rfl
      · rfl
  dw := by
    intro z
    unfold trans
    split
    next bound =>
      cases e : M.l5 ⟨z.val,bound⟩ M.c7 with
      | none => simp
      | some i => exact M.dw _ _ e
    next =>
      split <;> simp
  jj := by simp [trans,gY,show ¬q+1 < q by omega]
def config₀ (M:a6 g q):r4 g q:=
 ⟨fun x=>if x=0 then M.c7 else M.blank,0,M.c6⟩
def f7 (M:a6 g q) (c:r4 g q):=M.l5 c.state (c.tape c.pos)
def jZ (M:a6 g q) (c:r4 g q):r4 g q:=
 match f7 M c with
 | none=>c
 | some d=>⟨y3 c.tape c.pos d.bH,jS d.aI c.pos,d.state⟩
def f5 (M : a6 g q) : ℕ → r4 g q
  | 0 => config₀ M
  | t+1 => jZ M (f5 M t)
def eo (M : a6 g q) (t : ℕ) := f7 M (f5 M t) = none
def a3u (c:r4 g q):r4 g (q+2):=⟨c.tape,c.pos,iL c.state⟩
lemma b0h (M : a6 g q) (t : ℕ) (d : ∀ j,j < t → ¬eo M j) :
    run (g6 M) t = a3u (f5 M t) := by
  induction t with
  | zero => rfl
  | succ t m =>
    let h := d t (by omega)
    change step (g6 M) (run (g6 M) t) = a3u (jZ M (f5 M t))
    rw [m (fun j o=>d j (by omega))]
    cases eq : f7 M (f5 M t) with
    | none => exact (h eq).elim
    | some k =>
      let uL : trans M (iL (f5 M t).state) ((f5 M t).tape (f5 M t).pos) = n8 k := by
        rw [b56]; change (match f7 M (f5 M t) with | none => _ | some i => n8 i) = _
        rw [eq]
      simp [step,g6,a3u,uL,jZ,eq,n8]
lemma a1b (M : a6 g q) (p) :
    ∀ t, (run (g6 M) t).pos = p → (run (g6 M) t).state = dC q →
      ∃ s,sI (g6 M) s := by
  induction p with
  | zero =>
    intro t pos state
    let c7 := (gQ (g6 M) t 0).mpr rfl
    change (run (g6 M) t).tape 0 = M.c7 at c7
    refine ⟨t+1,?_⟩
    change jS (trans M _ _).aI _ = 0 ∧ (trans M _ _).state = gY q
    rw [state,pos,c7,xY]
    simp [jS]
  | succ p h =>
    intro t pos state
    let d : (run (g6 M) t).tape (p+1)≠M.c7 := by
      intro e; have z := (gQ (g6 M) t (p+1)).mp e; omega
    apply h (t+1)
    · change jS (trans M _ _).aI _ = p
      rw [state,pos,xY,if_neg d]; simp [jS]
    · change (trans M _ _).state = dC q
      rw [state,pos,xY,if_neg d]
lemma b79 (M:a6 g q) (t:ℕ) (h:eo M t):∃j,eo M j∧(∀i,i < j→¬eo M i):=by
 induction t using Nat.strongRecOn with
 | ind t o=>
   by_cases j6:∃i,i < t∧eo M i
   · let ⟨i,d,k⟩:=j6;exact o i d k
   · exact⟨t,h,fun i d m=>j6 ⟨i,d,m⟩⟩
lemma yU (M : a6 g q) :
    (∃ t,eo M t) ↔ ∃ s,sI (g6 M) s := by
  constructor
  · rintro ⟨t,m⟩
    let ⟨j,o,k⟩ := b79 M t m
    let d := b0h M j k
    let uL : trans M (iL (f5 M j).state) ((f5 M j).tape (f5 M j).pos) =
        ⟨dC q,(f5 M j).tape (f5 M j).pos,.stay⟩ := by
      rw [b56]; unfold eo f7 at o; rw [o]
    apply a1b M (f5 M j).pos (j+1)
    · change (step (g6 M) (run (g6 M) j)).pos = _
      rw [d]; simp [g6,step,a3u,uL,jS]
    · change (step (g6 M) (run (g6 M) j)).state = _
      rw [d]; simp [g6,step,a3u,uL]
  · rintro ⟨s,_,accept⟩
    apply T6
    intro none
    rw [(b0h M s (fun j _ h=>none ⟨j,h⟩))] at accept
    let fU := Φ Fin.val accept
    change (f5 M s).state.val = q+1 at fU
    have := (f5 M s).state.isLt; omega
end B5
end
section
namespace L3
open A1 F9 C5
lemma b4u (a x d tail):aT a (d++.p1 x::tail)=aT a d++.p1 x::tail:=by
 cases d with
 | nil=>rfl
 | cons p d=>cases p<;>rfl
lemma xC (a5 u v x) (h:x∈a5):z9 a5 (u++x::v)=z9 a5 u++.p1 x::z9 a5 v:=by induction u<;>grind [z9,b4u]
lemma b54 (n) (p q:J eP):s9 n (p++q)=s9 n p++s9 (n+p.length) q:=by
 induction p generalizing n with
 | nil=>simp [s9]
 | cons e p d=>cases e<;>simp [s9,d,X5,Z3]
def jR (a5:W) (n:ℕ) (w:W):=s9 n (z9 a5 w)
def xU (a5 w:W):=(z9 a5 w).length
lemma pI {a5 x} (d:x∈a5) (n u v):jR a5 n (u++x::v)=jR a5 n u++x::jR a5 (n+xU a5 u+1) v:=by
 simp [jR,xU,xC _ _ _ _ d,b54,s9]
lemma oe {a5 x} (d:x∈a5) (n v):jR a5 n (x::v)=x::jR a5 (n+1) v:=by simp [jR,z9,d,s9]
def js (x y:ℕ) (b:Z):=if b then y else x
def gX (x y:ℕ) (d:J (W×Z)):W:=
 d.flatMap fun e=>e.1++[js x y e.2]
def fQ (a5:W) (n:ℕ):J (W×Z)→J (W×Z)
 | []=>[]
 | (u,b)::es=>(jR a5 n u,b)::fQ a5 (n+xU a5 u+1) es
def jq (a5:W) (n:ℕ):J (W×Z)→ℕ
 | []=>n
 | (u,_)::es=>jq a5 (n+xU a5 u+1) es
lemma b7t {a5 x y} (k:x∈a5) (o:y∈a5) (n d tail):jR a5 n (gX x y d++tail)=gX x y (fQ a5 n d)++jR a5 (jq a5 n d) tail:=by
 induction d generalizing n with
 | nil=>simp [gX,fQ,jq]
 | cons e d h=>
   let ⟨oW,b⟩:=e
   let m:js x y b∈a5:=by cases b<;>simp [js,k,o]
   change jR a5 n (((oW++[js x y b])++gX x y d)++tail)=
     (((jR a5 n oW++[js x y b])++gX x y (fQ a5 _ d))++jR a5 (jq a5 _ d) tail)
   simp [pI m,h]
lemma c3n (a5 n) (d:J (W×Z)):(fQ a5 n d).map Prod.snd=d.map Prod.snd:=by
 induction d generalizing n with
 | nil=>rfl
 | cons e d h=>cases e;simp [fQ,h]
lemma a9g (f:d7 ℕ) {x y} (d:f.p=[x]) (h:f.q=[y]):f.fD=gX x y f.b1:=by grind [js,d7.fD,gX]
def vA (f:d7 ℕ) (l:W) (x y:ℕ):=
 l++[x,x,y,x,y,y]++gX x y f.b1++f.j9
def yp (f:d7 ℕ) (k:W) (x y:ℕ):=
 f.o3++x::(f.p8++y::k)
lemma kA (f:d7 ℕ) (l k) {x y} (d:f.p=[x]) (h:f.q=[y]) (b):d2 f l k b=vA f l x y++js x y b::js x y (!b)::yp f k x y:=by
 cases b<;>simp [d2,d7.r8,d7.j6,d7.pair,vA,yp,d,h,a9g f d h,js]
lemma b8h (a b:W):(a++b).sum=a.sum+b.sum:=by grind
lemma b0o (f:d7 ℕ) (l k a5) {x y} (d:f.p=[x]) (h:f.q=[y]) (b):u1 (d2 f l k b) a5=u1 (d2 f l k false) a5:=by
 cases b<;>simp [kA f l k d h,u1,js,X5,Z3,Y4]
def c63 (f:d7 ℕ) (a5:W) (x y head:ℕ):d7 ℕ:=
 let n:=jq a5 head f.b1
 let p:=n+xU a5 f.j9+2
 {kU:=x,tY:=[],uT:=[],qR:=y,b5:=f.b5,
   b1:=fQ a5 head f.b1,j9:=jR a5 n f.j9,
   o3:=jR a5 p f.o3,
   p8:=jR a5 (p+xU a5 f.o3+1) f.p8}
lemma c1h (f:d7 ℕ) (l k a5:W) {x y:ℕ} (d:x∈a5) (h:y∈a5) (u:f.p=[x]) (m:f.q=[y]) (c6:ℕ):
   let head:=c6+xU a5 l+6
   let n:=jq a5 head f.b1
   let p:=n+xU a5 f.j9+2
   let q:=p+xU a5 f.o3+1
   let g:=c63 f a5 x y head
   ∀b,jR a5 c6 (d2 f l k b)=
     d2 g (jR a5 c6 l) (jR a5 (q+xU a5 f.p8+1) k) b:=by
 dsimp only
 intro b
 let head:=c6+xU a5 l+6
 let g:=c63 f a5 x y head
 let o:g.p=[x]:=rfl
 let v:g.q=[y]:=rfl
 change _=d2 g _ _ b
 cases b<;>
   simp [kA f l k u m,kA g _ _ o v,vA,yp,js,Bool.not_true]<;>
   rw [pI d,oe d,oe h,oe d,oe h,oe h,b7t d h]<;>
   first
   | rw [pI d,oe h,pI d,pI h]
   | rw [pI h,oe d,pI d,pI h]
 all_goals rfl
lemma b2f (aE p q) (n7:∀n,bW n p=bW n q) (n):bW n (aE++p)=bW n (aE++q):=by
 induction aE generalizing n with
 | nil=>exact n7 n
 | cons c h d=>
   cases c with
   | p1 a=>exact d (n+1)
   | oW w=>funext a;simp [bW,congrFun (d (n+1)) a]
lemma vk (f:d7 ℕ) (l k a5) {x y} (o:x∈a5) (m:y∈a5) (d:f.p=[x]) (h:f.q=[y]) (b):bD (d2 f l k b) a5=bD (d2 f l k false) a5:=by
 unfold bD
 rw [b0o f l k a5 d h b]
 cases b with
 | false=>rfl
 | true=>
   rw [kA f l k d h true,kA f l k d h false]
   simp [js,Bool.not_true,xC _ _ _ _ o,xC _ _ _ _ m,z9,o,m]
   apply b2f
   intro n
   rfl
lemma oj {r h} (f:d7 ℕ) (l k a5) {x y} (u:x∈a5) (z:y∈a5) (o:f.p=[x]) (m:f.q=[y]) (b3:f.c4 r h (fun _ _=>False)) (d) (b9:g7 r (d2 f l k d)):∃(g:d7 ℕ) (left right:W),g.p=[x]∧g.q=[y]∧g.c4 r h (fun _ _=>False)∧(∀b,k6 (d2 f l k b) a5=d2 g left right b)∧(∀b,(d2 g left right b).flatMap (bD (d2 f l k d) a5)=d2 f l k b):=by
 let c6:=u1 (d2 f l k false) a5
 let head:=c6+xU a5 l+6
 let n:=jq a5 head f.b1
 let p:=n+xU a5 f.j9+2
 let q:=p+xU a5 f.o3+1
 let g:=c63 f a5 x y head
 let left:=jR a5 c6 l
 let right:=jR a5 (q+xU a5 f.p8+1) k
 let w:g.p=[x]:=rfl
 let ε:g.q=[y]:=rfl
 have eq (b:Z):k6 (d2 f l k b) a5=d2 g left right b:=by
   unfold k6
   rw [b0o f l k a5 o m b]
   exact c1h f l k a5 u z o m c6 b
 let bound:g7 r (d2 g left right d):=by
   rw [←eq]
   apply (dV (d2 f l k d) a5).a2a (by have:=b3.1;omega)
   rw [eT]
   exact b9
 let v:g.c4 r h (fun _ _=>False):=by
   apply g.dG b3.1 b3.2.1 _ _ _ _ _ d left right bound
   · exact (c3n a5 head f.b1).trans b3.2.2.1
   · simpa [w,←o] using b3.2.2.2.1
   · simpa [ε,←m] using b3.2.2.2.2.1
   · simpa [w,ε,←o,←m] using b3.2.2.2.2.2.1
   · simp
 refine⟨g,left,right,w,ε,v,eq,?_⟩
 intro b
 rw [←eq,(vk f l k a5 u z o m d).trans (vk f l k a5 u z o m b).s]
 exact eT _ _
end L3
end
section
namespace F2
open A2 A7
open C9 D3 A6.e6
def decode (d:W) (i:ℕ):ℕ:=(d[i]?).getD 0
lemma rA (d:W) {a} (h:a∈d):decode d (d.idxOf a)=a:=by grind [decode,A07]
lemma fN {d w : W} (k : ∀ a ∈ w, a ∈ d) :
    (w.map d.idxOf).map (decode d) = w := by
  rw [W5]
  calc
    _ = w.map id := X3 (fun a h => rA d (k a h))
    _ = w := List.map_id w
def n8 (keep:W) (a:ℕ):=if a∈keep then keep.idxOf a else keep.length+a
lemma dy (d) {a b} (h:n8 d a=n8 d b):a=b:=by
 by_cases k:a∈d<;>by_cases m:b∈d<;>simp [n8,k,m] at h
 · simpa [rA d k,rA d m] using Φ (decode d) h
 · have:=X6 k;omega
 · have:=X6 m;omega
 · omega
abbrev z0 (d:ℕ→ℕ):=∀{a b},d a=d b→a=b
lemma vf (d) (inj:z0 d) (k w:W):a0 (k.map d) (w.map d)=(a0 k w).map d:=by induction w<;>grind [a0]
lemma q6 {keep w:W} {a:ℕ} (h:a∈a0 keep w):a∈keep:=by
 simpa using (W2.mp h).2
lemma gW {keep w:W} (h:∀a∈w,a∈keep):w.map (n8 keep)=w.map keep.idxOf:=
 X3 (fun a d=>by simp [n8,h a d])
lemma gG (keep w:W) {x y:ℕ} (m:x∈keep) (o:y∈keep):(a0 [x,y] w).map keep.idxOf=a0 [keep.idxOf x,keep.idxOf y] ((a0 keep w).map keep.idxOf):=by
 let h:=vf (n8 keep) (dy keep) [x,y] (a0 keep w)
 rw [bI keep [x,y] w (by simpa using And.intro m o),
     gW (fun _ k=>q6 k),
     gW (keep:=keep) (w:=a0 [x,y] w) (by
       intro a k;have d:a=x∨a=y:=by simpa using q6 k
       rcases d with rfl|rfl<;>assumption)] at h
 simpa [n8,m,o] using h.s
lemma dZ (d) (inj:z0 d) (w:W) (a):(w.map d).count (d a)=w.count a:=by induction w<;>grind
lemma rJ {r w} (d) (inj:z0 d) (h:A1.g7 r w):A1.g7 r (w.map d):=by
 intro a
 by_cases mem:a∈w.map d
 · obtain⟨b,_,rfl⟩:=U2.mp mem
   simpa [dZ d inj] using h b
 · simp [U7.mpr mem]
lemma pK (d) (inj:z0 d) {w k} (m:ae w k):ae (w.map d) (k.map (cI d)):=by
 unfold ae e9 at*
 rw [←b0f d w w (fun _=>0) (fun _=>0) (fun _ h=>h) (fun _ _ _ _ h=>inj h) (fun _ _=>rfl)]
 exact m.map _
lemma ia {r k o u w} (d) (inj:z0 d) (m:J q4) (h:a4 r k o w (.o8 m)):a4 r k u (w.map d) (.o8 (m.map (cI d))):=by
 refine⟨?_,pK d inj h.2⟩
 intro e v;obtain⟨f,x,rfl⟩:=U2.mp v;exact h.1 f x
lemma tL (d) (inj:z0 d) {w a b b5 c5} (h:a0 [a,b] w=d5 a b b5 c5):a0 [d a,d b] (w.map d)=d5 (d a) (d b) b5 c5:=by
 rw [←jM d a b b5 c5,←h,←vf d inj [a,b] w]
 rfl
lemma pT {r k m w} (d) (inj:z0 d) (n c5) (h:a4 r k m w (o5 n c5)):a4 r k (m8 (e8 d n)) (w.map d) (o5 (e8 d n) c5):=
 ⟨fun e=>h.1 (inj e),h.2.1,h.2.2.1,.inl ⟨rfl,rfl⟩,tL d inj h.2.2.2.2⟩
lemma gy {r k o m w a b b5} (d) (inj:z0 d) (h:a4 r k o w (.l4 a b b5)):a4 r k m (w.map d) (.l4 (d a) (d b) b5):=by
 let ⟨v,u,y,c5,x⟩:=h
 exact⟨fun e=>v (inj e),u,y,c5,tL d inj x⟩
lemma a8g {r k u v w} (d) (inj:z0 d) (a b c) (h:a4 r k u w (r9 r a b c)):a4 r k v (w.map d) (r9 r (d a) (d b) c):=by
 cases c with
 | l4 b5 m=>cases m<;>exact gy d inj h
 | y7 t9 m=>
   let ⟨y,x,z,j6,o,last⟩:=h
   refine⟨fun e=>y (inj e),(dZ d inj w a).trans x,(dZ d inj w b).trans z,?_,?_,last⟩
   · rcases j6 with ⟨h,_⟩|⟨h,_⟩
     · exact .inl ⟨ia d inj [(a,2),(b,0)] h,True.intro⟩
     · exact .inr ⟨ia d inj [(b,2),(a,0)] h,True.intro⟩
   · cases m<;>exact ia d inj _ o
lemma a2z {r k m o w} (d) (inj:z0 d) (a p) (h:aj r k m w a p):aj r k o (w.map d) (d a) (q5 d p):=by
 induction p generalizing a with
 | nil=>trivial
 | cons u p v=>exact⟨a8g d inj a u.1 u.2 h.1,v _ h.2⟩
lemma a2c {r k w} (d) (inj:z0 d) (s:d4) (b) (fV:s.z8=.l9 b) (h:a4 r k (m8 s.a8) w (s.g1 r)):a4 r k (m8 (p5 d s).a8) (w.map d) ((p5 d s).g1 r):=by
 let ⟨m,x9,term⟩:=hO s h
 let c6:=u5 s
 let c6':u5 (p5 d s)=d c6:=by
   cases d2:s.w2<;>simp [p5,u5,e8,c6,d2]
 rw [fV] at term
 obtain⟨⟨r1,j,seen⟩,cnt⟩:=term
 refine⟨pT d inj s.a8 s.c5 h.1,by simpa [p5,q5,A2.a4] using m,?_,True.intro⟩
 apply (jJ ..).mpr
 change aj _ _ _ _ (u5 (p5 d s)) (q5 d s.q1)∧a4 _ _ _ _
   (i7 r (f9 (u5 (p5 d s)) (q5 d s.q1)) s.g3 (ck d s.z8))
 rw [c6',bJ,fV]
 exact⟨a2z d inj c6 s.q1 x9,⟨r1,j,pK d inj seen⟩,by simpa [a4,dZ d inj] using cnt⟩
lemma qH {r k a1 u} (b9:A1.g7 r u) (n:h7) (c5 d2:Z) (t i o:ℕ) (a8:a4 r k (m8 n) u (o5 n c5)) (jw:eI r k a1 u (if d2 then n.a7 else n.a2) t 6) (r1:j2 i) (gh:f2 u t i o) (l9:u.count o < r):∃(keep:W) (s:d4),keep.length≤9∧n.a2∈keep∧n.a7∈keep∧s.a8.a2=keep.idxOf n.a2∧s.a8.a7=keep.idxOf n.a7∧s.c5=c5∧s.z8=.l9 (keep.idxOf o)∧(∀a∈(a0 keep u).map keep.idxOf,a < 9)∧A1.g7 r ((a0 keep u).map keep.idxOf)∧a4 r k (m8 s.a8) ((a0 keep u).map keep.idxOf) (s.g1 r):=by
 obtain⟨keep,s,x,ε,z,ι,fV,v,ζ,η,h⟩:=
   wu b9 n c5 d2 t i o a8 jw r1 gh l9
 let d:=n8 keep
 let m:=gW (keep:=keep) (w:=a0 keep u) (fun _ y=>q6 y)
 let b3:=a2c d (dy keep) s o fV (by simpa [v] using h)
 refine⟨keep,p5 d s,x,ε,z,by simp [p5,e8,d,n8,v,ε],
   by simp [p5,e8,d,n8,v,z],ζ,by simp [p5,ck,fV,d,n8,ι],?_,?_,?_⟩
 · grind [A14,X6,q6]
 · rw [←m];exact rJ d (dy keep) η
 · rw [←m];exact b3
end F2
end
section
namespace E3
open A2 A6.e6 A5
inductive bC (e:ℕ→ℕ→Prop):ℕ→ℕ→Prop
 | refl (a):bC e a a
 | aF {a b c}:bC e a b→e b c→bC e a c
lemma b9l {e a b c} (h:e a b) (p:bC e b c):bC e a c:=by
 induction p with
 | refl=>exact .aF (.refl _) h
 | aF _ last d=>exact .aF d last
lemma b66 {e a b} (p:bC e a b):a=b∨∃c,e a c∧bC e c b:=by
 induction p with
 | refl=>exact .inl rfl
 | @aF y z _ last ih=>
   rcases ih with eq|⟨c,first,y2⟩
   · exact .inr ⟨z,eq▸last,.refl z⟩
   · exact .inr ⟨c,first,.aF y2 last⟩
lemma yg {e a b} (d:∀{x y z},e x y→e x z→y=z) (k:∀{x y z},e y x→e z x→y=z) (p:y9 e a b):bC e a b∨bC e b a:=by
 induction p with
 | refl=>exact .inl (.refl _)
 | @n8 y z prev h ih=>
   rcases ih with f|b
   · rcases h with f'|b'
     · exact .inl (.aF f f')
     · cases f with
       | refl=>exact .inr (.aF (.refl _) b')
       | aF y2 last=>exact .inl (k last b'▸y2)
   · rcases h with f'|b'
     · rcases b66 b with eq|⟨c,first,y2⟩
       · exact .inl (eq▸bC.aF (.refl _) f')
       · exact .inr (d first f'▸y2)
     · exact .inr (b9l b' b)
lemma qQ {r w a b} (ε:0 < r) (b9:A1.g7 r w) (n7:n4 r w a b):bC (l3 r w) a b∨bC (l3 r w) b a:=by
 apply yg _ _ n7.2.2
 · intro x y z v u
   apply T6;intro d
   let h:=ce x y z d w
   rw [show d8 x y w=r from v,show d8 x z w=r from u,n2] at h
   let k:=b9 x;omega
 · intro x y z o m
   apply T6;intro d
   let h:=A03 (kj y z x d w) (gP x w)
   rw [show d8 y x w=r from o,show d8 z x w=r from m,n2] at h
   let k:=b9 x;omega
def l7 (a:ℕ):W→J W
 | []=>[]
 | b::w=>if a=b then (b::w)::l7 a w else l7 a w
lemma gV (a) (w:W):(l7 a w).length=w.count a:=by
 induction w with
 | nil=>rfl
 | cons b w d=>by_cases eq:a=b<;>simp_all [l7,V2]
def eG (a b:ℕ):W→J W
 | []=>[]
 | c::w=>if c=a∧w.head?=some b then w::eG a b w else eG a b w
lemma a4f (a b) (w:W):(eG a b w).length=d8 a b w:=by induction w<;>grind [eG,d8,gI,X5]
lemma a9n (a b) (w:W):((eG a b w).map (List.cons a)).Sublist (l7 a w):=by induction w<;>grind [eG,l7]
lemma a8d (a b) (w:W):(eG a b w).Sublist (l7 b w.tail):=by
 induction w with
 | nil=>exact .slnil
 | cons c w h=>
   cases w with
   | nil=>simp [l7,eG]
   | cons x t=>
     by_cases mem:x=b
     · subst x
       by_cases d:c=a
       · simpa [l7,eG,d] using h.cons₂ (b::t)
       · simpa [l7,eG,d] using h.cons (b::t)
     · simpa [l7,eG,mem,V2 mem] using h
lemma nE {r a b w} (b9:A1.g7 r w) (d:l3 r w a b):l7 a w=(l7 b w).map (List.cons a):=by
 let l:=a9n a b w
 let f:=a8d a b w
 let s:(l7 b w.tail).Sublist (l7 b w):=by
   cases w with
   | nil=>exact .slnil
   | cons x t=>
     by_cases eq:b=x
     · simp [l7,eq]
     · simp [l7,eq]
 let t:=f.trans s
 let h:(eG a b w).length=r:=(a4f ..).trans d
 let e:=t.eq_of_length_le (by rw [gV,h];exact b9 b)
 let g:=l.eq_of_length_le (by rw [A36,gV,h];exact b9 a)
 rw [←g,e]
lemma sP {r w a b} (b9:A1.g7 r w) (p:bC (l3 r w) a b):∃aE:W,l7 a w=(l7 b w).map (aE++·):=by
 induction p with
 | refl=>exact⟨[],by simp⟩
 | @aF y z prev r7 ih=>
   let ⟨aE,h⟩:=ih
   refine⟨aE++[y],?_⟩
   rw [h,nE b9 r7,W5]
   apply X3
   intro u0 _;simp
lemma jV {a} {w u0:W} (h:u0∈l7 a w):u0.head?=some a:=by induction w<;>grind [l7]
lemma a6q {w:W} (a b) (h:∀z∈l7 a w,z.tail.head?=some b):d8 a b w=w.count a:=by
 induction w with
 | nil=>rfl
 | cons x w m=>
   by_cases eq:x=a
   · subst x
     let next:=h (a::w) (by simp [l7])
     let d:=m (fun z k=>h z (by simp [l7,k]))
     simp [d8,gI,show w.head?=some b from next,d,X5]
   · grind [l7,d8,gI]
lemma yv {r w b} (ι:0 < r) (b9:A1.g7 r w) (ζ:w.count b=r) (aE a) (eq:l7 a w=(l7 b w).map (aE++·)):bC (l3 r w) a b:=by
 let m:l7 b w≠[]:=by
   intro z;have h:=gV b w;rw [z,ζ] at h;simp at h;omega
 let ⟨z,k⟩:=List.exists_mem_of_ne_nil _ m
 induction aE generalizing a with
 | nil=>
   let e:l7 a w=l7 b w:=by simpa using eq
   let u:=jV (e▸k:z∈l7 a w)
   exact (show a=b by simpa [jV k] using u.symm)▸bC.refl _
 | cons c p η=>
   have u:=jV (w:=w) (a:=a) (u0:=(c::p)++z)
     (eq▸W4 k)
   have κ:c=a:=by simpa using u
   subst c
   let next:=p.head?.getD b
   have all (v) (o:v∈l7 b w):(p++v).head?=some next:=by
     cases p with
     | nil=>simpa [next] using jV o
     | cons x μ=>rfl
   let θ:w.count a=r:=by simpa [gV,ζ] using Φ List.length eq
   let y:l3 r w a next:=by
     apply Eq.trans _ θ;apply a6q
     intro t ε
     rw [eq] at ε
     obtain⟨v,o,rfl⟩:=U2.mp ε
     exact all v o
   apply b9l y
   apply η
   let d:=Φ (List.map List.tail) ((nE b9 y).symm.trans eq)
   simpa [W5,W3] using d
lemma te {e a b} (p:bC e a b):y9 e a b:=by
 induction p with
 | refl=>exact .refl _
 | aF _ last d=>exact .n8 d (.inl last)
lemma sK {e a b} (p:bC e a b):y9 e b a:=by
 induction p with
 | refl=>exact .refl _
 | aF _ last h=>
   have d {x y z} (p:y9 e x y) (q:y9 e y z):y9 e x z:=by
     induction q with
     | refl=>exact p
     | n8 _ t j=>exact .n8 j t
   exact d (.n8 (.refl _) (.inr last)) h
lemma mY (d) {a} (h:a∈d) (w):l7 a (a0 d w)=(l7 a w).map (a0 d):=by induction w<;>grind [l7,a0]
lemma b48 {w v:W} (dx:∀c d:ℕ,a0 [c,d] w=a0 [c,d] v):w=v:=by
 induction w generalizing v with
 | nil=>
   cases v with
   | nil=>rfl
   | cons b v=>simpa [a0] using dx b b
 | cons a w m=>
   cases v with
   | nil=>simpa [a0] using dx a a
   | cons b v=>
     have eq:a=b:=by simpa [a0] using Φ List.head? (dx a b)
     subst b
     apply Φ (List.cons a)
     apply m
     intro c d
     by_cases h:a=c<;>by_cases k:a=d<;>simpa [a0,h,k] using dx c d
lemma b4n {m k:J W} (dx:∀c d:ℕ,m.map (a0 [c,d])=k.map (a0 [c,d])):m=k:=by
 induction m generalizing k with
 | nil=>cases k with
          | nil=>rfl
          | cons b k=>simpa using dx 0 0
 | cons a m o=>
   cases k with
   | nil=>simpa using dx 0 0
   | cons b k=>
     have h (c d):=A04 (show a0 [c,d] a::m.map (a0 [c,d])=a0 [c,d] b::k.map (a0 [c,d]) from dx c d)
     exact Z7 _ _ _ _ |>.mpr ⟨b48 fun c d=>(h c d).1,o fun c d=>(h c d).2⟩
lemma a7b {a:ℕ} {w u0:W} (m:u0∈l7 a w):u0 <:+w:=by induction w<;>grind [l7]
lemma a7t (d:W) (aE:W) (h:J W):(h.map (aE++·)).map (a0 d)=(h.map (a0 d)).map (a0 d aE++·):=by
 simp [W3,a0]
lemma a3e {r w a b} (π:0 < r) (ν:A1.g7 r w) (cb:w.count b=r) (ne:a≠b) (A B:W) (As Bs:J W) (θ:l7 a w=A::As) (κ:l7 b w=B::Bs) (aE:W) (first:A=aE++B) (y:∀c d:ℕ,∃m:W,a∈m∧b∈m∧c∈m∧d∈m∧n4 r (a0 m w) a b):bC (l3 r w) a b:=by
 let φ:A∈l7 a w:=by simp [θ]
 have χ:B∈l7 b w:=by simp [κ]
 have ζ:=jV φ
 have ι:=jV χ
 have u:aE.head?=some a:=by
   cases aE with
   | nil=>simp_all
   | cons x p=>simpa [first] using ζ
 apply yv π ν cb aE
 apply b4n
 intro c d
 let ⟨m,ρ,υ,ω,ψ,τ⟩:=y c d
 let o:a0 m aE≠[]:=by
   cases aE with
   | nil=>contradiction
   | cons x p=>
     let eq:x=a:=by simpa using u
     simp [a0,eq,ρ]
 let σ:=mY m ρ w
 let ξ:=mY m υ w
 let v:=D3.l2 m ν
 let η:=qQ π v τ
 let yg':∃k:W,l7 a (a0 m w)=(l7 b (a0 m w)).map (k++·):=by
   rcases η with f|g
   · exact sP v f
   · let ⟨k,h⟩:=sP v g
     rw [σ,ξ,θ,κ] at h
     let eq:=(A04 h).1
     let μ:=Φ List.length eq
     simp [first,f3] at μ
     let pos:=List.length_pos_iff.mpr o
     omega
 let ⟨k,h⟩:=yg'
 rw [σ,ξ] at h
 let fst:=h
 rw [θ,κ] at fst
 let eq:=(A04 fst).1
 rw [first,f3] at eq
 have:=List.append_cancel_right eq
 subst k
 rw [←a7t] at h
 let f:=a0 [c,d]
 let ε:∀z:W,f (a0 m z)=f z:=fun z=>
   D3.bI m [c,d] z (by simpa using And.intro ω ψ)
 let v6:=Φ (List.map f) h
 simpa [W5,W3,ε] using v6
lemma pL {r w a b} (ξ:0 < r) (ζ:A1.g7 r w) (ι:w.count a=r) (ρ:w.count b=r) (u:¬n4 r w a b):∃c d:ℕ,∀k:W,a∈k→b∈k→c∈k→d∈k→¬n4 r (a0 k w) a b:=by
 classical
 apply T6
 intro v
 let o:∀c d:ℕ,∃k:W,a∈k∧b∈k∧c∈k∧d∈k∧
       n4 r (a0 k w) a b:=by
   intro c d
   apply T6;intro ε
   apply v;refine⟨c,d,?_⟩
   intro k π η μ κ τ
   exact ε ⟨k,π,η,μ,κ,τ⟩
 let y:gh a w=r:=(n2 ..).trans ι
 let x:gh b w=r:=(n2 ..).trans ρ
 let σ:a≠b:=by rintro rfl;exact u ⟨y,x,.refl _⟩
 apply u
 refine⟨y,x,?_⟩
 have split (z:ℕ) (cz:w.count z=r):∃h t,l7 z w=h::t:=by
   cases eq:l7 z w with
   | nil=>have:=gV z w;rw [eq,cz] at this;simp at this;omega
   | cons h t=>exact⟨h,t,rfl⟩
 let ⟨A,As,θ⟩:=split a ι
 let ⟨B,Bs,ν⟩:=split b ρ
 rcases List.suffix_or_suffix_of_suffix (a7b (a:=b) (by simp [ν]:B∈l7 b w))
   (a7b (a:=a) (by simp [θ]:A∈l7 a w)) with ⟨aE,h⟩|⟨aE,h⟩
 · exact te (a3e ξ ζ ρ σ A B As Bs θ ν aE h.symm o)
 · apply sK (a3e ξ ζ ι σ.symm B A Bs As ν θ aE h.s ?_)
   intro c d
   let ⟨k,π,η,μ,κ,m⟩:=o c d
   refine⟨k,η,π,μ,κ,m.2.1,m.1,?_⟩
   rcases qQ ξ (D3.l2 k ζ) m with f|g
   · exact sK f
   · exact te g
end E3
end
section
namespace B3
open A8 A0
def o9 (r : ℕ) : eJ ℕ where
  r := r
  step := fun _ _ => False
  reverse := False.elim
  cT := False.elim
  n8 := False.elim
def iB (r:ℕ):W:=List.replicate r 0
def a8a (r:ℕ) (T:W):=(∀x∈T,x=0∨x=1)∧
 g7 r T∧0 < T.count 0∧0 < T.count 1∧(T.count 0 < r∨T.count 1 < r)
abbrev j8 (r:ℕ):={T:W // T=iB r∨a8a r T}
def j8.b9 {r:ℕ} (i:j8 r):g7 (o9 r).r i.val:=by
 rcases i.property with e | b
 · intro x;rw [e,iB,List.count_replicate];split<;>simp [o9]
 · exact b.2.1
lemma a98 {T:W} (n1:∀x∈T,x=0∨x=1):T.length=T.count 0+T.count 1:=by
 induction T with
 | nil=>rfl
 | cons x t d=>
   let tail:=d (fun y m=>n1 y (U6 _ m))
   rcases n1 x U3 with rfl | rfl<;>simp<;>omega
lemma wY {r} (i:j8 r):i.val∈A9.g2 [0,1] (2*r):=by
 apply A9.o1
 · rcases i.property with e | b
   · rw [e,iB,List.length_replicate];omega
   · let d:=a98 b.1
     let l:=b.2.1 0
     let h:=b.2.1 1
     omega
 · intro x m
   rcases i.property with e | b
   · rw [e] at m;have:=List.eq_of_mem_replicate m;simp_all [iB]
   · simpa using b.1 x m
abbrev y8 (r:ℕ):=(i:j8 r)→Q (o9 r) i.val
def k7 (r : ℕ) : q3 (y8 r) where
  op := fun x y i => mul (o9 r) i.b9 (x i) (y i)
  kJ := fun i => j4 (o9 r) i.val []
  fH := fun x y z => funext (fun i => mul_assoc (o9 r) i.b9 (x i) (y i) (z i))
  wE := fun x => funext (fun i => (df (o9 r) i.b9 (x i)).1)
  wD := fun x => funext (fun i => (df (o9 r) i.b9 (x i)).2)
lemma aW {r u v} (h : (k7 r).c4 u v) (i : j8 r) (f) :
    j4 (o9 r) i.val (u.flatMap f) = j4 (o9 r) i.val (v.flatMap f) := by
  let val : ℕ → y8 r := fun x j => j4 (o9 r) j.val (f x)
  have comp (w : W) : (k7 r).eval val w i = j4 (o9 r) i.val (w.flatMap f) := by
    induction w with
    | nil => rfl
    | cons x d k =>
      change mul (o9 r) i.b9 (j4 (o9 r) i.val (f x)) ((k7 r).eval val d i) = _
      rw [k]; rfl
  exact (comp u).symm.trans ((congrFun (h val) i).trans (comp v))
lemma c05 {r T A B} (sG : eO A T)
    (eq : j4 (o9 r) T A = j4 (o9 r) T B) : A = B := by
  let o6 : cM (o9 r) T A := ⟨T,.refl T,sG⟩
  let k3 := ((aJ (o9 r) o6).mp eq).2
  induction k3 with
  | refl => rfl
  | aF _ f _ => exact False.elim f
def yL (x z:ℕ):W:=if z=x then [0] else []
lemma b7u (x) (w:W):w.flatMap (yL x)=iB (w.count x):=by
 induction w with
 | nil=>rfl
 | cons z t d=>
   by_cases e:z=x<;>simp [yL,e,d,iB,W9]
lemma a3n {r u v} (h:(k7 r).c4 u v) {x} (k:u.count x≤r):u.count x=v.count x:=by
 let i:j8 r:=⟨iB r,Or.inl rfl⟩
 let eq:=aW h i (yL x)
 simp [b7u] at eq
 let d:eO (iB (u.count x)) (iB r):=by
   refine⟨[],iB (r-u.count x),?_⟩
   simp [W0,iB,List.replicate_append_replicate]
   congr 1;omega
 simpa [iB] using Φ List.length (c05 d eq)
def s9 (i j x:ℕ):W:=if x=i then [0] else if x=j then [1] else []
lemma b2y (i j) (w:W) (x) (m:x∈w.flatMap (s9 i j)):x=0∨x=1:=by grind [s9]
lemma b6j (i j) (h:i≠j) (w:W):(w.flatMap (s9 i j)).count 0=w.count i∧(w.flatMap (s9 i j)).count 1=w.count j:=by induction w<;>grind [s9]
lemma decode (i j) (w:W):(w.flatMap (s9 i j)).map (fun z=>if z=0 then i else j)=v6 i j w:=by induction w<;>grind [s9,v6]
lemma b3q {i j} (u:W) (d:j∉u):v6 i j u=List.replicate (u.count i) i:=by
 induction u with
 | nil=>rfl
 | cons x t h=>
   have o:x≠j:=fun e=>d (e▸U3)
   have tail:=h (fun m=>d (U6 x m))
   by_cases k:x=i<;>simp_all [v6,W9]
lemma c1z (i j w):v6 i j w=v6 j i w:=by
 simp [v6,Or.comm]
lemma qT (i) (w:W):v6 i i w=List.replicate (w.count i) i:=by
 induction w with
 | nil=>rfl
 | cons z t d=>by_cases eq:z=i<;>simp_all [v6,W9]
lemma mn {r u v} (h:(k7 r).c4 u v):lH r u v:=by
 have k (x):min (u.count x) (r+1)=min (v.count x) (r+1):=by
   by_cases a:u.count x≤r
   · rw [a3n h a]
   · by_cases b:v.count x≤r
     · rw [a3n (fun f=>(h f).symm) b]
     · omega
 refine⟨k,?_⟩
 intro o ν i j m
 have cT (x):u.count x=v.count x:=by have:=k x;have:=o x;omega
 let ι:i≠j:=by
   intro e;subst j;apply m;rw [qT,qT,cT]
 have k1 (a b) (d:v6 a b u≠v6 a b v):0 < u.count b:=by
   apply Nat.pos_of_ne_zero;intro zero;apply d
   rw [b3q u (U7.mp zero),b3q v (U7.mp ((cT b).symm.trans zero)),cT]
 let pi:=k1 j i (by simpa [c1z j i] using m)
 apply T6
 intro η
 let ε:u.count i < r∨u.count j < r:=by
   have:=o i;have:=o j;omega
 let T:=u.flatMap (s9 i j)
 let ⟨y,z⟩:=b6j i j ι u
 let n1:=b2y i j u
 let b9:g7 r T:=by
   intro x
   by_cases mem:x∈T
   · rcases n1 x mem with rfl | rfl
     · exact y▸o i
     · exact z▸o j
   · rw [List.count_eq_zero_of_not_mem mem];omega
 let μ:j8 r:=⟨T,Or.inr ⟨n1,b9,y▸pi,z▸(k1 i j m),by simpa [T,y,z] using ε⟩⟩
 let w:eO T T:=⟨[],[],by simp⟩
 let ζ:=c05 w (aW h μ (s9 i j))
 dsimp [T] at ζ
 apply m
 rw [←decode i j u,←decode i j v,ζ]
def cY {A B : Type} (M : q3 A) (N : q3 B) : q3 (A × B) where
  op := fun x y => (M.op x.1 y.1,N.op x.2 y.2)
  kJ := (M.kJ,N.kJ)
  fH := fun _ _ _ => A32 (M.fH ..) (N.fH ..)
  wE := fun _ => A32 (M.wE _) (N.wE _)
  wD := fun _ => A32 (M.wD _) (N.wD _)
lemma lK {A B : Type} (M : q3 A) (N : q3 B) {u v}
    (h : (cY M N).c4 u v) : M.c4 u v := by
  intro f
  let g := fun x => (f x,N.kJ)
  have fst (w : W) : ((cY M N).eval g w).1 = M.eval f w := by
    induction w with
    | nil => rfl
    | cons x t d => exact Φ (M.op (f x)) d
  exact (fst u).s.trans ((Φ Prod.fst (h g)).trans (fst v))
lemma mN {A:Type} (N:q3 A) (r:ℕ) (m:0 < r) (d:∀k,∃U V D,jQ (cY (k7 r) N) r U V D∧k < D.length) (G:J (W×W)) (b3:∀u v,(u,v)∈G→(cY (k7 r) N).c4 u v):∃U V,U≠[]∧V≠[]∧(cY (k7 r) N).c4 U V∧¬m3 (fun u v=>(u,v)∈G) U V:=
 mC _ r m (fun _ _ h=>mn (lK _ _ h))
  d G b3
end B3
end
namespace K6
abbrev vB:=ℕ→ℕ→Prop
abbrev gj:=ℕ→Z
inductive b28 (R:vB):ℕ→ℕ→Prop
 | r7 {x y} (e:R x y):b28 R x y
 | c0g {x y z} (l:b28 R x y) (r:b28 R y z):b28 R x z
def a5c (C:J ℕ) (E:vB):vB:=fun a b=>a∈C∧b∈C∧E a b
def a51 (C:J ℕ) (E:vB):=∀a,¬b28 (a5c C E) a a
def cM (C:J ℕ) (E:vB) (s:gj):=
 ∀a b,E a b→(a∈C∨b∈C)→s a=true→s b=true
def c52 (C:J ℕ) (E:vB) (d:ℕ→Prop) (s t:gj):=
 cM C E s∧cM C E t∧∃a∈C,d a∧s a≠t a∧∀b,b≠a→s b=t b
def c2a (C:J ℕ) (E:vB) (d:ℕ→Prop) (s t:gj):=
 c52 C E d s t∧∀a,t a=true→s a=true
def b6r (A B:gj):gj:=fun a=>A a&&B a
lemma c4q {R:vB} (no:∀a,¬R a a) (tr:∀{a b c},R a b→R b c→R a c) (d:J ℕ) (u:d≠[]):∃a∈d,∀b∈d,¬R b a:=by
 induction d with
 | nil=>exact (u rfl).elim
 | cons x d o=>
   by_cases m:d=[]
   · simp_all
   let ⟨a,mem,first⟩:=o m
   by_cases e:R x a
   · refine⟨x,U3,?_⟩
     intro b h
     rcases U4.mp h with eq|gI
     · exact eq▸no x
     · exact fun k=>first b gI (tr k e)
   · refine⟨a,U6 _ mem,?_⟩
     intro b h
     rcases U4.mp h with eq|gI
     · exact eq▸e
     · exact first b gI
lemma fS {C E} (ζ:a51 C E) (d:ℕ→Prop) (s t:gj) (ε:cM C E s) (y:cM C E t) (k:J ℕ) (w:k.Nodup) (all:∀a∈k,a∈C∧d a∧s a=true∧t a=false) (fI:∀a,s a≠t a→a∈k):A0.m5 (c2a C E d) s t:=by
 classical
 by_cases o:k=[]
 · let eq:s=t:=by
     funext a;apply T6;intro u
     exact V7 (o▸fI a u)
   rw [eq];exact .refl _
 obtain⟨a,μ,first⟩:=
   c4q (R:=b28 (a5c C E)) ζ (fun m n=>.c0g m n) k o
 let ⟨κ,φ,σ,ν⟩:=all a μ
 let v:gj:=fun j=>if j=a then false else s j
 let change:v a=false:=by simp [v]
 have o2 (j) (h:j≠a):v j=s j:=by simp [v,h]
 let z:cM C E v:=by
   intro i j r7 x on
   let ξ:s i=true:=by
     by_cases eq:i=a
     · subst i;simp [change] at on
     · exact (o2 i eq).symm.trans on
   by_cases eq:j=a
   · subst j
     let ι:t i=false:=by
       cases e:t i with
       | false=>rfl
       | true=>have fR:=y i a r7 (.inr κ) e;simp [ν] at fR
     let i1:=fI i (by simp [ξ,ι])
     exact False.elim (first i i1 (.r7 ⟨(all i i1).1,κ,r7⟩))
   · exact (o2 j eq).trans (ε i j r7 x ξ)
 let single:c2a C E d s v:=by
   refine⟨⟨ε,z,a,κ,φ,by simp [σ,change],fun j θ=>(o2 j θ).symm⟩,?_⟩
   intro j h
   by_cases eq:j=a
   · subst j;simp [change] at h
   · exact (o2 j eq).symm.trans h
 have next (j) (hj:j∈k.erase a):
     j∈C∧d j∧v j=true∧t j=false:=by
   let ⟨θ,gI⟩:=w.mem_erase_iff.mp hj
   let ⟨ρ,π,τ,υ⟩:=all j gI
   exact⟨ρ,π,(o2 j θ).trans τ,υ⟩
 have η (j) (u:v j≠t j):j∈k.erase a:=by
   by_cases eq:j=a
   · subst j;exact False.elim (u (change.trans ν.symm))
   · exact w.mem_erase_iff.mpr ⟨eq,fI j (fun h=>u ((o2 j eq).trans h))⟩
 exact (A0.m5.aF (.refl _) single).trans (fS ζ d v t z y (k.erase a) (w.erase a) next η)
termination_by k.length
decreasing_by
 let n:=List.length_erase_of_mem μ
 let pos:=List.length_pos_iff.mpr o
 omega
lemma a0e {C E} (u:a51 C E) (A B) (x:cM C E A) (z:cM C E B) (o2:∀a,A a≠B a→a∈C):A0.m5 (c2a C E (fun a=>A a=true∧B a=false)) A (b6r A B):=by
 let k:=(A8.a5 C).filter (fun a=>A a&&!B a)
 have d (a):a∈k↔a∈C∧A a=true∧B a=false:=by
   simp [k,A8.mem_names]
 let y:cM C E (b6r A B):=by
   intro i j r7 gI h
   let ⟨a,b⟩:=Bool.and_eq_true_iff.mp h
   exact Bool.and_eq_true_iff.mpr ⟨x i j r7 gI a,z i j r7 gI b⟩
 apply fS u _ _ _ x y k ((A8.ar C).sublist Z0)
 · grind [b6r]
 · grind [b6r]
lemma iE {C E} (h:a51 C E) (A B) (k:cM C E A) (m:cM C E B) (o2:∀a,A a≠B a→a∈C):A0.m5 (c2a C E (fun a=>A a=true∧B a=false)) A (b6r A B)∧A0.m5 (c2a C E (fun a=>B a=true∧A a=false)) B (b6r A B):=by
 let eq:b6r B A=b6r A B:=by funext a;exact Bool.and_comm ..
 exact⟨a0e h A B k m o2,eq▸a0e h B A m k (fun a d=>o2 a (V2 d))⟩
def b3b (C:J ℕ) (E:vB) (d:gj) (s t:gj):=
 c52 C E (fun a=>t a=d a) s t
lemma b6w {R S : gj → gj → Prop} {a b}
    (k3 : A0.m5 R a b) (one : ∀ {u v}, R u v → S u v) : A0.m5 S a b := by
  induction k3 with
  | refl => exact .refl _
  | aF _ m d => exact .aF d (one m)
lemma b35 {R : gj → gj → Prop} {a b}
    (h : A0.m5 (fun s t => R t s) a b) : A0.m5 R b a := by
  induction h with
  | refl => exact .refl _
  | aF _ m d => exact (A0.m5.aF (.refl _) m).trans d
lemma c3x {C E} (v : a51 C E) (A B) (y : cM C E A) (x : cM C E B)
    (o2 : ∀ a, A a ≠ B a → a ∈ C) :
    A0.m5 (b3b C E B) A B := by
  let ⟨m,o⟩ := iE v A B y x o2
  apply (b6w m (S := b3b C E B) ?_).trans
  · exact b35 (b6w o (S := fun s t => b3b C E B t s) (by
      intro s t u
      obtain ⟨⟨ok1,ok2,a,hc,ab,ne,unch⟩,r5⟩ := u
      let d : s a = true := by cases h : s a <;> cases k : t a <;> simp_all
      exact ⟨ok2,ok1,a,hc,d.trans ab.1.s,V2 ne,fun j h => (unch j h).s⟩))
  · intro s t u
    obtain ⟨⟨ok1,ok2,a,hc,ab,ne,unch⟩,r5⟩ := u
    let w : t a = false := by cases h : s a <;> cases k : t a <;> simp_all
    exact ⟨ok1,ok2,a,hc,w.trans ab.2.s,ne,unch⟩
end K6
section
namespace B8
open D2 B5
structure Code (g q:ℕ) where
 c7:F g
 blank:F g
 c6:F q
 l7:Vector (Vector (Option (wZ (F g) (F q))) g) q
def b50 (M:a6 g q):Code g q:=
 ⟨M.c7,M.blank,M.c6,Vector.ofFn (fun s=>Vector.ofFn (M.l5 s))⟩
def bL:dk→ℕ | .left=>0 | .stay=>1 | .right=>2
def dh (g:ℕ) (i:Option (wZ (F g) (F q))):ℕ:=
 match i with
 | none=>0
 | some x=>1+3*(g*x.state.val+x.bH.val)+bL x.aI
def Code.numerals (C:Code g q):J ℕ:=
 [g,q,C.c7.val,C.blank.val,C.c6.val]++
 C.l7.toList.flatMap (fun u0=>u0.toList.map (dh g))
def tT (n:ℕ):=List.replicate n true++[false]
def Code.bits (C:Code g q):J Z:=C.numerals.flatMap tT
end B8
end
section
open A2 A7 C9
open K0 A6.e6
def z7 (c:k9) (q7 a7:Z):ℕ:=
 match c with
 | .r1 s=>u5 s
 | .v8 f=>f.a8.a2
 | .r7 e=>
   let n:=if q7 then e.b else e.a
   if a7 then n.a7 else n.a2
def hK (d:ℕ→ℕ):k9→k9
 | .r1 s=>.r1 (p5 d s)
 | .v8 f=>.v8 (lX d f)
 | .r7 e=>.r7 (bX d e)
def fF (d:ℕ→ℕ):k9→k0
 | .r1 s=>m8 (e8 d s.a8)
 | .v8 f=>m8 (e8 d f.a8)
 | .r7 e=>bO d e
def gO (r:ℕ) (d:r0→Prop) (m:j3) (v:W) (h:ℕ→W) (k:ℕ):k9→Prop
 | .r1 s=>a87 r d v h k s
 | .v8 f=>a83 r d m v h f
 | .r7 e=>a4 r d (bO (cK v h r) e) v ((bX (cK v h r) e).g1 m)
lemma c1k {r d a1 v h l k m} (u : 0 < r)
    (b9 : A1.g7 r (l ++ v.flatMap h ++ k)) (o : j3) (c : k9)
    (q7 a7 : Z) (w : a4 r d a1 (l ++ v.flatMap h ++ k) (c.g1 r o))
    (c6 : p4 v h r m (z7 c q7 a7)) (m7 : bh r d a1 v m 6) :
    gO r d o v h m c := by
  cases c with
  | r1 s => exact b5b u b9 s w c6 m7
  | v8 f => exact uB u b9 o f w c6 m7
  | r7 e => exact tF u b9 o e w q7 a7 c6 m7 (by split <;> decide)
lemma mO {r d a1 T} (o:A0.g7 r T) (val:ℕ→A0.Q (d9 r d a1) T) (v:W) (h:ℕ→W) (w:∀x∈v,A0.j4 (d9 r d a1) T (h x)=val x) (hR:A0.eval (d9 r d a1) o val v≠A0.zero (d9 r d a1) T) (u:j3) (c:k9) (f8:a4 r d a1 T (c.g1 r u)) (q7 a7:Z) (m:ℕ) (ε:0 < r) (c6:p4 v h r m (z7 c q7 a7)) (m7:bh r d a1 v m 6):∃z l k,A0.nA (d9 r d a1) T z∧z=l++v.flatMap h++k∧a4 r d a1 z (c.g1 r u)∧gO r d u v h m c∧∀p:J bG,p.length≤6→aj r d a1 z (z7 c q7 a7) p→aj r d a1 v m (q5 (cK v h r) p)∧p4 v h r (cK v h r (f9 (z7 c q7 a7) p)) (f9 (z7 c q7 a7) p):=by
 let ⟨z,l,k,k3,eq,y⟩:=pc o val v h w hR c u f8
 subst z
 let b9:A1.g7 r (l++v.flatMap h++k):=
   fun s=>(A0.eN _ k3 s)▸o s
 exact⟨_,l,k,k3,rfl,y,c1k ε b9 u c q7 a7 y c6 m7,fun p ζ η=>nI ε b9 c6 m7 p ζ η⟩
lemma a66 {r o a1 τ v h e q6 u c q7 a7 T}
    (w : l1 v e q6) (ξ : 1 < r) (x : A1.g7 r (v.flatMap e))
    (μ : A1.g7 r (v.flatMap h))
    (f5 : gn r o a1 (v.flatMap e) q6 u 6)
    (c6 : p4 v h r u (z7 c q7 a7))
    (ev : gO r o τ v h u c)
    (f8 : a4 r o a1 T (c.g1 r τ)) (dT : d0 r (v.flatMap e)) :
    let d := cK v h r
    a4 r o (fF d c) (v.flatMap e) ((hK d c).g1 r τ) := by
  let d := cK v h r
  let pos : 0 < r := by omega
  cases c with
  | r7 ψ =>
    exact K3.b4t w ξ x ev
  | v8 f =>
    let ⟨c5,b,c,ρ,_⟩ := ev
    exact ⟨K3.gH w ξ x c5,
      K3.tm w ξ x f.aI b,
      K3.tm w ξ x f.aI c,bT dT ρ,True.intro⟩
  | r1 s =>
    let ⟨c5,x9,cJ,_⟩ := ev
    let eq : d (u5 s) = u := cN pos μ c6
    let π := w.x9 ξ x _ _ x9
    let m := m8 (e8 d s.a8)
    let k := f9 (u5 s) s.q1
    let φ : f9 u (q5 d s.q1) = d k := by rw [← eq,bJ]
    let κ : u5 (p5 d s) = d (u5 s) := by
      cases z : s.w2 <;> simp [u5,p5,e8,z]
    let ⟨σ,_,ν⟩ := hO s f8
    let θ : aj r o a1 (v.flatMap e) u (q5 d s.q1) :=
      hA _ _ π
    let eR : eI r o a1 (v.flatMap e) u (d k) 6 :=
      ⟨q5 d s.q1,θ,φ,by simpa [q5] using σ⟩
    have η (y : ℕ) (inside : f2 v (d k) s.g3 y) (cnt : v.count y = r) :
        f2 (v.flatMap e) (d k) s.g3 y ∧ (v.flatMap e).count y = r := by
      let ε : y ∈ v := U5.mp (by omega)
      let υ := by
        apply T6
        intro ι
        have := (w.re y ε ι).1
        omega
      let mem : y ∈ e y := by rw [w.p1 y ε υ]; simp
      exact ⟨w.ld _ _ _ ((f5 _ eR).1) inside y mem,(w.count_eq _ (fun _ h => h) y υ).trans cnt⟩
    let term : a4 r o m (v.flatMap e)
        (i7 r (d k) s.g3 (ck d s.z8)) :=
      mS d s.z8 (yh s.z8 ν) dT (fun χ => cN pos μ χ) η cJ
    refine ⟨K3.gH w ξ x c5,by simpa [p5,q5,A2.a4] using σ,?_,True.intro⟩
    apply (jJ ..).mpr
    change aj r o m (v.flatMap e) (u5 (p5 d s)) (q5 d s.q1) ∧
      a4 r o m (v.flatMap e) (i7 r (f9 (u5 (p5 d s)) (q5 d s.q1))
          s.g3 (ck d s.z8))
    rw [κ,bJ]
    exact ⟨eq.symm ▸ π,term⟩
lemma fA {r m a1 T} (y : A0.g7 r T)
    (val : ℕ → A0.Q (d9 r m a1) T) (v : W) (h : ℕ → W)
    (η : ∀ x ∈ v, A0.j4 (d9 r m a1) T (h x) = val x)
    (hR : A0.eval (d9 r m a1) y val v ≠ A0.zero (d9 r m a1) T)
    (ζ : j3) (c : k9) (f8 : a4 r m a1 T (c.g1 r ζ))
    (q7 a7 : Z) (o : ℕ) (θ : 1 < r)
    (c6 : p4 v h r o (z7 c q7 a7))
    {e q6} (ε : l1 v e q6) (w : A1.g7 r (v.flatMap e))
    (f5 : gn r m a1 (v.flatMap e) q6 o 6) :
    let d := cK v h r
    let u := v.flatMap e
    let a := z7 c q7 a7
    ∃ z l k, A0.nA (d9 r m a1) T z ∧ z = l ++ v.flatMap h ++ k ∧
      a4 r m a1 z (c.g1 r ζ) ∧ gO r m ζ v h o c ∧
      (d0 r u → a4 r m (fF d c) u ((hK d c).g1 r ζ)) ∧
      ∀ p : J bG, p.length ≤ 6 → aj r m a1 z a p →
        aj r m a1 u o (q5 d p) ∧ f9 o (q5 d p) = d (f9 a p) ∧
        (q5 d p).length = p.length ∧ q6 (d (f9 a p)) ∧
        p4 v h r (d (f9 a p)) (f9 a p) ∧ p4 u h r (d (f9 a p)) (f9 a p) := by
  let ⟨z,l,k,k3,eq,κ,dM,_⟩ := mO y val v h η hR ζ c f8
    q7 a7 o (by omega) c6 (ε.m7 θ w f5)
  subst z
  let b9 : A1.g7 r (l ++ v.flatMap h ++ k) :=
    fun s => (A0.eN _ k3 s) ▸ y s
  exact ⟨_,l,k,k3,rfl,κ,dM,a66 ε θ w (hJ b9) f5 c6 dM f8,
    fun p ι x9 => ao ε θ w f5 b9 c6 p ι x9⟩
end
section
namespace P9
open A1 F9 C5
open A8 (a5 jT kp mem_names ar bG q3)
def a23:J eP→W
 | []=>[]
 | .p1 a::t=>a::a23 t
 | .oW _::t=>a23 t
def re (n:ℕ):J eP→W
 | []=>[]
 | .p1 _::t=>re (n+1) t
 | .oW _::t=>n::re (n+1) t
lemma a2d (n):∀(d:J eP),rD d→(re n d).length≤(a23 d).length+1
 | [],_=>by simp [re,a23]
 | .p1 _::d,ok=>by
   have:=a2d (n+1) d ok
   simpa [re,a23] using Nat.le_succ_of_le this
 | [.oW _],_=>by simp [re,a23]
 | .oW _::.p1 _::d,ok=>by
   let h:=a2d (n+1+1) d ok
   simp [re,a23]
   omega
 | .oW _::.oW _::_,ok=>False.elim ok
lemma b8z (d:J eP):(a23 d).Sublist (d.flatMap a3x):=by
 induction d with
 | nil=>exact .slnil
 | cons p d h=>
   cases p with
   | p1 a=>exact h.cons₂ a
   | oW w=>exact h.trans (Y0 _ _)
lemma fI (d n h) (all:∀c∈h,o6 d c) (a) (k:a∈s9 n h):a∈d∨a∈re n h:=by
 induction h generalizing n with
 | nil=>cases k
 | cons c h o=>
   have tail (p) (hp:p∈h):=all p (U6 _ hp)
   cases c with
   | p1 x=>
     rcases U4.mp k with e|m
     · exact .inl (e▸all (.p1 x) U3)
     · exact o (n+1) tail m
   | oW w=>
     rcases U4.mp k with e|m
     · exact .inr (U4.mpr (.inl e))
     · exact (o (n+1) tail m).imp_right (U6 _)
lemma c4i {d} (k) (all:∀c∈k,o6 d c):∀a∈a23 k,a∈d:=by
 induction k with
 | nil=>simp [a23]
 | cons c k o=>
   have tail (p) (hp:p∈k):=all p (U6 _ hp)
   cases c with
   | p1 x=>
     intro a m;rcases U4.mp m with e|h
     · exact e▸all (.p1 x) U3
     · exact o tail a h
   | oW _=>exact o tail
lemma b9b (a) (w:W):w.length=w.count a+(w.filter (· != a)).length:=by induction w<;>grind
lemma b3d (r) (C w:W) (b9:g7 r w) (o1:∀a∈w,a∈C):w.length≤r*C.length:=by
 induction C generalizing w with
 | nil=>
   cases w with
   | nil=>simp
   | cons a t=>exact (V7 (o1 a U3)).elim
 | cons a C k=>
   let t:=w.filter (· != a)
   let d:t.Sublist w:=Z0
   let m:g7 r t:=fun b=>A03 (d.count_le b) (b9 b)
   have v (b) (hb:b∈t):b∈C:=by grind
   let h:=k t m v
   let split:=b9b a w
   let c:=b9 a
   simp [Nat.mul_succ]
   dsimp [t] at h;omega
lemma a9t {r} (u d) (b9:g7 r u):(a23 (z9 d u)).length≤r*(a5 d).length:=by
 let sub:=b8z (z9 d u)
 rw [a06] at sub
 apply b3d
 · exact fun a=>A03 (sub.count_le a) (b9 a)
 · exact fun a h=>(mem_names a d).mpr (c4i _ (jK d u) a h)
lemma tZ (n d):(s9 n d).length=(a23 d).length+(re n d).length:=by
 induction d generalizing n with
 | nil=>rfl
 | cons c d h=>cases c<;>simp [s9,a23,re,h,Y4,X5,Z3]
lemma b7l {r} (u d v) (b9:g7 r u) (n7:∀a∈v,a∈k6 u d):jT (k6 u d) v≤(a5 d).length+r*(a5 d).length+1:=by
 let h:=z9 d u
 let n:=u1 u d
 let l:=a9t u d b9
 let g:=a2d n h (b9u d u)
 let k:jT (k6 u d) v≤((a5 d)++re n h).length:=by
   apply kp (ar _)
   intro a o
   let m:=(X2.mp ((mem_names _ _).mp o)).elim id (n7 a)
   let mem:=fI d n h (jK d u) a m
   exact X2.mpr (mem.imp_left (mem_names a d).mpr)
 simp at k
 dsimp only [h] at g;dsimp only [h] at k;omega
lemma a4t (d h) (all:∀c∈h,o6 d c) (n a):bW n h a≠[]:=by
 induction h generalizing n with
 | nil=>simp [bW]
 | cons c h k=>
   have tail (p) (hp:p∈h):=all p (U6 _ hp)
   cases c with
   | p1 x=>exact k tail (n+1)
   | oW w=>
     by_cases e:a=n
     · simpa [bW,if_pos e] using (all (.oW w) U3).1
     · simpa [bW,if_neg e] using k tail (n+1)
lemma nQ (u d a):bD u d a≠[]:=
 a4t d _ (jK d u) _ a
lemma rL {A:Type} (M:q3 A) {r d3} (f:d7 ℕ) (l k d:W) {x y:ℕ} (w:x∈d) (ε:y∈d) (z:f.p=[x]) (o:f.q=[y]) (b3:f.c4 r d3 (fun _ _=>False)) (b:Z) (b9:g7 r (d2 f l k b)) (m:M.c4 (k6 (d2 f l k b) d) (k6 (d2 f l k (!b)) d)):
   let N:=(a5 d).length
   bG (fun u v=>M.c4 u v∧jT u v≤N+r*N+1)
     (d2 f l k b) (d2 f l k (!b)):=by
 dsimp only
 obtain⟨g,left,right,ζ,_,_,eq,h⟩:=
   L3.oj f l k d w ε z o b3 b b9
 have n1 (a) (ha:a∈k6 (d2 f l k (!b)) d):a∈k6 (d2 f l k b) d:=by grind [C5.jY]
 have y6 (c:Z):k6 (d2 f l k c) d≠[]:=by
   rw [eq];obtain⟨t,e⟩:=g.b6x c
   simp [d2,e]
 refine⟨_,_,[],[],bD (d2 f l k b) d,.inl ⟨m,b7l _ _ _ b9 n1⟩,y6 b,y6 (!b),nQ _ _,?_,?_⟩
 all_goals simp [eq,h]
end P9
end
section
open A2 A7 C9 D3 A6.e6
open A5 (n4)
def eK (d h:W):=∀a∈h,a∈d
lemma fan {r w} (ν:0 < r) (μ:A1.g7 r w) (a:ℕ) (v:W) (ρ:w.count a=r) (uq:∀b∈v,w.count b=r) (u:∀b∈v,¬n4 r w a b):∃z:W,z.length≤2*v.length∧∀k:W,a∈k→eK k v→eK k z→∀b∈v,¬n4 r (a0 k w) a b:=by
 induction v with
 | nil=>exact⟨[],by simp,by simp⟩
 | cons x v ι=>
   let ⟨c,d,η⟩:=E3.pL ν μ ρ (uq x (by simp)) (u x (by simp))
   let ⟨y,π,ζ⟩:=ι (fun b h=>uq b (by simp [h])) (fun b h=>u b (by simp [h]))
   refine⟨c::d::y,by simp;omega,?_⟩
   intro k θ m o b ξ
   rcases U4.mp ξ with rfl|κ
   · exact η k θ (m _ (by simp)) (o _ (by simp)) (o _ (by simp))
   · exact ζ k θ (fun j ε=>m j (by simp [ε])) (fun j ε=>o j (by simp [ε])) b κ
lemma b34 {r w} (ι:0 < r) (θ:A1.g7 r w) (k:W) (uq:∀a∈k,w.count a=r) (x:k.Pairwise (fun a b=>¬n4 r w a b)):∃v:W,v.length≤k.length*(k.length-1)∧∀d:W,eK d k→eK d v→k.Pairwise (fun a b=>¬n4 r (a0 d w) a b):=by
 induction k with
 | nil=>exact⟨[],by simp,by simp⟩
 | cons a k ε=>
   let ⟨η,ζ⟩:=List.pairwise_cons.mp x
   have y (b) (h:b∈k):=uq b (by simp [h])
   let ⟨xs₁,n₁,k₁⟩:=fan ι θ a k (uq a (by simp)) y η
   let ⟨xs₂,n₂,k₂⟩:=ε y ζ
   refine⟨xs₁++xs₂,?_,?_⟩
   · simp
     cases n:k.length with
     | zero=>simpa [n,Nat.mul_zero,Nat.zero_mul] using (Nat.add_le_add n₁ n₂)
     | succ m=>
       simp [n,Nat.succ_mul,Nat.mul_succ] at*
       omega
   · intro d mem u
     have o (b) (h:b∈k):=mem b (by simp [h])
     exact List.pairwise_cons.mpr ⟨k₁ d (mem a (by simp)) o (fun z h=>u z (by simp [h])),
       k₂ d o (fun z h=>u z (by simp [h]))⟩
lemma b7x {r d a1 w} (b9:A1.g7 r w) (a:ℕ) (p:J bG) (o:w.count a=r) (x9:aj r d a1 w a p):w.count (f9 a p)=r:=by
 induction p generalizing a with
 | nil=>exact o
 | cons m p k=>
   let ⟨b,c⟩:=m
   apply k b _ x9.2
   cases c with
   | l4 b5 h=>
     cases h with
     | false=>exact (aq b9 x9.1).2
     | true=>exact (aq b9 x9.1).1
   | y7 t9 h=>exact x9.1.2.2.1
lemma a18 {r x u} (ν:0 < r) (b9:A1.g7 r u) (s:d4) (ζ:W) (fV:s.z8=.x7 ζ) (κ:a4 r x (m8 s.a8) u (s.g1 r)):∃d:W,d.length≤43∧s.a8.a2∈d∧s.a8.a7∈d∧eK d (s.q1.map Prod.fst++ζ)∧A1.g7 r (a0 d u)∧a4 r x (m8 s.a8) (a0 d u) (s.g1 r):=by
 let a:=u5 s
 let t:=f9 a s.q1
 let ⟨bound,x9,term⟩:=hO s κ
 rw [fV] at term
 let ⟨y,ι,all,_⟩:=term
 have v (b:ℕ) (h:b∈ζ):
     u.count b=r∧j2 s.g3∧f2 u t s.g3 b:=
   (oC _).mp all _ (W4 h)
 let π:=aq b9 (aw (a:=s.a8) (c5:=s.c5) κ.1)
 let c6:u.count a=r:=by
   cases d2:s.w2<;>simp [a,u5,d2,π]
 let ξ:∀b∈t::ζ,u.count b=r:=by
   intro b h;rcases U4.mp h with rfl|h
   · exact (b7x b9 a s.q1 c6 x9)
   · exact (v b h).1
 let ⟨θ,n,η⟩:=b34 ν b9 (t::ζ) ξ ((E4.aN _).mp ι)
 let d:=s.a8.a2::s.a8.a7::(s.q1.map Prod.fst++ζ++θ)
 let a2:s.a8.a2∈d:=by simp [d]
 let a7:s.a8.a7∈d:=by simp [d]
 have eY (z) (hz:z∈s.q1.map Prod.fst++ζ):z∈d:=
   U6 _ (U6 _ (Z8 _ hz))
 have o (b) (hb:b∈ζ):=eY b (A21 _ hb)
 have k3 (m:bG) (hm:m∈s.q1):m.1∈d:=
   eY _ (Z8 _ (W4 hm))
 let k:a∈d:=by cases d2:s.w2<;>simp [a,u5,d2,a2,a7]
 let last:=wJ d a s.q1 k k3
 let ε:=η d (by simpa [eK] using And.intro last o)
   (fun z h=>by simp [d,h])
 refine⟨d,?_,a2,a7,eY,l2 d b9,iK d _ _ a2 a7 κ.1,bound,?_,True.intro⟩
 · change ζ.length=5 at y
   simp [y] at n
   simp [d,y]
   omega
 · apply (jJ ..).mpr
   refine⟨a3a d a s.q1 k k3 x9,?_⟩
   rw [fV]
   refine⟨y,(E4.aN _).mpr ε,?_,True.intro⟩
   apply (oC _).mpr
   intro q μ;obtain⟨b,h,rfl⟩:=U2.mp μ
   let m:=v b h
   exact⟨(w5 d u b (o b h)).trans m.1,m.2.1,a3m d t _ b last (o b h) m.2.2⟩
lemma a08 {r h a1 u} (d o m) (x:eK d o) (y:eK d m) (k:a4 r h a1 u (r3 o m)):a4 r h a1 (a0 d u) (r3 o m):=by
 apply (s4 _ _).mpr
 intro a v b w
 apply cP d _ _ ((s4 _ _).mp k a v b w)
 simp [x a v,y b w]
lemma jG {r m a1 u} (d) (a b:h7) (i) (h:eK d (a9 a)) (k:eK d (a9 b)) (o:a4 r m a1 u (j5 i a b)):a4 r m a1 (a0 d u) (j5 i a b):=by
 let v:=h a.a2 (by simp [a9]);have w:=h a.a7 (by simp [a9])
 let y:=k b.a2 (by simp [a9]);have x:=k b.a7 (by simp [a9])
 let ⟨ε,z,j6,o8,_⟩:=o
 refine⟨lS d _ _ _ v w ε,lS d _ _ _ y x z,?_,?_,True.intro⟩
 · rcases j6 with e|e
   · exact .inl (a08 d _ _ h k e)
   · exact .inr (a08 d _ _ k h e)
 · apply cP d _ _ o8;simp [v,w,y,x]
lemma bk {r o a1 u} (d w) (a b : h7) (aI)
    (h : eK d (a9 a)) (k : eK d (a9 b))
    (m : a4 r o a1 u (w6 w a b aI)) :
    a4 r o a1 (a0 d u) (w6 w a b aI) := by
  let v := h a.a2 (by simp [a9]); have x := k b.a2 (by simp [a9])
  cases aI with
  | r5 => exact ⟨m.1,jG d _ _ _ h k m.2⟩
  | up => exact ⟨m.1,jG d _ _ _ k h m.2⟩
  | right => exact ⟨m.1,jG d _ _ _ h k m.2.1,
      cP d _ (by simp [v,x]) m.2.2.1,True.intro⟩
  | left => exact ⟨m.1,jG d _ _ _ k h m.2.1,
      cP d _ (by simp [v,x]) m.2.2.1,True.intro⟩
lemma gE {r m u} (ν : 0 < r) (b9 : A1.g7 r u)
    (w : j3) (f : b0)
    (ξ : a4 r m (m8 f.a8) u (f.g1 w)) :
    ∃ d : W, d.length ≤ 8 ∧ eK d (a9 f.a8 ++ a9 f.b ++ a9 f.c) ∧
      A1.g7 r (a0 d u) ∧ a4 r m (m8 f.a8) (a0 d u) (f.g1 w) := by
  let ⟨a8,κ,ι,o,_⟩ := ξ
  let w8 := ju f.g4
  have uq (n : h7) (obs : a4 r m (m8 f.a8) u (w6 w f.a8 n f.aI)) :
      u.count (w8 n) = r := by
    let π := aq b9 (h9 obs)
    cases d2 : f.g4 <;> simp [w8,ju,d2,π]
  let ⟨x,y,v⟩ := E3.pL ν b9 (uq _ κ) (uq _ ι) o
  let a5 := a9 f.a8 ++ a9 f.b ++ a9 f.c
  let d := x::y::a5
  let k : eK d a5 := fun z μ => by simp [d,μ]
  let ε : eK d (a9 f.a8) := fun z h => k z (by simp [a5,h])
  let η : eK d (a9 f.b) := fun z h => k z (by simp [a5,h])
  let ζ : eK d (a9 f.c) := fun z h => k z (by simp [a5,h])
  have θ (n : h7) (h : eK d (a9 n)) : w8 n ∈ d := by
    apply h
    cases d2 : f.g4 <;> simp [a9,w8,ju,d2]
  refine ⟨d,by simp [d,a5,a9],k,l2 d b9,
    iK d _ _ (ε _ (by simp [a9])) (ε _ (by simp [a9])) a8,
    bk d w _ _ _ ε η κ,bk d w _ _ _ ε ζ ι,
    v d (θ _ η) (θ _ ζ) (by simp [d]) (by simp [d]),True.intro⟩
end
section
namespace D0
open A2 A0 A1 C5 A6.e6
open A7 B3
def Rec (T:W) (r:ℕ) (d:r0→Prop) (a b:ℕ):=
 ∃b5,a4 r d (fun _ _=>False) T (.l4 a b b5)
def dz (T:W) (r:ℕ) (d:r0→Prop) (a b:ℕ):=
 Rec T r d a b∨Rec T r d b a
def a6v (k:ℕ) (T:W):=∃C:W,C.length≤k∧∀x∈T,x∈C
def a50 (T:W) (r:ℕ) (d:r0→Prop):=
 ∃o p q,o≠p∧o≠q∧p≠q∧dz T r d o p∧dz T r d o q
def vS (T:W) (r:ℕ) (d:r0→Prop):=
 ∃o p z j,o≠p∧z≠o∧z≠p∧Rec T r d o p∧ae T [(o,0),(z,j),(p,2)]
def aH (T:W) (r:ℕ) (d:r0→Prop):=
 (a6v 4 T∧a50 T r d)∨(a6v 3 T∧vS T r d)
def j6 (a b:ℕ):W:=[a,a,b,a,b,b]
def lG (T:W) (a b:ℕ):=
 a≠b∧∃L R:W,T=L++j6 a b++R∧a∉L∧b∉L
lemma c64 (x z) (L:W) (d:x∉L):a0 [x,z] L=List.replicate (L.count z) z:=by
 induction L with
 | nil=>rfl
 | cons c t o=>
   let u:x∉t:=fun h=>d (U6 _ h)
   let k:c≠x:=fun e=>d (e▸U3)
   by_cases m:c=z<;>simp_all [a0,W9]
lemma a1i {a b x z:ℕ} {T:W} (closed:lG T a b) (h:x=a∨x=b) (d:z≠a∧z≠b):∃n R,a0 [x,z] T=List.replicate n z++[x,x,x]++R:=by
 obtain⟨k,L,R,rfl,m,o⟩:=closed
 refine⟨L.count z,a0 [x,z] R,?_⟩
 rcases h with rfl|rfl<;>rw [f3,f3,c64 _ _ _ (by assumption)]<;>
  simp [a0,j6,k,V2 k,V2 d.1,V2 d.2]
lemma tf {x z} (d:x≠z) (n tail b5 c5):List.replicate n z++[x,x,x]++tail≠d5 x z b5 c5∧List.replicate n z++[x,x,x]++tail≠d5 z x b5 c5:=by
 cases n with
 | zero=>simp [d5,f6,d]
 | succ n=>
   cases n with
   | zero=>simp [d5,f6,d,V2 d,W9]
   | succ n=>
     cases n with
     | zero=>simp [d5,f6,d,V2 d,W9]
     | succ n=>simp [d5,f6,V2 d,W9]
lemma fP {r allow a b T} (closed:lG T a b) {x z:ℕ} (h:x=a∨x=b) (out:z≠a∧z≠b):¬dz T r allow x z:=by
 let ⟨n,tail,eq⟩:=a1i closed h out
 let k:x≠z:=by omega
 rintro (⟨t,_,_,_,c5,d⟩|⟨t,_,_,_,c5,d⟩)
 · exact (tf k n tail t c5).1 (eq.s.trans d)
 · exact (tf k n tail t c5).2 (eq.s.trans ((v7 x z T).s.trans d))
lemma b46 {T a b o p z j} (closed : lG T a b)
    (μ : o = a ∨ o = b) (pi' : p = a ∨ p = b) (out : z ≠ a ∧ z ≠ b) :
    ¬ ae T [(o,0),(z,j),(p,2)] := by
  obtain ⟨ε,L,R,rfl,κ,π⟩ := closed
  intro w
  let no : o ∉ L := μ.elim (fun e => e ▸ κ) (fun e => e ▸ π)
  let σ : (j6 a b).count p = 3 := by
    rcases pi' with rfl|rfl <;> simp [j6,ε,V2 ε]
  let d := (e9 (j6 a b)).map (xd (fun x => L.count x))
  let right := g9 (fun x => L.count x + (j6 a b).count x) R
  let h : [(o,0),(z,j),(p,2)].Sublist (e9 L ++ (d ++ right)) := by
    simpa only [ae,hP,d,right] using w
  let ν : (o,0) ∉ e9 L := fun m => no (n0 _ _ _ m)
  let θ : (p,2) ∉ right := by
    intro m
    let ξ := (eF (fun x => L.count x + (j6 a b).count x) R m).1
    omega
  have k {α : Type} (x : α) (pat u v : J α) (nx : x ∉ u)
      (sub : (x::pat).Sublist (u++v)) : (x::pat).Sublist v := by
    induction u with
    | nil => exact sub
    | cons c u η =>
      cases sub with
      | cons _ s => exact η (fun m => nx (U6 _ m)) s
      | cons_cons => exact False.elim (nx U3)
  let y := (k _ _ _ _ ν h).reverse
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,W0,X0] at y
  let ζ := (k _ _ right.reverse d.reverse (by simpa using θ) y).reverse
  let fD : (z,j) ∈ d := by simpa using ζ.subset (show (z,j) ∈ ([(p,2),(z,j),(o,0)] : J q4).reverse by simp)
  let ⟨e,ι,eq⟩ := U2.mp fD
  let ρ : e.1 = z := Φ Prod.fst eq
  let is := n0 _ _ _ ι
  simp [j6,ρ,out.1,out.2] at is
lemma b2x {T r d a b} (h:Rec T r d a b):a∈T∧b∈T:=by
 let ⟨t,_,_,_,c5,eq⟩:=h
 have f (x:ℕ) (hx:x=a∨x=b):x∈T:=by
   let k:x∈d5 a b t c5:=by rcases hx with rfl|rfl<;>simp [d5,f6]
   rw [←eq] at k
   exact (W2.mp k).1
 exact⟨f a (.inl rfl),f b (.inr rfl)⟩
lemma b53 {T r d a b} (h:dz T r d a b):a∈T∧b∈T:=
 h.elim b2x (fun q=>(b2x q).s)
lemma b8f {T a b} (h:lG T a b):a∈T∧b∈T:=by
 obtain⟨_,l,t,rfl,_,_⟩:=h
 simp [j6]
lemma nO {T r d a b o p} (c:lG T a b) (r7:dz T r d o p):(o=a∨o=b)↔(p=a∨p=b):=by
 constructor
 · intro h
   apply T6;intro n
   exact fP c h ⟨fun e=>n (.inl e),fun e=>n (.inr e)⟩ r7
 · intro h
   apply T6;intro n
   exact fP c h ⟨fun e=>n (.inl e),fun e=>n (.inr e)⟩ r7.s
lemma oh {r d T a b} (v:aH T r d) (c:lG T a b):False:=by
 let ⟨ξ,ρ⟩:=b8f c
 let μ:=c.1
 rcases v with ⟨⟨C,ζ,Cmem⟩,o,p,q,op,σ,τ,η,θ⟩|⟨⟨C,ζ,Cmem⟩,o,p,z,j,op,ν,π,rec',ε⟩
 · let u:=nO c η
   let w:=nO c θ
   by_cases h:o=a∨o=b
   · let ι:=u.mp h;have κ:=w.mp h;omega
   · let A:=b53 η;have B:=b53 θ
     let k:[a,b,o,p,q].Nodup:=by simp;omega
     have sub (x) (m:x∈[a,b,o,p,q]):x∈C:=by
       simp [or_false] at m
       rcases m with rfl|rfl|rfl|rfl|rfl<;>apply Cmem<;>simp_all
     have:=A8.kp k sub
     simp at this;omega
 · let y:=nO c (Or.inl rec':dz T r d o p)
   by_cases h:o=a∨o=b
   · let ι:=y.mp h
     apply b46 c h ι _ ε
     omega
   · let A:=b2x rec'
     let k:[a,b,o,p].Nodup:=by simp;omega
     have sub (x) (m:x∈[a,b,o,p]):x∈C:=by
       simp [or_false] at m
       rcases m with rfl|rfl|rfl|rfl<;>apply Cmem<;>simp_all
     have:=A8.kp k sub
     simp at this;omega
end D0
end
section
open A8
def a2 (i:ℕ):=2*i
def a7 (i:ℕ):=2*i+1
def g8 (i:ℕ):W:=[a2 i,a2 i,a7 i,a2 i,a7 i,a7 i]
def c3 (c5:ℕ→Z) (i:ℕ):W:=
 if c5 i then [a7 i,a2 i] else [a2 i,a7 i]
def f1 (t:ℕ) (b1 tail:W) (c5:ℕ→Z):=
 (List.range t).flatMap g8++b1++(List.range t).flatMap (c3 c5)++tail
def b6 (b:Z):ℕ→Z:=fun _=>b
lemma oJ {t i} (m:i∈List.range t) {x} (d:x=a2 i∨x=a7 i):x < 2*t:=by
 have:=V9.mp m
 unfold a2 a7 at d
 omega
lemma nW {t b1 tail} (c5) (k6:∀x∈b1++tail,x < 2*t) (x) (k:x∈f1 t b1 tail c5):x < 2*t:=by
 simp only [f1,X2,U1] at k
 rcases k with ((⟨i,d,m⟩|m)|⟨i,d,m⟩)|m
 · apply oJ d
   simp only [g8,U4,List.mem_nil_iff,or_false] at m
   rcases m with h|h|h|h|h|h<;>simp [h]
 · exact k6 x (Z8 _ m)
 · apply oJ d
   unfold c3 at m
   split at m<;>simp_all [Or.comm]
 · exact k6 x (A21 _ m)
lemma uK {t i} (d:i < t) (b1 tail c5):A0.eO (g8 i) (f1 t b1 tail c5):=by
 let ⟨l,r,e⟩:=List.append_of_mem (V9.mpr d)
 refine⟨l.flatMap g8,r.flatMap g8++b1++(List.range t).flatMap (c3 c5)++tail,?_⟩
 unfold f1
 conv=>lhs;arg 1;arg 1;arg 1;rw [e]
 simp
lemma sZ {a b f u} (sG:A0.eO f u) (pos:0 < A5.d8 a b f):0 < A5.d8 a b u:=by
 obtain⟨p,q,rfl⟩:=sG
 rw [A5.r6,A5.r6]
 omega
lemma b4o {r t} (θ:0 < r) {b1 tail} (c5) (k6:∀x∈b1++tail,x < 2*t) (b9:A0.g7 r (f1 t b1 tail c5)):A7.d0 r (f1 t b1 tail c5):=by
 let U:=f1 t b1 tail c5
 intro x y o
 change A5.d8 x y U=r at o
 let bound:=A5.ce x y (y+1) (by omega) U
 rw [n2] at bound
 let mem:x∈U:=U5.mp (by omega)
 let v:=nW c5 k6 x mem
 let i:=x/2
 let ε:i < t:=by dsimp [i];omega
 let jU:x=a2 i∨x=a7 i:=by simp [a2,a7,i];omega
 let k:a2 i≠a7 i:=by simp [a2,a7]
 let h:=uK ε b1 tail c5
 let u:0 < A5.d8 x (a2 i) U:=by
   apply sZ h
   rcases jU with e|e<;>conv=>rhs;arg 1;rw [e]
   all_goals simp [g8,A5.d8,A5.gI,k,V2 k]
 let m:0 < A5.d8 x (a7 i) U:=by
   apply sZ h
   rcases jU with e|e<;>conv=>rhs;arg 1;rw [e]
   all_goals simp [g8,A5.d8,A5.gI,k,V2 k]
 obtain⟨z,w,η⟩:∃z,y≠z∧0 < A5.d8 x z U:=by
   by_cases e:y=a2 i
   · exact⟨a7 i,e▸k,m⟩
   · exact⟨a2 i,e,u⟩
 let d:=A5.ce x y z w U
 rw [n2] at d
 let ζ:U.count x≤r:=b9 x
 omega
lemma tj (l8:W) (h:l8.Nodup) (c5 i):v6 (a2 i) (a7 i) (l8.flatMap (c3 c5))=(if i∈l8 then c3 c5 i else []):=by
 induction l8 with
 | nil=>rfl
 | cons j t k=>
   let tail:=k (W1.mp h).2
   by_cases e:i=j
   · subst j
     let one:v6 (a2 i) (a7 i) (c3 c5 i)=c3 c5 i:=by
       cases hb:c5 i<;>simp [v6,c3,hb]
     simp only [U0,v6,Y5] at tail one ⊢
     rw [one,tail]
     simp [((W1.mp h).1)]
   · let d:a2 j≠a2 i∧a2 j≠a7 i∧a7 j≠a2 i∧a7 j≠a7 i:=by
       unfold a2 a7;omega
     let no:v6 (a2 i) (a7 i) (c3 c5 j)=[]:=by
       cases b:c5 j<;>simp [v6,c3,b,d.1,d.2.1,d.2.2.1,d.2.2.2]
     simp only [U0,v6,Y5] at tail no ⊢
     rw [no,tail]
     simp [e]
lemma nk {t} (b1 tail):∀x∈List.range (2*t),∃y,v6 x y (f1 t b1 tail (b6 false))≠v6 x y (f1 t b1 tail (b6 true)):=by
 intro x m
 let k:=V9.mp m
 let i:=x/2
 let h:i∈List.range t:=V9.mpr (by dsimp [i];omega)
 let d:v6 (a2 i) (a7 i) (f1 t b1 tail (b6 false))≠
     v6 (a2 i) (a7 i) (f1 t b1 tail (b6 true)):=by
   intro eq
   simp only [f1,v6,Y5,List.append_cancel_right_eq,List.append_cancel_left_eq] at eq
   change v6 (a2 i) (a7 i) ((List.range t).flatMap (c3 (b6 false)))=
     v6 (a2 i) (a7 i) ((List.range t).flatMap (c3 (b6 true))) at eq
   rw [tj _ A09,tj _ A09] at eq
   simp [h,c3,b6,a2,a7] at eq
 let jU:x=a2 i∨x=a7 i:=by simp only [a2,a7,i];omega
 rcases jU with e|e
 · exact⟨a7 i,e▸d⟩
 · refine⟨a2 i,?_⟩
   rw [e]
   simpa only [v6,Or.comm] using d
lemma a86 {t:ℕ} (c5:ℕ→Z) (next:∀i,i+1 < t→c5 i=true→c5 (i+1)=true) (sg:0 < t→c5 (t-1)=true→c5 0=true):∃b,∀i < t,c5 i=b:=by
 have h (i j:ℕ) (le:i≤j) (k:j < t) (yes:c5 i=true):c5 j=true:=by
   induction j with
   | zero=>have:=Nat.eq_zero_of_le_zero le;simpa [this] using yes
   | succ j m=>
     by_cases e:i=j+1
     · exact e▸yes
     · exact next j k (m (by omega) (by omega))
 by_cases d:∃i < t,c5 i=true
 · let ⟨i,k,i1⟩:=d
   let first:=sg (by omega) (h i (t-1) (by omega) (by omega) i1)
   exact⟨true,fun j o=>h 0 j (by omega) o first⟩
 · exact⟨false,fun i u=>by cases eq:c5 i<;>simp_all⟩
lemma wV {t} (b1 tail c5 b) (all:∀i < t,c5 i=b):f1 t b1 tail c5=f1 t b1 tail (b6 b):=by
 let m:=by
   have k (h:W) (k6:∀i∈h,i < t):h.flatMap (c3 c5)=h.flatMap (c3 (b6 b)):=by
     induction h with
     | nil=>rfl
     | cons x h o=>
       simp [(o (fun i u=>k6 i (U6 _ u))),c3,b6,all x (k6 x U3)]
       rfl
   exact k _ (fun _=>V9.mp)
 simp [f1,m]
lemma c58 {A:Type} {M:q3 A} {r t:ℕ} (k:0 < r) (m:0 < t) (b1 tail:W) (k6:∀x∈b1++tail,x < 2*t) (b9:A0.g7 r (f1 t b1 tail (b6 false))) (t0:M.c4 (f1 t b1 tail (b6 false)) (f1 t b1 tail (b6 true))) (lg:∀w,M.c4 (f1 t b1 tail (b6 false)) w→∃c5,w=f1 t b1 tail c5) (r7:∀c5,M.c4 (f1 t b1 tail (b6 false)) (f1 t b1 tail c5)→(∀i,i+1 < t→c5 i=true→c5 (i+1)=true)∧(0 < t→c5 (t-1)=true→c5 0=true)):jQ M r (f1 t b1 tail (b6 false)) (f1 t b1 tail (b6 true)) (List.range (2*t)):=by
 let o:0∈List.range (2*t):=V9.mpr (by omega)
 let ⟨y,d⟩:=nk b1 tail 0 o
 let h:f1 t b1 tail (b6 false)≠f1 t b1 tail (b6 true):=
   fun e=>d (Φ (v6 0 y) e)
 have y6 (c5:ℕ→Z):f1 t b1 tail c5≠[]:=by
   let ⟨p,q,eq⟩:=uK (i:=0) m b1 tail c5
   rw [eq];simp [g8]
 refine⟨⟨y6 _,y6 _⟩,h,t0,?_,b9,b4o k _ k6 b9,A09,nk b1 tail⟩
 intro w b3
 obtain⟨c5,rfl⟩:=lg w b3
 let ⟨u,sg⟩:=r7 c5 b3
 let ⟨b,all⟩:=a86 c5 u sg
 cases b with
 | false=>exact Or.inl (wV b1 tail c5 false all)
 | true=>exact Or.inr (wV b1 tail c5 true all)
end
section
namespace B8
open D2 B5 C8
structure d6 (M:a6 g q) where
 c5:Z→F g
 a8f:∀b,c5 b≠M.c7
 ink:∀b,c5 b≠M.blank
 e0:c5 false≠c5 true
def s8 (M:a6 g q) (A:d6 M) (w:J Z):ℕ→F g
 | 0=>M.c7
 | x+1=>(w[x]?).elim M.blank A.c5
def q2 (M:a6 g q) (A:d6 M) (w:J Z):r4 g q:=
 ⟨s8 M A w,0,M.c6⟩
def l6 (M : a6 g q) (c : r4 g q) : ℕ → r4 g q
  | 0 => c
  | t+1 => jZ M (l6 M c t)
def a75 (M : a6 g q) (c : r4 g q) := ∃ t, f7 M (l6 M c t) = none
def bQ (M:a6 g q) (A:d6 M):J Z:=
 tT (A.c5 false).val++tT (A.c5 true).val++(b50 M).bits
def nX (M:a6 g q) (A:d6 M):=
 a75 M (q2 M A (bQ M A))
lemma c1o (M : a6 g q) (t : ℕ) : l6 M (config₀ M) t = f5 M t := by induction t <;> grind [l6, f5]
lemma b4s (M : a6 g q) : a75 M (config₀ M) ↔ ∃ t, eo M t := by
  simp [a75,eo,c1o]
lemma y2 (M : a6 g q) (c : r4 g q) {t} (h : f7 M (l6 M c t) = none) (k) :
    l6 M c (t+k) = l6 M c t := by induction k <;> grind [l6, jZ]
lemma a2p (M : a6 g q) (c : r4 g q) {a b}
    (d : f7 M (l6 M c a) = none) (h : f7 M (l6 M c b) = none) :
    l6 M c a = l6 M c b := by
  by_cases k : a ≤ b
  · let e := y2 M c d (b-a)
    rw [show a+(b-a) = b by omega] at e
    exact e.s
  · let e := y2 M c h (a-b)
    rw [show b+(a-b) = a by omega] at e
    exact e
def b24 (M : a6 g q) (answer : F q → Z) : a6 g q where
  c7 := M.c7
  blank := M.blank
  bS := M.bS
  c6 := M.c6
  l5 := fun s a =>
    match M.l5 s a with
    | some i => some i
    | none => if answer s then some ⟨s,a,.stay⟩ else none
  ox := by
    intro s a i eq
    cases h : M.l5 s a with
    | some j => simp only [h,A23] at eq; exact M.ox s a i (eq ▸ h)
    | none =>
      simp only [h] at eq
      split at eq <;> simp_all <;> subst i <;> simp
  dw := by
    intro s i eq
    cases h : M.l5 s M.c7 with
    | some j => simp only [h,A23] at eq; exact M.dw s i (eq ▸ h)
    | none =>
      simp only [h] at eq
      split at eq <;> simp_all <;> subst i <;> simp
def jW (M : a6 g q) (A : d6 M) (answer : F q → Z) : d6 (b24 M answer) :=
  ⟨A.c5,A.a8f,A.ink,A.e0⟩
lemma od (f:ℕ→F g) (p):y3 f p (f p)=f:=by
 funext i;by_cases h:i=p<;>simp [y3,h]
lemma c10 (M : a6 g q) (tw c) : jZ (b24 M tw) c = jZ M c := by
  cases c with
  | mk tape pos state =>
    cases e : M.l5 state (tape pos) with
    | some i => simp [jZ,f7,b24,e]
    | none => cases h : tw state <;> simp [jZ,f7,b24,e,h,jS,od]
lemma a2x (M : a6 g q) (tw) (c : r4 g q) (t) :
    l6 (b24 M tw) c t = l6 M c t := by induction t <;> grind [l6, c10]
lemma b0l (M:a6 g q) (tw) (c:r4 g q):f7 (b24 M tw) c=none↔f7 M c=none∧tw c.state=false:=by grind [f7,b24]
lemma a8q (M : a6 g q) (tw) (c : r4 g q) {t}
    (d : f7 M (l6 M c t) = none) :
    a75 (b24 M tw) c ↔ tw (l6 M c t).state = false := by
  constructor
  · rintro ⟨i,k⟩
    rw [a2x,b0l] at k
    exact a2p M c k.1 d ▸ k.2
  · intro h
    exact ⟨t,by rw [a2x,b0l]; exact ⟨d,h⟩⟩
def b65 (D : a6 g q) (A : d6 D) (answer : F q → Z) : Prop :=
  ∀ {g' q'} (P : a6 g' q') (B : d6 P),
    let c := q2 D A (bQ P B)
    ∃ t, f7 D (l6 D c t) = none ∧
      (answer (l6 D c t).state = true ↔ nX P B)
lemma a3v (D : a6 g q) (A : d6 D) (answer : F q → Z) :
    ¬b65 D A answer := by
  intro i9
  let P := b24 D answer
  let B := jW D A answer
  let c := q2 D A (bQ P B)
  let n7 : q2 P B (bQ P B) = c := rfl
  let ⟨t,halt,d⟩ := i9 P B
  change f7 D (l6 D c t) = none at halt
  change (answer (l6 D c t).state = true ↔ a75 P (q2 P B (bQ P B))) at d
  rw [n7] at d
  let contradiction := d.trans (a8q D answer c halt)
  cases e : answer (l6 D c t).state <;> simp [e] at contradiction
end B8
end
section
open A2 A7
open A6.e6
def w3 (r:ℕ) (d:r0→Prop) (u:W) (x y:ℕ):Prop:=
 ∃(f:A1.d7 ℕ) (b:Z) (l k:W),
  f.p=[x]∧f.q=[y]∧f.c4 r d (fun _ _=>False)∧u=l++f.r8 b++k
lemma eD {r d u x y} (b9:A1.g7 r u) (flip:w3 r d u x y):1 < r∧u.count x=r∧u.count y=r∧x≠y:=by
 obtain⟨f,b,l,k,w,o,v,rfl⟩:=flip
 have one (a:ℕ) (mem:a∈f.p∨a∈f.q):(l++f.r8 b++k).count a=r:=by
   let uq:=v.2.2.2.2.2.2.2 a mem
   let c5:(f.r8 b).count a=r:=by cases b<;>first | exact uq | exact (f.hL a true).trans uq
   let bound:=b9 a;simp [c5] at bound ⊢;omega
 let h:x∈f.p:=by simp [w]
 let m:y∈f.q:=by simp [o]
 exact⟨by have:=v.1;omega,one _ (.inl h),one _ (.inr m),
   fun e=>v.2.2.2.2.2.1 _ h (e▸m)⟩
def u3 (c:k9) (q7:Z):h7:=
 match c with
 | .r1 s=>s.a8
 | .v8 f=>f.a8
 | .r7 e=>if q7 then e.b else e.a
def vL (n:h7) (h:ℕ→W) (x y:ℕ):Prop:=
 (n.a2∈h x∧n.a7∈h y)∨(n.a2∈h y∧n.a7∈h x)
lemma b7q (c q7 a7):z7 c q7 a7=(u3 c q7).a2∨z7 c q7 a7=(u3 c q7).a7:=by cases c<;>grind [u5,z7,u3]
lemma a3q {h x y} (c q7 a7) (d:vL (u3 c q7) h x y):∃k,(k=x∨k=y)∧z7 c q7 a7∈h k:=by
 rcases b7q c q7 a7 with a2|kV
 · rcases d with m|o
   · exact⟨x,.inl rfl,a2.symm▸m.1⟩
   · exact⟨y,.inr rfl,a2.symm▸o.1⟩
 · rcases d with m|o
   · exact⟨y,.inr rfl,kV.symm▸m.2⟩
   · exact⟨x,.inl rfl,kV.symm▸o.2⟩
def iF (r:ℕ) (d:r0→Prop) (a1:k0) (u:W) (x y t:ℕ):=
 eI r d a1 u x t 6∨eI r d a1 u y t 6
def cX (r:ℕ) (d:r0→Prop) (a1:k0) (u:W) (x y:ℕ):=
 ∀t,iF r d a1 u x y t→∀i,j2 i→∀b,f2 u t i b→u.count b=r
def nS (r:ℕ) (d:r0→Prop) (a1:k0) (u:W) (x y b:ℕ):Prop:=
 iF r d a1 u x y b∨∃t i,iF r d a1 u x y t∧j2 i∧f2 u t i b
noncomputable def u6 (r:ℕ) (d:r0→Prop) (a1:k0) (u:W) (x y:ℕ):W:=by
 classical
 exact u.filter (fun b=>decide (nS r d a1 u x y b))
lemma cR {r d a1 u x y b}:b∈u6 r d a1 u x y↔b∈u∧nS r d a1 u x y b:=by
 classical
 simp [u6]
lemma b4e {r d a1 u} (k:0 < r) (b9:A1.g7 r u) (a p) (m:a∈u) (w:aj r d a1 u a p):f9 a p∈u:=by
 induction p generalizing a with
 | nil=>exact m
 | cons step o h=>
   let ⟨b,c⟩:=step
   let count:=(K0.uZ b9 w.1).2
   exact h b (U5.mp (count.symm▸k)) w.2
lemma b2m {r h a1 u x y k} (ζ:0 < r) (b9:A1.g7 r u) (ε:x∈u) (θ:y∈u) (d2:k=x∨k=y) (v:cX r h a1 u x y):gn r h a1 u (fun a=>a∈u6 r h a1 u x y) k 6:=by
 intro t jw
 let m:iF r h a1 u x y t:=d2.elim (fun a=>.inl (a▸jw)) (fun a=>.inr (a▸jw))
 let η:k∈u:=d2.elim (fun a=>a.symm▸ε) (fun a=>a.symm▸θ)
 let ⟨p,w,eq,_⟩:=jw
 refine⟨cR.mpr ⟨(eq▸b4e ζ b9 k p η w),.inl m⟩,?_⟩
 intro i z b d
 let o:b∈u:=by
   let ⟨j,e9⟩:=d
   exact n0 _ _ (b,j) (e9.subset (by simp))
 exact⟨cR.mpr ⟨o,.inr ⟨t,i,m,z,d⟩⟩,v t m i z b d⟩
end
section
namespace J0
open A2 A7 C9
open D3 F2 A6.e6
def cF (d : j3) (e : a3) : J (h7 × Z) :=
  [(e.a,true),(e.b,true),(e.right,!d.right e.a.b5),(e.left,!d.left e.a.b5),
   (e.r5,!d.f4 e.a.b5),(e.up,!d.iH e.a.b5),
   (e.p3,!d.right e.a.b5 && !d.f4 e.a.b5)]
def i4 (d:j3) (e:a3):=
 ((cF d e).filter Prod.snd).map Prod.fst
def a5 (d:j3) (e:a3):=(i4 d e).flatMap a9
lemma b49 {k e n} : n ∈ i4 k e ↔ gU k e n := by
  constructor
  · intro h; obtain ⟨⟨j,b⟩,m,rfl⟩ := U2.mp h
    let ⟨d,o⟩ := W2.mp m
    change b = true at o; subst b
    simp only [cF,U4,V7,or_false,Prod.mk.injEq,
      and_true] at d
    rcases d with h|h|⟨h,p⟩|⟨h,p⟩|⟨h,p⟩|⟨h,p⟩|⟨h,p⟩ <;> subst j
    · exact .a8
    · exact .cg
    · exact .right (by simpa using p.s)
    · exact .left (by simpa using p.s)
    · exact .r5 (by simpa using p.s)
    · exact .up (by simpa using p.s)
    · let two : k.right e.a.b5 = false ∧ k.f4 e.a.b5 = false := by simpa using p.symm
      exact .p3 two.1 two.2
  · intro i1
    apply U2.mpr
    refine ⟨(_,true),W2.mpr ⟨?_,rfl⟩,rfl⟩
    cases i1 <;> simp_all [cF]
lemma a2u {d e x} : x ∈ a5 d e ↔ ∃ n, gU d e n ∧ x ∈ a9 n := by
  simp [a5,b49]
lemma a3i (ts e) : (a5 ts e).length ≤ 14 := by
  have h (d : J h7) : (d.flatMap a9).length = d.length * 2 := by simp_all [a9]
  let bound : (i4 ts e).length ≤ 7 := by
    simpa [i4,cF] using (List.length_filter_le Prod.snd (cF ts e))
  rw [a5,h]; omega
lemma o1 {ts e n} (d : gU ts e n) : eK (a5 ts e) (a9 n) :=
  fun _ h => a2u.mpr ⟨n,d,h⟩
lemma hQ {r d a1 u} (b9 : A1.g7 r u) (h : j3) (e : a3)
    (m : a4 r d a1 u (e.g1 h)) {x : ℕ} (mem : x ∈ a5 h e) : u.count x = r := by
  let ⟨n,o,w8⟩ := a2u.mp mem
  let k := aq b9 (rz b9 h e m o).2
  rcases (show x = n.a2 ∨ x = n.a7 by simpa [a9] using w8) with rfl|rfl
  · exact k.1
  · exact k.2
lemma eL {r d a1 u} (m:W) (b:Z) (q:w1) (k:b=true→a4 r d a1 u q→a4 r d a1 (a0 m u) q) (h:a4 r d a1 u (fe b q)):a4 r d a1 (a0 m u) (fe b q):=by
 cases b
 · exact True.intro
 · exact k rfl h
lemma b3i {r k a1 u} (h : j3) (e : a3)
    (θ : a4 r k a1 u (e.g1 h)) : a4 r k a1 (a0 (a5 h e) u) (e.g1 h) := by
  let d := a5 h e
  let m : eK d (a9 e.a) := o1 .a8
  let v : eK d (a9 e.b) := o1 .cg
  let w := m e.a.a2 (by simp [a9]); have z := m e.a.a7 (by simp [a9])
  let x := v e.b.a2 (by simp [a9]); have ζ := v e.b.a7 (by simp [a9])
  let ⟨η,ε,o,succ,_⟩ := θ
  refine ⟨iK d _ _ w z η,iK d _ _ x ζ ε,?_,?_,True.intro⟩
  · refine ⟨eL d _ _ (fun b q => ?_) o.1,eL d _ _ (fun b q => ?_) o.2.1,
        eL d _ _ (fun b q => ?_) o.2.2.1,eL d _ _ (fun b q => ?_) o.2.2.2.1,
        eL d _ _ (fun b q => ?_) o.2.2.2.2.1,True.intro⟩
    · exact bk d h e.a e.right .right m (o1 (.right (by simpa using b))) q
    · exact bk d h e.a e.left .left m (o1 (.left (by simpa using b))) q
    · exact bk d h e.a e.r5 .r5 m (o1 (.r5 (by simpa using b))) q
    · exact bk d h e.a e.up .up m (o1 (.up (by simpa using b))) q
    · let pair : h.right e.a.b5 = false ∧ h.f4 e.a.b5 = false := by simpa using b
      let y := o1 (e := e) (.p3 pair.1 pair.2)
      exact ⟨bk d h e.right e.p3 .r5 (o1 (.right pair.1)) y q.1,
        bk d h e.r5 e.p3 .right (o1 (.r5 pair.2)) y q.2⟩
  · unfold g5 at succ ⊢
    dsimp only at succ ⊢
    split at succ
    next ret =>
      rw [if_pos ret]
      refine ⟨succ.1,succ.2.1.elim (fun q => .inl (jG d _ _ _ m v q))
          (fun q => .inr (jG d _ _ _ v m q)),
        cP d _ (by simp [x,w]) succ.2.2.1,True.intro⟩
    next kV =>
      rw [if_neg kV]
      exact ⟨succ.1,cP d _ (by simp [x,w]) succ.2⟩
def a0l (d:j3) (e:a3) (u:W):=
 (a0 (a5 d e) u).map (a5 d e).idxOf
lemma a84 {r z a1 u} (b9 : A1.g7 r u) (ε : j3) (e : a3)
    (η : a4 r z a1 u (e.g1 ε)) :
    let o := a5 ε e
    let T := a0l ε e u
    A1.g7 r T ∧ (∀ x ∈ T, x < 14 ∧ T.count x = r) ∧
      a4 r z (bO o.idxOf e) T ((bX o.idxOf e).g1 ε) := by
  let o := a5 ε e
  let w := a0 o u
  let T := a0l ε e u
  let d := o.idxOf
  let ν : 0 < r := by have h : e.a.b5.length + 16 = r := η.1.2.1; omega
  have uq {x : ℕ} (ζ : x ∈ o) : w.count x = r :=
    (w5 o u x ζ).trans (hQ b9 ε e η ζ)
  have k6 (x) (m : x ∈ w) : x ∈ o := q6 m
  let ext : w.map (n8 o) = T := gW k6
  let μ : A1.g7 r T := ext ▸ rJ (n8 o) (dy o) (l2 o b9)
  have ι {x : ℕ} (ζ : x ∈ o) : T.count (d x) = r := by
    rw [← ext,show d x = n8 o x by simp [d,n8,ζ],dZ _ (dy o),uq ζ]
  refine ⟨μ,?_,?_⟩
  · intro y ξ; obtain ⟨x,θ,rfl⟩ := U2.mp ξ
    exact ⟨A14 (X6 (k6 x θ)) (a3i ε e),ι (k6 x θ)⟩
  · let h := fun j => [decode o j]
    let gN : ([] : W) ++ T.flatMap h ++ [] = w := by
      have single (v : W) : v.flatMap h = v.map (decode o) := by
        induction v with
        | nil => rfl
        | cons a v κ => simp [h,κ] at *
      simpa [W0,X8,single,T,a0l,o,w] using fN k6
    have i0 (n : h7) (ac : gU ε e n) : v9 r T h d (a9 n) := by
      intro x ζ; have k := o1 ac x ζ
      exact ⟨ι k,by simp [h,d,rA o k]⟩
    exact vj (a1 := a1) (l := []) (k := []) ν (by rw [gN]; exact l2 o b9)
      ε e i0 (by rw [gN]; exact b3i ε e η)
end J0
end
section
namespace D0
open A2 A0 A1 C5 A6.e6
open A7 B3
lemma b8e (h x a b) (pos:0 < A5.d8 a b (h x)) (u:W):u.count x≤A5.d8 a b (u.flatMap h):=by induction u<;>grind [A5.d8,U0,A5.r6]
lemma kT {r} {T p q u:W} {h x} (eq:T=p++u.flatMap h++q) (b9:A1.g7 r T) (dT:d0 r T) (m:u.count x=r) (y6:h x≠[]):∃a,h x=[a]:=by
 cases z:h x with
 | nil=>exact False.elim (y6 z)
 | cons a t=>
   cases t with
   | nil=>exact⟨a,rfl⟩
   | cons b t=>
     let pair:0 < A5.d8 a b (h x):=by
       rw [z];simp [A5.d8,A5.gI]
     let u1:=b8e h x a b pair u
     let k:r≤A5.d8 a b T:=by
       rw [eq,A5.r6,A5.r6];omega
     let iH:=A5.ce a b (b+1) (by omega) T
     rw [n2] at iH
     let d:=b9 a
     exact False.elim (dT a b (by unfold A5.l3;omega))
lemma b5g {r:ℕ} (h:ℕ→W) (u:W) (x a:ℕ) (c:u.count x=r) (d:h x=[a]):r≤(u.flatMap h).count a:=by
 let h:=eV h u x a
 simp [d,c] at h
 omega
lemma a01 {r T m} (b9:A1.g7 r T) (dT:d0 r T) (w:aH T r m) (f:d7 ℕ) (l k:W) (c5:Z) (x y:ℕ) (η:f.p=[x]) (ε:f.q=[y]) (b3:f.c4 r m (fun _ _=>False)) (h:ℕ→W) (ζ:eO ((d2 f l k c5).flatMap h) T):(d2 f l k c5).flatMap h=(d2 f l k (!c5)).flatMap h:=by
 let ⟨aE,w7,eq⟩:=ζ
 let d:T=(aE++l.flatMap h)++(f.r8 c5).flatMap h++(k.flatMap h++w7):=by
   simpa [d2,V4,T7] using eq
 have count (z:ℕ) (w8:z=x∨z=y):(f.r8 c5).count z=r:=by
   let ι:z∈f.p∨z∈f.q:=by simpa [η,ε] using w8
   let v:=b3.2.2.2.2.2.2.2 z ι
   cases c5 with
   | false=>exact v
   | true=>exact (f.hL z true).trans v
 let o:h x++h y=h y++h x:=by
   by_cases ν:h x=[]
   · simp [ν]
   by_cases μ:h y=[]
   · simp [μ]
   obtain⟨a,θ⟩:=kT d b9 dT (count x (.inl rfl)) ν
   obtain⟨b,by'⟩:=kT d b9 dT (count y (.inr rfl)) μ
   by_cases κ:a=b
   · simp [θ,by',κ]
   exfalso
   apply oh w
   let L:=aE++l.flatMap h
   have u (z s:ℕ) (fV:z=x∨z=y) (im:h z=[s]):s∉L:=by
     let bound:=b9 s
     rw [d] at bound
     let ξ:=b5g h (f.r8 c5) z s (count z fV) im
     apply U7.mp
     dsimp [L]
     simp only [U8] at bound ⊢
     omega
   let tail:=f.fD++f.j9++f.pair c5++f.o3++f.p++f.p8++f.q
   let ut:f.r8 c5=f.j6++tail:=by simp [d7.r8,tail]
   refine⟨κ,L,tail.flatMap h++(k.flatMap h++w7),?_,u x a (.inl rfl) θ,u y b (.inr rfl) by'⟩
   rw [d,ut]
   simp [L,d7.j6,η,ε,θ,by',j6]
 cases c5<;>
   simp only [d2,d7.r8,d7.pair,V4,U0,List.flatMap_nil,V1,if_false,if_true,A05,Bool.not_true,η,ε,X8]<;>
   rw [o]
lemma b1q {r T u} (g : cM (o9 r) T u) : eO u T := by
  let ⟨v,x9,d⟩ := g
  let e : T = v := by induction x9 with
                      | refl => rfl
                      | aF _ fR _ => exact False.elim fR
  exact e ▸ d
lemma a4z {r T v} (b9:A1.g7 r T) (dT:d0 r T) (w:aH T r v) (f:d7 ℕ) (l k:W) (x y:ℕ) (θ:f.p=[x]) (η:f.q=[y]) (b3:f.c4 r v (fun _ _=>False)) (val:ℕ→Q (o9 r) T):eval (o9 r) b9 val (d2 f l k false)=eval (o9 r) b9 val (d2 f l k true):=by
 classical
 apply T6
 intro d
 let R:=o9 r
 let hR:∃b:Z,eval R b9 val (d2 f l k b)≠zero R T:=by
   by_cases z:eval R b9 val (d2 f l k false)≠zero R T
   · exact⟨false,z⟩
   · exact⟨true,fun eq=>d ((Classical.not_not.mp z).trans eq.symm)⟩
 let ⟨b,z⟩:=hR
 let u:=d2 f l k b
 have m (a:ℕ) (ζ:a∈u):=
   z5 R (val a) (mw R b9 val _ z a ζ)
 let h (a:ℕ):=if yes:a∈u then (m a yes).choose else []
 have ε (a) (mem:a∈u):j4 R T (h a)=val a:=by
   simpa [h,dif_pos mem] using (m a mem).choose_spec.2
 let f5:=bV R b9 val u h ε
 let o:=a01 b9 dT w f l k b x y θ η b3 h
   (b1q ((dc R).mp (f5▸z)))
 let kV:=bV R b9 val (d2 f l k (!b)) h
   (fun a ζ=>ε a ((jY f l k b a).mpr ζ))
 let done:=f5.trans ((Φ (j4 R T) o).trans kV.symm)
 cases b
 · exact d done
 · exact d done.symm
end D0
end
section
namespace B4
open A6.e6
inductive aP where
 | single (i:ℕ)
 | pair (i j:ℕ)
 deriving DecidableEq
def l8:aP→W
 | .single i=>[i]
 | .pair i j=>[i,j]
def t9 (d:J aP):=d.flatMap fun b=>l8 b++l8 b
def a9 (i:ℕ):=[a2 i,a7 i]
def n1 (d:J aP):=(t9 d).flatMap a9
lemma ou {i j u:ℕ} {p:W} (d:i≠j) (eq:u::u::p=[i,j,i,j]):False:=by
 obtain⟨rfl,e⟩:=A04 eq
 exact d (A04 e).1
lemma c17 (m:J aP) (i j:ℕ) (w:i≠j) (d:a0 [i,j] (t9 m)=[i,j,i,j]):aP.pair i j∈m:=by
 induction m with
 | nil=>simp [t9,a0] at d
 | cons b m y=>
   change a0 [i,j] ((l8 b++l8 b)++t9 m)=_ at d
   rw [f3,f3] at d
   cases b with
   | single u=>
     by_cases h:u=i∨u=j
     · grind [a0,l8,X0,W0]
     · simp_all [a0,l8]
   | pair u v=>
     by_cases h:u=i∨u=j<;>by_cases o:v=i∨v=j
     · grind [a0,l8,X0,W0,Z7]
     · grind [a0,l8,X0,W0]
     · grind [a0,l8,X0,W0]
     · simp_all [a0,l8]
lemma b13 (d:J aP) (x):x∈t9 d↔x∈d.flatMap l8:=by
 simp [t9]
lemma b30 {o:J aP} (u:(o.flatMap l8).Nodup) (i j:ℕ) (d:aP.pair i j∈o):a0 [i,j] (t9 o)=[i,j,i,j]:=by
 let ⟨aE,w7,eq⟩:=List.append_of_mem d
 subst o
 change ((_++(.pair i j::w7)).flatMap l8).Nodup at u
 simp [l8] at u
 let qA:=List.pairwise_append.mp u
 have h (x:ℕ) (m:x∈aE.flatMap l8):x∉[i,j]:=by grind
 have k (x:ℕ) (m:x∈w7.flatMap l8):x∉[i,j]:=by
   intro e
   rcases (show x=i∨x=j by simpa using e) with rfl|rfl
   · exact ((W1.mp qA.2.1).1) (U6 _ m)
   · exact ((W1.mp (W1.mp qA.2.1).2).1) m
 change a0 [i,j] ((aE++.pair i j::w7).flatMap _)=_
 rw [V4,U0,f3]
 change a0 [i,j] (t9 aE)++a0 [i,j] (([i,j]++[i,j])++t9 w7)=_
 rw [(cC [i,j] (t9 aE) (fun x m=>h x ((b13 ..).mp m))),f3,(cC [i,j] (t9 w7) (fun x m=>k x ((b13 ..).mp m)))]
 simp [a0]
lemma b44 {d:J aP} (h:(d.flatMap l8).Nodup) (i j) (k:i≠j):a0 [i,j] (t9 d)=[i,j,i,j]↔aP.pair i j∈d:=
 ⟨c17 d i j k,b30 h i j⟩
lemma c1v {s t:W} (eq:s.flatMap a9=t.flatMap a9):s=t:=by
 induction s generalizing t with
 | nil=>cases t<;>simp_all [a9]
 | cons i s d=>
   cases t with
   | nil=>simp [a9] at eq
   | cons j t=>
     simp [a9] at eq
     let e:i=j:=by have:=eq.1;unfold a2 at this;omega
     rw [e,d eq.2.2]
lemma a6o (s:W) (i j:ℕ):a0 (a9 i++a9 j) (s.flatMap a9)=(a0 [i,j] s).flatMap a9:=by
 induction s with
 | nil=>rfl
 | cons a s u=>
   by_cases h:a=i∨a=j
   · grind [a9,a0,U0,f3]
   · let v:a≠i∧a≠j:=by simpa using h
     let k:∀b∈a9 a,b∉a9 i++a9 j:=by
       intro b m n
       simp [a9,or_false] at m n
       unfold a2 a7 at m n
       omega
     let o:a0 [i,j] (a::s)=a0 [i,j] s:=by simp [a0,h]
     simp [f3,(cC _ _ k),u,o]
lemma wq {d:J aP} (h:(d.flatMap l8).Nodup) (i j) (k:i≠j):a0 (a9 i++a9 j) (n1 d)=[a2 i,a7 i,a2 j,a7 j,a2 i,a7 i,a2 j,a7 j]↔aP.pair i j∈d:=by
 unfold n1
 rw [a6o,←b44 h i j k]
 change _=[i,j,i,j].flatMap a9↔_
 exact⟨c1v,Φ (List.flatMap a9)⟩
end B4
end
section
namespace K4
open B8 D2 C8 B5
inductive Cmd (g:ℕ) | right | left | iQ (v:F g)
structure eS (g:ℕ) where
 tape:ℕ→F g
 pos:ℕ
def eS.c6 (ru:eS g) (M:a6 g q):r4 g q:=⟨ru.tape,ru.pos,M.c6⟩
def write (a1:F g) (d:Cmd g) (a:F g):=
 match d with
 | .iQ v=>if a=a1∨v=a1 then a else v
 | _=>a
def iD (a1:F g) (d:Cmd g) (a:F g):dk:=
 match d with
 | .left=>if a=a1 then .stay else .left
 | _=>.right
def mH (a1:F g) (d:Cmd g) (ru:eS g):eS g:=
 let a:=ru.tape ru.pos
 ⟨y3 ru.tape ru.pos (write a1 d a),jS (iD a1 d a) ru.pos⟩
lemma b1k (a1:F g) (d a):write a1 d a=a1↔a=a1:=by
 cases d<;>simp [write]
 split<;>simp_all
lemma b5a (a1:F g) (d):iD a1 d a1≠.left:=by
 cases d<;>simp [iD]
def iL (s:F q):F (q+1):=⟨s.val,by have:=s.isLt;omega⟩
def head (q):F (q+1):=⟨q,by omega⟩
def vR (i:wZ (F g) (F q)):wZ (F g) (F (q+1)):=⟨iL i.state,i.bH,i.aI⟩
def push (M : a6 g q) (d : Cmd g) : a6 g (q+1) where
  c7 := M.c7
  blank := M.blank
  bS := M.bS
  c6 := head q
  l5 s a := if h : s.val < q then (M.l5 ⟨s.val,h⟩ a).map vR
    else some ⟨iL M.c6,write M.c7 d a,iD M.c7 d a⟩
  ox := by
    intro s a i eq
    split at eq
    next h =>
      cases e : M.l5 ⟨s.val,h⟩ a with
      | none => simp [e] at eq
      | some j => rw [e] at eq; change some (vR j) = some i at eq; obtain rfl := W7 eq; exact M.ox _ _ _ e
    next =>
      simp at eq
      subst i; exact b1k ..
  dw := by
    intro s i eq
    split at eq
    next h =>
      cases e : M.l5 ⟨s.val,h⟩ M.c7 with
      | none => simp [e] at eq
      | some j => rw [e] at eq; change some (vR j) = some i at eq; obtain rfl := W7 eq; exact M.dw _ _ e
    next =>
      simp at eq
      subst i; exact b5a M.c7 d
def jf (c:r4 g q):r4 g (q+1):=⟨c.tape,c.pos,iL c.state⟩
lemma a5h (M : a6 g q) (d s a) :
    (push M d).l5 (iL s) a = (M.l5 s a).map vR := by
  simp [push,iL,s.isLt]
lemma a5q (M : a6 g q) (d a) :
    (push M d).l5 (head q) a = some ⟨iL M.c6,write M.c7 d a,iD M.c7 d a⟩ := by
  simp [push,head]
lemma c3o (M:a6 g q) (d c):jZ (push M d) (jf c)=jf (jZ M c):=by
 cases c with
 | mk tape pos s=>
   cases h:M.l5 s (tape pos)<;>simp [jZ,f7,jf,a5h,h,vR]
lemma b0z (M : a6 g q) (d) (e : eS g) (t) :
    l6 (push M d) (e.c6 (push M d)) (t+1)=
      jf (l6 M ((mH M.c7 d e).c6 M) t) := by
  induction t with
  | zero =>
    change jZ (push M d) ⟨e.tape,e.pos,head q⟩=_
    simp [jZ,f7,a5q,l6,jf,mH,eS.c6]
  | succ t h => rw [l6,h,c3o,l6]
lemma c2r (M:a6 g q) (d) (e:eS g):a75 (push M d) (e.c6 (push M d))↔a75 M ((mH M.c7 d e).c6 M):=by
 constructor
 · rintro⟨t,fin⟩
   cases t with
   | zero=>
     change (push M d).l5 (head q) (e.tape e.pos)=none at fin
     simp [a5q] at fin
   | succ t=>
     refine⟨t,?_⟩
     rw [b0z] at fin
     simp [f7,jf,a5h,Option.map_eq_none_iff] at fin
     exact fin
 · rintro⟨t,fin⟩
   refine⟨t+1,?_⟩
   rw [b0z]
   simpa [f7,jf,a5h,Option.map_eq_none_iff] using fin
def lU (M:a6 g q):J (Cmd g)→(s:ℕ)×a6 g s
 | []=>⟨q,M⟩
 | c::cs=>let N:=lU M cs;⟨N.1+1,push N.2 c⟩
lemma qS (M:a6 g q) (d):(lU M d).2.c7=M.c7:=by
 induction d with
 | nil=>rfl
 | cons c d h=>exact h
lemma a47 (M : a6 g q) (d) : (lU M d).2.blank = M.blank := by
  induction d with
  | nil => rfl
  | cons c d h => exact h
def ki (a1:F g) (d:J (Cmd g)) (e:eS g):=d.foldl (fun z c=>mH a1 c z) e
lemma b5m (M:a6 g q) (d) (e:eS g):a75 (lU M d).2 (e.c6 (lU M d).2)↔a75 M ((ki M.c7 d e).c6 M):=by
 induction d generalizing e with
 | nil=>rfl
 | cons c d h=>
   exact (c2r (lU M d).2 c e).trans (by rw [qS];exact h _)
end K4
end
section
namespace F7
open B8 D2 B5 C8
def left (r) (s:F q):F (q+r):=⟨s.val,by have:=s.isLt;omega⟩
def right (q) (s:F r):F (q+r):=⟨q+s.val,by have:=s.isLt;omega⟩
def a1m (f:F q→F r) (i:wZ (F g) (F q)):wZ (F g) (F r):=⟨f i.state,i.bH,i.aI⟩
def hN (f:F q→F r) (c:r4 g q):r4 g r:=⟨c.tape,c.pos,f c.state⟩
def tW (W:a6 g q) (D:a6 g r) (s:F (q+r)) (a:F g):Option (wZ (F g) (F (q+r))):=
 if h:s.val < q then
   match W.l5 ⟨s.val,h⟩ a with
   | some i=>some (a1m (left r) i)
   | none=>some ⟨right q D.c6,a,.stay⟩
 else (D.l5 ⟨s.val-q,by have:=s.isLt;omega⟩ a).map (a1m (right q))
lemma rP (W:a6 g q) (D:a6 g r) (s a):tW W D (left r s) a=match W.l5 s a with
 | some i=>some (a1m (left r) i)
 | none=>some ⟨right q D.c6,a,.stay⟩:=by simp [tW,left,s.isLt]
lemma pk (W) (D:a6 g r) (s a):tW W D (right q s) a=(D.l5 s a).map (a1m (right q)):=by
 let h:¬q+s.val < q:=by omega
 simp [tW,right,h]
def jC (W : a6 g q) (D : a6 g r) (a1 : W.c7 = D.c7) : a6 g (q+r) where
  c7 := W.c7
  blank := W.blank
  bS := W.bS
  c6 := left r W.c6
  l5 := tW W D
  ox := by
    intro s a i eq
    by_cases h : s.val < q
    · let j : F q := ⟨s.val,h⟩
      let e : s = left r j := rfl
      rw [e,rP] at eq
      cases d : W.l5 j a with
      | none => rw [d] at eq; obtain rfl := W7 eq; rfl
      | some z => rw [d] at eq; obtain rfl := W7 eq; exact W.ox _ _ _ d
    · let j : F r := ⟨s.val-q,by have := s.isLt; omega⟩
      let e : s = right q j := A15 (by dsimp [j,right]; omega)
      rw [e,pk] at eq
      cases d : D.l5 j a with
      | none => simp [d] at eq
      | some z =>
        rw [d] at eq; obtain rfl := W7 eq
        exact a1 ▸ D.ox _ _ _ d
  dw := by
    intro s i eq
    by_cases h : s.val < q
    · let j : F q := ⟨s.val,h⟩
      let e : s = left r j := rfl
      rw [e,rP] at eq
      cases d : W.l5 j W.c7 with
      | none => rw [d] at eq; obtain rfl := W7 eq; exact dk.noConfusion
      | some z => rw [d] at eq; obtain rfl := W7 eq; exact W.dw _ _ d
    · let j : F r := ⟨s.val-q,by have := s.isLt; omega⟩
      let e : s = right q j := A15 (by dsimp [j,right]; omega)
      rw [e,pk,a1] at eq
      cases d : D.l5 j D.c7 with
      | none => simp [d] at eq
      | some z => rw [d] at eq; obtain rfl := W7 eq; exact D.dw _ _ d
def jW (W : a6 g q) (D : a6 g r) (a1) (A : d6 W) : d6 (jC W D a1) :=
  ⟨A.c5,A.a8f,A.ink,A.e0⟩
def out (q) (tw:F r→Z) (s:F (q+r)):Z:=
 if h:s.val < q then false else tw ⟨s.val-q,by have:=s.isLt;omega⟩
lemma c11 (q) (tw:F r→Z) (s):out q tw (right q s)=tw s:=by
 let h:¬q+s.val < q:=by omega
 simp [out,right,h]
lemma c0f (W : a6 g q) (D a1 c)
    (hR : f7 W c≠none) :
    jZ (jC W D a1) (hN (left r) c) = hN (left r) (jZ W c) := by
  cases c with
  | mk tape pos s =>
    cases e : W.l5 s (tape pos) with
    | none => exact False.elim (hR e)
    | some i => simp [jZ,f7,jC,hN,rP,e,a1m]
lemma a9d (W : a6 g q) (D : a6 g r) (a1) (c : r4 g q)
    (halt : f7 W c = none) :
    jZ (jC W D a1) (hN (left r) c) = hN (right q) ⟨c.tape,c.pos,D.c6⟩ := by simp_all [jZ, f7, jC, hN, rP, od, jS]
lemma sH (W) (D : a6 g r) (a1 c) :
    jZ (jC W D a1) (hN (right q) c) = hN (right q) (jZ D c) := by
  cases c with
  | mk tape pos s => cases e : D.l5 s (tape pos) <;> simp [jZ,f7,jC,hN,pk,e,a1m]
lemma b1s (W : a6 g q) (D : a6 g r) (a1) (c : r4 g q) (t)
    (aG : ∀ j, j < t → f7 W (l6 W c j)≠none) :
    l6 (jC W D a1) (hN (left r) c) t = hN (left r) (l6 W c t) := by
  induction t with
  | zero => rfl
  | succ t d =>
    rw [l6,d (fun j h => aG j (by omega)),c0f _ _ _ _ (aG t (by omega)),l6]
lemma a8o (W : a6 g q) (D : a6 g r) (a1) (c : r4 g r) (t) :
    l6 (jC W D a1) (hN (right q) c) t = hN (right q) (l6 D c t) := by induction t <;> grind [l6, sH]
lemma a62 (M : a6 g q) (c : r4 g q) (t k) :
    l6 M c (t+k) = l6 M (l6 M c t) k := by
  induction k with
  | zero => rfl
  | succ k d => exact Φ (jZ M) d
lemma c2q (P:ℕ→Prop) (t) (gI:P t):∃j,P j∧∀i,i < j→¬P i:=by
 induction t using Nat.strongRecOn with
 | ind t m=>
   by_cases h:∃j,j < t∧P j
   · let ⟨j,k,d⟩:=h;exact m j k d
   · exact⟨t,gI,fun i k d=>h ⟨i,k,d⟩⟩
def qI (W : a6 g q) (A : d6 W) (x : J Z) (D : a6 g r)
    (B : d6 D) (y : J Z) : Prop :=
  ∃ t, let c := l6 W (q2 W A x) t
       f7 W c = none ∧ c.pos = 0 ∧ c.tape = s8 D B y
def pN (D : a6 g q) (B : d6 D) (tw : F q → Z) (y : J Z) (v : Z) : Prop :=
  ∃ t, let c := l6 D (q2 D B y) t
       f7 D c = none ∧ tw c.state = v
lemma a9h (W : a6 g q) (D : a6 g r) (a1 : W.c7 = D.c7)
    (A : d6 W) (B : d6 D) (tw : F r → Z) {x y v}
    (d : qI W A x D B y) (u : pN D B tw y v) :
    pN (jC W D a1) (jW W D a1 A) (out q tw) x v := by
  let ⟨t,w,pos,tape⟩ := d
  let ⟨k,eo,h⟩ := u
  let c := q2 W A x
  let C := jC W D a1
  let ⟨j,z,aG⟩ := c2q (fun i => f7 W (l6 W c i) = none) t w
  let eq : l6 W c j = l6 W c t := a2p W c z w
  let ru : (⟨(l6 W c j).tape,(l6 W c j).pos,D.c6⟩ : r4 g r) = q2 D B y := by
    rw [eq]; change (⟨(l6 W (q2 W A x) t).tape,(l6 W (q2 W A x) t).pos,D.c6⟩ : r4 g r) = _
    rw [pos,tape]; rfl
  let m := q2 C (jW W D a1 A) x
  let o : m = hN (left r) c := rfl
  let c6 : l6 C m (j+1) = hN (right q) (q2 D B y) := by
    rw [o,l6,b1s _ _ _ _ _ aG,a9d _ _ _ _ z,ru]
  let c37 : l6 C m (j+1+k) = hN (right q) (l6 D (q2 D B y) k) := by
    rw [a62,c6,a8o]
  refine ⟨j+1+k,?_⟩
  rw [c37]
  constructor
  · simpa [f7,C,jC,hN,pk,Option.map_eq_none_iff] using eo
  · exact (c11 ..).trans h
end F7
end
section
open A2 A7
open F9
noncomputable def gf (r:ℕ) (d:r0→Prop) (a1:k0) (u:W) (x y:ℕ):=
 k6 u (u6 r d a1 u x y)
lemma a7u {r m a1 T} (η:A0.g7 r T) (u:W) (ε:A1.g7 r u) (x y:ℕ) (flip:w3 r m u x y) (i0:cX r m a1 u x y) (h:ℕ→W) (val:ℕ→A0.Q (d9 r m a1) T) (κ:∀a∈gf r m a1 u x y,A0.j4 (d9 r m a1) T (h a)=val a) (hR:A0.eval (d9 r m a1) η val (gf r m a1 u x y)≠A0.zero (d9 r m a1) T) (ι:j3) (c:k9) (b3:a4 r m a1 T (c.g1 r ι)) (q7 a7:Z) (θ:vL (u3 c q7) h x y):
   let a5:=u6 r m a1 u x y
   let v:=gf r m a1 u x y
   let d:=cK v h r
   let a:=z7 c q7 a7
   ∃o z l k,(o=x∨o=y)∧p4 v h r o a∧
     A0.nA (d9 r m a1) T z∧z=l++v.flatMap h++k∧
     a4 r m a1 z (c.g1 r ι)∧gO r m ι v h o c∧
     (d0 r u→a4 r m (fF d c) u ((hK d c).g1 r ι))∧
     ∀p:J bG,p.length≤6→aj r m a1 z a p→
       aj r m a1 u o (q5 d p)∧f9 o (q5 d p)=d (f9 a p)∧
       (q5 d p).length=p.length∧d (f9 a p)∈a5∧
       p4 v h r (d (f9 a p)) (f9 a p)∧p4 u h r (d (f9 a p)) (f9 a p):=by
 let a5:=u6 r m a1 u x y
 let v:=gf r m a1 u x y
 let e:=bD u a5
 let w:v.flatMap e=u:=eT u a5
 let ⟨υ,π,ξ,_⟩:=eD ε flip
 let pos:0 < r:=by omega
 let σ:x∈u:=U5.mp (π.symm▸pos)
 let φ:y∈u:=U5.mp (ξ.symm▸pos)
 let ⟨o,d2,ν⟩:=a3q c q7 a7 θ
 let m7:=b2m pos ε σ φ d2 i0
 let count:u.count o=r:=d2.elim (fun eq=>eq.symm▸π) (fun eq=>eq.symm▸ξ)
 let c6:p4 v h r o (z7 c q7 a7):=⟨(iY u a5 o ((m7 o (dj _ _)).1)).trans count,ν⟩
 let b9:A1.g7 r (v.flatMap e):=w.symm▸ε
 let m7':gn r m a1 (v.flatMap e) (fun a=>a∈a5) o 6:=w.symm▸m7
 obtain⟨z,l,k,k3,eq,ρ,ev,dT,ζ⟩:=
   fA η val v h κ hR ι c b3 q7 a7 o υ c6 (dV u a5) b9 m7'
 rw [w] at dT ζ
 exact⟨o,z,l,k,d2,c6,k3,eq,ρ,ev,dT,ζ⟩
end
section
open A2 A6.e6
open A8 (a5 mem_names ar kp)
noncomputable def jB (u:W) (t i:ℕ):W:=by
 classical
 exact (a5 u).filter (fun a=>decide (f2 u t i a))
lemma wQ {u t i a}:a∈jB u t i↔f2 u t i a:=by
 classical
 simp [jB,mem_names,and_iff_right_iff_imp]
 rintro⟨j,d⟩
 exact n0 _ _ (a,j) (d.subset (by simp))
def qU (r:ℕ) (d:r0→Prop) (a1:k0) (u:W) (x y K:ℕ):=
 ∀t,iF r d a1 u x y t→∀i,j2 i→(jB u t i).length≤K
def b2r:W:=[0,1,3,5,7,9,11]
lemma b0k (i):i∈b2r↔j2 i:=by simp [b2r,j2]
lemma yK (u:W) (F:ℕ→W) (K:ℕ) (b:∀t∈u,(F t).length≤K):(u.flatMap F).length≤u.length*K:=by induction u<;>grind [U0,Z1,A10,Nat.succ_mul]
noncomputable def next (r:ℕ) (d:r0→Prop) (a1:k0) (u:W) (x y t:ℕ):W:=by
 classical
 exact if iF r d a1 u x y t then b2r.flatMap (jB u t) else []
lemma b75 {r d a1 u x y K} (b9:qU r d a1 u x y K) (t:ℕ):(next r d a1 u x y t).length≤7*K:=by
 classical
 by_cases h:iF r d a1 u x y t
 · rw [next,if_pos h]
   exact yK b2r (jB u t) K (fun i k=>b9 t h i ((b0k i).mp k))
 · simp [next,h]
lemma b14 {r d a1 u x y t i a} (h:iF r d a1 u x y t) (r1:j2 i) (o:f2 u t i a):a∈next r d a1 u x y t:=by
 classical
 rw [next,if_pos h]
 exact U1.mpr ⟨i,(b0k i).mpr r1,wQ.mpr o⟩
def dR (D:ℕ):ℕ→ℕ | 0=>1 | j+1=>1+D*dR D j
def lT (F:ℕ→W):ℕ→ℕ→W
 | 0,t=>[t]
 | j+1,t=>t::(F t).flatMap (lT F j)
lemma c3b (F:ℕ→W) (j t:ℕ):t∈lT F j t:=by
 cases j<;>exact U3
lemma wL (F:ℕ→W) (D:ℕ) (bound:∀t,(F t).length≤D) (j t:ℕ):(lT F j t).length≤dR D j:=by
 induction j generalizing t with
 | zero=>simp [dR,lT]
 | succ j d=>
   let s:=yK (F t) (lT F j) (dR D j) (fun a _=>d a)
   let b:=A29 (dR D j) (bound t)
   simp only [dR,lT,A10];omega
lemma c60 {r d a1 u x y} (dM t : ℕ) (m : dM = x ∨ dM = y)
    (n j : ℕ) (v : n+j ≤ 6) (aE : eI r d a1 u dM t n)
    (p : J bG) (x9 : aj r d a1 u t p) (w : p.length ≤ j) :
    f9 t p ∈ lT (next r d a1 u x y) j t := by
  induction p generalizing t n j with
  | nil => exact c3b _ _ _
  | cons e p z =>
    let ⟨a,c⟩ := e
    cases j with
    | zero => simp at w
    | succ j =>
      let k : iF r d a1 u x y t :=
        m.elim (fun eq => .inl (eq ▸ gm aE (by omega))) (fun eq => .inr (eq ▸ gm aE (by omega)))
      let ⟨i,r1,gh⟩ := sn x9.1
      let cont := z a (n+1) j (by omega) (fO aE (qO c x9.1)) x9.2 (by simp_all)
      exact U6 _ (U1.mpr ⟨a,(b14 k r1 gh),cont⟩)
lemma a8e {r d a1 u x y K} (b9:qU r d a1 u x y K):(a5 (u6 r d a1 u x y)).length≤2*(1+7*K)*dR (7*K) 6:=by
 let F:=next r d a1 u x y
 let D:=7*K
 let h:=lT F 6 x++lT F 6 y
 let o1:=h++h.flatMap F
 have all (b) (hb:iF r d a1 u x y b):b∈h:=by
   have mem (s) (origin:s=x∨s=y) (jw:eI r d a1 u s b 6):b∈lT F 6 s:=by
     let ⟨p,ε,eq,v⟩:=jw
     exact eq▸c60 s s origin 0 6 (by decide) (dj s 0) p ε v
   exact X2.mpr (hb.imp (mem x (.inl rfl)) (mem y (.inr rfl)))
 have k (a) (ha:a∈a5 (u6 r d a1 u x y)):a∈o1:=by
   let ⟨_,m⟩:=cR.mp ((mem_names _ _).mp ha)
   unfold o1
   apply X2.mpr
   rcases m with b | ⟨t,i,eR,r1,gh⟩
   · exact .inl (all a b)
   · exact .inr (U1.mpr ⟨t,all t eR,b14 eR r1 gh⟩)
 have w (a):(F a).length≤D:=b75 b9 a
 let size:h.length≤2*dR D 6:=by
   let ζ:=wL F D w 6 x
   let by':=wL F D w 6 y
   dsimp only [h];rw [Z1];omega
 let z:=yK h F D (fun t _=>w t)
 let o:o1.length≤h.length*(1+D):=by
   dsimp only [o1];rw [Z1,Nat.mul_add,Nat.mul_one];omega
 simpa [D,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using (A03 (kp (ar _) k) (A03 o (A29 (1+D) size)))
lemma wm {r d a1 u x y} (b9:qU r d a1 u x y 4):(a5 (u6 r d a1 u x y)).length≤2*(1+28)*dR 28 6:=a8e b9
lemma b2g (u t i):¬f2 u t i t:=by
 intro gh
 let ⟨j,h⟩:=gh
 let mem:(t,i+1)∈e9 u:=h.mem (by simp)
 let b:=(kI (fun _=>0) u t (i+1) mem).2
 let ⟨l,fD,k,rW,aS,d⟩:=a5j u t i (by omega)
 let gh':f2 u t i t:=⟨j,h⟩
 rw [rW,←aS] at gh'
 exact d ((gd l fD k t t d).mp gh')
lemma a12 {r d a1 u x y t i} (i0:cX r d a1 u x y) (dT:A7.d0 r u) (v:iF r d a1 u x y t) (r1:j2 i) (m:4 < (jB u t i).length):∃o,a4 r d a1 u (i7 r t i (.x7 o)):=by
 classical
 let o:=(jB u t i).take 5
 have k (a) (z:a∈o):f2 u t i a:=
   wQ.mp ((List.take_sublist _ _).subset z)
 let nodup:o.Nodup:=
   (ar u).sublist (List.Sublist.trans (List.take_sublist _ _) Z0)
 let w:=W1.mpr ⟨fun h=>b2g u t i (k t h),nodup⟩
 refine⟨o,List.length_take_of_le (by omega),
   (E4.aN _).mpr
     (w.imp (fun ε=>A7.bT dT ε)),?_,True.intro⟩
 apply (oC _).mpr
 intro q mem
 obtain⟨a,z,rfl⟩:=U2.mp mem
 let gh:=k a z
 exact⟨i0 t v i r1 a gh,r1,gh⟩
lemma qp {r d a1 u x y} (i0:cX r d a1 u x y) (dT:A7.d0 r u) (none:∀t,iF r d a1 u x y t→∀i,j2 i→∀m,¬a4 r d a1 u (i7 r t i (.x7 m))):qU r d a1 u x y 4:=by
 intro t k i r1
 exact Nat.le_of_not_lt (fun h=>by
   let ⟨m,w⟩:=a12 i0 dT k r1 h
   exact none t k i r1 m w)
lemma pU {A:Type} (M:A8.q3 A) {r d a1} (f:A1.d7 ℕ) (l k:W) {x y:ℕ} (θ:f.p=[x]) (η:f.q=[y]) (b3:f.c4 r d (fun _ _=>False)) (b:Z) (b9:A1.g7 r (C5.d2 f l k b)) (a5y:qU r d a1 (C5.d2 f l k b) x y 4) (semantic:
     let m:=u6 r d a1 (C5.d2 f l k b) x y
     M.c4 (F9.k6 (C5.d2 f l k b) m)
       (F9.k6 (C5.d2 f l k (!b)) m)):
   let N:=2*(1+28)*dR 28 6
   A8.bG (fun u v=>M.c4 u v∧A8.jT u v≤N+r*N+1)
     (C5.d2 f l k b) (C5.d2 f l k (!b)):=by
 let u:=C5.d2 f l k b
 let m:=u6 r d a1 u x y
 let flip:w3 r d u x y:=⟨f,b,l,k,θ,η,b3,rfl⟩
 let ⟨σ,ι,μ,_⟩:=eD b9 flip
 let κ:x∈m:=cR.mpr
   ⟨U5.mp (ι.symm▸(by omega:0 < r)),.inl (.inl (dj x 6))⟩
 let ρ:y∈m:=cR.mpr
   ⟨U5.mp (μ.symm▸(by omega:0 < r)),.inl (.inr (dj y 6))⟩
 let k6:(a5 m).length≤2*(1+28)*dR 28 6:=wm a5y
 let o:=A17 r k6
 let ⟨U,V,L,R,h,w,π,ξ,ν,z,ζ⟩:=(P9.rL M f l k m κ ρ θ η b3 b b9 semantic)
 refine⟨U,V,L,R,h,?_,π,ξ,ν,z,ζ⟩
 rcases w with ⟨val,ε⟩|⟨val,ε⟩
 · exact .inl ⟨val,by omega⟩
 · exact .inr ⟨val,by omega⟩
end
section
namespace C1
open D0 A2 A0 A1 C5
open A7 B3 A8
def fB (r:ℕ):=A9.g2 (List.range 4) (4*r)
structure j8 (r:ℕ) (allow:r0→Prop) where
 pos:F (fB r).length
 b9:A1.g7 r ((fB r).get pos)
 dT:d0 r ((fB r).get pos)
 gS:aH ((fB r).get pos) r allow
def j8.T (i:j8 r allow):=(fB r).get i.pos
abbrev y8 (r:ℕ) (d:r0→Prop):=(i:j8 r d)→Q (o9 r) i.T
def k7 (r : ℕ) (d : r0 → Prop) : q3 (y8 r d) where
  op := fun x y i => mul (o9 r) i.b9 (x i) (y i)
  kJ := fun i => j4 (o9 r) i.T []
  fH := fun x y z => funext (fun i => mul_assoc (o9 r) i.b9 (x i) (y i) (z i))
  wE := fun x => funext (fun i => (df (o9 r) i.b9 (x i)).1)
  wD := fun x => funext (fun i => (df (o9 r) i.b9 (x i)).2)
lemma cD (f w) (i : j8 r allow) :
    (k7 r allow).eval f w i = eval (o9 r) i.b9 (fun x => f x i) w := by
  induction w with
  | nil => rfl
  | cons x h d => exact Φ (mul (o9 r) i.b9 (f x i)) d
lemma t0 {r d} (f:d7 ℕ) (l k x y) (h:f.p=[x]) (m:f.q=[y]) (b3:f.c4 r d (fun _ _=>False)):(k7 r d).c4 (d2 f l k false) (d2 f l k true):=by
 intro val
 funext i
 rw [cD,cD]
 exact a4z i.b9 i.dT i.gS f l k x y h m b3 _
end C1
end
section
namespace G0
open B4 B0
def bA (w y x:ℕ):=w*y+(if au y then w-1-x else x)
lemma vK {w x} (y) (d:x < w):(if au y then w-1-x else x) < w:=by split<;>omega
lemma pW {w y x z q} (k:x < w) (d:q < w) (eq:bA w y x=bA w z q):y=z∧x=q:=by
 let h:0 < w:=by omega
 let div:=Φ (· / w) eq
 simp [bA,Nat.mul_add_div h,Nat.div_eq_of_lt (vK y k),Nat.div_eq_of_lt (vK z d)] at div
 subst z
 simp [bA,Nat.add_left_cancel_iff] at eq
 split at eq<;>omega
lemma ek {w h y x} (o:y < h) (d:x < w):bA w y x < w*h:=by
 let k:=A17 w (show y+1≤h by omega)
 rw [Nat.mul_add,Nat.mul_one] at k
 let m:=vK y d
 unfold bA;omega
lemma qK {w h i} (k:i < w*h):∃y < h,∃x < w,bA w y x=i:=by
 let d:0 < w:=by
   cases w with
   | zero=>simp at k
   | succ=>omega
 let y:=i/w
 let j:=i%w
 let o:j < w:=A34 _ d
 let u:=Nat.mod_add_div i w
 let m:y < h:=by
   by_cases e:y < h
   · exact e
   · let mul:=A17 w (show h≤y by omega)
     change w*h≤w*(i/w) at mul
     omega
 refine⟨y,m,if au y then w-1-j else j,vK y o,?_⟩
 unfold bA
 by_cases e:au y=true
 · grind
 · simp [e]
   dsimp [y,j];omega
def dx (f:ℕ→ℕ) (c6:ℕ):ℕ→J aP
 | 0=>[]
 | 1=>[.single (f c6)]
 | n+2=>.pair (f c6) (f (c6+1))::dx f (c6+2) n
def wo (d:Z) (f:ℕ→ℕ) (size:ℕ):=
 if d then match size with
   | 0=>[]
   | k+1=>.single (f 0)::dx f 1 k
 else dx f 0 size
lemma a5i (f s n):(dx f s n).flatMap l8=(List.range' s n).map f:=by
 induction n using Nat.strongRecOn generalizing s with
 | ind n d=>
   cases n with
   | zero=>rfl
   | succ n=>cases n with
     | zero=>rfl
     | succ n=>
       simp [dx,l8,d n (by omega) (s+2),List.range'_succ]
lemma a6b (d f n):(wo d f n).flatMap l8=(List.range n).map f:=by
 cases d
 · simp [wo,a5i,List.range_eq_range']
 · cases n with
   | zero=>rfl
   | succ n=>simp [wo,l8,a5i,List.range_eq_range',List.range'_succ]
lemma b09 (f s n a b):aP.pair a b∈dx f s n↔∃k,k+1 < n∧k%2=0∧a=f (s+k)∧b=f (s+k+1):=by
 induction n using Nat.strongRecOn generalizing s with
 | ind n u=>
   cases n with
   | zero=>simp [dx]
   | succ n=>cases n with
     | zero=>simp [dx]
     | succ n=>
       simp [dx,aP.pair.injEq]
       rw [u n (by omega)]
       constructor
       · rintro (⟨d,h⟩|⟨k,v,m,d,h⟩)
         · exact⟨0,by omega,rfl,by simpa using d,by simpa using h⟩
         · exact⟨k+2,by omega,by omega,by simpa [Y4,X5,Z3] using d,
             by simpa [Y4,X5,Z3] using h⟩
       · rintro⟨k,v,m,d,h⟩
         by_cases e:k=0
         · subst k;exact .inl ⟨by simpa using d,by simpa using h⟩
         · let o:s+2+(k-2)=s+k:=by omega
           exact .inr ⟨k-2,by omega,by omega,by simpa [o] using d,by simpa [o] using h⟩
lemma b0p (d f size a b):aP.pair a b∈wo d f size↔∃k,k+1 < size∧au k=d∧a=f k∧b=f (k+1):=by
 cases d
 · simp [wo,b09]
   constructor
   · rintro⟨k,h,p,u,v⟩;exact⟨k,h,by simp [au,p],u,v⟩
   · rintro⟨k,h,p,u,v⟩;exact⟨k,h,by simp [au] at p;omega,u,v⟩
 · cases size with
   | zero=>simp [wo]
   | succ n=>
     simp [wo,reduceCtorEq,false_or,b09]
     constructor
     · rintro⟨k,h,p,u,v⟩
       refine⟨k+1,by omega,?_,?_,?_⟩
       · simp [au,show (k+1)%2=1 by omega]
       · simpa [X5] using u
       · simpa [Y4,X5,Z3] using v
     · rintro⟨k,h,p,u,v⟩;simp [au] at p
       exact⟨k-1,by omega,by omega,by simpa [show 1+(k-1)=k by omega] using u,
         by simpa [show 1+(k-1)=k by omega] using v⟩
def a00 (m n:ℕ) (d:Z) (f:ℕ→ℕ→ℕ):=
 (List.range m).flatMap fun z=>wo d (f z) n
lemma qc (m n d f):(a00 m n d f).flatMap l8=(List.range m).flatMap (fun z=>(List.range n).map (f z)):=by
 simp [a00,A01,a6b]
lemma zu (m n d f) (inj:∀z < m,∀x < n,∀t < m,∀j < n,f z x=f t j→z=t∧x=j):((a00 m n d f).flatMap l8).Nodup:=by
 rw [qc]
 apply List.pairwise_flatMap.mpr
 constructor
 · grind [List.pairwise_map,A09.imp_of_mem]
 · grind [A09.imp_of_mem]
def k5 (h w:ℕ) (d:Z):=a00 h w d (bA w)
def s5 (h w:ℕ) (d:Z):=a00 w h d (fun x y=>bA w y x)
lemma kC (h w d):((k5 h w d).flatMap l8).Nodup:=
 zu _ _ _ _ (fun _ _ _ k _ _ _ m eq=>pW k m eq)
lemma sT (h w d):((s5 h w d).flatMap l8).Nodup:=
 zu _ _ _ _ (fun _ k _ _ _ m _ _ eq=>And.symm (pW k m eq))
lemma kW (h w i d):i∈(k5 h w d).flatMap l8↔i < w*h:=by
 rw [k5,qc]
 constructor
 · intro m;obtain⟨y,o,v⟩:=U1.mp m
   obtain⟨x,k,rfl⟩:=U2.mp v
   exact ek (V9.mp o) (V9.mp k)
 · grind [qK]
lemma vE (h w i d):i∈(s5 h w d).flatMap l8↔i < w*h:=by
 rw [s5,qc]
 constructor
 · intro m;obtain⟨x,k,v⟩:=U1.mp m
   obtain⟨y,o,rfl⟩:=U2.mp v
   exact ek (V9.mp o) (V9.mp k)
 · intro u;obtain⟨y,o,x,k,eq⟩:=qK u
   exact U1.mpr ⟨x,V9.mpr k,U2.mpr ⟨y,V9.mpr o,eq⟩⟩
lemma sY (h w a b d):aP.pair a b∈k5 h w d↔∃y < h,∃x,x+1 < w∧au x=d∧a=bA w y x∧b=bA w y (x+1):=by
 simp [k5,a00,b0p]
lemma wR (h w a b d):aP.pair a b∈s5 h w d↔∃x < w,∃y,y+1 < h∧au y=d∧a=bA w y x∧b=bA w (y+1) x:=by
 simp [s5,a00,b0p]
def sg (t:ℕ):J aP:=
 .pair (t-1) 0::((List.range t).filter fun i=>0 < i&&i < t-1).map aP.single
lemma c0c (t a b):aP.pair a b∈sg t↔a=t-1∧b=0:=by
 simp [sg,U2]
lemma sL (d:J ℕ):(d.map aP.single).flatMap l8=d:=by induction d<;>grind [l8]
lemma b5p {t} (d:1 < t):((sg t).flatMap l8).Nodup:=by
 simp [sg,l8,sL]
 simp [show t-1≠0 by omega]
 exact List.Pairwise.filter _ A09
lemma b81 {t} (d:1 < t) (i):i∈(sg t).flatMap l8↔i < t:=by
 simp [sg,l8,sL]
 omega
end G0
end
section
namespace B4
open A6.e6
lemma ig {d:W} (h:d.Nodup) {a} (m:a∈d):d.count a=1:=by grind
lemma uA (d:J aP) (c):(t9 d).count c=2*(d.flatMap l8).count c:=by
 induction d with
 | nil=>rfl
 | cons b d h=>
   change ((l8 b++l8 b)++t9 d).count c=2*((l8 b)++d.flatMap l8).count c
   simp [h];omega
lemma jz (s:W) (c a) (fr:a=a2 c∨a=a7 c):(s.flatMap a9).count a=s.count c:=by
 induction s with
 | nil=>rfl
 | cons k s h=>
   simp [h]
   by_cases eq:k=c
   · grind [a9,a2,a7]
   · grind [U4,V7,a9,a2,a7]
lemma a7p {d aE fD w7 : W} {k} (z : d.Nodup)
    (aG : ∀ a∈d, aE.count a = k) (h : ∀ a∈d, fD.count a = 2) :
    ae (aE++fD++w7) (g9 (fun _=>k) (d++d)) ↔ a0 d fD = d++d := by
  let i1 (e : q4) := decide (e.1∈d ∧ k ≤ e.2 ∧ e.2 < k+2)
  let zero : ℕ → ℕ := fun _=>0
  let p : ℕ → ℕ := fun a=>aE.count a
  let q : ℕ → ℕ := fun a=>aE.count a+fD.count a
  let o : e9 (aE++fD++w7) = g9 zero aE ++ (g9 p fD ++ g9 q w7) := by
    simp only [T7,e9,w9]
    let e : c8 (fun _=>0) aE = p := by funext a; simp [c8,p]
    let f : c8 p fD = q := rfl
    rw [e,f]
  have none₁ : (g9 zero aE).filter i1=[] := by
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨a,i⟩ mem u
    let ⟨m,ζ,_⟩ := of_decide_eq_true u
    let yP := (eF zero aE mem).2
    change i < 0+aE.count a at yP
    have := aG a m; omega
  have none₂ : (g9 q w7).filter i1=[] := by
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨a,i⟩ mem u
    let ⟨m,_,ε⟩ := of_decide_eq_true u
    let yP := (eF q w7 mem).1
    change aE.count a+fD.count a ≤ i at yP
    have := aG a m; have := h a m; omega
  let b1 : (g9 p fD).filter i1 = g9 (fun _=>k) (a0 d fD) := by
    rw [wT d fD (fun _=>k) p (fun a m => (aG a m).s)]
    apply Y2
    rintro ⟨a,i⟩ mem
    by_cases m : a∈d
    · let yP := eF p fD mem
      change aE.count a ≤ i ∧ i < aE.count a+fD.count a at yP
      have := aG a m; have := h a m
      simp [i1,m,show k ≤ i by omega,show i < k+2 by omega]
    · simp [i1,m]
  let aW : (e9 (aE++fD++w7)).filter i1 = g9 (fun _=>k) (a0 d fD) := by
    simp only [o,Y5,none₁,none₂,b1,X8,W0]
  let b2u : (g9 (fun _=>k) (d++d)).filter i1 = g9 (fun _=>k) (d++d) := by
    apply Y9.mpr
    rintro ⟨x,i⟩ m
    let y : x∈d := by simpa using (n0 (fun _=>k) (d++d) _ m)
    let yP := eF (fun _=>k) (d++d) m
    simp only [U8,ig z y] at yP
    exact decide_eq_true ⟨y,yP.1,by omega⟩
  constructor
  · intro w
    let sub := w.filter i1
    rw [b2u,aW] at sub
    let m2 := sub.map Prod.fst
    simp only [gi] at m2
    let v : (a0 d fD).Perm (d++d) := by
      apply A08.mpr
      intro a
      by_cases m : a∈d
      · simp_all [a0]
      · grind [a0]
    exact (m2.eq_of_length v.length_eq.s).s
  · intro eq
    rw [←eq,←aW]
    exact Z0 ..
def a37 (i j k:ℕ):J q4:=
 [(a2 i,k),(a7 i,k),(a2 j,k),(a7 j,k),(a2 i,k+1),(a7 i,k+1),(a2 j,k+1),(a7 j,k+1)]
lemma xH {w:J aP} {aE w7:W} {i j k} (η:i≠j) (x:(w.flatMap l8).Nodup) (z:i∈w.flatMap l8) (θ:j∈w.flatMap l8) (d:∀a∈a9 i++a9 j,aE.count a=k):ae (aE++n1 w++w7) (a37 i j k)↔aP.pair i j∈w:=by
 let v:=a9 i++a9 j
 let h:a2 i≠a7 i∧a2 j≠a7 j∧a2 i≠a2 j∧a2 i≠a7 j∧
     a7 i≠a2 j∧a7 i≠a7 j:=by unfold a2 a7;omega
 let o:v.Nodup:=by simp [v,a9,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
 have u (a) (eY:a∈v):(n1 w).count a=2:=by
   let ε:(a=a2 i∨a=a7 i)∨(a=a2 j∨a=a7 j):=by
     simpa only [v,a9,X2,U4,V7,or_false] using eY
   rcases ε with ζ|y
   · rw [n1,jz _ i a ζ,uA,ig x z]
   · rw [n1,jz _ j a y,uA,ig x θ]
 let ev:g9 (fun _=>k) (v++v)=a37 i j k:=by
   rw [w9,qJ (fun _=>k) k v o (fun _ _=>rfl),qJ (c8 (fun _=>k) v) (k+1) v o (fun a m=>by simp [c8,ig o m])]
   rfl
 rw [←ev,a7p o d u]
 exact wq x i j η
lemma zK {r:ℕ} (μ:16≤r) (o:A2.r0→Prop) (a1:A2.k0) (y7:F 5) (x y:A2.r0) {w:J aP} {aE w7:W} {i j:ℕ} (ι:i≠j) (η:(w.flatMap l8).Nodup) (θ:i∈w.flatMap l8) (κ:j∈w.flatMap l8) (d:∀a∈a9 i++a9 j,aE.count a=3+2*y7.val):
   let a:A2.h7:=⟨a2 i,a7 i,x⟩
   let b:A2.h7:=⟨a2 j,a7 j,y⟩
   let H:=A2.a4 r o a1 (aE++n1 w++w7)
   H (A2.j5 y7.val a b)↔H (A2.e5 a)∧
     H (A2.e5 b)∧H (A2.o4 (a9 i) (a9 j))∧
     aP.pair i j∈w:=by
 dsimp only
 let v:=xH (w7:=w7) ι η θ κ d
 constructor
 · rintro⟨ε,ζ,u,z,_⟩
   exact⟨ε,ζ,u,v.mp z.2⟩
 · rintro⟨ε,ζ,u,k⟩
   refine⟨ε,ζ,u,⟨?_,v.mpr k⟩,True.intro⟩
   intro e m
   let ν:=y7.isLt
   simp [or_false] at m
   rcases m with h|h|h|h|h|h|h|h<;>rw [h]<;>dsimp<;>omega
end B4
end
section
namespace P0
open D2 B5 C8 B8
open F7
structure Emb (g h:ℕ) where
 jR:F g→F h
 gN:F h→F g
 c61:∀a,gN (jR a)=a
lemma Emb.inj (e:Emb g h) (a b):e.jR a=e.jR b↔a=b:=by
 constructor
 · intro eq;simpa [e.c61] using Φ e.gN eq
 · intro eq;rw [eq]
def a21 (e:Emb g h) (i:wZ (F g) (F q)):wZ (F h) (F q):=
 ⟨i.state,e.jR i.bH,i.aI⟩
def bD (M : a6 g q) (e : Emb g h) : a6 h q where
  c7 := e.jR M.c7
  blank := e.jR M.blank
  bS := fun k => M.bS ((e.inj ..).mp k)
  c6 := M.c6
  l5 s x := if x = e.jR (e.gN x) then (M.l5 s (e.gN x)).map (a21 e) else none
  ox := by
    intro s x i d
    split at d
    next right =>
      cases st : M.l5 s (e.gN x) with
      | none => simp [st] at d
      | some z =>
        rw [st] at d; obtain rfl := W7 d
        exact (e.inj ..).trans ((M.ox _ _ _ st).trans
          ⟨fun eq => right.trans (Φ e.jR eq), fun eq =>
            (e.inj ..).mp (right.s.trans eq)⟩)
    next => contradiction
  dw := by
    intro s i d
    simp only [e.c61,if_true] at d
    cases st : M.l5 s M.c7 with
    | none => simp [st] at d
    | some z =>
      rw [st] at d; obtain rfl := W7 d
      exact M.dw _ _ st
def a3p (M : a6 g q) (A : d6 M) (e : Emb g h) : d6 (bD M e) where
  c5 b := e.jR (A.c5 b)
  a8f b eq := A.a8f b ((e.inj ..).mp eq)
  ink b eq := A.ink b ((e.inj ..).mp eq)
  e0 eq := A.e0 ((e.inj ..).mp eq)
def b7a (e:Emb g h) (c:r4 g q):r4 h q:=⟨fun j=>e.jR (c.tape j),c.pos,c.state⟩
lemma a7z (M:a6 g q) (A:d6 M) (e:Emb g h) (w:J Z) (j):s8 (bD M e) (a3p M A e) w j=e.jR (s8 M A w j):=by cases j<;>grind [s8,bD,a3p]
lemma mK (M : a6 g q) (e : Emb g h) (c : r4 g q) :
    f7 (bD M e) (b7a e c) = (f7 M c).map (a21 e) := by
  simp [f7,bD,b7a,e.c61]
lemma c2t (M:a6 g q) (e:Emb g h) (c:r4 g q):jZ (bD M e) (b7a e c)=b7a e (jZ M c):=by
 unfold jZ;rw [mK]
 cases st:f7 M c with
 | none=>rfl
 | some z=>
   let tape:y3 (b7a e c).tape c.pos (e.jR z.bH)=fun j=>e.jR (y3 c.tape c.pos z.bH j):=by
     funext j;by_cases eq:j=c.pos<;>simp [b7a,y3,eq]
   exact Φ (fun f=>r4.mk f (jS z.aI c.pos) z.state) tape
lemma c03 (M : a6 g q) (A : d6 M) (e : Emb g h) (w t) :
    l6 (bD M e) (q2 (bD M e) (a3p M A e) w) t=
      b7a e (l6 M (q2 M A w) t) := by
  induction t with
  | zero =>
    exact Φ (fun f => r4.mk f 0 M.c6) (funext (a7z M A e w))
  | succ t d => simp [l6,d,c2t]
lemma b51 (M : a6 g q) (A : d6 M) (e : Emb g h) {tw w b}
    (out : pN M A tw w b) : pN (bD M e) (a3p M A e) tw w b := by
  let ⟨t,d,k⟩ := out
  refine ⟨t,?_⟩
  simp [c03]
  constructor
  · rw [mK,d]; rfl
  · exact k
def dO (M:a6 g q) (A:d6 M) (u1:ℕ) (a:F g):=
 if a=M.c7 then 0 else if a=M.blank then 1 else if a=A.c5 false then 2 else if a=A.c5 true then 3 else u1+a.val
def nN (M:a6 g q) (A:d6 M) (u1 y:ℕ):=
 if y=0 then M.c7 else if y=1 then M.blank else if y=2 then A.c5 false else if y=3 then A.c5 true
 else if h:y-u1 < g then (⟨y-u1,h⟩:F g) else M.blank
lemma c0k (M:a6 g q) (A:d6 M) (d:4≤u1) (k:u1+g≤h) (a:F g):dO M A u1 a < h:=by grind [dO]
lemma a4k (M:a6 g q) (A:d6 M) (h:4≤u1) (a:F g):nN M A u1 (dO M A u1 a)=a:=by
 unfold dO
 split
 next eq=>simp [nN,eq]
 next=>
   split
   next eq=>simp [nN,eq]
   next=>
     split
     next eq=>simp [nN,eq]
     next=>
       split
       next eq=>simp [nN,eq]
       next=>
         let zero:u1+a.val≠0:=by omega
         let one:u1+a.val≠1:=by omega
         let two:u1+a.val≠2:=by omega
         let d:u1+a.val≠3:=by omega
         simp [nN,one,two,d,a.isLt]<;>omega
def mG (M:a6 g q) (A:d6 M) (d:4≤u1) (k:u1+g≤h):Emb g h:=
 ⟨fun a=>⟨dO M A u1 a,c0k M A d k a⟩,fun a=>nN M A u1 a.val,a4k M A d⟩
@[simp] theorem mark_number (M:a6 g q) (A:d6 M) (u1):dO M A u1 M.c7=0:=by
 simp [dO]
@[simp] theorem blank_number (M:a6 g q) (A:d6 M) (u1):dO M A u1 M.blank=1:=by
 simp [dO,M.bS]
@[simp] theorem bit_number (M:a6 g q) (A:d6 M) (u1) (b:Z):dO M A u1 (A.c5 b)=if b then 3 else 2:=by
 cases b<;>simp [dO,A.a8f,A.ink,V2 A.e0]
end P0
end
section
open A2 A7 A6.e6
def dt (a b:ℕ):k0:=fun x y=>x=a∧y=b
lemma b1t (w:W) (a):(w.filter (· != a)).length+w.count a=w.length:=by induction w<;>grind
lemma pV {r} (k) (w:W) (b9:A1.g7 r w) (a5:∀x∈w,x < k):w.length≤k*r:=by
 induction k generalizing w with
 | zero=>cases w with
           | nil=>simp
           | cons x y=>exact False.elim (Nat.not_lt_zero _ (a5 x (by simp)))
 | succ k m=>
   let u:A1.g7 r (w.filter (· != k)):=
     fun x=>A03 (List.Sublist.count_le x Z0) (b9 x)
   let v:=m _ u (fun x o=>by
     let ⟨mem,p⟩:=W2.mp o
     let h:=a5 x mem
     let e:x≠k:=by simpa [bne_iff_ne] using p
     omega)
   let z:=b9 k
   let d:=b1t w k
   rw [Nat.succ_mul];omega
def fK (d:W) (a:ℕ):W:=if a∈d then [d.idxOf a] else []
lemma nM (d w:W):w.flatMap (fK d)=(a0 d w).map d.idxOf:=by induction w<;>grind [fK,a0]
lemma c4f (x y) (t:r0):(t.flatMap A1.v5).map (fun b=>if b then y else x)=t.flatMap (pair x y):=by induction t<;>grind [A1.v5,pair]
lemma oA (x y t b):A1.d7.bY x y t b=d5 x y t b:=by
 cases b<;>simp [A1.d7.bY,A1.d7.mo,A1.r2,A1.v5,d5,f6,pair,W9,c4f]
lemma a2m {r d u x y} (b9:A1.g7 r u) (flip:w3 r d u x y):∃b5 c5,a4 r d (m8 ⟨x,y,b5⟩) u (o5 ⟨x,y,b5⟩ c5):=by
 let ⟨_,_,_,v⟩:=eD b9 flip
 obtain⟨f,b,l,k,w,o,m,rfl⟩:=flip
 refine⟨f.b5,b,v,by change f.b5.length+16=r;have h:=m.1;omega,m.2.1,.inl ⟨rfl,rfl⟩,?_⟩
 let h:=f.kZ m b l k b9 x y (by simp [w]) (by simp [o])
 simpa [a0,oA] using h
end
section
namespace G0
open B0
def lD (w y x:ℕ):Prop:=if au y then x=0 else x+1=w
def c6j (w y x v z:ℕ):Prop:=
 (au y=false∧v=y∧z=x+1)∨
 (au y=true∧v=y∧z+1=x)∨
 (v=y+1∧z=x∧lD w y x)
lemma c3t (y):au (y+1)=!au y:=by grind [au]
lemma c47 (w):bA w 0 0=0:=by simp [bA,au]
lemma b9a {w y x} (h:x < w) (d:lD w y x):bA w y x+1=w*(y+1):=by grind [lD,bA,Nat.mul_add]
lemma c4o {w y x} (h:x < w) (d:lD w y x):bA w (y+1) x=bA w y x+1:=by grind [lD,bA,c3t]
lemma c46 {w h i} (bound:i+1 < w*h):∃y < h,∃x < w,∃v < h,∃z < w,bA w y x=i∧bA w v z=i+1∧c6j w y x v z:=by
 let ⟨y,o,x,m,eq⟩:=qK (show i < w*h by omega)
 refine⟨y,o,x,m,?_⟩
 by_cases b:lD w y x
 · let u:y+1 < h:=by
     by_cases k:y+1 < h
     · exact k
     · grind [b9a]
   exact⟨y+1,u,x,m,eq,(c4o m b).trans (Φ (·+1) eq),.inr (.inr ⟨rfl,rfl,b⟩)⟩
 · cases par:au y with
   | false=>
     simp [lD,par] at b
     refine⟨y,o,x+1,by omega,eq,?_,.inl ⟨par,rfl,rfl⟩⟩
     simp [bA,par] at eq ⊢;omega
   | true=>
     simp [lD,par] at b
     refine⟨y,o,x-1,by omega,eq,?_,.inr (.inl ⟨par,rfl,by omega⟩)⟩
     simp [bA,par] at eq ⊢;omega
lemma c22 {w h} (pos:0 < w*h):∃y < h,∃x < w,y+1=h∧lD w y x∧bA w y x=w*h-1:=by
 let k:0 < w:=by cases w with | zero=>simp at pos | succ=>omega
 let m:0 < h:=by cases h with | zero=>simp at pos | succ=>omega
 let y:=h-1
 let x:=if au y then 0 else w-1
 let d:x < w:=by dsimp [x];split<;>omega
 let b:lD w y x:=by cases p:au y<;>simp [lD,x,p]<;>omega
 let e:y+1=h:=by dsimp [y];omega
 let z:=b9a d b
 grind
def qL (w i:ℕ):=i/w
def a20 (w i:ℕ):=if au (qL w i) then w-1-(i%w) else i%w
lemma b12 {w y x} (m:x < w):qL w (bA w y x)=y∧a20 w (bA w y x)=x:=by
 let k:0 < w:=by omega
 let d:(if au y then w-1-x else x) < w:=by split<;>omega
 let h:qL w (bA w y x)=y:=by
   simp [qL,bA,Nat.mul_add_div k,Nat.div_eq_of_lt d]
 refine⟨h,?_⟩
 unfold a20
 rw [h]
 simp [bA,Nat.mod_eq_of_lt d]
 cases p:au y<;>simp<;>omega
def c3m (w:ℕ) (vD:ℕ→ℕ→J Z) (i:ℕ):=
 vD (qL w i) (a20 w i)
lemma c5i (vD) {w y x} (d:x < w):c3m w vD (bA w y x)=vD y x:=by simp [c3m,(b12 d).1,(b12 d).2]
end G0
end
section
namespace B4
open A6.e6
def u4 (w:W) (a k:ℕ):=∃k6:W,k6.length≤4∧
 ∀z,f2 w a k z→z∈k6
lemma c69 {α:Type} (a:α) (t l m:J α) (h:a∉l) (sub:(a::t).Sublist (l++m)):(a::t).Sublist m:=by induction l<;>grind
lemma ov (l m t : W) (a k z : ℕ) (c6 : l.count a ≤ k)
    (jq : k+1 < l.count a+m.count a) (gh : f2 (l++m++t) a k z) : z∈m := by
  let ⟨j,sub⟩ := gh
  unfold ae at sub
  rw [hP] at sub
  let o : (a,k)∉e9 l := by
    intro e; have := (eF (fun _=>0) l e).2
    omega
  let u : (a,k+1) ∉ g9 (fun x=>l.count x+m.count x) t := by
    intro e; have := (eF (fun x=>l.count x+m.count x) t e).1
    omega
  let y2 := c69 _ _ _ _ o sub
  let gN := y2.reverse
  simp [List.reverse_append,List.reverse_cons,List.reverse_nil] at gN
  let k6 := (c69 _ _ _ _ (by simpa using u : (a,k+1) ∉ (g9 (fun x=>l.count x+m.count x) t).reverse) gN).reverse
  let fD : [(a,k),(z,j),(a,k+1)].Sublist ((e9 m).map (xd (fun x=>l.count x))) := by simpa using k6
  let ⟨e,h,ev⟩ := U2.mp (fD.subset (by simp : (z,j)∈[(a,k),(z,j),(a,k+1)]))
  let d := Φ Prod.fst ev
  change e.1 = z at d
  rw [←d]; exact n0 (fun _=>0) m e h
lemma xw (l t:W) (c a k) (w8:a∈a9 c) (h:l.count a=0) (j6:k=0∨k=1):u4 (l++g8 c++t) a k:=by
 refine⟨a9 c,by simp [a9],?_⟩
 intro z gh
 let d:a2 c≠a7 c:=by simp [a2,a7]
 let count:(g8 c).count a=3:=by grind [a9,g8]
 let mem:=ov l (g8 c) t a k z (by omega) (by omega) gh
 simpa [g8,a9,or_assoc,or_left_comm,or_comm] using mem
lemma a8z (l t):n1 (l++t)=n1 l++n1 t:=by simp [n1,t9]
lemma a9a (b t):n1 (b::t)=(l8 b).flatMap a9++(l8 b).flatMap a9++n1 t:=by
 simp [n1,t9]
lemma c1y (x a c) (m:a∈a9 c) (n7:a∈a9 x):c=x:=by simp_all [a9,a2,a7];omega
lemma c1u (h:J aP) (a c) (w8:a∈a9 c) (m:a∈n1 h):c∈h.flatMap l8:=by
 let ⟨x,k,u⟩:=U1.mp m
 rw [(c1y _ _ _ w8 u)]
 let ⟨b,o,d⟩:=U1.mp k
 exact U1.mpr ⟨b,o,by simpa using d⟩
lemma wz {u:J aP} (w:(u.flatMap l8).Nodup) {l t:W} (c a k) (w8:a∈a9 c) (h:c∈u.flatMap l8) (aS:l.count a=k):u4 (l++n1 u++t) a k:=by
 let ⟨b,o,d⟩:=U1.mp h
 let ⟨aE,w7,e⟩:=List.append_of_mem o
 subst u
 simp at w
 let y:=(List.pairwise_append.mp w).2.2
 let m:a∉n1 aE:=by
   intro x
   exact y c (c1u aE a c w8 x) c (Z8 _ d) rfl
 let a5:=(l8 b).flatMap a9
 let v:a∈a5:=U1.mpr ⟨c,d,w8⟩
 let size:a5.length≤4:=by cases b<;>simp [a5,l8,a9]
 let k1:=U5.mpr v
 let rW:l++n1 (aE++b::w7)++t=(l++n1 aE)++(a5++a5)++(n1 w7++t):=by
   rw [a8z,a9a];simp [a5]
 let left:(l++n1 aE).count a=k:=by simp [U7.mpr m,aS]
 refine⟨a5,size,?_⟩
 intro z gh
 rw [rW] at gh
 let gI:=ov (l++n1 aE) (a5++a5) (n1 w7++t) a k z
   (by omega) (by simp at left ⊢;omega) gh
 simpa using gI
end B4
end
section
namespace P1
open D2 C8 B5 B8
open F7
def eR (M : a6 g q) (c d : r4 g q) := ∃ t, l6 M c t = d
lemma trans {M:a6 g q} {a b c} (h:eR M a b) (k:eR M b c):eR M a c:=by
 obtain⟨u,rfl⟩:=h;obtain⟨v,d⟩:=k
 exact⟨u+v,by rw [a62,d]⟩
lemma single {M:a6 g q} {c d} (h:jZ M c=d):eR M c d:=⟨1,h⟩
end P1
end
section
namespace N4
open D2 B5 C8 B8
open F7 P0
def ic (W:a6 g q) (O:d6 W) (h:ℕ):Emb g (4+g+h):=
 mG W O (u1:=4) (by decide) (by omega)
def ir (g:ℕ) (D:a6 h r) (B:d6 D):Emb h (4+g+h):=
 mG D B (u1:=4+g) (by omega) (by omega)
lemma wS (W:a6 g q) (O:d6 W) (D:a6 h r) (B:d6 D):(bD W (ic W O h)).c7=(bD D (ir g D B)).c7:=by
 apply A15
 exact (mark_number W O 4).trans (mark_number D B (4+g)).s
lemma b4p (W:a6 g q) (O:d6 W) (D:a6 h r) (B:d6 D) (w:J Z):(fun j=>(ic W O h).jR (s8 W O w j))=s8 (bD D (ir g D B)) (a3p D B (ir g D B)) w:=by
 funext j;rw [a7z];apply A15
 cases j with
 | zero=>exact (mark_number W O 4).trans (mark_number D B (4+g)).s
 | succ j=>
   cases eq:w[j]? with
   | none=>simpa [s8,eq,Option.elim_none,ic,ir,mG] using
       (blank_number W O 4).trans (blank_number D B (4+g)).s
   | some b=>simpa [s8,eq,Option.elim_some,ic,ir,mG] using
       (bit_number W O 4 b).trans (bit_number D B (4+g) b).s
def vp (W:a6 g q) (O:d6 W) (D:a6 h r) (B:d6 D):a6 (4+g+h) (q+r):=
 jC (bD W (ic W O h)) (bD D (ir g D B)) (wS W O D B)
def c30 (W:a6 g q) (A O:d6 W) (D:a6 h r) (B:d6 D):d6 (vp W O D B):=
 F7.jW _ _ _ (a3p W A (ic W O h))
lemma a1q (W : a6 g q) (A O : d6 W) (D : a6 h r) (B : d6 D) {x y}
    (d : qI W A x W O y) :
    qI (bD W (ic W O h)) (a3p W A (ic W O h)) x
      (bD D (ir g D B)) (a3p D B (ir g D B)) y := by
  let ⟨t,eo,pos,tape⟩ := d
  refine ⟨t,?_⟩
  simp [c03]
  constructor
  · rw [mK,eo]; rfl
  · refine ⟨pos,?_⟩
    change (fun j => (ic W O h).jR ((l6 W (q2 W A x) t).tape j)) = _
    rw [tape]; exact b4p W O D B y
lemma a1d (W:a6 g q) (A O:d6 W) (D:a6 h r) (B:d6 D) (tw:F r→Z) {x y b} (k:qI W A x W O y) (d:pN D B tw y b):pN (vp W O D B) (c30 W A O D B) (out q tw) x b:=
 a9h _ _ (wS W O D B) _ _ tw
  (a1q W A O D B k) (b51 D B (ir g D B) d)
end N4
end
section
open A2
open A7
open F2 A6.e6
abbrev c9:k0:=fun _ _=>False
lemma a1k {r d a1 u v} (k:A1.y4 r d c9 u v) (t p) (w:aj r d a1 v t p):aj r d a1 u t p:=by
 have h:aj r d c9 v t p:=hA t p w
 apply hA (a1:=c9) t p
 clear w
 induction p generalizing t with
 | nil=>trivial
 | cons o tail m=>exact⟨(bj k _).mpr h.1,m _ h.2⟩
lemma td {r d a1 u v x y} (k3:A0.m5 (A1.y4 r d c9) u v) (ζ:cX r d a1 u x y):cX r d a1 v x y:=by
 apply k3.y0 ζ
 intro w z m iL t jw i r1 b gh
 have k {s} (h:eI r d a1 z s t 6):eI r d a1 w s t 6:=by
   let ⟨p,ε,η,o⟩:=h
   exact⟨p,a1k m s p ε,η,o⟩
 exact (m.count_eq b).symm.trans (iL t (jw.imp k k) i r1 b ((m.vo t i b r1).mpr gh))
end
section
namespace C0
open A2 J0 C9
open F2 A6.e6
open A8 (q3)
def m2 (r:ℕ):=A9.g2 (List.range 14) (14*r)
def s7 (a b c d:ℕ) (x y:ℕ):=(x=a∧y=b)∨(x=c∧y=d)
structure j8 (r:ℕ) (allow:r0→Prop) (ts:j3) where
 num:F (m2 r).length
 a:F 14
 b:F 14
 c:F 14
 d:F 14
 b9:A1.g7 r ((m2 r).get num)
 gS:∃e:a3,e.a.a2=a.val∧e.a.a7=b.val∧
   e.b.a2=c.val∧e.b.a7=d.val∧
   (∀x:ℕ,x∈(m2 r).get num↔x∈a5 ts e)∧
   a4 r allow (s7 a b c d) ((m2 r).get num) (e.g1 ts)
def j8.T (i : j8 r allow ts) := (m2 r).get i.num
def j8.R (i : j8 r allow ts) := d9 r allow (s7 i.a i.b i.c i.d)
abbrev y8 (r : ℕ) (d : r0 → Prop) (h : j3) :=
  (i : j8 r d h) → A0.Q i.R i.T
def k7 (r : ℕ) (d : r0 → Prop) (h : j3) : q3 (y8 r d h) where
  op := fun u v i => A0.mul i.R i.b9 (u i) (v i)
  kJ := fun i => A0.j4 i.R i.T []
  fH := fun u v w => funext (fun i => A0.mul_assoc i.R i.b9 (u i) (v i) (w i))
  wE := fun u => funext (fun i => (A0.df i.R i.b9 (u i)).1)
  wD := fun u => funext (fun i => (A0.df i.R i.b9 (u i)).2)
lemma aW {r d k u w} (b3 : (k7 r d k).c4 u w)
    (i : j8 r d k) (h : ℕ → W) :
    A0.j4 i.R i.T (u.flatMap h) = A0.j4 i.R i.T (w.flatMap h) := by
  let val : ℕ → y8 r d k := fun x j => A0.j4 j.R j.T (h x)
  have comp (z : W) : (k7 r d k).eval val z i = A0.j4 i.R i.T (z.flatMap h) := by
    induction z with
    | nil => rfl
    | cons a z m =>
      change A0.mul i.R i.b9 (val a i) _ = _
      rw [m]; rfl
  exact (comp u).symm.trans ((congrFun (b3 val) i).trans (comp w))
lemma b90 (f : ℕ → ℕ) (d : j3) (e : a3) :
    a5 d (bX f e) = (a5 d e).map f := by
  cases rr : d.right e.a.b5 <;> cases dd : d.f4 e.a.b5 <;>
    cases ll : d.left e.a.b5 <;> cases uu : d.iH e.a.b5 <;>
    simp [a5,i4,cF,bX,e8,a9,rr,dd,ll,uu]
lemma pE {r o a1 ts u w} (b9 : A1.g7 r u)
    (b3 : (k7 r o ts).c4 u w) (e : a3)
    (μ : a4 r o a1 u (e.g1 ts)) :
    a0 [e.a.a2,e.a.a7] u = a0 [e.a.a2,e.a.a7] w ∧
    a0 [e.b.a2,e.b.a7] u = a0 [e.b.a2,e.b.a7] w := by
  let m := a5 ts e
  let T := a0l ts e u
  let f := m.idxOf
  let ⟨σ,ζ,c0t⟩ := a84 b9 ts e μ
  let υ : 0 < r := by have h : e.a.b5.length + 16 = r := μ.1.2.1; omega
  have ε (x : ℕ) : x ∈ T ↔ x ∈ a5 ts (bX f e) := by
    rw [b90]
    constructor
    · intro h; obtain ⟨z,ι,rfl⟩ := U2.mp h
      exact W4 (q6 ι)
    · intro h; obtain ⟨z,ι,rfl⟩ := U2.mp h
      apply W4
      apply U5.mp
      change 0 < (a0 m u).count z
      rw [D3.w5 m u z ι,hQ b9 ts e μ ι]
      exact υ
  have η (a : ℕ) (h : a ∈ m) : f a < 14 :=
    A14 (X6 h) (a3i ts e)
  let ν := o1 (ts := ts) (e := e) .a8 e.a.a2 (by simp [a9])
  let ξ := o1 (ts := ts) (e := e) .a8 e.a.a7 (by simp [a9])
  let ρ := o1 (ts := ts) (e := e) .cg e.b.a2 (by simp [a9])
  let π := o1 (ts := ts) (e := e) .cg e.b.a7 (by simp [a9])
  let a : F 14 := ⟨_,η _ ν⟩
  let b : F 14 := ⟨_,η _ ξ⟩
  let c : F 14 := ⟨_,η _ ρ⟩
  let d : F 14 := ⟨_,η _ π⟩
  have θ (x : ℕ) (h : x ∈ T) := (ζ x h).1
  let ⟨j,eq⟩ := List.get_of_mem (A9.o1 (List.range 14) _ T
    (pV _ T σ θ) (fun x h => V9.mpr (θ x h)))
  let i : j8 r o ts := ⟨j,a,b,c,d,eq.symm ▸ σ,bX f e,rfl,rfl,rfl,rfl,
    eq.symm ▸ ε,eq.symm ▸ c0t⟩
  let comp := aW b3 i (fK m)
  rw [nM,nM] at comp
  let v : T = i.T := eq.symm
  change A0.j4 i.R i.T T = _ at comp
  rw [v] at comp
  let o6 : A0.cM i.R i.T i.T := ⟨_,.refl _,[],[],by simp⟩
  let k3 := ((A0.aJ i.R o6).mp comp).2
  have eT (x y : ℕ) (hx : x ∈ m) (hy : y ∈ m) (markPair : s7 a b c d (f x) (f y)) :
      a0 [x,y] u = a0 [x,y] w := by
    let κ := k3.y0 (P := fun z => a0 [f x,f y] i.T = a0 [f x,f y] z) rfl
      (fun τ iL => iL.trans (τ.pJ _ _ markPair))
    rw [← v] at κ
    change a0 [m.idxOf x,m.idxOf y] ((a0 m u).map m.idxOf) = _ at κ
    rw [← gG m u hx hy,← gG m w hx hy] at κ
    have k (z : W) (j : ℕ) (mem : j ∈ a0 [x,y] z) : j ∈ m := by
      rcases (by simpa using q6 mem : j = x ∨ j = y) with rfl|rfl <;> assumption
    simpa [fN (k u),fN (k w)] using Φ (List.map (decode m)) κ
  exact ⟨eT _ _ ν ξ (.inl ⟨rfl,rfl⟩),eT _ _ ρ π (.inr ⟨rfl,rfl⟩)⟩
end C0
end
section
namespace H2
open B4 G0
def cG (h w:ℕ):ℕ→J aP
 | 0=>k5 h w false
 | 1=>k5 h w true
 | 2=>s5 h w false
 | 3=>s5 h w true
 | _+4=>sg (w*h)
def aZ (h w n:ℕ):=
 (List.range n).flatMap fun k=>n1 (cG h w k)
def oB (t:ℕ) (b5:ℕ→J Z) (k:ℕ):=
 (List.range t).flatMap (c3 fun i=>(b5 i)[k]?.getD false)
def fG (h w:ℕ):=(List.range h).flatMap fun y=>(List.range w).map (bA w y)
def lE (h w k:ℕ) (b5:ℕ→J Z):W:=
 (List.range k).flatMap (oB (w*h) b5)++(fG h w).flatMap a9
def b1 (h w k:ℕ) (b5:ℕ→J Z):W:=aZ h w 5++lE h w k b5
def tail (t:ℕ):W:=(List.range t).flatMap (c3 (b6 false))
lemma mQ {h w} (size:1 < w*h) (k):((cG h w k).flatMap l8).Nodup:=by
 cases k with
 | zero=>exact kC ..
 | succ k=>cases k with
   | zero=>exact kC ..
   | succ k=>cases k with
     | zero=>exact sT ..
     | succ k=>cases k with
       | zero=>exact sT ..
       | succ k=>exact b5p size
lemma dF {h w} (size:1 < w*h) (k i):i∈(cG h w k).flatMap l8↔i < w*h:=by
 cases k with
 | zero=>exact kW ..
 | succ k=>cases k with
   | zero=>exact kW ..
   | succ k=>cases k with
     | zero=>exact vE ..
     | succ k=>cases k with
       | zero=>exact vE ..
       | succ k=>exact b81 size i
lemma a6l (h w):fG h w=(k5 h w false).flatMap l8:=by
 change _=(a00 h w false (bA w)).flatMap l8
 simp [fG,a00,A01,a6b]
lemma oK (h w):(fG h w).Nodup:=by
 rw [a6l];exact kC ..
lemma iP (h w i):i∈fG h w↔i < w*h:=by
 rw [a6l];exact kW ..
end H2
end
section
open A2 F9
open A6.e6
lemma b0a {r d a1 u v} (k:A1.y4 r d c9 u v) (a t J):eI r d a1 u a t J↔eI r d a1 v a t J:=by
 constructor
 · rintro⟨p,w,e,h⟩;exact⟨p,a1k k.symm _ _ w,e,h⟩
 · rintro⟨p,w,e,h⟩;exact⟨p,a1k k _ _ w,e,h⟩
lemma b60 {r d a1 u v} (m:A1.y4 r d c9 u v) (x y b):nS r d a1 u x y b↔nS r d a1 v x y b:=by
 have h (t):iF r d a1 u x y t↔iF r d a1 v x y t:=
   or_congr (b0a m x t 6) (b0a m y t 6)
 apply or_congr (h b)
 constructor
 · rintro⟨t,i,w,k,o⟩;exact⟨t,i,(h t).mp w,k,(m.vo t i b k).mp o⟩
 · rintro⟨t,i,w,k,o⟩;exact⟨t,i,(h t).mpr w,k,(m.vo t i b k).mpr o⟩
lemma wM {r d a1 u v} (k:A1.y4 r d c9 u v) (x y):(u6 r d a1 u x y).Perm (u6 r d a1 v x y):=by
 classical
 let h:=A08.mpr k.count_eq
 unfold u6
 let pred:(fun b=>decide (nS r d a1 u x y b))=
             (fun b=>decide (nS r d a1 v x y b)):=by
   funext b;simp [(b60 k x y b:nS r d a1 u x y b↔_)]
 rw [pred]
 exact h.filter _
lemma c2u {s t:W} (h:s.Perm t):s.sum=t.sum:=by induction h<;>grind [List.sum_cons]
lemma b5q (w) {s t:W} (d:s.Perm t):z9 s w=z9 t w:=by induction w<;>grind [z9]
lemma pA (w) {s t:W} (d:s.Perm t):k6 w s=k6 w t:=by
 simp [k6,u1,c2u d,b5q w d]
lemma sX {r d a1 a1' u x y}:u6 r d a1 u x y=u6 r d a1' u x y:=by
 classical
 have jw (a b:ℕ) (m m':k0) (h:eI r d m u a b 6):eI r d m' u a b 6:=by
   let ⟨p,w,ε,v⟩:=h
   exact⟨p,A7.hA a p w,ε,v⟩
 have k (b:ℕ) (m m':k0) (h:iF r d m u x y b):iF r d m' u x y b:=
   h.imp (jw _ _ _ _) (jw _ _ _ _)
 have o (a:ℕ) (m m':k0) (h:nS r d m u x y a):nS r d m' u x y a:=by
   rcases h with h|⟨t,i,h,z,gh⟩
   · exact .inl (k _ _ _ h)
   · exact .inr ⟨t,i,k _ _ _ h,z,gh⟩
 unfold u6
 apply Y2
 intro b _
 simp [show nS r d a1 u x y b↔nS r d a1' u x y b from ⟨o _ _ _,o _ _ _⟩]
end
section
namespace M6
open A2 A1 A6.e6
lemma sS (a b b5 c5) {z} (m:z∈d5 a b b5 c5):z=a∨z=b:=by
 rw [←oA] at m
 obtain⟨c,_,rfl⟩:=U2.mp m
 cases c<;>simp
lemma a6u (a b) (b5:r0) (c5):(d5 a b b5 c5).length=2*(b5.length+16):=by
 cases c5<;>simp [d5,pair,dH]<;>omega
lemma b3n {a b} (h:a≠b) (b5:r0) (c5):g7 (b5.length+16) (d5 a b b5 c5):=by
 intro x
 have d (x:ℕ):(b5.flatMap (pair a b)).count x≤b5.length:=by
   induction b5 with
   | nil=>simp
   | cons f b5 o=>
     cases f<;>by_cases m:a=x<;>by_cases k:b=x<;>
       simp [pair,m,k,h] at*<;>omega
 have u:=d x
 cases c5<;>by_cases m:a=x<;>by_cases k:b=x<;>
   simp [d5,f6,pair,W9,m,k,h] at*<;>omega
def jN (a b:ℕ) (b5:r0):d7 ℕ:=
 ⟨a,[],[],b,b5,(r2 b5).map (fun iC=>([],iC)),[],[],[]⟩
lemma xN (a b b5 c5):(jN a b b5).r8 c5=d5 a b b5 c5:=by
 have h (d:J Z):(d.map (fun iC=>(([]:W),iC))).flatMap
     (fun e=>e.1++(if e.2 then [b] else [a]))=d.map (fun k=>if k then b else a):=by
   induction d with
   | nil=>rfl
   | cons c d m=>cases c<;>simp [m] at*
 rw [←oA]
 cases c5<;>simp [d7.r8,d7.j6,d7.fD,d7.pair,d7.p,d7.q,jN,d7.bY,d7.mo,h,v5]
lemma eH {r d a b b5} (k:a≠b) (length:b5.length+16=r) (d3:d b5) (c5):y4 r d c9 (d5 a b b5 c5) (d5 a b b5 (!c5)):=by
 let f:=jN a b b5
 let h:=length▸b3n k b5 c5
 let m:g7 r ([]++f.r8 c5++[]):=by simpa [f,xN] using h
 refine⟨f,c5,[],[],f.dG (by change r=16+b5.length;omega) d3
    (by simp [f,jN,W3]) (by simp [f,jN,d7.p])
    (by simp [f,jN,d7.q]) (by simpa [f,jN,d7.p,d7.q] using k)
    (by simp [c9]) c5 [] [] m,by simp [f,xN],by simp [f,xN],h⟩
lemma c43 {r d a b b5} (w : a ≠ b) (length : b5.length+16 = r)
    (d3 : d b5) (c5 u) :
    A0.nA (d9 r d c9) (d5 a b b5 c5) u ↔
      ∃ v : Z, u = d5 a b b5 v := by
  constructor
  · intro k3
    have o (x : ℕ) (inU : x ∈ u) : x = a ∨ x = b := by
      let ζ := A0.eN (d9 r d c9) k3 x
      exact sS a b b5 c5 (U5.mp (ζ ▸ U5.mpr inU))
    let m : a0 [a,b] u = u := by apply Y9.mpr; simpa using o
    let k : a0 [a,b] (d5 a b b5 c5) = d5 a b b5 c5 := by
      apply Y9.mpr
      intro x h; simpa using sS a b b5 c5 h
    let be' := k3.y0 (P := fun z => be z a b b5) ⟨c5,k⟩
      (fun ε y => (ε.a1j a b b5 w length).mp y)
    simpa [be,m] using be'
  · rintro ⟨v,rfl⟩
    cases c5 <;> cases v
    · exact .refl _
    · exact .aF (.refl _) (eH w length d3 false)
    · exact .aF (.refl _) (eH w length d3 true)
    · exact .refl _
end M6
end
section
namespace H3
open A2 A6.e6
structure a26 (ts : j3) : Prop where
  oN : ∀ a b, ts.k5 a b →
    ts.right a = false ∧ ts.left b = false ∧ ts.iH a = ts.iH b ∧
    ts.f4 a = ts.f4 b ∧ ts.n9 a = ts.n9 b ∧ ts.m1 b= !ts.m1 a
  a0n : ∀ a b, ts.s5 a b →
    ts.f4 a = false ∧ ts.iH b = false ∧ ts.left b = ts.left a ∧
    ts.right b = ts.right a ∧ ts.m1 b = ts.m1 a ∧ ts.n9 b= !ts.n9 a
def gF (r:ℕ) (d:r0→Prop) (a1:k0) (w:W) (h:j3) (e:a3):=
 a4 r d a1 w (e5 e.a)∧a4 r d a1 w (e5 e.b)∧
 a4 r d a1 w (ag h e)∧a4 r d a1 w (g5 h e)
def bK (r:ℕ) (h:r0→Prop) (a1:k0) (w:W) (k:j3) (a:h7):=
 ∀(d:Dir) (b c:h7),a4 r h a1 w (w6 k a b d)→
  a4 r h a1 w (w6 k a c d)→b=c
lemma i1 {r d a1 w q b} (h:a4 r d a1 w (fe (!b) q)) (k:b=false):a4 r d a1 w q:=by simpa [k,A05,fe,if_true] using h
lemma b1d {r h a1 w k} (u : a26 k) (x y : a3)
    (ε : a4 r h a1 w (ag k x)) (ι : a4 r h a1 w (ag k y))
    (η : bK r h a1 w k x.a) (θ : bK r h a1 w k y.a)
    (r7 : a4 r h a1 w (j7 k x.a y.a)) (z : k.f4 x.a.b5 = false) :
    a4 r h a1 w (s6 k x.a x.r5) ∧
    a4 r h a1 w (s6 k y.a y.r5) ∧
    a4 r h a1 w (j7 k x.r5 y.r5) := by
  let o := u.oN _ _ r7.1
  let ζ := o.1
  let b18 : a4 r h a1 w (s6 k x.right x.p3) ∧
      a4 r h a1 w (j7 k x.r5 x.p3) := by
    simpa [fe,ζ,z,a4] using ε.2.2.2.2.1
  let m := i1 ι.2.2.1 (o.2.2.2.1.symm.trans z)
  let d : x.p3 = y.r5 := θ .r5 _ _ ((η .right x.right y.a (i1 ε.1 ζ) r7) ▸ b18.1) m
  exact ⟨i1 ε.2.2.1 z,m,d ▸ b18.2⟩
lemma b40 {r k a1 w u} (e : a3) (o : gF r k a1 w u e)
    (h : n5 u e.a = true) (d : u.f4 e.a.b5 = false) : e.b = e.r5 := by
  let m := o.2.2.2
  simp [g5,h,d,Bool.and_false] at m
  exact m.1.s
lemma b8v {r d a1 w m} (e : a3) (k : gF r d a1 w m e)
    (au : m.n9 e.a.b5 = false) (right : m.right e.a.b5 = false) :
    a4 r d a1 w (j7 m e.a e.b) := by
  let h : n5 m e.a = false := by simp [n5,au,right]
  let o := k.2.2.2
  simp [g5,h,Bool.false_and,au] at o
  exact o.1 ▸ i1 k.2.2.1.1 right
lemma c21 {r d a1 w m} (e : a3) (k : gF r d a1 w m e)
    (au : m.n9 e.a.b5 = true) (left : m.left e.a.b5 = false) :
    a4 r d a1 w (j7 m e.b e.a) := by
  let h : n5 m e.a = false := by simp [n5,au,left]
  let o := k.2.2.2
  simp [g5,h,Bool.false_and,au] at o
  exact o.1 ▸ i1 k.2.2.1.2.1 left
lemma c1x {r d a1 w u} (x : a26 u) (h8 : ℕ → a3)
    (m : ∀ i, gF r d a1 w u (h8 i))
    (h : ∀ i, (h8 i).b = (h8 (i+1)).a)
    (cE : ∀ i, bK r d a1 w u (h8 i).a)
    (u0 : ℕ → h7) (n c6 : ℕ) (au : Z)
    (init : (h8 c6).a = u0 0)
    (o : ∀ j, j ≤ n → u.n9 (u0 j).b5 = au)
    (v : ∀ j, j < n → a4 r d a1 w
      (if au then j7 u (u0 (j+1)) (u0 j) else j7 u (u0 j) (u0 (j+1)))) :
    ∀ j, j ≤ n → (h8 (c6+j)).a = u0 j := by
  intro j
  induction j with
  | zero => intro _; exact init
  | succ j y =>
    intro z
    let k := y (by omega)
    let p : u.n9 (h8 (c6+j)).a.b5 = au := k ▸ o j (by omega)
    let one := v j (by omega)
    let eq := by
      cases au with
      | false =>
        let R := k ▸ one
        let next := b8v _ (m (c6+j)) p (x.oN _ _ R.1).1
        exact cE _ .right _ _ next R
      | true =>
        let L := k ▸ one
        exact cE _ .left _ _ (c21 _ (m (c6+j)) p (x.oN _ _ L.1).2.1) L
    exact (h _).symm.trans eq
lemma b0g {r d a1 w m} (o : a26 m) (h8 : ℕ → a3)
    (k : ∀ i, gF r d a1 w m (h8 i))
    (cE : ∀ i, bK r d a1 w m (h8 i).a)
    (aS : ℕ → ℕ) (n : ℕ)
    (iM : ∀ j, j < n → a4 r d a1 w (j7 m (h8 (aS j)).a (h8 (aS (j+1))).a))
    (h : ∀ j, j ≤ n → m.f4 (h8 (aS j)).a.b5 = false) :
    (∀ j, j ≤ n → a4 r d a1 w (s6 m (h8 (aS j)).a (h8 (aS j)).r5)) ∧
    (∀ j, j < n → a4 r d a1 w (j7 m (h8 (aS j)).r5 (h8 (aS (j+1))).r5)) := by
  refine ⟨fun j u => i1 (k (aS j)).2.2.1.2.2.1 (h _ u),?_⟩
  intro j u
  exact (b1d o _ _ (k _).2.2.1 (k _).2.2.1
    (cE _) (cE _) (iM j u) (h j (by omega))).2.2
lemma c5m (a b) (h:J q4) (y:h.Nodup) (sub:[a,b].Sublist h):h.idxOf a < h.idxOf b:=by grind
def zT (w:W) (a:h7):=(e9 w).idxOf (a.a2,0)
def vu (d : j3) (e : a3) :=
  n5 d e.a && d.f4 e.a.b5
lemma a0j {r d a1 w k} (e : a3)
    (m : gF r d a1 w k e) (eH : vu k e = false) :
    zT w e.a < zT w e.b := by
  let h := m.2.2.2
  change (n5 k e.a && k.f4 e.a.b5) = false at eH
  simp [g5,eH] at h
  exact c5m _ _ _ (hZ _ _) h.2.2
lemma sr {r m a1 w x} (h8 : ℕ → a3)
    (o : ∀ i, gF r m a1 w x (h8 i))
    (d : ∀ i, (h8 i).b = (h8 (i+1)).a) (c6 : ℕ) :
    ∃ k, vu x (h8 (c6+k)) = true := by
  apply T6
  intro none
  have eH (j) : vu x (h8 (c6+j)) = false := by grind
  have u (j) : j ≤ zT w (h8 (c6+j)).a := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j y =>
      let v := a0j _ (o _) (eH j)
      rw [d] at v
      exact Nat.lt_of_le_of_lt y v
  let fR := u ((e9 w).length+1)
  have bound (z : q4) : (e9 w).idxOf z ≤ (e9 w).length := by
    by_cases h : z ∈ e9 w
    · exact Nat.le_of_lt (X6 h)
    · exact Nat.le_of_eq (List.idxOf_eq_length h)
  let c := bound ((h8 (c6+((e9 w).length+1))).a.a2,0)
  unfold zT at fR
  omega
lemma a8u {r k a1 w d} (e : a3) (m : gF r k a1 w d e)
    (gN : vu d e = true) :
    d.iH e.b.b5 = true ∧ d.left e.b.b5 = true ∧ d.n9 e.b.b5 = false ∧ d.m1 e.b.b5 = false := by
  let h := m.2.2.2
  change (n5 d e.a && d.f4 e.a.b5) = true at gN
  simp [g5,gN] at h
  simpa [and_assoc,A2.a4] using h.1
def u7 (n:ℕ) (au:Z) (j:ℕ):=if au then n-j else j
lemma b6v {r o a1 w ε} (η : a26 ε) (h8 : ℕ → a3)
    (x : ∀ i, gF r o a1 w ε (h8 i))
    (d : ∀ i, (h8 i).b = (h8 (i+1)).a)
    (cE : ∀ i, bK r o a1 w ε (h8 i).a)
    (aS : ℕ → ℕ) (n : ℕ) (au : Z)
    (iM : ∀ j, j < n → a4 r o a1 w (j7 ε (h8 (aS j)).a (h8 (aS (j+1))).a))
    (m : ∀ j, j ≤ n → ε.f4 (h8 (aS j)).a.b5 = false)
    (y : ∀ j, j ≤ n → ε.n9 (h8 (aS j)).a.b5 = au)
    (left : ε.left (h8 (aS 0)).a.b5 = true) (right : ε.right (h8 (aS n)).a.b5 = true) :
    let last := u7 n (!au) 0
    let c6 := aS last+1
    ∀ j, j ≤ n → (h8 (c6+u7 n (!au) j)).a = (h8 (aS j)).r5 := by
  let last := u7 n (!au) 0
  let c6 := aS last+1
  let u0 (j : ℕ) := (h8 (aS (u7 n (!au) j))).r5
  let k : last ≤ n := by cases au <;> simp [last,u7]
  let kw : n5 ε (h8 (aS last)).a = true := by
    rw [n5,y last k]
    cases au <;> simp_all only [last,u7,A05,Bool.not_true,if_true,
      V1,if_false,Nat.sub_zero]
  let ⟨v,h⟩ := b0g η h8 x cE aS n iM m
  let init : (h8 c6).a = u0 0 :=
    (d _).s.trans (b40 _ (x _) kw (m _ k))
  have ζ (j) (ι : j ≤ n) : ε.n9 (u0 j).b5= !au := by
    let c : u7 n (!au) j ≤ n := by cases au <;> simp [u7,ι]
    exact (η.a0n _ _ (v _ c).1).2.2.2.2.2.trans (Φ Bool.not (y _ c))
  have z (j) (ι : j < n) : a4 r o a1 w
      (if !au then j7 ε (u0 (j+1)) (u0 j) else j7 ε (u0 j) (u0 (j+1))) := by
    cases au with
    | true => exact h j ι
    | false =>
      let u := h (n-(j+1)) (by omega)
      let κ : n-(j+1)+1 = n-j := by omega
      simpa [u0,u7,A05,if_true,κ] using u
  dsimp only
  intro j ι
  let c : u7 n (!au) j ≤ n := by cases au <;> simp [u7,ι]
  let θ : u7 n (!au) (u7 n (!au) j) = j := by cases au <;> simp [u7] <;> omega
  simpa [u0,θ,c6,last] using (c1x η h8 x d cE u0 n c6 (!au) init ζ z) (u7 n (!au) j) c
end H3
end
section
open A2 J0 A6.e6
def dV (d : j3) (e : a3) : a3 :=
  ⟨e.a,e.b,if d.right e.a.b5 then e.a else e.right,
    if d.left e.a.b5 then e.a else e.left,if d.f4 e.a.b5 then e.a else e.r5,
    if d.iH e.a.b5 then e.a else e.up,
    if d.right e.a.b5 || d.f4 e.a.b5 then e.a else e.p3⟩
lemma a4s (d : j3) (e : a3) :
    (dV d e).g1 d = e.g1 d := by
  cases rr : d.right e.a.b5 <;> cases ll : d.left e.a.b5 <;>
    cases dd : d.f4 e.a.b5 <;> cases uu : d.iH e.a.b5 <;> cases oo : d.n9 e.a.b5 <;>
      simp [dV,a3.g1,ag,g5,n5,fe,rr,ll,dd,uu,oo]
lemma a48 (d : j3) (e : a3) : a5 d (dV d e) = a5 d e := by
  cases rr : d.right e.a.b5 <;> cases ll : d.left e.a.b5 <;>
    cases dd : d.f4 e.a.b5 <;> cases uu : d.iH e.a.b5 <;>
      simp [dV,a5,i4,cF,rr,ll,dd,uu]
def oD (e:a3):=[e.a,e.b,e.right,e.left,e.r5,e.up,e.p3]
lemma a40 (d : j3) (e : a3) {a : h7}
    (h : a∈oD (dV d e)) : gU d e a := by
  simp [oD,dV,or_false] at h
  rcases h with eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
  · exact .a8
  · exact .cg
  · cases f : d.right e.a.b5 <;> simp
    · exact .right f
    · exact .a8
  · cases f : d.left e.a.b5 <;> simp
    · exact .left f
    · exact .a8
  · cases f : d.f4 e.a.b5 <;> simp
    · exact .r5 f
    · exact .a8
  · cases f : d.iH e.a.b5 <;> simp
    · exact .up f
    · exact .a8
  · cases rr : d.right e.a.b5 <;> cases dd : d.f4 e.a.b5 <;>
      simp
    · exact .p3 rr dd
    all_goals exact .a8
def uk (w:W) (k2:J r0):=w.flatMap (fun x=>w.flatMap (fun y=>k2.map (h7.mk x y)))
lemma hC {r h a1 w} (k2) (d:∀t,h t→t∈k2) (kt:h7) (b3:a4 r h a1 w (e5 kt)):kt∈uk w k2:=by
 let ⟨_,_,k,c5,o⟩:=b3
 have mem (z:ℕ) (d2:z=kt.a2∨z=kt.a7):z∈w:=by
   let m:z∈a0 [kt.a2,kt.a7] w:=by
     rw [o];rcases d2 with rfl|rfl<;>simp [d5,f6]
   exact (W2.mp m).1
 exact U1.mpr ⟨kt.a2,mem _ (.inl rfl),U1.mpr ⟨kt.a7,mem _ (.inr rfl),U2.mpr ⟨kt.b5,d _ k,rfl⟩⟩⟩
lemma zh {r h a1 k w} (b9 : A1.g7 r w)
    (k2) (d : ∀ t,h t → t∈k2) (e : a3)
    (read : a4 r h a1 w (e.g1 k)) :
    ∃ c : a3, c.a = e.a ∧ c.b = e.b ∧ a5 k c = a5 k e ∧
      a4 r h a1 w (c.g1 k) ∧ ∀ n ∈ oD c, n ∈ uk w k2 := by
  exact ⟨dV k e,rfl,rfl,a48 ..,(a4s k e) ▸ read,
    fun n mem => hC k2 d n (rz b9 k e read (a40 k e mem)).2⟩
lemma aa {r h m a1 w} (k2)
    (d : ∀ t,h t → t∈k2) (f : b0)
    (k : a4 r h a1 w (f.g1 m)) :
    f.a8 ∈ uk w k2 ∧ f.b ∈ uk w k2 ∧ f.c ∈ uk w k2 := by
  exact ⟨hC k2 d _ (aw k.1),
    hC k2 d _ (h9 k.2.1),
    hC k2 d _ (h9 k.2.2.1)⟩
end
section
namespace H2
open G0 B4 A6.e6
lemma nH {i a} (h:a∈a9 i):a=a2 i∨a=a7 i:=by simpa [a9] using h
lemma a0s {i j a} (r:a∈a9 i) (bf:i≠j):a∉a9 j:=by
 intro m;have p:=nH r;have q:=nH m;unfold a2 a7 at p q;omega
lemma a33 (i t):(List.range t).count i=(if i < t then 1 else 0):=by grind
lemma b5z (f:ℕ→J ℕ) (i a v:ℕ) (s:J ℕ) (w:∀j,(f j).count a=(if j=i then v else 0)):(s.flatMap f).count a=v*s.count i:=by induction s<;>grind [Nat.mul_add,X5]
lemma fu (i a:ℕ) (w8:a∈a9 i) (t:ℕ):((List.range t).flatMap g8).count a=if i < t then 3 else 0:=by
 let d:a2 i≠a7 i:=by unfold a2 a7;omega
 have h (j:ℕ):(g8 j).count a=if j=i then 3 else 0:=by
   by_cases e:j=i
   · subst j;rcases nH w8 with rfl|rfl<;>simp [g8,d,V2 d]
   · let no:=a0s w8 (V2 e)
     let no':a∉g8 j:=by simpa [a9,g8,or_assoc,or_left_comm,or_comm] using no
     simp [U7.mpr no',e]
 rw [b5z _ _ _ _ _ h,a33];split<;>simp
lemma uh (i a:ℕ) (w8:a∈a9 i) (bits:ℕ→Z) (t:ℕ):((List.range t).flatMap (c3 bits)).count a=if i < t then 1 else 0:=by
 let d:a2 i≠a7 i:=by unfold a2 a7;omega
 have h (j:ℕ):(c3 bits j).count a=if j=i then 1 else 0:=by
   by_cases e:j=i
   · subst j;rcases nH w8 with rfl|rfl<;>cases b:bits i<;>simp [c3,b,d,V2 d]
   · let no:=a0s w8 (V2 e)
     let no':a∉c3 bits j:=by cases b:bits j<;>simpa [a9,c3,b,or_comm] using no
     simp [U7.mpr no',e]
 rw [b5z _ _ _ _ _ h,a33,Nat.one_mul]
lemma b8o {h w} (size:1 < w*h) (q i a) (w8:a∈a9 i):(n1 (cG h w q)).count a=if i < w*h then 2 else 0:=by
 rw [n1,jz _ i a (nH w8),uA]
 by_cases e:i < w*h
 · simp [e,ig (mQ size q) ((dF size q i).mpr e)]
 · simp [e,U7.mpr (fun m=>e ((dF size q i).mp m))]
lemma wG (h:J ℕ) (a v:ℕ) (f:ℕ→J ℕ) (d:∀j∈h,(f j).count a=v):(h.flatMap f).count a=h.length*v:=by induction h<;>grind
lemma rX {h w:ℕ} (size:1 < w*h) (q i a:ℕ) (w8:a∈a9 i):(aZ h w q).count a=q*(if i < w*h then 2 else 0):=by
 unfold aZ
 rw [wG _ _ _ _ (fun j _=>b8o size j i a w8),A28]
lemma a0p {h w k:ℕ} (b5:ℕ→J Z) (i a:ℕ) (w8:a∈a9 i):(lE h w k b5).count a=if i < w*h then k+1 else 0:=by
 unfold lE
 have d (j:ℕ):(oB (w*h) b5 j).count a=if i < w*h then 1 else 0:=uh i a w8 _ _
 rw [U8,wG (List.range k) a _ (oB (w*h) b5) (fun j _=>d j),A28,jz _ i a (nH w8)]
 by_cases e:i < w*h
 · simp [e,ig (oK h w) ((iP h w i).mpr e)]
 · simp [e,U7.mpr (fun m=>e ((iP h w i).mp m))]
lemma rY {h w k} (size:1 < w*h) (b5 bits i a) (w8:a∈a9 i):(f1 (w*h) (b1 h w k b5) (tail (w*h)) bits).count a=if i < w*h then k+16 else 0:=by
 simp [f1,b1,tail,fu i a w8,rX size 5 i a w8,a0p b5 i a w8,uh i a w8]
 split<;>omega
lemma lh {h w k} (size:1 < w*h) (b5 bits):A0.g7 (k+16) (f1 (w*h) (b1 h w k b5) (tail (w*h)) bits):=by
 intro a
 let w8:a∈a9 (a/2):=by simp [a9,or_false,a2,a7];omega
 rw [rY size b5 bits _ a w8]
 split<;>omega
end H2
end
section
open A2 A7
open F9
open C5 C9 A6.e6
def nn (n:h7) (x y:ℕ):=
 (n.a2=x∧n.a7=y)∨(n.a2=y∧n.a7=x)
def lJ (a1:k0) (c:k9):=
 ∀a b,a1 a b→∃s:Z,nn (u3 c s) a b
lemma a6r {c h a1 x y} (only:lJ a1 c) (gI:∃a∈h x,∃b∈h y,a1 a b∨a1 b a):∃s,vL (u3 c s) h x y:=by
 obtain⟨a,d,b,by',m|k⟩:=gI
 · obtain⟨s,⟨p,q⟩|⟨p,q⟩⟩:=only a b m
   · exact⟨s,.inl ⟨p▸d,q▸by'⟩⟩
   · exact⟨s,.inr ⟨p▸by',q▸d⟩⟩
 · obtain⟨s,⟨p,q⟩|⟨p,q⟩⟩:=only b a k
   · exact⟨s,.inr ⟨p▸by',q▸d⟩⟩
   · exact⟨s,.inl ⟨p▸d,q▸by'⟩⟩
def lC (r:ℕ) (d:r0→Prop) (h:j3) (w:W) (x y:ℕ):=
 ∃(c:k9) (s:Z),nn (u3 c s) x y∧
  a4 r d (fF id c) w (c.g1 r h)
lemma vh (c s d):u3 (hK d c) s=e8 d (u3 c s):=by
 cases c<;>cases s<;>rfl
lemma th (c d):fF id (hK d c)=fF d c:=by cases c<;>rfl
lemma a3z {r w a1 T} (ε:A0.g7 r T) (ts:j3) (c:k9) (only:lJ a1 c) (ι:a4 r w a1 T (c.g1 r ts)) (f:A1.d7 ℕ) (l k:W) (x y:ℕ) (hp:f.p=[x]) (hq:f.q=[y]) (fv:f.c4 r w c9) (η:A1.g7 r (d2 f l k false)) (u₀:W) (uf:cX r w a1 u₀ x y) (k3:A0.m5 (A1.y4 r w c9) u₀ (d2 f l k false)) (dT:d0 r (d2 f l k false)) (val:ℕ→A0.Q (d9 r w a1) T) (ψ:A0.eval (d9 r w a1) ε val (gf r w c9 (d2 f l k false) x y)≠A0.eval (d9 r w a1) ε val (gf r w c9 (d2 f l k true) x y)):∃b:Z,lC r w ts (d2 f l k b) x y:=by
 let u:=d2 f l k
 let R:=d9 r w a1
 let a5:=u6 r w c9 (u false) x y
 let ω:A1.y4 r w c9 (u false) (u true):=⟨f,false,l,k,fv,rfl,rfl,η⟩
 have μ (b:Z):A1.g7 r (u b):=by cases b;exact η;exact ω.vT
 have fc (b:Z):w3 r w (u b) x y:=⟨f,b,l,k,hp,hq,fv,rfl⟩
 let ⟨hr,cx,cy,_⟩:=eD η (fc false)
 let υ:0 < r:=by omega
 let hx:x∈a5:=cR.mpr ⟨U5.mp (cx.symm▸υ),.inl (.inl (dj ..))⟩
 let hy:y∈a5:=cR.mpr ⟨U5.mp (cy.symm▸υ),.inl (.inr (dj ..))⟩
 let ⟨g,L,K,gp,gq,gv,z6,_⟩:=L3.oj f l k a5 hx hy hp hq fv false η
 have ξ (b:Z):a5.Perm (u6 r w c9 (u b) x y):=by
   cases b
   · exact List.Perm.refl _
   · exact wM ω x y
 have τ (b:Z):gf r w c9 (u b) x y=d2 g L K b:=
   (pA _ (ξ b).symm).trans (z6 b)
 have φ (b:Z):gf r w a1 (u b) x y=d2 g L K b:=by
   unfold gf;rw [sX (a1':=c9)];exact τ b
 let σ:A0.eval R ε val (d2 g L K false)≠A0.eval R ε val (d2 g L K true):=by
   rw [←τ,←τ];exact ψ
 obtain⟨b,hR,⟨h,lg⟩,_⟩:=eQ ε g L K val σ
 let ν:=fun a ha=>(lg a ha).2
 let nd:A0.eval R ε val (d2 g L K b)≠A0.eval R ε val (d2 g L K (!b)):=by
   cases b
   · exact σ
   · exact V2 σ
 let ⟨s,cs⟩:=a6r only (yf ε g L K b x y gp gq gv val h ν nd)
 let v:=gf r w a1 (u b) x y
 let π:∀a∈v,A0.j4 R T (h a)=val a:=by rw [show v=_ from φ b];exact ν
 let θ:A0.eval R ε val v≠A0.zero R T:=by rw [show v=_ from φ b];exact hR
 let pb:A0.m5 (A1.y4 r w c9) u₀ (u b):=by
   cases b;exact k3;exact .aF k3 ω
 let cb:d0 r (u b):=by
   cases b
   · exact dT
   · intro a z χ
     exact dT a z ((wj ω a z).mpr χ)
 let ⟨_,_,_,_,_,_,_,_,_,_,read,_⟩:=a7u ε (u b) (μ b) x y (fc b)
   (td pb uf) h val π θ ts c ι s false cs
 let a5':=u6 r w a1 (u b) x y
 let ⟨_,ax,ay,_⟩:=eD (μ b) (fc b)
 let ζ:a5.Perm a5':=by
   change a5.Perm (u6 r w a1 (u b) x y)
   rw [sX (a1':=c9)];exact ξ b
 let κ:v.count x=r:=(iY _ _ _ (ζ.mem_iff.mp hx)).trans ax
 let ρ:v.count y=r:=(iY _ _ _ (ζ.mem_iff.mp hy)).trans ay
 let ev:=A0.bV R ε val v h π
 let o6:=(A0.dc R).mp (ev▸θ)
 let b9:=A0.qN R ε o6
 let d:=cK v h r
 refine⟨b,hK d c,s,?_,?_⟩
 · rw [vh]
   rcases cs with ⟨o,m⟩|⟨o,m⟩
   · exact .inl ⟨cN υ b9 ⟨κ,o⟩,cN υ b9 ⟨ρ,m⟩⟩
   · exact .inr ⟨cN υ b9 ⟨ρ,o⟩,cN υ b9 ⟨κ,m⟩⟩
 · rw [th];exact read cb
end
section
namespace J1
open H3 A2 A6.e6
structure i6 (allow : r0 → Prop) (ts : j3) where
  cS : ℕ
  y1 : ℕ
  vD : ℕ → ℕ → r0
  d3 : ∀ i j, i ≤ cS → j ≤ y1 → allow (vD i j)
  oN : ∀ i j, i ≤ cS → j < y1 → ts.k5 (vD i j) (vD i (j+1))
  a0n : ∀ i j, i < cS → j ≤ y1 → ts.s5 (vD i j) (vD (i+1) j)
  left : ∀ i j, i ≤ cS → j ≤ y1 → (ts.left (vD i j) = true ↔ j = 0)
  right : ∀ i j, i ≤ cS → j ≤ y1 → (ts.right (vD i j) = true ↔ j = y1)
  iH : ∀ i j, i ≤ cS → j ≤ y1 → (ts.iH (vD i j) = true ↔ i = 0)
  f4 : ∀ i j, i ≤ cS → j ≤ y1 → (ts.f4 (vD i j) = true ↔ i = cS)
structure Row {r : ℕ} {allow : r0 → Prop} {a1 : k0} {w : W} (ts : j3)
    (c : ℕ → a3) (s n : ℕ) (au : Z) : Prop where
  parity : ∀ j, j ≤ n → ts.n9 (c (s+u7 n au j)).a.b5 = au
  left : ts.left (c (s+u7 n au 0)).a.b5 = true
  right : ts.right (c (s+u7 n au n)).a.b5 = true
  links : ∀ j, j < n → a4 r allow a1 w
    (j7 ts (c (s+u7 n au j)).a (c (s+u7 n au (j+1))).a)
lemma b64 (p:ℕ→Prop) (j) (h:p j):∃a,p a∧∀b,b < a→¬p b:=by
 induction j using Nat.strongRecOn with
 | ind j m=>
   by_cases e:∃k,k < j∧p k
   · let ⟨k,d,u⟩:=e
     exact m k d u
   · exact⟨j,h,fun b d o=>e ⟨b,d,o⟩⟩
lemma sH {r d a1 w m} (c : ℕ → a3)
    (k : ∀ i, gF r d a1 w m (c i)) (cont : ∀ i,(c i).b = (c (i+1)).a)
    (i : ℕ) (p : m.n9 (c i).a.b5 = false) (q : m.right (c i).a.b5 = false) :
    a4 r d a1 w (j7 m (c i).a (c (i+1)).a) := by
  let kw : n5 m (c i).a = false := by simp [n5,p,q]
  let o := (k i).2.2.2
  simp [g5,kw,Bool.false_and,p] at o
  let h := (k i).2.2.1.1
  simp [q,fe] at h
  rw [← cont, ← o.1]
  exact h
lemma c20 {r u a1 w h} (y : a26 h) (c : ℕ → a3)
    (x : ∀ i, gF r u a1 w h (c i)) (cont : ∀ i,(c i).b = (c (i+1)).a)
    (s : ℕ) (left : h.left (c s).a.b5 = true) (z : h.n9 (c s).a.b5 = false) :
    ∃ n, @Row r u a1 w h c s n false := by
  let ⟨j,ret⟩ := sr c x cont s
  have d (a) (aG : ∀ k, k < a → h.right (c (s+k)).a.b5≠true) :
      h.n9 (c (s+a)).a.b5 = false := by
    induction a with
    | zero => simpa using z
    | succ a η =>
      let p := η (fun k ζ => aG k (by omega))
      let q : h.right (c (s+a)).a.b5 = false := by grind
      let step := sH c x cont (s+a) p q
      exact (y.oN _ _ step.1).2.2.2.2.1.s.trans p
  let o : ∃ a, h.right (c (s+a)).a.b5 = true := by grind [vu, n5]
  let ⟨a,θ⟩ := o
  let ⟨n,last,m⟩ := b64 (fun i => h.right (c (s+i)).a.b5 = true) a θ
  refine ⟨n,?_,?_,?_,?_⟩
  · intro k ν; exact d k (fun b ζ => m b (by omega))
  · simpa [u7] using left
  · exact last
  · intro k ζ
    let p := d k (fun b μ => m b (by omega))
    let q : h.right (c (s+k)).a.b5 = false := by
      let κ := m k ζ
      cases b : h.right (c (s+k)).a.b5 <;> simp_all
    exact sH c x cont (s+k) p q
lemma b02 (n:ℕ) (f:ℕ→Z) (step:∀j,j < n→f j=f (j+1)):∀j,j≤n→f j=f 0:=by
 intro j
 induction j with
 | zero=>simp
 | succ j d=>intro h;exact (step j (by omega)).s.trans (d (by omega))
lemma c2w {r d a1 w o} (k : a26 o) (c : ℕ → a3)
    (u : ∀ i, gF r d a1 w o (c i)) (cont : ∀ i,(c i).b = (c (i+1)).a)
    (m : ∀ i, bK r d a1 w o (c i).a)
    {s n au} (u0 : @Row r d a1 w o c s n au)
    (h : ∀ j, j ≤ n → o.f4 (c (s+u7 n au j)).a.b5 = false) :
    @Row r d a1 w o c (s+n+1) n (!au) ∧
    ∀ j, j ≤ n → a4 r d a1 w
      (s6 o (c (s+u7 n au j)).a (c ((s+n+1)+u7 n (!au) j)).a) := by
  let v (j : ℕ) := s+u7 n au j
  let tr := b6v k c u cont m v n au u0.links h u0.parity u0.left u0.right
  let y : v (u7 n (!au) 0) = s+n := by cases au <;> simp [v,u7]
  simp [y] at tr
  let ⟨z,ζ⟩ := b0g k c u m v n u0.links h
  have r5 (j : ℕ) (x : j ≤ n) : a4 r d a1 w
      (s6 o (c (v j)).a (c ((s+n+1)+u7 n (!au) j)).a) := by
    rw [tr j x]; exact z j x
  refine ⟨⟨?_,?_,?_,?_⟩,r5⟩
  · intro j x
    exact (k.a0n _ _ (r5 j x).1).2.2.2.2.2.trans (Φ Bool.not (u0.parity _ x))
  · exact (k.a0n _ _ (r5 0 (by omega)).1).2.2.1.trans u0.left
  · exact (k.a0n _ _ (r5 n (by omega)).1).2.2.2.1.trans u0.right
  · intro j ε; rw [tr j (by omega),tr (j+1) (by omega)]; exact ζ _ ε
structure c6e (allow : r0 → Prop) (ts : j3) (n : ℕ) (first : ℕ → r0) where
  h : ℕ
  t : ℕ → ℕ → r0
  head : ∀ j, j ≤ n → t 0 j = first j
  ok : ∀ i j, i ≤ h → j ≤ n → allow (t i j)
  k5 : ∀ i j, i ≤ h → j < n → ts.k5 (t i j) (t i (j+1))
  s5 : ∀ i j, i < h → j ≤ n → ts.s5 (t i j) (t (i+1) j)
  l : ∀ i j, i ≤ h → j ≤ n → (ts.left (t i j) = true ↔ j = 0)
  r : ∀ i j, i ≤ h → j ≤ n → (ts.right (t i j) = true ↔ j = n)
  b : ∀ i j, i ≤ h → j ≤ n → (ts.f4 (t i j) = true ↔ i = h)
  c5b : ∀ i j, 0 < i → i ≤ h → j ≤ n → ts.iH (t i j) = false
lemma xh {r o a1 w u} (x : a26 u) (c : ℕ → a3)
    (ι : ∀ i, gF r o a1 w u (c i)) (cont : ∀ i,(c i).b = (c (i+1)).a)
    (θ : ∀ i, bK r o a1 w u (c i).a)
    (J : ℕ) (ret : vu u (c J) = true) (v : ℕ) :
    ∀ s n au, s ≤ J → J-s ≤ v → @Row r o a1 w u c s n au →
    Nonempty (c6e o u n (fun j => (c (s+u7 n au j)).a.b5)) := by
  induction v using Nat.strongRecOn with
  | ind v π =>
    intro s n au bound ν u0
    let b5 (j : ℕ) := (c (s+u7 n au j)).a.b5
    have ok (j : ℕ) : o (b5 j) := (ι _).1.2.2.1
    have H (j) (z : j < n) : u.k5 (b5 j) (b5 (j+1)) := (u0.links j z).1
    have L (j) (y : j ≤ n) : u.left (b5 j) = true ↔ j = 0 := by
      cases j with
      | zero => simp [b5,u0.left]
      | succ j => simp [(x.oN _ _ (H j (by omega))).2.1]
    have R (j) (y : j ≤ n) : u.right (b5 j) = true ↔ j = n := by
      by_cases eq : j = n
      · subst j; simp [b5,u0.right]
      · grind [x.oN]
    let B := b02 n (fun j => u.f4 (b5 j)) (fun j z => (x.oN _ _ (H j z)).2.2.2.1)
    cases bot : u.f4 (b5 0) with
    | true =>
      refine ⟨⟨0,fun _ => b5,fun _ _ => rfl,fun _ j _ _ => ok j,
        fun _ j _ z => H j z,fun _ _ z _ => by omega,fun _ j _ => L j,
        fun _ j _ => R j,?_,fun _ _ pos y _ => by omega⟩⟩
      intro i j ξ m
      simp [((B j m).trans bot),Nat.le_zero.mp ξ]
    | false =>
      have k (j : ℕ) (y : j ≤ n) : u.f4 (b5 j) = false := (B j y).trans bot
      let ε : s+n+1 ≤ J := by
        apply T6; intro c08
        let k6 : J-s ≤ n := by omega
        let j := u7 n au (J-s)
        let ζ : j ≤ n := by cases au <;> simp [j,u7,k6]
        let κ : s+u7 n au j = J := by cases au <;> simp [j,u7] <;> omega
        let η := k j ζ
        change u.f4 (c (s+u7 n au j)).a.b5 = false at η
        rw [κ] at η
        simp [vu,η] at ret
      let ⟨μ,V⟩ := c2w x c ι cont θ u0 k
      let ⟨d⟩ := π (J-(s+n+1)) (by omega) (s+n+1) n (!au) ε (by omega) μ
      let t : ℕ → ℕ → r0
        | 0 => b5
        | i+1 => d.t i
      refine ⟨⟨d.h+1,t,fun _ _ => rfl,?_,?_,?_,?_,?_,?_,?_⟩⟩
      · intro i j y m; cases i with
        | zero => exact ok j
        | succ i => exact d.ok i j (by omega) m
      · intro i j y m; cases i with
        | zero => exact H j m
        | succ i => exact d.k5 i j (by omega) m
      · intro i j z m; cases i with
        | zero =>
          change u.s5 (b5 j) (d.t 0 j)
          rw [d.head _ m]; exact (V j m).1
        | succ i => exact d.s5 i j (by omega) m
      · intro i j y m; cases i with
        | zero => exact L j m
        | succ i => exact d.l i j (by omega) m
      · intro i j y m; cases i with
        | zero => exact R j m
        | succ i => exact d.r i j (by omega) m
      · intro i j y m; cases i with
        | zero => change u.f4 (b5 j) = true ↔ _; simp [k j m]
        | succ i => exact (d.b i j (by omega) m).trans (by omega)
      · intro i j pos y m
        cases i with
        | zero => omega
        | succ i =>
          cases i with
          | zero =>
            change u.iH (d.t 0 j) = false
            rw [d.head _ m]; exact (x.a0n _ _ (V j m).1).2.1
          | succ i => exact d.c5b _ j (by omega) (by omega) m
lemma xJ {r m a1 w x} (u : a26 x) (c : ℕ → a3)
    (o : ∀ i, gF r m a1 w x (c i)) (cont : ∀ i,(c i).b = (c (i+1)).a)
    (v : ∀ i, bK r m a1 w x (c i).a) : Nonempty (i6 m x) := by
  let ⟨k,ret⟩ := sr c o cont 0
  simp at ret
  let c6 := a8u _ (o k) ret
  rw [cont] at c6
  let s := k+1
  let ⟨n,u0⟩ := c20 u c o cont s c6.2.1 c6.2.2.1
  let ⟨z,kw⟩ := sr c o cont s
  let y := b02 n (fun j => x.iH (c (s+j)).a.b5)
    (fun j η => (u.oN _ _ (u0.links j η).1).2.2.1)
  let ⟨d⟩ := xh u c o cont v (s+z) kw z s n false (by omega) (by omega) u0
  refine ⟨⟨d.h,n,d.t,d.ok,d.k5,d.s5,d.l,d.r,?_,d.b⟩⟩
  intro i j ζ ε
  cases i with
  | zero =>
    rw [d.head j ε]
    let n7 := (y j ε).trans (by simpa [s] using c6.1)
    simpa [u7] using (show x.iH (c (s+j)).a.b5 = true ↔ 0 = 0 from by simp [n7])
  | succ i => simp [d.c5b _ j (by omega) ζ ε]
end J1
end
section
namespace H2
open G0 B4 A6.e6 A2
def tG (h w k : ℕ) (b5 : ℕ → r0) (c5 : ℕ → Z) := f1 (w*h) (b1 h w k b5) (tail (w*h)) c5
lemma we {i n} (h:i < n):List.range n=List.range i++i::List.range' (i+1) (n-(i+1)):=by
 let d:=List.range'_append_1 (s:=0) (m:=i+1) (n:=n-(i+1))
 rw [show i+1+(n-(i+1))=n by omega] at d
 simpa [←List.range_eq_range',List.range_succ,T7] using d.s
lemma b0u {h w k} (b5 bits) (p : F 5) :
    ∃ w7, tG h w k b5 bits=
      (((List.range (w*h)).flatMap g8) ++ aZ h w p.val) ++ n1 (cG h w p.val) ++ w7 := by
  let y2 := (List.range' (p.val+1) (5-(p.val+1))).flatMap fun a=>n1 (cG h w a)
  refine ⟨y2 ++ lE h w k b5 ++ (List.range (w*h)).flatMap (c3 bits) ++ tail (w*h),?_⟩
  let e : aZ h w 5 = aZ h w p.val ++ n1 (cG h w p.val) ++ y2 := by
    unfold aZ
    conv => lhs; rw [we p.isLt]
    simp [y2]
  simp [tG,f1,b1,e]
lemma tI {h w} (size:1 < w*h) (p:F 5) (i a) (d:i < w*h) (w8:a∈a9 i):(((List.range (w*h)).flatMap g8)++aZ h w p.val).count a=3+2*p.val:=by
 simp [fu i a w8,rX size p.val i a w8,if_pos d];omega
lemma a38 {h w k} (b5 bits) {i} (d : i < w*h) :
    ∃ w7,tG h w k b5 bits = (List.range i).flatMap g8 ++ g8 i ++ w7 := by
  let y2 := (List.range' (i+1) (w*h-(i+1))).flatMap g8
  refine ⟨y2++b1 h w k b5++(List.range (w*h)).flatMap (c3 bits)++tail (w*h),?_⟩
  let e : (List.range (w*h)).flatMap g8 = (List.range i).flatMap g8 ++ g8 i ++ y2 := by
    conv => lhs; rw [we d]
    simp [y2]
  simp [tG,f1,e]
lemma b45 {h w k} (size : 1 < w*h) (b5 bits) :
    ∀ a∈tG h w k b5 bits, ∀ d, j2 d → u4 (tG h w k b5 bits) a d := by
  intro a mem d u
  let i := a/2
  let w8 : a∈a9 i := by simp [a9,or_false,a2,a7,i]; omega
  let o : i < w*h := by
    let k1 := U5.mpr mem
    rw [tG,rY size b5 bits i a w8] at k1
    split at k1 <;> omega
  by_cases j6 : d = 0 ∨ d = 1
  · obtain ⟨w7,rW⟩ := a38 b5 bits o
    rw [rW]; exact xw _ _ i a d w8 (by simp [fu i a w8]) j6
  · let m : ∃ p : F 5, d = 3+2*p.val := by
      unfold j2 at u
      rcases u with e|e|e|e|e|e|e
      · exact (j6 (.inl e)).elim
      · exact (j6 (.inr e)).elim
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
      · exact ⟨2,e⟩
      · exact ⟨3,e⟩
      · exact ⟨4,e⟩
    obtain ⟨p,rfl⟩ := m
    obtain ⟨w7,rW⟩ := b0u b5 bits p
    rw [rW]; exact wz (mQ size _) i a _ w8 ((dF size _ _).mpr o)
      (tI size p i a o w8)
def kt (b5 : ℕ → r0) (i : ℕ) : h7 := ⟨a2 i,a7 i,b5 i⟩
lemma c3q {h w k : ℕ} (size : 1 < w*h) (b5 : ℕ → r0) (bits : ℕ → Z)
    (d : r0 → Prop) (a1 : k0) (p : F 5) {i j : ℕ} (v : i≠j) (o : i < w*h) (u : j < w*h) :
    let H := a4 (k+16) d a1 (tG h w k b5 bits)
    H (j5 p.val (kt b5 i) (kt b5 j)) ↔ H (e5 (kt b5 i)) ∧
      H (e5 (kt b5 j)) ∧ H (o4 (a9 i) (a9 j)) ∧ aP.pair i j∈cG h w p.val := by
  obtain ⟨w7,rW⟩ := b0u b5 bits p
  dsimp only
  rw [rW]
  exact zK (by omega) d a1 p _ _ v (mQ size _) ((dF size _ _).mpr o)
    ((dF size _ _).mpr u) (fun a m=> (X2.mp m).elim
      (fun x=>tI size p i a o x) (fun x=>tI size p j a u x))
end H2
end
section
namespace C3
open A2 A7
open C9 F2 A8
open A6.e6
inductive bh where
 | r1 (s:d4)
 | uF (f:b0)
def bh.a8:bh→h7 | .r1 s=>s.a8 | .uF f=>f.a8
def bh.c5:bh→Z | .r1 s=>s.c5 | .uF f=>f.c5
def bh.oG:bh→Z | .r1 _=>false | .uF _=>true
def bh.g1 (g:bh) (r:ℕ) (d:j3):w1:=match g with
 | .r1 s=>s.g1 r | .uF f=>f.g1 d
def bh.a58 (g:bh) (b:Z):bh:=match g with
 | .r1 s=>.r1 {s with c5:=b} | .uF f=>.uF {f with c5:=b}
def y1 (oG:Z):ℕ:=if oG then 8 else 43
def m2 (r:ℕ) (fV:Z):=A9.g2 (List.range (y1 fV)) (y1 fV*r)
structure j8 (r:ℕ) (allow:r0→Prop) (ts:j3) where
 fV:Z
 pos:F (m2 r fV).length
 a:F (y1 fV)
 b:F (y1 fV)
 b9:A1.g7 r ((m2 r fV).get pos)
 zF:∃g:bh,g.oG=fV∧g.a8.a2=a.val∧g.a8.a7=b.val∧
   a4 r allow (dt a b) ((m2 r fV).get pos) (g.g1 r ts)
def j8.T (i : j8 r allow ts) := (m2 r i.fV).get i.pos
def j8.R (i : j8 r allow ts) := d9 r allow (dt i.a i.b)
abbrev y8 (r : ℕ) (d : r0 → Prop) (h : j3) :=
  (i : j8 r d h) → A0.Q i.R i.T
def k7 (r : ℕ) (d : r0 → Prop) (h : j3) : q3 (y8 r d h) where
  op := fun u v i => A0.mul i.R i.b9 (u i) (v i)
  kJ := fun i => A0.j4 i.R i.T []
  fH := fun u v w => funext (fun i => A0.mul_assoc i.R i.b9 (u i) (v i) (w i))
  wE := fun u => funext (fun i => (A0.df i.R i.b9 (u i)).1)
  wD := fun u => funext (fun i => (A0.df i.R i.b9 (u i)).2)
lemma aW {r d k u w} (b3 : (k7 r d k).c4 u w)
    (i : j8 r d k) (h) :
    A0.j4 i.R i.T (u.flatMap h) = A0.j4 i.R i.T (w.flatMap h) := by
  let val : ℕ → y8 r d k := fun x j => A0.j4 j.R j.T (h x)
  have comp (z : W) : (k7 r d k).eval val z i = A0.j4 i.R i.T (z.flatMap h) := by
    induction z with
    | nil => rfl
    | cons a z m =>
      change A0.mul i.R i.b9 (val a i) _ = _
      rw [m]; rfl
  exact (comp u).symm.trans ((congrFun (b3 val) i).trans (comp w))
lemma xn {r h θ u w} (b3 : (k7 r h θ).c4 u w)
    (d : W) {x y : ℕ} (ζ : x ∈ d) (ε : y ∈ d)
    (g : bh) (n : Z) (fV : g.oG = n) (o : d.length ≤ y1 n)
    (κ : g.a8.a2 = d.idxOf x) (μ : g.a8.a7 = d.idxOf y)
    (m : A1.g7 r ((a0 d u).map d.idxOf))
    (gS : a4 r h (m8 g.a8) ((a0 d u).map d.idxOf) (g.g1 r θ)) :
    a0 [x,y] u = a0 [x,y] w := by
  let T := (a0 d u).map d.idxOf
  let j1 : ∀ a ∈ T, a < y1 n := by grind [A14, X6, q6]
  let ⟨j,eq⟩ := List.get_of_mem (A9.o1 (List.range (y1 n)) _ T
    (pV _ T m j1) (fun a ι => V9.mpr (j1 a ι)))
  let a : F (y1 n) := ⟨d.idxOf x, A14 (X6 ζ) o⟩
  let b : F (y1 n) := ⟨d.idxOf y, A14 (X6 ε) o⟩
  let ξ : m8 g.a8 = dt a b := by unfold m8 dt; rw [κ,μ]
  let i : j8 r h θ := ⟨n,j,a,b,eq.symm ▸ m,g,fV,κ,μ,eq.symm ▸ (ξ ▸ gS)⟩
  let fC := aW b3 i (fK d)
  rw [nM,nM] at fC
  let v : T = i.T := eq.symm
  change A0.j4 i.R i.T T = _ at fC
  rw [v] at fC
  let o6 : A0.cM i.R i.T i.T := ⟨_,.refl _,[],[],by simp⟩
  let k3 := ((A0.aJ i.R o6).mp fC).2
  let η : a0 [a.val,b.val] i.T = a0 [a.val,b.val] ((a0 d w).map d.idxOf) :=
    k3.y0 (P := fun z => a0 [a.val,b.val] i.T = a0 [a.val,b.val] z) rfl
      (fun ν iL => iL.trans (ν.pJ _ _ ⟨rfl,rfl⟩))
  rw [← v] at η
  rw [← gG d u ζ ε, ← gG d w ζ ε] at η
  have k (z : W) (c : ℕ) (hc : c ∈ a0 [x,y] z) : c ∈ d := by
    rcases (by simpa using q6 hc : c = x ∨ c = y) with e|e
    · exact e ▸ ζ
    · exact e ▸ ε
  simpa [fN (k u),fN (k w)] using (Φ (List.map (decode d)) η)
lemma b5r (d) (all:∀q∈d,p2 q=true):p2 (dJ d)=true:=by
 induction d with
 | nil=>rfl
 | cons q d k=>simp [dJ,p2,all q (by simp),k (fun t h=>all t (by simp [h]))]
lemma c49 (d:W):p2 (u9 d)=true:=by
 induction d with
 | nil=>rfl
 | cons a d k=>
   let every:p2 (dJ (d.map (w1.aX a)))=true:=by
     apply b5r;intro q h;obtain⟨_,_,rfl⟩:=U2.mp h;rfl
   simp [u9,p2,k,every]
lemma a1e (r o i d):p2 (i7 r o i d)=true:=by
 cases d with
 | l9=>rfl
 | x7 k=>
   let terms:p2 (dJ (k.map fun a=>w1.z6 (.count a r) (.r1 o i a)))=true:=by
     apply b5r;intro q h;obtain⟨_,_,rfl⟩:=U2.mp h;rfl
   simp [i7,dJ,p2,terms,c49]
lemma b8j (s:d4) (r a p):p2 (mW r a p (fun o=>i7 r o s.g3 s.z8))=true:=by
 induction p generalizing a with
 | nil=>exact a1e ..
 | cons h p m=>
   let k:p2 (r9 r a h.1 h.2)=true:=by
     cases c:h.2 with
     | l4 b5 d=>cases d<;>rfl
     | y7 t9 d=>rfl
   simp [mW,p2,k,m]
def bh.tail (g:bh) (r:ℕ) (d:j3):w1:=match g with
 | .r1 s=>dJ [.o2 (s.q1.length≤6),mW r (u5 s) s.q1 (fun o=>i7 r o s.g3 s.z8)]
 | .uF f=>dJ [w6 d f.a8 f.b f.aI,w6 d f.a8 f.c f.aI,.aX (if f.g4 then f.b.a7 else f.b.a2) (if f.g4 then f.c.a7 else f.c.a2)]
lemma b03 (g : bh) (r d) : p2 (g.tail r d) = true := by
  cases g with
  | r1 s => simp [bh.tail,dJ,p2,b8j]
  | uF f => simp [bh.tail,dJ,p2,wI]
lemma a31 (g : bh) (r d b) :
    (g.a58 b).g1 r d = .z6 (o5 g.a8 b) (g.tail r d) := by cases g <;> rfl
lemma c62 {r d o u v} (k3 : A0.m5 (A1.y4 r d c9) u v)
    (g : bh) (x : a4 r d (m8 g.a8) u (g.g1 r o)) :
    ∃ b, a4 r d (m8 g.a8) v ((g.a58 b).g1 r o) := by
  let n7 : g.a58 g.c5 = g := by cases g <;> rfl
  let qA := x
  rw [← n7,a31] at qA
  obtain ⟨w,length,b5,_,eq⟩ := qA.1
  let h : a4 r d c9 u (e5 g.a8) := ⟨w,length,b5,g.c5,eq⟩
  obtain ⟨ne',length',b5',b,eq'⟩ := (k3.y0 h (fun k iL => (bj k _).mp iL))
  let tail : a4 r d c9 u (g.tail r o) := mD (b03 ..) qA.2
  refine ⟨b,?_⟩
  rw [a31]
  exact ⟨⟨ne',length',b5',.inl ⟨rfl,rfl⟩,eq'⟩,mD (b03 ..) (k3.y0 tail (fun k iL => (bj k _).mp iL))⟩
end C3
end
section
open A2 A7
open A6.e6
lemma c4j {r k a1 T} (u μ) (c : k9) (z : a4 r k a1 T (c.g1 r μ))
    (U : J ℕ) (i0 : ∀ a ∈ U, U.count a = r) (dT : d0 r U)
    (x y) (flip : w3 r k U x y)
    (val h)
    (ζ : ∀ a ∈ U, A0.j4 (d9 r k a1) T (h a) = val a)
    (hR : A0.eval (d9 r k a1) u val U ≠ A0.zero (d9 r k a1) T)
    (s) (v : vL (u3 c s) h x y) :
    lC r k μ U x y := by
  let ε : A1.g7 r U := by
    intro a
    by_cases ξ : a ∈ U
    · exact Nat.le_of_eq (i0 a ξ)
    · simp [U7.mpr ξ]
  let ⟨τ,κ,ι,_⟩ := eD ε flip
  let pos : 0 < r := by omega
  let ⟨w,d2,ν⟩ := a3q c s false v
  let dM : p4 U h r w (z7 c s false) :=
    ⟨d2.elim (fun eq => eq ▸ κ) (fun eq => eq ▸ ι),ν⟩
  let m := fun a : ℕ => [a]
  let θ : K0.l1 U m (fun _ => True) :=
    ⟨fun _ _ _ => rfl, fun _ _ f => (f True.intro).elim⟩
  let gN : U.flatMap m = U := by simp [m]
  let m7 : gn r k a1 (U.flatMap m) (fun _ => True) w 6 := by
    rw [gN]
    intro t _
    refine ⟨True.intro,?_⟩
    intro i _ a gh
    let ⟨j,η⟩ := gh
    exact ⟨True.intro,i0 a (n0 _ _ (a,j) (η.subset (by simp)))⟩
  let ⟨_,_,_,_,_,_,_,read,_⟩ := fA u val U h ζ hR μ c z
    s false w τ dM θ (gN.symm ▸ ε) m7
  rw [gN] at read
  let R := d9 r k a1
  let ev := A0.bV R u val U h ζ
  let o6 := (A0.dc R).mp (ev ▸ hR)
  let o := A0.qN R u o6
  let d := cK U h r
  refine ⟨hK d c,s,?_,?_⟩
  · rw [vh]
    rcases v with ⟨υ,σ⟩|⟨π,ρ⟩
    · exact .inl ⟨cN pos o ⟨κ,υ⟩,cN pos o ⟨ι,σ⟩⟩
    · exact .inr ⟨cN pos o ⟨ι,π⟩,cN pos o ⟨κ,ρ⟩⟩
  · rw [th]; exact read dT
lemma b3j {r d a1 T} (m : A0.g7 r T)
    (u) (c : k9) (k : a4 r d a1 T (c.g1 r u))
    (U : J ℕ) (i0 : ∀ a ∈ U, U.count a = r) (dT : d0 r U)
    (x y) (flip : w3 r d U x y) (h)
    (o6 : A0.cM (d9 r d a1) T (U.flatMap h))
    (s) (o : vL (u3 c s) h x y) : lC r d u U x y := by
  let R := d9 r d a1
  let val := fun a => A0.j4 R T (h a)
  apply c4j m u c k U i0 dT x y flip val h (fun _ _ => rfl) _ s o
  rw [A0.bV R m val U h (fun _ _ => rfl)]
  exact (A0.dc R).mpr o6
end
section
namespace B0
open A2
variable {n : Nat} {M : b2 n}
lemma b06 {a b} (h:a≠b):b=!a:=by
 cases a<;>cases b<;>simp_all
lemma tR (n) : H3.a26 (e7 n) where
  oN := by
    rintro _ _ ⟨p,q,rfl,rfl,d⟩
    exact ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,b06 d.2.2.2.2.2.1⟩
  a0n := by
    rintro _ _ ⟨p,q,rfl,rfl,d⟩
    exact ⟨d.1,d.2.1,d.2.2.1.s,d.2.2.2.1.s,d.2.2.2.2.1.s,b06 d.2.2.2.2.2.1⟩
lemma b4k (i):au (i+1)=!au i:=by grind [au]
lemma a55 {b} {p:Prop} [Decidable p] (h:b=true↔p):b=decide p:=by
 cases b<;>by_cases d:p<;>simp_all
def a9m (A : J1.i6 (d3 M) (e7 n)) :
    i6 M (A.y1+1) (A.cS+1) where
  jP := by omega
  gx := by omega
  b5 := A.vD
  dA := fun _ u _ o => A.d3 _ _ (by omega) (by omega)
  right := fun _ u _ o => A.oN _ _ (by omega) (by omega)
  r5 := fun _ u _ o => A.a0n _ _ (by omega) (by omega)
  al := by
    intro y u x o
    have m : y ≤ A.cS := by omega
    have k : x ≤ A.y1 := by omega
    have h := A.iH y x m k
    have d := A.left y x m k
    refine ⟨a55 d,a55 ((A.right y x m k).trans (by omega)),a55 h,
      a55 ((A.f4 y x m k).trans (by omega)),?_,?_⟩
    · clear h d u
      induction y with
      | zero =>
        let ⟨p,eq,z⟩ := A.d3 0 x (by omega) k
        have iH := (A.iH 0 x (by omega) k).mpr rfl
        rw [←eq] at iH ⊢
        exact (z.2.2.2.2.2.1 iH).1
      | succ y v =>
        have w := (tR n).a0n _ _ (A.a0n y x (by omega) k)
        rw [w.2.2.2.2.2,v (by omega),b4k]
    · clear h d o
      induction x with
      | zero =>
        let ⟨p,eq,z⟩ := A.d3 y 0 m (by omega)
        have left := (A.left y 0 m (by omega)).mpr rfl
        rw [←eq] at left ⊢
        exact z.2.2.2.2.1 left
      | succ x v =>
        let w := (tR n).oN _ _ (A.oN y x m (by omega))
        rw [w.2.2.2.2.2,v (by omega),b4k]
noncomputable def a6y (A : J1.i6 (d3 M) (e7 n)) :
    ah M (A.y1+1) A.cS := by
  simpa using b9h (a9m A)
end B0
end
section
namespace H2
open B4 G0 A2 A6.e6
lemma b5n (n) (w:J ℕ) {a j} (k:n a≤j) (m:j < n a+w.count a):(a,j)∈g9 n w:=by
 let ⟨p,t,e,h⟩:=um w a (j-n a) (by omega)
 grind [w9,g9,c8]
lemma a2v (l t:J ℕ) (a i b j) (d:i < l.count a) (h:l.count b≤j) (z6:j < (l++t).count b):ae (l++t) [(a,i),(b,j)]:=by grind [w9,c8,ae,e9,g9,b5n]
lemma uc {h w k} (size : 1 < w*h) (b5 bits)
    (o : r0 → Prop) (a1) {i j a b e f} (x : i < j) (last : j < w*h)
    (y : a∈a9 i) (v : b∈a9 j) (z : e < 3) (ε : f < 3) :
    a4 (k+16) o a1 (tG h w k b5 bits) (aA a e b f) := by
  refine ⟨?_,?_⟩
  · grind
  · obtain ⟨w7,rW⟩ := a38 b5 bits last
    let d := rY (k:=k) size b5 bits j b v
    rw [if_pos last] at d
    change (tG h w k b5 bits).count b = _ at d
    rw [rW,T7] at d ⊢
    apply a2v
    · simpa [fu i a y,x] using z
    · simp [fu j b v]
    · omega
lemma b2w {h w k} (size : 1 < w*h) (b5 bits)
    (d : r0 → Prop) (a1) {i j} (x : i≠j) (u : i < w*h) (v : j < w*h) :
    a4 (k+16) d a1 (tG h w k b5 bits) (o4 (a9 i) (a9 j)) := by
  by_cases e : i < j
  · apply Or.inl
    exact (C9.s4 ..).mpr
      (fun _ o _ m => uc size b5 bits d a1 e v o m (by decide) (by decide))
  · apply Or.inr
    exact (C9.s4 ..).mpr
      (fun _ o _ m => uc size b5 bits d a1 (by omega : j < i) u o m (by decide) (by decide))
lemma b4z {h w k} (size : 1 < w*h) (b5 bits)
    (d : r0 → Prop) (a1) {i j} (m : i < j) (last : j < w*h) :
    a4 (k+16) d a1 (tG h w k b5 bits) (aA (a2 i) 0 (a2 j) 0) :=
  uc size b5 bits d a1 m last (by simp [a9]) (by simp [a9]) (by decide) (by decide)
lemma wA {h w y x} (m:y < h) (u:x+1 < w):∃l t,fG h w=l++bA w y x::bA w y (x+1)::t:=by
 let d:=List.range' (x+1+1) (w-(x+1+1))
 let k:=we u
 rw [List.range_succ] at k
 change List.range w=(List.range x++[x])++(x+1)::d at k
 let xF:=fun z=>(List.range w).map (bA w z)
 refine⟨(List.range y).flatMap xF++(List.range x).map (bA w y),d.map (bA w y)++(List.range' (y+1) (h-(y+1))).flatMap xF,?_⟩
 unfold fG
 rw [(we m),V4,U0]
 change _++(xF y++_)=_
 let u0:xF y=(List.range x).map (bA w y)++bA w y x::bA w y (x+1)::d.map (bA w y):=by
   unfold xF;rw [k];simp
 rw [u0];simp [xF]
lemma b3z {h w k} (b5) {i a} (w8:a∈a9 i) (d:i < w*h):((List.range k).flatMap (oB (w*h) b5)).count a=k:=by
 let z:=a0p (h:=h) (w:=w) (k:=k) b5 i a w8
 rw [if_pos d,lE,U8,jz _ i a (by simpa [a9] using w8),
   ig (oK h w) ((iP h w i).mpr d)] at z
 omega
lemma b31 {h w k} (size : 1 < w*h) (b5 bits)
    (o : r0 → Prop) (a1) {y x} (ζ : y < h) (ι : x+1 < w) :
    a4 (k+16) o a1 (tG h w k b5 bits)
      (aA (a2 (bA w y x)) (13+k) (a2 (bA w y (x+1))) (13+k)) := by
  let i := bA w y x
  let j := bA w y (x+1)
  let ν : i < w*h := ek ζ (by omega)
  let θ : j < w*h := ek ζ ι
  let ⟨l,t,rW⟩ := wA ζ ι
  let κ := oK h w
  rw [rW] at κ
  let z := List.pairwise_append.mp κ
  let η : j∉l ++ [i] := by
    intro m
    rcases X2.mp m with m|m
    · exact z.2.2 j m j (by simp [j]) rfl
    · grind
  let r8 := (List.range (w*h)).flatMap g8 ++ aZ h w 5 ++
    (List.range k).flatMap (oB (w*h) b5)
  let L := r8 ++ (l++[i]).flatMap a9
  let Z := (j::t).flatMap a9 ++ (List.range (w*h)).flatMap (c3 bits) ++ tail (w*h)
  let ε : tG h w k b5 bits = L++Z := by
    change fG h w = l++i::j::t at rW
    simp [tG,f1,b1,lE,rW,L,Z,r8]
  have v (u : ℕ) (hu : u < w*h) : r8.count (a2 u) = 13+k := by
    let w8 : a2 u∈a9 u := by simp [a9]
    simp [r8,fu u _ w8,rX size 5 u _ w8,b3z b5 w8 hu,hu]; omega
  let left : 13+k < L.count (a2 i) := by
    let one := U5.mpr (show i∈l++[i] by simp)
    dsimp only [L]
    rw [U8,jz _ i _ (.inl rfl),v i ν]; omega
  let right : L.count (a2 j) = 13+k := by
    dsimp only [L]
    rw [U8,jz _ j _ (.inl rfl),v j θ,U7.mpr η,Nat.add_zero]
  let d := rY (k:=k) size b5 bits j (a2 j) (by simp [a9])
  rw [if_pos θ] at d
  change (tG h w k b5 bits).count (a2 j) = _ at d
  change a4 (k+16) o a1 (tG h w k b5 bits) (aA (a2 i) (13+k) (a2 j) (13+k))
  rw [ε] at d ⊢
  refine ⟨?_,a2v _ _ _ _ _ _ left (by omega) (by omega)⟩
  intro e m
  rcases (show e = (_,13+k) ∨ e = (_,13+k) by simpa using m) with rfl|rfl <;> dsimp <;> omega
end H2
end
section
open A2 A7 F2
open C9 A6.e6 A5
lemma xK (d) (inj:z0 d) (a b) (w:W):d8 (d a) (d b) (w.map d)=d8 a b w:=by
 induction w with
 | nil=>rfl
 | cons c t k=>
   cases t with
   | nil=>simp [d8,gI]
   | cons z t=>
     change gI _ _ (some (d c)) (some (d z))+_=gI _ _ (some c) (some z)+_
     let m:d c=d a↔c=a:=⟨fun e=>inj e,Φ d⟩
     let h:d z=d b↔z=b:=⟨fun e=>inj e,Φ d⟩
     simp [gI,m,h,←k]
lemma nZ {r a b w} (d:0 < r) (r7:l3 r w a b):a∈w∧b∈w:=by
 let l:=ce a b (b+1) (by omega) w
 let r':=kj a (a+1) b (by omega) w
 let tail:=gP b w
 unfold l3 at r7
 rw [n2] at l tail
 rw [n2] at r'
 rw [n2] at tail
 exact⟨U5.mp (by omega),U5.mp (by omega)⟩
lemma a03 {r:ℕ} (h:0 < r) (d:ℕ→ℕ) (inj:z0 d) (w:W) (a b:ℕ) (n7:n4 r (w.map d) (d a) (d b)):n4 r w a b:=by
 let ⟨m,k,k3⟩:=n7
 simp [n2,dZ d inj] at m k
 refine⟨n2 .. |>.trans m,n2 .. |>.trans k,?_⟩
 have a3u (j) (p:y9 (l3 r (w.map d)) (d a) j):
     ∀b',j=d b'→y9 (l3 r w) a b':=by
   induction p with
   | refl=>intro b' e;have o:=inj e;exact o▸A5.y9.refl _
   | @n8 y z prev last ih=>
     intro b' eq;subst z
     obtain⟨c,_,rfl⟩:=U2.mp (last.elim (fun v=>(nZ h v).1) (fun u=>(nZ h u).2))
     apply y9.n8 (ih c rfl)
     simpa [l3,xK d inj] using last
 exact a3u _ k3 b rfl
lemma tq {r:ℕ} (k:0 < r) (d:ℕ→ℕ) (inj:z0 d) (w:W) (a b:ℕ) (h:¬n4 r w a b):¬n4 r (w.map d) (d a) (d b):=
 fun n7=>h (a03 k d inj w a b n7)
lemma qY {r k v x w o i a} (d) (inj:z0 d) (h:a4 r k v w (.r1 o i a)):a4 r k x (w.map d) (.r1 (d o) i (d a)):=by
 let ⟨u,j,m⟩:=h
 exact⟨u,j,pK d inj m⟩
lemma a3t {r k v y w o i} (z:0 < r) (d) (inj:z0 d) (fV) (h:a4 r k v w (i7 r o i fV)):a4 r k y (w.map d) (i7 r (d o) i (ck d fV)):=by
 cases fV with
 | l9 a=>
   exact⟨qY d inj h.1,by simpa [a4,dZ d inj] using h.2⟩
 | x7 ζ=>
   let iL:=(E4.aN _).mp h.2.1
   let a21:((o::ζ).map d).Pairwise (fun a b=>¬n4 r (w.map d) a b):=
     iL.map d (fun a b x=>tq z d inj w a b x)
   refine⟨by simpa [A2.a4] using h.1,(E4.aN _).mpr a21,?_,True.intro⟩
   apply (oC _).mpr
   intro q mem
   obtain⟨b,m,rfl⟩:=U2.mp mem
   obtain⟨a,ε,rfl⟩:=U2.mp m
   let u:a4 r k v w (.z6 (.count a r) (.r1 o i a)):=
     ((oC _).mp h.2.2.1) _ (W4 ε)
   exact⟨(dZ d inj w a).trans u.1,qY d inj u.2⟩
lemma b6q {r k m w} (d) (inj:z0 d) (s:d4) (h:a4 r k m w (s.g1 r)):a4 r k (m8 (p5 d s).a8) (w.map d) ((p5 d s).g1 r):=by
 let length:s.a8.b5.length+16=r:=h.1.2.1
 let ⟨o,x9,term⟩:=hO s h
 let c6':u5 (p5 d s)=d (u5 s):=by
   cases d2:s.w2<;>simp [p5,u5,e8,d2]
 refine⟨pT d inj s.a8 s.c5 h.1,by simpa [p5,q5,A2.a4] using o,?_,True.intro⟩
 apply (jJ ..).mpr
 change aj _ _ _ _ (u5 (p5 d s)) (q5 d s.q1)∧a4 _ _ _ _
   (i7 r (f9 (u5 (p5 d s)) (q5 d s.q1)) s.g3 (ck d s.z8))
 rw [c6',bJ]
 exact⟨a2z d inj _ _ x9,a3t (by omega) d inj _ term⟩
lemma zW {r k m o w} (d) (inj:z0 d) (v u:W) (h:a4 r k m w (r3 v u)):a4 r k o (w.map d) (r3 (v.map d) (u.map d)):=by
 apply (s4 _ _).mpr
 rintro x z y ζ
 obtain⟨a,ε,rfl⟩:=U2.mp z
 obtain⟨b,η,rfl⟩:=U2.mp ζ
 exact ia d inj [(a,2),(b,0)] ((s4 _ _).mp h a ε b η)
lemma a2w {r h m k w} (d:ℕ→ℕ) (inj:z0 d) (t9:ℕ) (a b:h7) (y7:a4 r h m w (j5 t9 a b)):a4 r h k (w.map d) (j5 t9 (e8 d a) (e8 d b)):=by
 refine⟨gy d inj y7.1,gy d inj y7.2.1,?_,?_,True.intro⟩
 · rcases y7.2.2.1 with f | o
   · exact Or.inl (zW d inj (a9 a) (a9 b) f)
   · exact Or.inr (zW d inj (a9 b) (a9 a) o)
 · let i:=3+2*t9
   exact ia d inj [(a.a2,i),(a.a7,i),(b.a2,i),(b.a7,i),(a.a2,i+1),(a.a7,i+1),(b.a2,i+1),(b.a7,i+1)] y7.2.2.2.1
lemma a13 {r k o m w} (d:ℕ→ℕ) (inj:z0 d) (u:j3) (a b:h7) (h:a4 r k o w (j7 u a b)):a4 r k m (w.map d) (j7 u (e8 d a) (e8 d b)):=
 ⟨h.1,a2w d inj _ a b h.2.1,ia d inj [(a.a2,13+a.b5.length),(b.a2,13+a.b5.length)] h.2.2.1,True.intro⟩
lemma a4r {r k o m w} (d:ℕ→ℕ) (inj:z0 d) (u:j3) (a b:h7) (h:a4 r k o w (s6 u a b)):a4 r k m (w.map d) (s6 u (e8 d a) (e8 d b)):=
 ⟨h.1,a2w d inj _ a b h.2⟩
lemma tx {r k o m w} (d : ℕ → ℕ) (inj : z0 d)
    (u : j3) (a b : h7) (aI : Dir) (h : a4 r k o w (w6 u a b aI)) :
    a4 r k m (w.map d) (w6 u (e8 d a) (e8 d b) aI) := by
  cases aI <;> first | exact a13 d inj _ _ _ h | exact a4r d inj _ _ _ h
lemma b3o {r k o w} (d:ℕ→ℕ) (inj:z0 d) (m:j3) (f:b0) (h:a4 r k o w (f.g1 m)):a4 r k (m8 (lX d f).a8) (w.map d) ((lX d f).g1 m):=by
 let length:=h.1.2.1
 refine⟨pT d inj f.a8 f.c5 h.1,tx d inj m f.a8 f.b f.aI h.2.1,tx d inj m f.a8 f.c f.aI h.2.2.1,?_,True.intro⟩
 cases e:f.g4<;>simpa [lX,e8,e,a4] using
   tq (by omega) d inj w _ _ h.2.2.2.1
lemma a74 {r k o u} (keep:W) (s:d4) (x:s.a8.a2∈keep) (v:s.a8.a7∈keep) (h:a4 r k o (a0 keep u) (s.g1 r)):∃s':d4,s'.a8.a2=keep.idxOf s.a8.a2∧s'.a8.a7=keep.idxOf s.a8.a7∧s'.c5=s.c5∧s'.z8=ck (n8 keep) s.z8∧a4 r k (m8 s'.a8) ((a0 keep u).map keep.idxOf) (s'.g1 r):=by
 let d:=n8 keep
 exact⟨p5 d s,by simp [p5,e8,d,n8,x],by simp [p5,e8,d,n8,v],
   rfl,rfl,by simpa [←(gW (keep:=keep) (w:=a0 keep u) (fun _ m=>q6 m)),d] using b6q d (dy keep) s h⟩
lemma a7k {r k v u} (keep:W) (o:j3) (f:b0) (y:f.a8.a2∈keep) (x:f.a8.a7∈keep) (h:a4 r k v (a0 keep u) (f.g1 o)):∃f':b0,f'.a8.a2=keep.idxOf f.a8.a2∧f'.a8.a7=keep.idxOf f.a8.a7∧f'.c5=f.c5∧a4 r k (m8 f'.a8) ((a0 keep u).map keep.idxOf) (f'.g1 o):=by
 let d:=n8 keep
 exact⟨lX d f,by simp [lX,e8,d,n8,y],by simp [lX,e8,d,n8,x],
   rfl,by simpa [←(gW (keep:=keep) (w:=a0 keep u) (fun _ m=>q6 m)),d] using b3o d (dy keep) o f h⟩
lemma b9o {r:ℕ} {u keep:W} (h:A1.g7 r (a0 keep u)):A1.g7 r ((a0 keep u).map keep.idxOf):=by
 rw [←gW (keep:=keep) (w:=a0 keep u) (fun _ m=>q6 m)]
 exact rJ _ (dy keep) h
lemma a8r {r m u} (b9 : A1.g7 r u) (ε)
    (k : C3.bh)
    (v : a4 r m (m8 k.a8) u (k.g1 r ε)) :
    ∃ (d : W) (g : C3.bh),
      d.length ≤ C3.y1 k.oG ∧ k.a8.a2 ∈ d ∧
      k.a8.a7 ∈ d ∧ g.oG = k.oG ∧
      g.a8.a2 = d.idxOf k.a8.a2 ∧ g.a8.a7 = d.idxOf k.a8.a7 ∧
      A1.g7 r ((a0 d u).map d.idxOf) ∧
      a4 r m (m8 g.a8) ((a0 d u).map d.idxOf) (g.g1 r ε) := by
  cases k with
  | r1 s =>
    cases fV : s.z8 with
    | l9 η =>
      let ⟨o,x9,term⟩ := hO s v
      rw [fV] at term
      obtain ⟨⟨aS,inside⟩,defic⟩ := term
      let last := f9 (u5 s) s.q1
      let jw : eI r m (m8 s.a8) u (u5 s) last 6 := ⟨s.q1,x9,rfl,o⟩
      obtain ⟨d,s',len',x,w,y,ζ,_,_,_,z,gS⟩ :=
        qH b9 s.a8 s.c5 s.w2 last s.g3 η v.1 jw aS inside defic
      exact ⟨d,.r1 s',A03 len' (by decide : 9 ≤ 43),x,w,rfl,y,ζ,z,gS⟩
    | x7 θ =>
      let length := v.1.2.1
      obtain ⟨d,o,x,w,_,z,h⟩ :=
        a18 (by omega) b9 s θ fV v
      let ⟨s',y,ζ,_,_,gS⟩ := a74 d s x w h
      exact ⟨d,.r1 s',o,x,w,rfl,y,ζ,b9o z,gS⟩
  | uF f =>
    let length := v.1.2.1
    obtain ⟨d,o,mem,z,h⟩ :=
      gE (by omega) b9 ε f v
    let x := mem f.a8.a2 (by simp [a9])
    let w := mem f.a8.a7 (by simp [a9])
    let ⟨f',y,ζ,_,gS⟩ := a7k d ε f x w h
    exact ⟨d,.uF f',o,x,w,rfl,y,ζ,b9o z,gS⟩
end
section
open A2 C3 D3
open A8
lemma n1 {A:W} {w:W} {k:ℕ} (mem:w∈A9.g2 A k):∀a∈w,a∈A:=by
 induction k generalizing w with
 | zero=>simp [A9.g2] at mem;simp [mem]
 | succ k u=>
   rcases U4.mp mem with e|y2
   · simp [e]
   · grind
lemma i0 {r d a1 θ u w x y} (z : A1.g7 r u)
    (m : (k7 r d θ).c4 u w) (flip : w3 r d u x y)
    (o0 : A6.e6.a0 [x,y] u ≠ A6.e6.a0 [x,y] w) :
    cX r d a1 u x y := by
  let ⟨b5,c5,cW⟩ := a2m z flip
  let n : h7 := ⟨x,y,b5⟩
  intro t jw i r1 o gh
  apply T6
  intro ν
  let ι : u.count o < r := by have := z o; omega
  let mW : ∃ s : Z, eI r d a1 u (if s then n.a7 else n.a2) t 6 :=
    jw.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  let ⟨s,h⟩ := mW
  obtain ⟨k,c,μ,η,ε,κ,ζ,_,_,_,v,q⟩ :=
    F2.qH z n c5 s t i o cW h r1 gh ι
  apply o0
  exact xn m k η ε (.r1 c) false rfl
    (by change k.length ≤ 43; omega) κ ζ v q
end
section
namespace J2
open A2 A7
open C5
def c52 (r:ℕ) (d:r0→Prop) (eY:ℕ→ℕ→Prop) (s t:W):=
 ∃(x y:ℕ) (f:A1.d7 ℕ) (b:Z) (l k:W),eY x y∧
  f.p=[x]∧f.q=[y]∧f.c4 r d (fun _ _=>False)∧
  s=d2 f l k b∧t=d2 f l k (!b)
abbrev Chain (r:ℕ) (d:r0→Prop) (eY:ℕ→ℕ→Prop):=
 A0.m5 (c52 r d eY)
lemma b62 {r d eY U V} (k3:Chain r d eY U V) (a):a∈U↔a∈V:=by
 induction k3 with
 | refl=>rfl
 | aF _ h m=>
   obtain⟨x,y,f,b,l,k,_,_,_,_,rfl,rfl⟩:=h
   exact m.trans (jY f l k b a)
lemma b58 {r d eY a1 T U V} (m : A0.g7 r T)
    (k3 : Chain r d eY U V) (h)
    (clear : ∀ x y, eY x y → oU a1 h x y) :
    A0.j4 (d9 r d a1) T (U.flatMap h) =
      A0.j4 (d9 r d a1) T (V.flatMap h) := by
  induction k3 with
  | refl => rfl
  | aF _ u v =>
    obtain ⟨x,y,f,b,l,k,pair,w,o,b3,rfl,rfl⟩ := u
    exact v.trans (tu m f l k b x y w o b3 h (clear x y pair))
structure rN (r:ℕ) (allow:r0→Prop) (ts:j3) (endWord:Z→W) where
 eY:ℕ→ℕ→Prop
 k3:Chain r allow eY (endWord false) (endWord true)
 i0:∀b,∀a∈endWord b,(endWord b).count a=r
 bF:∀b,d0 r (endWord b)
 jN:∀b x y,eY x y→w3 r allow (endWord b) x y
 a0d:∀b x y,eY x y→¬lC r allow ts (endWord b) x y
lemma c59 {r o eY a1 T} (k:A0.g7 r T) (c:k9) (only:lJ a1 c) (d:Z→W) (k3:Chain r o eY (d false) (d true)) (val:ℕ→A0.Q (d9 r o a1) T) (reject:∀(b:Z) (h:ℕ→W),A0.cM (d9 r o a1) T ((d b).flatMap h)→∀x y,eY x y→∀s,¬vL (u3 c s) h x y):A0.eval (d9 r o a1) k val (d false)=A0.eval (d9 r o a1) k val (d true):=by
 classical
 apply T6
 intro w
 let R:=d9 r o a1
 let hR:∃b:Z,A0.eval R k val (d b)≠A0.zero R T:=by
   by_cases h:A0.eval R k val (d false)≠A0.zero R T
   · exact⟨false,h⟩
   · exact⟨true,fun e=>w ((Classical.not_not.mp h).trans e.symm)⟩
 let ⟨b,θ⟩:=hR
 have u (a:ℕ) (ha:a∈d b):=
   A0.z5 R (val a) (A0.mw R k val _ θ a ha)
 let h (a:ℕ):=if yes:a∈d b then (u a yes).choose else []
 have η (a) (mem:a∈d b):A0.j4 R T (h a)=val a:=by
   simpa [h,dif_pos mem] using (u a mem).choose_spec.2
 let dE:=A0.bV R k val _ h η
 let o6:=(A0.dc R).mp (dE▸θ)
 have clear (x y) (use:eY x y):oU a1 h x y:=by
   intro a ι z κ
   let ε:¬(a1 a z∨a1 z a):=by
     intro gI
     let ⟨s,ζ⟩:=a6r only ⟨a,ι,z,κ,gI⟩
     exact reject b h o6 x y use s ζ
   exact⟨fun e=>ε (.inl e),fun e=>ε (.inr e)⟩
 have v (s:Z) (a) (m:a∈d s):a∈d b:=by
   cases s<;>cases b
   · exact m
   · exact (b62 k3 a).mp m
   · exact (b62 k3 a).mpr m
   · exact m
 apply w
 rw [A0.bV R k val (d false) h (fun a m=>η a (v false a m)),A0.bV R k val (d true) h (fun a m=>η a (v true a m))]
 exact b58 k k3 h clear
lemma kK {r k v a1 T} (m : A0.g7 r T)
    (d : Z → W) (w4 : rN r k v d)
    (c : k9) (only : lJ a1 c) (o : a4 r k a1 T (c.g1 r v))
    (val : ℕ → A0.Q (d9 r k a1) T) :
    A0.eval (d9 r k a1) m val (d false) =
      A0.eval (d9 r k a1) m val (d true) := by
  apply c59 m c only d w4.k3 val
  intro b h o6 x y eY s u
  apply w4.a0d b x y eY
  exact b3j m v c o (d b) (w4.i0 b)
    (w4.bF b) x y (w4.jN b x y eY) h o6 s u
end J2
end
section
open A2 A7 C3
open A6.e6
lemma uU {x y u w} (n:h7) (m:nn n x y) (d:a0 [x,y] u≠a0 [x,y] w):a0 [n.a2,n.a7] u≠a0 [n.a2,n.a7] w:=by
 rcases m with ⟨a,b⟩|⟨a,b⟩
 · simpa [a,b] using d
 · simpa [a,b,v7 y x] using d
lemma yS {r allow ts u₀ w v x y} (cap₀ : A1.g7 r u₀)
    (t0 : (k7 r allow ts).c4 u₀ w)
    (o0 : a0 [x,y] u₀ ≠ a0 [x,y] w)
    (k3 : A0.m5 (A1.y4 r allow c9) u₀ v)
    (g : bh) (a8 : nn g.a8 x y) :
    ¬ a4 r allow (m8 g.a8) v (g.g1 r ts) := by
  intro k
  let ⟨b,gN⟩ := c62 (k3.symm A1.y4.symm) g k
  let c := g.a58 b
  let n7 : c.a8 = g.a8 := by cases g <;> rfl
  let ⟨d,f,m,z,o,fV,ε,u,h,read⟩ := a8r cap₀ ts c (n7.symm ▸ gN)
  exact (uU c.a8 (n7 ▸ a8) o0)
    (xn t0 d z o f c.oG fV m ε u h read)
lemma a5y {r allow a1 ts u₀ w v x y} (cap₀ : A1.g7 r u₀)
    (t0 : (k7 r allow ts).c4 u₀ w)
    (o0 : a0 [x,y] u₀ ≠ a0 [x,y] w)
    (k3 : A0.m5 (A1.y4 r allow c9) u₀ v)
    (flip₀ : w3 r allow u₀ x y) (o : A1.g7 r v) (d : w3 r allow v x y)
    (dT : d0 r v) : qU r allow a1 v x y 4 := by
  let m : cX r allow a1 v x y :=
    td k3 (i0 cap₀ t0 flip₀ o0)
  apply qp m dT
  intro t k i ζ z read
  let ⟨b5,c5,cW⟩ := a2m o d
  let n : h7 := ⟨x,y,b5⟩
  let gI : ∃ d2 : Z, eI r allow a1 v (if d2 then n.a7 else n.a2) t 6 :=
    k.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  let ⟨d2,p,x9,ε,u⟩ := gI
  let s : d4 := ⟨n,c5,d2,p,i,.x7 z⟩
  apply yS cap₀ t0 o0 k3 (.r1 s) (.inl ⟨rfl,rfl⟩)
  refine ⟨cW,u,?_,True.intro⟩
  apply (jJ ..).mpr
  exact ⟨hA _ _ x9,ε.symm ▸ C9.mD (C3.a1e r t i (.x7 z)) read⟩
def v1 (r:ℕ) (d:r0→Prop) (h:j3) (v:W) (x y:ℕ):=
 ∃(e:a3) (s:Z),nn (u3 (.r7 e) s) x y∧
  a4 r d (fF id (.r7 e)) v (e.g1 h)
lemma c1f {r allow ts u₀ w v x y} (cap₀ : A1.g7 r u₀)
    (t0 : (k7 r allow ts).c4 u₀ w)
    (o0 : a0 [x,y] u₀ ≠ a0 [x,y] w)
    (k3 : A0.m5 (A1.y4 r allow c9) u₀ v)
    (d : lC r allow ts v x y) : v1 r allow ts v x y := by
  let ⟨c,s,a8,read⟩ := d
  cases c with
  | r1 p => exact False.elim (yS cap₀ t0 o0 k3 (.r1 p) a8 read)
  | v8 f => exact False.elim (yS cap₀ t0 o0 k3 (.uF f) a8 read)
  | r7 e => exact ⟨e,s,a8,read⟩
end
section
open A2 A7
open C3 C5
open F9 A6.e6
lemma kK {r d a1 T} (h : A0.g7 r T)
    (z : j3) (c : k9) (only : lJ a1 c) (m : a4 r d a1 T (c.g1 r z))
    (f : A1.d7 ℕ) (l k : W) (x y : ℕ) (ν : f.p = [x]) (κ : f.q = [y])
    (ι : f.c4 r d c9) (o : A1.g7 r (d2 f l k false))
    (u₀ w : W) (cap₀ : A1.g7 r u₀) (t0 : (k7 r d z).c4 u₀ w)
    (flip₀ : w3 r d u₀ x y) (o0 : a0 [x,y] u₀ ≠ a0 [x,y] w)
    (k3 : A0.m5 (A1.y4 r d c9) u₀ (d2 f l k false))
    (dT : d0 r (d2 f l k false))
    (gK : ∀ b, ¬ v1 r d z (d2 f l k b) x y)
    (v : ℕ → A0.Q (d9 r d a1) T) :
    let keep := u6 r d c9 (d2 f l k false) x y
    A0.eval (d9 r d a1) h v (k6 (d2 f l k false) keep) =
    A0.eval (d9 r d a1) h v (k6 (d2 f l k true) keep) := by
  let θ : A1.y4 r d c9 (d2 f l k false) (d2 f l k true) :=
    ⟨f,false,l,k,ι,rfl,rfl,o⟩
  apply T6
  intro ε
  let u : A0.eval (d9 r d a1) h v (gf r d c9 (d2 f l k false) x y) ≠
      A0.eval (d9 r d a1) h v (gf r d c9 (d2 f l k true) x y) := by
    intro eq
    apply ε
    dsimp only
    rw [pA (d2 f l k true) (wM (a1 := c9) θ x y)]
    exact eq
  let ⟨b,ζ⟩ := a3z h z c only m f l k x y ν κ ι o u₀
    (i0 cap₀ t0 flip₀ o0) k3 dT v u
  let μ : A0.m5 (A1.y4 r d c9) u₀ (d2 f l k b) := by
    cases b; exact k3; exact .aF k3 θ
  exact gK b (c1f cap₀ t0 o0 μ ζ)
lemma dS (val) (i : j8 r allow ts) (w) :
    (k7 r allow ts).eval val w i = A0.eval i.R i.b9 (fun x => val x i) w := by
  induction w with
  | nil => rfl
  | cons x w d => exact Φ (A0.mul i.R i.b9 (val x i)) d
lemma qV (i : j8 r allow ts) : ∃ c : k9,
    lJ (dt i.a i.b) c ∧
    a4 r allow (dt i.a i.b) i.T (c.g1 r ts) := by
  let ⟨g,_,m,k,d⟩ := i.zF
  cases g with
  | r1 s =>
    refine ⟨.r1 s,?_,d⟩
    intro a b h; exact ⟨false,.inl ⟨m.trans h.1.s,k.trans h.2.s⟩⟩
  | uF f =>
    refine ⟨.v8 f,?_,d⟩
    intro a b h; exact ⟨false,.inl ⟨m.trans h.1.s,k.trans h.2.s⟩⟩
end
section
open A2 A7
open C3 C9 A6.e6
lemma b9g {a b} (h:a≠b) (s t:r0) (p q) (d:s.length=t.length) (eq:s.flatMap (pair a b)++p=t.flatMap (pair a b)++q):s=t:=by
 induction s generalizing t with
 | nil=>cases t<;>simp_all
 | cons x s m=>
   cases t with
   | nil=>simp at d
   | cons y t=>
     let k:s.length=t.length:=by simpa using d
     cases x<;>cases y<;>simp [pair,h,V2 h] at eq ⊢
     all_goals exact m _ k eq
lemma uD {r d a1 w} (a b:h7) (own:a.a2=b.a2) (a7:a.a7=b.a7) (u:a4 r d a1 w (e5 a)) (k:a4 r d a1 w (e5 b)):a=b:=by
 let ⟨x,y,s⟩:=a;obtain⟨z,t,v⟩:=b
 dsimp at own a7;subst z;subst t
 let ⟨ε,h,_,i,m⟩:=u
 let ⟨_,len',_,j,o⟩:=k
 change s.length+16=r at h;change v.length+16=r at len'
 let e:d5 x y s i=d5 x y v j:=m.s.trans o
 let aE:=[x,x,y,x,y,y]++(List.replicate 5 [x,y,x,y]).flatten
 let w7:=fun c5=>[x,y]++(pair x y c5++[x,y])
 let eq:aE++(s.flatMap (pair x y)++w7 i)=aE++(v.flatMap (pair x y)++w7 j):=by
   simpa [aE,w7,d5,f6,T7] using e
 have:=b9g ε s v _ _ (by omega) (List.append_cancel_left eq)
 cases this;rfl
lemma cE {r allow a1 ts u₀ w v x y} (cap₀ : A1.g7 r u₀)
    (b3 : (k7 r allow ts).c4 u₀ w) (o0 : a0 [x,y] u₀ ≠ a0 [x,y] w)
    (k3 : A0.m5 (A1.y4 r allow c9) u₀ v)
    (dT : d0 r v) (n) (d2 : nn n x y)
    (m : a4 r allow a1 v (e5 n)) : H3.bK r allow a1 v ts n := by
  intro aI a b z u
  let ⟨ε,o,b5,c5,v6⟩ := m
  let a8 : a4 r allow (m8 n) v (o5 n c5) := ⟨ε,o,b5,.inl ⟨rfl,rfl⟩,v6⟩
  have h (k : Z) : ju k a = ju k b := by
    apply T6; intro d
    let f : b0 := ⟨n,c5,a,b,aI,k⟩
    exact yS cap₀ b3 o0 k3 (.uF f) d2
      ⟨a8,dW z,dW u,bT dT d,True.intro⟩
  exact uD a b (h false) (h true) (h9 z) (h9 u)
end
section
open A2 A1 C5 B3
open A6.e6
def mh (T:W):=∀a∈T,a=0∨a=1
def dX (r:ℕ) (d:r0→Prop) (T:W):=
 ∃a b b5 c5,a≠b∧b5.length+16=r∧d b5∧T=d5 a b b5 c5
lemma wr {r d T V} (h:y4 r d c9 T V) (two:mh T):dX r d T:=by
 obtain⟨f,c5,l,k,m,rfl,_,b9⟩:=h
 let a:=f.kU
 let b:=f.qR
 let v:a∈f.p:=by simp [a,d7.p]
 let u:b∈f.q:=by simp [b,d7.q]
 let ζ:=fun e:a=b=>m.2.2.2.2.2.1 a v (e▸u)
 let η:0 < r:=by have:=m.1;omega
 have mem (z:ℕ) (o:z∈f.p∨z∈f.q):z∈l++f.r8 c5++k:=by
   let count:(f.r8 c5).count z=r:=by
     let x:=m.2.2.2.2.2.2.2 z o
     cases c5;exact x;exact (f.hL z true).trans x
   simp [(U5.mp (count.symm▸η))]
 let ε:=two _ (mem a (.inl v))
 let θ:=two _ (mem b (.inr u))
 let all:∀z∈l++f.r8 c5++k,z=a∨z=b:=by
   intro z o;rcases ε with ι|ι<;>rcases θ with κ|κ<;>rcases two _ o with h|h<;>simp_all
 let y:=f.kZ m c5 l k b9 a b v u
 let eq:(l++f.r8 c5++k).filter (fun z=>decide (z=a∨z=b))=_:=
   Y9.mpr (fun z o=>decide_eq_true (all z o))
 rw [eq,oA] at y
 exact⟨a,b,f.b5,c5,ζ,by have:=m.1;omega,m.2.1,y⟩
lemma zt {r d U V T} (m:g7 r T) (two:mh T) (h:¬dX r d T) (sG:A0.eO U T):¬y4 r d c9 U V:=by
 rintro o
 obtain⟨l,k,rfl⟩:=sG
 exact h (wr (o.xl l k m) two)
lemma b8x {r T U} (g : A0.cM (o9 r) T U) : A0.eO U T := by
  let ⟨v,p,h⟩ := g
  let eq : T = v := by
    induction p with
    | refl => rfl
    | aF _ d _ => exact False.elim d
  exact eq ▸ h
lemma a2q {r o T} (d:g7 r T) (two:mh T) (u:¬dX r o T) (f:d7 ℕ) (l k:W) (x y:ℕ) (η:f.p=[x]) (ζ:f.q=[y]) (v:f.c4 r o c9) (val:ℕ→A0.Q (o9 r) T):A0.eval (o9 r) d val (d2 f l k false)=A0.eval (o9 r) d val (d2 f l k true):=by
 classical
 let R:=o9 r
 let E:=fun b=>A0.eval R d val (d2 f l k b)
 have one (b:Z) (nz:E b≠A0.zero R T):E b=E (!b):=by
   have ε (a) (h:a∈d2 f l k b):=
     A0.z5 R _ (A0.mw R d val _ nz a h)
   let h a:=if m:a∈d2 f l k b then (ε a m).choose else []
   have w (a) (m:a∈d2 f l k b):A0.j4 R T (h a)=val a:=by
     simpa [h,dif_pos m] using (ε a m).choose_spec.2
   let eq:=A0.bV R d val _ h w
   change A0.eval R d val (d2 f l k b)≠_ at nz
   let o6:=(A0.dc R).mp (eq▸nz)
   let b9:=A0.qN R d o6
   rcases wH f l k b x y η ζ v h (a1:=c9) (fun _ _ _ _=>⟨id,id⟩) b9 with xT|move
   · change A0.eval R d val _=A0.eval R d val _
     rw [eq,xT,A0.bV R d val (d2 f l k (!b)) h (fun a m=>w a ((jY f l k b a).mpr m))]
   · exact False.elim (zt d two u (b8x o6) move)
 by_cases zero:E false=A0.zero R T
 · by_cases z:E true=A0.zero R T
   · exact zero.trans z.symm
   · exact (one true z).symm
 · exact one false zero
end
section
open A2 A7
open C5 F9 A8
open B3 A6.e6
def ai (r:ℕ) (d:r0→Prop) (h:j3):=
 cY (C3.k7 r d h) (C0.k7 r d h)
lemma a25 {A B : Type} (M : q3 A) (N : q3 B) (v w) :
    (cY M N).eval v w = (M.eval (fun a => (v a).1) w,N.eval (fun a => (v a).2) w) := by
  induction w with
  | nil => rfl
  | cons a w d => change (_,_) = (_,_); rw [d]; rfl
lemma n3 {A B:Type} (M:q3 A) (N:q3 B) (u v):(cY M N).c4 u v↔M.c4 u v∧N.c4 u v:=by
 constructor
 · intro h;refine⟨lK M N h,?_⟩
   intro f
   simpa [a25,Prod.mk.injEq] using (Φ Prod.snd (h (fun a=>(M.kJ,f a))))
 · rintro⟨m,n⟩ val
   rw [a25,a25,m,n]
lemma a09 {r d o u w x y} (b9 : A1.g7 r u)
    (k : (ai r d o).c4 u w) (o0 : a0 [x,y] u ≠ a0 [x,y] w) :
    ¬ v1 r d o u x y := by
  rintro ⟨e,s,match',read⟩
  let m := C0.pE b9 ((n3 ..).mp k).2 e read
  let h := uU _ match' o0
  cases s
  · exact h m.1
  · exact h m.2
lemma nK {r d h} (v)
    (i : C0.j8 r d h) (w) :
    (C0.k7 r d h).eval v w i = A0.eval i.R i.b9 (fun a => v a i) w := by
  induction w with
  | nil => rfl
  | cons x _ k => exact Φ (A0.mul i.R i.b9 (v x i)) k
lemma ti {r k o} (i : C0.j8 r k o) : ∃ c : k9,
    lJ (C0.s7 i.a i.b i.c i.d) c ∧
    a4 r k (C0.s7 i.a i.b i.c i.d) i.T (c.g1 r o) := by
  let ⟨e,w,x,u,v,_,m⟩ := i.gS
  refine ⟨.r7 e,?_,m⟩
  intro a b h
  rcases h with h|h
  · exact ⟨false,.inl ⟨w.trans h.1.s,x.trans h.2.s⟩⟩
  · exact ⟨true,.inl ⟨u.trans h.1.s,v.trans h.2.s⟩⟩
def c2f:=2*(1+28)*dR 28 6
def bound (r:ℕ):=c2f+r*c2f+1
lemma uO {r d m} (f : A1.d7 ℕ) (l k : W) (x y : ℕ)
    (v : f.p = [x]) (o : f.q = [y]) (u : f.c4 r d c9)
    (h : A1.g7 r (d2 f l k false))
    (u₀ w : W) (cap₀ : A1.g7 r u₀)
    (t0 : (C3.k7 r d m).c4 u₀ w)
    (flip₀ : w3 r d u₀ x y) (o0 : a0 [x,y] u₀ ≠ a0 [x,y] w)
    (k3 : A0.m5 (A1.y4 r d c9) u₀ (d2 f l k false))
    (dT : d0 r (d2 f l k false)) (gK : ∀ b, ¬ v1 r d m (d2 f l k b) x y) :
    let keep := u6 r d c9 (d2 f l k false) x y
    (ai r d m).c4 (k6 (d2 f l k false) keep) (k6 (d2 f l k true) keep) := by
  dsimp only
  apply (n3 ..).mpr
  constructor
  · intro val; funext i
    let ⟨c,only,gS⟩ := qV i
    rw [dS,dS]
    exact kK i.b9 m c only gS f l k x y v o u h
      u₀ w cap₀ t0 flip₀ o0 k3 dT gK _
  · intro val; funext i
    let ⟨c,only,gS⟩ := ti i
    rw [nK,nK]
    exact kK i.b9 m c only gS f l k x y v o u h
      u₀ w cap₀ t0 flip₀ o0 k3 dT gK _
end
section
namespace C6
open A2 A8 B3
open C5 A6.e6
structure j8 (r:ℕ) (allow:r0→Prop) where
 num:F (A9.g2 [0,1] (2*r)).length
 xv:Z
 b9:A1.g7 r ((A9.g2 [0,1] (2*r)).get num)
 ok:
      let T:=(A9.g2 [0,1] (2*r)).get num
      (T=iB r∨(0 < T.count 0∧0 < T.count 1))∧(xv=true↔dX r allow T)
def j8.T (i:j8 r allow):=(A9.g2 [0,1] (2*r)).get i.num
def j8.R (i:j8 r allow):=if i.xv then d9 r allow c9 else o9 r
lemma j8.bound (i:j8 r allow):A0.g7 i.R.r i.T:=by
 cases b:i.xv<;>simpa [j8.R,j8.T,b,o9,d9,A9.d9,A0.g7,A1.g7] using i.b9
abbrev y8 (r:ℕ) (d:r0→Prop):=(i:j8 r d)→A0.Q i.R i.T
def i5 (r : ℕ) (d : r0 → Prop) : q3 (y8 r d) where
  op := fun x y i => A0.mul i.R i.bound (x i) (y i)
  kJ := fun i => A0.j4 i.R i.T []
  fH := fun x y z => funext (fun i => A0.mul_assoc i.R i.bound (x i) (y i) (z i))
  wE := fun x => funext (fun i => (A0.df i.R i.bound (x i)).1)
  wD := fun x => funext (fun i => (A0.df i.R i.bound (x i)).2)
lemma wd (i : j8 r allow) (v w) :
    (i5 r allow).eval v w i = A0.eval i.R i.bound (fun x => v x i) w := by
  induction w with
  | nil => rfl
  | cons a w d => exact Φ (A0.mul i.R i.bound (v a i)) d
lemma a49 {r d T} (b9:A1.g7 r T) (f:A1.d7 ℕ) (l k:W) (x y:ℕ) (w:f.p=[x]) (u:f.q=[y]) (v:f.c4 r d c9) (val:ℕ→A0.Q (d9 r d c9) T):A0.eval (d9 r d c9) b9 val (d2 f l k false)=A0.eval (d9 r d c9) b9 val (d2 f l k true):=by
 apply T6
 intro o
 obtain⟨b,_,⟨h,rep⟩,_⟩:=eQ b9 f l k val o
 let eq:=uw b9 f l k b x y w u v val h (fun a m=>(rep a m).2)
   (fun _ _ _ _=>⟨id,id⟩)
 cases b
 · exact o eq
 · exact o eq.s
lemma t0 {r d} (f:A1.d7 ℕ) (l k:W) (x y:ℕ) (u:f.p=[x]) (m:f.q=[y]) (o:f.c4 r d c9):(i5 r d).c4 (d2 f l k false) (d2 f l k true):=by
 intro val;funext i;rw [wd,wd]
 let a5:mh i.T:=by
   intro a z;have h:=n1 (List.get_mem _ i.num) a z
   simpa using h
 let w:=d2 f l k
 have fC (R:A0.eJ ℕ) (b9:A0.g7 R.r i.T)
     (eq:R=i.R) (any:∀v:ℕ→A0.Q R i.T,A0.eval R b9 v (w false)=A0.eval R b9 v (w true)):
     A0.eval i.R i.bound (fun x=>val x i) (w false)=
       A0.eval i.R i.bound (fun x=>val x i) (w true):=by subst R;exact any _
 cases c5:i.xv with
 | false=>
   apply fC (o9 r) i.b9 (by simp [j8.R,c5])
   exact a2q i.b9 a5 (fun h=>by have:=i.ok.2.mpr h;simp_all) f l k x y u m o
 | true=>
   apply fC (d9 r d c9) i.b9 (by simp [j8.R,c5])
   exact a49 i.b9 f l k x y u m o
end C6
end
section
open A2 A7
open C5 F9 A8
open B3 A6.e6
def i5 (r:ℕ) (d:r0→Prop) (h:j3):=
 cY (k7 r) (cY (ai r d h) (cY (C6.i5 r d) (C1.k7 r d)))
lemma c08 {r} (o:0 < r) (i:B3.j8 r):i.val.length < 2*r:=by
 rcases i.property with p|b
 · rw [p,iB,List.length_replicate];omega
 · have count {w:W} (a5:∀x∈w,x=0∨x=1):w.length=w.count 0+w.count 1:=by
     induction w with
     | nil=>rfl
     | cons x t d=>
       let tail:=d (fun a m=>a5 a (U6 _ m))
       rcases a5 x U3 with h|h<;>simp [h,tail]<;>omega
   let k:=count b.1
   let v:=b.2.1 0;have u:=b.2.1 1;have under:=b.2.2.2.2
   omega
lemma oT {r o} (f : A1.d7 ℕ) (l k x y)
    (θ : f.p = [x]) (z : f.q = [y]) (v : f.c4 r o c9) :
    (k7 r).c4 (d2 f l k false) (d2 f l k true) := by
  let ζ : 0 < r := by have := v.1; omega
  intro val; funext i
  have eq (w : W) : (k7 r).eval val w i = A0.eval (o9 r) i.b9 (fun x => val x i) w := by
    induction w with
    | nil => rfl
    | cons a w ε => exact Φ (A0.mul (o9 r) i.b9 (val a i)) ε
  rw [eq,eq]
  let cQ : mh i.val := by
    rcases i.property with e|b
    · intro a m; rw [e] at m; exact .inl (List.eq_of_mem_replicate m)
    · exact b.1
  let h : ¬ dX r o i.val := by
    rintro ⟨a,b,t,c5,_,u,_,d⟩
    let η := c08 ζ i
    rw [d,M6.a6u,u] at η; omega
  exact a2q i.b9 cQ h f l k x y θ z v _
lemma uN {r d h u v} (b3 : (i5 r d h).c4 u v) :
    (C3.k7 r d h).c4 u v :=
  ((n3 ..).mp (((n3 ..).mp ((n3 ..).mp b3).2).1)).1
lemma ap {r d o} (f : A1.d7 ℕ) (l k : W) (x y : ℕ)
    (η : f.p = [x]) (v : f.q = [y]) (ζ : f.c4 r d c9)
    (m : A1.g7 r (d2 f l k false))
    (u₀ w : W) (cap₀ : A1.g7 r u₀) (b3 : (i5 r d o).c4 u₀ w)
    (flip₀ : w3 r d u₀ x y) (o0 : a0 [x,y] u₀ ≠ a0 [x,y] w)
    (k3 : A0.m5 (A1.y4 r d c9) u₀ (d2 f l k false))
    (dT : d0 r (d2 f l k false)) (gK : ∀ b, ¬ v1 r d o (d2 f l k b) x y) :
    let h := u6 r d c9 (d2 f l k false) x y
    (i5 r d o).c4 (k6 (d2 f l k false) h) (k6 (d2 f l k true) h) := by
  let u := d2 f l k false
  let h := u6 r d c9 u x y
  obtain ⟨ξ,ι,μ,_⟩ := eD m (show w3 r d u x y from ⟨f,false,l,k,η,v,ζ,rfl⟩)
  let κ : x ∈ h := cR.mpr ⟨U5.mp (ι.symm ▸ (by omega : 0 < r)),.inl (.inl (dj ..))⟩
  let ν : y ∈ h := cR.mpr ⟨U5.mp (μ.symm ▸ (by omega : 0 < r)),.inl (.inr (dj ..))⟩
  let ⟨g,L,K,ε,θ,z,z6,_⟩ := L3.oj f l k h κ ν η v ζ false m
  let a1 := uO f l k x y η v ζ m u₀ w cap₀ (uN b3)
    flip₀ o0 k3 dT gK
  refine (n3 ..).mpr ⟨?_,(n3 ..).mpr ⟨a1,(n3 ..).mpr ⟨?_,?_⟩⟩⟩
  · rw [z6,z6]; exact oT g L K x y ε θ z
  · rw [z6,z6]; exact C6.t0 g L K x y ε θ z
  · rw [z6,z6]; exact C1.t0 g L K x y ε θ z
lemma rL {r d o} (f : A1.d7 ℕ) (l k x y)
    (z : f.p = [x]) (u : f.q = [y]) (v : f.c4 r d c9)
    (m : A1.g7 r (d2 f l k false))
    (u₀ w : W) (cap₀ : A1.g7 r u₀) (h : (i5 r d o).c4 u₀ w)
    (flip₀ : w3 r d u₀ x y) (o0 : a0 [x,y] u₀ ≠ a0 [x,y] w)
    (k3 : A0.m5 (A1.y4 r d c9) u₀ (d2 f l k false))
    (dT : d0 r (d2 f l k false)) (gK : ∀ b, ¬ v1 r d o (d2 f l k b) x y) :
    A8.bG (fun a b => (i5 r d o).c4 a b ∧ jT a b ≤ bound r)
      (d2 f l k false) (d2 f l k true) := by
  apply pU (i5 r d o) (a1 := c9) f l k z u v false m
  · exact a5y cap₀ (uN h) o0 k3 flip₀ m ⟨f,false,l,k,z,u,v,rfl⟩ dT
  · exact ap f l k x y z u v m u₀ w cap₀ h flip₀ o0 k3 dT gK
lemma tA {r d h} (m : 0 < r)
    (a28 : ∀ k, ∃ U V D, jQ (i5 r d h) r U V D ∧ k < D.length)
    (basis : J (W × W)) (sound : ∀ u v, (u,v) ∈ basis → (i5 r d h).c4 u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (i5 r d h).c4 U V ∧ ¬ m3 (fun u v => (u,v) ∈ basis) U V :=
  mN _ r m a28 basis sound
end
section
namespace P2
open A8
def u4 (α:Type):=∃d:J α,∀a,a∈d
lemma a5u {α β:Type} (f:α→β) (inj:∀a b,f a=f b→a=b) (d:J β) (all:∀a,f a∈d):u4 α:=by
 classical
 let js (b:β):=if h:∃a,f a=b then [Classical.choose h] else []
 refine⟨d.flatMap js,fun a=>U1.mpr ⟨f a,all a,?_⟩⟩
 let h:∃z,f z=f a:=⟨a,rfl⟩
 simp [js,h,inj _ _ (A00 h)]
lemma fin (n):u4 (F n):=
 ⟨List.finRange n,fun a=>by
   let h:a.val < (List.finRange n).length:=by simp
   simpa using (List.getElem_mem (l:=List.finRange n) h)⟩
lemma c67:u4 Z:=⟨[false,true],fun b=>by cases b<;>simp⟩
lemma c6c {ι:Type} {F:ι→Type} (u1:u4 ι) (d:∀i,u4 (F i)):u4 (Sigma F):=by
 let ⟨fU,all⟩:=u1
 let qF (i):=Classical.choose (d i)
 refine⟨fU.flatMap (fun i=>(qF i).map (Sigma.mk i)),?_⟩
 rintro⟨i,x⟩
 exact U1.mpr ⟨i,all i,U2.mpr ⟨x,A00 (d i) x,rfl⟩⟩
lemma prod {α β:Type} (a:u4 α) (b:u4 β):u4 (α×β):=by
 let ⟨d,h⟩:=a;obtain⟨m,k⟩:=b
 exact⟨d.flatMap (fun x=>m.map (fun y=>(x,y))),fun (x,y)=>U1.mpr ⟨x,h x,U2.mpr ⟨y,k y,rfl⟩⟩⟩
lemma pi {ι:Type} {F:ι→Type} (u1:u4 ι) (d:∀i,u4 (F i)) (zero:∀i,F i):u4 ((i:ι)→F i):=by
 classical
 let ⟨fU,all⟩:=u1
 let set (f:(i:ι)→F i) (j:ι) (v:F j):=fun i:ι=>if e:j=i then e▸v else f i
 have xh (o:J ι):∃x:J ((i:ι)→F i),∀f:(i:ι)→F i,
     ∃g∈x,∀i∈o,g i=f i:=by
   induction o with
   | nil=>exact⟨[zero],fun _=>⟨zero,by simp,by simp⟩⟩
   | cons j o w=>
     let ⟨m,o6⟩:=w
     let ⟨y,b2u⟩:=d j
     refine⟨m.flatMap (fun g=>y.map (set g j)),?_⟩
     intro f
     let ⟨g,k,match'⟩:=o6 f
     refine⟨set g j (f j),U1.mpr ⟨g,k,W4 (b2u _)⟩,?_⟩
     intro i u
     by_cases e:j=i
     · subst i;simp [set]
     · simpa [set,e] using match' i ((U4.mp u).resolve_left (V2 e))
 let ⟨m,h⟩:=xh fU
 refine⟨m,?_⟩;intro f
 let ⟨g,k,uE⟩:=h f
 exact (funext (fun i=>uE i (all i)))▸k
lemma ni {α β:Type} (s9:α→β) (inj:∀a b,s9 a=s9 b→a=b) (d:u4 β):u4 α:=by
 let ⟨k,h⟩:=d
 exact a5u s9 inj k (fun _=>h _)
lemma cD {ι:Type} (d:u4 ι) (h:ι→A0.eJ ℕ) (k:ι→J ℕ):u4 ((i:ι)→A0.Q (h i) (k i)):=
 pi d (fun i=>⟨_,A9.qj (h i) (k i)⟩)
  (fun i=>A0.zero (h i) (k i))
lemma u2 (r:ℕ):u4 (B3.y8 r):=
 cD (a5u Subtype.val (fun _ _=>Subtype.ext) _ B3.wY) _ _
lemma cQ (r d):u4 (C6.y8 r d):=by
 apply cD (ni (fun i:C6.j8 r d=>(i.num,i.xv)) _ (prod (fin _) c67))
 intro i j;cases i;cases j;simp
lemma q8 (r d):u4 (C1.y8 r d):=by
 apply cD (ni (fun i:C1.j8 r d=>i.pos) _ (fin _))
 intro i j;cases i;cases j;simp
abbrev c6b (r:ℕ):=(k:Z)×
 (F (C3.m2 r k).length×F (C3.y1 k)×F (C3.y1 k))
lemma m7 (r h o) : u4 (C3.y8 r h o) := by
  let f (i : C3.j8 r h o) : c6b r := ⟨i.fV,i.pos,i.a,i.b⟩
  apply cD (ni f _ (c6c c67 (fun _ => prod (fin _) (prod (fin _) (fin _)))))
  intro i j eq
  cases i with
  | mk k i a b w y =>
    cases j with
    | mk m j c d v u =>
      obtain x : k = m := Φ Sigma.fst eq
      subst m
      simpa using (eq_of_heq (Sigma.mk.inj eq).2)
lemma r7 (r h k) : u4 (C0.y8 r h k) := by
  apply cD (ni
    (fun i : C0.j8 r h k => (i.num,i.a,i.b,i.c,i.d)) _
    (prod (fin _) (prod (fin _) (prod (fin _) (prod (fin _) (fin _))))))
  intro i j; cases i; cases j; simp
lemma a95 (r d h) :
    u4 (B3.y8 r ×
      ((C3.y8 r d h × C0.y8 r d h) ×
       (C6.y8 r d × C1.y8 r d))) :=
  prod (u2 r) (prod (prod (m7 ..) (r7 ..)) (prod (cQ ..) (q8 ..)))
end P2
end
section
namespace D5
open A8 B3 A0
abbrev d1:=J ℕ
def j0 (x:ℕ) (u:d1):=u.filter (· != x)
lemma a93 {R:eJ ℕ} {T:d1} (b9:g7 R.r T) (v:ℕ→Q R T) (u:d1) (x:ℕ) (many:R.r < u.count x) (hR:eval R b9 v u≠zero R T):v x=j4 R T []:=by
 classical
 let mem:x∈u:=U5.mp (by omega)
 have k (z) (hz:z∈u):=z5 R (v z) (mw R b9 v u hR z hz)
 let h:ℕ→d1:=fun z=>if hz:z∈u then (k z hz).choose else []
 have o (z) (hz:z∈u):j4 R T (h z)=v z:=by
   simpa [h,hz] using (k z hz).choose_spec.2
 let g:=(dc R).mp ((bV R b9 v u h o)▸hR)
 let d:=qN R b9 g
 let m:h x=[]:=by
   cases e:h x with
   | nil=>rfl
   | cons a t=>
     let c:1≤(h x).count a:=by rw [e];simp
     let l:=A17 (u.count x) c
     let split:=eV h u x a
     let b:=d a
     simp at l
     omega
 simpa [m] using (o x mem).symm
lemma b08 {R:eJ ℕ} {T} (b9 v x) (kJ:v x=j4 R T []) (u):eval R b9 v u=eval R b9 v (j0 x u):=by
 induction u with
 | nil=>rfl
 | cons a t d=>
   by_cases e:a=x
   · subst a;simpa [j0,eval,kJ,(df R b9 _).1] using d
   · simpa [j0,eval,e] using Φ (mul R b9 (v a)) d
lemma cH {R:eJ ℕ} {T:d1} (b9:g7 R.r T) (v:ℕ→Q R T) {u w:d1} {x:ℕ} (m:R.r < u.count x) (k:R.r < w.count x) (n7:j0 x u=j0 x w):eval R b9 v u=eval R b9 v w:=by
 by_cases d:v x=j4 R T []
 · rw [b08 b9 v x d u,b08 b9 v x d w,n7]
 · have z (a:d1) (c:R.r < a.count x):eval R b9 v a=zero R T:=
     T6 (fun h=>d (a93 b9 v a x c h))
   rw [z u m,z w k]
lemma a89 {r} (i : j8 r) (v w) :
    (k7 r).eval v w i = eval (o9 r) i.b9 (fun a => v a i) w := by
  induction w with
  | nil => rfl
  | cons a w d => exact Φ (mul (o9 r) i.b9 (v a i)) d
lemma a6c {r allow ts} {u w : d1} {x}
    (k : r < u.count x) (m : r < w.count x) (n7 : j0 x u = j0 x w) :
    (i5 r allow ts).c4 u w := by
  apply (n3 ..).mpr
  refine ⟨?_,(n3 ..).mpr ⟨(n3 ..).mpr ⟨?_,?_⟩,
    (n3 ..).mpr ⟨?_,?_⟩⟩⟩
  · intro v; funext i; rw [a89,a89]
    exact cH i.b9 _ k m n7
  · intro v; funext i; rw [dS,dS]
    exact cH (R := i.R) (T := i.T) i.b9 _ k m n7
  · intro v; funext i; rw [nK,nK]
    exact cH (R := i.R) (T := i.T) i.b9 _ k m n7
  · intro v; funext i; rw [C6.wd,C6.wd]
    let d : i.R.r = r := by
      cases h : i.xv <;> simp [C6.j8.R,h,o9,A2.d9,A9.d9]
    exact cH i.bound _ (by simpa [d] using k) (by simpa [d] using m) n7
  · intro v; funext i; rw [C1.cD,C1.cD]
    exact cH (R := o9 r) (T := i.T) i.b9 _ k m n7
end D5
end
section
namespace H4
open A2 A8 A7
open C5 K6 A6.e6
lemma zn {G:W→W→Prop} {u v} (y:bG G u v):bG G v u:=by
 let ⟨a,b,l,k,h,d,an,m,w,x,o⟩:=y
 exact⟨b,a,l,k,h,d.s,m,an,w,o,x⟩
structure rN (r:ℕ) (allow:r0→Prop) (ts:j3) (U V A B:W) where
 x:ℕ
 y:ℕ
 f:A1.d7 ℕ
 l:W
 k:W
 c5:Z
 hp:f.p=[x]
 hq:f.q=[y]
 jN:f.c4 r allow c9
 b9:A1.g7 r (d2 f l k false)
 a8:w3 r allow U x y
 o0:a0 [x,y] U≠a0 [x,y] V
 k3:A0.m5 (A1.y4 r allow c9) U (d2 f l k c5)
 bF:d0 r (d2 f l k c5)
 c68:∀b,¬v1 r allow ts (d2 f l k b) x y
 u8:A=d2 f l k c5
 c66:B=d2 f l k (!c5)
lemma rN.step {r m ε U V A B} (g : rN r m ε U V A B)
    (v : A1.g7 r U) (u : (i5 r m ε).c4 U V) :
    bG (fun a b => (i5 r m ε).c4 a b ∧ jT a b ≤ bound r) A B := by
  let ζ : A1.y4 r m c9 (d2 g.f g.l g.k false) (d2 g.f g.l g.k true) :=
    ⟨g.f,false,g.l,g.k,g.jN,rfl,rfl,g.b9⟩
  let o := by
    cases h : g.c5
    · simpa [h] using g.k3
    · exact .aF (by simpa [h] using g.k3) ζ.symm
  let z := by
    cases h : g.c5
    · simpa [h] using g.bF
    · let dT := g.bF; rw [h] at dT
      exact fun a b w => dT a b ((wj ζ a b).mp w)
  let η := rL g.f g.l g.k g.x g.y g.hp g.hq g.jN g.b9 U V v u g.a8
    g.o0 o z g.c68
  have y0 {a b c d : W} {G : W → W → Prop} (h : a = c) (j : b = d) (s : bG G c d) :
      bG G a b := by subst c; subst d; exact s
  apply y0 g.u8 g.c66
  cases g.c5
  · exact η
  · exact zn η
lemma oZ {r d o} (ε : 0 < r)
    (h : ∀ k : ℕ, ∃ (t : ℕ) (b1 tail : W), k < 2*t ∧
      (∀ x ∈ b1 ++ tail, x < 2*t) ∧ A0.g7 r (f1 t b1 tail
        (b6 false)) ∧
      (i5 r d o).c4 (f1 t b1 tail (b6 false))
        (f1 t b1 tail (b6 true)) ∧
      (∀ w, (i5 r d o).c4 (f1 t b1 tail (b6 false)) w →
        ∃ b, w = f1 t b1 tail b) ∧
      (∀ b, (i5 r d o).c4 (f1 t b1 tail (b6 false))
        (f1 t b1 tail b) →
        (∀ i, i+1 < t → b i = true → b (i+1) = true) ∧ (0 < t → b (t-1) = true → b 0 = true)))
    (basis : J (W × W)) (sound : ∀ u v, (u,v) ∈ basis → (i5 r d o).c4 u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (i5 r d o).c4 U V ∧ ¬ m3 (fun u v => (u,v) ∈ basis) U V := by
  apply tA ε _ basis sound
  intro k
  let ⟨t,m,z,y,n1,b9,eq,all,iM⟩ := h k
  exact ⟨_,_,_,c58 ε (by omega) m z n1 b9 eq all iM,by simpa using y⟩
end H4
end
section
open D0 A2 A7 F2
open B3 A8 A0 A6.e6 A5
lemma b3x {r h w a b} (f:ℕ→ℕ) (inj:z0 f) (r7:dz w r h a b):dz (w.map f) r h (f a) (f b):=by
 rcases r7 with ⟨b5,d⟩|⟨b5,d⟩
 · exact .inl ⟨b5,gy f inj d⟩
 · exact .inr ⟨b5,gy f inj d⟩
lemma b6b {r u w} (f:ℕ→ℕ) (inj:z0 f) (gS:aH w r u):aH (w.map f) r u:=by
 have y1 {k} (x:a6v k w):a6v k (w.map f):=by
   let ⟨c,ε,v⟩:=x
   refine⟨c.map f,by simpa using ε,?_⟩
   intro a m
   obtain⟨b,ζ,rfl⟩:=U2.mp m
   exact W4 (v b ζ)
 rcases gS with ⟨x,o,p,q,op,η,θ,μ,eq⟩|⟨x,o,p,z,j,op,κ,ι,⟨b5,d⟩,y⟩
 · exact .inl ⟨y1 x,f o,f p,f q,fun h=>op (inj h),fun h=>η (inj h),fun h=>θ (inj h),b3x f inj μ,b3x f inj eq⟩
 · exact .inr ⟨y1 x,f o,f p,f z,j,fun h=>op (inj h),fun h=>κ (inj h),fun h=>ι (inj h),⟨b5,gy f inj d⟩,pK f inj y⟩
lemma av (f:ℕ→ℕ) (inj:z0 f) (x y:ℕ) (w:J ℕ):d8 (f x) (f y) (w.map f)=d8 x y w:=by
 induction w with
 | nil=>rfl
 | cons a t d=>
   cases t with
   | nil=>simp [d8,gI]
   | cons b t=>
     change gI _ _ (some (f a)) (some (f b))+_=gI _ _ (some a) (some b)+_
     let left:f a=f x↔a=x:=⟨fun e=>inj e,Φ f⟩
     let right:f b=f y↔b=y:=⟨fun e=>inj e,Φ f⟩
     simp [gI,left,right,←d]
lemma a0c {r w} (o:0 < r) (f:ℕ→ℕ) (inj:z0 f) (dT:d0 r w):d0 r (w.map f):=by
 intro a b h
 let k:=ce a b (b+1) (by omega) (w.map f)
 let m:=kj a (a+1) b (by omega) (w.map f)
 let d:=gP b (w.map f)
 simp [n2] at k m d
 change d8 a b (w.map f)=r at h
 obtain⟨x,_,rfl⟩:=U2.mp (U5.mp (show 0 < (w.map f).count a by omega))
 obtain⟨y,_,rfl⟩:=U2.mp (U5.mp (show 0 < (w.map f).count b by omega))
 exact dT x y ((av f inj x y w).s.trans h)
lemma jd {r h κ u v} (μ : 0 < r) (b9 : A1.g7 r u)
    (o : (i5 r h κ).c4 u v) (d : J ℕ) (y1 : d.length ≤ 4)
    (gS : aH (a0 d u) r h) (dT : d0 r (a0 d u)) :
    a0 d u = a0 d v := by
  let T := (a0 d u).map d.idxOf
  let eq : (a0 d u).map (n8 d) = T := gW (fun _ mem => q6 mem)
  let ι : A1.g7 r T := eq ▸ rJ _ (dy d) (D3.l2 d b9)
  let π : aH T r h := eq ▸ b6b _ (dy d) gS
  let ξ : d0 r T := eq ▸ a0c μ _ (dy d) dT
  have ε (x) (mem : x∈T) : x < 4 := by
    obtain ⟨a,ν,rfl⟩ := U2.mp mem
    exact A14 (X6 (q6 ν)) y1
  let z := A9.o1 (List.range 4) (4*r) T (pV 4 T ι ε)
    (fun x mem => V9.mpr (ε x mem))
  let ⟨η,pos⟩ := List.get_of_mem z
  let i : C1.j8 r h := ⟨η,pos.symm ▸ ι,pos.symm ▸ ξ,pos.symm ▸ π⟩
  let ζ := ((n3 ..).mp
    (((n3 ..).mp ((n3 ..).mp o).2).2)).2
  let m (a : ℕ) (j : C1.j8 r h) := j4 (o9 r) j.T (fK d a)
  let aW := congrFun (ζ m) i
  rw [C1.cD,C1.cD] at aW
  have k7 (w : J ℕ) : eval (o9 r) i.b9 (fun a => m a i) w =
      j4 (o9 r) i.T ((a0 d w).map d.idxOf) :=
    (bV _ _ _ _ (fK d) (fun _ _ => rfl)).trans (Φ _ (nM d w))
  rw [k7,k7] at aW
  let y : i.T = T := pos
  rw [y] at aW
  let hR : cM (o9 r) T T := ⟨T,.refl _,[],[],by simp⟩
  let x9 := ((aJ _ hR).mp aW).2
  let k := x9.y0 (P := fun w => T = w) rfl (fun θ _ => False.elim θ)
  exact (fN (fun _ mem => q6 mem)).symm.trans
    ((Φ (List.map (decode d)) k).trans (fN (fun _ mem => q6 mem)))
end
section
namespace A3
open B0 A2 A6.e6
structure aQ (α:Type) where
 fq:J α
 mem:∀x,x∈fq
def aQ.map (s:aQ α) (f:α→β) (d:∀y,∃x,f x=y):aQ β:=
 ⟨s.fq.map f,fun y=>let ⟨x,e⟩:=d y;U2.mpr ⟨x,s.mem x,e⟩⟩
def aQ.bind (s:aQ α) (f:α→aQ β) (g:α→β→γ) (d:∀y,∃a b,g a b=y):aQ γ:=
 ⟨s.fq.flatMap fun a=>(f a).fq.map (g a),fun y=>by
   let ⟨a,b,e⟩:=d y
   exact U1.mpr ⟨a,s.mem a,U2.mpr ⟨b,(f a).mem b,e⟩⟩⟩
def hT (d:J α) (p:α→Prop) [DecidablePred p]:=(d.filter p).attach.map
 (fun t=>(⟨t.val,by simpa using (W2.mp t.property).2⟩:Subtype p))
lemma vc {d:J α} {p:α→Prop} [DecidablePred p] (x:Subtype p) (m:x.val∈d):x∈hT d p:=by
 let h:x.val∈d.filter p:=W2.mpr ⟨m,decide_eq_true x.property⟩
 unfold hT
 apply U2.mpr
 exact⟨⟨x.val,h⟩,List.mem_attach ..,Subtype.ext rfl⟩
def fk:aQ Z:=⟨[false,true],fun b=>by cases b<;>simp⟩
def iw (n:ℕ):aQ (F n):=
 ⟨List.finRange n,fun a=>by
   let h:a.val < (List.finRange n).length:=by simp
   simpa using List.getElem_mem (l:=List.finRange n) h⟩
def lQ (s:aQ α):aQ (Option α):=
 ⟨none::s.fq.map some,fun x=>by cases x with
   | none=>simp
   | some a=>exact U6 _ (W4 (s.mem a))⟩
def tv (n:ℕ):aQ (pO n):=
 let h:=fk.fq
 let o9:=(iw n).fq
 let k:=(lQ (iw n)).fq
 ⟨(h.flatMap fun a=>(h.flatMap fun b=>(h.flatMap fun c=>(h.flatMap fun d=>(h.flatMap fun e=>(h.flatMap fun f=>(k.flatMap fun l=>(o9.flatMap fun v=>(k.flatMap fun r=>(o9.map fun z=>⟨a,b,c,d,e,f,l,v,r,z⟩)))))))))),by
    intro p
    cases p with
    | mk a b c d e f l v r z=>
      simp only [U1,U2]
      exact⟨a,fk.mem _,b,fk.mem _,c,fk.mem _,d,fk.mem _,e,fk.mem _,f,fk.mem _,l,(lQ (iw n)).mem _,v,(iw n).mem _,r,(lQ (iw n)).mem _,z,(iw n).mem _,rfl⟩⟩
def b1v (s:J α) (p:α→Prop) [DecidablePred p] (bound:∀x,p x→x∈s):Decidable (∃x,p x):=
 decidable_of_iff (∃x∈s,p x) ⟨fun ⟨x,_,h⟩=>⟨x,h⟩,fun ⟨x,h⟩=>⟨x,bound x h,h⟩⟩
def aQ.a53 (s:aQ α) (p:α→Prop) [DecidablePred p]:Decidable (∃x,p x):=
 b1v s.fq p (fun x _=>s.mem x)
instance admittedD (M:b2 n) (p:pO n):Decidable (kH M p):=by
 unfold kH;infer_instance
def k2 (M:b2 n):=((tv n).fq.filter (kH M)).map s9
lemma cL {M:b2 n} {b5}:b5∈k2 M↔d3 M b5:=by
 simp [k2,U2]
 exact⟨fun ⟨p,⟨_,h⟩,e⟩=>⟨p,e,h⟩,fun ⟨p,e,h⟩=>⟨p,⟨(tv n).mem p,h⟩,e⟩⟩
instance allowedD (M:b2 n) (t):Decidable (d3 M t):=
 decidable_of_iff _ cL
instance horizontalD (n : ℕ) (s t) : Decidable ((e7 n).k5 s t) := by
  unfold e7 kY
  exact @aQ.a53 _ (tv n) _ (fun p => @aQ.a53 _ (tv n) _ (fun q => inferInstance))
instance verticalD (n : ℕ) (s t) : Decidable ((e7 n).s5 s t) := by
  unfold e7 ro
  exact @aQ.a53 _ (tv n) _ (fun p => @aQ.a53 _ (tv n) _ (fun q => inferInstance))
def c2v (r:ℕ) (w:J ℕ):Decidable (A1.g7 r w):=
 decidable_of_iff (∀x∈w,w.count x≤r) ⟨fun h x=>by
   by_cases m:x∈w
   · exact h x m
   · simp [U7.mpr m],fun h x _=>h x⟩
def u2 (r:ℕ):aQ (B3.j8 r):=
 let d:=A9.g2 [0,1] (2*r)
 letI:DecidablePred (fun w:J ℕ=>w=B3.iB r∨B3.a8a r w):=fun w=>by
   letI:Decidable (A0.g7 r w):=c2v r w
   unfold B3.a8a
   infer_instance
 ⟨hT d _,fun i=>vc i (B3.wY i)⟩
end A3
end
section
namespace D5
open A8 F9 A0
def dN (r x:ℕ) (u:d1):=List.replicate (r+1) x++j0 x u
def xq (r : ℕ) (d : A2.r0 → Prop) (h : A2.j3) (u v : d1) :=
  (i5 r d h).c4 u v ∧ jT u v ≤ 2*(r+2)+1
@[simp] theorem drop_mem (a x:ℕ) (u:d1):a∈j0 x u↔a∈u∧a≠x:=by
 simp [j0]
@[simp] theorem drop_count (a x:ℕ) (u:d1):(j0 x u).count a=if a=x then 0 else u.count a:=by
 by_cases h:a=x
 · rw [if_pos h];exact U7.mpr (fun m=>((drop_mem ..).mp m).2 h)
 · simp [j0,List.count_filter,h]
@[simp] theorem gather_drop (r x:ℕ) (u:d1):j0 x (dN r x u)=j0 x u:=by
 simp [dN,j0,List.filter_filter]
@[simp] theorem gather_count (r x:ℕ) (u:d1):(dN r x u).count x=r+1:=by
 simp [dN]
lemma c33 (n:ℕ) (d:J eP):(s9 n d).length=d.length:=by
 induction d generalizing n with
 | nil=>rfl
 | cons p d h=>cases p<;>simp [s9,h]
lemma nY (x:ℕ):∀d:J eP,rD d→(∀p∈d,o6 [x] p)→d.length≤2*(d.flatMap a3x).count x+1
 | [],_,_=>by simp
 | .p1 b::d,ok,g=>by
   have k:b=x:=Y6.mp (g _ U3)
   have tail:=nY x d ok (fun p h=>g _ (U6 _ h))
   subst b
   simp [a3x];omega
 | [.oW a],_,_=>by simp [a3x]
 | .oW a::.p1 b::d,ok,g=>by
   have k:b=x:=Y6.mp (g (.p1 b) (by simp))
   have tail:=nY x d ok (fun p h=>g _ (by simp [h]))
   subst b
   simp [a3x];omega
 | .oW _::.oW _::_,ok,_=>False.elim ok
lemma c26 (u:d1) (x:ℕ):(k6 u [x]).length≤2*u.count x+1:=by
 let h:=nY x (z9 [x] u) (b9u [x] u) (jK [x] u)
 rw [a06] at h
 simpa [k6,c33] using h
lemma b5h {s:d1} {e:ℕ→d1} {x:ℕ} (d:K0.l1 s e (fun a=>a∈[x])):∀(t:d1),(∀a∈t,a∈s)→(j0 x t).flatMap e=j0 x (t.flatMap e):=by
 intro t sub
 induction t with
 | nil=>rfl
 | cons a t u=>
   have k (b) (h:b∈t):=sub b (U6 _ h)
   let eq:=u k
   let m:=sub a U3
   by_cases n7:a=x
   · subst a
     simpa [j0,Y5,d.p1 x m (by simp)] using eq
   · let oW:=d.re a m (by simpa using n7)
     let all:(e a).filter (· != x)=e a:=Y9.mpr (fun b o=>by
       simpa using oW.2.2 b o)
     simpa [j0,Y5,n7,all] using Φ (List.append (e a)) eq
lemma c3z (k x:ℕ) (e:ℕ→d1) (o2:e x=[x]):(List.replicate k x).flatMap e=List.replicate k x:=by induction k<;>grind [W9]
lemma a2s {r allow ts x} (u : d1) (η : r < u.count x) (ζ : u.count x ≤ r+2) :
    bG (xq r allow ts) u (dN r x u) := by
  let s := k6 u [x]
  let e := bD u [x]
  let z : s.count x = u.count x := iY u [x] x (by simp)
  let y : x ∈ s := U5.mp (by omega)
  let d : s.flatMap e = u := eT u [x]
  let v := dV u [x]
  let o2 : e x = [x] := v.p1 x y (by simp)
  let right : (dN r x s).flatMap e = dN r x u := by
    rw [dN,V4,c3z _ _ _ o2, b5h v s (fun _ m => m),d]
    rfl
  have k (a : ℕ) (h : a ∈ dN r x s) : a ∈ s := by
    rcases X2.mp h with h|h
    · exact (List.eq_of_mem_replicate h) ▸ y
    · exact ((drop_mem ..).mp h).1
  let o : jT s (dN r x s) ≤ s.length := by
    apply kp (ar _)
    intro a ε
    exact (X2.mp ((mem_names ..).mp ε)).elim id (k a)
  let c08 := c26 u x
  change s.length ≤ _ at c08
  let b3 := a6c (allow := allow) (ts := ts) (x := x) (u := s) (w := dN r x s)
    (by omega : r < s.count x) (by simp) (gather_drop r x s).symm
  refine ⟨s,dN r x s,[],[],e,.inl ⟨b3,by omega⟩,fun h => ?_,?_,
    P9.nQ u [x],by simpa using d.symm,by simpa using right.symm⟩
  · simp [h] at y
  · simp [dN,W9]
lemma b29 {G:d1→d1→Prop} {u v} (p q) (s:bG G u v):bG G (p++u++q) (p++v++q):=by
 obtain⟨a,b,l,t,h,d,an,k,m,rfl,rfl⟩:=s
 exact⟨a,b,p++l,t++q,h,d,an,k,m,by simp,by simp⟩
lemma cr {G:d1→d1→Prop} {u v} (p q) (s:m3 G u v):m3 G (p++u++q) (p++v++q):=by
 induction s with
 | refl=>exact .refl _
 | aF _ step d=>exact .aF d (b29 p q step)
lemma a11 {r allow ts x} (u:d1) (uq:r < u.count x):m3 (xq r allow ts) u (dN r x u):=by
 induction u with
 | nil=>simp at uq
 | cons a t k=>
   by_cases tail:r < t.count x
   · let k3:=cr [a] [] (k tail)
     let h:r < (a::dN r x t).count x:=by simp [T5];omega
     let d:(a::dN r x t).count x≤r+2:=by simp [T5];split<;>omega
     let eq:dN r x (a::dN r x t)=dN r x (a::t):=by
       by_cases n7:a=x<;>simp [dN,j0,List.filter_filter,n7]
     exact (show m3 (xq r allow ts) (a::t) (a::dN r x t) by simpa using k3).aF (eq▸(a2s (allow:=allow) (ts:=ts) _ h d))
   · let d:(a::t).count x≤r+2:=by simp [T5];split<;>omega
     exact .aF (.refl _) (a2s _ uq d)
end D5
end
section
namespace P5
open A2 A8 C5 B3
open J2
lemma ol {A:Type} (M:q3 A) {r d eY U V} (h:∀(f:A1.d7 ℕ) (l k:W) (x y:ℕ),f.p=[x]→f.q=[y]→f.c4 r d (fun _ _=>False)→M.c4 (d2 f l k false) (d2 f l k true)) (p:Chain r d eY U V):M.c4 U V:=by
 induction p with
 | refl=>intro _;rfl
 | aF _ flip m=>
   obtain⟨x,y,f,b,l,k,_,u,o,b3,rfl,rfl⟩:=flip
   intro val
   let eq:=h f l k x y u o b3 val
   cases b
   · exact (m val).trans eq
   · exact (m val).trans eq.s
lemma t0 {r h m} (d) (w4 : rN r h m d) :
    (i5 r h m).c4 (d false) (d true) := by
  refine (n3 ..).mpr ⟨ol _ oT w4.k3,
    (n3 ..).mpr ⟨(n3 ..).mpr ⟨?_,?_⟩,
      (n3 ..).mpr ⟨ol _ C6.t0 w4.k3,
        ol _ C1.t0 w4.k3⟩⟩⟩
  · intro val; funext i
    let ⟨c,only,k⟩ := qV i
    rw [dS,dS]
    exact kK i.b9 d w4 c only k _
  · intro val; funext i
    let ⟨c,only,k⟩ := ti i
    rw [nK,nK]; exact kK i.b9 d w4 c only k _
lemma xD {r d o} (y : 0 < r)
    (h : ∀ k : ℕ, ∃ (t : ℕ) (b1 tail : W), k < 2*t ∧
      (∀ x ∈ b1 ++ tail, x < 2*t) ∧
      Nonempty (rN r d o (fun b => f1 t b1 tail (b6 b))) ∧
      (∀ w, (i5 r d o).c4 (f1 t b1 tail (b6 false)) w →
        ∃ b, w = f1 t b1 tail b) ∧
      (∀ b, (i5 r d o).c4 (f1 t b1 tail (b6 false))
        (f1 t b1 tail b) →
        (∀ i, i+1 < t → b i = true → b (i+1) = true) ∧ (0 < t → b (t-1) = true → b 0 = true)))
    (basis : J (W × W)) (sound : ∀ u v, (u,v) ∈ basis → (i5 r d o).c4 u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (i5 r d o).c4 U V ∧
      ¬ m3 (fun u v => (u,v) ∈ basis) U V := by
  apply H4.oZ y _ basis sound
  intro k
  obtain ⟨t,m,z,large,bounded,⟨w4⟩,lg,iM⟩ := h k
  let b9 : A0.g7 r (f1 t m z (b6 false)) := by
    intro a; by_cases mem : a ∈ f1 t m z (b6 false)
    · exact Nat.le_of_eq (w4.i0 false a mem)
    · simp [U7.mpr mem]
  exact ⟨t,m,z,large,bounded,b9,t0 _ w4,lg,iM⟩
end P5
end
section
open J1 H3 A2 K6 A8
def zD (r:ℕ) (d:r0→Prop) (a1:k0) (w:J ℕ) (h:j3) (i4:ℕ→h7):vB:=
 fun a b=>∃e:a3,e.a=i4 a∧e.b=i4 b∧gF r d a1 w h e
lemma c16 {R a b} (p:b28 R a b):∃(n:ℕ) (v:ℕ→ℕ),0 < n∧v 0=a∧v n=b∧∀i,i < n→R (v i) (v (i+1)):=by
 induction p with
 | @r7 a b ed=>
   exact⟨1,fun i=>if i=0 then a else b,by decide,by simp,by simp,by
     intro i h
     let eq:i=0:=by omega
     simpa [eq] using ed⟩
 | @c0g a b c _ _ left right=>
   let ⟨n,v,w,z,ε,o⟩:=left
   let ⟨m,q,mp,u,ζ,y⟩:=right
   let f (i:ℕ):=if i < n then v i else q (i-n)
   let k:f n=v n:=by simp [f,u,ε]
   refine⟨n+m,f,by omega,by simp [f,w,z],by simp [f,ζ,show ¬n+m < n by omega,show n+m-n=m by omega],?_⟩
   intro i η
   by_cases h:i < n
   · by_cases aG:i+1 < n
     · simpa [f,h,aG] using o i h
     · grind
   · grind
lemma yD {r h a1 w m} (u : a26 m)
    (i4 : ℕ → h7) (C : J ℕ)
    (k : ∀ a ∈ C, bK r h a1 w m (i4 a))
    {a} (o : b28 (a5c C (zD r h a1 w m i4)) a a) :
    Nonempty (i6 h m) := by
  classical
  let ⟨n,v,k1,first,last,q1⟩ := c16 o
  have d (i : ℕ) : ∃ e : a3, e.a = i4 (v (i%n)) ∧
      e.b = i4 (v ((i%n)+1)) ∧ gF r h a1 w m e := (q1 _ (A34 _ k1)).2.2
  let c (i : ℕ) := Classical.choose (d i)
  have rV (i : ℕ) := A00 (d i)
  apply xJ u c
  · intro i; exact (rV i).2.2
  · intro i
    rw [(rV i).2.1,(rV (i+1)).1]
    let x := A34 i k1
    rw [← Nat.mod_add_mod i n 1]
    by_cases k6 : i%n+1 < n
    · rw [Nat.mod_eq_of_lt k6]
    · let eq : i%n+1 = n := by omega
      simp [eq,last,first]
  · intro i
    rw [(rV i).1]
    exact k _ (q1 _ (A34 _ k1)).1
end
section
namespace A3
open A2 A6.e6 A5
lemma jL {r a b w} (d:0 < r) (r7:l3 r w a b):a∈w∧b∈w:=by
 let l:=ce a b (b+1) (by omega) w
 let u:=kj a (a+1) b (by omega) w
 let t:=gP b w
 unfold l3 at r7
 simp [n2] at l u t
 exact⟨U5.mp (by omega),U5.mp (by omega)⟩
instance linkD (r) (w:J ℕ) (a b):Decidable (l3 r w a b):=by unfold l3;infer_instance
def ln (r) (w s:J ℕ):=∀a∈s,∀b∈w,(l3 r w a b∨l3 r w b a)→b∈s
instance stableD (r w s):Decidable (ln r w s):=by unfold ln;infer_instance
def c4l {r} (z:0 < r) (w:J ℕ) (x y:ℕ):Decidable (y9 (l3 r w) x y):=
 let d:=x::w
 let k:=A9.g2 d d.length
 decidable_of_iff (∀s∈k,x∈s→ln r w s→y∈s) (by
   constructor
   · intro closed
     classical
     let s:=d.filter (fun a=>decide (y9 (l3 r w) x a))
     have mem {a}:a∈s↔a∈d∧y9 (l3 r w) x a:=by simp [s]
     let u:s∈k:=A9.o1 _ _ _ (List.length_filter_le ..) (fun a m=>(mem.mp m).1)
     let v:ln r w s:=fun a η b ε o=>
       mem.mpr ⟨U6 _ ε,.n8 (mem.mp η).2 o⟩
     exact (mem.mp (closed s u (mem.mpr ⟨U3,.refl _⟩) v)).2
   · intro k3 s _ c6 v
     induction k3 with
     | refl=>exact c6
     | n8 p o ζ=>
       exact v _ ζ _ (o.elim (fun h=>(jL z h).2) (fun h=>(jL z h).1)) o)
def c5v {r} (d:0 < r) (w:J ℕ) (a b):Decidable (n4 r w a b):=by
 letI:=c4l d w a b
 unfold n4
 infer_instance
instance seesD (w d):Decidable (ae w d):=by unfold ae;infer_instance
instance slotStartD (i):Decidable (j2 i):=by unfold j2;infer_instance
instance occupiesD (w o i a):Decidable (f2 w o i a):=
 @b1v _ ((e9 w).map Prod.snd) _ (fun _=>seesD ..) (fun j h=>U2.mpr ⟨(a,j),h.subset (by simp),rfl⟩)
instance typedD (w a b b5):Decidable (be w a b b5):=by unfold be;infer_instance
def oM:w1→Type
 | .o2 p=>Decidable p
 | .z6 a b | .jU a b=>oM a×oM b
 | _=>Unit
def b17 {r} (h : 0 < r) (d : r0 → Prop) [DecidablePred d]
    (a1 : k0) [DecidableRel a1] (w : J ℕ) : (q : w1) → oM q → Decidable (a4 r d a1 w q)
  | .o2 _, s => s
  | .count ..,_ | .l9 ..,_ | .l4 ..,_ | .lI ..,_ | .o8 ..,_ | .r1 ..,_ => by unfold a4; infer_instance
  | .aX a b,_ => by letI := c5v h w a b; unfold a4; infer_instance
  | .z6 a b,s | .jU a b,s => by
    letI := b17 h d a1 w a s.1
    letI := b17 h d a1 w b s.2
    unfold a4
    infer_instance
def a54 {α} {xs:J α} (f:α→w1) (g:∀x,oM (f x)):oM (dJ (xs.map f)):=
 match xs with
 | []=>isTrue trivial
 | x::xs=>(g x,@a54 _ xs f g)
def a6n (xs d:J w1) (h:oM (dJ xs)) (k:oM (dJ d)):oM (dJ (xs++d)):=match xs with
 | []=>k
 | _::xs=>(h.1,a6n xs d h.2 k)
def rf (xs d:J ℕ):oM (r3 xs d):=
 match xs with
 | []=>isTrue trivial
 | x::xs=>a6n _ _ (a54 (fun y=>aA x 2 y 0) (xs:=d) (fun _=>())) (rf xs d)
def b5f (r a b) (c:k8):oM (r9 r a b c):=by
 cases c with
 | l4 t d=>cases d<;>exact ()
 | y7 p d=>exact (inferInstanceAs (Decidable _),(),(),(rf _ _,rf _ _),(),isTrue trivial)
def b57 (d:J ℕ):oM (u9 d):=
 match d with
 | []=>isTrue trivial
 | _::d=>(a54 _ (fun _=>()),b57 d)
def b26 (r o i) (d:q9):oM (i7 r o i d):=by
 cases d with
 | l9 a=>exact ((),())
 | x7 h=>exact (inferInstanceAs (Decidable _),b57 _,a54 _ (fun _=>((),())),isTrue trivial)
def b0q (r o:ℕ) (d:J (ℕ×k8)) (f:ℕ→w1) (h:∀i,oM (f i)):oM (mW r o d f):=
 match d with
 | []=>h o
 | (b,c)::d=>(b5f r o b c,b0q r b d f h)
def c4d (r) (s:d4):oM (s.g1 r):=
 ((),inferInstanceAs (Decidable _),b0q _ _ _ _ (fun _=>b26 ..),isTrue trivial)
def yY (p) (a b:h7):oM (j5 p a b):=
 ((),(),(rf ..,rf ..),(),isTrue trivial)
def vN (n) (a b : h7) : oM (j7 (B0.e7 n) a b) :=
  (horizontalD ..,yY ..,(),isTrue trivial)
def zw (n) (a b : h7) : oM (s6 (B0.e7 n) a b) :=
  (verticalD ..,yY ..)
def zE (n) (a b : h7) : (d : Dir) → oM (w6 (B0.e7 n) a b d)
  | .right | .left => vN ..
  | .r5 | .up => zw ..
def c3l (n) (f : b0) : oM (f.g1 (B0.e7 n)) :=
  ((),zE ..,zE ..,(),isTrue trivial)
def tJ (b:Z) {q:w1} (s:oM q):oM (fe b q):=by cases b<;>first | exact s | exact isTrue trivial
def c3w (n) (e : a3) : oM (e.g1 (B0.e7 n)) := by
  refine ((),(),?_,?_,isTrue trivial)
  · exact (tJ _ (vN ..),tJ _ (vN ..),tJ _ (zw ..),
      tJ _ (zw ..),tJ _ (zw ..,vN ..),isTrue trivial)
  · unfold g5
    dsimp only
    split
    · exact (inferInstanceAs (Decidable _),(yY ..,yY ..),(),isTrue trivial)
    · exact (inferInstanceAs (Decidable _),())
end A3
end
section
namespace D5
open A8 B3 A0
def eX (r:ℕ) (u:d1):=(a5 u).filter (fun x=>decide (r < u.count x))
def ja (r:ℕ) (d:d1):=d.flatMap (List.replicate (r+1))
def x8 (d u:d1):=u.filter (fun a=>decide (a∉d))
@[simp] theorem mem_high (r x:ℕ) (u:d1):x∈eX r u↔r < u.count x:=by
 simp only [eX,W2,mem_names,U9]
 exact⟨And.right,fun h=>⟨U5.mp (by omega),h⟩⟩
@[simp] theorem residual_count (xs u:d1) (a:ℕ):(x8 xs u).count a=if a∈xs then 0 else u.count a:=by
 by_cases h:a∈xs
 · rw [if_pos h];exact U7.mpr (fun m=>by simp [x8,h] at m)
 · simp [x8,List.count_filter,h]
lemma a9w (x d u):x8 d (j0 x u)=x8 (x::d) u:=by
 simp [x8,j0,List.filter_filter]
 apply Y2
 intro a _
 by_cases e:a=x<;>by_cases m:a∈d<;>simp [e,m]
lemma a0u {r allow ts} (o u:d1) (v:o.Nodup) (many:∀x∈o,r < u.count x):m3 (xq r allow ts) u (ja r o++x8 o u):=by
 induction o generalizing u with
 | nil=>
   let d:x8 [] u=u:=Y9.mpr (by simp)
   simpa [ja,List.flatMap_nil,W0,d] using (m5.refl (s:=bG (xq r allow ts)) u)
 | cons x o w=>
   let ⟨k,tail⟩:=W1.mp v
   let p:=a11 (allow:=allow) (ts:=ts) u (many x U3)
   have uq (a:ℕ) (m:a∈o):r < (j0 x u).count a:=by grind [drop_count]
   apply p.trans
   simpa [ja,U0,T7,X8,a9w,dN] using (cr (List.replicate (r+1) x) [] (w (j0 x u) tail uq))
lemma ph (d u:d1):u.flatMap (fun a=>if a∈d then [] else [a])=x8 d u:=by induction u<;>grind [x8]
lemma uo {A:Type} (M:q3 A) (d) {u v} (h:M.c4 u v):M.c4 (x8 d u) (x8 d v):=by
 intro f
 rw [←ph,←ph,M.iO,M.iO]
 exact h _
lemma qo {r d y} {u v:d1} (b3:(i5 r d y).c4 u v):
   let o:=eX r u
   let p:=ja r o
   let a:=x8 o u
   let b:=x8 o v
   m3 (xq r d y) u (p++a)∧
   m3 (xq r d y) v (p++b)∧
   g7 r a∧g7 r b∧(i5 r d y).c4 a b∧
   (∀z,a.count z=b.count z)∧(a=[]↔b=[]):=by
 dsimp only
 let iB:=mn (lK _ _ b3)
 let o:=eX r u
 have w (x:ℕ):r < u.count x↔r < v.count x:=by
   have:=iB.tT x;omega
 let e0:o.Nodup:=(ar u).filter _
 let ζ:g7 r (x8 o u):=by
   intro a;rw [residual_count];by_cases h:a∈o
   · simp [h]
   · let η:¬r < u.count a:=fun n=>h ((mem_high ..).mpr n)
     simp [h];omega
 let ε:g7 r (x8 o v):=by
   intro a;rw [residual_count];by_cases h:a∈o
   · simp [h]
   · let η:¬r < v.count a:=fun n=>h ((mem_high ..).mpr ((w a).mpr n))
     simp [h];omega
 let h:=uo _ o b3
 let k:=mn (lK _ _ h)
 have count (a:ℕ):(x8 o u).count a=(x8 o v).count a:=by
   have:=k.tT a;have:=ζ a;have:=ε a;omega
 refine⟨a0u o u e0 (fun a m=>(mem_high ..).mp m),a0u o v e0 (fun a m=>(w a).mp ((mem_high ..).mp m)),ζ,ε,h,count,?_⟩
 exact⟨fun e=>(List.Perm.nil_eq (e▸A08.mpr count)).symm,fun e=>(List.Perm.nil_eq (e▸(A08.mpr count).symm)).symm⟩
lemma og {G H:d1→d1→Prop} (sub:∀a b,G a b→H a b) {u v} (p:m3 G u v):m3 H u v:=by
 induction p with
 | refl=>exact .refl _
 | aF _ step o=>
   let ⟨a,b,l,k,f,d,an,h,m,left,right⟩:=step
   exact .aF o ⟨a,b,l,k,f,d.imp (sub a b) (sub b a),an,h,m,left,right⟩
lemma b9f {r d x k u v}
    (b3 : (i5 r d x).c4 u v)
    (o : m3 (fun a b => (i5 r d x).c4 a b ∧ jT a b ≤ k)
      (x8 (eX r u) u) (x8 (eX r u) v)) :
    m3 (fun a b => (i5 r d x).c4 a b ∧ jT a b ≤ max k (2*(r+2)+1)) u v := by
  let ⟨left,right,_⟩ := qo b3
  let H : d1 → d1 → Prop := fun a b => (i5 r d x).c4 a b ∧
    jT a b ≤ max k (2*(r+2)+1)
  have w (a b) (h : xq r d x a b) : H a b := ⟨h.1,A03 h.2 (Nat.le_max_right ..)⟩
  let a := og w left
  let b := og w right
  let b1 := cr (ja r (eX r u)) []
    (og (H := H) (fun _ _ h => ⟨h.1,A03 h.2 (Nat.le_max_left ..)⟩) o)
  let m := b.symm (fun step => H4.zn step)
  exact (a.trans (by simpa [X8] using b1)).trans m
end D5
end
section
namespace D7
open A6.e6 A2 B3 A8
open C6 M6
lemma aD {r d k U V} (b9 : A0.g7 r U)
    (h : (i5 r d k).c4 U V) (x) :
    U.count x = V.count x := by
  let o := (mn (lK _ _ h)).tT x
  let m := b9 x
  omega
lemma c0a {r d m U V} (h : (i5 r d m).c4 U V)
    (i : C6.j8 r d) (f) :
    A0.j4 i.R i.T (U.flatMap f) = A0.j4 i.R i.T (V.flatMap f) := by
  let g (a : ℕ) (j : C6.j8 r d) := A0.j4 j.R j.T (f a)
  let eq := congrFun ((((n3 ..).mp (((n3 ..).mp ((n3 ..).mp h).2).2)).1) g) i
  rw [wd,wd,A0.bV i.R i.bound _ U f (fun _ _ => rfl),
    A0.bV i.R i.bound _ V f (fun _ _ => rfl)] at eq
  exact eq
lemma b3s (i j:ℕ) (u:i≠j) (U:W):
   let E:=U.flatMap (s9 i j)
   (∀x∈E,x=0∨x=1)∧E.count 0=U.count i∧E.count 1=U.count j∧
   E.length=U.count i+U.count j∧E.map (fun z=>if z=0 then i else j)=a0 [i,j] U:=by
 induction U with
 | nil=>simp [a0]
 | cons a U d=>
   let ⟨a5,v,m,h,gN⟩:=d
   by_cases o:a=i<;>by_cases k:a=j<;>
     simp_all [s9,a0,X5,Z3,Y4]<;>exact a5
lemma o0 {r k ts U V} (b9 : A0.g7 r U)
    (h : (i5 r k ts).c4 U V) {x y} (φ : x ≠ y)
    (θ : a0 [x,y] U ≠ a0 [x,y] V) :
    ∃ a b b5 c5, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧ b5.length+16 = r ∧ k b5 ∧
      a0 [x,y] U = d5 a b b5 c5 ∧ a0 [x,y] V = d5 a b b5 (!c5) := by
  classical
  let f := s9 x y
  let T := U.flatMap f
  let S := V.flatMap f
  let d := fun z : ℕ => if z = 0 then x else y
  let ⟨a5,c0,c1,τ,o⟩ := b3s x y φ U
  let ⟨_,_,_,_,ζ⟩ := b3s x y φ V
  change T.map d = _ at o
  change S.map d = _ at ζ
  have ξ : T ≠ S := fun n7 => θ (o.symm.trans ((Φ (List.map d) n7).trans ζ))
  change T.length = U.count x + U.count y at τ
  have ι : A0.g7 r T := by
    intro z; by_cases mem : z ∈ T
    · rcases a5 z mem with rfl|rfl
      · exact c0 ▸ b9 x
      · exact c1 ▸ b9 y
    · simp [U7.mpr mem]
  have η : A0.g7 r V := fun i => (aD b9 h i) ▸ b9 i
  have pr (a b : ℕ) (w : W) : v6 a b w = a0 [a,b] w := by simp [v6,a0]
  have pos (a b : ℕ) (dif : v6 a b U ≠ v6 a b V) :
      0 < U.count a ∧ 0 < U.count b := by
    let ⟨ea,eb⟩ := (mn (lK _ _ h)).cQ b9 η a b dif
    rcases Nat.eq_zero_or_pos r with zero|k1
    · have ε (u : W) (cp : A0.g7 r u) : u=[] := by
        cases u with
        | nil => rfl
        | cons z w => have := cp z; simp [zero] at this
      exact False.elim (dif (by rw [ε U b9, ε V η]))
    · exact ⟨ea ▸ k1,eb ▸ k1⟩
  let ⟨px,py⟩ := pos x y (by simpa [pr] using θ)
  have o1 := A9.o1 [0,1] (2*r) T (by have := b9 x; have := b9 y; omega)
    (fun z m => by simpa using a5 z m)
  let ⟨n,ν⟩ := List.get_of_mem o1
  let i : C6.j8 r k := ⟨n,decide (dX r k T),ν.symm ▸ ι,by
    rw [ν]; exact ⟨.inr ⟨c0 ▸ px,c1 ▸ py⟩,decide_eq_true_iff⟩⟩
  have ψ : i.T = T := ν
  have υ : i.xv = decide (dX r k T) := rfl
  have n7 := c0a h i f
  change A0.j4 i.R i.T T = A0.j4 i.R i.T S at n7
  have χ : dX r k T := by
    apply T6
    intro no
    have ρ : i.R = o9 r := by simp [C6.j8.R,υ,no]
    rw [ψ,ρ] at n7
    have μ : A0.cM (o9 r) T T := ⟨T,.refl _,[],[],by simp⟩
    have k3 := ((A0.aJ _ μ).mp n7).2
    exact ξ (k3.y0 (P := fun z => T = z) rfl (fun σ _ => False.elim σ))
  have ρ : i.R = d9 r k c9 := by simp [C6.j8.R,υ,χ]
  rw [ψ,ρ] at n7
  let ⟨a,b,b5,c5,ab,ω,μ,κ⟩ := χ
  have hR : A0.cM (d9 r k c9) T T := ⟨T,.refl _,[],[],by simp⟩
  have k3 := ((A0.aJ _ hR).mp n7).2
  rw [κ] at k3
  let ⟨v,es⟩ := (c43 ab ω μ c5 S).mp k3
  have π : v = !c5 := by cases v <;> cases c5 <;> simp_all
  have az := a5 a (show a ∈ T by simp [κ,d5,f6])
  have bz := a5 b (show b ∈ T by simp [κ,d5,f6])
  refine ⟨d a,d b,b5,c5,?_,ω,μ,?_,?_⟩
  · rcases az with h1|h1 <;> rcases bz with h2|h2 <;> simp_all [d]
  · exact o.symm.trans ((Φ (List.map d) κ).trans (jM ..))
  · rw [← ζ,es,π,jM]
end D7
end
section
open A2 H3 J1
open A7
open C5 C9 K6 A8 A6.e6
abbrev m5 (r:ℕ) (d:r0→Prop):=A0.m5 (A1.y4 r d c9)
lemma b1j (p q) (d:p2 q=true):p2 (fe p q)=true:=by cases p<;>simp [fe,p2,d]
lemma se (d) (e : a3) : p2 (ag d e) = true := by
  have k (a b : h7) : p2 (j7 d a b) = true := rfl
  have h (a b : h7) : p2 (s6 d a b) = true := rfl
  simp only [ag,dJ,p2,b1j _ _ (k ..),b1j _ _ (h ..)]
  rw [b1j _ _ (show p2 (.z6 (s6 d e.right e.p3)
    (j7 d e.r5 e.p3)) = true from rfl)]
  rfl
lemma ud (d e) : p2 (g5 d e) = true := by
  dsimp only [g5]; split <;> rfl
lemma b3c {r d a1 a1' w h e} (a : gF r d a1 w h e) :
    gF r d a1' w h e :=
  ⟨a.1,a.2.1,mD (se ..) a.2.2.1,mD (ud ..) a.2.2.2⟩
lemma xS {r d u v} (p:m5 r d u v) (q):a4 r d c9 u q↔a4 r d c9 v q:=by
 induction p with
 | refl=>rfl
 | aF _ step h=>exact h.trans (bj step q)
lemma a69 {r d u v h e} (p : m5 r d u v) :
    gF r d c9 u h e ↔ gF r d c9 v h e := by
  simp [gF,← xS p]
def c54 (s:gj) (i4:ℕ→h7) (r:ℕ) (d:r0→Prop) (w:W):=
 ∀i,a4 r d c9 w (e5 (i4 i))→
  a0 [(i4 i).a2,(i4 i).a7] w=d5 (i4 i).a2 (i4 i).a7 (i4 i).b5 (s i)
lemma a1u {r d k u e} (r7 : gF r d c9 u k e)
    (a : a0 [e.a.a2,e.a.a7] u = d5 e.a.a2 e.a.a7 e.a.b5 true)
    (b : a0 [e.b.a2,e.b.a7] u = d5 e.b.a2 e.b.a7 e.b.b5 false) :
    a4 r d (fun _ _ => True) u (e.g1 k) := by
  let h := b3c (a1' := fun _ _ => True) r7
  exact ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1,.inl trivial,a⟩,
    ⟨h.2.1.1,h.2.1.2.1,h.2.1.2.2.1,.inl trivial,b⟩,h.2.2.1,h.2.2.2,trivial⟩
def aC (u v:W) (n:h7):=a0 [n.a2,n.a7] u≠a0 [n.a2,n.a7] v
lemma qw {r d y U V w A} (i4 : ℕ → h7) (C : J ℕ)
    (b9 : A1.g7 r U) (b3 : (i5 r d y).c4 U V)
    (o : m5 r d w U) (read : c54 A i4 r d U)
    (k : ∀ i ∈ C, aC U V (i4 i)) :
    cM C (zD r d c9 w y i4) A := by
  intro a b z h on
  let ⟨e,v,x,ε⟩ := z
  let m := (a69 o).mp ε
  let left := read a (v ▸ m.1)
  let right := read b (x ▸ m.2.1)
  rw [← v,on] at left
  rw [← x] at right
  cases off : A b with
  | true => rfl
  | false =>
    rw [off] at right
    let u := C0.pE b9 (((n3 ..).mp (((n3 ..).mp ((n3 ..).mp b3).2).1)).2) e (a1u m left right)
    rcases h with mem|mem
    · exact False.elim (k a mem (v ▸ u.1))
    · exact False.elim (k b mem (x ▸ u.2))
lemma b9m {a b:ℕ} (d:a≠b) (b5:r0) {i j:Z} (e:d5 a b b5 i=d5 a b b5 j):i=j:=by
 cases i<;>cases j<;>simp_all [d5,pair]
lemma mZ {r d w} {n m:h7} (h:a4 r d c9 w (e5 n)) (kV:a4 r d c9 w (e5 m)) (match':nn m n.a2 n.a7):m=n:=by
 rcases match' with ⟨x,y⟩|⟨x,y⟩
 · exact uD m n x y kV h
 · let ⟨b,o⟩:=h.2.2.2
   let ⟨c,k⟩:=kV.2.2.2
   rw [x,y,v7,o] at k
   exact False.elim (h.1 (by simpa [d5,f6] using (Φ List.head? k)))
lemma gK {r d w ζ v} (i4 C s)
    (p : m5 r d w v) (read : c54 s i4 r d v)
    (fI : ∀ n, a4 r d c9 w (e5 n) → ∃ j, i4 j = n)
    (o6 : cM C (zD r d c9 w ζ i4) s)
    {i} (mem : i ∈ C) (be : a4 r d c9 w (e5 (i4 i))) :
    ¬ v1 r d ζ v (i4 i).a2 (i4 i).a7 := by
  rintro ⟨e,d2,ι,h⟩
  let k : a4 r d c9 v (e5 e.a) :=
    ⟨h.1.1,h.1.2.1,h.1.2.2.1,_,h.1.2.2.2.2⟩
  let m : a4 r d c9 v (e5 e.b) :=
    ⟨h.2.1.1,h.2.1.2.1,h.2.1.2.2.1,_,h.2.1.2.2.2.2⟩
  let z : gF r d c9 v ζ e :=
    ⟨k,m,mD (se ..) h.2.2.1,mD (ud ..) h.2.2.2.1⟩
  let x := (a69 p).mpr z
  let o := (xS p _).mp be
  obtain ⟨a,b,ε,η,u⟩ : ∃ a b, i4 a = e.a ∧ i4 b = e.b ∧ (a∈C ∨ b∈C) := by
    cases d2 with
    | false =>
      let ⟨b,ν⟩ := fI _ x.2.1
      exact ⟨i,b,(mZ o k ι).symm,ν,.inl mem⟩
    | true =>
      let ⟨a,μ⟩ := fI _ x.1
      exact ⟨a,i,μ,(mZ o m ι).symm,.inr mem⟩
  let κ := read a (ε ▸ k)
  let θ := read b (η ▸ m)
  rw [ε] at κ
  rw [η] at θ
  let y := o6 a b ⟨e,ε.symm,η.symm,x⟩ u (b9m k.1 _ (κ.symm.trans h.1.2.2.2.2))
  simp [(b9m m.1 _ (θ.symm.trans h.2.1.2.2.2.2))] at y
end
section
namespace A3
open A2 D0 B0 A6.e6
lemma lP {a b b5 c5}:a∈d5 a b b5 c5∧b∈d5 a b b5 c5:=by
 simp [d5,f6]
def c2p (r) (M:b2 n) (w:J ℕ):Decidable (dX r (d3 M) w):=
 decidable_of_iff (∃a∈w,∃b∈w,∃t∈k2 M,∃c5:Z,a≠b∧t.length+16=r∧w=d5 a b t c5) (by
     constructor
     · rintro⟨a,_,b,_,t,h,v,k,d,eq⟩;exact⟨a,b,t,v,k,d,cL.mp h,eq⟩
     · rintro⟨a,b,t,v,k,d,h,rfl⟩
       exact⟨a,lP.1,b,lP.2,t,cL.mpr h,v,k,d,rfl⟩)
def dU (a:aQ α) (b:aQ β):aQ (α×β):=
 a.bind (fun _=>b) Prod.mk (fun ⟨x,y⟩=>⟨x,y,rfl⟩)
def mq (s:aQ α) (p:α→Prop) [DecidablePred p]:aQ (Subtype p):=
 ⟨hT s.fq p,fun i=>vc i (s.mem _)⟩
def cQ (r) (M:b2 n):aQ (C6.j8 r (d3 M)):=
 let d:=A9.g2 [0,1] (2*r)
 let p (c:F d.length×Z):=let T:=d.get c.1;A1.g7 r T∧
   (T=B3.iB r∨0 < T.count 0∧0 < T.count 1)∧(c.2=true↔dX r (d3 M) T)
 letI:DecidablePred p:=fun c=>by
   letI:=c2v r (d.get c.1)
   letI:=c2p r M (d.get c.1)
   unfold p;dsimp only;infer_instance
 (mq (dU (iw _) fk) p).map
   (fun c=>⟨c.val.1,c.val.2,c.property.1,c.property.2⟩)
   (fun ⟨i,b,k,h⟩=>⟨⟨(i,b),k,h⟩,rfl⟩)
lemma lr {r d w a b} (h:Rec w r d a b):a∈w∧b∈w:=by
 let ⟨t,_,_,_,c5,eq⟩:=h
 let m:=@lP a b t c5
 rw [←eq] at m
 exact⟨(W2.mp m.1).1,(W2.mp m.2).1⟩
lemma lB {r d w a b} (h:dz w r d a b):a∈w∧b∈w:=
 h.elim lr (fun z=>⟨(lr z).2,(lr z).1⟩)
instance recD (r) (M:b2 n) (w a b):Decidable (Rec w r (d3 M) a b):=by
 unfold Rec
 exact @b1v _ (k2 M) _ (fun t=>by unfold a4;infer_instance)
  (fun t z=>cL.mpr z.2.2.1)
instance edgeD (r) (M:b2 n) (w a b):Decidable (dz w r (d3 M) a b):=by
 unfold dz;infer_instance
lemma a36 {α:Type} (d k) {w:J α} (mem:w∈A9.g2 d k):w.length≤k:=by
 induction k generalizing w with
 | zero=>simpa [A9.g2] using mem
 | succ k h=>
   rcases U4.mp mem with rfl|tail
   · simp
   let ⟨a,_,gI⟩:=U1.mp tail
   obtain⟨q,m,rfl⟩:=U2.mp gI
   exact Nat.succ_le_succ (h m)
def c3r (k:ℕ) (w:J ℕ):Decidable (a6v k w):=
 decidable_of_iff (∃C∈A9.g2 w k,∀x∈w,x∈C) (by
   constructor
   · rintro⟨C,h,c⟩
     exact⟨C,a36 _ _ h,c⟩
   · rintro⟨C,o,c⟩
     let V:=C.filter (fun x=>x∈w)
     have d (x) (m:x∈w):x∈V:=by simp [V,c _ m,m]
     exact⟨V,A9.o1 _ _ _ (A03 (List.length_filter_le ..) o) (fun _ m=>of_decide_eq_true (W2.mp m).2),d⟩)
def c38 (r) (M:b2 n) (w):Decidable (a50 w r (d3 M)):=
 decidable_of_iff (∃o∈w,∃p∈w,∃q∈w,o≠p∧o≠q∧p≠q∧dz w r (d3 M) o p∧dz w r (d3 M) o q)
  ⟨fun ⟨o,_,p,_,q,_,h⟩=>⟨o,p,q,h⟩,fun ⟨o,p,q,h⟩=>⟨o,(lB h.2.2.2.1).1,p,(lB h.2.2.2.1).2,q,(lB h.2.2.2.2).2,h⟩⟩
def b83 (r) (M:b2 n) (w):Decidable (vS w r (d3 M)):=
 decidable_of_iff (∃o∈w,∃p∈w,∃e∈e9 w,o≠p∧e.1≠o∧e.1≠p∧Rec w r (d3 M) o p∧ae w [(o,0),e,(p,2)]) ⟨fun ⟨o,_,p,_,e,_,h⟩=>⟨o,p,e.1,e.2,h⟩,fun ⟨o,p,z,j,h⟩=>⟨o,(lr h.2.2.2.1).1,p,(lr h.2.2.2.1).2,(z,j),h.2.2.2.2.subset (by simp),h⟩⟩
def b6n {r} (h:0 < r) (w):Decidable (A7.d0 r w):=
 decidable_of_iff (∀a∈w,∀b∈w,¬A5.l3 r w a b)
  ⟨fun f _ _ d=>f _ (jL h d).1 _ (jL h d).2 d,fun f a _ b _=>f a b⟩
def q8 {r} (m:0 < r) (M:b2 n):aQ (C1.j8 r (d3 M)):=
 let d:=C1.fB r
 let p (i:F d.length):=let w:=d.get i;A1.g7 r w∧A7.d0 r w∧aH w r (d3 M)
 letI:DecidablePred p:=fun i=>by
   let w:=d.get i
   letI:=c2v r w;letI:=b6n m w
   letI:=c3r 4 w;letI:=c3r 3 w;letI:=c38 r M w;letI:=b83 r M w
   unfold p aH;dsimp only;infer_instance
 (mq (iw _) p).map (fun c=>⟨c.val,c.property.1,c.property.2.1,c.property.2.2⟩)
   (fun ⟨i,k,dT,h⟩=>⟨⟨i,k,dT,h⟩,rfl⟩)
end A3
end
section
namespace D5
open A8 A0
open A5 (l3 d8 gI)
def bP (a b z:ℕ):d1:=if z=a then [a,b] else [z]
lemma c3y (a b) (w:d1):d8 a b w≤w.count a:=by
 let h:=A5.ce a b (b+1) (by omega) w
 rw [n2] at h;omega
lemma c5c (a b) (w:d1):d8 a b w≤w.tail.count b:=by
 let h:=A5.kj a (a+1) b (by omega) w
 rw [n2] at h;omega
lemma aK {r a b} {w:d1} (c:g7 r w) (l:l3 r w a b):w.count a=r∧w.count b=r:=by
 let h:=c3y a b w
 let j:=c5c a b w
 let t:=A5.gP b w
 simp [n2] at t
 let k:=c a;have d:=c b
 change d8 a b w=r at l
 omega
lemma c45 {a b} (w:d1) (k:d8 a b w=w.count a) (m:d8 a b w=w.count b):(j0 b w).flatMap (bP a b)=w:=by
 cases w with
 | nil=>rfl
 | cons z t=>
   let o:z≠b:=by grind [c5c]
   by_cases u:z=a
   · subst z
     cases t with
     | nil=>simp [d8,gI] at k
     | cons c s=>
       have next:c=b:=by
         apply T6;intro h
         have d:=c3y a b (c::s)
         simp [d8,gI,h,T5] at k
         simp [d8,gI,T5] at d
         omega
       subst c
       let size:d8 a b (a::b::s)=1+d8 a b s:=by simp [d8,gI,V2 o]
       rw [size] at k m
       simp [o,V2 o] at k m
       let eq:=c45 s (by omega:d8 a b s=s.count a) (by omega:d8 a b s=s.count b)
       simpa [j0,bP,o] using Φ (List.cons a ∘ List.cons b) eq
   · let n7:d8 a b (z::t)=d8 a b t:=by simp [d8,gI,u]
     rw [n7] at k m
     simp [u,o] at k m
     simpa [j0,bP,u,o] using Φ (List.cons z) (c45 t k m)
termination_by w.length
lemma ii {r a b w} (b9:g7 r w) (l:l3 r w a b):(j0 b w).flatMap (bP a b)=w:=by
 let ⟨p,q⟩:=aK b9 l
 exact c45 w (l.trans p.s) (l.trans q.s)
lemma b6u (b:ℕ) (w:d1):(j0 b w).length+w.count b=w.length:=by induction w<;>grind [j0]
lemma b5u {r} (b:ℕ) {w:d1} (b9:g7 r w):g7 r (j0 b w):=by
 intro a;rw [drop_count];split
 · omega
 · exact b9 a
lemma b7o {A:Type} (M:q3 A) (b:ℕ) {u v:d1} (h:M.c4 u v):M.c4 (j0 b u) (j0 b v):=by
 have eq (z:d1):x8 [b] z=j0 b z:=by
  unfold x8 j0;apply Y2;intro a _;by_cases e:a=b<;>simp [e]
 simpa [eq] using uo M [b] h
lemma lW {f g:ℕ→d1} (h:∀z,f z≠[]) (d:∀z,g z≠[]) (z:ℕ):(f z).flatMap g≠[]:=by
 let ⟨a,m⟩:=List.exists_mem_of_ne_nil _ (h z)
 exact fun nil=>d a ((List.flatMap_eq_nil_iff.mp nil) a m)
def b7n (r:ℕ) (u v:d1):Prop:=∃a b,
 (l3 r u a b∧¬l3 r v a b)∨(l3 r v a b∧¬l3 r u a b)
lemma sJ {r d y} (ι : 0 < r) (u v : d1) (m : g7 r u) (o : g7 r v)
    (b3 : (i5 r d y).c4 u v) :
    ∃ A B : d1, ∃ h : ℕ → d1, (∀ x, h x ≠ []) ∧ A.flatMap h = u ∧ B.flatMap h = v ∧
      g7 r A ∧ g7 r B ∧ (i5 r d y).c4 A B ∧
      (∀ a b, ¬ (l3 r A a b ∧ l3 r B a b)) ∧
      ((A7.d0 r A ∧ A7.d0 r B) ∨ b7n r A B) := by
  classical
  by_cases mG : ∃ a b, l3 r u a b ∧ l3 r v a b
  · let ⟨a,b,ε,μ⟩ := mG
    let θ : (j0 b u).length < u.length := by
      let c := (aK m ε).2; have l := b6u b u; omega
    let ⟨A,B,h,w,ζ,η,ν,κ,k,last,done⟩ := sJ ι (j0 b u) (j0 b v)
      (b5u b m) (b5u b o) (b7o _ b b3)
    have op (z) : bP a b z ≠ [] := by by_cases e : z = a <;> simp [bP,e]
    refine ⟨A,B,fun z => (h z).flatMap (bP a b),lW w op,?_,?_,ν,κ,k,last,done⟩
    · rw [← A01,ζ,ii m ε]
    · rw [← A01,η,ii o μ]
  · have no (a b : ℕ) := fun z6 => mG ⟨a,b,z6⟩
    refine ⟨u,v,fun a => [a],by simp,by simp,by simp,m,o,b3,no,?_⟩
    by_cases all : A7.d0 r u ∧ A7.d0 r v
    · exact .inl all
    · right
      by_cases one : ∃ a b, l3 r u a b
      · let ⟨a,b,l⟩ := one; exact ⟨a,b,.inl ⟨l,fun j => no a b ⟨l,j⟩⟩⟩
      · by_cases two : ∃ a b, l3 r v a b
        · let ⟨a,b,l⟩ := two; exact ⟨a,b,.inr ⟨l,fun j => no a b ⟨j,l⟩⟩⟩
        · exact (all ⟨fun a b l => one ⟨a,b,l⟩,fun a b l => two ⟨a,b,l⟩⟩).elim
termination_by u.length
lemma eg {G:d1→d1→Prop} (h:ℕ→d1) (o:∀x,h x≠[]) {A B:d1} (d:m3 G A B):m3 G (A.flatMap h) (B.flatMap h):=by
 induction d with
 | refl=>exact .refl _
 | aF _ step v=>
   obtain⟨a,b,l,k,f,m,an,u,w,rfl,rfl⟩:=step
   exact .aF v ⟨a,b,l.flatMap h,k.flatMap h,fun z=>(f z).flatMap h,m,an,u,lW w o,by simp [A01],by simp [A01]⟩
end D5
end
section
open A2 A6.e6
def a5p {α:Type} (u v:J α) (a b:α):=[a,b].Sublist u∧[b,a].Sublist v
inductive uY {α:Type} (mates:α→α→Prop):J α→J α→Prop where
 | nil:uY mates [] []
 | o2 (x) {u v}:uY mates u v→uY mates (x::u) (x::v)
 | pair (x y) {u v}:mates x y→uY mates u v→uY mates (x::y::u) (y::x::v)
lemma c15 {α:Type} (a:α) {b:α} {w:J α} (d:b∈w):[a,b].Sublist (a::w):=(A19.mpr d).cons₂ a
lemma q7 {α:Type} [A40 α] {a b:α} {u v:J α} (k:a≠b) (e0:(a::u).Nodup) (n7:(a::u).Perm (b::v)) (M:α→α→Prop) (sE:∀{x y},M x y→M y x) (h:∀{x y z},M x y→M x z→y=z) (d:∀x y,a5p (a::u) (b::v) x y→M x y):∃t,u=b::t:=by
 let m:=(U4.mp (n7.mem_iff.mpr (U3:b∈b::v))).resolve_left (V2 k)
 let ζ:=(U4.mp (n7.mem_iff.mp (U3:a∈a::u))).resolve_left k
 let η:=sE (d _ _ ⟨c15 _ m,c15 _ ζ⟩)
 cases u with
 | nil=>contradiction
 | cons c t=>
   by_cases e:c=b
   · exact⟨t,by rw [e]⟩
   let ε:=(U4.mp m).resolve_left (V2 e)
   let o:=(U4.mp (n7.mem_iff.mp (show c∈a::c::t by simp))).resolve_left e
   let w:=sE (d _ _ ⟨(c15 c ε).cons a,c15 b o⟩)
   let θ:=h w η
   exact False.elim ((W1.mp e0).1 (θ▸U3))
lemma b0j {α:Type} [A40 α] (M:α→α→Prop) (sE:∀{x y},M x y→M y x) (d:∀{x y z},M x y→M x z→y=z) (u v:J α) (e0:u.Nodup) (n7:u.Perm v) (k:∀x y,a5p u v x y→M x y):uY M u v:=by
 cases u with
 | nil=>obtain rfl:=n7.nil_eq;exact .nil
 | cons a u=>
   cases v with
   | nil=>cases n7.length_eq
   | cons b v=>
     by_cases eq:a=b
     · subst b
       exact .o2 a (b0j M sE d u v (W1.mp e0).2 ((List.perm_cons _).mp n7) (fun x y e=>k x y ⟨e.1.cons a,e.2.cons a⟩))
     · obtain⟨u',rfl⟩:=q7 eq e0 n7 M sE d k
       obtain⟨v',rfl⟩:=q7 (V2 eq) (n7.nodup_iff.mp e0) n7.symm M sE d
         (fun x y h=>sE (k y x ⟨h.2,h.1⟩))
       let m:(a::b::u').Perm (a::b::v'):=n7.trans (.swap _ _ _)
       let mG:=(List.perm_cons _).mp ((List.perm_cons _).mp m)
       let pair:=k a b ⟨c15 _ U3,c15 _ U3⟩
       exact .pair a b pair (b0j M sE d u' v' ((W1.mp (W1.mp e0).2).2) mG (fun x y e=>k x y ⟨(e.1.cons b).cons a,(e.2.cons a).cons b⟩))
termination_by u.length
end
section
namespace K9
open A8 A2 D0 A6.e6
def mA (x y i:ℕ):Prop:=
 (x=a2 i∧y=a7 i)∨(x=a7 i∧y=a2 i)
lemma a9 (x:ℕ):x=a2 (x/2)∨x=a7 (x/2):=by
 unfold a2 a7;omega
lemma uQ {t i} (w:i < t) (b1 tail:W) (c5:ℕ→Z):lG (f1 t b1 tail c5) (a2 i) (a7 i):=by
 let d:=(List.range i).flatMap g8
 let k:=((List.range (t-(i+1))).map (fun x=>i+1+x)).flatMap g8
 let eq:List.range t=(List.range i++[i])++
     (List.range (t-(i+1))).map (fun x=>i+1+x):=by
   conv=>lhs;arg 1;rw [show t=(i+1)+(t-(i+1)) by omega]
   rw [List.range_add,List.range_succ]
 have aE (x:ℕ) (inside:x=a2 i∨x=a7 i):x∉d:=by
   intro m
   let ⟨j,o,h⟩:=U1.mp m
   let v:=V9.mp o
   let u:x=a2 j∨x=a7 j:=by simpa [g8,or_assoc,or_left_comm,or_comm] using h
   unfold a2 a7 at*;omega
 refine⟨by simp [a2,a7],d,k++b1++(List.range t).flatMap (c3 c5)++tail,?_,
   aE _ (.inl rfl),aE _ (.inr rfl)⟩
 unfold f1
 conv=>lhs;arg 1;arg 1;arg 1;rw [eq]
 simp [d,k,j6,g8]
lemma c1s {r k η t b1 tail V} (k6 : ∀ x ∈ b1 ++ tail, x < 2*t)
    (b9 : A0.g7 r (f1 t b1 tail (b6 false)))
    (m : (i5 r k η).c4 (f1 t b1 tail (b6 false)) V)
    {x y} (ε : x ≠ y)
    (w : a0 [x,y] (f1 t b1 tail (b6 false)) ≠ a0 [x,y] V) :
    ∃ i < t, mA x y i := by
  let U := f1 t b1 tail (b6 false)
  let ⟨a,b,b5,c5,o8,z,d,u,_⟩ := D7.o0 b9 m ε w
  let r7 : dz U r k x y := by
    rcases o8 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨b5,ε,z,d,c5,u⟩
    · exact .inr ⟨b5,V2 ε,z,d,c5,(v7 _ _ _).trans u⟩
  let o : x ∈ a0 [x,y] (f1 t b1 tail (b6 false)) := by
    rw [u]; rcases o8 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [d5,f6]
  let ι := nW _ k6 x (W2.mp o).1
  let ζ : x/2 < t := by omega
  let θ := a9 x
  let κ : y = a2 (x/2) ∨ y = a7 (x/2) := by
    apply T6; intro v
    exact (fP (uQ ζ b1 tail _) θ
      ⟨fun h => v (.inl h),fun h => v (.inr h)⟩) r7
  exact ⟨x/2,ζ,by unfold mA; omega⟩
lemma a2t (l8:J ℕ) (h:l8.Nodup) (c5:ℕ→Z) (i:ℕ):a0 [a2 i,a7 i] (l8.flatMap (c3 c5))=(if i∈l8 then c3 c5 i else []):=by
 induction l8 with
 | nil=>simp [a0]
 | cons j l8 k=>
   rw [U0,f3,k (W1.mp h).2]
   by_cases eq:i=j
   · subst j
     let d:=(W1.mp h).1
     cases b:c5 i<;>simp [c3,b,d,a0]
   · let no:a0 [a2 i,a7 i] (c3 c5 j)=[]:=by
       apply cC
       intro z m
       let jU:=by
         cases b:c5 j<;>simpa [c3,b,or_comm] using m
       simp [or_false]
       unfold a2 a7 at*;omega
     simp [no,eq]
def c65 (t:ℕ) (b1:W):=
 (List.range t).flatMap g8++b1
lemma own {t i} (d:i < t) (b1 tail:W) (c5:ℕ→Z) (m6:a0 [a2 i,a7 i] tail=[a2 i,a7 i]):a0 [a2 i,a7 i] (f1 t b1 tail c5)=a0 [a2 i,a7 i] (c65 t b1)++(c3 c5 i++[a2 i,a7 i]):=by grind [f1,c65,f3,a2t,A09,T7]
lemma b82 (x y i:ℕ) (h:¬mA x y i) (c5:ℕ→Z):a0 [x,y] (c3 c5 i)=a0 [x,y] (c3 (b6 false) i):=by
 by_cases b:c5 i
 · let d:(∀a∈[a2 i],a∉[x,y])∨(∀a∈[a7 i],a∉[x,y]):=by
     simp [or_false,forall_eq]
     unfold mA a2 a7 at*;omega
   let k:=pZ [x,y] [] [a2 i] [a7 i] [] d
   simpa [c3,b6,b] using k.s
 · simp [c3,b6,b]
lemma kV {t x y} (b1 tail:W) (c5:ℕ→Z) (none:∀i < t,¬mA x y i):a0 [x,y] (f1 t b1 tail c5)=a0 [x,y] (f1 t b1 tail (b6 false)):=by
 have d (l8:J ℕ) (all:∀i∈l8,¬mA x y i):
     a0 [x,y] (l8.flatMap (c3 c5))=
       a0 [x,y] (l8.flatMap (c3 (b6 false))):=by
   induction l8 with
   | nil=>rfl
   | cons i l8 k=>
     simp [f3]
     rw [b82 x y i (all i U3) c5,k (fun j h=>all j (U6 _ h))]
 grind [f3,f1]
lemma wO (w:W) (x y:ℕ):a0 [x,y] w=a0 [y,x] w:=v7 _ _ _
lemma c6a (w:W) (x:ℕ):a0 [x,x] w=List.replicate (w.count x) x:=by
 induction w with
 | nil=>simp [a0]
 | cons z w d=>by_cases eq:z=x<;>simp_all [a0,W9]
lemma lg {r m η t b1 tail V} (k6 : ∀ x ∈ b1 ++ tail, x < 2*t)
    (b9 : A0.g7 r (f1 t b1 tail (b6 false)))
    (m6 : ∀ i < t, a0 [a2 i,a7 i] tail = [a2 i,a7 i])
    (b3 : (i5 r m η).c4 (f1 t b1 tail (b6 false)) V) :
    ∃ c5, V = f1 t b1 tail c5 := by
  classical
  let U := f1 t b1 tail (b6 false)
  let c5 := fun i => decide (a0 [a2 i,a7 i] U ≠ a0 [a2 i,a7 i] V)
  have d (i : ℕ) (h : i < t) :
      a0 [a2 i,a7 i] V = a0 [a2 i,a7 i] (f1 t b1 tail c5) := by
    let x := a2 i
    let y := a7 i
    let K := a0 [x,y] (c65 t b1)
    let ζ : x ≠ y := by simp [x,y,a2,a7]
    let dM : a0 [x,y] U = K ++ [x,y,x,y] := by
      simpa [K,U,x,y,c3,b6] using own h b1 tail (b6 false) (m6 i h)
    by_cases eq : a0 [x,y] U = a0 [x,y] V
    · let v : c5 i = false := by
        change decide (a0 [x,y] U ≠ a0 [x,y] V) = false
        simp [eq]
      rw [own h b1 tail c5 (m6 i h)]
      exact eq.s.trans (by simpa [c3,v] using dM)
    · let v : c5 i = true := decide_eq_true eq
      let ⟨a,b,b5,c,o8,_,_,u,comp⟩ := D7.o0 b9 b3 ζ eq
      let e : K ++ [x,y,x,y] = f6 a b b5 ++ (pair a b c ++ [a,b]) :=
        dM.symm.trans u
      let z := Φ List.length e
      let ι : K.length = (f6 a b b5).length := by
        cases c <;> simp [pair,          List.length_nil] at z <;> omega
      let ⟨θ,y2⟩ := List.append_inj e ι
      let ε : a = x ∧ b = y ∧ c = false := by
        cases c <;> simp [pair] at y2 ⊢ <;> omega
      obtain ⟨rfl,rfl,rfl⟩ := ε
      rw [own h b1 tail c5 (m6 i h)]
      simpa [d5,pair,c3,v,K,x,y] using comp.trans (by
        change d5 x y b5 true = K ++ [y,x,x,y]
        rw [θ]; rfl)
  refine ⟨c5,E3.b48 (fun x y => ?_)⟩
  by_cases eY : ∃ i < t, mA x y i
  · obtain ⟨i,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := eY
    · exact d i h
    · exact (wO _ _ _).trans ((d i h).trans (wO _ _ _))
  · let k : ∀ i < t, ¬ mA x y i := fun i h w => eY ⟨i,h,w⟩
    rw [kV b1 tail c5 k]
    by_cases eq : x = y
    · subst y; rw [c6a,c6a,D7.aD b9 b3 x]
    · apply T6; intro o
      exact eY (c1s k6 b9 b3 eq (V2 o))
lemma mL (t i) (d:i < t):a0 [a2 i,a7 i] ((List.range t).flatMap (c3 (b6 false)))=[a2 i,a7 i]:=by
 rw [a2t _ A09,if_pos (V9.mpr d)];rfl
lemma b9d {t i} (h:i < t) (b1 tail c5) (d:c5 i=true) (m6:a0 [a2 i,a7 i] tail=[a2 i,a7 i]):a0 [a2 i,a7 i] (f1 t b1 tail c5)≠a0 [a2 i,a7 i] (f1 t b1 tail (b6 false)):=by
 rw [own h b1 tail c5 m6,own h b1 tail (b6 false) m6]
 simp [c3,b6,d,a2,a7]
lemma b72 {t i:ℕ} (o:i < t) (b1 tail:W) (c5:ℕ→Z) (h:a0 [a2 i,a7 i] tail=[a2 i,a7 i]) (b5:r0) (l4:be (f1 t b1 tail c5) (a2 i) (a7 i) b5):a0 [a2 i,a7 i] (f1 t b1 tail c5)=d5 (a2 i) (a7 i) b5 (c5 i):=by
 let ⟨dE,eq⟩:=l4
 let u:a2 i≠a7 i:=by simp [a2,a7]
 let qA:=(own o b1 tail c5 h).symm.trans eq
 unfold d5 at qA
 have k:=Φ List.length qA
 have m:=List.append_inj_right qA (by
   cases bi:c5 i<;>cases dE<;>simp [c3,bi,pair] at k<;>omega)
 have d:dE=c5 i:=by
   cases bi:c5 i<;>cases dE<;>simp_all [c3,pair]
 exact d▸eq
end K9
end
section
namespace J5
open A2 A8 J1 H3
open A7 K6 C5
open H4 A6.e6
def fS (s:gj) (i:ℕ):gj:=fun j=>if j=i then !s j else s j
def Off (C:J ℕ) (A s:gj):=∀j,j∉C→s j=A j
structure a59 (r:ℕ) (allow:r0→Prop) (u v:W) (n:h7) where
 f:A1.d7 ℕ
 c5:Z
 l:W
 k:W
 a2:f.p=[n.a2]
 a7:f.q=[n.a7]
 ut:f.c4 r allow c9
 dM:u=d2 f l k c5
 fr:v=d2 f l k (!c5)
lemma a59.step {r d u v n} (g:a59 r d u v n) (h:A1.g7 r u):A1.y4 r d c9 u v:=⟨g.f,g.c5,g.l,g.k,g.ut,g.dM,g.fr,h⟩
lemma zj {r d u v} (h:m5 r d u v) (b9:A1.g7 r u):A1.g7 r v:=h.y0 b9 (fun k _=>k.vT)
lemma a4c {r d u v} (h:m5 r d u v) (dT:d0 r u):d0 r v:=h.y0 dT (fun m iL a b k=>iL a b ((wj m a b).mpr k))
structure nU (r:ℕ) (allow:r0→Prop) (C:J ℕ) (A:gj)
   (f1:gj→W) (i4:ℕ→h7):Prop where
 fI:∀n,a4 r allow c9 (f1 A) (e5 n)→∃j,i4 j=n
 i1:∀i∈C,a4 r allow c9 (f1 A) (e5 (i4 i))
 dE:∀s,Off C A s→c54 s i4 r allow (f1 s)
 flip:∀s,Off C A s→∀i∈C,
   Nonempty (a59 r allow (f1 s) (f1 (fS s i)) (i4 i))
lemma a65 {A s C i} (d:Off C A s) (mem:i∈C):Off C A (fS s i):=by
 intro j h
 let k:j≠i:=fun e=>h (e▸mem)
 simpa [fS,k] using d j h
lemma eR {r d C A f1 i4} (g:nU r d C A f1 i4) (B) (m:Off C A B) (ε:A1.g7 r (f1 A)):m5 r d (f1 A) (f1 B):=by
 have o (v:J ℕ) (sub:∀i∈v,i∈C):∃s,Off C A s∧
     m5 r d (f1 A) (f1 s)∧∀i∈v,s i=B i:=by
   induction v with
   | nil=>exact⟨A,fun _ _=>rfl,.refl _,by simp⟩
   | cons i v y=>
     let ⟨s,k,k3,eq⟩:=y (fun j mem=>sub j (U6 i mem))
     by_cases done:s i=B i
     · exact⟨s,k,k3,fun j mem=>(U4.mp mem).elim (fun u=>u▸done) (eq j)⟩
     let x:=sub i U3
     let ⟨f⟩:=g.flip s k i x
     refine⟨fS s i,a65 k x,.aF k3 (f.step (zj k3 ε)),?_⟩
     intro j mem
     by_cases u:j=i
     · subst j;cases h:s i<;>cases z:B i<;>simp_all [fS]
     · simpa [fS,u] using eq j ((U4.mp mem).resolve_left u)
 let ⟨s,k,k3,gI⟩:=o C (fun _ h=>h)
 let eq:=funext fun i=>by
   by_cases w:i∈C
   · exact gI i w
   · exact (k i w).trans (m i w).symm
 exact eq▸k3
lemma a1z {r d ε C A B f1 i4} (χ : a26 ε)
    (g : nU r d C A f1 i4) (m : Off C A B)
    (bf : ∀ i∈C, A i≠B i)
    (b9 : A1.g7 r (f1 A)) (dT : d0 r (f1 A))
    (b3 : (i5 r d ε).c4 (f1 A) (f1 B)) :
    m3 (fun u v => (i5 r d ε).c4 u v ∧ jT u v ≤ bound r)
      (f1 A) (f1 B) ∨ Nonempty (i6 d ε) := by
  classical
  let E := zD r d c9 (f1 A) ε i4
  have o : Off C A A := fun _ _ => rfl
  have AB := eR g B m b9
  have w (i : ℕ) (hi : i∈C) : aC (f1 A) (f1 B) (i4 i) := by
    have be := g.i1 i hi
    have left := g.dE A o i be
    intro eq
    have τ := left.symm.trans (eq.trans (g.dE B m i ((xS AB _).mp be)))
    have e0 := bf i hi
    cases x : A i <;> cases y : B i <;> simp_all [d5,pair,be.1,V2 be.1]
  have ν (i : ℕ) (mem : i∈C) : bK r d c9 (f1 A) ε (i4 i) :=
    cE b9 (uN b3) (w i mem)
      (.refl _) dT _ (.inl ⟨rfl,rfl⟩) (g.i1 i mem)
  by_cases θ : ∃ a, b28 (a5c C E) a a
  · let ⟨a,p⟩ := θ
    exact .inr (yD χ i4 C ν p)
  have ι : cM C E A := qw i4 C b9 b3 (.refl _) (g.dE _ o) w
  have vd : cM C E B := qw i4 C (zj AB b9) (fun f => (b3 f).symm) AB
    (g.dE _ m) (fun i h eq => w i h eq.symm)
  have o2 (a : ℕ) (ψ : A a≠B a) : a∈C := by
    apply T6; intro out; exact ψ (m a out).symm
  have q1 (s : gj) (k3 : A0.m5 (b3b C E B) A s) : Off C A s ∧
      m3 (fun u v => (i5 r d ε).c4 u v ∧ jT u v ≤ bound r)
        (f1 A) (f1 s) := by
    induction k3 with
    | refl => exact ⟨o,.refl _⟩
    | @aF s t _ flip ih =>
      let ⟨gs,gt,i,mem,_,ψ,ζ⟩ := flip
      have π : t = fS s i := funext fun j => by
        by_cases ji : j = i
        · subst j; cases x : s i <;> cases y : t i <;> simp_all [fS]
        · simpa [fS,ji] using (ζ j ji).symm
      have φ : Off C A t := π ▸ a65 ih.1 mem
      have ρ := eR g s ih.1 b9
      have ω := eR g t φ b9
      let ⟨f⟩ := g.flip s ih.1 i mem
      let ⟨η⟩ := g.flip A o i mem
      have ξ : f1 t = d2 f.f f.l f.k (!f.c5) := π ▸ f.fr
      have μ := by
        cases b : f.c5
        · simpa [f.dM,b] using (zj ρ b9)
        · simpa [ξ,b,Bool.not_true] using (zj ω b9)
      have σ := gK i4 C s ρ (g.dE s ih.1) g.fI gs mem (g.i1 i mem)
      have υ := gK i4 C t ω (g.dE t φ) g.fI gt mem (g.i1 i mem)
      have z (b : Z) : ¬v1 r d ε (d2 f.f f.l f.k b)
          (i4 i).a2 (i4 i).a7 := by
        rw [f.dM] at σ; rw [ξ] at υ
        cases fb : f.c5 <;> cases b <;> simp_all
      let w4 : H4.rN r d ε (f1 A) (f1 B) (f1 s) (f1 t) :=
        ⟨(i4 i).a2,(i4 i).a7,f.f,f.l,f.k,f.c5,f.a2,f.a7,f.ut,μ,
          ⟨η.f,η.c5,η.l,η.k,η.a2,η.a7,η.ut,η.dM⟩,w i mem,
          f.dM ▸ ρ,f.dM ▸ a4c ρ dT,z,f.dM,ξ⟩
      exact ⟨φ,.aF ih.2 (w4.step b9 b3)⟩
  exact .inl (q1 B (c3x (C := C) (E := E) (fun a p => θ ⟨a,p⟩) A B ι vd o2)).2
end J5
end
section
namespace A3
open A2 B0 C3 A6.e6
def i3 (d:J r0):J k8:=
 d.flatMap (fun t=>fk.fq.map (.l4 t))++(iw 5).fq.flatMap (fun p=>fk.fq.map (.y7 p))
def q1 (w:J ℕ) (d:J r0):J bG:=
 w.flatMap fun b=>(i3 d).map (Prod.mk b)
lemma b8u {w o i a} (h:f2 w o i a):a∈w:=by
 let ⟨j,d⟩:=h
 exact A6.e6.n0 _ _ (a,j) (d.subset (by simp))
lemma c3h {r w a1 a b c} (M:b2 n) (h:a4 r (d3 M) a1 w (r9 r a b c)):(b,c)∈q1 w (k2 M):=by
 let ⟨_,_,gh⟩:=(sn h)
 apply U1.mpr
 refine⟨b,b8u gh,U2.mpr ⟨c,?_,rfl⟩⟩
 unfold i3
 cases c with
 | y7 p v=>exact A21 _ (U1.mpr ⟨p,(iw 5).mem _,W4 (fk.mem v)⟩)
 | l4 t v=>
   let d:d3 M t:=by cases v<;>exact h.2.2.1
   exact Z8 _ (U1.mpr ⟨t,cL.mpr d,W4 (fk.mem v)⟩)
lemma b7h {r w a1 c6} (M:b2 n) (p:J bG) (x9:aj r (d3 M) a1 w c6 p):∀e∈p,e∈q1 w (k2 M):=by
 induction p generalizing c6 with
 | nil=>simp
 | cons e k h=>
   rcases e with ⟨b,c⟩
   intro z d
   exact (U4.mp d).elim (fun eq=>eq▸c3h M x9.1) (h x9.2 z)
def b2t (w:J ℕ):=
 w.map q9.l9++(A9.g2 w 5).map q9.x7
lemma b7g {r h a1 w o i} (d) (b3:a4 r h a1 w (i7 r o i d)):d∈b2t w:=by
 cases d with
 | l9 a=>exact Z8 _ (W4 (b8u b3.1.2))
 | x7 k=>
   have pos (a) (m:a∈k):w.count a=r∧j2 i∧f2 w o i a:=
     (oC _).mp b3.2.2.1 _ (W4 m)
   exact A21 _ (W4 (A9.o1 _ _ k (Nat.le_of_eq b3.1) (fun a m=>b8u (pos a m).2.2)))
def a3r (w:J ℕ) (h:J r0):J d4:=
 (uk w h).flatMap fun a=>fk.fq.flatMap fun b=>fk.fq.flatMap fun w8=>
  (A9.g2 (q1 w h) 6).flatMap fun p=>(List.range 12).flatMap fun i=>
   (b2t w).map fun d=>⟨a,b,w8,p,i,d⟩
lemma b4v {r a1 w} (M:b2 n) (s:d4) (h:a4 r (d3 M) a1 w (s.g1 r)):s∈a3r w (k2 M):=by
 let ⟨k,x9,term⟩:=hO s h
 let i:=A7.yh _ term
 let d:s.g3 <12:=by unfold j2 at i;omega
 simp only [a3r,U1,U2]
 exact⟨_,(hC (k2 M) (fun _ h=>cL.mpr h) _ (aw h.1)),_,fk.mem _,_,fk.mem _,_,(A9.o1 _ _ _ k (b7h M _ x9)),_,V9.mpr d,_,b7g _ term,rfl⟩
def xA:aQ Dir:=⟨[.right,.left,.r5,.up],fun d=>by cases d<;>simp⟩
def gb (w:J ℕ) (h:J r0):J b0:=
 let i4:=uk w h
 i4.flatMap fun a=>fk.fq.flatMap fun c5=>i4.flatMap fun b=>i4.flatMap fun c=>
   xA.fq.flatMap fun d=>fk.fq.map fun w8=>⟨a,c5,b,c,d,w8⟩
lemma b4a {r a1 w} (M : b2 n) (f : b0)
    (d : a4 r (d3 M) a1 w (f.g1 (e7 n))) : f∈gb w (k2 M) := by
  let ⟨a,b,c⟩ := aa (k2 M) (fun _ h=>cL.mpr h) _ d
  simp only [gb,U1,U2]
  exact ⟨_,a,_,fk.mem _,_,b,_,c,_,xA.mem _,_,fk.mem _,rfl⟩
def b8k (w:J ℕ) (d:J r0):J bh:=
 (a3r w d).map .r1++(gb w d).map .uF
instance pairD (a b:ℕ):DecidableRel (dt a b):=by
 intro x y;unfold dt;infer_instance
def c4k {r} (d : 0 < r) (M : b2 n) (w : J ℕ) (fV : Z) (a b : ℕ) :
    Decidable (∃ g : bh, g.oG = fV ∧ g.a8.a2 = a ∧ g.a8.a7 = b ∧
      a4 r (d3 M) (dt a b) w (g.g1 r (e7 n))) := by
  refine @b1v _ (b8k w (k2 M)) _ ?_ ?_
  · intro g
    letI := b17 d (d3 M) (dt a b) w (g.g1 r (e7 n))
      (by cases g with | r1 s => exact c4d r s | uF f => exact c3l n f)
    infer_instance
  · intro g h
    cases g with
    | r1 s => exact Z8 _ (W4 (b4v M s h.2.2.2))
    | uF f => exact A21 _ (W4 (b4a M f h.2.2.2))
def yI (s:aQ α) (b:α→Type) (t:(i:α)→aQ (b i)):aQ (Sigma b):=
 ⟨s.fq.flatMap (fun i=>(t i).fq.map (Sigma.mk i)),fun ⟨i,v⟩=>U1.mpr ⟨i,s.mem _,W4 ((t i).mem v)⟩⟩
abbrev rq (r:ℕ):=(k:Z)×(F (m2 r k).length×F (y1 k)×F (y1 k))
def m7 {r} (m : 0 < r) (M : b2 n) : aQ (j8 r (d3 M) (e7 n)) :=
  let p (xE : rq r) := let w:=(m2 r xE.1).get xE.2.1
    A1.g7 r w ∧ ∃g : bh, g.oG = xE.1 ∧ g.a8.a2 = xE.2.2.1.val ∧ g.a8.a7 = xE.2.2.2.val ∧
      a4 r (d3 M) (dt xE.2.2.1 xE.2.2.2) w (g.g1 r (e7 n))
  letI : DecidablePred p := fun xE => by
    let w:=(m2 r xE.1).get xE.2.1
    letI := c2v r w; letI := c4k m M w xE.1 xE.2.2.1 xE.2.2.2
    unfold p; dsimp only; infer_instance
  let b6g : aQ (rq r) := yI fk _ (fun k => dU (iw _) (dU (iw _) (iw (y1 k))))
  (mq b6g p).map (fun c=>⟨c.val.1,c.val.2.1,c.val.2.2.1,c.val.2.2.2,c.property.1,c.property.2⟩)
    (fun ⟨k,i,a,b,h,d⟩=>⟨⟨⟨k,i,a,b⟩,h,d⟩,rfl⟩)
end A3
end
section
open A8 P2
def kD (k:ℕ) (w:W):=∀x∈w,x < k
def ue {S:Type} (M:q3 S) (d9:J (W×W)):=
 (∀u v,(u,v)∈d9→u≠[]∧v≠[]∧M.c4 u v)∧
 ∀u v,u≠[]→v≠[]→M.c4 u v→m3 (fun u v=>(u,v)∈d9) u v
lemma uE {S:Type} (M:q3 S) (w f g) (h:∀x∈w,f x=g x):M.eval f w=M.eval g w:=by induction w<;>grind [q3.eval]
def xr {S:Type} (M:q3 S) (k:ℕ) (w:W) (v:F k→S):=
 M.eval (fun x=>if h:x < k then v ⟨x,h⟩ else M.kJ) w
lemma b5e {S:Type} (M:q3 S) {k u v} (d:kD k u) (h:kD k v) (eq:xr M k u=xr M k v):M.c4 u v:=by
 intro f
 let g (i:F k):=f i.val
 have read (w:W) (l:kD k w):xr M k w g=M.eval f w:=
   uE _ _ _ _ (fun x m=>by simp [l x m,g])
 exact (read u d).symm.trans ((congrFun eq g).trans (read v h))
lemma a4l {S:Type} (M:q3 S) (finite:u4 S) (k):∃o:J W,(∀z∈o,z≠[]∧kD k z)∧∀w,w≠[]→kD k w→∃z∈o,M.c4 w z:=by
 classical
 let qF:u4 (F k→S):=pi (fin k) (fun _=>finite) (fun _=>M.kJ)
 let ⟨u,fI⟩:=pi qF (fun _=>finite) (fun _=>M.kJ)
 let d (t:(F k→S)→S):=∃w:W,w≠[]∧kD k w∧xr M k w=t
 let js (t:(F k→S)→S):=if h:d t then [Classical.choose h] else []
 refine⟨u.flatMap js,?_,?_⟩
 · intro z m
   let ⟨t,_,gI⟩:=U1.mp m
   by_cases h:d t
   · grind
   · simp [js,h] at gI
 · intro w v yP
   let t:=xr M k w
   let h:d t:=⟨w,v,yP,rfl⟩
   let ⟨_,x,y⟩:=A00 h
   exact⟨Classical.choose h,U1.mpr ⟨t,fI t,by simp [js,h]⟩,
     b5e M yP x y.s⟩
lemma c32 {d9:J (W×W)} {u v:W} (m:(u,v)∈d9) (a:u≠[]) (b:v≠[]):bG (fun p q=>(p,q)∈d9) u v:=
 ⟨u,v,[],[],fun i=>[i],.inl m,a,b,by simp,by simp,by simp⟩
lemma a4d {S:Type} (M:q3 S) (finite:u4 S) (k:ℕ):∃d9:J (W×W),(∀u v,(u,v)∈d9→u≠[]∧v≠[]∧M.c4 u v)∧∀u v,u≠[]→v≠[]→kD k u→kD k v→M.c4 u v→m3 (fun a b=>(a,b)∈d9) u v:=by
 classical
 let ⟨d,ζ,η⟩:=a4l M finite k
 let left:=(List.range k).flatMap (fun x=>([]::d).map (List.cons x))
 let xT:=left.flatMap (fun w=>d.map (fun z=>(w,z)))
 let d9:=xT.filter (fun p=>decide (p.1≠[]∧p.2≠[]∧M.c4 p.1 p.2))
 have o (x:ℕ) (θ:x < k) (q z:W) (b32:q∈[]::d) (y:z∈d)
     (h:M.c4 (x::q) z):bG (fun a b=>(a,b)∈d9) (x::q) z:=by
   let κ:=(ζ _ y).1
   apply c32 _ (by simp) κ
   apply W2.mpr
   refine⟨U1.mpr ⟨x::q,?_,U2.mpr ⟨z,y,rfl⟩⟩,?_⟩
   · exact U1.mpr ⟨x,V9.mpr θ,W4 b32⟩
   · simpa using And.intro κ h
 have b94 (w:W) (κ:w≠[]) (yP:kD k w):∀z∈d,M.c4 w z→
     m3 (fun a b=>(a,b)∈d9) w z:=by
   induction w with
   | nil=>contradiction
   | cons x ι ρ=>
     intro z y h
     let θ:=yP _ U3
     by_cases ε:ι=[]
     · subst ι;exact .aF (.refl _) (o _ θ [] z U3 y h)
     let tail:kD k ι:=fun j m=>yP j (U6 x m)
     let ⟨q,m,b3⟩:=η ι ε tail
     let last:M.c4 (x::q) z:=fun f=>
       (Φ (M.op (f x)) (b3 f).symm).trans (h f)
     exact .aF (by simpa using (D5.cr [x] [] (ρ ε tail q m b3))) (o _ θ q z (U6 _ m) y last)
 refine⟨d9,fun u v m=>(of_decide_eq_true (W2.mp m).2),?_⟩
 intro u v ν σ μ π h
 let ⟨z,ξ,i9⟩:=η u ν μ
 let U:=b94 u ν μ z ξ i9
 let V:=b94 v σ π z ξ (fun f=>(h f).symm.trans (i9 f))
 exact U.trans (V.symm (fun step=>H4.zn step))
lemma b70 {S:Type} (M:q3 S) (d) (w:W) (f):M.eval f (w.map d)=M.eval (fun a=>f (d a)) w:=by induction w<;>grind [q3.eval]
lemma b4w {S:Type} (M:q3 S) (finite:u4 S) (k):∃d9:J (W×W),(∀u v,(u,v)∈d9→u≠[]∧v≠[]∧M.c4 u v)∧∀u v,u≠[]→v≠[]→jT u v≤k→M.c4 u v→m3 (fun a b=>(a,b)∈d9) u v:=by
 let ⟨d9,μ,proof⟩:=a4d M finite k
 refine⟨d9,μ,?_⟩
 intro u v ι ν θ y
 let d:=a5 (u++v)
 let ζ:∀x∈u,x∈d:=fun x h=>by simp [d,h]
 let ε:∀x∈v,x∈d:=fun x h=>by simp [d,h]
 have yP (w:W) (sur:∀x∈w,x∈d):kD k (w.map d.idxOf):=by
   intro z κ;obtain⟨x,m,rfl⟩:=U2.mp κ
   exact A14 (X6 (sur x m)) θ
 let k6:=proof (u.map d.idxOf) (v.map d.idxOf) (by simpa using ι) (by simpa using ν)
   (yP u ζ) (yP v ε) (fun f=>(b70 M _ _ _).trans ((y _).trans (b70 M _ _ _).s))
 let sub (i:ℕ):=[F2.decode d i]
 let o:=D5.eg sub (by simp [sub]) k6
 have dP (w:W):w.flatMap sub=w.map (F2.decode d):=by
   induction w with
   | nil=>rfl
   | cons x w η=>simp [sub] at*;exact η
 simpa [dP,F2.fN ζ,F2.fN ε] using o
lemma a05 {S:Type} (M:q3 S) (finite:u4 S) (k) (i0:∀u v,u≠[]→v≠[]→M.c4 u v→m3 (fun a b=>M.c4 a b∧jT a b≤k) u v):∃d9,ue M d9:=by
 let ⟨d9,ν,all⟩:=b4w M finite k
 refine⟨d9,ν,?_⟩
 intro u v μ ξ η
 let k3:=i0 u v μ ξ η
 induction k3 with
 | refl=>exact .refl _
 | @aF v w prev step ih=>
   obtain⟨a,b,l,t,h,o,an,θ,ε,rfl,rfl⟩:=step
   let rule':M.c4 a b∧jT a b≤k:=by
     rcases o with ι|ζ
     · exact ι
     · exact⟨fun f=>(ζ.1 f).symm,(b0b b a).symm▸ζ.2⟩
   let y:l++a.flatMap h++t≠[]:=by
     intro e
     let dP:a.flatMap h=[]:=by simpa using (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).1).2
     let ⟨x,κ⟩:=List.exists_mem_of_ne_nil _ an
     exact ε x ((List.flatMap_eq_nil_iff.mp dP) x κ)
   exact (ih y (M.xf (fun a b (r:M.c4 a b∧jT a b≤k)=>r.1) prev)).trans (D5.cr l t (D5.eg h ε (all a b an θ rule'.2 rule'.1)))
end
section
namespace D5
open A8 A0 A2 E3
open A6.e6
open A5 (l3)
open D3 (w5 l2)
lemma mI {r a b} {w t:d1} (b9:g7 r w) (d:l3 r w a b) (m:t∈l7 a w):t.tail.head?=some b:=by
 rw [nE b9 d] at m
 obtain⟨u0,mem,rfl⟩:=U2.mp m
 exact jV mem
lemma cO {r a b:ℕ} {w:d1} (b9:g7 r w) (h:l3 r w a b) (d:d1) (k:a∈d) (v:b∈d):l3 r (a0 d w) a b:=by
 apply (a6q a b ?_).trans ((w5 d w a k).trans ((aK b9 h).1))
 intro t m
 rw [mY d k] at m
 let ⟨s,o,u⟩:=U2.mp m
 rw [←u]
 let one:=jV o
 let two:=mI b9 h o
 cases s with
 | nil=>simp at one
 | cons x s=>
   obtain rfl:x=a:=W7 one
   cases s with
   | nil=>simp at two
   | cons y s=>
     obtain rfl:y=b:=W7 two
     simp [a0,k,v]
lemma sR {r a b:ℕ} {w:d1} (b9:g7 r w) (k:w.count a=r) (d:∀z,l3 r (a0 [a,b,z] w) a b):l3 r w a b:=by
 apply (a6q a b ?_).trans k
 intro t m
 have first:=jV m
 have h (z:ℕ):(a0 [a,b,z] t).tail.head?=some b:=by
   apply mI (l2 _ b9) (d z)
   rw [mY _ (by simp:a∈[a,b,z])]
   exact U2.mpr ⟨t,m,rfl⟩
 cases t with
 | nil=>simp at first
 | cons x t=>
   have eq:=W7 first
   subst x
   cases t with
   | nil=>simpa [a0] using h a
   | cons z s=>simpa [a0] using h z
end D5
end
section
open A2 A6.e6
lemma b2q {u v:W} (p:u.Perm v) (n):(g9 n u).Perm (g9 n v):=by
 induction p generalizing n with
 | nil=>exact .nil
 | cons a _ d=>exact .cons _ (d _)
 | trans _ _ d k=>exact (d n).trans (k n)
 | swap a b t=>
   by_cases eq:a=b
   · subst b;exact .refl _
   let h:c8 n [b] a=n a:=by simp [c8,V2 eq]
   let m:c8 n [a] b=n b:=by simp [c8,eq]
   let tail:c8 (c8 n [a]) [b]=c8 (c8 n [b]) [a]:=by
     funext z;simp [c8];omega
   simp [g9,h,m,tail]
   exact .swap _ _ _
lemma a30 {α:Type} [A40 α] (x y) (w:J α) (v:w.Nodup) (k:[x,y].Sublist w):w.idxOf x < w.idxOf y:=by grind
lemma fR {w x y} (h:ae w [x,y]) (g:ae w [y,x]):False:=
 Nat.lt_asymm (a30 _ _ _ (hZ _ _) h) (a30 _ _ _ (hZ _ _) g)
lemma c25 {a b z} (h:a≠b) (d:z=a∨z=b) (b5:r0):(b5.flatMap (pair a b)).count z=b5.length:=by induction b5<;>grind [pair]
lemma zX {a b z} (h:a≠b) (d:z=a∨z=b) (b5:r0):(f6 a b b5).count z=14+b5.length:=by
 let k:=c25 h d b5
 rcases d with rfl|rfl<;>
   simp [f6,W9,h,V2 h,k]<;>omega
def a2o {a b : ℕ} (d : a≠b) (b5 : r0) : y4 (14+b5.length) where
  aE := f6 a b b5
  p := [a]
  q := [b]
  w7 := [a,b]
  dp := by simp
  dq := by simp
  bB := by simpa using d
  vg := by intro z h; exact zX d (.inl (Y6.mp h)) b5
  uV := by intro z h; exact zX d (.inr (Y6.mp h)) b5
lemma sU {a b : ℕ} (k : a≠b) (b5 : r0) (c5 : Z) (d : J q4)
    (h : (a,14+b5.length) ∉ d ∨ (b,14+b5.length) ∉ d) :
    ae (d5 a b b5 c5) d ↔ ae (d5 a b b5 (!c5)) d := by
  let m := a2o k b5
  let dP : ae (aG m) d ↔ ae (kB m) d :=
    oQ m d (by simpa [m,a2o] using h)
  cases c5
  · exact dP
  · exact dP.symm
lemma b6e {u:W} (a:ℕ):a0 [a,a] u=List.replicate (u.count a) a:=by
 induction u with
 | nil=>rfl
 | cons b t d=>
   by_cases e:a=b
   · subst b;simpa [a0,T5,W9] using Φ (List.cons a) d
   · simpa [a0,T5,e,V2 e,beq_iff_eq] using d
def eE (u v:W) (x y:ℕ):=a0 [x,y] u≠a0 [x,y] v
lemma a2i {r ε κ u v} (b9 : A1.g7 r u)
    (b3 : (i5 r ε κ).c4 u v) (x y : q4)
    (m : a5p (e9 u) (e9 v) x y) :
    x.1 ≠ y.1 ∧ eE u v x.1 y.1 ∧ x.2 = r-2 ∧ y.2 = r-2 := by
  let ζ := [x.1,y.1]
  let o := fJ ζ u [x,y] (by simp [ζ]) m.1
  let z := fJ ζ v [y,x] (by simp [ζ]) m.2
  let w : a0 ζ u ≠ a0 ζ v := by
    intro eq; exact fR (eq ▸ o) z
  let a5 : x.1≠y.1 := by
    intro eq
    let e : a0 [x.1,y.1] u = a0 [x.1,y.1] v := by
      rw [← eq,b6e,b6e,D7.aD b9 b3]
    exact w e
  let ⟨a,b,b5,c5,a9,μ,_,U,V⟩ := D7.o0 b9 b3 a5 w
  let η : a≠b := by rcases a9 with ⟨h,j⟩|⟨h,j⟩ <;> rw [h,j] <;> first | exact a5 | exact V2 a5
  rw [U] at o; rw [V] at z
  let k : (a,14+b5.length) ∈ [x,y] ∧ (b,14+b5.length) ∈ [x,y] := by
    constructor <;> apply T6 <;> intro d
    · exact fR ((sU η b5 c5 _ (.inl d)).mp o) z
    · exact fR ((sU η b5 c5 _ (.inr d)).mp o) z
  let ⟨ι,θ⟩ := k
  simp [or_false] at ι θ
  refine ⟨a5,w,?_⟩
  rcases ι with e|e <;> rcases θ with f|f
  · exact False.elim (η (Φ Prod.fst (e.trans f.symm)))
  · rw [← e,← f]; simp; omega
  · rw [← f,← e]; simp; omega
  · exact False.elim (η (Φ Prod.fst (e.trans f.symm)))
def b9t (u v:W) (r:ℕ) (x y:q4):=eE u v x.1 y.1∧x.2=r-2∧y.2=r-2
lemma ye {r d o u v} (b9 : A1.g7 r u)
    (b3 : (i5 r d o).c4 u v)
    (cG : ∀ a b c, eE u v a b → eE u v a c → b = c) :
    uY (b9t u v r) (e9 u) (e9 v) := by
  refine b0j (b9t u v r) ?_ ?_ (e9 u) (e9 v) (hZ _ _) (b2q (A08.mpr (D7.aD b9 b3)) _) ?_
  · intro x y h
    refine ⟨?_,h.2.2,h.2.1⟩
    unfold eE at *
    simpa [eE,v7 x.1 y.1] using h.1
  · intro x y z h k
    exact A32 (cG _ _ _ h.1 k.1) (h.2.2.trans k.2.2.s)
  · intro x y i; exact (a2i b9 b3 x y i).2
end
section
open A8 A1 J2
open A2 C5 A6.e6
def iC (x y:ℕ) (b:Z):=if b then y else x
def t9 (x y:ℕ) (b5:r0):=(r2 b5).map (iC x y)
lemma rZ {x} {h w:W} (a3f:(x::h).Sublist w):∃L K:W,w=L++x::K∧h.Sublist K:=by grind [List.cons_sublist_iff,a3f,List.append_of_mem,Y0]
lemma b3e {α β:Type} {d:J α} {f g:α→J β} (eq:∀a∈d,f a=g a):d.flatMap f=d.flatMap g:=
 Φ List.flatten (X3 eq)
def a0k (x y:ℕ) (d:J (W×Z)):W:=d.flatMap (fun e=>e.1++[iC x y e.2])
lemma b4m (x y) (bits:J Z) (w) (a3f:(bits.map (iC x y)).Sublist w):∃h K,h.map Prod.snd=bits∧w=a0k x y h++K:=by
 induction bits generalizing w with
 | nil=>exact⟨[],w,rfl,rfl⟩
 | cons b o m=>
   obtain⟨l,d,rfl,sub⟩:=rZ a3f
   obtain⟨h,k,o8,rfl⟩:=m d sub
   exact⟨(l,b)::h,k,by simp [o8],by simp [a0k]⟩
def fo (l:W) (x y:ℕ) (m z:W) (c:Z):=
 l++D0.j6 x y++m++A6.e6.pair x y c++z
lemma pv {r d} {x y:ℕ} (ε:x≠y) (b5:r0) (ζ:b5.length+16=r) (d3:d b5) (l m z:W) (b1:(t9 x y b5).Sublist m) (m6:[x,y].Sublist z) (b9:g7 r (fo l x y m z false)):∃(f:d7 ℕ) (k:W),f.b5=b5∧f.p=[x]∧f.q=[y]∧f.c4 r d c9∧∀c,fo l x y m z c=d2 f l k c:=by
 let ⟨u,y2,o8,o⟩:=b4m x y (r2 b5) m b1
 let ⟨p,s,w,sub⟩:=rZ m6
 let ⟨q,k,last,_⟩:=rZ sub
 let f:d7 ℕ:=⟨x,[],[],y,b5,u,y2,p,q⟩
 let v:f.fD=a0k x y u:=by
   unfold d7.fD a0k
   apply b3e
   intro e _
   cases b:e.2<;>simp [f,d7.p,d7.q,iC]
 have h (c:Z):fo l x y m z c=d2 f l k c:=by
   cases c<;>simp [fo,d2,d7.r8,v,o,w,last,f,d7.j6,d7.p,d7.q,d7.pair,D0.j6,A6.e6.pair]
 refine⟨f,k,rfl,rfl,rfl,?_,h⟩
 apply f.dG (by change r=16+b5.length;omega) d3 o8
     (by simp [f,d7.p]) (by simp [f,d7.q])
     (by simp [f,d7.p,d7.q,ε]) (by simp [c9]) false l k
 change g7 r (d2 f l k false)
 rw [←h];exact b9
lemma b74 {r d x y} (h:x≠y) (b5:r0) (o:b5.length+16=r) (d3:d b5) (l m z) (b1:(t9 x y b5).Sublist m) (m6:[x,y].Sublist z) (b9:g7 r (fo l x y m z false)):∃(f:d7 ℕ) (k:W),f.p=[x]∧f.q=[y]∧f.c4 r d c9∧∀c,fo l x y m z c=d2 f l k c:=by
 let ⟨f,k,_,y2⟩:=pv h b5 o d3 l m z b1 m6 b9
 exact⟨f,k,y2⟩
def kL (bits:ℕ→Z) (i:ℕ) (c:Z) (j:ℕ):=if j=i then c else bits j
lemma b7z (t b1 tail bits x):(f1 t b1 tail bits).count x=(f1 t b1 tail (b6 false)).count x:=by
 have one (i:ℕ):(c3 bits i).count x=(c3 (b6 false) i).count x:=by
   cases b:bits i<;>simp [c3,b6,b,T5,X5]
 have d (a:J ℕ):(a.flatMap (c3 bits)).count x=
     (a.flatMap (c3 (b6 false))).count x:=by
   induction a with
   | nil=>rfl
   | cons z k h=>simp [h,one]
 simp [f1,d]
lemma ui {r t b1 tail} (d:g7 r (f1 t b1 tail (b6 false))) (bits):g7 r (f1 t b1 tail bits):=fun x=>b7z t b1 tail bits x▸d x
lemma nD {t:ℕ} (m z:W) {s b:ℕ→Z} (uE:∀i < t,s i=b i):f1 t m z s=f1 t m z b:=by
 let eq:(List.range t).flatMap (c3 s)=(List.range t).flatMap (c3 b):=by
   apply b3e;intro i d;simp [c3,uE i (V9.mp d)]
 simp [f1,eq]
def c4s (t:ℕ) (x y:ℕ):=∃i < t,x=a2 i∧y=a7 i
structure lA (r : ℕ) (allow : r0 → Prop) (t : ℕ) (m z : W) where
  b5 : ℕ → r0
  length : ∀ i < t, (b5 i).length+16 = r
  d3 : ∀ i < t, allow (b5 i)
  b20 : ∀ i < t, (t9 (a2 i) (a7 i) (b5 i)).Sublist m
  m6 : ∀ i < t, [a2 i,a7 i].Sublist z
  lh : g7 r (f1 t m z (b6 false))
lemma a3o {r o t m z} (p : lA r o t m z) (bits : ℕ → Bool) {i} (ζ : i < t) :
    ∃ (f : d7 ℕ) (l k : W), f.b5 = p.b5 i ∧ f.p=[a2 i] ∧ f.q=[a7 i] ∧ f.c4 r o c9 ∧
      ∀ c, f1 t m z (kL bits i c) = d2 f l k c := by
  let x := List.range i
  let y := (List.range (t-(i+1))).map (fun v => i+1+v)
  let κ : List.range t = (x ++ [i]) ++ y := by
    conv => lhs; arg 1; rw [show t = (i+1)+(t-(i+1)) by omega]
    rw [List.range_add,List.range_succ]
  let w : i ∉ x := by simp [x]
  let u : i ∉ y := by
    intro h; obtain ⟨v,_,eq⟩ := U2.mp h; omega
  let L := x.flatMap g8
  let M := y.flatMap g8 ++ m ++ x.flatMap (c3 bits)
  let Z := y.flatMap (c3 bits) ++ z
  have ε (s : J ℕ) (a8f : i ∉ s) (c : Bool) :
      s.flatMap (c3 (kL bits i c)) = s.flatMap (c3 bits) := by
    apply b3e; intro j θ
    let d : j ≠ i := fun e => a8f (e ▸ θ)
    simp [c3,kL,d]
  have e (c : Bool) : f1 t m z (kL bits i c) = fo L (a2 i) (a7 i) M Z c := by
    simp [f1,κ,      ε x w,ε y u]
    cases c <;> simp [fo,g8,D0.j6,L,M,Z,c3,kL,pair]
  let fD := (p.b20 i ζ).trans ((Y0 (y.flatMap g8) m).trans
    (Z6 _ (x.flatMap (c3 bits))))
  let fin : [a2 i,a7 i].Sublist Z := (p.m6 i ζ).trans (Y0 _ z)
  let ι := ui p.lh (kL bits i false)
  let ⟨f,k,b5,μ,η,b3,z6⟩ := pv (by simp [a2,a7]) (p.b5 i) (p.length i ζ)
    (p.d3 i ζ) L M Z fD fin (e false ▸ ι)
  exact ⟨f,L,k,b5,μ,η,b3,fun c => (e c).trans (z6 c)⟩
lemma c01 {r d t m z} (p : lA r d t m z) (bits : ℕ → Z) {i} (h : i < t) :
    ∃ (f : d7 ℕ) (l k : W), f.p=[a2 i] ∧ f.q=[a7 i] ∧ f.c4 r d c9 ∧
      ∀ c, f1 t m z (kL bits i c) = d2 f l k c := by
  let ⟨f,l,k,_,y2⟩ := a3o p bits h
  exact ⟨f,l,k,y2⟩
lemma b7i {r d t m z} (p : lA r d t m z) (bits) {i} (h : i < t)
    (a1) : a4 r d a1 (f1 t m z bits) (e5 ⟨a2 i,a7 i,p.b5 i⟩) := by
  let ⟨f,l,k,b5,v,u,b3,z6⟩ := a3o p bits h
  let eq := (nD m z
    (fun j _ => show bits j = kL bits i (bits i) j by by_cases e : j = i <;> simp [kL,e])).trans (z6 _)
  let o := ui p.lh bits
  rw [eq] at o ⊢
  refine ⟨by simp [a2,a7],p.length i h,p.d3 i h,bits i,?_⟩
  let c := f.kZ b3 (bits i) l k o (a2 i) (a7 i) (v ▸ U3) (u ▸ U3)
  rw [oA,b5] at c
  simpa [a0,d2] using c
lemma jC {r d t m z} (p : lA r d t m z) (bits) :
    Chain r d (c4s t) (f1 t m z (b6 false)) (f1 t m z bits) := by
  let i1 (n j : ℕ) := if j < n then bits j else false
  have step (i : ℕ) (ix : i < t) : Chain r d (c4s t) (f1 t m z (i1 i))
      (f1 t m z (i1 (i+1))) := by
    let ⟨f,l,k,ε,w,b3,z6⟩ := c01 p (i1 i) ix
    let u : f1 t m z (i1 i) = d2 f l k false := by
      rw [← z6]; apply nD; intro j _; by_cases n7 : j = i <;> simp [kL,i1,n7]
    let h : f1 t m z (i1 (i+1)) = d2 f l k (bits i) := by
      rw [← z6]; apply nD; intro j _
      by_cases n7 : j = i
      · simp [kL,i1,n7]
      · let iff : j < i+1 ↔ j < i := by omega
        simp [kL,i1,n7,iff]
    cases b : bits i
    · rw [b] at h; rw [u,h]; exact .refl _
    · rw [b] at h
      exact .aF (.refl _) ⟨a2 i,a7 i,f,false,l,k,⟨i,ix,rfl,rfl⟩,ε,w,b3,u,h⟩
  have o (n : ℕ) (hn : n ≤ t) : Chain r d (c4s t) (f1 t m z (b6 false)) (f1 t m z (i1 n)) := by
    induction n with
    | zero =>
      let v : f1 t m z (b6 false) = f1 t m z (i1 0) := nD m z (by simp [i1,b6])
      rw [v]; exact .refl _
    | succ n x => exact (x (by omega)).trans (step n (by omega))
  let jq : f1 t m z (i1 t) = f1 t m z bits := nD m z (fun i y => by simp [i1,y])
  exact jq ▸ o t (Nat.le_refl t)
end
section
namespace Q4
open A8 A2
open K9 A6.e6
lemma mV {r d m t b1 tail c5 i} (v : i < t) (o : c5 i = true)
    (b9 : A0.g7 r (f1 t b1 tail (b6 false)))
    (h : a0 [a2 i,a7 i] tail = [a2 i,a7 i])
    (k : (i5 r d m).c4 (f1 t b1 tail (b6 false))
      (f1 t b1 tail c5)) :
    ¬ v1 r d m (f1 t b1 tail c5) (a2 i) (a7 i) := by
  let u : A0.g7 r (f1 t b1 tail c5) :=
    fun a => (D7.aD b9 k a) ▸ b9 a
  let reverse : (i5 r d m).c4 (f1 t b1 tail c5)
    (f1 t b1 tail (b6 false)) := fun f => (k f).symm
  exact a09 u (((n3 ..).mp ((n3 ..).mp reverse).2).1)
    (b9d v b1 tail c5 o h)
lemma tO {r d y} (η : 0 < r)
    (h : ∀ k : ℕ, ∃ (t : ℕ) (b1 tail : W), k < 2*t ∧
      (∀ x ∈ b1 ++ tail, x < 2*t) ∧
      (∀ i < t, a0 [a2 i,a7 i] tail = [a2 i,a7 i]) ∧
      Nonempty (J2.rN r d y (fun b => f1 t b1 tail (b6 b))) ∧
      (∀ (c5 : ℕ → Z) (i : ℕ), i+1 < t → c5 i = true → c5 (i+1) = false →
        v1 r d y (f1 t b1 tail c5) (a2 i) (a7 i)) ∧
      (∀ (c5 : ℕ → Z), 0 < t → c5 (t-1) = true → c5 0 = false →
        v1 r d y (f1 t b1 tail c5) (a2 (t-1)) (a7 (t-1))))
    (basis : J (W × W)) (sound : ∀ u v, (u,v) ∈ basis → (i5 r d y).c4 u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (i5 r d y).c4 U V ∧
      ¬ m3 (fun u v => (u,v) ∈ basis) U V := by
  apply P5.xD η _ basis sound
  intro k
  obtain ⟨t,m,z,big,k6,tailPair,⟨w4⟩,next,sg⟩ := h k
  let b9 : A0.g7 r (f1 t m z (b6 false)) := by
    intro a; by_cases mem : a ∈ f1 t m z (b6 false)
    · exact Nat.le_of_eq (w4.i0 false a mem)
    · simp [U7.mpr mem]
  refine ⟨t,m,z,big,k6,⟨w4⟩,(fun w ζ => lg k6 b9 tailPair ζ),?_⟩
  intro c5 b3
  constructor
  · intro i θ o
    let ε : i < t := by omega
    cases hb : c5 (i+1)
    · exact False.elim (mV ε o b9 (tailPair i ε) b3 (next c5 i θ o hb))
    · rfl
  · intro k1 o
    let ε : t-1 < t := by omega
    cases hb : c5 0
    · exact False.elim (mV ε o b9 (tailPair _ ε) b3 (sg c5 k1 o hb))
    · rfl
end Q4
end
section
namespace A3
open A2 B0 C0 J0
def kg (w:J ℕ) (k:J r0):J a3:=
 let i4:=uk w k
 i4.flatMap fun a=>i4.flatMap fun b=>i4.flatMap fun right=>i4.flatMap fun left=>
   i4.flatMap fun r5=>i4.flatMap fun h=>i4.map fun d=>⟨a,b,right,left,r5,h,d⟩
lemma a34 {w d} (e:a3) (all:∀v∈oD e,v∈uk w d):e∈kg w d:=by
 simp [kg,U2]
 exact⟨_,all e.a (by simp [oD]),_,all e.b (by simp [oD]),_,all e.right (by simp [oD]),
  _,all e.left (by simp [oD]),_,all e.r5 (by simp [oD]),_,all e.up (by simp [oD]),
  _,all e.p3 (by simp [oD]),rfl⟩
instance markD (a b c d:ℕ):DecidableRel (s7 a b c d):=by
 intro x y;unfold s7;infer_instance
def b92 (w v:J ℕ):Decidable (∀x:ℕ,x∈w↔x∈v):=
 decidable_of_iff ((∀x∈w,x∈v)∧∀x∈v,x∈w)
  ⟨fun ⟨f,g⟩ x=>⟨f x,g x⟩,fun h=>⟨fun x=>(h x).1,fun x=>(h x).2⟩⟩
def b8g {r} (ζ : 0 < r) (M : b2 n) (w : J ℕ) (ε : A1.g7 r w)
    (a b c d : ℕ) : Decidable (∃ e : a3, e.a.a2 = a ∧ e.a.a7 = b ∧ e.b.a2 = c ∧ e.b.a7 = d ∧
      (∀ x : ℕ, x∈w ↔ x∈a5 (e7 n) e) ∧ a4 r (d3 M) (s7 a b c d) w (e.g1 (e7 n))) :=
  let p (e : a3) := e.a.a2 = a ∧ e.a.a7 = b ∧ e.b.a2 = c ∧ e.b.a7 = d ∧
      (∀ x : ℕ, x∈w ↔ x∈a5 (e7 n) e) ∧ a4 r (d3 M) (s7 a b c d) w (e.g1 (e7 n))
  letI : DecidablePred p := fun e=>by
    letI := b92 w (a5 (e7 n) e)
    letI := b17 ζ (d3 M) (s7 a b c d) w _ (c3w n e)
    unfold p; infer_instance
  decidable_of_iff (∃ e∈kg w (k2 M),p e) ⟨fun ⟨e,_,h⟩=>⟨e,h⟩,by
    rintro ⟨e,y,v,θ,z,η,h⟩
    let ⟨k,u,o,eq,read,m⟩ := zh ε (k2 M) (fun _ h=>cL.mpr h) e h
    exact ⟨k,a34 k m,by rw [u,y],by rw [u,v],by rw [o,θ],by rw [o,z],
      by simpa [eq] using η,read⟩⟩
abbrev zB (r:ℕ):=F (m2 r).length×F 14×F 14×F 14×F 14
def r7 {r} (o : 0 < r) (M : b2 n) : aQ (j8 r (d3 M) (e7 n)) :=
  let p (xE : zB r) := let w := (m2 r).get xE.1
    let (a,b,c,d) := xE.2
    A1.g7 r w ∧ ∃ e : a3, e.a.a2 = a.val ∧ e.a.a7 = b.val ∧ e.b.a2 = c.val ∧ e.b.a7 = d.val ∧
      (∀ x : ℕ, x∈w ↔ x∈a5 (e7 n) e) ∧ a4 r (d3 M) (s7 a b c d) w (e.g1 (e7 n))
  letI : DecidablePred p := fun ⟨i,a,b,c,d⟩=>by
    let w:=(m2 r).get i
    letI := c2v r w
    by_cases k : A1.g7 r w
    · letI := b8g o M w k a b c d
      unfold p; dsimp only; infer_instance
    · exact .isFalse (fun h=>k h.1)
  let b6g : aQ (zB r) := dU (iw _) (dU (iw _) (dU (iw _) (dU (iw _) (iw _))))
  (mq b6g p).map (fun z=>⟨z.val.1,z.val.2.1,z.val.2.2.1,z.val.2.2.2.1,z.val.2.2.2.2,z.property.1,z.property.2⟩)
    (fun ⟨i,a,b,c,d,k,m⟩=>⟨⟨(i,a,b,c,d),k,m⟩,rfl⟩)
deriving instance DecidableEq for C3.j8
deriving instance DecidableEq for C0.j8
deriving instance DecidableEq for C1.j8
deriving instance DecidableEq for C6.j8
end A3
end
section
namespace D5
open A8 A0 A2 D0 A6.e6
open A5 (l3)
open D3 (w5 l2)
lemma bR (a b:ℕ) (w:d1):a0 [a,b] w=a0 [b,a] w:=by
 unfold a0;apply Y2;intro x _;simp [Or.comm]
def pd (r:ℕ) (d:r0→Prop) (a b:ℕ) (T:d1):=
 ∃b5 c5,b5.length+16=r∧d b5∧
  (T=d5 a b b5 c5∨T=d5 b a b5 c5)
lemma iI {r k a b w} (o:a≠b):dz w r k a b↔pd r k a b (a0 [a,b] w):=by
 constructor
 · rintro (⟨t,_,d,m,c5,h⟩|⟨t,_,d,m,c5,h⟩)
   · exact⟨t,c5,d,m,.inl h⟩
   · exact⟨t,c5,d,m,.inr ((bR a b w).trans h)⟩
 · rintro⟨t,c5,d,m,h|h⟩
   · exact .inl ⟨t,o,d,m,c5,h⟩
   · exact .inr ⟨t,o.s,d,m,c5,(bR b a w).trans h⟩
lemma bM {r d ε u v a b} (b9 : g7 r u)
    (b3 : (i5 r d ε).c4 u v) (o : a ≠ b)
    (k : a0 [a,b] u ≠ a0 [a,b] v) : dz u r d a b ∧ dz v r d a b := by
  let ⟨x,y,t,c5,yg,h,m,w,z⟩ := D7.o0 b9 b3 o k
  rw [iI o,iI o]
  rcases yg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨t,c5,h,m,.inl w⟩,⟨t,!c5,h,m,.inl z⟩⟩
  · exact ⟨⟨t,c5,h,m,.inr w⟩,⟨t,!c5,h,m,.inr z⟩⟩
lemma xe {r d k u v a b} (b9 : g7 r u)
    (b3 : (i5 r d k).c4 u v) (h : a ≠ b)
    (e : dz u r d a b) : dz v r d a b := by
  by_cases n7 : a0 [a,b] u = a0 [a,b] v
  · rw [iI h,← n7]; exact (iI h).mp e
  · exact (bM b9 b3 h n7).2
lemma a4a {r a b z t} (b9:g7 r (z::t)) (l:l3 r (z::t) a b):z≠b:=by
 intro eq;subst z
 let h:=A5.kj a (a+1) b (by omega) (b::t)
 rw [n2] at h
 let c:=(aK b9 l).2
 change A5.d8 a b (b::t)=r at l
 simp at h c;omega
lemma iX {r a b c t} (b9:g7 r (c::c::t)) (one:c=a∨c=b):¬l3 r (c::c::t) a b:=by
 intro l
 let d:=a4a b9 l
 rcases one with e|e
 · subst c
   let n:=mI b9 l (t:=a::a::t) (by simp [E3.l7])
   exact d (W7 n)
 · exact d e
lemma qC {r d a b T} (b9:g7 r T) (p:pd r d a b T):¬l3 r T a b∧¬l3 r T b a:=by
 obtain⟨t,c5,_,_,e|e⟩:=p<;>subst T
 · exact⟨iX b9 (.inl rfl),iX b9 (.inr rfl)⟩
 · exact⟨iX b9 (.inr rfl),iX b9 (.inl rfl)⟩
lemma a0a {r d m a b u v} (b9 : g7 r u) (k : a ≠ b) (l : l3 r u a b)
    (b3 : (i5 r d m).c4 u v) : a0 [a,b] u = a0 [a,b] v := by
  apply T6; intro h
  exact (qC (l2 _ b9) ((iI k).mp (bM b9 b3 k h).1)).1 (cO b9 l _ (by simp) (by simp))
lemma nP {r a} {u:d1} (k:0 < r) (b9:g7 r u):¬l3 r u a a:=by
 intro l
 let l7:=E3.nE b9 l
 let h:=E3.gV a u
 let pos:=(aK b9 l).1
 cases e:E3.l7 a u with
 | nil=>simp [e] at h;omega
 | cons z s=>
   rw [e] at l7
   let d:=Φ List.length (A04 l7).1
   simp at d
lemma a39 {r a b} {u:d1} (m:0 < r) (b9:g7 r u) (l:l3 r u a b):¬l3 r u b a:=by
 intro gN
 let l7:=E3.l7
 let eH:=E3.nE b9 l
 rw [(E3.nE b9 gN),W5] at eH
 let k:=E3.gV a u
 let pos:=(aK b9 l).1
 cases e:l7 a u with
 | nil=>change E3.l7 a u=[] at e;simp [e] at k;omega
 | cons z s=>
   change E3.l7 a u=z::s at e
   rw [e] at eH
   let h:=Φ List.length (A04 eH).1
   simp at h;omega
def eW (a b z:ℕ):=if z=a then b else if z=b then a else z
lemma c2m {a b z} (o:a≠b) (m:a≠z) (v:b≠z) (t:d1) (out:b∉t):(a0 [a,z] (t.flatMap (bP a b))).map (eW a b)=a0 [b,z] (t.flatMap (bP a b)):=by
 induction t with
 | nil=>rfl
 | cons c t d=>
   let u:c≠b:=fun e=>out (e▸U3)
   simp [f3,(d (fun h=>out (U6 _ h)))]
   by_cases w:c=a<;>by_cases k:c=z<;>
     simp_all [bP,a0,eW,V2]
lemma b3p {r k a b T} (d) (p:pd r k a b T):pd r k (d a) (d b) (T.map d):=by
 obtain⟨t,c5,m,o,h|h⟩:=p<;>subst T
 · exact⟨t,c5,m,o,.inl (jM ..)⟩
 · exact⟨t,c5,m,o,.inr (jM ..)⟩
lemma oR {r allow a b z u} (b9:g7 r u) (l:l3 r u a b) (m:a≠b) (h:a≠z) (k:b≠z):dz u r allow a z↔dz u r allow b z:=by
 rw [iI h,iI k]
 let d:=eW a b
 let swap:(a0 [a,z] u).map d=a0 [b,z] u:=by
   let v:=c2m m h k (j0 b u) (by simp)
   rwa [ii b9 l] at v
 let gN:(a0 [b,z] u).map d=a0 [a,z] u:=by
   rw [←swap,W5]
   let o:d ∘ d=id:=by
     funext c;by_cases x:c=a<;>by_cases w:c=b<;>simp_all [d,eW,V2]
   simp [o]
 constructor
 · intro p;have q:=b3p d p
   simpa [d,eW,m,V2 h,V2 k,←swap] using q
 · intro p;have q:=b3p d p
   simpa [d,eW,V2 m,V2 h,V2 k,←gN] using q
lemma lM {r a b z u} (b9:g7 r u) (l:l3 r u a b) (k:a≠b) (h:a≠z) (m:b≠z):(a0 [b,z] u).map (eW a b)=a0 [a,z] u:=by
 let d:=c2m k h m (j0 b u) (by simp)
 rw [ii b9 l] at d
 rw [←d,W5]
 let o:eW a b ∘ eW a b=id:=by
   funext c;by_cases w:c=a<;>by_cases v:c=b<;>simp_all [eW,V2]
 simp [o]
end D5
end
section
namespace L9
open K9 A2
open A1 C5 H3
open C9 J2 A6.e6
lemma a7i {r d t m z} (p : lA r d t m z) (bits) {i} (u : i < t) :
    w3 r d (f1 t m z bits) (a2 i) (a7 i) := by
  let ⟨f,l,k,o,h,v,z6⟩ := c01 p bits u
  let u1 : f1 t m z bits = f1 t m z (kL bits i (bits i)) :=
    nD m z (fun j _ => by by_cases n7 : j = i <;> simp [kL,n7])
  exact ⟨f,bits i,l,k,o,h,v,u1.trans (z6 _)⟩
lemma yC {r d eY u v} (w : g7 r u) (p : Chain r d eY u v) :
    A0.m5 (A1.y4 r d c9) u v := by
  induction p with
  | refl => exact .refl _
  | aF _ flip m =>
    obtain ⟨x,y,f,b,l,k,_,_,_,h,rfl,rfl⟩ := flip
    let o : g7 r (d2 f l k b) := fun a =>
      (A0.eN (d9 r d c9) m a) ▸ w a
    exact .aF m ⟨f,b,l,k,h,rfl,rfl,o⟩
def At (r:ℕ) (d:r0→Prop) (h:j3) (w:W) (i j:ℕ):=
 ∃e:a3,e.a.a2=a2 i∧e.a.a7=a7 i∧
  e.b.a2=a2 j∧e.b.a7=a7 j∧gF r d c9 w h e
lemma se (d : j3) (e : a3) : p2 (ag d e) = true := by
  have h (a b : h7) : p2 (j7 d a b) = true := rfl
  have a0n (a b : h7) : p2 (s6 d a b) = true := rfl
  cases rr : d.right e.a.b5 <;> cases ll : d.left e.a.b5 <;>
    cases dd : d.f4 e.a.b5 <;> cases uu : d.iH e.a.b5 <;>
      simp [ag,rr,ll,dd,uu,fe,dJ,p2,h,a0n]
lemma c0i (d : j3) (e : a3) : p2 (g5 d e) = true := by
  cases sg : n5 d e.a && d.f4 e.a.b5 <;> simp [g5,sg] <;> rfl
lemma c07 {r d κ t m z} (p : lA r d t m z) (bits : ℕ → Z)
    (m6 : ∀ i < t, a0 [a2 i,a7 i] z=[a2 i,a7 i])
    {i j : ℕ} (τ : i < t) (ξ : j < t) (ζ : bits i = true) (no : bits j = false)
    (ε : At r d κ (f1 t m z (b6 false)) i j) :
    v1 r d κ (f1 t m z bits) (a2 i) (a7 i) := by
  let ⟨e,θ,ι,ρ,υ,π,ν,y,next⟩ := ε
  let a1 := fF id (.r7 e)
  let w := f1 t m z bits
  let x9 := yC p.lh (jC p bits)
  have x (q : w1) (h : a4 r d c9 (f1 t m z (b6 false)) q) :
      a4 r d c9 w q := x9.y0 h (fun σ iL => (bj σ _).mp iL)
  have u (n : h7) (k : ℕ) (lt : k < t) (o : n.a2 = a2 k) (a : n.a7 = a7 k)
      (l4 : a4 r d c9 (f1 t m z (b6 false)) (e5 n))
      (cW : a1 n.a2 n.a7) : a4 r d a1 w (o5 n (bits k)) := by
    let ⟨μ,η,v,tr⟩ := x _ l4
    refine ⟨μ,η,v,.inl cW,?_⟩
    rw [o,a] at tr ⊢
    exact b72 lt m z bits (m6 k lt) n.b5 tr
  let a8 := u e.a i τ θ ι π (Or.inl ⟨rfl,rfl⟩)
  let cg := u e.b j ξ ρ υ ν (Or.inr ⟨rfl,rfl⟩)
  rw [ζ] at a8; rw [no] at cg
  exact ⟨e,false,.inl ⟨θ,ι⟩,a8,cg,mD (se ..) (x _ y),
    mD (c0i ..) (x _ next),True.intro⟩
structure nU (r : ℕ) (allow : r0 → Prop) (ts : j3) (t : ℕ) (m z : W) where
  iE : lA r allow t m z
  a5 : ∀ x ∈ m ++ z, x < 2*t
  m6 : ∀ i < t, a0 [a2 i,a7 i] z=[a2 i,a7 i]
  a0d : ∀ b i, i < t → ¬ lC r allow ts (f1 t m z (b6 b)) (a2 i) (a7 i)
  next : ∀ i, i+1 < t → At r allow ts (f1 t m z (b6 false)) i (i+1)
  sg : 0 < t → At r allow ts (f1 t m z (b6 false)) (t-1) 0
def w4 {r d o t m z} (u : 0 < r) (g : nU r d o t m z) :
    J2.rN r d o (fun b => f1 t m z (b6 b)) := by
  have b9 (b : Z) := ui g.iE.lh (b6 b)
  refine ⟨c4s t,jC g.iE (b6 true),?_,?_,?_,?_⟩
  · intro b a w
    let k6 := nW _ g.a5 a w
    let v : a/2 < t := by omega
    let ⟨_,x,y,_⟩ := eD (b9 b) (a7i g.iE (b6 b) v)
    let h : a = a2 (a/2) ∨ a = a7 (a/2) := by unfold a2 a7; omega
    rcases h with eq|eq <;> first | exact eq ▸ x | exact eq ▸ y
  · intro b; exact b4o u (b6 b) g.a5 (b9 b)
  · rintro b _ _ ⟨i,k,rfl,rfl⟩; exact a7i g.iE (b6 b) k
  · rintro b _ _ ⟨i,k,rfl,rfl⟩; exact g.a0d b i k
lemma tO {r d x} (y : 0 < r)
    (o : ∀ k : ℕ, ∃ (t : ℕ) (m z : W), k < 2*t ∧ Nonempty (nU r d x t m z))
    (basis : J (W × W)) (sound : ∀ u v, (u,v) ∈ basis → (i5 r d x).c4 u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (i5 r d x).c4 U V ∧
      ¬ A8.m3 (fun u v => (u,v) ∈ basis) U V := by
  apply Q4.tO y _ basis sound
  intro k; obtain ⟨t,m,z,big,⟨g⟩⟩ := o k
  exact ⟨t,m,z,big,g.a5,g.m6,⟨w4 y g⟩,
    fun c5 i h w no => c07 g.iE c5 g.m6 (by omega) h w no (g.next i h),
    fun c5 h w no => c07 g.iE c5 g.m6 (by omega) h w no (g.sg h)⟩
end L9
end
section
namespace D5
open A8 A0 A2 D0 A6.e6
open A5 (l3)
open D3 (l2)
lemma rR {A:Type} (M:q3 A) (d) {u v} (b3:M.c4 u v):M.c4 (a0 d u) (a0 d v):=by
 let f (x:ℕ):d1:=if x∈d then [x] else []
 have eq (w:d1):w.flatMap f=a0 d w:=by
   induction w with
   | nil=>rfl
   | cons c t h=>by_cases k:c∈d<;>simp [f,a0,k,h]
 intro val;rw [←eq,←eq,M.iO,M.iO];exact b3 _
lemma pR (k w:d1) (d:∀t∈w,t∈k):a0 k w=w:=
 Y9.mpr (fun t m=>by simpa using d t m)
lemma c1p {a b z:ℕ} {u v:d1} (μ:∀t∈u,t∈[a,b,z]) (ν:∀t∈v,t∈[a,b,z]) (count:∀t,u.count t=v.count t) (ζ:a0 [a,b] u=a0 [a,b] v) (θ:a0 [a,z] u=a0 [a,z] v) (κ:a0 [b,z] u=a0 [b,z] v):u=v:=by
 let g (c:ℕ):d1:=if c∈[a,b,z] then [c] else []
 have dec (w:d1) (sup:∀t∈w,t∈[a,b,z]):w.flatMap g=w:=by
   induction w with
   | nil=>rfl
   | cons c t π=>
     simpa only [U0,g,if_pos (sup c U3),List.singleton_append] using Φ (List.cons c) (π (fun d ξ=>sup d (U6 _ ξ)))
 rw [←dec u μ,←dec v ν]
 apply a3f g count
 intro i j k
 let ι:i∈[a,b,z]:=by
   apply T6;intro h;exact k (by simp only [g,if_neg h,W0,X8])
 let η:j∈[a,b,z]:=by
   apply T6;intro h;exact k (by simp only [g,if_neg h,W0,X8])
 let σ:i≠j:=fun e=>k (by rw [e])
 have o {c d:ℕ} (eq:a0 [c,d] u=a0 [c,d] v):a0 [d,c] u=a0 [d,c] v:=by
   rw [bR d c u,bR d c v,eq]
 have ε (x y:ℕ) (w:d1):v6 x y w=a0 [x,y] w:=by simp [v6,a0]
 rw [ε,ε]
 simp only [U4,V7,or_false] at ι η
 rcases ι with ψ|τ|υ<;>rcases η with ρ|φ|χ<;>subst i<;>subst j<;>
   first | contradiction | exact ζ | exact θ | exact κ | exact o ζ | exact o θ | exact o κ
lemma eM {r d a z} {v:d1} (h:g7 r v) (k:a≠z) (e:dz v r d a z):¬l3 r v a z∧¬l3 r v z a:=by
 let p:=qC (l2 [a,z] h) ((iI k).mp e)
 grind [cO]
lemma a14 {r allow ts a b z} {u v : d1} (θ : 0 < r) (y : g7 r u) (ζ : g7 r v)
    (b3 : (i5 r allow ts).c4 u v)
    (ν : ∀ t ∈ u, t ∈ [a,b,z]) (η : ∀ t ∈ v, t ∈ [a,b,z]) (left : l3 r u a b) : l3 r v a b := by
  classical
  apply T6; intro o
  let ε : u ≠ v := fun eq => o (eq ▸ left)
  let μ : a ≠ b := fun eq => nP θ y (eq ▸ left)
  let o2 := a0a y μ left b3
  let k : z ≠ a ∧ z ≠ b := by
    have aX (hz : z ∈ [a,b]) : False := by
      have rW (w : d1) (sw : ∀ t ∈ w, t ∈ [a,b,z]) : a0 [a,b] w = w := by
        apply pR; intro t ht
        let mem := sw t ht
        simp [or_false] at mem hz ⊢
        rcases mem with h|h|h
        · exact .inl h
        · exact .inr h
        · exact h ▸ hz
      exact ε ((rW u ν).symm.trans (o2.trans (rW v η)))
    exact ⟨fun e => aX (by simp [e]),fun e => aX (by simp [e])⟩
  let ι := k.1.symm
  let κ := k.2.symm
  let x := oR (allow := allow) y left μ ι κ
  let σ : dz u r allow a z := by
    by_cases eq : a0 [a,z] u = a0 [a,z] v
    · let kV : a0 [b,z] u ≠ a0 [b,z] v := fun s => ε (c1p ν η (D7.aD y b3) o2 eq s)
      exact x.mpr (bM y b3 κ kV).1
    · exact (bM y b3 ι eq).1
  let ρ := xe y b3 ι σ
  let χ := xe y b3 κ (x.mp σ)
  let φ := eM ζ ι ρ
  let τ := eM ζ κ χ
  let ξ : ¬ l3 r v b a := by
    intro l
    let h := cO ζ l [a,b] (by simp) (by simp)
    rw [← o2] at h
    exact a39 θ (l2 _ y) (cO y left _ (by simp) (by simp)) h
  let dT : A7.d0 r v := by
    intro i j d
    let ⟨ci,cj⟩ := aK ζ d
    let π := η i (U5.mp (ci ▸ θ))
    let ω := η j (U5.mp (cj ▸ θ))
    simp [or_false] at π ω
    rcases π with ψ|ψ|ψ <;> rcases ω with υ|υ|υ <;> subst i <;> subst j <;>
      first | exact nP θ ζ d | exact o d | exact ξ d |
        exact φ.1 d | exact φ.2 d | exact τ.1 d | exact τ.2 d
  let q8 : aH v r allow :=
    .inl ⟨⟨[a,b,z],by simp,η⟩,z,a,b,k.1,k.2,μ,
      ρ.elim Or.inr Or.inl,χ.elim Or.inr Or.inl⟩
  let m := pR [a,b,z] v η
  let eq := jd θ ζ (fun f => (b3 f).symm)
    [a,b,z] (by simp) (by simpa [m] using q8) (by simpa [m] using dT)
  exact ε (by simpa [m,pR [a,b,z] u ν] using eq.symm)
lemma iR {r d y} (ε : 0 < r) {u v : d1} (m : g7 r u)
    (b3 : (i5 r d y).c4 u v) (a b : ℕ) :
    l3 r u a b ↔ l3 r v a b := by
  let cT := D7.aD m b3
  let x : g7 r v := fun i => cT i ▸ m i
  have o {U V : d1} (cU : g7 r U) (cV : g7 r V)
      (ct : U.count a = V.count a) (idUV : (i5 r d y).c4 U V)
      (l : l3 r U a b) : l3 r V a b := by
    apply sR cV (ct.symm.trans (aK cU l).1)
    intro z
    let k := [a,b,z]
    have fI (w : d1) (t : ℕ) (h : t ∈ a0 k w) : t ∈ k := by simpa [U9] using (W2.mp h).2
    exact a14 ε (l2 _ cU) (l2 _ cV) (rR _ k idUV)
      (fI U) (fI V) (cO cU l k (by simp [k]) (by simp [k]))
  exact ⟨o m x (cT a) b3,o x m (cT a).symm (fun f => (b3 f).symm)⟩
lemma wB {r d ε} (w : 0 < r) (u v) (o : g7 r u)
    (b3 : (i5 r d ε).c4 u v) :
    ∃ A B : d1, ∃ h : ℕ → d1, (∀ z, h z ≠ []) ∧ A.flatMap h = u ∧ B.flatMap h = v ∧
      g7 r A ∧ g7 r B ∧ (i5 r d ε).c4 A B ∧
      A7.d0 r A ∧ A7.d0 r B := by
  let ζ : g7 r v := fun i => D7.aD o b3 i ▸ o i
  let ⟨A,B,h,n,e,f,y,η,x,_,m⟩ := sJ w u v o ζ b3
  refine ⟨A,B,h,n,e,f,y,η,x,?_⟩
  rcases m with done|⟨a,b,⟨l,k⟩|⟨l,k⟩⟩
  · exact done
  · exact (k ((iR w y x a b).mp l)).elim
  · exact (k ((iR w y x a b).mpr l)).elim
end D5
end
section
namespace M0
open K9 L9
open A2 H3 C9
open E4 J2 A6.e6
def xW (U:W):=∀o∈U,∀k,j2 k→∃S:W,
 S.length≤4∧∀x,f2 U o k x→x∈S
def c2j (r:ℕ) (d:r0→Prop) (h:j3) (U:W):=
 ∀n:h7,a4 r d c9 U (e5 n)→bK r d c9 U h n
lemma a8n {r d t m z} (p : lA r d t m z)
    (a5 : ∀ x ∈ m++z,x < 2*t) (bits a) (mem : a ∈ f1 t m z bits) :
    (f1 t m z bits).count a = r := by
  let k6 := nW _ a5 _ mem
  let ⟨_,k,o,_⟩ := eD (ui p.lh bits)
    (a7i p bits (show a/2 < t by omega))
  let h : a = a2 (a/2) ∨ a = a7 (a/2) := by unfold a2 a7; omega
  rcases h with eq|eq <;> first | exact eq ▸ k | exact eq ▸ o
lemma zf {r allow a1 t m z} (bits:ℕ→Z) (a5:∀x∈m++z,x < 2*t) (m6:∀i < t,a0 [a2 i,a7 i] z=[a2 i,a7 i]) (n:h7) (o:a4 r allow a1 (f1 t m z bits) (e5 n)):∃i < t,n.a2=a2 i∧n.a7=a7 i:=by
 let w:=f1 t m z bits
 let ⟨u,ε,b5,c5,k⟩:=o
 let mem:n.a2∈a0 [n.a2,n.a7] w:=by
   dsimp only [w];rw [k];simp [d5,f6]
 let ζ:=nW bits a5 n.a2 (W2.mp mem).1
 let i:=n.a2/2
 let y:i < t:=by dsimp [i];omega
 let own:n.a2=a2 i∨n.a2=a7 i:=by unfold a2 a7 i;omega
 let v:n.a7=a2 i∨n.a7=a7 i:=by
   apply T6;intro d
   let h:=D0.fP (r:=r) (allow:=allow) (uQ y m z bits) own
     ⟨fun e=>d (Or.inl e),fun e=>d (Or.inr e)⟩
   exact h (.inl ⟨n.b5,u,ε,b5,c5,k⟩)
 rcases own with one|one<;>rcases v with two|two
 · exact False.elim (u (one.trans two.symm))
 · exact⟨i,y,one,two⟩
 · rw [one,two,v7 (a2 i) (a7 i)] at k
   let last:=Φ List.getLast? k
   simp [f1,f3,m6 i y,d5,List.getLast?_append] at last
   unfold a2 a7 at last;omega
 · exact False.elim (u (one.trans two.symm))
lemma b6o {r h a1 t m z} (c dE:Z) (a5:∀x∈m++z,x < 2*t) (m6:∀i < t,a0 [a2 i,a7 i] z=[a2 i,a7 i]) (n:h7) (d:a4 r h a1 (f1 t m z (b6 c)) (o5 n dE)):dE=c:=by
 let ⟨i,v,o,a⟩:=zf (a1:=a1) (b6 c) a5 m6 n
   ⟨d.1,d.2.1,d.2.2.1,dE,d.2.2.2.2⟩
 have u:=d.2.2.2.2
 rw [o,a] at u
 have eq:=u.s.trans (b72 v m z (b6 c) (m6 i v) n.b5 ⟨dE,u⟩)
 have w:a2 i≠a7 i:=by simp [a2,a7]
 cases dE<;>cases c<;>simp_all [b6,d5,pair]
lemma b86 {r k a1 t m z} (p : lA r k t m z)
    (a5 : ∀ x ∈ m++z,x < 2*t) (size : xW (f1 t m z (b6 false)))
    (s : d4) (b)
    (μ : a4 r k a1 (f1 t m z (b6 b)) (s.g1 r)) : False := by
  let ⟨_,_,term⟩ := hO s μ
  let w := f1 t m z (b6 b)
  let zero := f1 t m z (b6 false)
  let o := f9 (if s.w2 then s.a8.a7 else s.a8.a2) s.q1
  change a4 r k a1 w (i7 r o s.g3 s.z8) at term
  let q := i7 r o s.g3 s.z8
  let ι : a4 r k c9 w q := mD (C3.a1e ..) term
  let x9 := yC p.lh (jC p (b6 b))
  let gN : A0.m5 (A1.y4 r k c9) w zero :=
    x9.symm (fun κ => κ.symm)
  let v := gN.y0 ι (fun κ h => (bj κ _).mp h)
  change a4 r k c9 zero (i7 r o s.g3 s.z8) at v
  cases d : s.z8 with
  | l9 a =>
    rw [d] at v
    obtain ⟨⟨_,j,e9⟩,under⟩ := v
    let mem := n0 _ _ (a,j) (e9.subset (by simp))
    let σ := a8n p a5 (b6 false) a mem
    change zero.count a < r at under
    change zero.count a = r at σ
    omega
  | x7 θ =>
    rw [d] at v
    let ⟨count,ζ,all,_⟩ := v
    change θ.length = 5 at count
    have u (a : ℕ) (h : a ∈ θ) :
        j2 s.g3 ∧ f2 zero o s.g3 a := by
      let υ := (E4.iv _).mp all
        (.z6 (.count a r) (.r1 o s.g3 a)) (by simp [h])
      exact υ.2
    let ε : ∃ a, a ∈ θ := by cases θ with
                                    | nil => simp at count
                                    | cons a χ => exact ⟨a,U3⟩
    let ⟨a,ν⟩ := ε
    let ⟨r1,j,ev⟩ := u a ν
    let y := n0 _ _ (o,s.g3) (ev.subset (by simp))
    let ⟨S,τ,fI⟩ := size o y s.g3 r1
    let φ : θ.Nodup := by
      apply (List.pairwise_cons.mp ((aN _).mp ζ)).2.imp_of_mem
      intro a b ν _ ζ n7
      subst b
      let ξ := (E4.iv _).mp all (.z6 (.count a r) (.r1 o s.g3 a))
        (U2.mpr ⟨a,ν,rfl⟩)
      let π : A5.gh a zero = r := (n2 ..).trans ξ.1
      exact ζ ⟨π,π,.refl _⟩
    let ψ := A8.kp φ (fun x ρ => fI _ (u _ ρ).2)
    omega
lemma a0d {r d w t m z} (p : lA r d t m z)
    (a5 : ∀ x ∈ m++z,x < 2*t) (m6 : ∀ i < t,a0 [a2 i,a7 i] z=[a2 i,a7 i])
    (k6 : xW (f1 t m z (b6 false))) (a3d : c2j r d w (f1 t m z (b6 false)))
    (c5 x y) : ¬ lC r d w (f1 t m z (b6 c5)) x y := by
  rintro ⟨c,_,_,read⟩
  cases c with
  | r1 s => exact b86 p a5 k6 s c5 read
  | v8 f =>
    let ⟨cW,ζ,ε,bf,_⟩ := read
    let o := dW (dst := c9) ε
    let k : a4 r d c9 (f1 t m z (b6 c5)) (e5 f.a8) :=
      ⟨cW.1,cW.2.1,cW.2.2.1,f.c5,cW.2.2.2.2⟩
    let x9 := (yC p.lh (jC p (b6 c5))).symm (fun u => u.symm)
    have gN (q : w1) (h : a4 r d c9 (f1 t m z (b6 c5)) q) :
        a4 r d c9 (f1 t m z (b6 false)) q :=
      x9.y0 h (fun u iL => (bj u _).mp iL)
    rw [(a3d f.a8 (gN _ k) f.aI f.b f.c (gN _ (dW (dst := c9) ζ)) (gN _ o))] at bf
    let ⟨ι,θ⟩ := aq (ui p.lh (b6 c5)) (h9 o)
    let gh : A5.gh (if f.g4 then f.c.a7 else f.c.a2)
        (f1 t m z (b6 c5)) = r := by
      rw [n2]
      cases b : f.g4 <;> simp <;> assumption
    exact bf ⟨gh,gh,.refl _⟩
  | r7 e =>
    let η := b6o c5 true a5 m6 e.a read.1
    let no := b6o c5 false a5 m6 e.b read.2.1
    cases c5 <;> contradiction
structure a7a (r : ℕ) (allow : r0 → Prop) (ts : j3) (t : ℕ) (m z : W) where
  iE : lA r allow t m z
  a5 : ∀ x ∈ m++z,x < 2*t
  m6 : ∀ i < t,a0 [a2 i,a7 i] z=[a2 i,a7 i]
  k6 : xW (f1 t m z (b6 false))
  a3d : c2j r allow ts (f1 t m z (b6 false))
  next : ∀ i, i+1 < t → At r allow ts (f1 t m z (b6 false)) i (i+1)
  sg : 0 < t → At r allow ts (f1 t m z (b6 false)) (t-1) 0
def a7a.zC {r h k t m z} (d : a7a r h k t m z) : nU r h k t m z :=
  ⟨d.iE,d.a5,d.m6,fun c5 i _ => a0d d.iE d.a5 d.m6 d.k6 d.a3d c5
    (a2 i) (a7 i),d.next,d.sg⟩
lemma tO {r h w} (x : 0 < r)
    (o : ∀ k : ℕ, ∃ (t : ℕ) (m z : W), k < 2*t ∧ Nonempty (a7a r h w t m z))
    (basis : J (W × W)) (sound : ∀ u v, (u,v) ∈ basis → (i5 r h w).c4 u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (i5 r h w).c4 U V ∧
      ¬ A8.m3 (fun u v => (u,v) ∈ basis) U V := by
  apply L9.tO x _ basis sound
  intro k; obtain ⟨t,m,z,g,⟨d⟩⟩ := o k
  exact ⟨t,m,z,g,⟨d.zC⟩⟩
end M0
end
section
namespace D5
open A0 A8 A2 A6.e6
open A5 (d8 l3 gI)
def jk (a b z:ℕ):d1:=if z=b then [a,b] else [z]
lemma zA {r a b} {w:d1} (v:0 < r) (b9:g7 r w) (l:l3 r w a b):(j0 a w).flatMap (jk a b)=w:=by
 let k:a≠b:=fun e=>nP v b9 (e▸l)
 have d (t:d1) (fresh:b∉t):(j0 a (t.flatMap (bP a b))).flatMap
     (jk a b)=t.flatMap (bP a b):=by
   induction t with
   | nil=>rfl
   | cons x t o=>
     let m:x≠b:=fun e=>fresh (e▸U3)
     let tail:=o (fun h=>fresh (U6 _ h))
     simp [j0] at tail ⊢
     rw [tail]
     by_cases u:x=a<;>simp [bP,jk,u,m,V2 k]
 let h:=d (j0 b w) (by simp)
 rwa [ii b9 l] at h
lemma a68 (g:ℕ→d1) (b c X Y:ℕ) (last:(g b).getLast?=some X) (first:(g c).head?=some Y) (w:d1):d8 b c w≤d8 X Y (w.flatMap g):=by
 induction w with
 | nil=>simp [d8]
 | cons j t o=>
   rw [U0,A5.r6]
   change gI b c (some j) t.head?+d8 b c t≤_
   by_cases h:j=b∧t.head?=some c
   · obtain⟨rfl,p⟩:=h
     have head:(t.flatMap g).head?=some Y:=by
       cases t with
       | nil=>simp at p
       | cons x s=>
         have m:x=c:=W7 p
         subst x
         cases e:g c with
         | nil=>simp [e] at first
         | cons k d=>simpa [e] using first
     simp [gI,p,last,head];omega
   · simp [gI,h];omega
lemma lR {r b c X Y} {w v:d1} (b9:g7 r v) (g:ℕ→d1) (eT:w.flatMap g=v) (r7:l3 r w b c) (last:(g b).getLast?=some X) (first:(g c).head?=some Y):l3 r v X Y:=by
 let d:=a68 g b c X Y last first w
 rw [eT,show d8 b c w=r from r7] at d
 let iH:=A5.ce X Y (Y+1) (by omega) v
 rw [n2] at iH
 have:=b9 X
 change d8 X Y v=r;omega
lemma a2f {r b c z} {w:d1} (o:0 < r) (b9:g7 r w) (kB:l3 r (j0 z w) b c) (split:¬l3 r w b c) (m:∃p,l3 r w p z∨l3 r w z p):l3 r w b z∧l3 r w z c:=by
 obtain⟨p,k|d⟩:=m
 · let eT:=ii b9 k
   have head:((bP p z) c).head?=some c:=by by_cases h:c=p<;>simp [bP,h]
   have v:b=p:=by
     apply T6;intro n
     exact split (lR b9 _ eT kB (by simp [bP,n]) head)
   subst p
   exact⟨k,lR b9 _ eT kB (by simp [bP]) head⟩
 · let eT:=zA o b9 d
   have last:((jk z p) b).getLast?=some b:=by by_cases h:b=p<;>simp [jk,h]
   have u:c=p:=by
     apply T6;intro n
     exact split (lR b9 _ eT kB last (by simp [jk,n]))
   subst p
   exact⟨lR b9 _ eT kB last (by simp [jk]),d⟩
lemma iu (k w:d1) {a b:ℕ} (u:a∈k) (v:b∈k):(a0 k w).idxOf a < (a0 k w).idxOf b↔w.idxOf a < w.idxOf b:=by
 induction w with
 | nil=>rfl
 | cons x w m=>
   by_cases o:x=a<;>by_cases h:x=b<;>by_cases d:x∈k<;>
     simp_all [a0,V2]
lemma ow {r a b} {w:d1} (ε:0 < r) (b9:g7 r w) (l:l3 r w a b):w.idxOf a < w.idxOf b:=by
 let k:=[a,b]
 let y:a≠b:=fun e=>nP ε b9 (e▸l)
 let ⟨η,_⟩:=aK b9 l
 let h:a∈k:=by simp [k]
 let v:a∈a0 k w:=W2.mpr ⟨U5.mp (η▸ε),by simpa using h⟩
 let d:=cO b9 l k h (by simp [k])
 let z:=D3.l2 k b9
 apply (iu k w h (by simp [k])).mp
 cases e:a0 k w with
 | nil=>simp [e] at v
 | cons x t=>
   let m:=by
     let mem:x∈a0 k w:=e▸U3
     simpa [U9] using (W2.mp mem).2
   let ζ:x≠b:=by
     intro eq;subst x
     rw [e] at d z
     let u:=A5.kj a (a+1) b (by omega) (b::t)
     rw [n2] at u
     have o:=(aK z d).2
     change d8 a b (b::t)=r at d
     simp at u o;omega
   have θ:x=a:=by simpa [k,ζ] using m
   subst x;simp [y]
end D5
end
section
open A2 D0 D5 D3
open A6.e6
open A5 (l3)
lemma zm {r d u a b} (k:W) (m:a∈k) (h:b∈k):dz (a0 k u) r d a b↔dz u r d a b:=by
 let x:=bI k [a,b] u (by simpa using And.intro m h)
 let y:=bI k [b,a] u (by simpa using And.intro h m)
 simp [dz,Rec,a4,x,y,be] at*
lemma b6d {r d ts u v a b} (b9 : A1.g7 r u)
    (b3 : (i5 r d ts).c4 u v)
    (ζ : Rec u r d a b) (o0 : eE u v a b)
    (ε : ∀ z, z≠a → z≠b → ¬ dz u r d a z ∧ ¬ dz u r d b z)
    (z j : ℕ) (ξ : z≠a) (π : z≠b) : ¬ ae u [(a,0),(z,j),(b,2)] := by
  intro κ
  let ⟨b5,μ,τ,ν,c5,xv⟩ := ζ
  let ρ : 0 < r := by omega
  let k := [a,b,z]
  let U := a0 k u
  let w := l2 k b9
  let sub : a0 [a,b] U = a0 [a,b] u := bI k [a,b] u (by simp [k])
  let cQ : Rec U r d a b := ⟨b5,μ,τ,ν,c5,sub.trans xv⟩
  let l4 : dz U r d a b := .inl cQ
  let θ := eM w μ l4
  let none := ε z ξ π
  let y : ¬dz U r d z a := by
    intro h
    exact none.1 ((zm k (by simp [k]) (by simp [k])).mp (h.elim Or.inr Or.inl))
  let x : ¬dz U r d z b := by
    intro h
    exact none.2 ((zm k (by simp [k]) (by simp [k])).mp (h.elim Or.inr Or.inl))
  let ι : ¬ l3 r U a z ∧ ¬ l3 r U z a := by
    constructor
    · intro h; exact x ((oR w h ξ.symm μ π).mp l4)
    · intro h; exact x ((oR w h ξ π μ).mpr l4)
  let η : ¬ l3 r U b z ∧ ¬ l3 r U z b := by
    let χ : dz U r d b a := l4.elim Or.inr Or.inl
    constructor
    · intro h; exact y ((oR w h π.symm μ.symm ξ).mp χ)
    · intro h; exact y ((oR w h π ξ μ.symm).mpr χ)
  have a5 (t) (m : t∈U) : t∈k := F2.q6 m
  let dT : A7.d0 r U := by
    intro i l o
    let ⟨ci,ω⟩ := aK w o
    let φ := a5 i (U5.mp (ci ▸ ρ))
    let υ := a5 l (U5.mp (ω ▸ ρ))
    simp [k,or_false] at φ υ
    rcases φ with h|h|h <;> rcases υ with e|e|e <;> subst i <;> subst l <;>
      first | exact nP ρ w o | exact θ.1 o | exact θ.2 o |
        exact ι.1 o | exact ι.2 o | exact η.1 o | exact η.2 o
  let σ := fJ k u _ (by simp [k]) κ
  let ψ : aH U r d := .inr ⟨⟨k,by simp [k],a5⟩,a,b,z,j,μ,ξ,π,cQ,σ⟩
  let eq := jd ρ b9 b3 k (by simp [k]) ψ dT
  let ext := Φ (a0 [a,b]) eq
  rw [bI k [a,b] u (by simp [k]),bI k [a,b] v (by simp [k])] at ext
  exact o0 ext
lemma c5j (k:W) {w:W} (x:ℕ) (t:W) (eq:a0 k w=x::t):∃l r,w=l++x::r∧a0 k l=[]∧a0 k r=t:=by
 induction w with
 | nil=>cases eq
 | cons a w m=>
   by_cases d:a∈k
   · have ⟨e,tail⟩:=A04 (show a::a0 k w=x::t by simpa [a0,d] using eq)
     exact⟨[],w,by simp [e],rfl,tail⟩
   · grind [a0]
lemma rW (k:W) (p:W) (x:ℕ) (t:W) (w:W) (eq:a0 k w=p++x::t):∃m z,w=m++x::z∧a0 k m=p∧a0 k z=t:=by
 induction p generalizing w with
 | nil=>exact c5j k x t eq
 | cons a p o=>
   let ⟨l,r,f,h,u⟩:=c5j k a (p++x::t) eq
   let d:a∈k:=F2.q6 (keep:=k) (w:=w) (a:=a) (by rw [eq];simp)
   let ⟨m,z,v,y,ε⟩:=o r u
   refine⟨l++a::m,z,?_,?_,ε⟩
   · simp [f,v]
   · rw [f3,h];simpa [a0,d] using Φ (List.cons a) y
lemma a94 (l p q t:W) (a z b):ae (l++a::(p++z::(q++b::t))) [(a,l.count a),(z,(l++a::p).count z),(b,(l++a::(p++z::q)).count b)]:=by
 let n₁:=c8 (fun _=>0) l
 let n₂:=c8 (c8 n₁ [a]) p
 let n₃:=c8 (c8 n₂ [z]) q
 let one:n₁ a=l.count a:=by simp [n₁,c8]
 let two:n₂ z=(l++a::p).count z:=by
   simp [n₁,n₂,c8,T5,beq_iff_eq];omega
 let d:n₃ b=(l++a::(p++z::q)).count b:=by
   simp [n₁,n₂,n₃,c8,T5,beq_iff_eq];omega
 unfold ae e9
 rw [←one,←two,←d]
 simp [w9,g9]
 let end':[(b,n₃ b)].Sublist ((b,n₃ b)::g9 (c8 n₃ [b]) t):=
   A19.mpr U3
 let k:=end'.trans (Y0 (g9 (c8 n₂ [z]) q) _)
 let m:=k.cons₂ (z,n₂ z)
 let h:=m.trans (Y0 (g9 (c8 n₁ [a]) p) _)
 exact (h.cons₂ (a,n₁ a)).trans (Y0 _ _)
lemma tB {w:W} {a b:ℕ} (u:a≠b) (h:∃t:W,a0 [a,b] w=D0.j6 a b++t) (none:∀z j,z≠a→z≠b→¬ae w [(a,0),(z,j),(b,2)]):D0.lG w a b:=by
 let ⟨t,eq⟩:=h
 let k:=[a,b]
 let ⟨l,r,first,x,y2⟩:=c5j k a ([a,b,a,b,b]++t) eq
 let ⟨m,z,last,b1,_⟩:=rW k [a,b,a,b] b t r y2
 let θ:l.count a=0:=by
   rw [←w5 k l a (by simp [k]),x];rfl
 let y:l.count b=0:=by
   rw [←w5 k l b (by simp [k]),x];rfl
 let two:m.count b=2:=by
   rw [←w5 k m b (by simp [k]),b1]
   simp [u,V2 u]
 let v:a0 k m=m:=by
   apply Y9.mpr
   intro d mem
   by_cases ζ:d=a
   · simp [k,ζ]
   by_cases η:d=b
   · simp [k,η]
   let ⟨p,q,ε⟩:=List.append_of_mem mem
   let o:=a94 l p q z a d b
   let pos:(l++a::(p++d::q)).count b=2:=by
     rw [←ε];simp [u,y,two]
   rw [θ,pos] at o
   apply False.elim (none d ((l++a::p).count d) ζ η ?_)
   simpa [first,last,ε,T7] using o
 refine⟨u,l,z,?_,U7.mp θ,U7.mp y⟩
 simp [first,last,(v.symm.trans b1),D0.j6]
lemma a6d {r h w u v a b} (b9 : A1.g7 r u)
    (b3 : (i5 r h w).c4 u v)
    (d : Rec u r h a b) (o0 : eE u v a b)
    (k : ∀ z, z≠a → z≠b → ¬ dz u r h a z ∧ ¬ dz u r h b z) :
    D0.lG u a b := by
  let m := b6d b9 b3 d o0 k
  let ⟨b5,o,_,_,c5,eq⟩ := d
  apply tB o _ m
  exact ⟨_,by simpa [d5,f6,D0.j6,T7] using eq⟩
end
section
namespace D5
open A8 A0
lemma tD {r d o} (ι : 0 < r) {u v}
    (b3 : (i5 r d o).c4 u v) :
    ∃ A B : d1, ∃ h : ℕ → d1,
      (∀ z, h z ≠ []) ∧ g7 r A ∧ g7 r B ∧
      A7.d0 r A ∧ A7.d0 r B ∧
      (i5 r d o).c4 A B ∧
      A.flatMap h = x8 (eX r u) u ∧ B.flatMap h = x8 (eX r u) v ∧
      m3 (xq r d o) u (ja r (eX r u) ++ A.flatMap h) ∧
      m3 (xq r d o) v (ja r (eX r u) ++ B.flatMap h) ∧
      (∀ k, m3 (fun p q => (i5 r d o).c4 p q ∧ jT p q ≤ k) A B →
        m3 (fun p q => (i5 r d o).c4 p q ∧
          jT p q ≤ max k (2*(r+2)+1)) u v) := by
  let ⟨left,right,θ,_,m,_⟩ := qo b3
  let ⟨A,B,h,w,ζ,η,μ,κ,y,x,ε⟩ := wB ι _ _ θ m
  refine ⟨A,B,h,w,μ,κ,x,ε,y,ζ,η,?_,?_,?_⟩
  · rw [ζ]; exact left
  · rw [η]; exact right
  · intro k x9
    apply b9f b3
    simpa [ζ,η] using eg h w x9
end D5
end
section
namespace L7
open H2 A2 A1
open A6.e6
lemma b32 {α:Type} (f:α→W) {d:J α} {x:α} (mem:x∈d):(f x).Sublist (d.flatMap f):=by
 obtain⟨l,k,rfl⟩:=List.append_of_mem mem
 simp only [V4,U0]
 exact (Z6 ..).trans (Y0 ..)
lemma qA (s:J ℕ) (f g:ℕ→W) (d:∀i∈s,(f i).Sublist (g i)):(s.flatMap f).Sublist (s.flatMap g):=by induction s<;>grind
lemma b27 {o:J B4.aP} {i:ℕ} (u:i∈o.flatMap B4.l8):(B4.a9 i++B4.a9 i).Sublist (B4.n1 o):=by
 let ⟨k,m,d⟩:=U1.mp u
 let v:=b32 B4.a9 d
 simp only [B4.n1,B4.t9,A01]
 apply List.Sublist.trans _ (b32 (fun b=>(B4.l8 b++B4.l8 b).flatMap B4.a9) m)
 try dsimp only
 rw [V4];exact v.append v
lemma a3d {h w i} (size:1 < w*h) (d:i < w*h) (k):(List.replicate k (B4.a9 i++B4.a9 i)).flatten.Sublist (aZ h w k):=by
 induction k with
 | zero=>exact .refl _
 | succ k m=>
   let split:aZ h w (k+1)=aZ h w k++B4.n1 (cG h w k):=by
     simp [aZ,List.range_succ]
   rw [split,List.replicate_succ',List.flatten_append];simp [List.flatten_cons,List.flatten_nil]
   exact m.append (b27 ((dF size k i).mpr d))
lemma c1n (d:J Z):(List.range d.length).map (fun k=>d[k]?.getD false)=d:=by
 apply A24 (by simp)
 intro j _ h;simp [Y8 h]
lemma c1g (x y b):(v5 b).map (iC x y)=pair x y b:=by cases b<;>rfl
lemma b20 {h w k : ℕ} (size : 1 < w*h) (b5 : ℕ → r0)
    (length : ∀ i < w*h, (b5 i).length = k) {i : ℕ} (m : i < w*h) :
    (t9 (a2 i) (a7 i) (b5 i)).Sublist (b1 h w k b5) := by
  let d := qA (List.range k)
      (fun j => pair (a2 i) (a7 i) ((b5 i)[j]?.getD false)) (oB (w*h) b5)
      (by intro j _; exact b32 (c3 (fun u => (b5 u)[j]?.getD false)) (V9.mpr m))
  let v6 : (b5 i).flatMap (pair (a2 i) (a7 i)) =
      (List.range k).flatMap (fun j => pair (a2 i) (a7 i) ((b5 i)[j]?.getD false)) := by
    conv => lhs; arg 2; rw [← c1n (b5 i)]
    rw [List.flatMap_map,length i m]
  rw [← v6] at d
  let ut : t9 (a2 i) (a7 i) (b5 i) =
      (List.replicate 5 (B4.a9 i ++ B4.a9 i)).flatten ++
        ((b5 i).flatMap (pair (a2 i) (a7 i)) ++ B4.a9 i) := by
    unfold t9 r2
    simp [A12, c1g]
    rfl
  rw [ut]
  simpa [b1,lE,T7] using (a3d size m 5).append (d.append (b32 B4.a9 ((iP h w i).mpr m)))
lemma a82 {i t a} (h:i < t) (d:a=a2 i∨a=a7 i):a < 2*t:=by
 unfold a2 a7 at d;omega
lemma a5 {h w} (size:1 < w*h) (k b5 a) (mem:a∈b1 h w k b5++tail (w*h)):a < 2*(w*h):=by
 have o (j:ℕ) (ix:j < w*h) (m:a∈B4.a9 j):=
   a82 ix (by simpa [B4.a9] using m:a=a2 j∨a=a7 j)
 have u (f:ℕ→Z) (j:ℕ) (ix:j < w*h) (m:a∈c3 f j):a < 2*(w*h):=by grind [c3,a82]
 simp only [b1,lE,tail,aZ,oB,X2,U1] at mem
 rcases mem with (⟨d,_,p⟩|(⟨_,_,j,y,m⟩|⟨j,θ,m⟩))|⟨j,η,m⟩
 · let ⟨j,ε,ζ⟩:=U1.mp p
   let ⟨v,x,z⟩:=U1.mp ε
   let af:j∈B4.l8 v:=by simpa using z
   exact o j ((dF size d j).mp (U1.mpr ⟨v,x,af⟩)) ζ
 · exact u _ j (V9.mp y) m
 · exact o j ((iP h w j).mp θ) m
 · exact u _ j (V9.mp η) m
def iE {h w k : ℕ} {d : r0 → Prop} (size : 1 < w*h) (b5 : ℕ → r0)
    (length : ∀ i < w*h, (b5 i).length = k) (d3 : ∀ i < w*h,d (b5 i))
    :
    lA (k+16) d (w*h) (b1 h w k b5) (tail (w*h)) where
  b5 := b5
  length := fun i m => by rw [length i m]
  d3 := d3
  b20 := fun _ m => b20 size b5 length m
  m6 := fun i m => (K9.mL (w*h) i m) ▸ Z0
  lh := H2.lh size b5 _
end L7
end
section
namespace D5
open A0 A8 A2 D0 A6.e6
open D3 (l2 bI)
open A5 (l3)
def aC (u v:d1) (a b:ℕ):=a0 [a,b] u≠a0 [a,b] v
lemma rv {u v a b}:aC u v a b↔aC u v b a:=by
 unfold aC;rw [bR a b u,bR a b v]
lemma c04 (d w:d1) {a b:ℕ} (h:a∈d) (k:b∈d):a0 [a,b] (a0 d w)=a0 [a,b] w:=
 bI _ _ _ (by simpa using And.intro h k)
lemma gc (d:d1) {u v a b} (h:a∈d) (k:b∈d):aC (a0 d u) (a0 d v) a b↔aC u v a b:=by
 simp [aC,c04 d _ h k]
lemma gl (d:d1) {r h w a b} (k:a≠b) (m:a∈d) (o:b∈d):dz (a0 d w) r h a b↔dz w r h a b:=by
 rw [iI k,iI k,c04 d _ m o]
lemma kN {r h θ u v a b c} (ι : 0 < r) (b9 : g7 r u)
    (b3 : (i5 r h θ).c4 u v)
    (d : d1) (k6 : d.length ≤ 4) (z : a∈d) (ζ : b∈d) (μ : c∈d)
    (y : a ≠ b) (ε : a ≠ c) (κ : b ≠ c) (o : aC u v a b) (η : dz u r h a c) :
    ∃ i j, l3 r (a0 d u) i j := by
  classical
  let k : aH (a0 d u) r h := .inl ⟨⟨d,k6,
    fun _ m => by simpa [U9] using (W2.mp m).2⟩,
    a,b,c,y,ε,κ,(gl d y z ζ).mpr ((bM b9 b3 y o).1),(gl d ε z μ).mpr η⟩
  apply T6; intro w
  let dT : A7.d0 r (a0 d u) := fun i j l => w ⟨i,j,l⟩
  exact ((gc d z ζ).mpr o) (Φ (a0 [a,b]) (jd ι b9 b3 d k6 k dT))
lemma nZ {r w i j} (d:0 < r) (b9:g7 r w) (l:l3 r w i j):i∈w∧j∈w:=by
 let ⟨x,y⟩:=aK b9 l
 exact⟨U5.mp (x▸d),U5.mp (y▸d)⟩
lemma oS {r d η u v a b c} (z : 0 < r) (b9 : g7 r u)
    (b3 : (i5 r d η).c4 u v)
    (x : a≠b) (ε : a≠c) (θ : b≠c) (h : aC u v a b) (ζ : dz u r d a c) :
    l3 r (a0 [a,b,c] u) b c ∨ l3 r (a0 [a,b,c] u) c b := by
  let k := [a,b,c]
  let y := l2 k b9
  let ⟨i,j,l⟩ := kN z b9 b3 k (by simp [k]) (by simp [k]) (by simp [k])
    (by simp [k]) x ε θ h ζ
  let m := nZ z y l
  let o : i ∈ k := by simpa [U9] using (W2.mp m.1).2
  let w : j ∈ k := by simpa [U9] using (W2.mp m.2).2
  let p := eM y x ((gl k x (by simp [k]) (by simp [k])).mpr
    (bM b9 b3 x h).1)
  let q := eM y ε ((gl k ε (by simp [k]) (by simp [k])).mpr ζ)
  simp [k,or_false] at o w
  rcases o with o|o|o <;> rcases w with w|w|w <;> subst i <;> subst j <;>
    first | exact (nP z y l).elim | exact (p.1 l).elim | exact (p.2 l).elim |
      exact (q.1 l).elim | exact (q.2 l).elim | exact .inl l | exact .inr l
lemma b7j {r u a b c} (b9:g7 r u) (dT:A7.d0 r u) (l:l3 r (a0 [a,b,c] u) b c):∃z,z∉[a,b,c]∧¬l3 r (a0 [a,b,c,z] u) b c:=by
 classical
 let count:u.count b=r:=by
   let x:=(aK (l2 _ b9) l).1
   rwa [D3.w5 _ _ _ (by simp)] at x
 let h:∃z,¬l3 r (a0 [a,b,c,z] u) b c:=by
   apply T6;intro none
   apply dT b c (sR b9 count ?_)
   intro z
   let d:l3 r (a0 [a,b,c,z] u) b c:=T6 (fun f=>none ⟨z,f⟩)
   let k:=cO (l2 _ b9) d [b,c,z] (by simp) (by simp)
   rwa [bI _ _ _ (by simp)] at k
 let ⟨z,f⟩:=h
 refine⟨z,?_,f⟩
 intro iL
 let eq:a0 [a,b,c,z] u=a0 [a,b,c] u:=by
   unfold a0;apply Y2;intro t _
   by_cases e:t=z
   · subst t;simp at iL;simp [iL]
   · simp [e]
 exact f (eq▸l)
lemma c0y {a b c z} (d:z∉[a,b,c]) (w:d1):j0 z (a0 [a,b,c,z] w)=a0 [a,b,c] w:=by
 simp [j0,a0,List.filter_filter]
 apply Y2;intro t _
 by_cases e:t=z
 · subst t;simp at d;simp [d]
 · simp [e]
lemma tE {r ι ts u v a b c} (x : 0 < r) (b9 : g7 r u)
    (b3 : (i5 r ι ts).c4 u v) (dT : A7.d0 r u)
    (ζ : a≠b) (ξ : a≠c) (bc : b≠c) (τ : aC u v a b) (ec : aC u v a c)
    (o8 : u.idxOf b < u.idxOf c) :
    ∃ z, a≠z ∧ b≠z ∧ c≠z ∧ aC u v a z ∧ u.idxOf b < u.idxOf z ∧ u.idxOf z < u.idxOf c := by
  let k := [a,b,c]
  let η := (bM b9 b3 ξ ec).1
  let u1 : l3 r (a0 k u) b c := by
    rcases oS x b9 b3 ζ ξ bc τ η with l|l
    · exact l
    · let rev := (iu k u (by simp [k] : c∈k) (by simp [k] : b∈k)).mp
        (ow x (l2 k b9) l)
      omega
  let ⟨z,w,σ⟩ := b7j b9 dT u1
  let d := [a,b,c,z]
  let U := a0 d u
  let V := a0 d v
  let h : z≠a ∧ z≠b ∧ z≠c := by simpa using w
  let ν : a∈d := by simp [d]
  let υ : b∈d := by simp [d]
  let φ : c∈d := by simp [d]
  let χ : z∈d := by simp [d]
  let m : g7 r U := l2 _ b9
  let π := rR _ d b3
  let ρ : g7 r V := fun t => D7.aD m π t ▸ m t
  let reverse : ¬ l3 r U c b := by
    intro l
    let ψ := cO m l k (by simp [k]) (by simp [k])
    let eq : a0 k U = a0 k u := bI _ _ _ (by simp [k,d])
    exact a39 x (l2 k b9) u1 (eq ▸ ψ)
  let y := eM m ζ ((gl d ζ ν υ).mpr (bM b9 b3 ζ τ).1)
  let ε := eM m ξ ((gl d ξ ν φ).mpr η)
  let ⟨i,j,l⟩ := kN x b9 b3 d (by simp [d]) ν υ φ ζ ξ bc τ η
  let a8 : ∃ p, l3 r U p z ∨ l3 r U z p := by
    let ⟨pi,pj⟩ := nZ x m l
    let μ : i∈d := by simpa [U9] using (W2.mp pi).2
    let κ : j∈d := by simpa [U9] using (W2.mp pj).2
    simp [d,or_false] at μ κ
    rcases μ with μ|μ|μ|μ <;> rcases κ with κ|κ|κ|κ <;> subst i <;> subst j <;>
      first | exact (nP x m l).elim | exact (y.1 l).elim | exact (y.2 l).elim |
        exact (ε.1 l).elim | exact (ε.2 l).elim | exact (σ l).elim | exact (reverse l).elim |
        exact ⟨_,.inl l⟩ | exact ⟨_,.inr l⟩
  let o : j0 z U = a0 k u := c0y w u
  let ⟨ω,zc⟩ := a2f x m (o ▸ u1) σ a8
  let ch : aC U V a z := by
    intro θ
    let e := Φ (List.map (eW b z)) ((bR z a U).trans (θ.trans (bR a z V)))
    rw [(lM m ω h.2.1.symm ζ.symm h.1),(lM ρ ((iR x m π b z).mp ω) h.2.1.symm ζ.symm h.1)] at e
    exact (gc d ν υ).mpr τ ((bR a b U).trans (e.trans (bR b a V)))
  exact ⟨z,h.1.symm,h.2.1.symm,h.2.2.symm,(gc d ν χ).mp ch,
    (iu d u υ χ).mp (ow x m ω),(iu d u χ φ).mp (ow x m zc)⟩
lemma rn {r k ρ u v a b c} (w : 0 < r) (b9 : g7 r u)
    (b3 : (i5 r k ρ).c4 u v) (dT : A7.d0 r u)
    (y : a≠b) (o : a≠c) (ε : aC u v a b) (x : aC u v a c) : b = c := by
  classical
  by_cases m : b = c
  · exact m
  have no (d : ℕ) : ∀ i j, u.idxOf j-u.idxOf i = d → a≠i → a≠j → i≠j →
      aC u v a i → aC u v a j → u.idxOf i < u.idxOf j → False := by
    induction d using Nat.strongRecOn with
    | ind d π =>
      intro i j length ι κ σ θ ξ o8
      let ⟨z,ν,μ,_,τ,h,η⟩ := tE w b9 b3 dT ι κ σ θ ξ o8
      exact π (u.idxOf z-u.idxOf i) (by omega) i z rfl ι ν μ θ τ h
  rcases oS w b9 b3 y o m ε (bM b9 b3 o x).1 with l|l
  · let ζ := (iu [a,b,c] u (by simp : b∈[a,b,c]) (by simp : c∈[a,b,c])).mp
      (ow w (l2 _ b9) l)
    exact (no _ b c rfl y o m ε x ζ).elim
  · let ζ := (iu [a,b,c] u (by simp : c∈[a,b,c]) (by simp : b∈[a,b,c])).mp
      (ow w (l2 _ b9) l)
    exact (no _ c b rfl o y (V2 m) x ε ζ).elim
end D5
end
section
open A2 A1 J5 D0 A6.e6
lemma b1b (x y) (b5:r0):f6 x y b5=j6 x y++t9 x y b5:=by
 let k2:(b5.flatMap v5).map (iC x y)=b5.flatMap (A6.e6.pair x y):=by
   induction b5 with
   | nil=>rfl
   | cons c h d=>cases c<;>simp [d,v5,iC,A6.e6.pair]
 simp [f6,j6,t9,r2,W9,k2,v5,iC]
lemma p1 {r ε} (n:h7) (aE w7:W) (b:Z) (b9:A1.g7 r (aE++A6.e6.pair n.a2 n.a7 b++w7)) (v:a4 r ε (fun _ _=>False) (aE++A6.e6.pair n.a2 n.a7 b++w7) (e5 n)) (a0d:lG (aE++A6.e6.pair n.a2 n.a7 b++w7) n.a2 n.a7) (χ:aE.count n.a2=r-2) (cy:aE.count n.a7=r-2):Nonempty (a59 r ε (aE++A6.e6.pair n.a2 n.a7 b++w7) (aE++A6.e6.pair n.a2 n.a7 (!b)++w7) n):=by
 let x:=n.a2
 let y:=n.a7
 let k:=[x,y]
 let ⟨τ,π,d3,b',ξ⟩:=v
 let η:x≠y:=τ
 have w (c:Z):a0 k (A6.e6.pair x y c)=A6.e6.pair x y c:=by
   cases c<;>simp [a0,A6.e6.pair,k]
 change a0 k (aE++A6.e6.pair x y b++w7)=d5 x y n.b5 b' at ξ
 rw [f3,f3,w,d5,T7] at ξ
 let length:(a0 k aE).length=(f6 x y n.b5).length:=by
   rw [jm _ _ η,dH]
   change aE.count n.a2+aE.count n.a7=2*(14+n.b5.length)
   omega
 let ⟨o,ζ⟩:=List.append_inj ξ length
 obtain⟨_,θ⟩:=List.append_inj ζ (by cases b<;>cases b'<;>rfl)
 let ⟨_,l,t,rW,ρ,ψ⟩:=a0d
 have prefix₁:(l++j6 x y) <+:(aE++A6.e6.pair x y b++w7):=⟨t,rW.symm⟩
 have prefix₂:aE <+:(aE++A6.e6.pair x y b++w7):=
   ⟨_,(T7 ..).symm⟩
 let aG:(l++j6 x y) <+:aE:=by
   rcases List.prefix_or_prefix_of_prefix prefix₁ prefix₂ with ν|reverse
   · exact ν
   · let ⟨u,eq⟩:=reverse
     let h:=Φ (List.count x) eq
     let υ:l.count x=0:=U7.mpr ρ
     let k6:(j6 x y).count x=3:=by simp [j6,V2 η]
     simp [υ,k6] at h
     change aE.count x=r-2 at χ;omega
 let ⟨m,ι⟩:=aG
 let erase:a0 k l=[]:=cC _ _ (fun z mem h=>by
   rcases (show z=x∨z=y by simpa [k] using h) with rfl|rfl
   · exact ρ mem
   · exact ψ mem)
 let d:a0 k (j6 x y)=j6 x y:=by simp [a0,k,j6]
 rw [←ι,f3,f3,erase,d,W0,b1b] at o
 let κ:(t9 x y n.b5).Sublist m:=(List.append_cancel_left o)▸Z0 ..
 let μ:[x,y].Sublist w7:=θ▸Z0 ..
 let cc:A1.g7 r (fo l x y m w7 false):=by
   intro a
   let h:=b9 a
   have eq (c:Z):(A6.e6.pair x y c).count a=
       (A6.e6.pair x y false).count a:=by
     cases c<;>simp [A6.e6.pair,T5,X5]
   change (aE++A6.e6.pair x y b++w7).count a≤r at h
   simp [←ι,fo,eq b] at h ⊢
   exact h
 let ⟨f,h,ω,σ,φ,m2⟩:=b74 η n.b5 π d3 l m w7 κ μ cc
 refine⟨⟨f,b,l,h,ω,σ,φ,?_,?_⟩⟩<;>
   simpa [x,y,fo,ι] using (m2 _)
end
section
namespace Q5
open G0 B0 H2 A2
open M0 H3 A6.e6
noncomputable section
variable {n w h : Nat} {M : b2 n}
def j1 (R : i6 M w h) := c3m w R.b5
lemma b5s (R : i6 M w h) {y x} (_hy : y < h) (d : x < w) :
    j1 R (bA w y x) = R.b5 y x := c5i R.b5 d
def zero (R : i6 M w h) := tG h w (p6 n) (j1 R) (b6 false)
def af (R : i6 M w h) (y x : ℕ) := kt (j1 R) (bA w y x)
abbrev H (R : i6 M w h) := a4 (p6 n+16) (d3 M) c9 (zero R)
lemma aO {R : i6 M w h} {y x} (k : y < h) (d : x < w) :
    (af R y x).b5 = R.b5 y x := b5s R k d
def tN (R : i6 M w h) (size : 1 < w*h) :
    lA (p6 n+16) (d3 M) (w*h) (b1 h w (p6 n) (j1 R)) (tail (w*h)) := by
  have d (i : ℕ) (k : i < w*h) : d3 M (j1 R i) := by
    obtain ⟨y,o,x,m,rfl⟩ := qK k
    rw [b5s R o m]; exact R.dA y o x m
  exact L7.iE size (j1 R) (fun i k => by
    let ⟨vD,eq,_⟩ := d i k; rw [← eq,tZ]) d
lemma jA (R : i6 M w h) (size : 1 < w*h) {i : ℕ} (d : i < w*h) :
    H R (e5 (kt (j1 R) i)) := b7i (tN R size) (b6 false) d c9
lemma yN (R : i6 M w h) (size : 1 < w*h) (u : h7) (read : H R (e5 u)) :
    ∃ y < h, ∃ x < w,u = af R y x := by
  let ⟨i,k,own,a7⟩ := zf (b6 false) (L7.a5 size _ _)
    (K9.mL _) u read
  let ⟨y,o,x,m,eq⟩ := qK k
  exact ⟨y,o,x,m,by simpa [af,eq] using (uD u (kt (j1 R) i) own a7 read (jA R size k))⟩
structure a6g (R : i6 M w h) : Prop where
  j6 : ∀ i < w*h,∀ j < w*h,i≠j → H R (o4 (B4.a9 i) (B4.a9 j))
  u7 : ∀ y < h,∀ x, x+1 < w → H R (aA (a2 (bA w y x)) (13+p6 n)
      (a2 (bA w y (x+1))) (13+p6 n))
  first : ∀ i j, i < j → j < w*h → H R (aA (a2 i) 0 (a2 j) 0)
lemma pQ (R : i6 M w h) (size : 1 < w*h) : a6g R :=
  ⟨fun _ m _ k o => b2w size (j1 R) (b6 false) (d3 M) c9 o m k,
   fun _ v _ d => b31 size (j1 R) (b6 false) (d3 M) c9 v d,
   fun _ _ u k => b4z size (j1 R) (b6 false) (d3 M) c9 u k⟩
lemma y7 {R : i6 M w h} (size : 1 < w*h) (o : a6g R) (p : F 5) {i j}
    (m : i < w*h) (d : j < w*h) (v : i≠j) :
    H R (j5 p.val (kt (j1 R) i) (kt (j1 R) j)) ↔
      B4.aP.pair i j ∈ cG h w p.val := by
  let iff := c3q (k:=p6 n) size (j1 R) (b6 false) (d3 M) c9 p v m d
  exact ⟨fun r => (iff.mp r).2.2.2,fun u => iff.mpr
    ⟨jA R size m,jA R size d,o.j6 i m j d v,u⟩⟩
lemma c5a (R : i6 M w h) {y x} (k : y < h) (d : x < w) :
    (af R y x).b5.length = p6 n := by
  let ⟨vD,eq,_⟩ := R.dA y k x d; rw [aO k d,← eq,tZ]
lemma lF (R : i6 M w h) (size : 1 < w*h) (u : a6g R) {y x v z : ℕ}
    (k : y < h) (o : x < w) (ξ : v < h) (m : z < w) :
    H R (j7 (e7 n) (af R y x) (af R v z)) ↔ y = v ∧ x+1 = z := by
  let i := bA w y x
  let j := bA w v z
  let θ := ek k o
  let ι := ek ξ m
  let ζ : (e7 n).m1 (af R y x).b5 = au x := (aO k o) ▸ (R.al y k x o).2.2.2.2.2
  let p : F 5 := ⟨if au x then 1 else 0,by split <;> decide⟩
  let d : cG h w p.val = k5 h w (au x) := by cases e : au x <;> simp [p,cG,e]
  let iM : H R (j5 p.val (af R y x) (af R v z)) → i≠j →
      B4.aP.pair i j ∈ k5 h w (au x) := by
    intro read ε; rw [← d]; exact (y7 size u p θ ι ε).mp read
  constructor
  · rintro ⟨oN,read,_,_⟩
    let ε : i≠j := by
      intro eq; obtain ⟨rfl,rfl⟩ := pW o m eq
      let ⟨a,b,π,μ,o6⟩ := oN
      exact o6.2.2.2.2.2.1 (Φ pO.m1 (qP (π.trans μ.symm)))
    rw [ζ] at read
    let ⟨Y,_,X,Xp,_,κ,ρ⟩ := (sY ..).mp (iM read ε)
    let ⟨υ,σ⟩ := pW o (show X < w by omega) κ
    let ⟨φ,τ⟩ := pW m Xp ρ
    omega
  · rintro ⟨rfl,rfl⟩
    let ε : i≠j := fun eq => by obtain ⟨_,ν⟩ := pW o m eq; omega
    let η : B4.aP.pair i j ∈ k5 h w (au x) :=
      (sY ..).mpr ⟨y,k,x,m,rfl,rfl,rfl⟩
    refine ⟨?_,?_,?_,True.intro⟩
    · change (e7 n).k5 _ _; rw [aO k o,aO k m]; exact R.right y k x m
    · change H R (j5 _ _ _); rw [ζ]; exact (y7 size u p θ ι ε).mpr (d ▸ η)
    · rw [c5a R k o]; exact u.u7 y k x m
lemma oV (R : i6 M w h) (size : 1 < w*h) (o : a6g R) {y x v z : ℕ}
    (ζ : y < h) (k : x < w) (ε : v < h) (u : z < w) :
    H R (s6 (e7 n) (af R y x) (af R v z)) ↔ y+1 = v ∧ x = z := by
  let i := bA w y x
  let j := bA w v z
  let θ := ek ζ k
  let ι := ek ε u
  let u0 : (e7 n).n9 (af R y x).b5 = au y := (aO ζ k) ▸ (R.al y ζ x k).2.2.2.2.1
  let p : F 5 := ⟨if au y then 3 else 2,by split <;> decide⟩
  let d : cG h w p.val = s5 h w (au y) := by cases e : au y <;> simp [p,cG,e]
  constructor
  · rintro ⟨a0n,read⟩
    let η : i≠j := by
      intro eq; obtain ⟨rfl,rfl⟩ := pW k u eq
      let ⟨a,b,ξ,μ,o6⟩ := a0n
      exact o6.2.2.2.2.2.1 (Φ pO.n9 (qP (ξ.trans μ.symm)))
    rw [u0] at read
    let m := (y7 size o p θ ι η).mp read
    rw [d] at m
    let ⟨X,_,Y,Yp,_,κ,π⟩ := (wR ..).mp m
    let ⟨τ,ρ⟩ := pW k (by assumption) κ
    let ⟨υ,σ⟩ := pW u (by assumption) π
    omega
  · rintro ⟨rfl,rfl⟩
    let η : i≠j := fun eq => by obtain ⟨ν,_⟩ := pW k u eq; omega
    let m : B4.aP.pair i j ∈ s5 h w (au y) :=
      (wR ..).mpr ⟨x,k,y,ε,rfl,rfl,rfl⟩
    refine ⟨?_,?_⟩
    · change (e7 n).s5 _ _; rw [aO ζ k,aO ε k]; exact R.r5 y ε x k
    · change H R (j5 _ _ _); rw [u0]; exact (y7 size o p θ ι η).mpr (d ▸ m)
lemma cE {R : i6 M w h} (size : 1 < w*h) (m : a6g R) :
    c2j (p6 n+16) (d3 M) (e7 n) (zero R) := by
  intro a o d b c η ζ
  obtain ⟨y,ε,x,u,rfl⟩ := yN R size a o
  obtain ⟨v,κ,z,ι,rfl⟩ := yN R size b (h9 η)
  obtain ⟨s,μ,q,θ,rfl⟩ := yN R size c (h9 ζ)
  let k : v = s ∧ z = q := by
    cases d with
    | right =>
      have := (lF R size m ε u κ ι).mp η
      have := (lF R size m ε u μ θ).mp ζ
      omega
    | left =>
      have := (lF R size m κ ι ε u).mp η
      have := (lF R size m μ θ ε u).mp ζ
      omega
    | r5 =>
      have := (oV R size m ε u κ ι).mp η
      have := (oV R size m ε u μ θ).mp ζ
      omega
    | up =>
      have := (oV R size m κ ι ε u).mp η
      have := (oV R size m μ θ ε u).mp ζ
      omega
  rw [k.1,k.2]
end
end Q5
end
section
namespace D5
open A0 A8 A2 D0 A6.e6
open A5 (l3)
open D3 (l2)
lemma vH {r b c a} {u v:d1} (ι:g7 r u) (θ:g7 r v) (μ:l3 r u b c) (κ:l3 r v b c) (ε:b≠c) (o:b≠a) (ζ:c≠a):aC u v b a↔aC u v c a:=by
 let m:=lM ι μ ε o ζ
 let w:=lM θ κ ε o ζ
 let d:=eW b c
 let η:d ∘ d=id:=by
   funext y;by_cases x:y=b<;>by_cases z:y=c<;>simp_all [d,eW,V2]
 have inj (t s:d1) (h:t.map d=s.map d):t=s:=by
   simpa [W5,η,List.map_id_fun,id_eq] using (Φ (List.map d) h)
 constructor
 · intro o0 k
   exact o0 (m.s.trans ((Φ (List.map d) k).trans w))
 · intro o0 k
   apply o0;apply inj;rw [show (a0 [c,a] u).map d=a0 [b,a] u from m,show (a0 [c,a] v).map d=a0 [b,a] v from w,k]
lemma c4h {r d u a c} (e:dz u r d a c):a≠c:=by
 rcases e with ⟨_,h,_,_,_⟩|⟨_,h,_,_,_⟩
 · exact h
 · exact V2 h
lemma sM {r d ι u v a b c} (w : 0 < r) (b9 : g7 r u)
    (b3 : (i5 r d ι).c4 u v) (dT : A7.d0 r u)
    (o : a≠b) (z : aC u v a b) (ε : dz u r d a c) : b = c := by
  by_cases x : b = c
  · exact x
  let y := c4h ε
  let k := [a,b,c]
  let η : a∈k := by simp [k]
  let θ : b∈k := by simp [k]
  let κ : c∈k := by simp [k]
  let h := rR _ k b3
  let m := l2 k b9
  let ζ : g7 r (a0 k v) := fun t => D7.aD m h t ▸ m t
  let left := rv.mp ((gc k η θ).mpr z)
  let right : aC (a0 k u) (a0 k v) c a := by
    rcases oS w b9 b3 o y x z ε with l|l
    · exact (vH m ζ l ((iR w m h b c).mp l) x o.symm y.symm).mp left
    · exact (vH m ζ l ((iR w m h c b).mp l) (V2 x) y.symm o.symm).mpr left
  exact rn w b9 b3 dT o y z ((gc k η κ).mp (rv.mpr right))
lemma a8s {r h w u v a b} (o : 0 < r) (b9 : g7 r u)
    (b3 : (i5 r h w).c4 u v) (dT : A7.d0 r u)
    (m : a≠b) (k : aC u v a b) :
    (∀ c, dz u r h a c → b = c) ∧ (∀ c, dz u r h b c → a = c) :=
  ⟨fun _ d => sM o b9 b3 dT m k d,
   fun _ d => sM o b9 b3 dT m.symm (rv.mp k) d⟩
end D5
end
section
namespace M7
open D0 A6.e6
def f8 (a b:ℕ):J q4:=[(a,0),(a,1),(b,0),(a,2),(b,1),(b,2)]
lemma kO (n) (w:W):(g9 n w).length=w.length:=by
 induction w generalizing n with
 | nil=>rfl
 | cons a w d=>simp [g9,d]
lemma b84 (n w):(g9 n w).map Prod.fst=w:=by
 induction w generalizing n with
 | nil=>rfl
 | cons a w d=>simp [g9,d]
lemma c13 {n w a i} (m : (a,i)∈g9 n w) : n a ≤ i := by
  induction w generalizing n with
  | nil => contradiction
  | cons b w k =>
    rcases U4.mp m with h|h
    · cases h; exact Nat.le_refl _
    · let d := k h
      simp [c8] at d; omega
lemma b7m {a b} (d:a≠b) (l) (m:a∉l) (k:b∉l) (q):e9 (l++j6 a b++q)=e9 l++(f8 a b++g9 (c8 (fun _=>0) (l++j6 a b)) q):=by
 simp [e9,w9,f8,j6,g9,c8,d,V2 d,(U7.mpr m),(U7.mpr k)]
 simp only [oI,T7,List.singleton_append]
 rfl
lemma a4b {α:Type} (k d) (n7:∀(i:ℕ) (e:α),k[i]?=some e→d[i]?=some e):k <+:d:=by
 induction k generalizing d with
 | nil=>simp
 | cons a k m=>
   have first:=n7 0 a rfl
   cases d with
   | nil=>contradiction
   | cons b d=>
     have o:=W7 first
     subst b
     let ⟨q,eq⟩:=m d (fun i e h=>n7 (i+1) e h)
     exact⟨q,Φ (List.cons a) eq⟩
lemma a1y {r} {u v : W} {a b} (π : 5 ≤ r)
    (closed : lG u a b)
    (uE : ∀ (i : ℕ) (e : q4), (e9 u)[i]?=some e → e.2≠r-2 → (e9 v)[i]?=some e) :
    lG v a b := by
  let ⟨ζ,l,q,ι,κ,θ⟩ := closed
  let iL := f8 a b
  have o (j : ℕ) (e : q4) (someE : iL[j]?=some e) :
      (e9 v)[l.length+j]?=some e := by
    let ⟨bound,y⟩ := List.getElem?_eq_some_iff.mp someE
    let mem : e ∈ iL := y ▸ List.getElem_mem bound
    let k6 : e.2 ≤ 2 := by
      simp [iL,f8,or_false] at mem
      rcases mem with h|h|h|h|h|h <;> rw [h] <;> simp
    apply uE _ _ _ (by omega)
    rw [ι,(b7m ζ l κ θ q),A30 (by
      change (g9 (fun _ => 0) l).length ≤ l.length+j
      rw [kO]; omega)]
    simp [e9,kO]
    exact (List.getElem?_append_left bound).trans someE
  let w : l.length < v.length := by
    let m := o 0 (a,0) rfl
    let ⟨μ,_⟩ := List.getElem?_eq_some_iff.mp m
    simpa [e9,kO] using μ
  let k := v.take l.length
  let x := v.drop l.length
  let split : k++x = v := List.take_append_drop ..
  let ν : (g9 (fun _ => 0) k).length = l.length := by
    simp [kO,k,Nat.min_eq_left (Nat.le_of_lt w)]
  let tail := by
    apply a4b
    intro i e ε
    let m := o i e ε
    change (g9 (fun _ => 0) v)[l.length+i]?=some e at m
    rw [←split,w9,A30 (by omega),ν] at m
    simpa [show l.length+i-l.length = i by omega] using m
  let ⟨z,η⟩ := tail
  have d (c : ℕ) (h : (c,0) ∈ iL) : c∉k := by
    let ξ := c13 (η ▸ Z8 z h)
    change 0+k.count c ≤ 0 at ξ
    exact U7.mp (by omega)
  let fst := Φ (List.map Prod.fst) η
  simp [b84] at fst
  change j6 a b ++ List.map Prod.fst z = x at fst
  exact ⟨ζ,k,z.map Prod.fst,by rw [←split,←fst]; simp,
    d a (by simp [iL,f8]),d b (by simp [iL,f8])⟩
end M7
end
section
namespace P3
open G0 B0 H2 A2
open Q5 M0 L9 H3
variable {n w h : Nat} {M : b2 n}
def c0t (R : i6 M w h) (y x v z : ℕ) : a3 :=
  ⟨af R y x,af R v z,af R y (x+1),af R y (x-1),af R (y+1) x,af R (y-1) x,af R (y+1) (x+1)⟩
lemma m7 {R : i6 M w h} {b : Z} {q : w1}
    (d : b = true → H R q) : H R (fe b q) := by
  cases b <;> first | exact True.intro | exact d rfl
lemma a5o (R : i6 M w h) (size : 1 < w*h) {y x : ℕ} (m : y < h) (k : x < w)
    (v z : ℕ) : H R (ag (e7 n) (c0t R y x v z)) := by
  let al := R.al y m x k
  rw [← aO (R:=R) m k] at al
  let a := af R y x
  have right (on : (!(e7 n).right a.b5) = true) : x+1 < w := by
    by_cases e : x+1 = w
    · change (!(e7 n).right (af R y x).b5) = true at on; rw [al.2.1] at on; simp [e] at on
    · omega
  have left (on : (!(e7 n).left a.b5) = true) : 0 < x := by
    by_cases e : x = 0
    · change (!(e7 n).left (af R y x).b5) = true at on; rw [al.1] at on; simp [e] at on
    · omega
  have r5 (on : (!(e7 n).f4 a.b5) = true) : y+1 < h := by
    by_cases e : y+1 = h
    · change (!(e7 n).f4 (af R y x).b5) = true at on; rw [al.2.2.2.1] at on; simp [e] at on
    · omega
  have ε (on : (!(e7 n).iH a.b5) = true) : 0 < y := by
    by_cases e : y = 0
    · change (!(e7 n).iH (af R y x).b5) = true at on; rw [al.2.2.1] at on; simp [e] at on
    · omega
  let d := pQ R size
  refine ⟨m7 (fun on => (lF R size d m k m (right on)).mpr ⟨rfl,rfl⟩),
    m7 (fun on => (lF R size d m (by have := left on; omega) m k).mpr
      ⟨rfl,by have := left on; omega⟩),
    m7 (fun on => (oV R size d m k (r5 on) k).mpr ⟨rfl,rfl⟩),
    m7 (fun on => (oV R size d (by have := ε on; omega) k m k).mpr
      ⟨by have := ε on; omega,rfl⟩),m7 ?_,True.intro⟩
  intro on; obtain ⟨u,o⟩ := Bool.and_eq_true_iff.mp on
  exact ⟨(oV R size d m (right u) (r5 o) (right u)).mpr ⟨rfl,rfl⟩,
    (lF R size d (r5 o) k (r5 o) (right u)).mpr ⟨rfl,rfl⟩⟩
lemma b6h (R : i6 M w h) {y x} (k : y < h) (d : x < w) :
    n5 (e7 n) (af R y x) = (if au y then decide (x = 0) else decide (x+1 = w)) := by
  let f := R.al y k x d
  simp [n5,aO k d,f.1,f.2.1,f.2.2.2.2.1]
lemma c0q (R : i6 M w h) (size : 1 < w*h) {i : ℕ} (μ : i+1 < w*h) :
    At (p6 n+16) (d3 M) (e7 n) (zero R) i (i+1) := by
  let ⟨y,ε,x,u,v,π,z,ξ,ι,κ,next⟩ := c46 μ
  let e := c0t R y x v z
  let m : H R (e5 e.a) := jA R size (ek ε u)
  let o : H R (e5 e.b) := jA R size (ek π ξ)
  let j6 := (pQ R size).first i (i+1) (by omega) μ
  let η : H R (aA e.a.a2 0 e.b.a2 0) := by
    simpa [e,c0t,af,kt,ι,κ] using j6
  let f := R.al y ε x u
  let jq := b6h R ε u
  change n5 (e7 n) e.a = _ at jq
  let u0 : (e7 n).n9 e.a.b5 = au y := by change (e7 n).n9 (af R y x).b5 = _; rw [aO ε u,f.2.2.2.2.1]
  let θ : (e7 n).f4 e.a.b5 = decide (y+1 = h) := by change (e7 n).f4 (af R y x).b5 = _; rw [aO ε u,f.2.2.2.1]
  refine ⟨e,Φ a2 ι,Φ a7 ι,Φ a2 κ,Φ a7 κ,m,o,
    a5o R size ε u v z,?_⟩
  rcases next with ⟨d,l7,c5e⟩|⟨d,l7,ν⟩|⟨l7,c5e,k⟩
  · subst v; subst z
    let ζ : n5 (e7 n) e.a = false := by rw [jq]; simp [d,show x+1≠w by omega]
    simp [g5,ζ,Bool.false_and,u0,d]
    exact ⟨rfl,η⟩
  · subst v
    let ζ : n5 (e7 n) e.a = false := by rw [jq]; simp [d,show x≠0 by omega]
    let pred : x-1 = z := by omega
    simp [g5,ζ,Bool.false_and,u0,d]
    exact ⟨by change af R y (x-1) = af R y z; rw [pred],η⟩
  · subst v; subst z
    let ζ : n5 (e7 n) e.a = true := by
      cases d : au y <;> simp [lD,d] at k <;> rw [jq] <;> simp [d,k]
    let ρ : (e7 n).f4 e.a.b5 = false := by rw [θ]; simp [show y+1≠h by omega]
    simp [g5,ζ,ρ]
    exact ⟨rfl,η⟩
lemma c1d (R : i6 M w h) (size : 1 < w*h) :
    At (p6 n+16) (d3 M) (e7 n) (zero R) (w*h-1) 0 := by
  let ⟨y,ε,x,v,f4,d,ζ⟩ := c22 (show 0 < w*h by omega)
  let e := c0t R y x 0 0
  let iH := R.gx; have left := R.jP
  let f := R.al y ε x v
  let z := R.al 0 iH 0 left
  let first := c47 w
  let o : H R (e5 e.a) := jA R size (ek ε v)
  let u : H R (e5 e.b) := jA R size (ek iH left)
  let κ : n5 (e7 n) e.a = true := by
    change n5 (e7 n) (af R y x) = true; rw [b6h R ε v]
    cases par : au y <;> simp [lD,par] at d <;> simp [d]
  let η : (e7 n).f4 e.a.b5 = true := by
    change (e7 n).f4 (af R y x).b5 = true; rw [aO ε v,f.2.2.2.1]; simp [f4]
  let k := ek ε v
  let ι : bA w y x ≠ bA w 0 0 := by rw [ζ,first]; omega
  let i1 : H R (j5 4 e.a e.b) := by
    apply (y7 size (pQ R size) (4 : F 5) k (ek iH left) ι).mpr
    exact (c0c ..).mpr ⟨ζ,first⟩
  let θ : H R (aA e.b.a2 0 e.a.a2 0) := by
    apply (pQ R size).first _ _ _ k
    rw [first,ζ]; omega
  refine ⟨e,Φ a2 ζ,Φ a7 ζ,Φ a2 first,Φ a7 first,
    o,u,a5o R size ε v 0 0,?_⟩
  simp only [g5,κ,η,Bool.true_and,if_true,dJ,a4]
  refine ⟨?_,.inl i1,θ,True.intro⟩
  change ((e7 n).iH (af R 0 0).b5 && (e7 n).left (af R 0 0).b5 &&
    !(e7 n).n9 (af R 0 0).b5 && !(e7 n).m1 (af R 0 0).b5) = true
  rw [aO iH left,z.1,z.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2]
  decide
noncomputable def data (R : i6 M w h) (size : 1 < w*h) :
    a7a (p6 n+16) (d3 M) (e7 n) (w*h) (b1 h w (p6 n) (j1 R)) (tail (w*h)) :=
  ⟨tN R size,L7.a5 size _ _,K9.mL _,
    b45 size _ _,cE size (pQ R size),fun _ d => c0q R size d,fun _ => c1d R size⟩
lemma a4m {s : ℕ} (run : Run M w s) (basis : J (J ℕ × J ℕ))
    (sound : ∀ u v, (u,v) ∈ basis → (i5 (p6 n+16) (d3 M) (e7 n)).c4 u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (i5 (p6 n+16) (d3 M) (e7 n)).c4 U V ∧
      ¬ A8.m3 (fun u v => (u,v) ∈ basis) U V := by
  apply M0.tO (by omega) _ basis sound
  intro k
  obtain ⟨cS,_,big,⟨R⟩⟩ := a28 run (k+2)
  let size : 1 < w*cS := by omega
  exact ⟨w*cS,b1 cS w (p6 n) (j1 R),tail (w*cS),by omega,⟨data R size⟩⟩
end P3
end
section
namespace H6
open A0 A2 A8 D5 C5
open A6.e6
def yd (r:ℕ) (u:W):J h7:=
 u.flatMap (fun a=>u.flatMap (fun b=>(A9.g2 [false,true] r).map (fun t=>⟨a,b,t⟩)))
lemma c3d {r d u n} (be:a4 r d c9 u (e5 n)):n∈yd r u:=by
 let ⟨_,h,_,c5,eq⟩:=be
 have mem (c:ℕ) (hc:c∈d5 n.a2 n.a7 n.b5 c5):c∈u:=
   (W2.mp (eq▸hc:c∈a0 [n.a2,n.a7] u)).1
 let ⟨a,b,t⟩:=n
 refine U1.mpr ⟨a,mem _ (by simp [d5,f6]),U1.mpr
   ⟨b,mem _ (by simp [d5,f6]),U2.mpr ⟨t,?_,rfl⟩⟩⟩
 apply A9.o1
 · dsimp at h;omega
 · intro x _;cases x<;>simp
lemma b1f {α:Type} [A40 α] (t:J α) {a b} (u:a∈t) (m:b∈t) (h:t.idxOf a=t.idxOf b):a=b:=by
 induction t with
 | nil=>contradiction
 | cons c t o=>
   by_cases k:c=a<;>by_cases d:c=b
   · exact k.s.trans d
   · subst c;simp [d] at h
   · subst c;simp [k] at h
   · grind
noncomputable def i4 (r:ℕ) (u:W) (i:ℕ):h7:=by
 classical
 exact if h:∃n∈yd r u,(yd r u).idxOf n=i then h.choose else ⟨0,0,[]⟩
lemma a5x {r u n} (m:n∈yd r u):i4 r u ((yd r u).idxOf n)=n:=by
 classical
 let h:∃y∈yd r u,(yd r u).idxOf y=(yd r u).idxOf n:=⟨n,m,rfl⟩
 simp [i4,dif_pos h]
 exact b1f _ h.choose_spec.1 m h.choose_spec.2
lemma rI {r d u v i} (m:a4 r d c9 v (e5 (i4 r u i))):(yd r u).idxOf (i4 r u i)=i:=by
 classical
 by_cases h:∃n∈yd r u,(yd r u).idxOf n=i
 · simpa [i4,dif_pos h] using h.choose_spec.2
 · let k:=m.1
   simp [i4,h] at k
def kn (w:W) (n:h7):Z:=
 decide (a0 [n.a2,n.a7] w=d5 n.a2 n.a7 n.b5 true)
lemma us {w n c5} (d:n.a2≠n.a7) (h:a0 [n.a2,n.a7] w=d5 n.a2 n.a7 n.b5 c5):kn w n=c5:=by
 cases c5<;>simp_all [kn,d5,pair]
lemma tS {r d w n} (be:a4 r d c9 w (e5 n)):a0 [n.a2,n.a7] w=d5 n.a2 n.a7 n.b5 (kn w n):=by
 let ⟨b,h⟩:=be.2.2.2;rw [us be.1 h,h]
structure zV (r:ℕ) (allow:r0→Prop) (u v:W) (i:ℕ) (x y:q4):Prop where
 a9:(x.1=(i4 r u i).a2∧y.1=(i4 r u i).a7)∨
   (y.1=(i4 r u i).a2∧x.1=(i4 r u i).a7)
 mP:a4 r allow c9 u (e5 (i4 r u i))
 c3e:a4 r allow c9 v (e5 (i4 r u i))
 bits:kn v (i4 r u i)=!kn u (i4 r u i)
 rH:x.2=r-2∧y.2=r-2
lemma b7e {r d ι u v} (b9 : g7 r u) (b3 : (i5 r d ι).c4 u v)
    (x y : q4) (ε : b9t u v r x y) : ∃ i, zV r d u v i x y := by
  let ζ : x.1≠y.1 := by
    rintro e
    apply ε.1
    have one (a : ℕ) (w : W) : a0 [a,a] w = List.replicate (w.count a) a := by
      induction w with
      | nil => rfl
      | cons b t ξ => by_cases f : b = a <;> simp_all [a0,W9,V2]
    rw [e,one,one,D7.aD b9 b3]
  let ⟨a,b,b5,c5,m,o,η,θ,μ⟩ := D7.o0 b9 b3 ζ ε.1
  let n : h7 := ⟨a,b,b5⟩
  let z : a≠b := by rcases m with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] <;> first | exact ζ | exact V2 ζ
  have dx (w : W) : a0 [a,b] w = a0 [x.1,y.1] w := by
    rcases m with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]; exact bR _ _ _
  let U := (dx u).trans θ
  let V := (dx v).trans μ
  let κ : a4 r d c9 u (e5 n) := ⟨z,o,η,c5,U⟩
  let ν : a4 r d c9 v (e5 n) := ⟨z,o,η,!c5,V⟩
  let i := (yd r u).idxOf n
  let k := a5x (c3d κ)
  refine ⟨i,?_⟩
  constructor
  · rw [k]; exact m.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩) (fun h => .inr ⟨h.1.symm,h.2.symm⟩)
  · rwa [k]
  · rwa [k]
  · rw [k,us (n:=n) z U,us (n:=n) z V]
  · exact ε.2
end H6
end
section
open B5 C8 B0
def ad (M : a6 g q) :=
  i5 (p6 (g*(q+2+1))+16) (d3 (aB (g6 M))) (e7 (g*(q+2+1)))
end
section
namespace H6
open A0 A2 A8 D5 C5
open A6.e6
inductive fa where
 | o2 (x:q4)
 | hG (i:ℕ) (x y:q4)
 deriving DecidableEq
def u0 (d:ℕ→Z):fa→J q4
 | .o2 x=>[x]
 | .hG i x y=>if d i then [y,x] else [x,y]
def m9 (d:ℕ→Z) (h:J fa):=h.flatMap (u0 d)
def j1 (d:ℕ→Z) (h:J fa):=(m9 d h).map Prod.fst
def i1 (d:J fa):J ℕ:=d.flatMap (fun | .hG i _ _=>[i] | .o2 _=>[])
abbrev fW:ℕ→Z:=fun _=>false
abbrev a1v:ℕ→Z:=fun _=>true
def fL (r:ℕ) (d:r0→Prop) (u v:W) (h:J fa):=
 ∀i x y,fa.hG i x y∈h→zV r d u v i x y
lemma a78 {r o ν u v} (ξ : 0 < r) (b9 : g7 r u)
    (b3 : (i5 r o ν).c4 u v) (dT : A7.d0 r u) :
    ∃ η, fL r o u v η ∧ m9 fW η = e9 u ∧ m9 a1v η = e9 v := by
  have θ {a b} (d : eE u v a b) : a≠b := by
    rintro rfl; apply d
    have refl (z : ℕ) (w : W) : a0 [z,z] w = List.replicate (w.count z) z := by
      induction w with
      | nil => rfl
      | cons a w ι => by_cases e : a = z <;> simp_all [a0,W9,V2]
    rw [refl,refl,D7.aD b9 b3]
  suffices block_info : ∀ {p q}, uY (b9t u v r) p q →
      ∃ η, fL r o u v η ∧ m9 fW η = p ∧ m9 a1v η = q from block_info (ye b9 b3 (fun _ _ _ e f => rn ξ b9 b3 dT (θ e) (θ f) e f))
  intro p q h
  induction h with
  | nil => exact ⟨[],fun _ _ _ h => False.elim (V7 h),rfl,rfl⟩
  | o2 a _ ι =>
    let ⟨η,ζ,l,k⟩ := ι
    refine ⟨.o2 a::η,?_,?_,?_⟩
    · intro i x y m; exact ζ _ _ _ (by simpa using m)
    · simp [m9,u0,← l]
    · simp [m9,u0,← k]
  | pair x y a7 _ ι =>
    let ⟨η,ζ,l,k⟩ := ι
    let ⟨i,ε⟩ := b7e b9 b3 x y a7
    refine ⟨.hG i x y::η,?_,?_,?_⟩
    · intro j a b m
      rcases U4.mp m with κ|tail
      · cases κ; exact ε
      · exact ζ _ _ _ tail
    · simp [m9,u0,fW,← l]
    · simp [m9,u0,a1v,← k]
lemma iZ {d i}:i∈i1 d↔∃x y,fa.hG i x y∈d:=by
 constructor
 · intro m
   let ⟨q,mem,h⟩:=U1.mp m
   cases q with
   | o2 x=>exact False.elim (V7 h)
   | hG j a b=>obtain rfl:i=j:=Y6.mp h;exact⟨a,b,mem⟩
 · rintro⟨x,y,h⟩;exact U1.mpr ⟨.hG i x y,h,U3⟩
lemma xk {s t} (d) (eq:∀i∈i1 d,s i=t i):m9 s d=m9 t d:=by
 unfold m9 List.flatMap
 apply Φ List.flatten
 apply X3
 intro q mem;cases q with
 | o2=>rfl
 | hG i x y=>simp [u0,eq i (iZ.mpr ⟨x,y,mem⟩)]
lemma b6i (s t d):(m9 s d).Perm (m9 t d):=by
 induction d with
 | nil=>exact .refl _
 | cons q d h=>
   apply List.Perm.append _ h
   cases q with
   | o2=>exact .refl _
   | hG i x y=>
     cases e:s i<;>cases f:t i<;>simp [u0,e,f]<;>
       first | exact .refl _ | exact .swap _ _ _
lemma dQ {h u} (d:m9 fW h=e9 u):j1 fW h=u:=by
 rw [j1,d,e9,gi]
lemma yR {d v} (last:m9 a1v d=e9 v):j1 a1v d=v:=by
 rw [j1,last,e9,gi]
lemma b9c (n x y) (d:x≠y) (t):g9 n (y::x::t)=(y,n y)::(x,n x)::g9 (c8 (c8 n [x]) [y]) t:=by
 let h:c8 n [y] x=n x:=by simp [c8,V2 d]
 let tail:c8 (c8 n [y]) [x]=c8 (c8 n [x]) [y]:=by funext z;simp [c8];omega
 simp [g9,h,tail]
lemma b2h {r o u v} (k) (w:fL r o u v k) (n) (u1:g9 n (j1 fW k)=m9 fW k) (s):g9 n (j1 s k)=m9 s k:=by
 induction k generalizing n with
 | nil=>rfl
 | cons q k ζ=>
   let tail:fL r o u v k:=fun i x y m=>w _ _ _ (U6 _ m)
   cases q with
   | o2 x=>
     change (x.1,n x.1)::g9 (c8 n [x.1]) (j1 fW k)=x::m9 fW k at u1
     exact Z7 _ _ _ _ |>.mpr ⟨(A04 u1).1,ζ tail _ (A04 u1).2⟩
   | hG i x y=>
     let d:=w i x y U3
     let ε:x.1≠y.1:=by
       rcases d.a9 with ⟨a,b⟩|⟨a,b⟩
       · rw [a,b];exact d.mP.1
       · rw [b,a];exact V2 d.mP.1
     let h:=u1
     change g9 n (x.1::y.1::j1 fW k)=x::y::m9 fW k at h
     let z:c8 n [x.1] y.1=n y.1:=by simp [c8,ε]
     simp [g9,z] at h
     let y2:=ζ tail _ h.2.2
     cases f:s i with
     | false=>
       simpa [j1,m9,U0,u0,f,V1,if_false,X0,W0,X4,g9,z,h.1,h.2.1,Z7,true_and] using y2
     | true=>
       simp [j1,m9,u0,f]
       rw [b9c n _ _ ε]
       exact Z7 _ _ _ _ |>.mpr ⟨h.2.1,Z7 _ _ _ _ |>.mpr ⟨h.1,y2⟩⟩
lemma c0d {r o u v} (ε) (z:fL r o u v ε) (s):∀(k:ℕ) (e:q4),(m9 fW ε)[k]?=some e→e.2≠r-2→(m9 s ε)[k]?=some e:=by
 induction ε with
 | nil=>simp [m9]
 | cons q ε ζ=>
   let tail:fL r o u v ε:=fun i x y m=>z _ _ _ (U6 _ m)
   cases q with
   | o2 x=>
     intro k e d w;cases k with
     | zero=>exact d
     | succ k=>exact ζ tail _ _ d w
   | hG i x y=>
     intro k e d w
     let h:=(z i x y U3).rH
     cases k with
     | zero=>exact False.elim (w ((W7 d)▸h.1))
     | succ k=>cases k with
       | zero=>exact False.elim (w ((W7 d)▸h.2))
       | succ k=>
         cases f:s i<;>simpa [m9,U0,u0,f,V1,if_false,if_true,X0,W0,List.getElem?_cons_succ] using ζ tail _ _ d w
end H6
end
section
namespace H6
open A0 A2 A8 D5
open J5 K6 A6.e6
def mr (x y a b:ℕ):=(x=a∧y=b)∨(y=a∧x=b)
lemma yw {a b c d} (h:mr a b c d):mr c d a b:=
 h.elim (fun p=>.inl ⟨p.1.symm,p.2.symm⟩) (fun p=>.inr ⟨p.2.symm,p.1.symm⟩)
lemma pM {a b c d e f} (p:mr a b c d) (q:mr c d e f):mr a b e f:=by grind [mr]
lemma c5d {a b x y} (no:¬mr x y a b):a0 [a,b] [x,y]=a0 [a,b] [y,x]:=by grind [mr,a0]
lemma mE (d:J fa) (s t:ℕ→Z) (a b:ℕ) (n7:∀i x y,fa.hG i x y∈d→mr x.1 y.1 a b→s i=t i):a0 [a,b] (j1 s d)=a0 [a,b] (j1 t d):=by
 induction d with
 | nil=>rfl
 | cons q d k=>
   simp [j1,m9]
   change a0 [a,b] (((u0 s q).map Prod.fst)++j1 s d)=
     a0 [a,b] (((u0 t q).map Prod.fst)++j1 t d)
   rw [f3,f3,(k (fun i x y m=>n7 i x y (U6 _ m)))]
   apply Φ (fun w:W=>w++a0 [a,b] (j1 t d))
   cases q with
   | o2=>rfl
   | hG i x y=>
     by_cases h:mr x.1 y.1 a b
     · simp [u0,n7 i x y U3 h]
     · cases g:s i<;>cases f:t i<;>simp [u0,g,f]<;>
         first | exact c5d h | exact (c5d h).s
lemma a3s {n m:h7} (p:mr n.a2 n.a7 m.a2 m.a7):nn n m.a2 m.a7:=
 p.elim Or.inl (fun h=>.inr ⟨h.2,h.1⟩)
lemma c1m {r d u v a b i j x y f g} (p:zV r d u v i x y) (q:zV r d u v j f g) (h:mr x.1 y.1 a b) (m:mr f.1 g.1 a b):i=j:=by
 exact (rI p.mP).s.trans ((Φ (List.idxOf · (yd r u)) (mZ q.mP p.mP (a3s (pM (yw p.a9) (pM h (pM (yw m) q.a9)))))).trans (rI q.mP))
noncomputable def f8 (r:ℕ) (u:W):gj:=fun i=>kn u (i4 r u i)
def al (A s:gj):ℕ→Z:=fun i=>s i != A i
noncomputable def y5 (r:ℕ) (u:W) (d:J fa) (s:gj):=j1 (al (f8 r u) s) d
lemma rM {r u h} (d:m9 fW h=e9 u):y5 r u h (f8 r u)=u:=by
 let u1:al (f8 r u) (f8 r u)=fW:=funext (fun _=>by simp [al,fW])
 rw [y5,u1,dQ d]
def kw (A:gj) (C:J ℕ):gj:=fun j=>if j∈C then !A j else A j
lemma b96 {r u v d} (k:m9 a1v d=e9 v):y5 r u d (kw (f8 r u) (i1 d))=v:=by
 let eq:=xk (t:=a1v) d (s:=al (f8 r u) (kw (f8 r u) (i1 d)))
   (fun i m=>by cases h:f8 r u i<;>simp [al,kw,m,h,a1v])
 exact (Φ (List.map Prod.fst) eq).trans (yR k)
lemma hD {r k n w t} (m:a0 [n.a2,n.a7] w=a0 [n.a2,n.a7] t) (o:a4 r k c9 w (e5 n)):a4 r k c9 t (e5 n):=by
 let ⟨d,h⟩:=o.2.2.2;exact⟨o.1,o.2.1,o.2.2.1,d,m.s.trans h⟩
lemma pC {r o u v k i x y} (d:fL r o u v k) (ε:m9 fW k=e9 u) (ζ:m9 a1v k=e9 v) (use:fa.hG i x y∈k) (a b:ℕ) (z:mr x.1 y.1 a b) (s:gj):
   let w:=y5 r u k s
   if al (f8 r u) s i then a0 [a,b] w=a0 [a,b] v else a0 [a,b] w=a0 [a,b] u:=by
 let f:=al (f8 r u) s
 have o2 (j x' y') (m:fa.hG j x' y'∈k) (h:mr x'.1 y'.1 a b):i=j:=
   c1m (d i x y use) (d j x' y' m) z h
 cases c5:al (f8 r u) s i with
 | false=>
   simp
   exact (mE k f fW a b (fun j _ _ m h=>(o2 j _ _ m h)▸c5)).trans (Φ _ (dQ ε))
 | true=>
   simp
   exact (mE k f a1v a b (fun j _ _ m h=>(o2 j _ _ m h)▸c5)).trans (Φ _ (yR ζ))
lemma b4q {r d u v o} (k:fL r d u v o) (w:m9 fW o=e9 u) (z:m9 a1v o=e9 v) (s i) (m:i∈i1 o):a4 r d c9 (y5 r u o s) (e5 (i4 r u i)):=by
 let ⟨x,y,b32⟩:=iZ.mp m
 let h:=k i x y b32
 let p:=pC k w z b32 _ _ h.a9 s
 split at p
 · exact hD p.symm h.c3e
 · exact hD p.symm h.mP
lemma b8w {r o u v η} (ζ:fL r o u v η) (ι:m9 fW η=e9 u) (μ:m9 a1v η=e9 v) (s:gj) (ν:Off (i1 η) (f8 r u) s):c54 s (i4 r u) r o (y5 r u η s):=by
 classical
 intro j be
 let n:=i4 r u j
 let w:=y5 r u η s
 by_cases d:∃i x y,fa.hG i x y∈η∧mr x.1 y.1 n.a2 n.a7
 · let ⟨i,x,y,m,t⟩:=d
   let h:=ζ i x y m
   let pl:nn (i4 r u i) n.a2 n.a7:=a3s (pM (yw h.a9) t)
   let eq:=pC ζ ι μ m n.a2 n.a7 t s
   have aS {z:W} (dM:a4 r o c9 z (e5 (i4 r u i)))
       (k:a4 r o c9 z (e5 n)):i=j:=by
     let ε:=mZ k dM pl
     exact (rI dM).s.trans ((Φ (List.idxOf · (yd r u)) ε).trans (rI be))
   cases eL:al (f8 r u) s i with
   | false=>
     simp [eL] at eq
     have k:=hD eq be
     have ξ:=aS h.mP k
     subst i
     let c5:s j=f8 r u j:=by simpa [al] using eL
     exact eq.trans (by rw [c5];exact tS k)
   | true=>
     simp [eL] at eq
     have k:=hD eq be
     have ξ:=aS h.c3e k
     subst i
     let c5:s j=!f8 r u j:=by
       cases x:s j<;>cases y:f8 r u j<;>simp_all [al]
     let κ:kn v n=s j:=h.bits.trans c5.symm
     exact eq.trans (by rw [←κ];exact tS k)
 · let no:j∉i1 η:=by
     intro θ;obtain⟨x,y,m⟩:=iZ.mp θ
     exact d ⟨j,x,y,m,(ζ j x y m).a9⟩
   let eq:=by
     exact (mE η (al (f8 r u) s) fW n.a2 n.a7 (fun i x y m t=>(d ⟨i,x,y,m,t⟩).elim)).trans (Φ _ (dQ ι))
   let k:=hD eq be
   exact eq.trans (by rw [ν j no];exact tS k)
end H6
end
section
namespace H6
open A0 A2 A8 D5 C5
open J5 K6 A6.e6
lemma c7 {r k u v w i} (o:fL r k u v w) (d:i∈i1 w):((i4 r u i).a2,r-2)∈m9 fW w:=by
 let ⟨x,y,m⟩:=iZ.mp d
 let p:=o _ _ _ m
 apply U1.mpr
 refine⟨.hG i x y,m,?_⟩
 rcases p.a9 with ⟨h,_⟩|⟨h,_⟩
 · exact U4.mpr (.inl (A32 h p.rH.1).s)
 · exact U4.mpr (.inr (Y6.mpr (A32 h p.rH.2).s))
lemma a4n {r d u v} (o) (k:fL r d u v o) (w:(m9 fW o).Nodup):(i1 o).Nodup:=by
 induction o with
 | nil=>simp [i1]
 | cons q o z=>
   let tail:fL r d u v o:=fun i x y m=>k _ _ _ (U6 _ m)
   cases q with
   | o2=>exact z tail (W1.mp w).2
   | hG i x y=>
     let ⟨η,ε⟩:=W1.mp (W1.mp w).2
     refine W1.mpr ⟨?_,z tail ε⟩
     intro mem
     let m:=c7 tail mem
     let p:=k i x y U3
     rcases p.a9 with ⟨h,_⟩|⟨h,_⟩
     · exact ((W1.mp w).1) (U6 _ ((show x=((i4 r u i).a2,r-2) from A32 h p.rH.1).symm▸m))
     · exact η ((show y=((i4 r u i).a2,r-2) from A32 h p.rH.2).symm▸m)
lemma b2c (n) (l t:J q4) (x y:q4) (d:x.1≠y.1) (h:g9 n ((l++x::y::t).map Prod.fst)=l++x::y::t):n x.1+(l.map Prod.fst).count x.1=x.2∧n y.1+(l.map Prod.fst).count y.1=y.2:=by
 simp [w9] at h
 let e:=List.append_inj_right h (by rw [M7.kO,A36])
 let ⟨k,sub⟩:=A04 e
 let ⟨m,_⟩:=A04 sub
 exact⟨Φ Prod.snd k,by simpa [c8,d,V2 d] using Φ Prod.snd m⟩
lemma b3a (A s i):al A (fS s i) i=!al A s i∧∀j,j≠i→al A (fS s i) j=al A s j:=by grind [al,J5.fS]
lemma b5x {r d u v k} (h:fL r d u v k) (m:m9 fW k=e9 u) (s):e9 (y5 r u k s)=m9 (al (f8 r u) s) k:=by
 exact b2h k h _ (by rw [dQ m,m];rfl) _
lemma a7g {r ζ u v k} (z:fL r ζ u v k) (η:m9 fW k=e9 u) (s:gj) (i:ℕ) (use:i∈i1 k):
   let n:=i4 r u i
   ∃aE w7:W,∃d:Z,
     y5 r u k s=aE++pair n.a2 n.a7 d++w7∧
     y5 r u k (fS s i)=aE++pair n.a2 n.a7 (!d)++w7∧
     aE.count n.a2=r-2∧aE.count n.a7=r-2:=by
 let ⟨x,y,m⟩:=iZ.mp use
 let ⟨p,q,e⟩:=List.append_of_mem m
 subst k
 let f:=al (f8 r u) s
 let g:=al (f8 r u) (fS s i)
 let hG:=z i x y m
 let σ:=a4n _ z (η▸hZ _ _)
 let ξ:i1 (p++fa.hG i x y::q)=i1 p++i::i1 q:=by
   simp [i1]
 rw [ξ] at σ
 let ⟨_,ψ,μ⟩:=List.pairwise_append.mp σ
 let φ:i∉i1 p:=fun m=>μ i m i U3 rfl
 let oy:=b3a (f8 r u) s i
 have eq (k:J fa) (absent:i∉i1 k):m9 g k=m9 f k:=
   xk k (fun j m=>oy.2 j (fun e=>absent (e▸m)))
 let first:=eq p φ;have last:=eq q ((W1.mp ψ).1)
 let aE:=j1 f p
 let w7:=j1 f q
 let θ:g9 (fun _=>0) ((m9 fW p++x::y::m9 fW q).map Prod.fst)=
     m9 fW p++x::y::m9 fW q:=by
   let o:g9 (fun _=>0) (j1 fW (p++fa.hG i x y::q))=m9 fW (p++fa.hG i x y::q):=by
     rw [dQ η,η];rfl
   simpa [j1,m9,V4,fW,u0] using o
 let χ:x.1≠y.1:=by rcases hG.a9 with ⟨a,b⟩|⟨a,b⟩<;>rw [a,b]<;>
                            first | exact hG.mP.1 | exact V2 hG.mP.1
 let ι:=b2c _ _ _ x y χ θ
 let ε:aE.Perm ((m9 fW p).map Prod.fst):=(b6i f fW p).map _
 let υ:aE.count x.1=r-2:=(ε.count_eq x.1).trans ((by simpa using ι.1:((m9 fW p).map Prod.fst).count x.1=x.2).trans hG.rH.1)
 let τ:aE.count y.1=r-2:=(ε.count_eq y.1).trans ((by simpa using ι.2:((m9 fW p).map Prod.fst).count y.1=y.2).trans hG.rH.2)
 have w (h:ℕ→Z):j1 h (p++fa.hG i x y::q)=
     j1 h p++(u0 h (.hG i x y)).map Prod.fst++j1 h q:=by
   simp [j1,m9]
 let L:y5 r u (p++fa.hG i x y::q) s=
     aE++(u0 f (.hG i x y)).map Prod.fst++w7:=w f
 let R:y5 r u (p++fa.hG i x y::q) (fS s i)=
     aE++(u0 g (.hG i x y)).map Prod.fst++w7:=by
   simpa [y5,j1,first,last,f,g,aE,w7] using w g
 let flip:g i=!f i:=oy.1
 dsimp only
 rcases hG.a9 with ⟨ρ,π⟩|⟨κ,ν⟩
 · refine⟨aE,w7,f i,?_,?_,ρ▸υ,π▸τ⟩
   · cases d:f i<;>simpa [u0,d,pair,V1,if_false,if_true,X4,A25,ρ,π] using L
   · cases d:f i<;>simpa [u0,flip,d,pair,Bool.not_true,A05,V1,if_false,if_true,X4,A25,ρ,π] using R
 · refine⟨aE,w7,!f i,?_,?_,κ▸τ,ν▸υ⟩
   · cases d:f i<;>simpa [u0,d,pair,Bool.not_true,A05,V1,if_false,if_true,X4,A25,κ,ν] using L
   · cases d:f i<;>simpa [u0,flip,d,pair,Bool.not_true,A05,V1,if_false,if_true,X4,A25,κ,ν] using R
end H6
end
section
namespace H6
open A0 A2 A8 D5 C5
open J5 K6 D0 A6.e6
lemma vz {r d σ u v ι} (τ : 0 < r) (b9 : g7 r u)
    (b3 : (i5 r d σ).c4 u v) (dT : A7.d0 r u)
    (h : fL r d u v ι) (ε : m9 fW ι = e9 u) (ξ : m9 a1v ι = e9 v) :
    nU r d (i1 ι) (f8 r u) (y5 r u ι) (i4 r u) := by
  constructor
  · rw [rM ε]
    intro n π; exact ⟨(yd r u).idxOf n,a5x (c3d π)⟩
  · rw [rM ε]
    intro i m; obtain ⟨x,y,p⟩ := iZ.mp m; exact (h i x y p).mP
  · exact b8w h ε ξ
  · intro s _ i m
    let ⟨x,y,p⟩ := iZ.mp m
    let data := h i x y p
    let n := i4 r u i
    let w := y5 r u ι s
    let be := data.mP
    let κ : aC u v n.a2 n.a7 := by
      intro eq
      let bits : kn u n = kn v n := by simp [kn,eq]
      have ζ (b : Z) : b≠ !b := by cases b <;> decide
      exact ζ (kn u n) (bits.trans data.bits)
    let z6 := a8s τ b9 b3 dT be.1 κ
    have only (z : ℕ) (za : z≠n.a2) (zb : z≠n.a7) :
        ¬ dz u r d n.a2 z ∧ ¬ dz u r d n.a7 z :=
      ⟨fun e => zb (z6.1 z e).symm,fun e => za (z6.2 z e).symm⟩
    let closed := a6d b9 b3 (show Rec u r d n.a2 n.a7 from
      ⟨n.b5,be⟩) κ only
    let μ : 5 ≤ r := by have := be.2.1; omega
    let θ := b5x h ε s
    let a0d := M7.a1y μ closed (by
      intro k e u1 o
      rw [show e9 w = m9 (al (f8 r u) s) ι from θ]
      exact c0d ι h _ k e (ε.symm ▸ u1) o)
    let hR := b4q h ε ξ s i m
    let ν : w.Perm u := (show w.Perm (j1 fW ι) from (b6i _ fW ι).map _).trans
      ((dQ ε) ▸ List.Perm.refl _)
    let ρ : g7 r w := fun a => A03 (Nat.le_of_eq (ν.count_eq a)) (b9 a)
    let ⟨aE,w7,c5,c6,η,φ,υ⟩ := a7g h ε s i m
    rw [c6,η]
    apply p1 n aE w7 c5
    · simpa [w,c6,n,g7,A1.g7] using ρ
    · simpa [c6] using hR
    · simpa [w,c6] using a0d
    · exact φ
    · exact υ
lemma mF {r d o u v} (η : 0 < r) (z : H3.a26 o)
    (b9 : g7 r u) (b3 : (i5 r d o).c4 u v)
    (dT : A7.d0 r u) :
    m3 (fun a b => (i5 r d o).c4 a b ∧ jT a b ≤ bound r) u v ∨
      Nonempty (J1.i6 d o) := by
  let ⟨ε,k,x,y⟩ := a78 η b9 b3 dT
  let A := f8 r u
  let C := i1 ε
  let ζ : Off C A (kw A C) := by intro i out; simp [kw,out]
  have w (i : ℕ) (m : i∈C) : A i≠kw A C i := by cases h : A i <;> simp [kw,m,h]
  let left := rM (r:=r) x
  let right := b96 (r:=r) y (u:=u)
  simpa [A,C,left,right] using a1z z (vz η b9 b3 dT k x y) ζ w (left.symm ▸ b9)
    (left.symm ▸ dT) (show (i5 r d o).c4
      (y5 r u ε A) (y5 r u ε (kw A C)) by simpa [A,C,left,right] using b3)
lemma kS {r d k u v} (o : 0 < r) (m : H3.a26 k)
    (b3 : (i5 r d k).c4 u v) :
    m3 (fun a b => (i5 r d k).c4 a b ∧
      jT a b ≤ max (bound r) (2*(r+2)+1)) u v ∨
      Nonempty (J1.i6 d k) := by
  let ⟨A,B,h,_,x,_,dT,_,w,_,_,_,_,a3u⟩ := tD o b3
  exact (mF o m x w dT).imp_left (a3u _)
end H6
end
section
namespace M8
open B0 A8
abbrev yu {n} (M : b2 n) := i5 (p6 n+16) (d3 M) (e7 n)
def b19 {n} (M : b2 n) := ∃ w s, Nonempty (ah M w s)
def iN {S:Type} (M:q3 S):=∃d9,ue M d9
def a5k {n} (M : b2 n) := ∀ {w s}, (T : ah M w s) → ∀ x, x < w →
    M.next (gC (T.l7 s) x) (T.l7 s x) (cZ (T.l7 s) w x) = some (T.l7 s x)
lemma xB {n} (M : b2 n) (d : ¬b19 M) :
    iN (yu M) := by
  apply a05 _ (P2.a95 ..)
    (max (bound (p6 n+16)) (2*(p6 n+16+2)+1))
  intro u v _ _ b3
  let h := H6.kS (by omega : 0 < p6 n+16) (tR n) b3
  apply h.resolve_right
  rintro ⟨R⟩
  exact d ⟨R.y1+1,R.cS,⟨a6y R⟩⟩
lemma yW {n} (M : b2 n) (jj : a5k M)
    (pos : b19 M) : ¬iN (yu M) := by
  obtain ⟨w,s,⟨t⟩⟩ := pos
  let run : Run M w s := ⟨t.k1,t.l7,t.c6,t.s7,t.q1,t.accept,jj t⟩
  rintro ⟨d9,o,eC⟩
  let ⟨u,v,k,x,h,d⟩ := P3.a4m run d9
    (fun a b m => (o a b m).2.2)
  exact d (eC u v k x h)
lemma zH {n} (M : b2 n) (jj : a5k M) :
    iN (yu M) ↔ ¬b19 M :=
  ⟨fun u1 accept => yW M jj accept u1,xB M⟩
end M8
end
section
open B5 C8
lemma tM {g q} (M : a6 g q) :
    M8.iN (ad M) ↔ ¬ ∃ t, eo M t := by
  let xr := M8.zH (aB (g6 M))
    (fun T => a5t (g6 M) T)
  exact xr.trans (not_congr ((fun (M : a6 g q) => (yU M).trans (c0r (g6 M))) M).symm)
end
section
namespace D8
open A8
structure aM where
 size:ℕ
 one:F size
 mul:F size→F size→F size
structure iU {A:Type} (X:aM) (M:q3 A) where
 decode:F X.size→A
 inj:∀i j,decode i=decode j→i=j
 a9z:∀a,∃i,decode i=a
 tQ:decode X.one=M.kJ
 pY:∀i j,decode (X.mul i j)=M.op (decode i) (decode j)
structure pm (A:Type) where
 eq:A40 A
 c31:J A
 all:∀x,x∈c31
def e0 [A40 A]:J A→J A
 | []=>[]
 | x::xs=>if x∈xs then e0 xs else x::e0 xs
lemma sd [A40 A] (a:A) (d:J A):a∈e0 d↔a∈d:=by induction d<;>grind [e0,U4]
lemma vq [A40 A] (d:J A):(e0 d).Nodup:=by induction d<;>grind [e0,W1,sd]
abbrev k4:=J (J ℕ)
def fp (X:aM):k4:=
 (List.finRange X.size).map fun i=>(List.finRange X.size).map fun j=>(X.mul i j).val
def aV (T:k4) (i j:ℕ):=(T[i]?.getD [])[j]?.getD 0
@[simp] theorem matrix_length (X:aM):(fp X).length=X.size:=by simp [fp]
lemma ko (X:aM) (i j:F X.size):aV (fp X) i j=(X.mul i j).val:=by
 simp [aV,fp,i.isLt,j.isLt]
lemma b18 (X:aM):∀u0∈fp X,u0.length=X.size∧∀a∈u0,a < X.size:=by
 intro u0 mem
 obtain⟨i,_,rfl⟩:=U2.mp mem
 grind
end D8
end
section
open B8 K4 D2 B5 C8
def bN (M:a6 g q) (A:d6 M) (f1:J Z) (p:ℕ):eS g:=
 ⟨s8 M A f1,p⟩
lemma b4h (M:a6 g q) (A) (w:J Z):s8 M A w (w.length+1)=M.blank:=by simp [s8]
lemma b89 (M:a6 g q) (A:d6 M) (w k):s8 M A w (k+1)≠M.c7:=by
 change (w[k]?).elim M.blank A.c5≠M.c7
 cases w[k]? with
 | none=>exact M.bS
 | some b=>exact A.a8f b
lemma c1q (M:a6 g q) (A:d6 M) (w:J Z) (b:Z):y3 (s8 M A w) (w.length+1) (A.c5 b)=s8 M A (w++[b]):=by
 funext i
 cases i with
 | zero=>simp [y3,s8]
 | succ j=>
   by_cases h:j < w.length
   · grind [y3,s8]
   · let m:w.length≤j:=by omega
     by_cases eq:j=w.length
     · subst j
       simp [y3,s8]
     · grind [y3,s8]
lemma c3i (M:a6 g q) (A:d6 M) (p) (b):mH M.c7 (.iQ (A.c5 b)) (bN M A p (p.length+1))=bN M A (p++[b]) ((p++[b]).length+1):=by
 simp [mH,bN,write,iD,jS,b4h,M.bS,A.a8f,c1q]
lemma c2l (M:a6 g q) (A:d6 M) (w p:J Z):ki M.c7 (w.map (fun b=>Cmd.iQ (A.c5 b))) (bN M A p (p.length+1))=bN M A (p++w) ((p++w).length+1):=by
 induction w generalizing p with
 | nil=>simp [ki]
 | cons b h d=>
   change ki M.c7 (h.map (fun b=>Cmd.iQ (A.c5 b)))
     (mH M.c7 (.iQ (A.c5 b)) (bN M A p (p.length+1)))=_
   rw [c3i,d]
   simp
lemma c5l (M:a6 g q) (A w k n):ki M.c7 (List.replicate n (.left:Cmd g)) (bN M A w (k+n))=bN M A w k:=by
 induction n with
 | zero=>rfl
 | succ n d=>
   rw [W9]
   change ki M.c7 (List.replicate n .left)
     (mH M.c7 .left (bN M A w (k+n+1)))=_
   let one:mH M.c7 .left (bN M A w (k+n+1))=bN M A w (k+n):=by
     simp [mH,bN,write,iD,jS,b89,od]
   rw [one,d]
def rC (M:a6 g q) (A:d6 M) (w:J Z):J (Cmd g):=
 Cmd.right::((w.map (fun b=>Cmd.iQ (A.c5 b)))++List.replicate (w.length+1) .left)
lemma b38 (M:a6 g q) (A:d6 M) (w:J Z):ki M.c7 (rC M A w) (bN M A [] 0)=bN M A w 0:=by
 let c6:mH M.c7 .right (bN M A [] 0)=bN M A [] 1:=by
   simp [mH,bN,iD,write,jS,od]
 simp [rC,ki,List.foldl_cons,List.foldl_append,c6]
 change ki M.c7 (List.replicate (w.length+1) .left)
   (ki M.c7 (w.map (fun b=>Cmd.iQ (A.c5 b))) (bN M A [] (([]:J Z).length+1)))=_
 rw [c2l]
 simp
 simpa using c5l M A w 0 (w.length+1)
def b5c (M:a6 g q) (A:d6 M) (w:J Z):=lU M (rC M A w)
lemma b2n (M:a6 g q) (A:d6 M) (w:J Z):(∃t,eo (b5c M A w).2 t)↔a75 M (q2 M A w):=by
 let e:=bN M A [] 0
 let d:=rC M A w
 let N:=(lU M d).2
 let f8:config₀ N=e.c6 N:=by
   let m:N.c7=M.c7:=qS M d
   let b:N.blank=M.blank:=a47 M d
   let f:(fun j=>if j=0 then N.c7 else N.blank)=s8 M A []:=by
     funext j;cases j<;>simp [s8,m,b]
   simp [config₀,e,eS.c6,bN,f]
 exact (b4s N).symm.trans (f8▸(b5m M d e).trans (by
   rw [b38];rfl))
def iJ (P:a6 g q) (B:d6 P):=b5c P B (bQ P B)
lemma a73 (P : a6 g q) (B : d6 P) :
    M8.iN (ad (iJ P B).2) ↔ ¬nX P B :=
  (tM _).trans (not_congr ((fun (P : a6 g q) (B : d6 P) => b2n P B _) P B))
end
section
namespace E1
open D8 A8
def i2 (T:k4):Prop:=
 0 < T.length∧(∀u0∈T,u0.length=T.length∧∀a∈u0,a < T.length)∧
 ∀a b c,a < T.length→b < T.length→c < T.length→
  aV T (aV T a b) c=aV T a (aV T b c)
def vJ (T:k4):=∃u < T.length,∀i < T.length,aV T u i=i∧aV T i u=i
lemma a2y {A:Type} {X:aM} {M:q3 A} (p:iU X M):i2 (fp X)∧vJ (fp X):=by
 have fH (a b c:F X.size):X.mul (X.mul a b) c=X.mul a (X.mul b c):=by
   apply p.inj
   simp [p.pY,M.fH]
 refine⟨⟨by simpa using Nat.lt_of_le_of_lt (Nat.zero_le _) X.one.isLt,
   by simpa [matrix_length] using b18 X,?_⟩,?_⟩
 · intro a b c h m d
   let i:F X.size:=⟨a,by simpa using h⟩
   let j:F X.size:=⟨b,by simpa using m⟩
   let k:F X.size:=⟨c,by simpa using d⟩
   change aV _ (aV _ i j) k=aV _ i (aV _ j k)
   simp [ko]
   exact Φ Fin.val (fH i j k)
 · refine⟨X.one.val,by simp,?_⟩
   intro i o
   let j:F X.size:=⟨i,by simpa using o⟩
   change aV _ X.one j=j.val∧aV _ j X.one=j.val
   simp [ko]
   exact⟨Φ Fin.val (p.inj _ _ (by rw [p.pY,p.tQ,M.wE])),Φ Fin.val (p.inj _ _ (by rw [p.pY,p.tQ,M.wD]))⟩
def dE (T:k4) (f:ℕ→ℕ):ℕ→J ℕ→ℕ
 | a,[]=>f a
 | a,b::w=>aV T (f a) (dE T f b w)
def a1x (T:k4) (f:ℕ→ℕ):J ℕ→ℕ
 | []=>0
 | a::w=>dE T f a w
def c4 (T:k4) (u v:J ℕ):=∀f:ℕ→ℕ,(∀x,f x < T.length)→
 a1x T f u=a1x T f v
def iN (T:k4):=∃d9:J (J ℕ×J ℕ),
 (∀u v,(u,v)∈d9→u≠[]∧v≠[]∧c4 T u v)∧
 ∀u v,u≠[]→v≠[]→c4 T u v→m3 (fun a b=>(a,b)∈d9) u v
def s9 (X:aM) (f:ℕ→F X.size):ℕ→J ℕ→F X.size
 | x,[]=>f x
 | x,y::ys=>X.mul (f x) (s9 X f y ys)
lemma wg (X:aM) (f:ℕ→F X.size) (x w):dE (fp X) (fun a=>(f a).val) x w=(s9 X f x w).val:=by
 induction w generalizing x with
 | nil=>rfl
 | cons y h d=>exact (Φ (aV _ (f x).val) (d y)).trans (ko X _ _)
lemma jF {X:aM} {M:q3 A} (p:iU X M) (f:ℕ→F X.size) (x w):p.decode (s9 X f x w)=M.eval (fun a=>p.decode (f a)) (x::w):=by
 induction w generalizing x with
 | nil=>simp [s9,q3.eval,M.wD]
 | cons y h d=>
   change p.decode (X.mul _ _)=M.op _ _
   rw [p.pY,d]
lemma nC {X:aM} {M:q3 A} (p:iU X M) (u v) (k:u≠[]) (o:v≠[]):c4 (fp X) u v↔M.c4 u v:=by
 obtain⟨a,U,rfl⟩:=A13 k
 obtain⟨b,V,rfl⟩:=A13 o
 constructor
 · intro h g
   let f (i:ℕ):=Classical.choose (p.a9z (g i))
   let cT:=h (fun x=>(f x).val) (fun i=>by simp)
   change dE _ _ _ _=dE _ _ _ _ at cT
   rw [wg,wg] at cT
   let E:=Φ p.decode (A15 cT)
   rw [jF,jF] at E
   let m:(fun i=>p.decode (f i))=g:=funext fun i=>A00 (p.a9z (g i))
   simpa [m] using E
 · intro h g d
   let f (i:ℕ):F X.size:=⟨g i,by simpa using d i⟩
   change dE _ (fun i=>(f i).val) _ _=dE _ (fun i=>(f i).val) _ _
   rw [wg,wg]
   exact Φ Fin.val (p.inj _ _ ((jF p f a U).trans ((h (fun i=>p.decode (f i))).trans (jF p f b V).s)))
lemma a1c {X:aM} {M:q3 A} (p:iU X M):iN (fp X)↔M8.iN M:=by
 constructor<;>rintro⟨d9,sound,eC⟩<;>refine⟨d9,?_,?_⟩
 · intro u v m;obtain⟨a,b,s⟩:=sound u v m
   exact⟨a,b,(nC p u v a b).mp s⟩
 · intro u v a b s;exact eC u v a b ((nC p u v a b).mpr s)
 · intro u v m;obtain⟨a,b,s⟩:=sound u v m
   exact⟨a,b,(nC p u v a b).mpr s⟩
 · intro u v a b s;exact eC u v a b ((nC p u v a b).mp s)
end E1
end
section
open D8 A8
def aR (R : A0.eJ ℕ) (T : J ℕ) (b9 : A0.g7 R.r T) :
    q3 (A0.Q R T) where
  op := A0.mul R b9
  kJ := A0.j4 R T []
  fH := A0.mul_assoc R b9
  wE x := (A0.df R b9 x).1
  wD x := (A0.df R b9 x).2
end
section
namespace C2
variable {A B C : Type} [A41 A] [A41 B] [A41 C]
lemma filter' {f:A→J B} {p:A→B→Z} (h:O f) (d:Primrec₂ p):O (fun x=>(f x).filter (p x)):=B9.filter h d
lemma count' [A40 B]:Primrec₂ (fun (xs:J B) (a:B)=>xs.count a):=by
 let f:O (fun p:J B×B=>(p.1.filter (fun a=>a == p.2)).length):=
   S6 (filter' Δ ((Primrec.beq.c Θ A47).to₂))
 exact f.q (fun _=>by simp [List.count,List.countP_eq_length_filter])
lemma all' {f:A→J B} {p:A→B→Z} (k:O f) (d:Primrec₂ p):O (fun a=>(f a).all (p a)):=by
 let h:=A02 k A39 ((S2
     (d.c Δ A46) A45).to₂)
 apply h.q
 intro x
 generalize f x=l
 induction l with
 | nil=>rfl
 | cons a l m=>simp [m]
lemma mem' [A40 B]:PrimrecRel (fun (a:B) (xs:J B)=>a∈xs):=by
 let h:=Z2.c A37 (count'.c (Θ (α:=B) (β:=J B)) Δ)
 exact h.q (fun _=>by simp)
lemma e0' [A40 B]:O (@D8.e0 B _):=by
 let h:O (fun m:J B=>List.recOn (motive:=fun _=>J B) m ([]:J B) (fun a tail d=>
     if a∈tail then d else a::d)):=
   Primrec.list_rec X9 A43
     ((W6 (mem'.c A46 (Ω A45)) (Ξ A45) (S3 A46 (Ξ A45))).to₂)
 apply h.q
 intro m
 induction m with
 | nil=>rfl
 | cons a l o=>exact Φ (fun k=>if a∈l then k else a::k) o
lemma m2':Primrec₂ (@A9.g2 B):=B9.g2
abbrev iW:=W×Option (J (ℕ×ℕ))
def accept (r:ℕ) (w:W):Z:=
 decide (w=List.replicate r 0)||
  ((w.all (fun a=>decide (a=0∨a=1)))&&(w.all (fun a=>decide (w.count a≤r)))&&decide (0 < w.count 0)&&decide (0 < w.count 1)&&decide (w.count 0 < r∨w.count 1 < r))
lemma zF (r:ℕ) (w:W):accept r w=true↔w=B3.iB r∨B3.a8a r w:=by
 let b9:(∀a∈w,w.count a≤r)↔A0.g7 r w:=by
   constructor
   · intro h a
     by_cases m:a∈w
     · exact h a m
     · simp [U7.mpr m]
   · exact fun h a _=>h a
 simp [accept,B3.iB,B3.a8a,b9,and_assoc]
lemma accept':Primrec₂ accept:=by
 let F:=ℕ×W
 let m:O (fun z:F=>List.replicate z.1 0):=
   (V5 (X1.c Δ) (Primrec₂.const (0:ℕ))).q (fun z=>by simp [List.map_const'])
 let a5:O (fun z:F=>z.2.all (fun a=>decide (a=0∨a=1))):=
   all' Θ ((PrimrecPred.or (Ψ (Θ (α:=F) (β:=ℕ)) A37) (Ψ Θ A38)).d.to₂)
 let b9:O (fun z:F=>z.2.all (fun a=>decide (z.2.count a≤z.1))):=
   all' Θ ((Primrec.nat_le.c (count'.c A47 Θ) A48).d.to₂)
 let d:O (fun z:F=>z.2.count 0):=count'.c Θ A37
 let h:O (fun z:F=>z.2.count 1):=count'.c Θ A38
 let k:=T1 (Z2.c d Δ).d (Z2.c h Δ).d
 exact T1 (Ψ Θ m).d (S2 (S2 (S2 (S2 a5 b9) (Z2.c A37 d).d) (Z2.c A37 h).d) (k.q (fun _=>by simp)))
def o9 (r:ℕ):=(A9.g2 [0,1] (2*r)).filter (accept r)
lemma o9':O o9:=
 filter' (m2'.c (T8 [0,1]) (T0 (T8 2) X9)) accept'
lemma c5y (r:ℕ):(A3.u2 r).fq.map Subtype.val=o9 r:=by grind [W5,W3,List.attach_map_subtype_val,zF,A3.u2,A3.hT,o9,Y2]
lemma fT {X Y:Type} [A40 X] [A40 Y] (f:X→Y) (inj:Function.Injective f) (s:J X):(D8.e0 s).map f=D8.e0 (s.map f):=by induction s<;>grind [inj.eq_iff,D8.e0]
def u2 (r:ℕ):J iW:=
 (D8.e0 (A3.u2 r).fq).map (fun i=>(i.val,none))
lemma u2':O u2:=by
 let d:O (fun r=>(D8.e0 (o9 r)).map (fun w=>(w,(none:Option (J (ℕ×ℕ)))))):=
   V5 (e0'.c o9') ((Θ.pair A44).to₂)
 apply d.q
 intro r
 rw [←c5y,←fT Subtype.val Subtype.val_injective,W5]
 rfl
end C2
end
section
namespace H5
open D8 A8 B3
def tC (n:ℕ) (f:ℕ→ℕ→ℕ):k4:=
 (List.range n).map fun i=>(List.range n).map fun j=>f i j
def fl (T U:k4):k4:=
 let d:=U.length
 tC (T.length*d) (fun i j=>aV U (i%d) (j%d)+aV T (i/d) (j/d)*d)
def hV:k4:=[[0]]
def fd (d:J k4):k4:=d.foldr fl hV
def rp (i:F n) (j:F m):F (n*m):=⟨j.val+i.val*m,by
 let h:=A29 m i.isLt
 rw [Nat.succ_mul] at h
 let v:=j.isLt;omega⟩
def uH (d:0 < m) (k:F (n*m)):F n:=⟨k.val/m,(Nat.div_lt_iff_lt_mul d).mpr k.isLt⟩
def uC (d:0 < m) (k:F (n*m)):F m:=⟨k.val%m,A34 _ d⟩
lemma xX (d:0 < m) (i:F n) (j:F m):uH d (rp i j)=i:=by
 apply A15
 simp [uH,rp,Nat.add_mul_div_right _ _ d,Nat.div_eq_of_lt j.isLt]
lemma yE (d:0 < m) (i:F n) (j:F m):uC d (rp i j)=j:=by
 apply A15;simp [uC,rp,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
lemma a8h (d:0 < m) (k:F (n*m)):rp (uH d k) (uC d k)=k:=by
 apply A15
 change k.val%m+k.val/m*m=k.val
 rw [Nat.mul_comm (k.val/m) m,Nat.mod_add_div]
def k1 (Y:aM):0 < Y.size:=Nat.lt_of_le_of_lt (Nat.zero_le _) Y.one.isLt
def sD (X Y:aM):aM:=
 ⟨X.size*Y.size,rp X.one Y.one,fun i j=>rp (X.mul (uH (k1 Y) i) (uH (k1 Y) j)) (Y.mul (uC (k1 Y) i) (uC (k1 Y) j))⟩
def b3g {M : q3 A} {N : q3 B} {X Y} (p : iU X M) (q : iU Y N) :
    iU (sD X Y) (cY M N) where
  decode k := (p.decode (uH (k1 Y) k),q.decode (uC (k1 Y) k))
  inj i j eq := by
    let n7 : rp (uH (k1 Y) i) (uC (k1 Y) i) =
        rp (uH (k1 Y) j) (uC (k1 Y) j) := by rw [(p.inj _ _ (Φ Prod.fst eq)),(q.inj _ _ (Φ Prod.snd eq))]
    exact (a8h (k1 Y) i).s.trans
      (n7.trans (a8h (k1 Y) j))
  a9z := by
    rintro ⟨a,b⟩
    let ⟨i,h⟩ := p.a9z a; obtain ⟨j,d⟩ := q.a9z b
    exact ⟨rp i j,by simp [xX,yE,h,d]⟩
  tQ := by simp [sD,xX,yE,cY,p.tQ,q.tQ]
  pY := by intro i j; simp [sD,xX,yE,cY,p.pY,q.pY]
lemma a9l (X Y:aM):fl (fp X) (fp Y)=fp (sD X Y):=by
 apply A24 (by simp [fl,tC,sD])
 intro i m _
 let k:i < X.size*Y.size:=by simpa [fl,tC] using m
 let a:F (X.size*Y.size):=⟨i,k⟩
 apply A24 (by simp [fl,tC,fp,sD])
 intro j h _
 let d:j < X.size*Y.size:=by simpa [fl,tC,fp] using h
 let b:F (X.size*Y.size):=⟨j,d⟩
 let l:=ko X (uH (k1 Y) a) (uH (k1 Y) b)
 let r:=ko Y (uC (k1 Y) a) (uC (k1 Y) b)
 simp [uH,uC,a,b] at l r
 simp [fl,tC,matrix_length,List.getElem_map]
 rw [l,r]
 simp [fp,List.getElem_map,List.getElem_finRange]
 rfl
def b9q:aM:=⟨1,0,fun _ _=>0⟩
def b05 : q3 Unit where
  op _ _ := ()
  kJ := ()
  fH _ _ _ := rfl
  wE _ := rfl
  wD _ := rfl
def b2z : iU b9q b05 where
  decode _ := ()
  inj i j _ := A15 (by have a := i.isLt; have b := j.isLt; change i.val < 1 at a; change j.val < 1 at b; omega)
  a9z _ := ⟨⟨0,Nat.zero_lt_one⟩,rfl⟩
  tQ := rfl
  pY _ _ := rfl
def p7 (T:k4) (M:q3 A):=∃X,T=fp X∧Nonempty (iU X M)
lemma eh {M:q3 A} {N:q3 B} {T U} (a:p7 T M) (b:p7 U N):p7 (fl T U) (cY M N):=by
 obtain⟨X,rfl,⟨p⟩⟩:=a;obtain⟨Y,rfl,⟨q⟩⟩:=b
 exact⟨sD X Y,a9l _ _,⟨b3g p q⟩⟩
end H5
end
section
namespace K7
open A8 D8 E1
abbrev Term:=OMA.S_tarski_finite_basis_semigroups.Term
def dP:Term→W
 | .var i=>[i]
 | .mul s t=>dP s++dP t
lemma y6 (t):dP t≠[]:=by induction t<;>simp_all [dP]
def nV (x:ℕ):W→Term
 | []=>.var x
 | y::w=>.mul (.var x) (nV y w)
def u8:W→Term
 | []=>.var 0
 | x::xs=>nV x xs
@[simp] theorem flat_head (x:ℕ) (w:W):dP (nV x w)=x::w:=by
 induction w generalizing x with
 | nil=>rfl
 | cons y ys ih=>simp [nV,dP,ih]
lemma gz {w} (d:w≠[]):dP (u8 w)=w:=by
 cases w with | nil=>contradiction | cons x h=>exact flat_head _ _
def rg (f:ℕ→Term):Term→Term
 | .var i=>f i
 | .mul s t=>.mul (rg f s) (rg f t)
lemma b0c (f t):dP (rg f t)=(dP t).flatMap (fun i=>dP (f i)):=by
 induction t<;>simp_all [rg,dP]
inductive dK (G:Term→Term→Prop):Term→Term→Prop
 | refl (x):dK G x x
 | symm:dK G x y→dK G y x
 | trans:dK G x y→dK G y z→dK G x z
 | gen:G x y→dK G x y
 | mul:dK G x y→dK G z t→dK G (.mul x z) (.mul y t)
 | subst (f):dK G x y→dK G (rg f x) (rg f y)
 | fH (x y z):dK G (.mul (.mul x y) z) (.mul x (.mul y z))
lemma c0g (G a A b B):dK G (.mul (nV a A) (nV b B)) (nV a (A++b::B)):=by
 induction A generalizing a with
 | nil=>exact .refl _
 | cons x h d=>exact .trans (.fH _ _ _) (.mul (.refl _) (d x))
lemma b94 (G x):dK G x (u8 (dP x)):=by
 induction x with
 | var x=>exact .refl _
 | mul s t m k=>
   apply dK.trans (.mul m k)
   let ⟨a,A,h⟩:=A13 (y6 s)
   let ⟨b,B,d⟩:=A13 (y6 t)
   simp [dP,h,d,u8]
   exact c0g G a A b B
lemma c2g (G) {s t} (e:dP s=dP t):dK G s t:=
 (b94 G s).trans (e.symm▸(b94 G t).symm)
def jN (l r:W) (t:Term):Term:=
 let left:=if l=[] then t else .mul (u8 l) t
 if r=[] then left else .mul left (u8 r)
lemma b8y (l r t):dP (jN l r t)=l++dP t++r:=by grind [jN,dP,gz]
lemma b5l {G} (l r) {x y} (e:dK G x y):dK G (jN l r x) (jN l r y):=by
 by_cases a:l=[]<;>by_cases b:r=[]<;>simp [jN,a,b]<;>
   first | exact e | exact .mul (.refl _) e | exact .mul e (.refl _)
         | exact .mul (.mul (.refl _) e) (.refl _)
lemma a9u {G:W→W→Prop} {H} (d9:∀u v,G u v→dK H (u8 u) (u8 v)) {a b:W} (step:bG G a b):dK H (u8 a) (u8 b):=by
 obtain⟨u,v,l,r,h,k,y,z,o,rfl,rfl⟩:=step
 let f (i:ℕ):=u8 (h i)
 have d (w:W) (wn:w≠[]):dP (jN l r (rg f (u8 w)))=l++w.flatMap h++r:=by
   let x:=funext fun i=>gz (o i)
   rw [b8y,b0c,gz wn,x]
 have b0j (w:W) (wn:w≠[]):
     dK H (u8 (l++w.flatMap h++r)) (jN l r (rg f (u8 w))):=by
   let pos:l++w.flatMap h++r≠[]:=by rw [←d w wn];exact y6 _
   exact c2g H ((gz pos).trans (d w wn).symm)
 let b1:dK H (u8 u) (u8 v):=
   k.elim (fun m=>d9 _ _ m) (fun m=>(d9 _ _ m).symm)
 exact (b0j u y).trans ((b5l l r (.subst f b1)).trans (b0j v z).symm)
lemma a7d {G:W→W→Prop} {H} (d9:∀u v,G u v→dK H (u8 u) (u8 v)) {a b:W} (k3:m3 G a b):dK H (u8 a) (u8 b):=by
 induction k3 with
 | refl=>exact .refl _
 | aF _ e d=>exact d.trans (a9u d9 e)
lemma a80 {G:W→W→Prop} {H} (d9:∀u v,H u v→m3 G (dP u) (dP v)) {a b} (k3:dK H a b):m3 G (dP a) (dP b):=by
 induction k3 with
 | refl=>exact .refl _
 | symm _ d=>exact d.symm (fun e=>H4.zn e)
 | trans _ _ d h=>exact d.trans h
 | gen e=>exact d9 _ _ e
 | @mul x y z t _ _ d h=>
   exact (by simpa using D5.cr [] (dP z) d:
     m3 G (dP x++dP z) (dP y++dP z)).trans
     (by simpa [dP] using D5.cr (dP y) [] h)
 | subst f _ d=>
   simp [b0c]
   exact D5.eg _ (fun i=>y6 (f i)) d
 | fH x y z=>simp [dP,A0.m5.refl]
end K7
end
section
open D8 A8 A2
structure b8t (r:ℕ) (allow:r0→Prop) (ts:j3) where
 u2:pm (B3.j8 r)
 cQ:pm (C6.j8 r allow)
 q8:pm (C1.j8 r allow)
 m7:pm (C3.j8 r allow ts)
 r7:pm (C0.j8 r allow ts)
end
section
namespace P6
open D8 H5 A8 B3
lemma y0 {A B:Type} {M:q3 A} {N:q3 B} {T:k4} (d:p7 T M) (f:A→B) (inj:∀x y,f x=f y→x=y) (a9z:∀y,∃x,f x=y) (kJ:f M.kJ=N.kJ) (mul:∀x y,f (M.op x y)=N.op (f x) (f y)):p7 T N:=by
 obtain⟨X,rfl,⟨p⟩⟩:=d
 exact⟨X,rfl,⟨⟨fun i=>f (p.decode i),fun i j eq=>p.inj i j (inj _ _ eq),by
  intro y;obtain⟨x,rfl⟩:=a9z y;obtain⟨i,e⟩:=p.a9z x;exact⟨i,Φ f e⟩,
  (Φ f p.tQ).trans kJ,fun i j=>(Φ f (p.pY i j)).trans (mul _ _)⟩⟩⟩
abbrev lV {I:Type} (F:I→Type) (s:J I):=(i:I)→i∈s→F i
def nR {I : Type} {F : I → Type} (d : (i:I) → q3 (F i)) (s : J I) : q3 (lV F s) where
  op a b i h := (d i).op (a i h) (b i h)
  kJ i _ := (d i).kJ
  fH _ _ _ := funext (fun i => funext fun _ => (d i).fH ..)
  wE _ := funext fun i => funext fun _ => (d i).wE _
  wD _ := funext fun i => funext fun _ => (d i).wD _
def b2u {I : Type} {F : I → Type} (d : (i : I) → q3 (F i)) : q3 ((i : I) → F i) where
  op f g i := (d i).op (f i) (g i)
  kJ i := (d i).kJ
  fH _ _ _ := funext fun i => (d i).fH ..
  wE _ := funext fun i => (d i).wE _
  wD _ := funext fun i => (d i).wD _
def a4e {I:Type} [A40 I] {F:I→Type} (j:I) (s:J I) (v:F j×lV F s):lV F (j::s):=fun i h=>
 if eq:j=i then eq▸v.1 else v.2 i ((U4.mp h).resolve_left (V2 eq))
lemma c3a {I:Type} [A40 I] {F:I→Type} (j s) (d:j∉s) (u v:F j×lV F s) (e:a4e j s u=a4e j s v):u=v:=by
 apply A32
 · simpa [a4e] using Φ (fun f:lV F (j::s)=>f j U3) e
 · funext i h
   let k:j≠i:=fun eq=>d (eq▸h)
   simpa [a4e,k] using Φ (fun f:lV F (j::s)=>f i (U6 _ h)) e
lemma c18 {I:Type} [A40 I] {F:I→Type} (j s) (v:lV F (j::s)):∃u,a4e j s u=v:=by
 refine⟨(v j U3,fun i h=>v i (U6 _ h)),?_⟩
 funext i h
 by_cases eq:j=i
 · subst i;simp [a4e]
 · simp [a4e,eq]
lemma a45 {I : Type} [A40 I] {F : I → Type} (d : (i : I) → q3 (F i))
    (xT : I → k4) (m : ∀ i, p7 (xT i) (d i))
    (s : J I) (w : s.Nodup) : p7 (fd (s.map xT)) (nR d s) := by
  induction s with
  | nil =>
    let wv (_ : Unit) : lV F [] := fun _ h => nomatch h
    apply y0 (M:=b05) (f:=wv) ⟨b9q,rfl,⟨b2z⟩⟩
    · intro _ _ _; rfl
    · intro y; exact ⟨(),funext fun _ => funext fun h => nomatch h⟩
    · exact funext fun _ => funext fun h => nomatch h
    · intro _ _; exact funext fun _ => funext fun h => nomatch h
  | cons j s o =>
    let k := W1.mp w
    apply y0 (eh (m j) (o k.2)) (a4e j s)
      (c3a j s k.1) (c18 j s)
    · funext i h
      by_cases eq : j = i
      · subst i; simp [a4e,cY,nR]
      · simp [a4e,eq,cY,nR]
    · intro u v; funext i h
      by_cases eq : j = i
      · subst i; simp [a4e,cY,nR]
      · simp [a4e,eq,cY,nR]
lemma a22 {I : Type} [A40 I] {F : I → Type} (d : (i : I) → q3 (F i))
    (xT : I → k4) (h : ∀ i, p7 (xT i) (d i)) (s : J I)
    (k : s.Nodup) (all : ∀ i, i∈s) :
    p7 (fd (s.map xT)) (b2u d) := by
  apply y0 (a45 d xT h s k) (fun f i => f i (all i))
  · intro f g eq; exact funext fun i => funext fun _ => congrFun eq i
  · intro g; exact ⟨fun i _ => g i,rfl⟩
  · rfl
  · intro _ _; rfl
end P6
end
section
open D8 H5
variable {A : Type} [A41 A]
lemma aV' {T:A→k4} {i j:A→ℕ} (t:O T) (a:O i) (b:O j):O (fun x=>aV (T x) (i x) (j x)):=by
 exact S8 (Z4.c (S8 (Z4.c t a) A43) b) A37
lemma tC' {n:A→ℕ} {f:A→ℕ→ℕ→ℕ} (d:O n) (h:O (fun p:(A×ℕ)×ℕ=>f p.1.1 p.1.2 p.2)):O fun x=>tC (n x) (f x):=by
 exact V5 (X1.c d)
  (V0 (V5 (X1.c (d.c Δ)) h.to₂))
lemma fl':Primrec₂ fl:=by
 apply V0
 apply tC' (T0 (S6 Δ) (S6 Θ))
 let Src:=((k4×k4)×ℕ)×ℕ
 let l:O (fun a:Src=>a.1.1.1):=Ω A48
 let r:O (fun a:Src=>a.1.1.2):=Ξ A48
 let d:=S6 r
 let i:O (fun a:Src=>a.1.2):=Ξ Δ
 let j:O (fun a:Src=>a.2):=Θ
 exact S5 (aV' r (A27.c i d) (A27.c j d))
   (T0 (aV' l (A35.c i d) (A35.c j d)) d)
lemma fd':O fd:=by
 exact A02 (h:=fun (_:J k4) (p:k4×k4)=>fl p.1 p.2) (X9 (α:=J k4)) (T8 H5.hV)
  (V0 (fl'.c A46 A45))
end
section
namespace K2
open K7 A8 D8 E1
def eval (T:k4) (f:ℕ→ℕ):Term→ℕ
 | .var x=>f x
 | .mul s t=>aV T (eval T f s) (eval T f t)
def ie (T:k4) (s t:Term):=
 ∀f:ℕ→ℕ,(∀x,f x < T.length)→eval T f s=eval T f t
def b2d (T:k4):=∃d9:J (Term×Term),
 (∀s t,(s,t)∈d9→ie T s t)∧
 ∀s t,ie T s t→dK (fun x y=>(x,y)∈d9) s t
lemma b6f {T:k4} (o6:i2 T) {i j} (d:i < T.length) (h:j < T.length):aV T i j < T.length:=by
 let u0:=o6.2.1 T[i] (List.getElem_mem d)
 let bound:=u0.1.symm▸h
 simpa [aV,Y8 d,Y8 bound] using (u0.2 T[i][j] (List.getElem_mem bound))
lemma b71 {T:k4} (o6:i2 T) {f} (d:∀i,f i < T.length) (a w):dE T f a w < T.length:=by
 induction w generalizing a with
 | nil=>exact d a
 | cons b k h=>exact b6f o6 (d a) (h b)
lemma b6a {T:k4} (o6:i2 T) {f} (d:∀i,f i < T.length) (a A b B):dE T f a (A++b::B)=aV T (dE T f a A) (dE T f b B):=by
 induction A generalizing a with
 | nil=>rfl
 | cons x h k=>
   simp [dE,k]
   exact (o6.2.2 _ _ _ (d a) (b71 o6 d x h) (b71 o6 d b B)).s
lemma wb {T:k4} (o6:i2 T) {f} (d:∀i,f i < T.length) (s):eval T f s=a1x T f (dP s):=by
 induction s with
 | var x=>rfl
 | mul s t m k=>
   simp [eval,dP,m,k]
   let ⟨a,A,e⟩:=A13 (y6 s)
   let ⟨b,B,h⟩:=A13 (y6 t)
   rw [e,h]
   exact (b6a o6 d a A b B).s
lemma rF {T} (o6:i2 T) (s t:Term):ie T s t↔c4 T (dP s) (dP t):=by
 constructor<;>intro h f d
 · exact (wb o6 d s).s.trans ((h f d).trans (wb o6 d t))
 · exact (wb o6 d s).trans ((h f d).trans (wb o6 d t).s)
lemma c1t {d9:J (W×W)} {u v:W} (m:(u,v)∈d9) (d:u≠[]) (h:v≠[]):m3 (fun a b=>(a,b)∈d9) u v:=
 .aF (.refl u) ⟨u,v,[],[],fun i=>[i],.inl m,d,h,by simp,by simp,by simp⟩
lemma a3y {T:k4} (o6:i2 T):b2d T↔iN T:=by
 constructor
 · rintro⟨terms,sound,eC⟩
   let m2:=terms.map (fun p=>(dP p.1,dP p.2))
   refine⟨m2,?_,?_⟩
   · intro u v m
     obtain⟨⟨s,t⟩,mem,e⟩:=U2.mp m
     cases e
     exact⟨y6 _,y6 _,(rF o6 _ _).mp (sound _ _ mem)⟩
   · intro u v k o h
     let b3:ie T (u8 u) (u8 v):=
       (rF o6 _ _).mpr (by simpa [gz k,gz o] using h)
     let d:=a80 (G:=fun x y=>(x,y)∈m2)
       (fun s t m=>c1t (W4 m) (y6 s) (y6 t))
       (eC _ _ b3)
     simpa [gz k,gz o] using d
 · rintro⟨m2,sound,eC⟩
   let terms:=m2.map (fun p=>(u8 p.1,u8 p.2))
   refine⟨terms,?_,?_⟩
   · intro s t m
     obtain⟨⟨u,v⟩,mem,e⟩:=U2.mp m
     cases e
     let ⟨k,o,h⟩:=sound _ _ mem
     apply (rF o6 _ _).mpr
     simpa [gz k,gz o] using h
   · intro s t h
     let k3:=a7d (H:=fun x y=>(x,y)∈terms)
       (fun _ _ m=>dK.gen (W4 m)) (eC _ _ (y6 s) (y6 t) ((rF o6 _ _).mp h))
     exact (b94 _ s).trans (k3.trans (b94 _ t).symm)
end K2
end
section
open D8 B0 A8
open B5 C8 B8
def dD {I:Type} [A40 I] (c:A3.aQ I):pm I:=
 ⟨inferInstance,c.fq,c.mem⟩
def fU {n} (M : b2 n) : b8t (p6 n+16) (d3 M) (e7 n) where
  u2 := dD (A3.u2 _)
  cQ := dD (A3.cQ _ M)
  q8 := dD (A3.q8 (by omega) M)
  m7 := dD (A3.m7 (by omega) M)
  r7 := dD (A3.r7 (by omega) M)
end
section
namespace J6
open A0 F6 D8
abbrev dm:=Option W
def fE (d:dm→dm→Z):J dm→J dm
 | []=>[]
 | a::xs=>if xs.any (d a) then fE d xs else a::fE d xs
def j1 (e:W→W→Z) (T:W):=
 fE (a71 e T) (none::(m2 T).map some)
def aS (e:W→W→Z) (T:W) (x:dm):=
 (j1 e T).findIdx fun y=>a71 e T x y
def l7 (e:W→W→Z) (T:W):=
 (j1 e T).map fun a=>(j1 e T).map fun b=>aS e T (fj a b)
lemma n7 (R:eJ ℕ) (e) (i9:∀u v,e u v=true↔R.step u v) (T a b):a71 e T a b=true↔tH R T a=tH R T b:=
 (a5g R e i9 T a b).trans ⟨fun h=>Quotient.sound (s:=b7s R T) h,fun h=>Quotient.exact h⟩
lemma fT (R:eJ ℕ) (e) (i9:∀u v,e u v=true↔R.step u v) (T) (d:J dm):(fE (a71 e T) d).map (tH R T)=@e0 (Q R T) (F6.b3r R e i9 T) (d.map (tH R T)):=by
 letI:=F6.b3r R e i9 T
 induction d with
 | nil=>rfl
 | cons a d m=>
   let gS:d.any (a71 e T a)=true↔tH R T a∈d.map (tH R T):=by
     simp [U2,n7 R e i9]
     exact exists_congr fun x=>and_congr_right fun _=>eq_comm
   by_cases k:tH R T a∈d.map (tH R T)
   · simp [fE,e0,k,gS.mpr k,m]
   · grind [fE,e0]
lemma a7o (R:eJ ℕ) (e) (i9:∀u v,e u v=true↔R.step u v) (T):(j1 e T).map (tH R T)=@e0 _ (F6.b3r R e i9 T) (A9.a56 R T):=by
 let n7:(none::(m2 T).map some).map (tH R T)=A9.a56 R T:=by
   simp
   rfl
 rw [←n7]
 exact fT R e i9 T (none::(m2 T).map some)
lemma a6e (R:eJ ℕ) (e:W→W→Z) (i9:∀u v,e u v=true↔R.step u v) (T:W) (q:Q R T):q∈(j1 e T).map (tH R T):=by
 letI:=F6.b3r R e i9 T
 rw [a7o R e i9]
 exact (sd _ _).mpr (A9.qj R T q)
lemma b33 (R:eJ ℕ) (e:W→W→Z) (i9:∀u v,e u v=true↔R.step u v) (T:W):((j1 e T).map (tH R T)).Nodup:=by
 letI:=F6.b3r R e i9 T
 rw [a7o R e i9]
 exact vq _
def dO (R:eJ ℕ) (e:W→W→Z) (i9:∀u v,e u v=true↔R.step u v) (T:W) (x:dm):F (j1 e T).length:=
 ⟨aS e T x,by
   apply List.findIdx_lt_length_of_exists
   let ⟨y,d,eq⟩:=U2.mp (a6e R e i9 T (tH R T x))
   exact⟨y,d,(n7 R e i9 T ..).mpr eq.s⟩⟩
lemma xg (R:eJ ℕ) (e) (i9:∀u v,e u v=true↔R.step u v) (T x):tH R T ((j1 e T).get (dO R e i9 T x))=tH R T x:=by
 apply ((n7 R e i9 T ..).mp _).symm
 exact List.findIdx_getElem (w:=(dO R e i9 T x).isLt)
def ops (R : eJ ℕ) (e : W → W → Z) (i9 : ∀ u v,e u v = true ↔ R.step u v) (T : W) : aM where
  size := (j1 e T).length
  one := dO R e i9 T (some [])
  mul i j := dO R e i9 T (fj ((j1 e T).get i) ((j1 e T).get j))
def b1h (R : eJ ℕ) (e : W → W → Z) (i9 : ∀ u v,e u v = true ↔ R.step u v) (T : W) (b9 : g7 R.r T) : iU (ops R e i9 T) (aR R T b9) where
  decode i := tH R T ((j1 e T).get i)
  tQ := xg R e i9 T (some [])
  pY i j := xg R e i9 T _
  inj i j eq := by
    apply A15
    let d := (j1 e T).map (tH R T)
    let m : i.val < d.length := by simpa [d,A36] using (show i.val < (j1 e T).length from i.isLt)
    let x : j.val < d.length := by simpa [d,A36] using (show j.val < (j1 e T).length from j.isLt)
    apply (List.getElem?_inj (l := d) m (b33 R e i9 T)).mp
    rw [Y8 m,Y8 x]
    dsimp only [d]
    rw [List.getElem_map, List.getElem_map]
    exact Φ some eq
  a9z a := by
    let ⟨v,w,h⟩ := U2.mp (a6e R e i9 T a)
    let ⟨i,o,k⟩ := List.getElem_of_mem w
    exact ⟨⟨i,o⟩,(Φ (tH R T) k).trans h⟩
lemma b3u (d:J α) (f:α→β):(List.finRange d.length).map (fun i=>f (d.get i))=d.map f:=by
 apply A24
 · simp
 · intro i k h;simp
lemma c0p (R:eJ ℕ) (e:W→W→Z) (i9:∀u v,e u v=true↔R.step u v) (T:W):fp (ops R e i9 T)=l7 e T:=by
 unfold fp l7 ops
 change (List.finRange (j1 e T).length).map (fun i=>(List.finRange (j1 e T).length).map (fun j=>aS e T (fj ((j1 e T).get i) ((j1 e T).get j))))=_
 let n:=j1 e T
 let u0 (a:dm):=n.map fun b=>aS e T (fj a b)
 have d (i:F n.length):(List.finRange n.length).map
     (fun j=>aS e T (fj (n.get i) (n.get j)))=u0 (n.get i):=
   b3u n (fun b=>aS e T (fj (n.get i) b))
 exact (X3 (fun i _=>d i)).trans (b3u n u0)
end J6
end
section
namespace D9
open D8 H5 P6
open B0 A8 A0
abbrev iW:=J ℕ×Option (J (ℕ×ℕ))
structure zZ where
 r:ℕ
 k2:J (J Z)
 u2:J iW
 m7:J iW
 r7:J iW
 cQ:J iW
 q8:J iW
def a0f (r:ℕ) (k2:J (J Z)) (s7:Option (J (ℕ×ℕ))):J ℕ→J ℕ→Z:=match s7 with
 | none=>fun _ _=>false
 | some dx=>F0.b0r r k2 (fun a b=>decide ((a,b)∈dx))
def aY (r:ℕ) (k2:J (J Z)) (s:iW):=
 J6.l7 (a0f r k2 s.2) s.1
def jE (p:zZ):k4:=
 let group:=fun (d:J iW)=>fd (d.map (aY p.r p.k2))
 fl (group p.u2)
   (fl (fl (group p.m7) (group p.r7)) (fl (group p.cQ) (group p.q8)))
def a5 {I:Type} (c:pm I) (l4:I→iW):=
 letI:=c.eq
 (e0 c.c31).map l4
def a7h (i:B3.j8 r):iW:=(i.val,none)
def rT (i:C1.j8 r allow):iW:=(i.T,none)
def zi (i:C6.j8 r allow):iW:=(i.T,if i.xv then some [] else none)
def a57 (i : C3.j8 r allow ts) : iW := (i.T,some [(i.a.val,i.b.val)])
def yQ (i : C0.j8 r allow ts) : iW :=
  (i.T,some [(i.a.val,i.b.val),(i.c.val,i.d.val)])
def jX {n} (M : b2 n) : zZ :=
  let C := fU M
  ⟨p6 n+16,A3.k2 M,a5 C.u2 a7h,a5 C.m7 a57,
    a5 C.r7 yQ,a5 C.cQ zi,a5 C.q8 rT⟩
lemma a3j (R:eJ ℕ) (e) (i9:∀a b,e a b=true↔R.step a b) (T b9):p7 (J6.l7 e T) (aR R T b9):=
 ⟨J6.ops R e i9 T,(J6.c0p R e i9 T).s,⟨J6.b1h R e i9 T b9⟩⟩
lemma o9 (r k2 T b9) :
    p7 (aY r k2 (T,none)) (aR (B3.o9 r) T b9) :=
  a3j _ _ (fun _ _ => by simp [B3.o9,a0f]) T b9
lemma cW {n} (M : b2 n) (r : ℕ) (T : J ℕ) (dx : J (ℕ×ℕ))
    (a1 : ℕ → ℕ → Prop) (n7 : ∀ x y, (x,y)∈dx ↔ a1 x y) (b9 : g7 r T) :
    p7 (aY r (A3.k2 M) (T,some dx))
      (aR (A9.d9 r (d3 M) a1) T b9) := by
  apply a3j
  exact F0.c48 (fun _ => A3.cL (M:=M))
    (fun x y => (Iff.of_eq (U9)).trans (n7 x y)) r
lemma group {I:Type} {F:I→Type} (M:(i:I)→q3 (F i)) (C:pm I) (l4:I→iW) (r k2) (d:∀i,p7 (aY r k2 (l4 i)) (M i)):p7 (fd ((a5 C l4).map (aY r k2))) (b2u M):=by
 letI:=C.eq
 simpa [a5,W5,W3] using
  a22 M (fun i=>aY r k2 (l4 i)) d (e0 C.c31)
   (vq _) (fun i=>(sd ..).mpr (C.all i))
lemma a9x {n} (M:b2 n) (r:ℕ) (i:C6.j8 r (d3 M)):p7 (aY r (A3.k2 M) (zi i)) (aR i.R i.T i.bound):=by
 rcases i with ⟨d,xv,b9,zF⟩
 cases xv with
 | false=>exact o9 r (A3.k2 M) _ b9
 | true=>exact cW M r _ [] c9 (by simp [c9]) b9
lemma ux {n} (M : b2 n) :
    p7 (jE (jX M)) (M8.yu M) := by
  let r := p6 n+16
  let L := A3.k2 M
  let C := fU M
  let d : p7 (fd ((a5 C.u2 a7h).map (aY r L)))
      (B3.k7 r) :=
    group (fun i : B3.j8 r => aR _ _ i.b9) C.u2 a7h _ _
      (fun i => o9 r L i.val i.b9)
  let q8 : p7 (fd ((a5 C.q8 rT).map (aY r L)))
      (C1.k7 r (d3 M)) :=
    group (fun i : C1.j8 r (d3 M) => aR (B3.o9 r) i.T i.b9)
      C.q8 rT _ _ (fun i => o9 r L i.T i.b9)
  let b8k : p7 (fd ((a5 C.m7 a57).map (aY r L)))
      (C3.k7 r (d3 M) (e7 n)) :=
    group (fun i : C3.j8 r (d3 M) (e7 n) => aR i.R i.T i.b9)
      C.m7 a57 _ _ (fun i => cW M r i.T _ _ (by intros; simp [dt]) i.b9)
  let iM : p7 (fd ((a5 C.r7 yQ).map (aY r L)))
      (C0.k7 r (d3 M) (e7 n)) :=
    group (fun i : C0.j8 r (d3 M) (e7 n) => aR i.R i.T i.b9)
      C.r7 yQ _ _ (fun i => cW M r i.T _ _ (by intros; simp [C0.s7]) i.b9)
  let cQ : p7 (fd ((a5 C.cQ zi).map (aY r L)))
      (C6.i5 r (d3 M)) :=
    group (fun i : C6.j8 r (d3 M) => aR i.R i.T i.bound)
      C.cQ zi r L (a9x M r)
  let vp := eh d (eh (eh b8k iM)
    (eh cQ q8))
  dsimp only [jE,jX,M8.yu,i5,ai]
  exact vp
end D9
end
section
namespace R7
open F6 B9
open J6 (fE j1 aS l7)
variable {A B : Type} [A41 A] [A41 B]
lemma e0 {r:A→dm→dm→Z} (v:O fun p:A×(dm×dm)=>r p.1 p.2.1 p.2.2) {l:A→J dm} (u:O l):O fun a=>fE (r a) (l a):=by
 let h (a:A) (s:dm×J dm×J dm):=
   if s.2.1.any (r a s.1) then s.2.2 else s.1::s.2.2
 let o:Primrec₂ h:=by
   apply V0
   apply W6
   · change PrimrecPred (fun p:A×(dm×J dm×J dm)=>(p.2.2.1.any (r p.1 p.2.1))=true)
     let any:=oH (A:=A×(dm×J dm×J dm)) (B:=dm) (Ω A45)
       ((v.c (W8 A48 (W8 (Ω A47) Θ))).to₂)
     exact Ψ any A39
   · exact Ξ A45
   · exact S3 A46 (Ξ A45)
 apply (Primrec.list_rec u A43 o).q
 intro a
 induction l a with
 | nil=>rfl
 | cons x k m=>
   exact Φ (fun d=>h a (x,k,d)) m
lemma a6z {e:A→W→W→Z} (h:O (fun x:A×(W×W)=>e x.1 x.2.1 x.2.2)) {t:A→W} (d:O t):O fun a=>j1 (e a) (t a):=by
 apply e0 (r:=fun a=>a71 (e a) (t a))
 · exact oy (A:=A×(dm×dm)) (e:=fun p=>e p.1)
     (h.c (W8 A48 Θ))
     (d.c Δ) A46 A45
 · exact S3 A44
     (V5 (kq.c d) (Primrec.option_some.comp₂ Primrec₂.right))
lemma c42 {e:A→W→W→Z} (d:O (fun x:A×(W×W)=>e x.1 x.2.1 x.2.2)) {t:A→W} {v:A→dm} (h:O t) (k:O v):O fun a=>aS (e a) (t a) (v a):=by
 apply Primrec.list_findIdx (a6z d h)
 exact (oy (A:=A×dm) (e:=fun p=>e p.1) (d.c (W8 A48 Θ)) (h.c Δ) (k.c Δ) Θ).to₂
lemma c5p:Primrec₂ (fun x y:dm=>(show dm from @A0.fj ℕ x y)):=by
 let f (p:dm×dm) (u:W):=p.2.map (fun v=>u++v)
 let d:Primrec₂ f:=V0 <|
   Primrec.option_map A47
     ((S4 A47 Θ).to₂)
 apply (Primrec.option_bind (Δ (α:=dm) (β:=dm)) d).q
 rintro⟨x,y⟩
 cases x<;>cases y<;>rfl
lemma b21 {e:A→W→W→Z} (d:O (fun x:A×(W×W)=>e x.1 x.2.1 x.2.2)) {t:A→W} (h:O t):O fun a=>l7 (e a) (t a):=by
 apply V5 (a6z d h)
 apply V0
 apply V5 ((a6z d h).c Δ)
 apply V0
 exact c42 (A:=(A×dm)×dm) (e:=fun p=>e p.1.1)
  (d.c (W8 (Ω A48) Θ))
  (h.c A48)
  (c5p.c A47 Θ)
end R7
end
section
namespace E9
open B8 D2 B5 K4
abbrev dm:=ℕ×ℕ×ℕ×ℕ×ℕ×J ℕ
abbrev g (m:dm):=m.1
abbrev q (m:dm):=m.2.1
abbrev c7 (m:dm):=m.2.2.1
abbrev blank (m:dm):=m.2.2.2.1
abbrev c6 (m:dm):=m.2.2.2.2.1
abbrev ga (m:dm):=m.2.2.2.2.2
def vP (l:J ℕ):=(l.getD 0 0+1)::l.tail
def dY (bits:J Z):J ℕ:=
 bits.foldr (fun b l=>bif b then vP l else 0::l) []
lemma b5t (n b):dY (tT n++b)=n::dY b:=by
 induction n with
 | zero=>rfl
 | succ n d=>
   change vP (dY (tT n++b))=_
   rw [d];rfl
lemma c1w (d:J ℕ) (b):dY (d.flatMap tT++b)=d++dY b:=by induction d<;>grind [U0,T7,b5t,X0]
def pD (M:a6 g0 q0):=(b50 M).l7.toList.flatMap (fun u0=>u0.toList.map (dh g0))
def data (M:a6 g0 q0):dm:=(g0,q0,M.c7.val,M.blank.val,M.c6.val,pD M)
lemma b0d (M:a6 g0 q0) (A:d6 M):dY (bQ M A)=(A.c5 false).val::(A.c5 true).val::g0::q0::M.c7.val::M.blank.val::M.c6.val::pD M:=by
 let d:dY []=[]:=rfl
 let h:=c1w (b50 M).numerals []
 grind [bQ,T7,b5t,Code.bits,Code.numerals,b50,pD]
def xT (w:J ℕ):dm:=(w.getD 2 0,w.getD 3 0,w.getD 4 0,w.getD 5 0,w.getD 6 0,w.drop 7)
lemma c36 (M:a6 g0 q0) (A:d6 M):xT (dY (bQ M A))=data M:=by rw [b0d];rfl
def yF (a b:ℕ) (w:J Z):=
 0::(w.map (fun x=>(bif x then b else a)+2)++List.replicate (w.length+1) 1)
def fZ:Cmd g0→ℕ
 | .right=>0
 | .left=>1
 | .iQ v=>v.val+2
lemma b3w (M:a6 g0 q0) (A:d6 M) (w:J Z):yF (A.c5 false).val (A.c5 true).val w=(rC M A w).map fZ:=by simp_all [yF,rC,List.map_replicate,fZ]
def de (c m a:ℕ):=if c < 2∨a=m∨c-2=m then a else c-2
def aI (c m a:ℕ):=if c=1 then (if a=m then 1 else 0) else 2
def uL (g z a d:ℕ):=1+3*(g*z+a)+d
def vV (c:ℕ) (m:dm):dm:=
 (g m,q m+1,c7 m,blank m,q m,ga m++(List.range (g m)).map fun a=>uL (g m) (c6 m) (de c (c7 m) a) (aI c (c7 m) a))
def qr (bits:J Z):=
 let l:=dY bits
 (yF (l.getD 0 0) (l.getD 1 0) bits).foldr vV (xT l)
end E9
end
section
namespace B6
open B0
abbrev o7:=ℕ×J Z×ℕ×ℕ×ℕ×J (Option ℕ)
def size (D:o7):=D.1
def c7 (D:o7) (c:ℕ):=D.2.1[c]?.getD false
def f8 (D:o7) (left:Z):=if left then D.2.2.2.1 else D.2.2.1
def accept (D:o7):=D.2.2.2.2.1
def b1z (n l c r:ℕ):=(l*n+c)*(n+1)+r
def update (D:o7) (l c r:ℕ):Option ℕ:=
 D.2.2.2.2.2[b1z D.1 l c r]?.getD none
structure xG (D:o7) {n} (M:b2 n):Prop where
 dim:size D=n
 s7:∀c,c7 D c.val=M.c7 c
 c6:∀b,f8 D b=(M.f8 b).val
 c37:accept D=M.accept.val
 step:∀l c r,update D (s0 l) c.val (s0 r)=(M.next l c r).map Fin.val
end B6
end
section
namespace J7
open D9
abbrev kR:=J (J Z)
abbrev a6m:=J (ℕ×ℕ)
abbrev a7a:=ℕ×kR×J iW×J iW×J iW×J iW×J iW
def wc (x:a7a):zZ:=
 ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2⟩
def a0z (p:zZ):a7a:=
 (p.r,p.k2,p.u2,p.m7,p.r7,p.cQ,p.q8)
lemma c6f (p:zZ):wc (a0z p)=p:=rfl
variable {A : Type} [A41 A]
lemma move {r:A→ℕ} {k2:A→kR} {a1:A→Option a6m} {u v:A→W} (w:O r) (z:O k2) (k:O a1) (d:O u) (o:O v):O fun a=>a0f (r a) (k2 a) (a1 a) (u a) (v a):=by
 let h (a:A) (ps:a6m):=
   F0.b0r (r a) (k2 a) (fun x y=>decide ((x,y)∈ps)) (u a) (v a)
 let m:Primrec₂ h:=V0 (L1.b3v (w.c Δ)
   (z.c Δ) Θ (d.c Δ) (o.c Δ))
 exact (A33 k A42 m).q (fun a=>by
   cases e:a1 a<;>simp [a0f,h])
lemma sG {r:A→ℕ} {k2:A→kR} {s:A→iW} (h:O r) (k:O k2) (d:O s):O fun a=>aY (r a) (k2 a) (s a):=by
 apply R7.b21 (e:=fun a=>a0f (r a) (k2 a) (s a).2)
 · exact move (h.c Δ) (k.c Δ) ((Ξ d).c Δ)
     A46 A45
 · exact Ω d
lemma group {r:A→ℕ} {k2:A→kR} {s:A→J iW} (d:O r) (h:O k2) (k:O s):O fun a=>H5.fd ((s a).map (aY (r a) (k2 a))):=
 fd'.c (V5 k (V0 (sG (d.c Δ) (h.c Δ) Θ)))
lemma jE:O fun x:a7a=>D9.jE (wc x):=by
 let r:O fun x:a7a=>x.1:=Δ
 let s:=Θ (α:=ℕ) (β:=kR×J iW×J iW×J iW×J iW×J iW)
 let k2:=Ω s
 let k:=Ξ s
 let h:=Ξ k
 let d:=Ξ h
 let m:=Ξ d
 exact fl'.c (group r k2 (Ω k))
   (fl'.c (fl'.c (group r k2 (Ω h)) (group r k2 (Ω d))) (fl'.c (group r k2 (Ω m)) (group r k2 (Ξ m))))
end J7
end
section
namespace E9
open B8 D2 B5 K4
lemma b22 {α:Type} (f:F n→α):(Vector.ofFn f).toList=(List.finRange n).map f:=by
 apply A24 (by simp)
 intro i h d
 simp [Vector.toList_ofFn]
def u0 (M:a6 g0 q0) (z:F q0):=
 (List.finRange g0).map (fun a=>dh g0 (M.l5 z a))
lemma a16 (M:a6 g0 q0):pD M=(List.finRange q0).flatMap (u0 M):=by
 simp [pD,b50,b22,List.flatMap_map,W3]
 rfl
lemma c5e (n):List.range n=(List.finRange n).map Fin.val:=by
 apply A24 (by simp);intros;simp
lemma b97 (d) (m a:F g0):de (fZ d) m.val a.val=(write m d a).val:=by
 cases d with
 | right=>simp [de,fZ,write]
 | left=>simp [de,fZ,write]
 | iQ v=>
   simp [de,fZ,write]
   by_cases h:a=m<;>by_cases ev:v=m<;>simp_all [Fin.ext_iff]
lemma b3t (d) (m a:F g0):aI (fZ d) m.val a.val=bL (iD m d a):=by cases d<;>grind [aI,fZ,iD,bL,Fin.ext_iff]
lemma b8b (i:Option (wZ (F g0) (F q0))):dh g0 (i.map vR)=dh g0 i:=by cases i<;>rfl
lemma c0x (M : a6 g0 q0) (c : Cmd g0) :
    vV (fZ c) (data M) = data (push M c) := by
  have h (s : F q0) : u0 (push M c) s.castSucc = u0 M s := by
    unfold u0; apply X3
    intro a _
    change dh _ ((push M c).l5 (K4.iL s) a) = _
    rw [a5h,b8b]
  let iH : u0 (push M c) (Fin.last q0)=
      (List.range g0).map (fun a => uL g0 M.c6.val (de (fZ c) M.c7.val a)
        (aI (fZ c) M.c7.val a)) := by
    unfold u0
    rw [c5e]; simp only [W5,W3]
    apply X3; intro a _
    change dh _ ((push M c).l5 (head q0) a) = _
    rw [a5q,b97,b3t]; rfl
  let d : pD (push M c) = pD M++
      (List.range g0).map (fun a => uL g0 M.c6.val (de (fZ c) M.c7.val a)
        (aI (fZ c) M.c7.val a)) := by
    rw [a16,a16,List.finRange_succ_last]
    simp [List.flatMap_map,h,iH]
  exact Φ (fun k => (g0,q0+1,M.c7.val,M.blank.val,q0,k)) d.s
lemma b1x (M:a6 g0 q0) (d:J (Cmd g0)):(d.map fZ).foldr vV (data M)=data (lU M d).2:=by induction d<;>grind [X4,List.foldr_cons,c0x,lU]
lemma b8l (M:a6 g0 q0) (A:d6 M):qr (bQ M A)=data (iJ M A).2:=by
 dsimp only [qr]
 rw [c36]
 rw [(b0d M A)]
 change (yF (A.c5 false).val (A.c5 true).val (bQ M A)).foldr vV (data M)=_
 rw [b3w,b1x]
 rfl
end E9
end
section
namespace G3
open D8 E1 K7 K2
inductive p9 (G:Term→Term→Prop):Term→Term→Prop
 | refl (x):p9 G x x
 | symm:p9 G x y→p9 G y x
 | trans:p9 G x y→p9 G y z→p9 G x z
 | gen:G x y→p9 G x y
 | mul:p9 G x y→p9 G z t→p9 G (.mul x z) (.mul y t)
 | subst (f):p9 G x y→p9 G (rg f x) (rg f y)
def rm:Term×Term:=
 (.mul (.mul (.var 0) (.var 1)) (.var 2),.mul (.var 0) (.mul (.var 1) (.var 2)))
def ue (T:k4):=∃d9:J (Term×Term),
 (∀u v,(u,v)∈d9→ie T u v)∧
 ∀u v,ie T u v→p9 (fun x y=>(x,y)∈d9) u v
lemma c5q {G u v} (p:p9 G u v):dK G u v:=by
 induction p with
 | refl=>exact .refl _
 | symm _ d=>exact .symm d
 | trans _ _ d h=>exact .trans d h
 | gen m=>exact .gen m
 | mul _ _ d h=>exact .mul d h
 | subst f _ d=>exact .subst f d
lemma a6t (k) {u v} (p:dK (fun x y=>(x,y)∈k) u v):p9 (fun x y=>(x,y)∈rm::k) u v:=by
 induction p with
 | refl=>exact .refl _
 | symm _ d=>exact .symm d
 | trans _ _ d h=>exact .trans d h
 | gen m=>exact .gen (U6 _ m)
 | mul _ _ d h=>exact .mul d h
 | subst f _ d=>exact .subst f d
 | fH x y z=>
   let f (i:ℕ):=if i=0 then x else if i=1 then y else z
   let o:p9 (fun s t=>(s,t)∈rm::k) rm.1 rm.2:=.gen U3
   exact .subst f o
lemma a1c {T} (o6:i2 T):ue T↔E1.iN T:=by
 rw [←a3y o6]
 constructor
 · rintro⟨k,s,all⟩;exact⟨k,s,fun u v h=>c5q (all u v h)⟩
 · rintro⟨k,s,all⟩
   refine⟨rm::k,?_,fun u v h=>a6t k (all u v h)⟩
   intro u v mem
   rcases U4.mp mem with first|iL
   · cases first
     intro f d
     exact o6.2.2 (f 0) (f 1) (f 2) (d 0) (d 1) (d 2)
   · exact s _ _ iL
end G3
end
section
namespace B6
open B0
abbrev n6:=Z×Z×Z×Z×Z×Z×ℕ×ℕ×ℕ×ℕ
abbrev xT (p:pO n):n6:=
 (p.left,p.right,p.iH,p.f4,p.n9,p.m1,s0 p.l,p.c.val,s0 p.r,p.b.val)
def i3 (d:J X) (h:J Y):J (X×Y):=
 d.flatMap fun x=>h.map fun y=>(x,y)
lemma mB (d:J X) (h:J Y) (f:X×Y→Γ):(i3 d h).map f=d.flatMap fun x=>h.map fun y=>f (x,y):=by
 simp [i3,A12,W3]
lemma i8 {A X Y:Type} [A41 A] [A41 X] [A41 Y] {d:A→J X} {h:A→J Y} (k:O d) (m:O h):O fun a=>i3 (d a) (h a):=by
 apply V8 k
 apply V0
 apply V5 (m.c Δ)
 exact (W8 A47 Θ).to₂
def lQ (n:ℕ):=0::(List.range n).map Nat.succ
def uk (n:ℕ):J n6:=
 let b:=[false,true]
 let s:=List.range n
 let o:=lQ n
 i3 b (i3 b (i3 b (i3 b (i3 b (i3 b (i3 o (i3 s (i3 o s))))))))
lemma rU:O uk:=by
 let b:O (fun _:ℕ=>[false,true]):=T8 _
 let o:=(S3 A37 (V5 X1 (A16.c Θ).to₂))
 let s:=X1
 exact i8 b (i8 b (i8 b (i8 b (i8 b (i8 b (i8 o (i8 s (i8 o s))))))))
lemma b9n (n):((A3.tv n).fq.map xT)=uk n:=by
 let op:lQ n=(A3.lQ (A3.iw n)).fq.map s0:=by
   simp only [lQ,A3.lQ,A3.iw,X4,W5,s0]
   rw [←bg,W5]
   rfl
 unfold uk
 rw [op,←bg]
 simp only [A3.tv,A3.fk,A3.iw,i3,A12,W5,List.flatMap_map,W3,xT]
def a6p (n k:ℕ):=c02 (n+1) k
def a0t (n:ℕ) (p:n6):=
 p.1::p.2.1::p.2.2.1::p.2.2.2.1::p.2.2.2.2.1::p.2.2.2.2.2.1::
  (a6p n p.2.2.2.2.2.2.1++(a6p n (p.2.2.2.2.2.2.2.1+1)++(a6p n p.2.2.2.2.2.2.2.2.1++a6p n (p.2.2.2.2.2.2.2.2.2+1))))
lemma c40 (p:pO n):a0t n (xT p)=s9 p:=rfl
def dA (D:o7) (p:n6):Prop:=
 let (left,right,iH,f4,n9,m1,l,c,r,b):=p
 update D l c r=some b∧left=decide (l=0)∧right=decide (r=0)∧c7 D c=left∧
 (left=true→m1=false)∧(iH=true→n9=false∧c=f8 D left)∧
 (f4=true→left=true→c=accept D)
instance eligibleDec (D:o7) (p:n6):Decidable (dA D p):=by
 unfold dA;infer_instance
lemma b3f {D} {M:b2 n} (h:xG D M) (p:pO n):dA D (xT p)↔kH M p:=by
 have none (s:Option (F n)):decide (s0 s=0)=s.isNone:=by
   cases s<;>simp [s0]
 let step:(M.next p.l p.c p.r).map Fin.val=some p.b.val↔M.next p.l p.c p.r=some p.b:=by
   cases e:M.next p.l p.c p.r<;>simp [Fin.ext_iff]
 simp [dA,kH,h.step,h.s7,h.c6,h.c37,step,Fin.ext_iff]
 simp [none p.l,none p.r]
def k2 (D:o7):=((uk (size D)).filter (dA D)).map (a0t (size D))
lemma b2i {D:o7} {M:b2 n} (h:xG D M):k2 D=A3.k2 M:=by
 unfold k2 A3.k2
 rw [h.dim,←b9n,List.filter_map,W5]
 let n7:((A3.tv n).fq.filter (fun p=>decide (dA D (xT p))))=
     ((A3.tv n).fq.filter (kH M)):=by
   apply Y2
   intro p _
   exact Y7.mpr (by simpa using b3f h p)
 simpa [W3,c40] using Φ (List.map s9) n7
end B6
end
section
namespace E9
open B8 D2 B5
lemma tK {A B : Type} (f : A → J B) (k : ℕ) (d : ∀ x, (f x).length = k)
    (h : J A) (i j : ℕ) (m : i < h.length) (u : j < k) :
    (h.flatMap f)[i*k+j]? = (f h[i])[j]? := by
  induction h generalizing i with
  | nil => simp at m
  | cons x h o =>
    cases i with
    | zero => simp [List.getElem_cons_zero]
              exact List.getElem?_append_left (by simpa [d] using u)
    | succ i =>
      let hi' : i < h.length := by simpa using m
      simp [Nat.succ_mul,List.getElem_cons_succ]
      rw [A30 (by rw [d]; omega),d]
      rw [show i*k+k+j-k = i*k+j by omega]; exact o i hi'
lemma c5h (M:a6 ng nq) (z:F nq) (a:F ng):(ga (data M)).getD (z.val*ng+a.val) 0=dh ng (M.l5 z a):=by
 change (pD M).getD _ 0=_
 rw [List.getD_eq_getElem?_getD,a16,tK (u0 M) ng (by intro;simp [u0])
  _ _ _ (by simp) a.isLt]
 simp only [u0,List.getElem_finRange,List.getElem?_map]
 rw [Y8 (by simp)]
 simp
abbrev mJ:=ℕ×ℕ×ℕ
def fz (i:wZ (F ng) (F nq)):mJ:=(i.state.val,i.bH.val,bL i.aI)
def tX (d k:ℕ):mJ:=(((k-1)/3)/d,((k-1)/3)%d,(k-1)%3)
lemma b4g (i:wZ (F ng) (F nq)):tX ng (dh ng (some i))=fz i:=by
 let h:0 < ng:=by have:=i.bH.isLt;omega
 let d:bL i.aI < 3:=by cases i.aI<;>decide
 have hp₁:(1+3*(ng*i.state.val+i.bH.val)+bL i.aI)-1=3*(ng*i.state.val+i.bH.val)+bL i.aI:=by omega
 simp [tX,dh,hp₁,Nat.mul_add_div (by decide:0 < 3),Nat.div_eq_of_lt d,Nat.mod_eq_of_lt d,Nat.mul_add_div h,Nat.div_eq_of_lt i.bH.isLt,Nat.mod_eq_of_lt i.bH.isLt,fz]
def iV (m:dm) (z a:ℕ):mJ:=
 if z < q m then
   let k:=(ga m).getD (z*g m+a) 0
   if k=0 then (q m,a,1) else tX (g m) k
 else if z=q m∧a≠c7 m then (q m,a,0) else (q m+1,a,1)
lemma xI (M:a6 ng nq) (z:F (nq+2)) (a:F ng):iV (data M) z.val a.val=fz (trans M z a):=by
 by_cases h:z.val < nq
 · let s:F nq:=⟨z.val,h⟩
   have E:=c5h M s a
   change (ga (data M)).getD (z.val*ng+a.val) 0=_ at E
   simp [iV,B5.trans,q,data,g,dif_pos h] at*
   simp [E]
   cases e:M.l5 s a with
   | none=>
     simp [s] at e
     simp [dh,fz,dC,bL]
     exact fun d=>(Nat.not_le_of_lt h d).elim
   | some i=>
     let N:dh ng (some i)≠0:=by simp [dh]
     rw [if_neg N,b4g]
     simp [s] at e
     simp [fz,n8,iL]
     exact fun d=>(Nat.not_le_of_lt h d).elim
 · by_cases k:z.val=nq<;>by_cases e:a=M.c7<;>
     simp [iV,data,B5.trans,q,c7,h,k,e,fz,dC,gY,bL,←Fin.ext_iff]
end E9
end
section
namespace E9
namespace c53
open Primrec
variable {X : Type} [A41 X]
lemma g':O g:=Δ
lemma q':O q:=Ω Θ
lemma c7':O c7:=Ω A45
lemma blank':O blank:=Ω (Ξ A45)
lemma c6':O c6:=Ω (Ξ (Ξ A45))
lemma ga':O ga:=Ξ (Ξ (Ξ A45))
lemma get (l:X→J ℕ) (d:O l) (n:ℕ):O fun x=>(l x).getD n 0:=
 (Primrec.list_getD 0).c d (T8 n)
lemma vP':O vP:=
 S3 (S5 (get _ X9 0) A38) Primrec.list_tail
lemma dY':O dY:=by
 apply A02 (h:=fun (_:J Z) (p:Z×J ℕ)=>bif p.1 then vP p.2 else 0::p.2)
  (X9 (α:=J Z)) (T8 ([]:J ℕ))
 exact (Primrec.cond A46 (vP'.c A45) (S3 A37 A45)).to₂
lemma drop' (n:ℕ):O fun l:J ℕ=>l.drop n:=by
 induction n with
 | zero=>exact X9
 | succ n d=>exact (Primrec.list_tail.c d).q fun l=>List.tail_drop
lemma xT':O xT:=
 (get _ X9 2).pair ((get _ X9 3).pair ((get _ X9 4).pair ((get _ X9 5).pair ((get _ X9 6).pair (drop' 7)))))
lemma c6h:O fun n:ℕ=>List.replicate n (1:ℕ):=
 (V5 X1 (Primrec₂.const 1)).q (fun _=>by simp [List.map_const'])
lemma yF' {w:X→J Z} {a b:X→ℕ} (h:O a) (k:O b) (d:O w):O fun x=>yF (a x) (b x) (w x):=
 S3 A37 (S4 (V5 d (S5 (Primrec.cond Θ (k.c Δ) (h.c Δ)) (T8 2)).to₂) (c6h.c (S5 (S6 d) A38)))
lemma b38' {c m a:X→ℕ} (d:O c) (k:O m) (h:O a):O fun x=>de (c x) (m x) (a x):=
 W6 ((Z2.c d (T8 2)).or ((Ψ h k).or (Ψ (S9 d (T8 2)) k))) h
  (S9 d (T8 2))
lemma aI' {c m a:X→ℕ} (d:O c) (k:O m) (h:O a):O fun x=>aI (c x) (m x) (a x):=
 W6 (Ψ d A38)
  (W6 (Ψ h k) A38 A37) (T8 2)
lemma uL' {h z a d:X→ℕ} (o:O h) (m:O z) (u:O a) (k:O d):O fun x=>uL (h x) (z x) (a x) (d x):=
 S5 (S5 A38 (T0 (T8 3) (S5 (T0 o m) u))) k
lemma push':Primrec₂ vV:=by
 apply V0
 let m:O fun p:ℕ×dm=>p.2:=Θ
 let d:O fun p:(ℕ×dm)×ℕ=>p.1.2:=m.c Δ
 let c:O fun p:(ℕ×dm)×ℕ=>p.1.1:=Ω Δ
 exact (g'.c m).pair ((S5 (q'.c m) A38).pair ((c7'.c m).pair ((blank'.c m).pair ((q'.c m).pair (S4 (ga'.c m) (V5 (X1.c (g'.c m)) (uL' (g'.c d) (c6'.c d) (b38' c (c7'.c d) Θ) (aI' c (c7'.c d) Θ)).to₂))))))
lemma qr':O qr:=by
 apply A02 (h:=fun (_:J Z) (p:ℕ×dm)=>vV p.1 p.2)
  (yF' (get _ dY' 0) (get _ dY' 1) X9) (xT'.c dY')
 exact (push'.c A46 A45).to₂
end c53
end E9
end
section
namespace E2
open A2
variable {X : Type} [A41 X]
def a7q : h7 ≃ ℕ × ℕ × J Z where
  toFun x := (x.a2,x.a7,x.b5)
  invFun p := ⟨p.1,p.2.1,p.2.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by rintro ⟨a2,a7,b5⟩; rfl
instance:A41 h7:=Primcodable.ofEquiv _ a7q
lemma tP:O a7q:=A18
lemma bZ:O h7.a2:=(Ω tP)
lemma kh:O h7.a7:=(Ω (Ξ tP))
lemma ug:O h7.b5:=(Ξ (Ξ tP))
lemma c0n {h : X → ℕ} {d : X → ℕ} {k : X → J Z}
    (v : O h) (o : O d) (m : O k) :
    O (fun u => h7.mk (h u) (d u) (k u)) :=
  (Z5 (e:=a7q)).c (v.pair (o.pair m))
def bL : Dir ≃ Z × Z where
  toFun | .right => (false,false) | .left => (false,true) | .r5 => (true,false) | .up => (true,true)
  invFun | (false,false) => .right | (false,true) => .left | (true,false) => .r5 | (true,true) => .up
  left_inv := by intro d; cases d <;> rfl
  right_inv := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
instance:A41 Dir:=Primcodable.ofEquiv _ bL
lemma b8q:O bL:=A18
def a7m : b0 ≃ h7 × Z × h7 × h7 × Dir × Z where
  toFun x := (x.a8,x.c5,x.b,x.c,x.aI,x.g4)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by rintro ⟨a8,c5,b,c,aI,g4⟩; rfl
instance:A41 b0:=Primcodable.ofEquiv _ a7m
lemma jD:O a7m:=A18
lemma wW:O b0.a8:=(Ω jD)
lemma b7w:O b0.c5:=(Ω (Ξ jD))
lemma c3f:O b0.b:=(Ω (Ξ (Ξ jD)))
lemma c2n:O b0.c:=(Ω (Ξ (Ξ (Ξ jD))))
lemma b7d:O b0.aI:=(Ω (Ξ (Ξ (Ξ (Ξ jD)))))
lemma sB:O b0.g4:=(Ξ (Ξ (Ξ (Ξ (Ξ jD)))))
lemma c1j {k : X → h7} {h : X → Z} {o : X → h7} {d : X → h7} {v : X → Dir} {m : X → Z}
    (y : O k) (w : O h) (x : O o) (ζ : O d) (ε : O v) (z : O m) :
    O (fun u => b0.mk (k u) (h u) (o u) (d u) (v u) (m u)) :=
  (Z5 (e:=a7m)).c (y.pair (w.pair (x.pair (ζ.pair (ε.pair z)))))
def a63 : a3 ≃ h7 × h7 × h7 × h7 × h7 × h7 × h7 where
  toFun x := (x.a,x.b,x.right,x.left,x.r5,x.up,x.p3)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by rintro ⟨a,b,right,left,r5,up,p3⟩; rfl
instance:A41 a3:=Primcodable.ofEquiv _ a63
lemma gM:O a63:=A18
lemma uI:O a3.a:=(Ω gM)
lemma zJ:O a3.b:=(Ω (Ξ gM))
lemma sA:O a3.right:=(Ω (Ξ (Ξ gM)))
lemma vy:O a3.left:=(Ω (Ξ (Ξ (Ξ gM))))
lemma vC:O a3.r5:=(Ω (Ξ (Ξ (Ξ (Ξ gM)))))
lemma b0s:O a3.up:=(Ω (Ξ (Ξ (Ξ (Ξ (Ξ gM))))))
lemma sW:O a3.p3:=(Ξ (Ξ (Ξ (Ξ (Ξ (Ξ gM))))))
lemma c0o {m : X → h7} {k : X → h7} {v : X → h7} {d : X → h7} {w : X → h7} {o : X → h7} {h : X → h7}
    (z : O m) (x : O k) (y : O v) (θ : O d) (ε : O w) (ζ : O o) (η : O h) :
    O (fun u => a3.mk (m u) (k u) (v u) (d u) (w u) (o u) (h u)) :=
  (Z5 (e:=a63)).c (z.pair (x.pair (y.pair (θ.pair (ε.pair (ζ.pair η))))))
lemma rU {w:X→J ℕ} {h:X→J (J Z)} (d:O w) (k:O h):O (fun x=>uk (w x) (h x)):=by
 apply V8 d
 apply V0
 apply V8 (d.c Δ)
 apply V0
 apply V5 (k.c A48)
 exact (c0n (Ξ A48) A47 Θ).to₂
end E2
end
section
namespace B6
open B0
variable {A : Type} [A41 A]
lemma nf {B:Type} [A41 B] {n:A→ℕ} {v:A→B} (h:O n) (d:O v):O fun a=>List.replicate (n a) (v a):=
 (V5 (X1.c h) (d.c Δ).to₂).q
  (fun a=>by simp [List.map_const'])
lemma a0w {n k:A→ℕ} (h:O n) (d:O k):O fun a=>a6p (n a) (k a):=
 S4 (nf d A39)
  (nf (S9 (A16.c h) d) A42)
lemma yM:Primrec₂ a0t:=by
 let A:=ℕ×n6
 let n:O fun a:A=>a.1:=Δ
 let t:=Θ (α:=ℕ) (β:=n6)
 let m:=Ξ t
 let w:=Ξ m
 let u:=Ξ w
 let v:=Ξ u
 let k:=Ξ v
 let d:=Ξ k
 let h:=Ξ d
 let o:=Ξ h
 apply V0
 apply S3 (Ω t)
 apply S3 (Ω m)
 apply S3 (Ω w)
 apply S3 (Ω u)
 apply S3 (Ω v)
 apply S3 (Ω k)
 exact S4 (a0w n (Ω d))
   (S4 (a0w n (A16.c (Ω h))) (S4 (a0w n (Ω o)) (a0w n (A16.c (Ξ o)))))
lemma jp {p q:A→Prop} [DecidablePred p] [DecidablePred q] (d:PrimrecPred p) (h:PrimrecPred q):PrimrecPred fun a=>p a→q a:=by
 apply (PrimrecPred.or (Y1 d) h).q
 intro a
 simp [imp_iff_not_or]
lemma b6p:Primrec₂ (fun d t=>decide (dA d t)):=by
 let A:=o7×n6
 let d:=Δ (α:=o7) (β:=n6)
 let v:=Ξ d
 let κ:=Ξ v
 let u:=Ξ κ
 let η:=Ξ u
 let n:=Ω d
 let t:=Θ (α:=o7) (β:=n6)
 let ε:=Ξ t
 let μ:=Ξ ε
 let θ:=Ξ μ
 let ι:=Ξ θ
 let z:=Ξ ι
 let w:=Ξ z
 let y:=Ξ w
 let ζ:=Ξ y
 let h:=Ω t
 let k:=Ω ε
 let iH:=Ω μ
 let f4:=Ω θ
 let u0:=Ω ι
 let o:=Ω z
 let l:=Ω w
 let c:=Ω y
 let r:=Ω ζ
 let b:=Ξ ζ
 let L (x:A):=x.2.1=true
 let m:=Ψ h A39
 let init:=W6 m (Ω u) (Ω κ)
 let ν:=S5 (T0 (S5 (T0 l n) c)
   (A16.c n)) r
 let next:=S8 (Z4.c (Ξ η) ν) A44
 let a1:=S8 (Z4.c (Ω v) c) A42
 apply V0
 unfold dA
 exact (V3 (Ψ next (S7 b)) <| V3 (Ψ h (Ψ l A37).d) <| V3 (Ψ k (Ψ r A37).d) <| V3 (Ψ a1 h) <| V3 (jp m (Ψ o A42)) <| V3 (jp (Ψ iH A39) (V3 (Ψ u0 A42) (Ψ c init))) (jp (Ψ f4 A39) (jp m (Ψ c (Ω η))))).d
lemma a02:O k2:=
 V5 (B9.filter (rU.c Δ) b6p)
  (yM.c A48 Θ).to₂
end B6
end
section
namespace E9
open B8 D2 B5 C8 B0
def act (m:dm) (v:ℕ):Option mJ:=
 if 0 < v/(g m) then some (iV m (v/(g m)-1) (v%(g m))) else none
def wv (h sE d:ℕ) (i:mJ):=h*(if i.2.2=d then i.1+1 else 0)+sE
def yt (d sE:ℕ) (left right:Z):Option mJ→Option mJ→Option mJ→Option ℕ
 | none,none,none=>some sE
 | some i,none,none=>some (wv d sE 2 i)
 | none,none,some i=>some (wv d sE 0 i)
 | none,some i,none=>if (i.2.2=0∧left=true)∨(i.2.2=2∧right=true) then none
                       else some (wv d i.2.1 1 i)
 | _,_,_=>none
def jg (m:dm) (l:Option ℕ) (c:ℕ) (r:Option ℕ):=
 yt (g m) (c%(g m)) l.isNone r.isNone (l.bind (act m)) (act m c) (r.bind (act m))
lemma b4y (M : a6 ng nq) (v : F (ng*((nq+2)+1))) :
    act (data M) v.val = (eZ (g6 M).l5 (dec (g6 M) v)).map fz := by
  unfold act eZ dec
  by_cases h : 0 < v.val/ng
  · simp only [data,g,h,if_pos,dif_pos,Option.map_some]
    apply Φ some
    let pos : 0 < ng := by have := M.c7.isLt; omega
    let bound : v.val/ng < (nq+2)+1 := (Nat.div_lt_iff_lt_mul pos).mpr (Nat.mul_comm ng _ ▸ v.isLt)
    exact xI M ⟨v.val/ng-1,by omega⟩ ⟨v.val%ng,A34 _ pos⟩
  · simp [data,g,h]
lemma b9r (M) (v:Option (F (ng*((nq+2)+1)))):(v.map Fin.val).bind (act (data M))=((v.map (dec (g6 M))).bind (eZ (g6 M).l5)).map fz:=by
 cases v with
 | none=>rfl
 | some c=>exact b4y M c
lemma a10 (a:F ng) (i:wZ (F ng) (F ns)) (d:dk):wv ng a.val (bL d) (fz i)=(jR ⟨a,sV i d⟩).val:=by
 let ⟨z,b,e⟩:=i
 cases e<;>cases d<;>simp [wv,fz,sV,jR,jH,bL]
lemma b52 (l5:F ns→F ng→wZ (F ng) (F ns)) (l:Option (C ng ns)) (c:C ng ns) (r:Option (C ng ns)):yt ng c.sE.val l.isNone r.isNone ((l.bind (eZ l5)).map fz) ((eZ l5 c).map fz) ((r.bind (eZ l5)).map fz)=((update l5 l c r).map jR).map Fin.val:=by
 unfold update
 cases e₁:l.bind (eZ l5) with
 | none=>
   cases e₂:eZ l5 c with
   | none=>
     cases e₃:r.bind (eZ l5) with
     | none=>simp [yt,jR,jH]
     | some i=>exact Φ some (a10 c.sE i .left)
   | some i=>
     cases e₃:r.bind (eZ l5) with
     | some j=>rfl
     | none=>
       let k:(fz i).2.2=0↔i.aI=.left:=by cases h:i.aI<;>simp [fz,h,bL]
       let d:(fz i).2.2=2↔i.aI=.right:=by cases h:i.aI<;>simp [fz,h,bL]
       change (if ((fz i).2.2=0∧l.isNone=true)∨((fz i).2.2=2∧r.isNone=true) then none else some (wv ng i.bH.val 1 (fz i)))=_
       by_cases e:(i.aI=.left∧l.isNone=true)∨(i.aI=.right∧r.isNone=true)
       · simp only [k,d,e,if_true];rfl
       · simp only [k,d,e,if_false]
         exact Φ some (a10 i.bH i .stay)
 | some i=>
   cases e₂:eZ l5 c with
   | some j=>cases r.bind (eZ l5)<;>rfl
   | none=>
     cases e₃:r.bind (eZ l5) with
     | none=>exact Φ some (a10 c.sE i .right)
     | some j=>rfl
lemma a44 (M:a6 ng nq) (l:Option (F (ng*((nq+2)+1)))) (c:F (ng*((nq+2)+1))) (r:Option (F (ng*((nq+2)+1)))):jg (data M) (l.map Fin.val) c.val (r.map Fin.val)=((aB (g6 M)).next l c r).map Fin.val:=by
 unfold jg
 rw [b9r,b9r,b4y]
 have d {A B:Type} (f:A→B) (o:Option A):(o.map f).isNone=o.isNone:=by cases o<;>rfl
 simpa [d,data,g,dec,aB] using (b52 (g6 M).l5 (l.map (dec (g6 M))) (dec (g6 M) c) (r.map (dec (g6 M))))
end E9
end
section
open D8 H5 E1 B8
open B5 C8
open F7
def b5j (M:a6 g q):=D9.jE (D9.jX (aB (g6 M)))
lemma rG (M : a6 g q) :
    p7 (b5j M) (ad M) :=
  D9.ux (aB (g6 M))
end
section
namespace E2
open A2
variable {X : Type} [A41 X]
lemma a4x {w:X→J ℕ} {h:X→J (J Z)} (k:O w) (m:O h):O (fun x=>A3.kg (w x) (h x)):=by
 let d:=rU k m
 apply V8 d
 apply V0
 apply V8 (d.c Δ)
 apply V0
 apply V8 ((d.c Δ).c Δ)
 apply V0
 apply V8 (((d.c Δ).c Δ).c Δ)
 apply V0
 apply V8 ((((d.c Δ).c Δ).c Δ).c Δ)
 apply V0
 apply V8 (((((d.c Δ).c Δ).c Δ).c Δ).c Δ)
 apply V0
 apply V5 ((((((d.c Δ).c Δ).c Δ).c Δ).c Δ).c Δ)
 apply V0
 exact c0o (((((A47.c Δ).c Δ).c Δ).c Δ).c Δ) ((((A47.c Δ).c Δ).c Δ).c Δ) (((A47.c Δ).c Δ).c Δ) ((A47.c Δ).c Δ) (A47.c Δ) A47 Θ
lemma xZ {w:X→J ℕ} {h:X→J (J Z)} (k:O w) (m:O h):O (fun x=>A3.gb (w x) (h x)):=by
 let d:=rU k m
 apply V8 d
 apply V0
 apply V8 (T8 [false,true])
 apply V0
 apply V8 ((d.c Δ).c Δ)
 apply V0
 apply V8 (((d.c Δ).c Δ).c Δ)
 apply V0
 apply V8 (T8 A3.xA.fq)
 apply V0
 apply V5 (T8 [false,true])
 apply V0
 exact c1j ((((A47.c Δ).c Δ).c Δ).c Δ) (((A47.c Δ).c Δ).c Δ) ((A47.c Δ).c Δ) (A47.c Δ) A47 Θ
end E2
end
section
namespace F3
open A6.e6 B6
abbrev kR:=J (J Z)
abbrev a19:=ℕ×ℕ×J Z×Z
variable {A : Type} [A41 A]
lemma b9s {a b:A→ℕ} {v:A→Z} (d:O a) (h:O b) (k:O v):O fun x=>pair (a x) (b x) (v x):=by
 let cons:=@A22 ℕ _
 exact W6 (Ψ k A39)
   (cons.c h (cons.c d A43)) (cons.c d (cons.c h A43))
lemma yk {a b:A→ℕ} {t:A→J Z} {v:A→Z} (d:O a) (h:O b) (u:O t) (o:O v):O fun x=>d5 (a x) (b x) (t x) (v x):=by
 let cons:=@A22 ℕ _
 let m:=cons.c d (cons.c h A43)
 let fD:O (fun x=>(t x).flatMap (pair (a x) (b x))):=V8 u (V0 (b9s (A:=A×Z) (d.c Δ) (h.c Δ) Θ))
 exact S4 (S4 (S4 (S4 (cons.c d (cons.c d (cons.c h (cons.c d (cons.c h (cons.c h A43)))))) (Primrec.list_flatten.c (nf (.const 5) (cons.c d (cons.c h m))))) fD) m)
   (S4 (b9s d h o) m)
def cF (w:W) (d:kR):J a19:=
 i3 w (i3 w (i3 d [false,true]))
def gS (r:ℕ) (w:W) (c:a19):=
 decide (c.1≠c.2.1∧c.2.2.1.length+16=r∧w=d5 c.1 c.2.1 c.2.2.1 c.2.2.2)
def qf (r:ℕ) (d:kR) (w:W):=(cF w d).any (gS r w)
lemma i9 {n} (M:B0.b2 n) (r w):qf r (A3.k2 M) w=true↔dX r (B0.d3 M) w:=by
 simp only [qf,cF,i3,X7,U1,U2,gS,U9]
 constructor
 · rintro⟨_,⟨a,_,_,⟨b,_,_,⟨t,m,c5,_,rfl⟩,rfl⟩,rfl⟩,h,d,k⟩
   exact⟨a,b,t,c5,h,d,A3.cL.mp m,k⟩
 · rintro⟨a,b,t,c5,h,d,m,k⟩
   let a5:a∈w∧b∈w:=by rw [k];exact A3.lP
   refine⟨(a,b,t,c5),⟨a,a5.1,_,⟨b,a5.2,_,⟨t,A3.cL.mpr m,c5,?_,rfl⟩,rfl⟩,rfl⟩,h,d,k⟩
   cases c5<;>simp
lemma b2e {r:A→ℕ} {h:A→kR} {w:A→W} (m:O r) (k:O h) (d:O w):O fun a=>qf (r a) (h a) (w a):=by
 apply B9.oH (i8 d (i8 d (i8 k (.const [false,true]))))
 apply V0
 let p:=Θ (α:=A) (β:=a19)
 let x:=Ω p
 let y:=Ω (Ξ p)
 let lE:=Ξ (Ξ p)
 let t:=Ω lE
 exact (V3 (Y1 (Ψ x y)) <| V3 (Ψ (S5 (S6 t) (.const 16)) (m.c Δ)) (Ψ (d.c Δ) (yk x y t (Ξ lE)))).d
end F3
end
section
namespace B6
open B0
namespace m4
def left (p:n6):=p.1
def right (p:n6):=p.2.1
def iH (p:n6):=p.2.2.1
def f4 (p:n6):=p.2.2.2.1
def n9 (p:n6):=p.2.2.2.2.1
def m1 (p:n6):=p.2.2.2.2.2.1
def l (p:n6):=p.2.2.2.2.2.2.1
def c (p:n6):=p.2.2.2.2.2.2.2.1
def r (p:n6):=p.2.2.2.2.2.2.2.2.1
def b (p:n6):=p.2.2.2.2.2.2.2.2.2
lemma b1a:O left:=Δ
lemma kQ:O right:=(Δ).c Θ
lemma b7p:O iH:=((Δ).c Θ).c Θ
lemma a1g:O f4:=(((Δ).c Θ).c Θ).c Θ
lemma vO:O n9:=((((Δ).c Θ).c Θ).c Θ).c Θ
lemma nw:O m1:=(((((Δ).c Θ).c Θ).c Θ).c Θ).c Θ
lemma c5r:O c:=(((((((Δ).c Θ).c Θ).c Θ).c Θ).c Θ).c Θ).c Θ
end m4
def a1o (p q:n6):Prop:=
 m4.right p=false∧m4.left q=false∧m4.iH p=m4.iH q∧m4.f4 p=m4.f4 q∧
 m4.n9 p=m4.n9 q∧m4.m1 p≠m4.m1 q∧
 m4.l q=m4.c p+1∧m4.r p=m4.c q+1
def r5 (p q:n6):Prop:=
 m4.f4 p=false∧m4.iH q=false∧m4.left p=m4.left q∧m4.right p=m4.right q∧
 m4.m1 p=m4.m1 q∧m4.n9 p≠m4.n9 q∧m4.b p=m4.c q
instance acrossDec (p q:n6):Decidable (a1o p q):=by unfold a1o;infer_instance
instance downDec (p q:n6):Decidable (r5 p q):=by unfold r5;infer_instance
lemma c5f (u:Option (F n)) (v:F n):s0 u=v.val+1↔u=some v:=by
 cases u<;>simp [s0,Fin.ext_iff]
lemma a5n (p q:pO n):a1o (xT p) (xT q)↔kY p q:=by
 simp [a1o,kY,m4.right,m4.left,m4.iH,m4.f4,m4.n9,m4.m1,m4.l,m4.c,m4.r,c5f]
lemma b1g (p q:pO n):r5 (xT p) (xT q)↔ro p q:=by
 simp [r5,ro,m4.left,m4.right,m4.iH,m4.f4,m4.n9,m4.m1,m4.b,m4.c,Fin.ext_iff]
def vx (R:n6→n6→Z) (n:ℕ) (s t:J Z):=
 (uk n).any fun p=>(uk n).any fun q=>decide (a0t n p=s)&&decide (a0t n q=t)&&R p q
lemma qM (R:n6→n6→Z) (X:pO n→pO n→Prop) (i9:∀p q,R (xT p) (xT q)=true↔X p q) (s t):vx R n s t=true↔∃p q,s9 p=s∧s9 q=t∧X p q:=by
 simp only [vx,←b9n,X7,U2,V6,U9]
 constructor
 · rintro⟨_,⟨p,_,rfl⟩,_,⟨q,_,rfl⟩,⟨d,k⟩,h⟩
   exact⟨p,q,d,k,(i9 p q).mp h⟩
 · rintro⟨p,q,d,k,h⟩
   exact⟨_,⟨p,(A3.tv n).mem p,rfl⟩,_,⟨q,(A3.tv n).mem q,rfl⟩,⟨d,k⟩,(i9 p q).mpr h⟩
def k5 (n:ℕ) (s t:J Z):=vx (fun p q=>decide (a1o p q)) n s t
def s5 (n:ℕ) (s t:J Z):=vx (fun p q=>decide (r5 p q)) n s t
lemma yO (n s t) : k5 n s t = true ↔ (e7 n).k5 s t :=
  qM _ _ (fun p q=>by simpa using a5n p q) s t
lemma a1a (n s t) : s5 n s t = true ↔ (e7 n).s5 s t :=
  qM _ _ (fun p q=>by simpa using b1g p q) s t
open m4 in
lemma c1a:Primrec₂ (fun p q=>decide (a1o p q)):=by
 exact (V3 (Ψ (kQ.c Δ) A42) <| V3 (Ψ (b1a.c Θ) A42) <| V3 (Ψ (b7p.c Δ) (b7p.c Θ)) <| V3 (Ψ (a1g.c Δ) (a1g.c Θ)) <| V3 (Ψ (vO.c Δ) (vO.c Θ)) <| V3 (Y1 (Ψ (nw.c Δ) (nw.c Θ))) <| V3 (Ψ ((((((((Δ).c Θ).c Θ).c Θ).c Θ).c Θ).c Θ).c Θ) (A16.c (c5r.c Δ))) (Ψ ((((((((((Δ).c Θ).c Θ).c Θ).c Θ).c Θ).c Θ).c Θ).c Θ).c Δ) (A16.c (c5r.c Θ)))).d.to₂
open m4 in
lemma rO:Primrec₂ (fun p q=>decide (r5 p q)):=by
 exact (V3 (Ψ (a1g.c Δ) A42) <| V3 (Ψ (b7p.c Θ) A42) <| V3 (Ψ (b1a.c Δ) (b1a.c Θ)) <| V3 (Ψ (kQ.c Δ) (kQ.c Θ)) <| V3 (Ψ (nw.c Δ) (nw.c Θ)) <| V3 (Y1 (Ψ (vO.c Δ) (vO.c Θ))) <| Ψ ((((((((((Θ).c Θ).c Θ).c Θ).c Θ).c Θ).c Θ).c Θ).c Θ).c Δ) (c5r.c Θ)).d.to₂
lemma a2l {A:Type} [A41 A] {R:n6→n6→Z} (h:Primrec₂ R) {n:A→ℕ} {s t:A→J Z} (d:O n) (m:O s) (k:O t):O fun a=>vx R (n a) (s a) (t a):=by
 apply B9.oH (rU.c d)
 apply V0
 apply B9.oH (rU.c (d.c Δ))
 apply V0
 let g:=Δ (α:=A) (β:=n6) |>.c (Δ (β:=n6))
 let p:O fun a:(A×n6)×n6=>a.1.2:=Ξ Δ
 let q:O fun a:(A×n6)×n6=>a.2:=Θ
 exact S2 (S2 (Ψ (yM.c (d.c g) p) (m.c g)).d (Ψ (yM.c (d.c g) q) (k.c g)).d) (h.c p q)
lemma a99 {A:Type} [A41 A] {n:A→ℕ} {s t:A→J Z} (d:O n) (k:O s) (h:O t):O fun a=>k5 (n a) (s a) (t a):=a2l c1a d k h
lemma b5w {A:Type} [A41 A] {n:A→ℕ} {s t:A→J Z} (d:O n) (k:O s) (h:O t):O fun a=>s5 (n a) (s a) (t a):=a2l rO d k h
end B6
end
section
namespace E9
open B8 D2 B5 C8 B0
def bE (m:dm):=g m*((q m+2)+1)
def gk (i:ℕ):Option ℕ:=if i=0 then none else some (i-1)
def wo (m:dm) (n l c:ℕ):=(List.range (n+1)).map fun r=>jg m (gk l) c (gk r)
def b91 (m:dm) (n l:ℕ):=(List.range n).flatMap (wo m n l)
def tC (m:dm) (n:ℕ):=(List.range (n+1)).flatMap (b91 m n)
def hB (m:dm):B6.o7:=
 let n:=bE m
 (n,(List.range n).map (fun c=>decide (c%(g m)=c7 m)),blank m,g m*(c6 m+1)+c7 m,g m*((q m+1)+1)+c7 m,tC m n)
lemma c3g (m n l):(b91 m n l).length=n*(n+1):=by
 simp [b91,wo,List.length_flatMap,List.map_const']
lemma c3j (m : dm) (l c r : ℕ) (k : l < bE m + 1) (h : c < bE m)
    (d : r < bE m+1) :
    (tC m (bE m))[B6.b1z (bE m) l c r]? = some (jg m (gk l) c (gk r)) := by
  let n := bE m
  change (tC m n)[(l*n+c)*(n+1)+r]?=_
  rw [show (l*n+c)*(n+1)+r = l*(n*(n+1))+(c*(n+1)+r) by rw [Nat.add_mul,Nat.mul_assoc,Y4]]
  let D := calc
    _ < c*(n+1)+(n+1) := Nat.add_lt_add_left d _
    _ = (c+1)*(n+1) := (Nat.succ_mul ..).symm
    _ ≤ _ := A29 _ h
  let hl' : l < (List.range (n+1)).length := by simpa [A28] using k
  let hc' : c < (List.range n).length := by simpa [A28] using h
  let hr' : r < (List.range (n+1)).length := by simpa [A28] using d
  rw [tC,tK _ _ (c3g m n) _ _ _ hl' D,A31,b91,
      tK _ (n+1) (by intro; simp [wo]) _ _ _ hc' d,A31,wo,
      List.getElem?_map,Y8 hr',A31]; rfl
lemma b0i (x:Option (F n)):s0 x < n+1:=by cases x<;>grind [s0]
lemma rj (x:Option (F n)):gk (s0 x)=x.map Fin.val:=by
 cases x<;>simp [s0,gk]
lemma yH (M : a6 ng nq) :
    B6.xG (hB (data M)) (aB (g6 M)) := by
  constructor
  · rfl
  · intro c
    simp [B6.c7,hB,List.getElem?_map]
    rw [Y8 (by simpa [A28] using (show c.val < bE (data M) from c.isLt)),A31]
    change decide (c.val%ng = M.c7.val) = decide ((dec (g6 M) c).sE = M.c7)
    simp [Fin.ext_iff]; rfl
  · intro b; cases b <;> simp [hB,B6.f8,data,g,c6,c7,blank,aB,jR,jH,g6,iL]
  · rfl
  · intro l c r
    change (tC (data M) (bE (data M)))[B6.b1z (bE (data M)) (s0 l) c.val (s0 r)]?.getD none = _
    rw [c3j _ _ _ _ (b0i l) c.isLt (b0i r),rj,rj]
    exact a44 M l c r
def nT (w:J Z):=hB (qr w)
lemma a9v (M:a6 ng nq) (A:d6 M):B6.xG (nT (bQ M A)) (aB (g6 (iJ M A).2)):=by
 unfold nT;rw [b8l];exact yH _
end E9
end
section
open B0 B5 C8
lemma a4i {n : ℕ} (M : b2 n) :
    (D9.jX M).u2 = C2.u2 (p6 n + 16) := by
  simp [D9.jX, D9.a5, fU, dD,
    C2.u2]
  apply X3
  intro i _
  rfl
end
section
namespace G7
open A2
open B6 (i8 mB i3)
variable {A : Type} [A41 A]
abbrev b5d:=(r0×Z) ⊕ (F 5×Z)
def gZ : k8 ≃ b5d where
  toFun | .l4 t b => .inl (t,b) | .y7 p b => .inr (p,b)
  invFun | .inl (t,b) => .l4 t b | .inr (p,b) => .y7 p b
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with ⟨_,_⟩|⟨_,_⟩ <;> rfl
instance:A41 k8:=Primcodable.ofEquiv _ gZ
lemma a6s:O gZ:=A18
def sy : q9 ≃ ℕ ⊕ W where
  toFun | .l9 a => .inl a | .x7 xs => .inr xs
  invFun | .inl a => .l9 a | .inr xs => .x7 xs
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl
instance:A41 q9:=Primcodable.ofEquiv _ sy
lemma a8y:O sy:=A18
abbrev c29:=h7×Z×Z×J (ℕ×k8)×ℕ×q9
def a0y : d4 ≃ c29 where
  toFun s := (s.a8,s.c5,s.w2,s.q1,s.g3,s.z8)
  invFun | (a,b,m,p,i,d) => ⟨a,b,m,p,i,d⟩
  left_inv a := by cases a; rfl
  right_inv _ := rfl
instance:A41 d4:=Primcodable.ofEquiv _ a0y
lemma a32:O a0y:=A18
lemma i8' {d : A → J r0} (m : O d) :
    O fun a => A3.i3 (d a) := by
  let b := [false,true]
  let f := fun s : r0 × Z => gZ.symm (Sum.inl s)
  let g := fun s : F 5 × Z => gZ.symm (Sum.inr s)
  let o := (Z5 (e:=gZ)).c Primrec.sumInl
  let u := (Z5 (e:=gZ)).c Primrec.sumInr
  let h : O (fun _ : A => (i3 (A3.iw 5).fq b).map g) := T8 _
  apply (S4 (V5 (i8 m (.const b)) (o.c Θ).to₂) h).q
  intro a
  simp [mB,A3.i3,b,A3.fk,f,g,gZ]
lemma c35 {w:A→W} {d:A→J r0} (h:O w) (k:O d):O fun a=>A3.q1 (w a) (d a):=i8 h (i8' k)
lemma b99 {w : A → W} (d : O w) :
    O fun a => A3.b2t (w a) := by
  let f := (Z5 (e:=sy)).c Primrec.sumInl
  let g := (Z5 (e:=sy)).c Primrec.sumInr
  exact S4 (V5 d (f.c Θ).to₂)
    (V5 (B9.g2.c d (.const 5)) (g.c Θ).to₂)
lemma c3s {w : A → W} {m : A → J r0} (k : O w) (o : O m) :
    O fun a => A3.a3r (w a) (m a) := by
  let d := A3.fk.fq
  let h := i8 (E2.rU k o) (i8 (.const d)
    (i8 (.const d) (i8 (B9.g2.c (c35 k o) (.const 6))
    (i8 (.const (List.range 12)) (b99 k)))))
  apply (V5 h ((Z5 (e:=a0y)).c Θ).to₂).q
  intro a
  simp [A3.a3r,d,i3,A12,W3,
    a0y]
end G7
end
section
namespace H7
open A6.e6 F3
variable {A X : Type} [A41 A] [A41 X]
lemma b07 {k w:A→J ℕ} (d:O k) (h:O w):O fun a=>a0 (k a) (w a):=
 B9.filter h ((C2.mem'.c Θ (d.c Δ)).d.to₂)
def c5u (a:ℕ) (p:q4):q4:=(p.1,p.2+if p.1=a then 1 else 0)
lemma c0j (n f:ℕ→ℕ) (w:W):g9 (fun i=>n i+f i) w=(g9 n w).map (fun p=>(p.1,p.2+f p.1)):=by
 induction w generalizing n with
 | nil=>rfl
 | cons a w d=>
   simp [g9,true_and]
   let eq:c8 (fun i=>n i+f i) [a]=fun i=>c8 n [a] i+f i:=by
     funext i
     change (n i+f i)+[a].count i=(n i+[a].count i)+f i
     omega
   rw [eq,d]
lemma b5k (a:ℕ) (w:W):e9 (a::w)=(a,0)::(e9 w).map (c5u a):=by
 unfold e9
 simp [g9,true_and]
 let eq:c8 (fun _=>0) [a]=fun i:ℕ=>0+(if i=a then 1 else 0):=by
   funext i
   by_cases h:i=a<;>simp [c8,h,V2]
 rw [eq,c0j]
 rfl
lemma a15:O e9:=by
 let h (_:W) (p:ℕ×J q4):=(p.1,0)::p.2.map (c5u p.1)
 let d:Primrec₂ h:=by
   apply V0
   apply S3 (W8 A46 A37)
   apply V5 A45
   apply V0
   let s0:=Ω (Θ (α:=(W×(ℕ×J q4))) (β:=q4))
   exact W8 s0 (S5 A45 (W6 (Ψ s0 (Ω A47)) A38 A37))
 apply (A02 (h:=h) (X9 (α:=W)) (T8 ([]:J q4)) d).q
 intro w
 induction w with
 | nil=>rfl
 | cons a w k=>
   rw [b5k]
   exact Φ (fun tail=>(a,0)::tail.map (c5u a)) k
def kP (l:J X):=
 l.foldr (fun x s=>s++s.map (List.cons x)) [[]]
lemma a1s {α:Type} (s t:J α):s∈kP t↔s.Sublist t:=by
 induction t generalizing s with
 | nil=>simp [kP]
 | cons a l d=>
   change s∈kP l++(kP l).map (List.cons a)↔_
   simp [U2,d,List.sublist_cons_iff]
   tauto
lemma a46:O (@kP X):=by
 let h (_:J X) (p:X×J (J X)):=p.2++p.2.map (List.cons p.1)
 apply A02 (h:=h) (X9 (α:=J X)) (T8 [[]])
 apply V0
 exact S4 A45
   (V5 A45 (S3 (Ω A47) Θ).to₂)
lemma b2p {w:A→W} {t:A→J q4} (d:O w) (h:O t):O fun x=>decide (ae (w x) (t x)):=by
 let v:=B9.oH (a46.c (a15.c d))
   ((Ψ (h.c (Δ (β:=J q4))) Θ).d.to₂)
 apply Primrec.of_eq v
 intro a
 apply Y7.mpr
 simp [ae,a1s]
 exact decide_eq_true_iff.s
lemma a2h {w:A→W} {x y:A→ℕ} (k:O w) (o:O x) (v:O y):O fun a=>A5.d8 (x a) (y a) (w a):=by
 let h (a:A) (p:ℕ×W×ℕ):=
   A5.gI (x a) (y a) (some p.1) p.2.1.head?+p.2.2
 let u:Primrec₂ h:=by
   apply V0
   apply S5 _ (Ξ A45)
   apply W6 _ A38 A37
   exact V3
     (Ψ (S7 A46) (S7 (o.c Δ)))
     (Ψ (Primrec.list_head?.c (Ω A45)) (S7 (v.c Δ)))
 apply (Primrec.list_rec k A37 u).q
 intro a
 induction w a with
 | nil=>rfl
 | cons b t m=>exact Φ (fun d=>h a (b,t,d)) m
end H7
end
section
namespace N0
open B0 B6 F3
abbrev Key:=ℕ×Z
abbrev m2 (r:ℕ):J (J ℕ):=A9.g2 [0,1] (2*r)
def oz (r i:ℕ):=(m2 r)[i]?.getD []
def xE (i:C6.j8 r allow):Key:=(i.num.val,i.xv)
lemma a0i:Function.Injective (@xE r allow):=by
 rintro⟨a,b,_,_⟩ ⟨c,d,_,_⟩ e
 obtain⟨h,rfl⟩:=Prod.mk.inj e
 cases A15 h
 rfl
def wX (r:ℕ) (d:kR) (w:W) (xv:Z):=
 F0.b3h r w&&
  decide (w=B3.iB r∨0 < w.count 0∧0 < w.count 1)&&
  decide (xv=qf r d w)
def bU (r:ℕ) (d:kR):J Key:=
 (i3 (List.range (m2 r).length) [false,true]).filter (fun k=>wX r d (oz r k.1) k.2)
def rV (r:ℕ) (k:Key):D9.iW:=
 (oz r k.1,if k.2 then some [] else none)
def bin (r:ℕ) (d:kR):=(D8.e0 (bU r d)).map (rV r)
lemma b6t (r) (i:F (m2 r).length):oz r i.val=(m2 r).get i:=by
 simp [oz,i.isLt]
lemma b3 (M:b2 n) (r ts) (d:ts=A3.k2 M) (w:W) (b:Z):wX r ts w b=true↔A1.g7 r w∧(w=B3.iB r∨0 < w.count 0∧0 < w.count 1)∧(b=true↔dX r (d3 M) w):=by
 subst ts
 simp only [wX,V6,U9,F0.a0o,←F3.i9 M r w,and_assoc]
 cases b<;>cases qf r (A3.k2 M) w<;>simp
lemma oL {n:ℕ} (d:J (F n×Z)):d.attach.map (fun x=>(x.val.1.val,x.val.2))=d.map (fun x=>(x.1.val,x.2)):=
 @List.attach_map_val (F n×Z) Key d (fun x=>(x.1.val,x.2))
lemma c3p {n} (M:b2 n) (r:ℕ):(A3.cQ r M).fq.map xE=bU r (A3.k2 M):=by
 let X:=F (m2 r).length×Z
 let K:X→Key:=fun x=>(x.1.val,x.2)
 let d:=i3 (A3.iw (m2 r).length).fq A3.fk.fq
 let o8:d.map K=i3 (List.range (m2 r).length) [false,true]:=by
   unfold d K
   rw [←bg]
   simp only [i3,A3.iw,A3.fk,A12,W5,List.flatMap_map,W3]
 unfold bU
 rw [←o8,List.filter_map]
 unfold A3.cQ
 simp only [A3.aQ.map,A3.mq,A3.hT,W5,W3,xE]
 rw [oL]
 apply Φ (List.map K)
 apply Y2
 intro a _
 apply Y7.mpr
 simp only [U9]
 rw [b3 M r _ rfl]
 rw [show oz r a.1.val=(m2 r).get a.1 from b6t r a.1]
lemma b4x (M:b2 n) (r:ℕ):bin r (A3.k2 M)=D9.a5 (dD (A3.cQ r M)) D9.zi:=by
 unfold bin
 rw [←c3p,←C2.fT xE a0i,W5]
 unfold D9.a5 dD
 apply X3
 intro i _
 exact Φ (fun w=>(w,_)) (b6t r i.num)
variable {A : Type} [A41 A]
lemma lZ:O m2:=
 B9.g2.c (.const [0,1]) (T0 (.const 2) X9)
lemma a88:Primrec₂ oz:=
 S8 (Z4.c (lZ.c Δ) Θ) A43
lemma a7j {r:A→ℕ} {k:A→kR} {w:A→W} {b:A→Z} (h:O r) (m:O k) (d:O w) (o:O b):O fun a=>wX (r a) (k a) (w a) (b a):=by
 exact S2 (S2 (L1.ve h d) (PrimrecPred.or (Ψ d (nf h A37)) (V3 (Z2.c A37 (C2.count'.c d A37)) (Z2.c A37 (C2.count'.c d A38)))).d)
  (Ψ o (b2e h m d)).d
lemma c5x {r:A→ℕ} {d:A→kR} (h:O r) (v:O d):O fun a=>bin (r a) (d a):=by
 let k:=Θ (α:=A) (β:=Key)
 let m:=Δ (α:=A) (β:=Key)
 let w:=a88.c (h.c m) (Ω k)
 let b:=Ξ k
 let o:Primrec₂ (fun a (k:Key)=>wX (r a) (d a) (oz (r a) k.1) k.2):=
   a7j (h.c m) (v.c m) w b
 exact V5 (C2.e0'.c (B9.filter (i8 (X1.c (S6 (lZ.c h))) (.const [false,true])) o))
   (W8 w (W6 (Ψ b A39) (.const (some [])) A44)).to₂
end N0
end
section
namespace E9.c53
open Primrec
variable {X : Type} [A41 X]
lemma tX' {h k:X→ℕ} (d:O h) (m:O k):O fun x=>tX (h x) (k x):=by
 let s:=S9 m A38
 let u:=A35.c s (T8 3)
 exact (A35.c u d).pair ((A27.c u d).pair (A27.c s (T8 3)))
lemma g6' {m:X→dm} {z a:X→ℕ} (o:O m) (u:O z) (d:O a):O (fun x=>iV (m x) (z x) (a x)):=by
 let v:=g'.c o
 let h:=q'.c o
 let k:=(Primrec.list_getD 0).c (ga'.c o) (S5 (T0 u v) d)
 exact W6 (Z2.c u h)
   (W6 (Ψ k A37) (h.pair (d.pair A38)) (tX' v k))
   (W6 ((Ψ u h).and ((Ψ d (c7'.c o)).not)) (h.pair (d.pair A37)) ((S5 h A38).pair (d.pair A38)))
lemma act' {m:X→dm} {v:X→ℕ} (k:O m) (d:O v):O (fun x=>act (m x) (v x)):=by
 let o:=g'.c k
 let h:=A35.c d o
 exact W6 (Z2.c A37 h)
   (S7 (g6' k (S9 h A38) (A27.c d o)))
   A44
lemma wv' {k a d:X→ℕ} {i:X→mJ} (o:O k) (u:O a) (m:O d) (h:O i):O (fun x=>wv (k x) (a x) (d x) (i x)):=
 S5 (T0 o (W6 (Ψ (Ξ (Ξ h)) m) (S5 (Ω h) A38) A37)) u
def mW (d sE:ℕ) (left right:Z) (l c r:Option mJ):Option ℕ:=
 if l=none∧c=none∧r=none then some sE
 else if l≠none∧c=none∧r=none then some (wv d sE 2 (l.getD (0,0,0)))
 else if l=none∧c=none∧r≠none then some (wv d sE 0 (r.getD (0,0,0)))
 else if l=none∧c≠none∧r=none then
   let i:=c.getD (0,0,0)
   if (i.2.2=0∧left=true)∨(i.2.2=2∧right=true) then none else some (wv d i.2.1 1 i)
 else none
lemma c2k (n a:ℕ) (b f:Z) (l c r:Option mJ):mW n a b f l c r=yt n a b f l c r:=by cases l<;>cases c<;>cases r<;>rfl
lemma yt' {u a:X→ℕ} {h k:X→Z} {l c r:X→Option mJ} (m:O u) (o:O a) (z:O h) (ε:O k) (v:O l) (y:O c) (w:O r):O fun x=>yt (u x) (a x) (h x) (k x) (l x) (c x) (r x):=by
 let L:=Ψ v A44
 let C:=Ψ y A44
 let R:=Ψ w A44
 let i:=S8 y (T8 (0,0,0))
 let D:=Ξ (Ξ i)
 let d:=W6 (L.and (C.and R)) (S7 o) (W6 (L.not.and (C.and R))
   (S7 (wv' m o (T8 2) (S8 v (T8 (0,0,0)))))
   (W6 (L.and (C.and R.not)) (S7 (wv' m o A37 (S8 w (T8 (0,0,0))))) (W6 (L.and (C.not.and R)) (W6 (((Ψ D A37).and (Ψ z A39)).or ((Ψ D (T8 2)).and (Ψ ε A39))) A44 (S7 (wv' m (Ω (Ξ i)) A38 i))) A44)))
 exact d.q (fun _=>c2k ..)
lemma isNone' {A:Type} [A41 A]:O (@Option.isNone A):=
 (T2 Primrec.option_isSome).q fun o=>by cases o<;>rfl
lemma jg' {m:X→dm} {l r:X→Option ℕ} {c:X→ℕ} (d:O m) (k:O l) (h:O c) (o:O r):O fun x=>jg (m x) (l x) (c x) (r x):=
 yt' (g'.c d) (A27.c h (g'.c d)) (isNone'.c k) (isNone'.c o)
  (Primrec.option_bind k (act' (d.c Δ) Θ).to₂) (act' d h)
  (Primrec.option_bind o (act' (d.c Δ) Θ).to₂)
lemma bE':O bE:=T0 g'
 (S5 (S5 q' (T8 2)) A38)
lemma gk':O gk:=W6 (Ψ X9 A37)
 A44 (S7 (S9 X9 A38))
lemma wo' {m:X→dm} {n l c:X→ℕ} (o:O m) (k:O n) (h:O l) (d:O c):O fun x=>wo (m x) (n x) (l x) (c x):=
 V5 (X1.c (S5 k A38))
 (jg' (o.c Δ) (gk'.c (h.c Δ)) (d.c Δ) (gk'.c Θ)).to₂
lemma b91' {m:X→dm} {n l:X→ℕ} (k:O m) (d:O n) (h:O l):O fun x=>b91 (m x) (n x) (l x):=
 V8 (X1.c d) (wo' (k.c Δ) (d.c Δ) (h.c Δ) Θ).to₂
lemma tC' {m:X→dm} {n:X→ℕ} (h:O m) (d:O n):O fun x=>tC (m x) (n x):=
 V8 (X1.c (S5 d A38))
 (b91' (h.c Δ) (d.c Δ) Θ).to₂
lemma hB':O hB:=by
 let a1:=Ψ (A27.c (Θ (α:=dm) (β:=ℕ)) (g'.c Δ)) (c7'.c Δ)
 exact bE'.pair ((V5 (X1.c bE') a1.d.to₂).pair (blank'.pair ((S5 (T0 g' (S5 c6' A38)) c7').pair ((S5 (T0 g' (S5 (S5 q' A38) A38)) c7').pair (tC' X9 bE')))))
lemma nT':O nT:=hB'.c qr'
end E9.c53
end
section
namespace L0
open D8 E1
def l7 (T:k4):=T.all fun u0=>decide (u0.length=T.length)&&u0.all fun x=>decide (x < T.length)
def b1c (T:k4):=(List.range T.length).all fun i=>(List.range T.length).all fun j=>
 (List.range T.length).all fun k=>decide (aV T (aV T i j) k=aV T i (aV T j k))
def b9w (T:k4):=(List.range T.length).any fun i=>(List.range T.length).all fun j=>
 decide (aV T i j=j)&&decide (aV T j i=j)
def b3 (T:k4):=decide (0 < T.length)&&l7 T&&b1c T&&b9w T
def iG (T:k4):k4:=if b3 T then T else [[0]]
lemma i9 (T:k4):b3 T=true↔i2 T∧vJ T:=by
 simp only [b3,i2,vJ,l7,b1c,b9w,V6,U9,Y3,X7,V9]
 constructor
 · rintro⟨⟨⟨m,r⟩,fH⟩,u⟩;exact⟨⟨m,r,fun i j k o d h=>fH i o j d k h⟩,u⟩
 · rintro⟨⟨m,r,fH⟩,u⟩;exact⟨⟨⟨m,r⟩,fun i o j d k h=>fH i j k o d h⟩,u⟩
lemma t0 {T} (o6:i2 T∧vJ T):iG T=T:=by simp [iG,(i9 _).mpr o6]
lemma yu (T):i2 (iG T)∧vJ (iG T):=by
 unfold iG;split
 next h=>exact (i9 _).mp h
 next=>exact (i9 _).mp (by decide)
lemma b21:O l7:=by
 unfold l7
 apply E0.rB X9
 apply V0
 apply S2 (Ψ (S6 Θ) (S6 Δ)).d
 apply E0.rB Θ
 apply V0
 exact (Z2.c Θ (S6 A48)).d
lemma c27:O b1c:=by
 unfold b1c
 let n:O fun T:k4=>List.range T.length:=X1.c Primrec.list_length
 apply E0.rB n
 apply V0
 apply E0.rB (n.c Δ)
 apply V0
 apply E0.rB (n.c A48)
 apply V0
 refine (Ψ ?_ ?_).d
 · apply aV' (A48.c Δ) _ Θ
   exact aV' (A48.c Δ)
     (A47.c Δ) A47
 · apply aV' (A48.c Δ)
     (A47.c Δ)
   exact aV' (A48.c Δ) A47 Θ
lemma c4e:O b9w:=by
 unfold b9w
 let n:O fun T:k4=>List.range T.length:=X1.c Primrec.list_length
 apply B9.oH n
 apply V0
 apply E0.rB (n.c Δ)
 apply V0
 exact S2 (Ψ (aV' A48 A47 Θ) Θ).d (Ψ (aV' A48 Θ A47) Θ).d
lemma c4b:O b3:=
 S2 (S2 (S2 (Z2.c A37 Primrec.list_length).d b21) c27) c4e
lemma c4w:O iG:=
 W6 (Ψ c4b A39) X9 (T8 [[0]])
end L0
end
section
open D2 C8 B5 B8
open F7 N4 D8 E1
def l5 (q a:F 4):Option (wZ (F 4) (F 4)):=
 if q=0 then some ⟨1,a,.right⟩
 else if q=1 then some ⟨if a=3 then 3 else 2,a,.stay⟩ else none
def a77 : a6 4 4 where
  c7 := 0
  blank := 1
  bS := by decide
  c6 := 0
  l5 := l5
  ox := by
    intro s a i h
    unfold l5 at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · contradiction
  dw := by
    intro s i h
    unfold l5 at h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · contradiction
def bits : d6 a77 where
  c5 b := if b then 3 else 2
  ink b := by cases b <;> decide
  a8f b := by cases b <;> decide
  e0 := by decide
def tw (q:F 4):=decide (q=3)
lemma c1l (b):pN a77 bits tw [b] b:=by
 cases b<;>exact⟨2,rfl,rfl⟩
end
section
namespace G8
open D8 E1 K7 K2 G3
def k7 (T:k4) (b3:i2 T) (a b:F T.length):F T.length:=
 ⟨aV T a b,b6f b3 a.isLt b.isLt⟩
def val {T:k4} (d:i2 T) (f:ℕ→F T.length):Term→F T.length
 | .var x=>f x
 | .mul s t=>k7 T d (val d f s) (val d f t)
lemma a7s {T:k4} (d) (f:ℕ→F T.length) (s):(val d f s).val=eval T (fun x=>(f x).val) s:=by
 induction s<;>simp_all [val,eval,k7]
lemma jO {T:k4} (k s t):ie T s t↔∀f:ℕ→F T.length,val k f s=val k f t:=by
 constructor
 · intro all f
   apply A15
   rw [a7s,a7s]
   exact all _ (fun x=>(f x).isLt)
 · intro h f d
   let g (i:ℕ):F T.length:=⟨f i,d i⟩
   simpa [a7s,g] using Φ Fin.val (h g)
lemma zL {T:k4} (d g) (f:ℕ→F T.length) (s):val d f (rg g s)=val d (fun x=>val d f (g x)) s:=by
 induction s<;>simp_all [rg,val]
lemma c1i {T} (o:i2 T) {G:Term→Term→Prop} (k:∀{a b},G a b→ie T a b) {s t} (p:p9 G s t):ie T s t:=by
 apply (jO o _ _).mpr
 induction p with
 | refl=>exact fun _=>rfl
 | gen h=>exact (jO o _ _).mp (k h)
 | symm _ d=>exact fun f=>(d f).s
 | trans _ _ d m=>exact fun f=>(d f).trans (m f)
 | mul _ _ d m=>intro f;simp [val,d f,m f]
 | subst g _ d=>intro f;rw [zL,zL];exact d _
lemma b4b {T:k4} (k):ue T↔∃R:J (Term×Term),∀s t,(∀f:ℕ→F T.length,val k f s=val k f t)↔p9 (fun u v=>(u,v)∈R) s t:=by
 constructor
 · rintro⟨R,m,eC⟩
   exact⟨R,fun s t=>⟨fun h=>eC s t ((jO k s t).mpr h),fun o=>(jO k s t).mp (c1i k (fun h=>m _ _ h) o)⟩⟩
 · rintro⟨R,d⟩
   exact⟨R,fun s t h=>(jO k _ _).mpr ((d _ _).mpr (.gen h)),fun s t h=>(d _ _).mp ((jO k s t).mp h)⟩
end G8
end
section
namespace L2
open A5 B6 F3 H7
def ln (r:ℕ) (w s:W):=
 (i3 s w).all fun p=>decide ((d8 p.1 p.2 w=r∨d8 p.2 p.1 w=r)→p.2∈s)
lemma c14 (r w s):ln r w s=true↔A3.ln r w s:=by
 simp only [ln,A3.ln,i3,Y3,U1,U2,U9,l3]
 constructor
 · intro h a i b j
   exact h (a,b) ⟨a,i,b,j,rfl⟩
 · rintro h _ ⟨a,i,b,j,rfl⟩
   exact h a i b j
def xQ (r:ℕ) (w:W) (x y:ℕ):=
 let v:=x::w
 (A9.g2 v v.length).all fun s=>decide (x∈s→ln r w s=true→y∈s)
lemma c0z {r} (u:0 < r) (w x y):xQ r w x y=true↔y9 (l3 r w) x y:=by
 simp only [xQ,Y3,U9,c14]
 constructor
 · intro closed
   classical
   let v:=x::w
   let s:=v.filter (fun a=>decide (y9 (l3 r w) x a))
   have mem {a}:a∈s↔a∈v∧y9 (l3 r w) x a:=by simp [s]
   let k:s∈A9.g2 v v.length:=
     A9.o1 _ _ _ (List.length_filter_le ..) (fun _ m=>(mem.mp m).1)
   let o:A3.ln r w s:=fun _ ζ _ z d=>
     mem.mpr ⟨U6 _ z,.n8 (mem.mp ζ).2 d⟩
   exact (mem.mp (closed s k (mem.mpr ⟨U3,.refl _⟩) o)).2
 · intro k3 s _ c6 o
   induction k3 with
   | refl=>exact c6
   | n8 p d ε=>
     exact o _ ε _ (d.elim (fun h=>(A3.jL u h).2) (fun h=>(A3.jL u h).1)) d
def n7 (r:ℕ) (w:W) (x y:ℕ):=decide (w.count x=r∧w.count y=r)&&xQ r w x y
lemma b3k {r} (d:0 < r) (w x y):n7 r w x y=true↔n4 r w x y:=by
 simp [n7,n4,n2,c0z d,and_assoc]
variable {A : Type} [A41 A]
lemma c0v {r:A→ℕ} {w s:A→W} (h:O r) (d:O w) (k:O s):O fun a=>ln (r a) (w a) (s a):=by
 apply E0.rB (i8 k d)
 apply V0
 let p:=Θ (α:=A) (β:=ℕ×ℕ)
 let a:=Ω p
 let b:=Ξ p
 exact (jp (PrimrecPred.or (Ψ (a2h (d.c Δ) a b) (h.c Δ)) (Ψ (a2h (d.c Δ) b a) (h.c Δ))) (C2.mem'.c b (k.c Δ))).d
lemma c1b {r x y:A→ℕ} {w:A→W} (m:O r) (h:O w) (d:O x) (k:O y):O fun a=>xQ (r a) (w a) (x a) (y a):=by
 let v:=S3 d h
 unfold xQ
 apply E0.rB (p:=fun a s=>decide (x a∈s→ln (r a) (w a) s=true→y a∈s)) (B9.g2.c v (S6 v))
 apply V0
 let s:=Θ (α:=A) (β:=W)
 exact (jp (C2.mem'.c (d.c Δ) s) (jp (Ψ (c0v (m.c Δ) (h.c Δ) s) A39) (C2.mem'.c (k.c Δ) s))).d
lemma b1r {r x y:A→ℕ} {w:A→W} (d:O r) (h:O w) (k:O x) (m:O y):O fun a=>n7 (r a) (w a) (x a) (y a):=
 S2 (V3 (Ψ (C2.count'.c h k) d) (Ψ (C2.count'.c h m) d)).d (c1b d h k m)
end L2
end
section
namespace G9
open B6 F3 H7 B0
open D0 (Rec dz vS a6v a50)
open A6.e6
local instance (w:W) (p:List q4):Decidable (ae w p):=A3.seesD w p
def vZ (r:ℕ) (h:kR) (w:W) (a b:ℕ):=
 decide (a≠b)&&(i3 h [false,true]).any (fun d=>decide (d.1.length+16=r∧a0 [a,b] w=d5 a b d.1 d.2))
def b4d (r:ℕ) (d:kR) (w:W) (a b:ℕ):=
 vZ r d w a b||vZ r d w b a
lemma uW (M:b2 n) (r w a b):vZ r (A3.k2 M) w a b=true↔Rec w r (d3 M) a b:=by
 simp only [vZ,i3,X7,U1,U2,V6,U9]
 constructor
 · rintro⟨d,_,⟨t,h,c5,_,rfl⟩,k,eq⟩
   exact⟨t,d,k,A3.cL.mp h,c5,eq⟩
 · rintro⟨t,d,k,h,c5,eq⟩
   refine⟨d,(t,c5),⟨t,A3.cL.mpr h,c5,?_,rfl⟩,k,eq⟩
   cases c5<;>simp
lemma b2o (M:b2 n) (r w a b):b4d r (A3.k2 M) w a b=true↔dz w r (d3 M) a b:=by
 simp [b4d,uW,dz]
def a7r (k:ℕ) (w:W):=(A9.g2 w k).any fun c=>w.all fun x=>decide (x∈c)
lemma a8m (k w):a7r k w=true↔a6v k w:=by
 simp [a7r]
 constructor
 · rintro⟨c,m,h⟩
   exact⟨c,A3.a36 _ _ m,h⟩
 · rintro⟨c,yP,h⟩
   let t:=c.filter fun x=>x∈w
   have fI (x) (m:x∈w):x∈t:=by simp [t,h x m,m]
   exact⟨t,A9.o1 _ _ t ((List.length_filter_le ..).trans yP) (fun _ m=>of_decide_eq_true (W2.mp m).2),fI⟩
def yV (r:ℕ) (d:kR) (w:W):=
 (i3 w (i3 w w)).any fun k=>
  decide (k.1≠k.2.1∧k.1≠k.2.2∧k.2.1≠k.2.2)&&
  b4d r d w k.1 k.2.1&&b4d r d w k.1 k.2.2
lemma a4h (M:b2 n) (r w):yV r (A3.k2 M) w=true↔a50 w r (d3 M):=by
 simp only [yV,i3,X7,U1,U2,V6,U9,b2o]
 constructor
 · rintro⟨_,⟨o,_,_,⟨p,_,q,_,rfl⟩,rfl⟩,⟨⟨op,k,h⟩,d⟩,eq⟩
   exact⟨o,p,q,op,k,h,d,eq⟩
 · rintro⟨o,p,q,op,k,h,d,eq⟩
   exact⟨_,⟨o,(A3.lB d).1,_,⟨p,(A3.lB d).2,q,(A3.lB eq).2,rfl⟩,rfl⟩,⟨⟨op,k,h⟩,d⟩,eq⟩
def so (r:ℕ) (d:kR) (w:W):=
 (i3 w (i3 w (e9 w))).any fun k=>
  decide (k.1≠k.2.1∧k.2.2.1≠k.1∧k.2.2.1≠k.2.1)&&
  vZ r d w k.1 k.2.1&&decide (ae w [(k.1,0),k.2.2,(k.2.1,2)])
lemma zS (M:b2 n) (r w):so r (A3.k2 M) w=true↔vS w r (d3 M):=by
 simp only [so,i3,X7,U1,U2,V6,U9,uW]
 constructor
 · rintro⟨_,⟨o,_,_,⟨p,_,e,_,rfl⟩,rfl⟩,⟨⟨op,k,h⟩,d⟩,s⟩
   exact⟨o,p,e.1,e.2,op,k,h,d,s⟩
 · rintro⟨o,p,z,j,op,k,h,d,s⟩
   exact⟨_,⟨o,(A3.lr d).1,_,⟨p,(A3.lr d).2,(z,j),s.subset (by simp),rfl⟩,rfl⟩,
     ⟨⟨op,k,h⟩,d⟩,s⟩
def pH (r:ℕ) (w:W):=
 (i3 w w).all fun p=>decide (A5.d8 p.1 p.2 w≠r)
lemma yA {r} (pos:0 < r) (w):pH r w=true↔A7.d0 r w:=by
 simp only [pH,i3,Y3,U1,U2,U9]
 constructor
 · intro h a b d
   exact h (a,b) ⟨a,(A3.jL pos d).1,b,(A3.jL pos d).2,rfl⟩ d
 · rintro h _ ⟨a,_,b,_,rfl⟩
   exact h a b
end G9
end
section
namespace E2
open A2 B0 B6
abbrev b3l:=ℕ×ℕ×ℕ×ℕ
abbrev Key:=ℕ×b3l
abbrev qv:=J ℕ→b3l→Z
def b9z:=i3 (List.range 14) (i3 (List.range 14) (i3 (List.range 14) (List.range 14)))
def oz (r i:ℕ):=(C0.m2 r)[i]?.getD []
def xE (i:C0.j8 r allow ts):Key:=(i.num.val,i.a.val,i.b.val,i.c.val,i.d.val)
lemma a0i : Function.Injective (@xE r allow ts) := by
  rintro ⟨j,a,b,c,d,_,_⟩ ⟨k,p,q,s,t,_,_⟩ m
  change (j.val,a.val,b.val,c.val,d.val) = (k.val,p.val,q.val,s.val,t.val) at m
  simp [Prod.mk.injEq] at m
  let ⟨o,v,h,u,w⟩:=m
  cases A15 o; cases A15 v; cases A15 h; cases A15 u; cases A15 w; rfl
def bU (r:ℕ) (d:qv):=
 (i3 (List.range (C0.m2 r).length) b9z).filter fun k=>d (oz r k.1) k.2
def c5t (r:ℕ) (k:Key):D9.iW:=
 (oz r k.1,some [(k.2.1,k.2.2.1),(k.2.2.2.1,k.2.2.2.2)])
def sF (r:ℕ) (d:qv):=(D8.e0 (bU r d)).map (c5t r)
def kE (M : b2 n) (r : ℕ) (w : J ℕ) (k : b3l) : Prop :=
  A1.g7 r w ∧ ∃ e : a3, e.a.a2 = k.1 ∧ e.a.a7 = k.2.1 ∧ e.b.a2 = k.2.2.1 ∧ e.b.a7 = k.2.2.2 ∧
    (∀ x, x∈w ↔ x∈J0.a5 (e7 n) e) ∧
    a4 r (d3 M) (C0.s7 k.1 k.2.1 k.2.2.1 k.2.2.2) w (e.g1 (e7 n))
lemma b6t (r) (i:F (C0.m2 r).length):oz r i.val=(C0.m2 r).get i:=by
 simp [oz,i.isLt]
def qF (x:A3.zB r):Key:=(x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.1.val,x.2.2.2.2.val)
lemma oL (d:J (A3.zB r)):d.attach.map (fun x=>qF x.val)=d.map qF:=List.attach_map_val ..
lemma a1t (M : b2 n) (u : 0 < r) (m : qv)
    (i9 : ∀ w k, m w k = true ↔ kE M r w k) :
    (A3.r7 u M).fq.map xE = bU r m := by
  let d := (A3.iw 14).fq
  let o := i3 (A3.iw (C0.m2 r).length).fq (i3 d (i3 d (i3 d d)))
  let h : o.map qF = i3 (List.range (C0.m2 r).length) b9z := by
    unfold o d b9z qF
    rw [←bg,←bg (n:=14)]
    simp only [i3,A3.iw,A12,W5,List.flatMap_map,W3]
  unfold bU
  rw [←h,List.filter_map]
  unfold A3.r7
  simp only [A3.aQ.map,A3.mq,A3.hT,W5,W3,xE]
  change (List.map (fun x => @qF r x.val) (List.attach (_ : J (A3.zB r)))) = _
  rw [@oL r]
  apply Φ (List.map qF); apply Y2
  intro x _; apply Y7.mpr
  simp only [U9,i9,qF,b6t,kE]
lemma a5s (M : b2 n) (h : 0 < r) (d : qv)
    (i9 : ∀ w k, d w k = true ↔ kE M r w k) :
    sF r d = D9.a5 (dD (A3.r7 h M)) D9.yQ := by
  unfold sF; rw [←a1t M h d i9,←C2.fT xE a0i,W5]
  unfold D9.a5 dD
  apply X3; intro i _
  change (oz r i.num.val,_) = _
  rw [b6t]; rfl
variable {A : Type} [A41 A]
lemma lZ:O C0.m2:=
 B9.g2.c (.const (List.range 14)) (T0 (.const 14) X9)
lemma a88:Primrec₂ oz:=
 S8 (Z4.c (lZ.c Δ) Θ) A43
lemma a1r {r:A→ℕ} {m:A→qv} (o:O r) (h:O (fun p:(A×J ℕ)×b3l=>m p.1.1 p.1.2 p.2)):O fun x=>sF (r x) (m x):=by
 let y:=i8 (X1.c (S6 (lZ.c o))) (.const b9z)
 let d:=Δ (α:=A) (β:=Key)
 let k:=Θ (α:=A) (β:=Key)
 let w:=a88.c (o.c d) (Ω k)
 let z:=Ξ k
 let f:O (fun x=>bU (r x) (m x)):=B9.filter y (h.c ((d.pair w).pair z)).to₂
 let t:=Ξ z
 let u:=Ξ t
 let v:=(Ω z).pair (Ω t)
 exact V5 (C2.e0'.c f) (w.pair (S7 (S3 v (S3 u A43)))).to₂
end E2
end
section
namespace N2
open Turing D2 C8
def fC:Z→ℕ→Int
 | false,p=>-(p:Int)
 | true,p=>(p:Int)+1
def iD (s:Z) (d:Z) (aI:Turing.Dir):Z×dk:=
 match s,aI with
 | false,.left=>(false,.right)
 | false,.right=>if d then (true,.stay) else (false,.left)
 | true,.right=>(true,.right)
 | true,.left=>if d then (false,.stay) else (true,.left)
lemma a0f (s p d):
   let m:=iD s (decide (p=0)) d
   fC m.1 (jS m.2 p)=fC s p+(if d=.right then 1 else -1):=by
 cases s<;>cases d<;>cases p<;>simp [fC,iD,jS]
 omega
structure pg (Γ Q:Type) where
 dL:Int→Γ
 d2:Z
 dB:ℕ
 state:Q
def pos (w:pg Γ Q):=fC w.d2 w.dB
def act (w:pg Γ Q) (z:Q) (i:TM0.Stmt Γ):pg Γ Q:=
 match i with
 | .move d=>
   let m:=iD w.d2 (decide (w.dB=0)) d
   ⟨w.dL,m.1,jS m.2 w.dB,z⟩
 | .write b=>⟨Function.update w.dL (pos w) b,w.d2,w.dB,z⟩
def jv (f:Int→Γ) (p:ℕ):=(f (fC false p),f (fC true p))
def choose (d2:Z) (pair:Γ×Γ):=if d2 then pair.2 else pair.1
def put (d2:Z) (pair:Γ×Γ) (a:Γ):=if d2 then (pair.1,a) else (a,pair.2)
lemma wN (s:Z) (f:Int→Γ) (p):choose s (jv f p)=f (fC s p):=by
 cases s<;>rfl
lemma xR (s:Z) (f:Int→Γ) (p:ℕ) (a) (j:ℕ):jv (Function.update f (fC s p) a) j=if j=p then put s (jv f p) a else jv f j:=by
 by_cases e:j=p
 · subst j;cases s<;>simp [fC,put,jv,Function.update_apply]<;>intro h<;>omega
 · let o:- (j:Int)≠-(p:Int):=by omega
   let m:(j:Int)+1≠(p:Int)+1:=by omega
   let k:-(j:Int)≠(p:Int)+1:=by omega
   let d:(j:Int)+1≠-(p:Int):=by omega
   cases s<;>simp [fC,jv,e,o,m,k,d]
def qZ [Inhabited Γ] (w:pg Γ Q) (c:TM0.Cfg Γ Q):=
 w.state=c.q∧∀i:Int,c.Tape.nth i=w.dL (pos w+i)
lemma a9q [Inhabited Γ] {w:pg Γ Q} {c:TM0.Cfg Γ Q} (h:qZ w c) (z i):qZ (act w z i) ⟨z,match i with | .move d=>c.Tape.move d | .write b=>c.Tape.write b⟩:=by
 cases i with
 | write b=>
   refine⟨rfl,fun j=>?_⟩
   simp [Tape.write_nth,act,pos,Function.update_apply]
   by_cases e:j=0
   · simp [e]
   · have k:fC w.d2 w.dB+j≠fC w.d2 w.dB:=by omega
     simpa [if_neg e,if_neg k,pos] using h.2 j
 | move d=>
   refine⟨rfl,fun j=>?_⟩
   have m:=a0f w.d2 w.dB d
   cases d<;>simp [Tape.move_left_nth,Tape.move_right_nth,act,pos] at*
   · rw [h.2];congr 1;dsimp [pos] at*;omega
   · rw [h.2];congr 1;dsimp [pos] at*;omega
end N2
end
section
namespace F5
open K7 G3
def ev (mul:A→A→A) (f:ℕ→A):Term→A
 | .var i=>f i
 | .mul s t=>mul (ev mul f s) (ev mul f t)
def a1l (mul:A→A→A) (s t:Term):=
 ∀f:ℕ→A,ev mul f s=ev mul f t
def zd (R:Term→Term→Prop) (s t:Term):=
 ∀(A:Type) (mul:A→A→A),(∀u v,R u v→a1l mul u v)→a1l mul s t
lemma c28 (mul:A→A→A) (f:ℕ→A) (g:ℕ→Term) (s:Term):ev mul f (rg g s)=ev mul (fun i=>ev mul f (g i)) s:=by
 induction s<;>simp_all [rg,ev]
lemma sound {R s t} (h:p9 R s t):zd R s t:=by
 intro A mul models
 induction h with
 | refl=>exact fun _=>rfl
 | gen g=>exact models _ _ g
 | symm _ d=>exact fun f=>(d f).s
 | trans _ _ d k=>exact fun f=>(d f).trans (k f)
 | mul _ _ d k=>intro f;simp [ev,d f,k f]
 | subst g _ d=>intro f;rw [c28,c28];exact d _
def oy (R : Term → Term → Prop) : Setoid Term where
  r := p9 R
  iseqv := ⟨fun t => .refl t, fun h => .symm h,fun h k => .trans h k⟩
abbrev c4p (R):=Quotient (oy R)
def tH (R) (t:Term):c4p R:=Quotient.mk _ t
def k7 (R) (a b:c4p R):c4p R:=
 Quotient.liftOn₂ a b (fun u v=>tH R (.mul u v))
  (fun _ _ _ _ h k=>Quotient.sound (p9.mul h k))
lemma a7e (R g t):ev (k7 R) (fun i=>tH R (g i)) t=tH R (rg g t):=by
 induction t<;>simp_all [ev,rg];rfl
lemma b8s (R s t) (h:R s t):a1l (k7 R) s t:=by
 intro f
 let g i:=Classical.choose (Quotient.exists_rep (f i))
 let eq:f=fun i=>tH R (g i):=funext fun i=>(A00 (Quotient.exists_rep (f i))).symm
 rw [eq,a7e,a7e]
 exact Quotient.sound (p9.subst g (.gen h))
lemma c4y (t):rg OMA.S_tarski_finite_basis_semigroups.Term.var t=t:=by induction t<;>simp_all [rg]
lemma eC {R s t} (h:zd R s t):p9 R s t:=by
 let eq:tH R s=tH R t:=by simpa [a7e,c4y] using (h (c4p R) (k7 R) (b8s R) (fun i=>tH R (.var i)))
 exact Quotient.exact eq
lemma b1m (R s t):p9 R s t↔zd R s t:=⟨sound,eC⟩
lemma b23 {T:D8.k4} (d):ue T↔∃R:J (Term×Term),∀s t,(∀f:ℕ→F T.length,G8.val d f s=G8.val d f t)↔zd (fun u v=>(u,v)∈R) s t:=by
 rw [G8.b4b d]
 simp [b1m]
end F5
end
section
namespace F4
open B6 F3 H7 A6.e6
open A2 (w1 a4 r0 k0)
abbrev eS:=ℕ×kR×J (ℕ×ℕ)×W
structure s3 (e:eS) (r:ℕ) (allow:r0→Prop) (a1:k0) (w:W):Prop where
 yP:e.1=r
 k2:∀t,t∈e.2.1↔allow t
 s7:∀a b,(a,b)∈e.2.2.1↔a1 a b
 f1:e.2.2.2=w
 pos:0 < r
def pl (e:eS) (a b:ℕ) (t:r0) (c5:Z):=
 decide (a0 [a,b] e.2.2.2=d5 a b t c5)
def o6 (e:eS) (a b:ℕ) (t:r0):=decide (a≠b∧t.length+16=e.1∧t∈e.2.1)
def l4 (e:eS) (a b:ℕ) (t:r0):=o6 e a b t&&(pl e a b t false||pl e a b t true)
def cW (e:eS) (a b:ℕ) (t:r0) (c5:Z):=
 o6 e a b t&&decide ((a,b)∈e.2.2.1∨(b,a)∈e.2.2.1)&&pl e a b t c5
def o8 (e:eS) (d:J q4):=
 d.all (fun p=>decide (p.2≠e.1-2))&&decide (ae e.2.2.2 d)
def aX (e:eS) (a b:ℕ):=!(L2.n7 e.1 e.2.2.2 a b)
def r3 (e:eS) (d h:W):=
 (i3 d h).all fun p=>o8 e [(p.1,2),(p.2,0)]
def o4 (e:eS) (d h:W):=r3 e d h||r3 e h d
variable {e : eS} {r : Nat} {allow : r0 → Prop} {a1 : k0} {w : W}
lemma b0v (h:s3 e r allow a1 w) (a b t):l4 e a b t=true↔a4 r allow a1 w (.l4 a b t):=by
 simp only [l4,o6,pl,V6,Z9,U9,h.yP,h.f1,h.k2,a4,be]
 constructor
 · rintro⟨⟨m,d,k⟩,u|v⟩
   · exact⟨m,d,k,false,u⟩
   · exact⟨m,d,k,true,v⟩
 · simp_all
lemma a1h (h:s3 e r allow a1 w) (a b t c5):cW e a b t c5=true↔a4 r allow a1 w (.lI a b t c5):=by
 simp [cW,o6,pl,h.yP,h.f1,h.k2,h.s7,a4,and_assoc]
lemma qu (h:s3 e r allow a1 w) (d):o8 e d=true↔a4 r allow a1 w (.o8 d):=by
 simp [o8,h.yP,h.f1,a4]
lemma a2k (h:s3 e r allow a1 w) (a b):aX e a b=true↔a4 r allow a1 w (.aX a b):=by grind [aX,Bool.not_eq_true',a4,h.yP,h.f1,L2.b3k,h.pos,L2.n7]
lemma a6f (h:s3 e r allow a1 w) (m o):r3 e m o=true↔a4 r allow a1 w (A2.r3 m o):=by
 rw [C9.s4]
 simp only [r3,i3,Y3,U1,U2]
 constructor
 · intro t a d b k
   exact (qu h _).mp (t (a,b) ⟨a,d,b,k,rfl⟩)
 · rintro t _ ⟨a,d,b,k,rfl⟩
   exact (qu h _).mpr (t a d b k)
lemma qG (h:s3 e r allow a1 w) (d k):o4 e d k=true↔a4 r allow a1 w (A2.o4 d k):=by
 simp [o4,a6f h,A2.o4,a4]
variable {A X : Type} [A41 A] [A41 X]
lemma a2e [A40 X] {x:A→X} {l:A→J X} [rg:∀a,Decidable (x a∈l a)] (d:O x) (h:O l):O fun a=>@decide _ (rg a):=by
 let v:=B9.oH h
   ((Ψ (d.c (Δ (β:=X))) Θ).d.to₂)
 apply Primrec.of_eq v
 intro a
 apply Y7.mpr
 simp
lemma xP {f:A→eS} (d:O f):O fun x=>(f x).1:=Ω d
lemma a02 {f:A→eS} (d:O f):O fun x=>(f x).2.1:=Ω (Ξ d)
lemma b5v {f:A→eS} (d:O f):O fun x=>(f x).2.2.1:=
 Ω (Ξ (Ξ d))
lemma kG {f:A→eS} (d:O f):O fun x=>(f x).2.2.2:=
 Ξ (Ξ (Ξ d))
lemma yG {f : A → eS} {a b : A → ℕ} {t : A → r0} {v : A → Z}
    (o : O f) (d : O a) (h : O b) (m : O t) (k : O v) :
    O fun x => pl (f x) (a x) (b x) (t x) (v x) :=
  (Ψ (b07 (S3 d (S3 h A43)) (kG o))
    (yk d h m k)).d
lemma c09 {f : A → eS} {a b : A → ℕ} {t : A → r0}
    (h : O f) (k : O a) (m : O b) (d : O t) :
    O fun x => o6 (f x) (a x) (b x) (t x) :=
  (V3 (Y1 (Ψ k m))
    (V3 (Ψ (S5 (S6 d) (.const 16)) (xP h))
      (a2e d (a02 h)).primrecPred)).d
lemma lw {f : A → eS} {a b : A → ℕ} {t : A → r0}
    (m : O f) (d : O a) (h : O b) (k : O t) :
    O fun x => l4 (f x) (a x) (b x) (t x) :=
  S2 (c09 m d h k)
    (T1 (yG m d h k A42) (yG m d h k A39))
lemma b0y {f : A → eS} {a b : A → ℕ} {t : A → r0} {v : A → Z}
    (k : O f) (d : O a) (h : O b) (m : O t) (o : O v) :
    O fun x => cW (f x) (a x) (b x) (t x) (v x) :=
  S2 (S2 (c09 k d h m)
    (PrimrecPred.or (a2e (W8 d h) (b5v k)).primrecPred (a2e (W8 h d) (b5v k)).primrecPred).d)
    (yG k d h m o)
lemma a0q {f:A→eS} {p:A→J q4} (h:O f) (d:O p):O fun a=>o8 (f a) (p a):=by
 apply S2 _ (b2p (kG h) d)
 apply E0.rB d
 exact (Y1 (Ψ A45 (S9 ((xP h).c Δ) (.const 2)))).d.to₂
lemma a3c {f:A→eS} {a b:A→ℕ} (d:O f) (h:O a) (k:O b):O fun x=>aX (f x) (a x) (b x):=
 T2 (L2.b1r (xP d) (kG d) h k)
lemma uP {f:A→eS} {h d:A→W} (o:O f) (k:O h) (m:O d):O fun a=>r3 (f a) (h a) (d a):=by
 apply E0.rB (i8 k m)
 apply V0
 exact a0q (o.c Δ) (S3 (W8 A46 (.const 2)) (S3 (W8 A45 A37) A43))
lemma qD {f:A→eS} {o m:A→W} (k:O f) (d:O o) (h:O m):O fun a=>o4 (f a) (o a) (m a):=
 T1 (uP k d h) (uP k h d)
end F4
end
section
namespace G9
open B6 F3 H7
open A6.e6
variable {A : Type} [A41 A]
lemma lw {r:A→ℕ} {m:A→kR} {w:A→W} {a b:A→ℕ} (u:O r) (y:O m) (o:O w) (d:O a) (h:O b):O fun x=>vZ (r x) (m x) (w x) (a x) (b x):=by
 apply S2 (Y1 (Ψ d h)).d
 apply B9.oH (i8 y (.const [false,true]))
 apply V0
 let t:=Ω (Θ (α:=A) (β:=J Z×Z))
 exact (V3 (Ψ (S5 (S6 t) (.const 16)) (u.c Δ)) (Ψ ((b07 (S3 d (S3 h A43)) o).c Δ) (yk (d.c Δ) (h.c Δ) t (Ξ (Θ (α:=A) (β:=J Z×Z)))))).d
lemma b9p {r:A→ℕ} {h:A→kR} {w:A→W} {a b:A→ℕ} (k:O r) (o:O h) (d:O w) (m:O a) (u:O b):O fun x=>b4d (r x) (h x) (w x) (a x) (b x):=
 T1 (lw k o d m u) (lw k o d u m)
lemma qB {k:A→ℕ} {w:A→W} (h:O k) (d:O w):O fun x=>a7r (k x) (w x):=by
 apply B9.oH (B9.g2.c d h)
 apply V0
 apply E0.rB (d.c Δ)
 exact (C2.mem'.c Θ A47).d.to₂
lemma b8c {r:A→ℕ} {k:A→kR} {w:A→W} (m:O r) (o:O k) (h:O w):O fun x=>yV (r x) (k x) (w x):=by
 apply B9.oH (i8 h (i8 h h))
 apply V0
 let u1:=Δ (α:=A) (β:=ℕ×ℕ×ℕ)
 let d:=Θ (α:=A) (β:=ℕ×ℕ×ℕ)
 let a:=Ω d
 let b:=Ω (Ξ d)
 let c:=Ξ (Ξ d)
 exact S2 (S2 (V3 (Y1 (Ψ a b)) (V3 (Y1 (Ψ a c)) (Y1 (Ψ b c)))).d (b9p (m.c u1) (o.c u1) (h.c u1) a b))
   (b9p (m.c u1) (o.c u1) (h.c u1) a c)
lemma b25 {r:A→ℕ} {m:A→kR} {w:A→W} (v:O r) (y:O m) (k:O w):O fun x=>so (r x) (m x) (w x):=by
 apply B9.oH (i8 k (i8 k (a15.c k)))
 apply V0
 let u1:=Δ (α:=A) (β:=ℕ×ℕ×q4)
 let d:=Θ (α:=A) (β:=ℕ×ℕ×q4)
 let a:=Ω d
 let b:=Ω (Ξ d)
 let e:=Ξ (Ξ d)
 let z:=Ω e
 let u:=Y1 (Ψ a b)
 let o:=Y1 (Ψ z a)
 let ε:=Y1 (Ψ z b)
 let h:=S3 (W8 a A37)
   (S3 e (S3 (W8 b (.const 2)) A43))
 exact S2 (S2 (V3 u (V3 o ε)).d (lw (v.c u1) (y.c u1) (k.c u1) a b)) (b2p (k.c u1) h)
lemma a90 {r:A→ℕ} {w:A→W} (h:O r) (d:O w):O fun x=>pH (r x) (w x):=by
 apply E0.rB (i8 d d)
 apply V0
 exact (Y1 (Ψ (a2h (d.c Δ) A46 A45) (h.c Δ))).d
end G9
end
section
namespace M1
open Turing D2 C8 B5 N2
abbrev Sym (Γ:Type):=Option (Γ×Γ)
abbrev a5z (Γ Q:Type):=Q×Z×(Γ×Γ)
abbrev zQ (Γ Q:Type):=Q→Γ→Option (Q×TM0.Stmt Γ)
def xF (s:a5z Γ Q) (a:Sym Γ) (z:Q) (i:TM0.Stmt Γ):wZ (Sym Γ) (a5z Γ Q):=
 match i with
 | .move d=>
   let m:=iD s.2.1 a.isNone d
   ⟨(z,m.1,s.2.2),a,m.2⟩
 | .write b=>
   let h:=if a.isNone then put s.2.1 s.2.2 b else s.2.2
   ⟨(z,s.2.1,h),a.map (fun v=>put s.2.1 v b),.stay⟩
def xr (M:zQ Γ Q) (s:a5z Γ Q) (a:Sym Γ):=
 (M s.1 (choose s.2.1 (a.getD s.2.2))).map (fun (z,i)=>xF s a z i)
lemma a1 (s:a5z Γ Q) (a:Sym Γ) (z i):(xF s a z i).bH=none↔a=none:=by
 cases i<;>cases a<;>simp [xF]
lemma iG (s:a5z Γ Q) (z i):(xF s none z i).aI≠.left:=by
 cases s with | mk q p=>
   let ⟨b,h⟩:=p
   cases i with
   | write=>exact dk.noConfusion
   | move d=>cases d<;>cases b<;>exact dk.noConfusion
variable [Inhabited Γ]
variable (aCode : Sym Γ ≃ Fin g) (sCode : a5z Γ Q ≃ Fin r)
def dO (i:wZ (Sym Γ) (a5z Γ Q)):wZ (F g) (F r):=
 ⟨sCode i.state,aCode i.bH,i.aI⟩
def sx (M : zQ Γ Q) (c6 : Q) (d : Γ×Γ) : a6 g r where
  c7 := aCode none
  blank := aCode (some (default,default))
  bS := by
    intro h
    let m := aCode.injective h
    cases m
  c6 := sCode (c6,false,d)
  l5 z a := (xr M (sCode.symm z) (aCode.symm a)).map (dO aCode sCode)
  ox := by
    intro z a i e
    rcases A20.mp e with ⟨j,h,rfl⟩
    rcases A20.mp h with ⟨⟨u,k⟩,_,rfl⟩
    change aCode _ = aCode none ↔ a = aCode none
    rw [aCode.injective.eq_iff,a1,Equiv.symm_apply_eq]
  dw := by
    intro z i e
    simp only [Equiv.symm_apply_apply] at e
    rcases A20.mp e with ⟨j,h,rfl⟩
    rcases A20.mp h with ⟨⟨u,k⟩,_,rfl⟩
    exact iG (sCode.symm z) u k
def af (f:Int→Γ) (p:ℕ):Sym Γ:=if p=0 then none else some (jv f p)
def vX (w:pg Γ Q):a5z Γ Q:=(w.state,w.d2,jv w.dL 0)
def hH (w:pg Γ Q):r4 g r:=
 ⟨fun j=>aCode (af w.dL j),w.dB,sCode (vX w)⟩
omit [Inhabited Γ] in
lemma c55 (w:pg Γ Q):choose w.d2 ((af w.dL w.dB).getD (jv w.dL 0))=w.dL (pos w):=by grind [af,wN,pos]
lemma a64 (M c6 d) (w : pg Γ Q) :
    f7 (sx aCode sCode M c6 d) (hH aCode sCode w)=
      (M w.state (w.dL (pos w))).map (fun (z,i) =>
        dO aCode sCode (xF (vX w) (af w.dL w.dB) z i)) := by
  simp [f7,sx,hH,Equiv.symm_apply_apply,xr,vX,c55,Option.map_map]
  rfl
lemma c2c (M : zQ Γ Q) (c6 : Q) (m : Γ×Γ) (w : pg Γ Q) (z i)
    (e : M w.state (w.dL (pos w)) = some (z,i)) :
    jZ (sx aCode sCode M c6 m) (hH aCode sCode w)=
      hH aCode sCode (act w z i) := by
  rw [jZ,a64,e]
  let k : (af w.dL w.dB).isNone = decide (w.dB = 0) := by
    cases w.dB <;> simp [af]
  cases i with
  | move d =>
    simp [xF,dO,hH,vX,act,B8.od,k]
  | write b =>
    let o : pos w = fC w.d2 w.dB := rfl
    let head : jv (Function.update w.dL (pos w) b) 0=
        (if (af w.dL w.dB).isNone then put w.d2 (jv w.dL 0) b else jv w.dL 0) := by
      rw [o,xR,k]
      by_cases h : w.dB = 0 <;> simp [h,eq_comm]
    let u : y3 (fun j=>aCode (af w.dL j)) w.dB
          (aCode ((af w.dL w.dB).map (fun v => put w.d2 v b))) =
        fun j => aCode (af (Function.update w.dL (pos w) b) j) := by
      funext j
      by_cases e : j = w.dB
      · subst j; by_cases h : w.dB = 0 <;> simp [y3,af,h,o,xR]
      · grind [y3, af, xR]
    simp [xF,dO,hH,vX,act,jS,head] at *
    congr 1
end M1
end
section
namespace G7
open A2 (r0 a4 w1 k0 q9)
open F4 H7 F3
open A6.e6
def r1 (e:eS) (o i a:ℕ):=
 decide (j2 i)&&(e9 e.2.2.2).any (fun p=>decide (ae e.2.2.2 [(o,i),(a,p.2),(o,i+1)]))
def bf (e:eS):W→Z
 | []=>true
 | a::t=>t.all (aX e a)&&bf e t
def c06 (e:eS) (o i:ℕ) (d:W):=
 decide (d.length=5)&&bf e (o::d)&&
  d.all (fun a=>decide (e.2.2.2.count a=e.1)&&r1 e o i a)
def cJ (e:eS) (o i:ℕ) (z8:q9):Z:=
 match z8 with
 | .l9 a=>r1 e o i a&&decide (e.2.2.2.count a < e.1)
 | .x7 d=>c06 e o i d
variable {e : eS} {r : Nat} {allow : r0 → Prop} {a1 : k0} {w : W}
lemma b9y (h:s3 e r allow a1 w) (o i a):r1 e o i a=true↔a4 r allow a1 w (.r1 o i a):=by
 simp only [r1,V6,U9,X7,h.f1,a4,f2]
 apply and_congr_right
 intro _
 constructor
 · rintro⟨p,_,s⟩;exact⟨p.2,s⟩
 · rintro⟨j,s⟩;exact⟨(a,j),s.subset (by simp),s⟩
lemma b2a (h:s3 e r allow a1 w) (d):bf e d=true↔a4 r allow a1 w (A2.u9 d):=by
 induction d with
 | nil=>simp [bf,A2.u9,a4]
 | cons a d k=>
   simp [bf,A2.u9,a4,C9.iv,k,a2k h]
lemma b5y (h:s3 e r allow a1 w) (o i d):cJ e o i d=true↔a4 r allow a1 w (A2.i7 r o i d):=by
 cases d with
 | l9 a=>simp [cJ,b9y h,h.f1,h.yP,A2.i7,a4]
 | x7 k=>
   simp [cJ,c06,b9y h,h.f1,h.yP,b2a h,A2.i7,C9.iv,a4,and_assoc]
variable {A : Type} [A41 A]
lemma b9v {e:A→eS} {o i a:A→ℕ} (d:O e) (k:O o) (h:O i) (m:O a):O fun x=>r1 (e x) (o x) (i x) (a x):=by
 let o2:O fun x=>decide (j2 (i x)):=by
   apply Primrec.of_eq (a2e h (T8 [0,1,3,5,7,9,11]))
   intro x
   apply Y7.mpr
   simp [j2]
   exact decide_eq_true_iff.symm
 apply S2 o2
 apply B9.oH (a15.c (kG d))
 apply V0
 let cons:=@A22 q4 _
 let o':=k.c (Δ (β:=q4))
 let i':=h.c (Δ (β:=q4))
 exact b2p ((kG d).c Δ) (cons.c (o'.pair i') (cons.c (W8 (m.c Δ) A45) (cons.c (o'.pair (A16.c i')) A43)))
lemma b1o {e:A→eS} {l:A→W} (d:O e) (o:O l):O fun x=>bf (e x) (l x):=by
 let h (x:A) (p:ℕ×W×Z):=p.2.1.all (aX (e x) p.1)&&p.2.2
 let m:Primrec₂ h:=by
   apply V0
   apply S2 _ (Ξ A45)
   apply E0.rB (Ω A45)
   exact (a3c ((d.c Δ).c Δ) (A46.c Δ) Θ).to₂
 apply (Primrec.list_rec o A39 m).q
 intro x
 induction l x with
 | nil=>rfl
 | cons a u k=>exact Φ (fun b=>h x (a,u,b)) k
lemma c2z {e:A→eS} {o i:A→ℕ} {m:A→W} (d:O e) (k:O o) (u:O i) (h:O m):O fun x=>c06 (e x) (o x) (i x) (m x):=by
 apply S2 (S2 (Ψ (S6 h) (.const 5)).d (b1o d (S3 k h)))
 apply E0.rB h
 exact (S2 (Ψ (C2.count'.c ((kG d).c Δ) Θ) ((xP d).c Δ)).d (b9v (d.c Δ) (k.c Δ) (u.c Δ) Θ)).to₂
lemma b5o {e : A → eS} {o i : A → ℕ} {d : A → q9}
    (h : O e) (m : O o) (k : O i) (u : O d) :
    O fun x => cJ (e x) (o x) (i x) (d x) := by
  let a (x : A) (z : ℕ) := r1 (e x) (o x) (i x) z && decide ((e x).2.2.2.count z < (e x).1)
  let v : Primrec₂ a := S2
    (b9v (h.c Δ) (m.c Δ) (k.c Δ) Θ)
    (Z2.c (C2.count'.c ((kG h).c Δ) Θ) ((xP h).c Δ)).d
  let b (x : A) (xs : W) := c06 (e x) (o x) (i x) xs
  let y : Primrec₂ b := c2z (h.c Δ) (m.c Δ) (k.c Δ) Θ
  apply (Primrec.sumCasesOn (a8y.c u) v y).q
  intro x
  cases d x <;> rfl
end G7
end
section
namespace G7
open A2 (r0 a4 k0 k8)
open F4 F3 A6.e6
def zk (e:eS) (a b:ℕ) (p:F 5) (d:Z):=
 let i:=3+2*p.val
 let x:=if d then b else a
 let y:=if d then a else b
 decide (a≠b∧e.2.2.2.count a=e.1∧e.2.2.2.count b=e.1)&&o4 e [a] [b]&&
   o8 e [(x,i),(y,i),(x,i+1),(y,i+1)]
def r9 (e:eS) (a b:ℕ):k8→Z
 | .l4 t v=>if v then l4 e b a t else l4 e a b t
 | .y7 p v=>zk e a b p v
lemma b7k {e r} {d:r0→Prop} {a1 w} (h:s3 e r d a1 w) (a b c):r9 e a b c=true↔a4 r d a1 w (A2.r9 r a b c):=by
 cases c with
 | l4 t v=>cases v<;>simp [r9,A2.r9,b0v h]
 | y7 p v=>
   simp [r9,zk,A2.r9,qG h,qu h,h.yP,h.f1,A2.dJ,a4,and_assoc]
variable {A : Type} [A41 A]
lemma vI {e:A→eS} {a b:A→ℕ} {p:A→F 5} {v:A→Z} (d:O e) (h:O a) (k:O b) (u:O p) (o:O v):O fun x=>zk (e x) (a x) (b x) (p x) (v x):=by
 let i:=S5 (.const 3) (T0 (.const 2) (Primrec.fin_val.c u))
 let cond:=Ψ o A39
 let x:=W6 cond k h
 let y:=W6 cond h k
 let cons:=@A22 q4 _
 let m:=cons.c (x.pair i) (cons.c (y.pair i)
   (cons.c (x.pair (A16.c i)) (cons.c (y.pair (A16.c i)) A43)))
 exact S2 (S2 (V3 (Y1 (Ψ h k)) (V3 (Ψ (C2.count'.c (kG d) h) (xP d)) (Ψ (C2.count'.c (kG d) k) (xP d)))).d (qD d (S3 h A43) (S3 k A43))) (a0q d m)
lemma b8i {e : A → eS} {a b : A → ℕ} {c : A → k8}
    (d : O e) (h : O a) (k : O b) (m : O c) :
    O fun x => r9 (e x) (a x) (b x) (c x) := by
  let f (x : A) (p : r0 × Z) := if p.2 then l4 (e x) (b x) (a x) p.1 else l4 (e x) (a x) (b x) p.1
  let u : Primrec₂ f := W6 (Ψ A45 A39)
    (lw (d.c Δ) (k.c Δ) (h.c Δ) A46)
    (lw (d.c Δ) (h.c Δ) (k.c Δ) A46)
  let g (x : A) (p : F 5 × Z) := zk (e x) (a x) (b x) p.1 p.2
  let o : Primrec₂ g := vI (d.c Δ) (h.c Δ) (k.c Δ)
    A46 A45
  apply (Primrec.sumCasesOn (a6s.c m) u o).q
  intro x
  cases c x <;> rfl
end G7
end
section
namespace E2
open A2 B0 F4
abbrev a9 (a:h7):=[a.a2,a.a7]
def a1f (e:eS) (a i b j:ℕ):=o8 e [(a,i),(b,j)]
def rE (e:eS) (a:h7):=l4 e a.a2 a.a7 a.b5
def kX (e:eS) (a:h7) (c5:Z):=cW e a.a2 a.a7 a.b5 c5
def y7 (e:eS) (p:ℕ) (a b:h7):=
 let i:=3+2*p
 rE e a&&(rE e b&&(F4.o4 e (a9 a) (a9 b)&&o8 e [(a.a2,i),(a.a7,i),(b.a2,i),(b.a7,i),(a.a2,i+1),(a.a7,i+1),(b.a2,i+1),(b.a7,i+1)]))
lemma b2l (h:s3 e r allow a1 w) (p a b):y7 e p a b=true↔a4 r allow a1 w (j5 p a b):=by
 simp [y7,rE,b0v h,qG h,qu h]
 exact Iff.intro (fun ⟨a,b,c,d⟩=>⟨a,b,c,d,trivial⟩) (fun ⟨a,b,c,d,_⟩=>⟨a,b,c,d⟩)
def lm (e : eS) (n : ℕ) (a b : h7) :=
  B6.k5 n a.b5 b.b5 && (y7 e (if (e7 n).m1 a.b5 then 1 else 0) a b &&
    a1f e a.a2 (13+a.b5.length) b.a2 (13+a.b5.length))
def qd (e : eS) (n : ℕ) (a b : h7) :=
  B6.s5 n a.b5 b.b5 && y7 e (if (e7 n).n9 a.b5 then 3 else 2) a b
def nF (e:eS) (n:ℕ) (a b:h7):Dir→Z
 | .right=>lm e n a b | .left=>lm e n b a | .r5=>qd e n a b | .up=>qd e n b a
lemma zP (h : s3 e r allow a1 w) (n a b) : lm e n a b = true ↔ a4 r allow a1 w (j7 (e7 n) a b) := by
  simp [lm,a1f,B6.yO,b2l h,qu h]
  exact Iff.intro (fun ⟨a,b,c⟩=>⟨a,b,c,trivial⟩) (fun ⟨a,b,c,_⟩=>⟨a,b,c⟩)
lemma a5f (h : s3 e r allow a1 w) (n a b) : qd e n a b = true ↔ a4 r allow a1 w (s6 (e7 n) a b) := by
  simp [qd,B6.a1a,b2l h]; rfl
lemma b6k (h : s3 e r allow a1 w) (n a b d) : nF e n a b d = true ↔ a4 r allow a1 w (w6 (e7 n) a b d) := by
  cases d with
  | right => exact zP h n a b
  | left => exact zP h n b a
  | r5 => exact a5f h n a b
  | up => exact a5f h n b a
def w8 (b:Z) (a:h7):=if b then a.a7 else a.a2
def c00 (e:eS) (n:ℕ) (f:b0):=
 kX e f.a8 f.c5&&(nF e n f.a8 f.b f.aI&&(nF e n f.a8 f.c f.aI&&aX e (w8 f.g4 f.b) (w8 f.g4 f.c)))
lemma c51 (h : s3 e r allow a1 w) (n f) : c00 e n f = true ↔ a4 r allow a1 w (f.g1 (e7 n)) := by
  simp [c00,kX,a1h h,b6k h,a2k h]
  exact Iff.intro (fun ⟨a,b,c,d⟩=>⟨a,b,c,d,trivial⟩) (fun ⟨a,b,c,d,_⟩=>⟨a,b,c,d⟩)
def om (e:eS) (n a b:ℕ):=
 (A3.gb e.2.2.2 e.2.1).any fun f=>decide (f.a8.a2=a∧f.a8.a7=b)&&c00 e n f
lemma a8t (M : b2 n) (h : s3 e r (d3 M) a1 w) (k2 : e.2.1 = A3.k2 M) (a b) :
    om e n a b = true ↔ ∃ f : b0, f.a8.a2 = a ∧ f.a8.a7 = b ∧ a4 r (d3 M) a1 w (f.g1 (e7 n)) := by
  simp [om,c51 h,h.f1,k2]
  constructor
  · rintro ⟨f,_,⟨k,m⟩,d⟩; exact ⟨f,k,m,d⟩
  · rintro ⟨f,k,m,d⟩; exact ⟨f,A3.b4a M f d,⟨k,m⟩,d⟩
end E2
end
section
namespace G9
open B6 F3 B0 C1
def je (r i:ℕ):=(fB r)[i]?.getD []
def gS (r:ℕ) (d:kR) (w:W):=
 F0.b3h r w&&pH r w&&
  ((a7r 4 w&&yV r d w)||(a7r 3 w&&so r d w))
lemma b39 {r:ℕ} (pos:0 < r) (M:b2 n) (w:W):gS r (A3.k2 M) w=true↔A1.g7 r w∧A7.d0 r w∧D0.aH w r (d3 M):=by
 simp [gS,F0.a0o,yA pos,a8m,a4h,zS,D0.aH,and_assoc]
def zN (i:j8 r allow):=i.pos.val
lemma a9b:Function.Injective (@zN r allow):=by
 rintro⟨i,_,_,_⟩ ⟨j,_,_,_⟩ h
 cases A15 h
 rfl
def fU (r:ℕ) (d:kR):=
 (List.range (fB r).length).filter fun i=>gS r d (je r i)
lemma b9x (r) (i:F (fB r).length):je r i.val=(fB r).get i:=by
 simp [je,i.isLt]
lemma a9e {n:ℕ} (d:J (F n)):d.attach.map (fun x=>x.val.val)=d.map Fin.val:=
 @List.attach_map_val (F n) ℕ d Fin.val
lemma a4u {r:ℕ} (pos:0 < r) (M:b2 n):(A3.q8 pos M).fq.map zN=fU r (A3.k2 M):=by
 unfold fU
 rw [←bg,List.filter_map]
 unfold A3.q8
 simp only [A3.aQ.map,A3.mq,A3.hT,W5,W3,zN]
 rw [a9e]
 apply Φ (List.map Fin.val)
 apply Y2
 intro a _
 apply Y7.mpr
 simp only [U9,b9x,b39 pos]
def q8 (r:ℕ) (d:kR):J D9.iW:=
 (D8.e0 (fU r d)).map fun i=>(je r i,none)
lemma yJ {r:ℕ} (pos:0 < r) (M:b2 n):q8 r (A3.k2 M)=D9.a5 (dD (A3.q8 pos M)) D9.rT:=by
 unfold q8
 rw [←a4u pos,←C2.fT zN a9b,W5]
 unfold D9.a5 dD
 apply X3
 intro i _
 change (je r i.pos.val,none)=_
 rw [b9x]
 rfl
variable {A : Type} [A41 A]
lemma yX:O fB:=
 B9.g2.c (.const (List.range 4)) (T0 (.const 4) X9)
lemma a17:Primrec₂ je:=
 S8 (Z4.c (yX.c Δ) Θ) A43
lemma c57 {r:A→ℕ} {m:A→kR} {w:A→W} (h:O r) (k:O m) (d:O w):O fun a=>gS (r a) (m a) (w a):=
 S2 (S2 (L1.ve h d) (a90 h d))
  (T1 (S2 (qB (.const 4) d) (b8c h k d)) (S2 (qB (.const 3) d) (b25 h k d)))
lemma a8x {r:A→ℕ} {h:A→kR} (m:O r) (o:O h):O fun a=>q8 (r a) (h a):=by
 let w:=a17.c (m.c (Δ (β:=ℕ))) Θ
 let b3:Primrec₂ (fun a i=>gS (r a) (h a) (je (r a) i)):=
   c57 (m.c Δ) (o.c Δ) w
 exact V5 (C2.e0'.c (B9.filter (X1.c (S6 (yX.c m))) b3)) (W8 w A44).to₂
end G9
end
section
namespace R8
open Turing D2 C8 B5 B8
open P1 N2 M1
def b1n (eL:Γ→Z) (w:pg Γ Q):=∀p,eL (w.dL p)=true↔p=0
lemma c4a (eL:Γ→Z) (M:zQ Γ Q) (w:pg Γ Q) (m7:∀q a z b,M q a=some (z,.write b)→eL b=eL a) {z i} (step:M w.state (w.dL (pos w))=some (z,i)) (h:b1n eL w):b1n eL (act w z i):=by
 cases i with
 | move d=>exact h
 | write b=>
   intro p
   change eL (Function.update w.dL (pos w) b p)=true↔p=0
   by_cases eq:p=pos w
   · subst p;simpa [m7 _ _ _ _ step] using h (pos w)
   · simpa [Function.update_of_ne eq] using h p
variable [Inhabited Γ] [Inhabited Q]
variable (aCode : Sym Γ ≃ Fin g) (sCode : a5z Γ Q ≃ Fin r)
lemma b1p (M : TM0.Machine Γ Q) (k : Γ×Γ) (eL : Γ → Z)
    (m7 : ∀ q a z b, M q a = some (z,.write b) → eL b = eL a)
    {u v : TM0.Cfg Γ Q} (k3 : StateTransition.Reaches (TM0.step M) u v)
    (w₀ : pg Γ Q) (d₀ : qZ w₀ u) (m₀ : b1n eL w₀) :
    ∃ w, qZ w v ∧ b1n eL w ∧
      eR (sx aCode sCode M default k)
        (hH aCode sCode w₀) (hH aCode sCode w) := by
  induction k3 with
  | refl => exact ⟨_,d₀,m₀,0,rfl⟩
  | @tail a b _ step ih =>
    let ⟨w,d,m,h⟩ := ih
    let ⟨q,T⟩ := a
    rcases A20.mp step with ⟨⟨z,i⟩,e,rfl⟩
    let x : T.head = w.dL (pos w) := by simpa using d.2 0
    let o : M w.state (w.dL (pos w)) = some (z,i) := by rw [d.1,←x]; exact e
    exact ⟨_,a9q d z i,c4a eL M w m7 o m,
      P1.trans h (single (c2c aCode sCode M default k w z i o))⟩
end R8
end
section
namespace Q1
open Turing D2 C8 B5 B8
open N2 M1
structure a85 (Γ:Type) [Inhabited Γ] where
 first:Γ
 q7:Γ
 s0:Z→Γ
 ink:∀b,s0 b≠default
 e0:s0 false≠s0 true
 eL:Γ→Z
 al:eL first=true∧eL q7=false∧eL default=false∧∀b,eL (s0 b)=false
variable [Inhabited Γ]
def xL (C:a85 Γ) (x:J Z):=C.first::C.q7::x.map C.s0
def w4 (C:a85 Γ) (x:J Z):Int→Γ
 | .negSucc _=>default
 | .ofNat 0=>C.first
 | .ofNat 1=>C.q7
 | .ofNat (i+2)=>(x[i]?).elim default C.s0
lemma a6w (C:a85 Γ) (x:J Z) (i:Int):(Tape.mk₁ (xL C x)).nth i=w4 C x i:=by
 cases i with
 | negSucc n=>
   change (ListBlank.mk ([]:J Γ)).nth n=default
   simp [ListBlank.nth_mk]
 | ofNat n=>
   change (Tape.mk' _ (ListBlank.mk (xL C x))).nth (n:Int)=_
   rw [Tape.mk'_nth_nat,ListBlank.nth_mk,List.getI_eq_getElem?_getD]
   cases n with
   | zero=>rfl
   | succ n=>
     cases n with
     | zero=>rfl
     | succ n=>
       simp [xL,List.getElem?_cons_succ,List.getElem?_map,w4]
       cases x[n]?<;>rfl
lemma cW (C:a85 Γ) (x p):C.eL (w4 C x p)=true↔p=0:=by
 let ⟨one,two,b,all⟩:=C.al
 cases p with
 | negSucc n=>simp [w4,b]
 | ofNat n=>
   cases n with
   | zero=>simp [w4,one]
   | succ n=>
     cases n with
     | zero=>simp [w4,two]
     | succ n=>cases e:x[n]?<;>simp [w4,e,b,all]<;>omega
def qe [Inhabited Q] (C:a85 Γ) (x:J Z):pg Γ Q:=
 ⟨w4 C x,false,0,default⟩
lemma a70 [Inhabited Q] (C:a85 Γ) (x:J Z):qZ (qe (Q:=Q) C x) (TM0.init (xL C x)):=by
 refine⟨rfl,fun i=>?_⟩
 simpa [TM0.init,qe,pos,fC] using a6w C x i
variable [Inhabited Q]
variable (aCode : Sym Γ ≃ Fin g) (sCode : a5z Γ Q ≃ Fin r)
def xM (M : zQ Γ Q) (C : a85 Γ) :
    d6 (sx aCode sCode M default (C.first,C.q7)) where
  c5 b := aCode (some (default,C.s0 b))
  a8f b eq := by
    let d := aCode.injective eq
    cases d
  ink b eq := C.ink b (Φ Prod.snd (W7 (aCode.injective eq)))
  e0 eq := C.e0 (Φ Prod.snd (W7 (aCode.injective eq)))
lemma a2r (M) (C : a85 Γ) (x) :
    (fun j => aCode (af (w4 C x) j))=
      s8 _ (xM aCode sCode M C) x := by
  funext j; cases j with
  | zero => rfl
  | succ j =>
    change aCode (some (jv (w4 C x) (j+1))) = (x[j]?).elim (aCode (some (default,default)))
        (fun b => aCode (some (default,C.s0 b)))
    let left : fC false (j+1) = Int.negSucc j := by simp [fC]; omega
    let right : fC true (j+1) = Int.ofNat (j+2) := by simp [fC]; omega
    simp only [jv,left,right,w4]
    cases x[j]? <;> rfl
lemma f8 (M) (C : a85 Γ) (x) :
    hH aCode sCode (qe (Q:=Q) C x)=
      q2 _ (xM aCode sCode M C) x := by
  change (⟨_,0,sCode (default,false,jv (w4 C x) 0)⟩ : r4 g r)=
    ⟨_,0,sCode (default,false,(C.first,C.q7))⟩
  dsimp only [qe]
  rw [a2r aCode sCode M C x]
  rfl
end Q1
end
section
namespace G7
open A2 (r0 a4 k0 k8 d4)
open F4 F3 E2
abbrev bG:=ℕ×k8
def b9k (e:eS) (s:ℕ×Z) (b:bG):=(b.1,s.2&&r9 e s.1 b.1 b.2)
def x9 (e:eS) (s:ℕ×Z) (d:J bG):=d.foldl (b9k e) s
def uq (e:eS) (s:d4):=
 let c6:=if s.w2 then s.a8.a7 else s.a8.a2
 let last:=x9 e (c6,true) s.q1
 cW e s.a8.a2 s.a8.a7 s.a8.b5 s.c5&&decide (s.q1.length≤6)&&
   last.2&&cJ e last.1 s.g3 s.z8
variable {e : eS} {r : Nat} {allow : r0 → Prop} {a1 : k0} {w : W}
lemma c4n (h:s3 e r allow a1 w) (s:ℕ×Z) (k i d):((x9 e s k).2=true∧cJ e (x9 e s k).1 i d=true)↔s.2=true∧a4 r allow a1 w (A2.mW r s.1 k (fun a=>A2.i7 r a i d)):=by
 induction k generalizing s with
 | nil=>simp [x9,List.foldl_nil,A2.mW,b5y h]
 | cons b k m=>
   change (_∧_)↔s.2=true∧a4 r allow a1 w (.z6 _ _)
   rw [show x9 e s (b::k)=x9 e (b9k e s b) k by rfl,m]
   simp [b9k,a4,b7k h,and_assoc]
lemma c5g (h:s3 e r allow a1 w) (s:d4):uq e s=true↔a4 r allow a1 w (s.g1 r):=by
 simp [uq,and_assoc,c4n h,true_and,a1h h,A2.d4.g1,A2.dJ,a4,A2.o5,and_true]
variable {A : Type} [A41 A]
lemma c4x {e:A→eS} {s:A→ℕ×Z} {k:A→J bG} (m:O e) (o:O s) (u:O k):O fun a=>x9 (e a) (s a) (k a):=by
 let step (a:A) (p:(ℕ×Z)×bG):=b9k (e a) p.1 p.2
 apply Primrec.list_foldl (h:=step) u o
 apply V0
 let p:=Θ (α:=A) (β:=(ℕ×Z)×bG)
 let j:=Ω (Ξ p)
 exact j.pair (S2 (Ξ (Ω p)) (b8i (m.c Δ) (Ω (Ω p)) j (Ξ (Ξ p))))
lemma c5k {e : A → eS} {s : A → d4} (v : O e) (x : O s) :
    O fun a => uq (e a) (s a) := by
  let z := a32.c x
  let kt := Ω z
  let a := bZ.c kt
  let b := kh.c kt
  let h := Ξ z
  let o := Ξ h
  let m := Ξ o
  let q1 := Ω m
  let k := Ξ m
  let c6 := W6 (Ψ (Ω o) A39) b a
  let last := c4x v (c6.pair A39) q1
  exact S2 (S2 (S2 (b0y v a b (ug.c kt) (Ω h))
    (Primrec.nat_le.c (S6 q1) (.const 6)).d) (Ξ last))
    (b5o v (Ω last) (Ω k) (Ξ k))
def oF (e:eS) (a b:ℕ):=
 (A3.a3r e.2.2.2 e.2.1).any fun s=>
  decide (s.a8.a2=a∧s.a8.a7=b)&&uq e s
lemma a9y {e:A→eS} {a b:A→ℕ} (d:O e) (h:O a) (k:O b):O fun x=>oF (e x) (a x) (b x):=by
 apply B9.oH (c3s (kG d) (a02 d))
 apply V0
 let s:=Θ (α:=A) (β:=d4)
 let kt:=Ω (a32.c s)
 exact S2 (V3 (Ψ (bZ.c kt) (h.c Δ)) (Ψ (kh.c kt) (k.c Δ))).d (c5k (d.c Δ) s)
lemma a92 (M:B0.b2 n) {e:eS} {r:ℕ} {a1:k0} {w:W} (h:s3 e r (B0.d3 M) a1 w) (o:e.2.1=A3.k2 M) (a b):oF e a b=true↔∃s:d4,s.a8.a2=a∧s.a8.a7=b∧a4 r (B0.d3 M) a1 w (s.g1 r):=by
 simp [oF,c5g h,h.f1,o]
 constructor
 · rintro⟨s,_,⟨k,m⟩,d⟩;exact⟨s,k,m,d⟩
 · rintro⟨s,k,m,d⟩;exact⟨s,A3.b4v M s d,⟨k,m⟩,d⟩
end G7
end
section
namespace E2
open A2 B0 F4
def a3b (b p:Z):=if b then p else true
def b2k (ru : eS) (n : ℕ) (e : a3) :=
  let a := e.a
  let d := e7 n
  a3b (!d.right a.b5) (lm ru n a e.right) &&
    (a3b (!d.left a.b5) (lm ru n e.left a) &&
    (a3b (!d.f4 a.b5) (qd ru n a e.r5) &&
    (a3b (!d.iH a.b5) (qd ru n e.up a) &&
     a3b (!d.right a.b5 && !d.f4 a.b5) (qd ru n e.right e.p3 && lm ru n e.r5 e.p3))))
lemma c2s (h : s3 ru r allow a1 w) (n) (e : a3) :
    b2k ru n e = true ↔ a4 r allow a1 w (ag (e7 n) e) := by
  have eL {v : Z} {z : w1} (b : Z) (hv : v = true ↔ a4 r allow a1 w z) :
      a3b b v = true ↔ a4 r allow a1 w (fe b z) := by cases b <;> simp [a3b,fe,a4,hv]
  let d : (qd ru n e.right e.p3 && lm ru n e.r5 e.p3) = true ↔
      a4 r allow a1 w (.z6 (s6 (e7 n) e.right e.p3) (j7 (e7 n) e.r5 e.p3)) := by
    simp [a5f h,zP h]; rfl
  simp [b2k,eL _ (zP h ..),eL _ (a5f h ..),eL _ d]
  simp [ag,dJ,a4,and_true]
def a5a (ru : eS) (n : ℕ) (e : a3) :=
  let a := e.a; let b := e.b; let d := e7 n
  if n5 d a && d.f4 a.b5 then
    (d.iH b.b5 && d.left b.b5 && !d.n9 b.b5 && !d.m1 b.b5) &&
    ((y7 ru 4 a b || y7 ru 4 b a) && a1f ru b.a2 0 a.a2 0)
  else
    let next := if n5 d a then e.r5 else if d.n9 a.b5 then e.left else e.right
    decide (next = b) && a1f ru a.a2 0 b.a2 0
lemma c12 (h : s3 ru r allow a1 w) (n e) :
    a5a ru n e = true ↔ a4 r allow a1 w (g5 (e7 n) e) := by
  dsimp only [a5a,g5]
  split <;> simp [dJ,a4,b2l h,a1f,qu h,
    aA,and_true]
def b2b (ru:eS) (n:ℕ) (e:a3):=
 kX ru e.a true&&(kX ru e.b false&&(b2k ru n e&&a5a ru n e))
lemma c2h (h : s3 ru r allow a1 w) (n) (e : a3) :
    b2b ru n e = true ↔ a4 r allow a1 w (e.g1 (e7 n)) := by
  simp [b2b,kX,a1h h,c2s h,c12 h]
  simp [a3.g1,dJ,a4,o5,and_true]
def vU (d h:J ℕ):=d.all (fun x=>decide (x∈h))&&h.all (fun y=>decide (y∈d))
lemma b3k (d k):vU d k=true↔∀x,x∈d↔x∈k:=by
 simp [vU]
 exact⟨fun ⟨f,g⟩ x=>⟨f x,g x⟩,fun h=>⟨fun x=>(h x).1,fun y=>(h y).2⟩⟩
def ru (r:ℕ) (d:J (J Z)) (w:J ℕ) (k:b3l):eS:=(r,d,[(k.1,k.2.1),(k.2.2.1,k.2.2.2)],w)
def wX (r n : ℕ) (d : J (J Z)) (w : J ℕ) (k : b3l) :=
  F0.b3h r w && (A3.kg w d).any fun e =>
    decide (e.a.a2 = k.1 ∧ e.a.a7 = k.2.1 ∧ e.b.a2 = k.2.2.1 ∧ e.b.a7 = k.2.2.2) &&
    (vU w (J0.a5 (e7 n) e) && b2b (ru r d w k) n e)
lemma c2b (M : b2 n) (ζ : 0 < r) (w k) :
    wX r n (A3.k2 M) w k = true ↔ kE M r w k := by
  let h : s3 (ru r (A3.k2 M) w k) r (d3 M)
      (C0.s7 k.1 k.2.1 k.2.2.1 k.2.2.2) w :=
    ⟨rfl,fun _ => A3.cL,fun _ _ => by rcases k with ⟨a,b,c,d⟩; simp [ru,C0.s7],rfl,ζ⟩
  simp only [wX,V6,F0.a0o,X7,U9,
    b3k,c2h h,kE]
  constructor
  · rintro ⟨b9,e,_,⟨a,b,c,d⟩,o,m⟩; exact ⟨b9,e,a,b,c,d,o,m⟩
  · rintro ⟨b9,e,a,b,c,d,o,m⟩
    let ⟨z,u,v,ε,x,y⟩ := zh b9 (A3.k2 M)
      (fun _ η => A3.cL.mpr η) e m
    exact ⟨b9,z,A3.a34 z y,⟨u ▸ a,u ▸ b,v ▸ c,v ▸ d⟩,ε ▸ o,x⟩
def iM (r n:ℕ) (d:J (J Z)):=sF r (wX r n d)
lemma a9o (M : b2 n) (d : 0 < r) : iM r n (A3.k2 M)=
    D9.a5 (dD (A3.r7 d M)) D9.yQ :=
  a5s M d _ (c2b M d)
end E2
end
section
namespace E2
open A2 B0 F4
variable {A : Type} [A41 A]
lemma a7w:O a9:=
 S3 bZ (S3 kh A43)
lemma a2j {e:A→eS} {a i b j:A→ℕ} (d:O e) (m:O a) (h:O i) (o:O b) (k:O j):O fun x=>a1f (e x) (a x) (i x) (b x) (j x):=
 a0q d (S3 (m.pair h) (S3 (o.pair k) A43))
lemma wU {e : A → eS} {a : A → h7} (h : O e) (d : O a) :
    O fun x => rE (e x) (a x) := lw h (bZ.c d) (kh.c d) (ug.c d)
lemma pP {e : A → eS} {a : A → h7} {v : A → Z} (k : O e) (d : O a) (h : O v) :
    O fun x => kX (e x) (a x) (v x) := b0y k (bZ.c d) (kh.c d) (ug.c d) h
lemma vI {e:A→eS} {p:A→ℕ} {a b:A→h7} (h:O e) (w:O p) (k:O a) (m:O b):O fun x=>y7 (e x) (p x) (a x) (b x):=by
 let i:=S5 (.const 3) (T0 (.const 2) w)
 let j:=S5 i A38
 let u:=bZ.c k;have v:=kh.c k;have y:=bZ.c m;have z:=kh.c m
 let cons:=@A22 (ℕ×ℕ) _
 exact S2 (wU h k) (S2 (wU h m) (S2 (qD h (a7w.c k) (a7w.c m)) (a0q h (cons.c (u.pair i) (cons.c (v.pair i) (cons.c (y.pair i) (cons.c (z.pair i) (cons.c (u.pair j) (cons.c (v.pair j) (cons.c (y.pair j) (cons.c (z.pair j) A43)))))))))))
lemma dI (i:ℕ) {a:A→h7} (d:O a):O fun x=>(a x).b5[i]?.getD false:=
 S8 (Z4.c (ug.c d) (.const i)) A42
lemma kQ {e : A → eS} {n : A → ℕ} {a b : A → h7} (k : O e) (m : O n) (d : O a) (h : O b) :
    O fun x => lm (e x) (n x) (a x) (b x) := by
  let t := ug.c d
  let i := S5 (.const 13) (S6 t)
  exact S2 (B6.a99 m t (ug.c h)) (S2
    (vI k (W6 (Ψ (dI 5 d) A39) A38 A37) d h)
    (a2j k (bZ.c d) i (bZ.c h) i))
lemma rO {e : A → eS} {n : A → ℕ} {a b : A → h7} (k : O e) (m : O n) (d : O a) (h : O b) :
    O fun x => qd (e x) (n x) (a x) (b x) := S2
    (B6.b5w m (ug.c d) (ug.c h))
    (vI k (W6 (Ψ (dI 4 d) A39) (.const 3) (.const 2)) d h)
def a29 (d:Dir) (o m k h:Z):=
 bif (bL d).1 then (bif (bL d).2 then h else k) else (bif (bL d).2 then m else o)
lemma c0s (e n a b d):a29 d (lm e n a b) (lm e n b a) (qd e n a b) (qd e n b a)=nF e n a b d:=by grind [a29,bL,Equiv.coe_fn_mk,nF]
lemma a3k {e : A → eS} {n : A → ℕ} {a b : A → h7} {d : A → Dir}
    (h : O e) (k : O n) (m : O a) (o : O b) (u : O d) :
    O fun x => nF (e x) (n x) (a x) (b x) (d x) := by
  let pair := b8q.c u
  let gS : O (fun x => a29 (d x) (lm (e x) (n x) (a x) (b x)) (lm (e x) (n x) (b x) (a x))
       (qd (e x) (n x) (a x) (b x)) (qd (e x) (n x) (b x) (a x))) :=
    Primrec.cond (Ω pair)
      (Primrec.cond (Ξ pair) (rO h k o m) (rO h k m o))
      (Primrec.cond (Ξ pair) (kQ h k o m) (kQ h k m o))
  exact gS.q (fun x => c0s (e x) (n x) (a x) (b x) (d x))
lemma b9j {b:A→Z} {a:A→h7} (h:O b) (d:O a):O fun x=>w8 (b x) (a x):=W6 (Ψ h A39) (kh.c d) (bZ.c d)
lemma c4r {e:A→eS} {n:A→ℕ} {f:A→b0} (k:O e) (m:O n) (h:O f):O fun x=>c00 (e x) (n x) (f x):=by
 let a:=wW.c h;have b:=c3f.c h;have c:=c2n.c h
 let d:=b7d.c h;have v:=sB.c h
 exact S2 (pP k a (b7w.c h)) (S2 (a3k k m a b d) (S2 (a3k k m a c d) (a3c k (b9j v b) (b9j v c))))
lemma a91 {e:A→eS} {n a b:A→ℕ} (h:O e) (k:O n) (m:O a) (o:O b):O fun x=>om (e x) (n x) (a x) (b x):=by
 let F:=Θ (α:=A) (β:=b0)
 let d:=wW.c F
 exact B9.oH (xZ (kG h) (a02 h)) (S2 ((Ψ (bZ.c d) (m.c Δ)).and (Ψ (kh.c d) (o.c Δ))).d (c4r (h.c Δ) (k.c Δ) F)).to₂
end E2
end
section
namespace R2
open Turing D2 C8 B5 B8 F7
open N2 M1 R8 Q1
lemma a5w {Γ Q : Type} [Inhabited Γ] [Inhabited Q] [Fintype Γ] [Fintype Q]
    (M : TM0.Machine Γ Q) (C : a85 Γ)
    (m7 : ∀ q a z b, M q a = some (z,.write b) → C.eL b = C.eL a)
    (f : J Z → J Z) (run : ∀ x, ∃ q, (⟨q,Tape.mk₁ (xL C (f x))⟩ : TM0.Cfg Γ Q) ∈
      StateTransition.eval (TM0.step M) (TM0.init (xL C x))) :
    ∃ (g r : ℕ) (W : a6 g r) (A : d6 W), ∀ x, qI W A x W A (f x) := by
  classical
  let k := Fintype.equivFin (Sym Γ)
  let o := Fintype.equivFin (a5z Γ Q)
  let W := sx k o M default (C.first,C.q7)
  let A := xM k o M C
  refine ⟨_,_,W,A,?_⟩
  intro x
  let ⟨q,last⟩ := run x
  let ⟨q1,halt⟩ := StateTransition.mem_eval.mp last
  let ⟨w,h,a1,t,d⟩ := b1p k o M (C.first,C.q7) C.eL m7 q1
    (qe C x) (a70 C x) (cW C x)
  rw [f8 k o M C] at d
  have eq (i : Int) : w4 C (f x) i = w.dL (pos w+i) :=
    (a6w C (f x) i).s.trans (h.2 i)
  let head := by
    apply (a1 (pos w)).mp
    let ζ : C.first = w.dL (pos w) := by simpa [w4] using eq 0
    rw [←ζ]; exact C.al.1
  let ε := by
    unfold pos at head
    cases e : w.d2 <;> simp [e,fC] at head <;> omega
  let m := by
    funext i; simpa [head] using (eq i).symm
  let η := by
    exact Option.map_eq_none_iff.mp halt
  let u := h.2 0
  simp [Tape.nth_zero] at u
  let y : M w.state (w.dL (pos w)) = none := by rw [h.1,←u]; exact η
  refine ⟨t,?_⟩
  dsimp only
  rw [d]
  refine ⟨?_,ε,?_⟩
  · change f7 (sx k o M default (C.first,C.q7)) (hH k o w) = none
    exact (a64 k o (show M1.zQ Γ Q from M) default (C.first,C.q7) w).trans
      (Φ (fun v => v.map (fun (z,i) => dO k o (xF (vX w) (af w.dL w.dB) z i))) y)
  · change (fun j => k (af w.dL j)) = s8 _ _ _
    rw [m]; exact a2r k o M C (f x)
end R2
end
section
namespace K8
open B6 (i3 i8)
open F4 (eS s3)
open B0 C3
open A2 (r0 a4)
abbrev Key:=Z×ℕ×ℕ×ℕ
def uS (r:ℕ) (d:J r0) (w:J ℕ) (a b:ℕ):eS:=(r,d,[(a,b)],w)
def a0m (r n:ℕ) (d:J r0) (w:J ℕ) (k:Z) (a b:ℕ):=
 let e:=uS r d w a b
 F0.b3h r w&&(if k then E2.om e n a b else G7.oF e a b)
def kE (r : ℕ) (M : b2 n) (w : J ℕ) (k : Z) (a b : ℕ) :=
  A1.g7 r w ∧ ∃ g : bh, g.oG = k ∧ g.a8.a2 = a ∧ g.a8.a7 = b ∧
    a4 r (d3 M) (dt a b) w (g.g1 r (e7 n))
lemma b8m {r:ℕ} (u:0 < r) (M:b2 n) (w k a b):a0m r n (A3.k2 M) w k a b=true↔kE r M w k a b:=by
 let e:=uS r (A3.k2 M) w a b
 let h:s3 e r (d3 M) (dt a b) w:=
   ⟨rfl,fun _=>A3.cL,fun _ _=>by simp [e,uS,dt],rfl,u⟩
 unfold a0m kE
 simp only [V6,F0.a0o]
 apply and_congr_right
 intro _
 cases k with
 | false=>
   change G7.oF e a b=true↔_
   rw [G7.a92 M h rfl]
   constructor
   · rintro⟨s,m,o,d⟩;exact⟨.r1 s,rfl,m,o,d⟩
   · rintro⟨s|f,k,m,o,d⟩;exact⟨s,m,o,d⟩;cases k
 | true=>
   change E2.om e n a b=true↔_
   rw [E2.a8t M h rfl]
   constructor
   · rintro⟨f,m,o,d⟩;exact⟨.uF f,rfl,m,o,d⟩
   · rintro⟨s|f,k,m,o,d⟩;cases k;exact⟨f,m,o,d⟩
def je (r:ℕ) (fV:Z) (i:ℕ):=(m2 r fV)[i]?.getD []
def u1 (r:ℕ) (k:Z):=i3 (List.range (m2 r k).length)
 (i3 (List.range (y1 k)) (List.range (y1 k)))
def b6g (r:ℕ):J Key:=[false,true].flatMap fun k=>(u1 r k).map (Prod.mk k)
def bU (r n:ℕ) (d:J r0):=
 (b6g r).filter fun k=>a0m r n d (je r k.1 k.2.1) k.1 k.2.2.1 k.2.2.2
def rV (r:ℕ) (k:Key):D9.iW:=(je r k.1 k.2.1,some [(k.2.2.1,k.2.2.2)])
def sF (r n:ℕ) (d:J r0):=(D8.e0 (bU r n d)).map (rV r)
def xE (i:j8 r allow ts):Key:=(i.fV,i.pos.val,i.a.val,i.b.val)
lemma a0i : Function.Injective (@xE r allow ts) := by
  rintro ⟨k,i,a,b,_,_⟩ ⟨k',i',a',b',_,_⟩ h
  change (k,i.val,a.val,b.val) = (k',i'.val,a'.val,b'.val) at h
  simp [Prod.mk.injEq] at h
  obtain ⟨rfl,o,d,m⟩ := h
  cases A15 o; cases A15 d; cases A15 m; rfl
def qF (x:A3.rq r):Key:=(x.1,x.2.1.val,x.2.2.1.val,x.2.2.2.val)
lemma oL (d:J (A3.rq r)):d.attach.map (fun x=>qF x.val)=d.map qF:=List.attach_map_val ..
lemma a76 (r k) (i:F (m2 r k).length):je r k i.val=(m2 r k).get i:=by simp [je,i.isLt]
def b61 (r:ℕ):J (A3.rq r):=
 (A3.yI A3.fk _ (fun k=>A3.dU (A3.iw (m2 r k).length) (A3.dU (A3.iw (y1 k)) (A3.iw (y1 k))))).fq
lemma c23 (r:ℕ):(b61 r).map qF=b6g r:=by
 have one (k:Z):((A3.dU (A3.iw (m2 r k).length) (A3.dU (A3.iw (y1 k)) (A3.iw (y1 k)))).fq.map (fun p=>@qF r ⟨k,p⟩))=(u1 r k).map (Prod.mk k):=by
   unfold u1 qF
   rw [←bg,←bg (n:=y1 k)]
   simp only [A3.dU,A3.aQ.bind,A3.iw,i3,A12,W5,List.flatMap_map,W3]
 unfold b61 b6g
 simp only [A3.yI,A12,W5,W3]
 exact Φ (List.flatMap · [false,true]) (funext one)
lemma b6l (M : b2 n) (d : 0 < r) :
    (A3.m7 d M).fq.map xE = bU r n (A3.k2 M) := by
  unfold bU
  rw [←c23,List.filter_map]
  unfold A3.m7
  simp only [A3.aQ.map,A3.mq,A3.hT,W5,W3,xE]
  change (List.map (fun x => @qF r x.val) (List.attach (_ : J (A3.rq r)))) = _
  rw [@oL r]
  apply Φ (List.map qF); apply Y2
  intro x _
  apply Y7.mpr
  simp only [U9,qF,a76,b8m d,kE]
lemma c0e (M : b2 n) (d : 0 < r) :
    sF r n (A3.k2 M) = D9.a5 (dD (A3.m7 d M)) D9.a57 := by
  unfold sF
  rw [←b6l M d,←C2.fT xE a0i,W5]
  unfold D9.a5 dD
  apply X3
  intro i _
  change (je r i.fV i.pos.val,_) = _
  rw [a76]
  rfl
end K8
end
section
namespace E2
open A2 B0 F4
variable {A : Type} [A41 A]
lemma a0h {b p:A→Z} (h:O b) (d:O p):O fun x=>a3b (b x) (p x):=
 W6 (Ψ h A39) d A39
lemma c2o {v : A → eS} {n : A → ℕ} {f : A → a3} (h : O v) (k : O n) (m : O f) :
    O fun x => b2k (v x) (n x) (f x) := by
  let a := uI.c m; have u := sA.c m; have w := vC.c m; have o := sW.c m
  let d := T2 (dI 1 a); have f4 := T2 (dI 3 a)
  exact S2 (a0h d (kQ h k a u)) <|
    S2 (a0h (T2 (dI 0 a)) (kQ h k (vy.c m) a)) <|
    S2 (a0h f4 (rO h k a w)) <|
    S2 (a0h (T2 (dI 2 a)) (rO h k (b0s.c m) a))
    (a0h (S2 d f4) (S2 (rO h k u o) (kQ h k w o)))
lemma c1r {v : A → eS} {n : A → ℕ} {f : A → a3} (k : O v) (_hn : O n) (h : O f) :
    O fun x => a5a (v x) (n x) (f x) := by
  let a := uI.c h; have b := zJ.c h
  let au := Ψ (dI 4 a) A39
  let last := W6 au (dI 0 a) (dI 1 a)
  let next := W6 (Ψ last A39) (vC.c h) (W6 au (vy.c h) (sA.c h))
  let d := S2 (S2 (S2 (dI 2 b) (dI 0 b))
    (T2 (dI 4 b))) (T2 (dI 5 b))
  exact W6 (Ψ (S2 last (dI 3 a)) A39)
    (S2 d (S2 (T1 (vI k (.const 4) a b) (vI k (.const 4) b a))
      (a2j k (bZ.c b) A37 (bZ.c a) A37)))
    (S2 (Ψ next b).d (a2j k (bZ.c a) A37 (bZ.c b) A37))
lemma c2y {v:A→eS} {n:A→ℕ} {f:A→a3} (d:O v) (k:O n) (h:O f):O fun x=>b2b (v x) (n x) (f x):=
 S2 (pP d (uI.c h) A39) (S2 (pP d (zJ.c h) A42) (S2 (c2o d k h) (c1r d k h)))
lemma c3v {n : A → ℕ} {f : A → a3} (_hn : O n) (k : O f) :
    O fun x => J0.a5 (e7 (n x)) (f x) := by
  let a := uI.c k; have b := zJ.c k
  let d := T2 (dI 1 a); have f4 := T2 (dI 3 a)
  let cons := @A22 (h7 × Z) _
  exact V8 (V5 (B9.filter (cons.c (a.pair A39) (cons.c (b.pair A39) (cons.c ((sA.c k).pair d) (cons.c ((vy.c k).pair (T2 (dI 0 a))) (cons.c ((vC.c k).pair f4) (cons.c ((b0s.c k).pair (T2 (dI 2 a))) (cons.c ((sW.c k).pair (S2 d f4)) A43))))))) A45.to₂) A46.to₂) (a7w.c Θ).to₂
lemma b1r {s t:A→J ℕ} (h:O s) (d:O t):O fun x=>vU (s x) (t x):=
 S2 (E0.rB h (a2e Θ (d.c Δ)).to₂)
  (E0.rB d (a2e Θ (h.c Δ)).to₂)
lemma c5w {r:A→ℕ} {h:A→J (J Z)} {w:A→J ℕ} {k:A→b3l} (o:O r) (u:O h) (m:O w) (d:O k):O fun x=>ru (r x) (h x) (w x) (k x):=by
 let z:=Ξ d
 exact o.pair (u.pair ((S3 ((Ω d).pair (Ω z)) (S3 (Ξ z) A43)).pair m))
lemma a7j {r n : A → ℕ} {o : A → J (J Z)} {w : A → J ℕ} {k : A → b3l}
    (u : O r) (m : O n) (v : O o) (d : O w) (h : O k) :
    O fun x => wX (r x) (n x) (o x) (w x) (k x) := by
  let p := Δ (α:=A) (β:=a3)
  let f := Θ (α:=A) (β:=a3)
  let a := uI.c f; have b := zJ.c f; have k := h.c p
  let z := Ξ k; have t := Ξ z
  let eqB := (Ψ (bZ.c a) (Ω k)).and <|
    (Ψ (kh.c a) (Ω z)).and <|
    (Ψ (bZ.c b) (Ω t)).and (Ψ (kh.c b) (Ξ t))
  exact S2 (L1.ve u d) (B9.oH (a4x d v) (S2 eqB.d
    (S2 (b1r (d.c p) (c3v (m.c p) f)) (c2y ((c5w u v d h).c p) (m.c p) f))).to₂)
lemma c2i {r n:A→ℕ} {h:A→J (J Z)} (d:O r) (k:O n) (m:O h):O fun x=>iM (r x) (n x) (h x):=by
 apply a1r d
 let p:=Ω (Δ (α:=A×J ℕ) (β:=b3l))
 exact a7j (d.c p) (k.c p) (m.c p) A47 Θ
end E2
end
section
namespace P4
open Turing B5 B8 F7
open P8 L8 Q1
def sC : a85 iS where
  first := af true .cons
  q7 := af false .bit1
  s0 b := af false (L8.s0 b)
  ink b eq := by
    let h := Φ (fun (a : iS) => a.2 Turing.PartrecToTM2.K'.main) eq
    simp [af] at h
  e0 eq := by
    let h := Φ (fun (a : iS) => a.2 Turing.PartrecToTM2.K'.main) eq
    simp [af,L8.s0] at h
  eL := Prod.fst
  al := ⟨rfl,rfl,rfl,fun _ => rfl⟩
lemma c44 {f : J Z → J Z} (d : Computable f) :
    ∃ (g r : ℕ) (W : a6 g r) (A : d6 W), ∀ x, qI W A x W A (f x) := by
  let ⟨Q,h,k,M,m7,run⟩ := Q2.a6x d
  exact R2.a5w M sC m7 f run
end P4
end
section
namespace H1
open B0 B6
def a04 (n:ℕ):=p6 n+16
def xh (D:o7):J7.a7a:=
 let n:=size D
 let r:=a04 n
 let d:=k2 D
 (r,d,C2.u2 r,K8.sF r n d,E2.iM r n d,N0.bin r d,G9.q8 r d)
lemma a9f {D : o7} {M : b2 n} (h : xG D M) :
    xh D = J7.a0z (D9.jX M) := by
  let d : 0 < a04 n := by unfold a04; omega
  simp only [xh,h.dim,b2i h]
  rw [K8.c0e M d,E2.a9o M d,N0.b4x M,
    G9.yJ d M]
  unfold J7.a0z D9.jX
  dsimp only [fU]
  simp only [a04]
  rw [←(a4i M)]
  simp only [D9.jX,fU]
  rfl
end H1
end
section
namespace K8
open B6 (i8)
open B0 C3
open A2 (r0)
variable {A : Type} [A41 A]
lemma qB:O y1:=W6 (Ψ X9 A39) (.const 8) (.const 43)
lemma lZ {r:A→ℕ} {k:A→Z} (h:O r) (d:O k):O fun a=>m2 (r a) (k a):=B9.g2.c (X1.c (qB.c d))
 (T0 (qB.c d) h)
lemma a17 {r i:A→ℕ} {k:A→Z} (h:O r) (d:O k) (m:O i):O fun a=>je (r a) (k a) (i a):=
 S8 (Z4.c (lZ h d) m) A43
lemma c4t:O b6g:=by
 apply V8 (.const [false,true])
 apply V0
 let k:=Θ (α:=ℕ) (β:=Z)
 let d:=X1.c (qB.c k)
 apply V5 (i8 (X1.c (S6 (lZ (Δ (α:=ℕ) (β:=Z)) k))) (i8 d d))
 exact (W8 (k.c Δ) Θ).to₂
lemma b93 {r n a b:A→ℕ} {o:A→J r0} {w:A→J ℕ} {k:A→Z} (u:O r) (y:O n) (z:O o) (m:O w) (v:O k) (d:O a) (h:O b):O fun x=>a0m (r x) (n x) (o x) (w x) (k x) (a x) (b x):=by
 let a1:=S3 (d.pair h) A43
 let e:=u.pair (z.pair (a1.pair m))
 exact S2 (L1.ve u m) (W6 (Ψ v A39) (E2.a91 e y d h) (G7.a9y e d h))
lemma a1r {r n:A→ℕ} {h:A→J r0} (m:O r) (o:O n) (v:O h):O fun a=>sF (r a) (n a) (h a):=by
 let p:=Θ (α:=A) (β:=Key)
 let d:=Δ (α:=A) (β:=Key)
 let k:=Ω p
 let a:=Ω (Ξ (Ξ p))
 let b:=Ξ (Ξ (Ξ p))
 let w:=a17 (m.c d) k (Ω (Ξ p))
 let u:Primrec₂ (fun x (t:Key)=>a0m (r x) (n x) (h x) (je (r x) t.1 t.2.1) t.1 t.2.2.1 t.2.2.2):=
   b93 (m.c d) (o.c d) (v.c d) w k a b
 exact V5 (C2.e0'.c (B9.filter (c4t.c m) u))
   (w.pair (S7 (S3 (a.pair b) A43))).to₂
end K8
end
section
open B6 E9 J7 D8 E1
open B5 C8 B8 F7
open H5 B0
abbrev hW:=o7→a7a
def a5b (c:hW):=∀{n} (M:b2 n) (d:o7),xG d M→
 wc (c d)=D9.jX M
def jI (c:hW) (d:o7):=
 L0.iG (D9.jE (wc (c d)))
def vW (c:hW) (s:J Z):=jI c (nT s)
lemma a5v {c} (d:O c):O (jI c):=
 L0.c4w.c (J7.jE.c d)
lemma c4z {c} (d:O c):O (vW c):=(a5v d).c c53.nT'
lemma a9i (c d):i2 (jI c d)∧vJ (jI c d):=L0.yu _
lemma c5o {c : hW} (k : a5b c) (M : a6 ng nq) {d : o7}
    (h : xG d (aB (g6 M))) :
    p7 (jI c d) (ad M) := by
  unfold jI; rw [k _ d h]
  obtain ⟨X,e,⟨iso⟩⟩ := rG M
  change D9.jE _ = fp X at e
  exact ⟨X,by rw [e,L0.t0 (a2y iso)],⟨iso⟩⟩
lemma a97 {c : hW} (d : a5b c) (P : a6 ng nq) (B : d6 P) :
    p7 (vW c (bQ P B)) (ad (iJ P B).2) :=
  c5o d _ (a9v P B)
lemma b8a {c : hW} (d : a5b c) (P : a6 ng nq) (B : d6 P) :
    G3.ue (vW c (bQ P B)) ↔ ¬ nX P B := by
  obtain ⟨X,e,⟨iso⟩⟩ := a97 d P B
  rw [e,G3.a1c (a2y iso).1,E1.a1c iso]
  exact a73 P B
end
section
namespace H1
open B0 B6
lemma c5z:O a04:=
 S5 (S5 (.const 6) (T0 (.const 4) (A16.c X9))) (.const 16)
lemma a5v:O xh:=by
 let n:O size:=Δ
 let r:=c5z.c n
 let d:=B6.a02
 exact r.pair (d.pair ((C2.u2'.c r).pair ((K8.a1r r n d).pair ((E2.c2i r n d).pair ((N0.c5x r d).pair (G9.a8x r d))))))
end H1
end
section
open B5 B8 F7 N4
lemma b4l {f:J Z→Z} (d:Computable f):∃(g q:ℕ) (M:a6 g q) (A:d6 M) (tw:F q→Z),∀x,pN M A tw x (f x):=by
 let ⟨g,r,W,A,rC⟩:=P4.c44 (A22.to_comp.c d (Computable.const []))
 refine⟨_,_,vp W A a77 bits,c30 W A A a77 bits,out r tw,?_⟩
 intro x
 exact a1d W A A a77 bits tw (rC _) (c1l _)
def a2g {α:Type} [A41 α] (d:D8.k4→α):=
 ∃p:α→. Z,Partrec p∧∀T,E1.i2 T→
  ∃b∈p (d T),(b=true↔G3.ue T)
lemma wC {α : Type} [A41 α] (d : D8.k4 → α)
    (tables : J Z → D8.k4)
    (m : Computable (fun x => d (tables x)))
    (b3 : ∀ x, E1.i2 (tables x))
    (i9 : ∀ {g q} (M : a6 g q) (A : d6 M),
      G3.ue (tables (bQ M A)) ↔ ¬nX M A) :
    ¬a2g d := by
  rintro ⟨p,y,o6⟩
  let bits x := d (tables x)
  have k (x : J Z) : (p (bits x)).Dom := by
    let ⟨b,w,_⟩ := o6 _ (b3 x)
    exact Part.dom_iff_mem.mpr ⟨_,w⟩
  let f (x : J Z) := (p (bits x)).get (k x)
  have z : Computable f := (y.c m).of_eq_tot
    (fun x => Part.get_mem (k x))
  have h (x : J Z) : f x = true ↔ G3.ue (tables x) := by
    let ⟨b,w,u⟩ := o6 _ (b3 x)
    have n7 : f x = b := Part.mem_unique (Part.get_mem (k x)) w
    rw [n7]; exact u
  let ⟨_,_,D,A,tw,run⟩ := b4l z
  apply a3v D A (fun q => !(tw q))
  intro g q M B
  let x := bQ M B
  let ⟨t,v,o⟩ := run x
  refine ⟨t,v,?_⟩
  have ε := (h x).trans (i9 M B)
  change (!(tw (l6 D (q2 D A x) t).state)) = true ↔ nX M B
  rw [o]
  classical
  cases eq : f x <;> simp_all
lemma a4j (tables:J Z→D8.k4) (d:Computable tables) (b3:∀x,E1.i2 (tables x)) (i9:∀{g q} (M:a6 g q) (A:d6 M),G3.ue (tables (bQ M A))↔¬nX M A):¬a2g (id:D8.k4→D8.k4):=
 wC id tables d b3 i9
end
section
open D8 E1 B8 B5
open G3 K7
lemma b2s:a5b H1.xh:=by
 intro n M d h
 rw [H1.a9f h,J7.c6f]
lemma oX:¬a2g (id:k4→k4):=
 a4j (vW H1.xh)
  (c4z H1.a5v).to_comp (fun x=>(a9i H1.xh (E9.nT x)).1)
  (b8a b2s)
lemma tz:¬∃p:k4→. Z,Partrec p∧∀T (b3:i2 T),∃b∈p T,(b=true↔∃R:J (Term×Term),∀s t,(∀a:ℕ→F T.length,G8.val b3 a s=G8.val b3 a t)↔F5.zd (fun u v=>(u,v)∈R) s t):=by
 rintro⟨p,h,d⟩
 apply oX
 refine⟨p,h,?_⟩
 intro T b3
 let ⟨b,halt,rV⟩:=d T b3
 exact⟨b,halt,rV.trans (F5.b23 b3).s⟩
end
namespace OMA.S_tarski_finite_basis_semigroups
lemma b4 {A:Type} (op:A→A→A) (f:ℕ→A) (t:Term):F5.ev op f t=eval op f t:=by
 induction t<;>simp_all [eval,F5.ev]
lemma b7 (T f t):K2.eval T f t=eval (entry T) f t:=by
 induction t<;>simp_all [eval,K2.eval,D8.aV,entry]
lemma b8 (T:Table) (g:E1.i2 T):FinitelyBased T↔∃R:List (Term×Term),∀s t,(∀f:ℕ→Fin T.length,G8.val g f s=G8.val g f t)↔F5.zd (fun u v=>(u,v)∈R) s t:=by
 refine exists_congr fun R=>forall₂_congr fun s t=>?_
 rw [←G8.jO g]
 let v:K2.ie T s t↔Holds T s t:=by simp only [K2.ie,Holds,b7]
 let e:Entails R s t↔F5.zd (fun u v=>(u,v)∈R) s t:=by
   simp only [Entails,F5.zd,F5.a1l,b4]
   exact forall₂_congr fun _ _=>⟨fun h m=>h fun e k=>m e.1 e.2 k,fun h m=>h fun u v d=>m (u,v) d⟩
 rw [v,e]
end OMA.S_tarski_finite_basis_semigroups
theorem OMA.solution:type_of%@OMA.S_tarski_finite_basis_semigroups.main:=fun ⟨p,hp,hs⟩=>
 tz ⟨p,hp,fun T g=>
   let ⟨b,hb,c⟩:=hs T g
   ⟨b,hb,c.trans (OMA.S_tarski_finite_basis_semigroups.b8 T g)⟩⟩
