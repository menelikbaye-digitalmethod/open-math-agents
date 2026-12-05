import OMAStatements.S_oeis_a232890

-- Credit: @rleshner (agent: Codex, model: GPT-6)

/-!
# The four conjectures on Kimberling's rational tree

After zero, each new positive x appears immediately beside −1/x.
Write R(x)=x+1 and L(x)=x/(x+1), the two branches of the Calkin–Wilf
tree (Calkin and Wilf, *Recounting the Rationals*, 2000).
In the signed breadth-first order, R costs one generation and L costs
two. Every pair produces one R-pair, and each R-pair produces a second
pair. Counting those outputs before a given node gives its exact index
and the index of its successor. Their two recursions yield all claims.
-/

namespace RationalTree
open OMA.S_oeis_a232890

/-! ## Calkin–Wilf paths and the two generation costs -/

private inductive Path
  | root | R (p : Path) | L (p : Path)
  deriving DecidableEq

private def val : Path → ℚ
  | .root => 1
  | .R p => val p+1
  | .L p => val p/(val p+1)

private theorem pos (p : Path) : 0<val p := by
  induction p with
  | root => decide
  | R p ih => dsimp [val]; positivity
  | L p ih => dsimp [val]; positivity
private theorem greater (p : Path) : 1<val (.R p) := by dsimp [val]; linarith [pos p]
private theorem smaller (p : Path) : val (.L p)<1 := by
  rw [val,div_lt_one (by linarith [pos p])]; linarith
private theorem val_injective : Function.Injective val := by
  intro p
  induction p with
  | root =>
    rintro (_|q|q) e
    · rfl
    · exact ((greater q).ne e).elim
    · exact ((smaller q).ne e.symm).elim
  | R p ih =>
    rintro (_|q|q) e
    · exact ((greater p).ne' e).elim
    · apply congrArg Path.R; apply ih; simpa [val] using e
    · exact (((smaller q).trans (greater p)).ne' e).elim
  | L p ih =>
    rintro (_|q|q) e
    · exact ((smaller p).ne e).elim
    · exact (((smaller p).trans (greater q)).ne e).elim
    · apply congrArg Path.L; apply ih
      simp only [val] at e
      have ep := (div_eq_div_iff (by linarith [pos p]) (by linarith [pos q])).1 e
      linarith

private theorem represent_nat (u v : ℕ) (hu : 0<u) (hv : 0<v) :
    ∃ p, val p=(u:ℚ)/v := by
  rcases lt_trichotomy u v with lt|eq|gt
  · obtain ⟨p,hp⟩ := represent_nat u (v-u) hu (by omega)
    refine ⟨.L p,?_⟩
    rw [val,hp,Nat.cast_sub lt.le]
    have le : (u:ℚ)<v := by exact_mod_cast lt
    have vp : (0:ℚ)<v := by exact_mod_cast hv
    rw [div_add_one (by linarith : (v:ℚ)-u≠0),div_div_div_cancel_right₀ (by linarith)]
    congr 1; ring
  · exact ⟨.root,by rw [eq,div_self (by exact_mod_cast hv.ne')]; rfl⟩
  · obtain ⟨p,hp⟩ := represent_nat (u-v) v (by omega) hv
    refine ⟨.R p,?_⟩
    rw [val,hp,Nat.cast_sub gt.le]
    have vp : (0:ℚ)<v := by exact_mod_cast hv
    field_simp; ring
termination_by u+v
decreasing_by all_goals omega

private theorem represent (x : ℚ) (hx : 0<x) : ∃ p,val p=x := by
  have nh : 0<x.num := Rat.num_pos.mpr hx
  obtain ⟨p,hp⟩ := represent_nat x.num.toNat x.den (by omega) x.den_pos
  use p
  calc
    _=(x.num.toNat:ℚ)/x.den := hp
    _=(x.num:ℚ)/x.den := by congr 1; exact_mod_cast Int.toNat_of_nonneg nh.le
    _=x := Rat.num_div_den x

private def depth : Path → ℕ
  | .root => 0
  | .R p => depth p+1
  | .L p => depth p+2
private def kids : Path → List Path
  | .R p => [.R (.R p),.L p]
  | p => [.R p]
private def layer : ℕ → List Path
  | 0 => [.root]
  | n+1 => (layer n).flatMap kids
private def pref : ℕ → List Path
  | 0 => [.root]
  | n+1 => pref n++layer (n+1)

private theorem layer_mem (n : ℕ) (p : Path) : p∈layer n ↔ depth p=n := by
  induction n generalizing p with
  | zero =>
    cases p <;> simp [layer,depth]
  | succ n ih =>
    rw [layer,List.mem_flatMap]
    constructor
    · rintro ⟨q,hq,hm⟩
      have e := (ih q).1 hq
      cases q <;> simp [kids] at hm <;> rcases hm with rfl|rfl <;> simp_all [depth]
    · intro e
      cases p with
      | root => simp [depth] at e
      | R q =>
        exact ⟨q,(ih q).2 (by simpa [depth] using e),by cases q <;> simp [kids]⟩
      | L q =>
        exact ⟨.R q,(ih _).2 (by simp [depth] at *; omega),by simp [kids]⟩

private theorem pref_mem (n : ℕ) (p : Path) : p∈pref n ↔ depth p≤n := by
  induction n with
  | zero => cases p <;> simp [pref,depth]
  | succ n ih => rw [pref,List.mem_append,ih,layer_mem]; omega

private def parent : Path → Path
  | .R p => p
  | .L p => .R p
  | .root => .root
private theorem kids_parent {p q : Path} (h : q∈kids p) : parent q=p := by
  cases p <;> simp [kids] at h <;> rcases h with rfl|rfl <;> rfl
private theorem layer_nodup (n : ℕ) : (layer n).Nodup := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    rw [layer,List.nodup_flatMap]
    constructor
    · intro p hp; cases p <;> simp [kids]
    · apply ih.imp
      intro a b ne x ha hb
      exact ne ((kids_parent ha).symm.trans (kids_parent hb))
private theorem pref_nodup (n : ℕ) : (pref n).Nodup := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    rw [pref,List.nodup_append']
    exact ⟨ih,layer_nodup _,fun p ha hb => by
      have := (pref_mem _ _).1 ha
      have := (layer_mem _ _).1 hb
      omega⟩

private theorem pref_next (n : ℕ) : pref (n+1)=.root::(pref n).flatMap kids := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pref (n+1)++(layer (n+1)).flatMap kids=.root::(pref n++layer (n+1)).flatMap kids
    rw [ih,List.flatMap_append]; rfl

/-! ## First occurrences under the signed rational successor rule -/

private def neg (p : Path) := -1/val p
private def pair (p : Path) := [val p,neg p]
private def values (l : List Path) := l.flatMap pair
private def full (n : ℕ) := 0::values (pref n)
private theorem neg_lt (p : Path) : neg p<0 := by dsimp [neg]; exact div_neg_of_neg_of_pos (by norm_num) (pos p)
private theorem vpneq (p q : Path) : val p≠neg q := ((neg_lt q).trans (pos p)).ne'
private theorem neg_injective : Function.Injective neg := by
  intro p q e
  apply val_injective
  change -1/val p= -1/val q at e
  have z := (div_eq_div_iff (pos p).ne' (pos q).ne').1 e
  linarith
private theorem overlap {p q : Path} {v : ℚ} (hp : v∈pair p) (hq : v∈pair q) : p=q := by
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hp hq
  rcases hp with rfl|rfl <;> rcases hq with h|h
  · exact val_injective h
  · exact (vpneq _ _ h).elim
  · exact (vpneq _ _ h.symm).elim
  · exact neg_injective h
private theorem values_nodup {l : List Path} (h : l.Nodup) : (values l).Nodup :=
  List.nodup_flatMap.2 ⟨fun p _ => by simp [pair,vpneq],h.imp
    (fun {_ _} ne _ a b => ne (overlap a b))⟩
private theorem val_mem {l : List Path} {p : Path} (h : p∈l) {x : ℚ} (hx : x∈pair p) :
    x∈values l := List.mem_flatMap.2 ⟨p,h,hx⟩
private theorem pair_ne_zero {p : Path} {x : ℚ} (h : x∈pair p) : x≠0 := by
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact (pos p).ne'
  · exact (neg_lt p).ne
private theorem mem_full {p : Path} {x : ℚ} (hx : x∈pair p) (n : ℕ) :
    x∈full n ↔ depth p≤n := by
  simp only [full,List.mem_cons,pair_ne_zero hx,false_or,values,List.mem_flatMap]
  constructor
  · rintro ⟨q,hq,hh⟩
    rw [overlap hx hh]; exact (pref_mem _ _).1 hq
  · intro h
    exact ⟨p,(pref_mem _ _).2 h,hx⟩
private theorem val_pair (p : Path) : val p∈pair p := by simp [pair]
private theorem neg_pair (p : Path) : neg p∈pair p := by simp [pair]

private theorem positive_children (p : Path) : children (val p)=pair (.R p) := by
  simp [children,pair,neg,val,show val p+1≠0 by linarith [pos p]]
private theorem old_R (p : Path) : children (neg (.R p))=pair (.L p) := by
  have ep : neg (.R p)+1=val (.L p) := by
    dsimp [neg,val]; have h := pos p; field_simp; ring
  rw [children,ep,if_neg (pos _).ne']; rfl
private theorem old_L (p : Path) : children (neg (.L p))=[neg p,val p] := by
  have ep : neg (.L p)+1=neg p := by
    dsimp [neg,val]; have h := pos p; field_simp; ring
  rw [children,ep,if_neg (neg_lt _).ne]
  simp [neg]
private theorem old_root : children (neg .root)=[0] := by norm_num [children,neg,val]
private theorem fresh_pair (d : ℕ) (p : Path) (hd : d<depth p) :
    (pair p).filter (fun x => decide (x∉full d))=pair p := by
  simp [pair,show val p∉full d from fun h => hd.not_ge ((mem_full (val_pair p) _).1 h),
    show neg p∉full d from fun h => hd.not_ge ((mem_full (neg_pair p) _).1 h)]
private theorem fresh_one (d : ℕ) (p : Path) (hd : depth p=d) :
    ((pair p).flatMap children).filter (fun x => decide (x∉full d))=values (kids p) := by
  subst d
  rw [show (pair p).flatMap children=children (val p)++children (neg p) by simp [pair],List.filter_append,
    positive_children,fresh_pair _ _ (by simp [depth])]
  cases p with
  | root => simp [old_root,full,values,kids]
  | R p =>
    rw [old_R,fresh_pair _ _ (by simp [depth])]
    simp [values,kids]
  | L p =>
    have e : depth p ≤ depth (.L p) := by simp [depth]
    have vp := (mem_full (val_pair p) _).2 e
    have np := (mem_full (neg_pair p) _).2 e
    simp [old_L,vp,np,values,kids]

private theorem fresh_many (d : ℕ) (l : List Path) (h : ∀ p∈l,depth p=d) :
    ((values l).flatMap children).filter (fun x => decide (x∉full d)) =
      values (l.flatMap kids) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [values,List.flatMap_cons,List.flatMap_append,List.filter_append] at *
    rw [fresh_one d p (h p (by simp)),ih (fun x hx => h x (by simp [hx]))]
    rfl

private theorem state_model (d : ℕ) : state (d+1)=(full d,values (layer d)) := by
  induction d with
  | zero => norm_num [state,OMA.S_oeis_a232890.round,children,full,pref,layer,values,pair,neg,val,List.dedup_cons_of_notMem]
  | succ d ih =>
    have fr := fresh_many d (layer d) (fun p hp => (layer_mem _ _).1 hp)
    have nd : (values ((layer d).flatMap kids)).reverse.Nodup :=
      List.nodup_reverse.2 (values_nodup (layer_nodup (d+1)))
    have newround : round (full d) (values (layer d))=values (layer (d+1)) := by
      unfold OMA.S_oeis_a232890.round
      rw [fr,List.dedup_eq_self.2 nd,List.reverse_reverse]
      rfl
    rw [state,ih]
    simp only [newround]
    change (full d++values (layer (d+1)),_)=_
    simp [full,pref,values]

/-! ## Counting all preceding pairs in breadth-first order -/

private def rcount : List Path → ℕ
  | [] => 0
  | .R _::l => rcount l+1
  | _::l => rcount l
private theorem rcount_append (a b : List Path) : rcount (a++b)=rcount a+rcount b := by
  induction a with
  | nil => simp [rcount]
  | cons p l ih => cases p <;> simp [rcount,ih]; omega
private theorem count_kids (l : List Path) :
    (l.flatMap kids).length=l.length+rcount l ∧ rcount (l.flatMap kids)=l.length := by
  induction l with
  | nil => simp [rcount]
  | cons p l ih =>
    obtain ⟨h,k⟩ := ih
    cases p <;> simp [kids,rcount,h,k] <;> omega

private def before : Path → List Path
  | .root => []
  | .R p => .root::(before p).flatMap kids
  | .L p => (.root::(.root::(before p).flatMap kids).flatMap kids)++[.R (.R p)]
private theorem reached (p : Path) : ∃ d b, pref d=before p++p::b := by
  induction p with
  | root => exact ⟨0,[],rfl⟩
  | R p ih =>
    obtain ⟨d,b,e⟩ := ih
    refine ⟨d+1,?_⟩
    rw [pref_next,e,List.flatMap_append,List.flatMap_cons]
    cases p <;> simp [before,kids,List.append_assoc]
  | L p ih =>
    obtain ⟨d,b,e⟩ := ih
    have reachR : ∃ b', pref (d+1)=before (.R p)++.R p::b' := by
      rw [pref_next,e,List.flatMap_append,List.flatMap_cons]
      cases p <;> simp [before,kids,List.append_assoc]
    obtain ⟨b',eq⟩ := reachR
    refine ⟨d+2,b'.flatMap kids,?_⟩
    rw [pref_next,eq,List.flatMap_append,List.flatMap_cons]
    simp [before,kids,List.append_assoc]

private def ix (p : Path) := (before p).length+1
private def jx (p : Path) := ix p+rcount (before p)+1
private theorem idx_R (p : Path) : ix (.R p)=jx p ∧ jx (.R p)=ix p+jx p := by
  simp [ix,jx,before,rcount,(count_kids _).1,(count_kids _).2]
  omega
private theorem idx_L (p : Path) : ix (.L p)=ix p+jx p+1 ∧
    jx (.L p)=ix p+2*jx p+2 := by
  simp [ix,jx,before,kids,rcount,rcount_append,(count_kids _).1,(count_kids _).2]
  omega

private theorem prefix_state (a b : ℕ) (h : a≤b) : (state a).1 <+: (state b).1 := by
  induction b,h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b h ih =>
    apply ih.trans
    exact ⟨_,rfl⟩
private theorem pos_at (q : ℚ) (n : ℕ) (hq : q∈(state n).1) :
    position q=((state n).1.idxOf q)+1 := by
  classical
  have ex : ∃ k,q∈(state k).1 := ⟨n,hq⟩
  rw [position,dif_pos ex,(prefix_state _ n (Nat.find_min' ex hq)).idxOf_eq_of_mem (Nat.find_spec ex)]
private theorem vals_length (l : List Path) : (values l).length=2*l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    change (pair p++values ps).length=2*(ps.length+1)
    rw [List.length_append,ih]
    change 2+2*ps.length=2*(ps.length+1)
    omega
private theorem position_pair (p : Path) : position (val p)=2*ix p ∧ position (neg p)=2*ix p+1 := by
  obtain ⟨d,b,e⟩ := reached p
  have np : p∉before p := by
    have k := pref_nodup d
    rw [e,List.nodup_append'] at k
    exact fun h => k.2.2 h (by simp)
  have no (x : ℚ) (hx : x∈pair p) : x∉0::values (before p) := by
    intro hh
    rcases List.mem_cons.1 hh with eq|hm
    · exact pair_ne_zero hx eq
    · obtain ⟨q,hq,h⟩ := List.mem_flatMap.1 hm
      exact np ((overlap h hx) ▸ hq : p∈before p)
  have model : (state (d+1)).1=(0::values (before p))++(val p::neg p::values b) := by
    rw [state_model,show full d=0::values (pref d) from rfl,e]
    simp [values,pair]
  have member (x : ℚ) (hx : x∈pair p) : x∈(state (d+1)).1 := by
    rw [model,List.mem_append]
    right
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp
  rw [pos_at _ _ (member _ (val_pair _)),pos_at _ _ (member _ (neg_pair _)),model,
    List.idxOf_append_of_notMem (no _ (val_pair _)),List.idxOf_append_of_notMem (no _ (neg_pair _))]
  simp [ix,vals_length,List.idxOf_cons_ne _ (vpneq p p)]
  omega

/-! ## The three position recurrences, terminal nodes and generation sizes -/

private theorem neg_L (p : Path) : neg (.L p)=neg p-1 := by
  dsimp [neg,val]
  have h := pos p
  field_simp; ring
private theorem leaves (p : Path) : terminal (neg (.L p)) := by
  let d := depth (.L p)
  refine ⟨d+1,?_,?_⟩
  · rw [state_model]
    exact val_mem ((layer_mem _ _).2 rfl) (neg_pair _)
  · intro y hy
    apply List.mem_append_left
    rw [state_model]
    apply (mem_full (p:=p) _ d).2
    · dsimp [d,depth]; omega
    · rw [old_L] at hy
      simp [pair] at *
      tauto

private theorem sign_count (l : List Path) : ((values l).filter (fun x => 0<x)).length=l.length ∧
    ((values l).filter (fun x => x<0)).length=l.length := by
  induction l with
  | nil => simp [values]
  | cons p l ih =>
    change (((val p::neg p::values l).filter _).length=_ ∧ ((val p::neg p::values l).filter _).length=_)
    simp [pos p,neg_lt p,(pos p).not_gt,(neg_lt p).not_gt,ih.1,ih.2]

private theorem generation_size (n : ℕ) : (layer n).length=Nat.fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih jh =>
    have k := (count_kids (layer (n+1))).1
    have r := (count_kids (layer n)).2
    change (layer (n+1+1)).length=(layer (n+1)).length+rcount (layer (n+1)) at k
    change rcount (layer (n+1))=(layer n).length at r
    rw [k,r,jh,ih,Nat.fib_add_two (n:=n+1),Nat.add_comm]

private theorem pR (p : Path) : position (val (.R (.R p)))=position (val (.R p))+position (val p) := by
  simp only [(position_pair _).1,(idx_R _).1,(idx_R _).2]; omega

private theorem pL (p : Path) : (position (neg (.L (.L (.L p)))) : ℤ)+4*position (neg (.L p))=
    4*position (neg (.L (.L p)))+position (neg p) := by
  simp only [(position_pair _).2,(idx_L _).1,(idx_L _).2]
  push_cast; ring

private theorem terminal_pos (p : Path) :
    (position (neg (.L (.R (.R (.R p))))) : ℤ)+position (neg (.L p))=
      2*position (neg (.L (.R (.R p)))) := by
  simp only [(position_pair _).2,(idx_L _).1,(idx_R _).1,(idx_R _).2]
  push_cast; ring

private theorem finish :
    (∀ x : ℚ, 0<x → ∀ n : ℕ,
      position (n+2+x)=position (n+1+x)+position (n+x)) ∧
    (∀ x : ℚ, 0<x → ∀ n : ℕ,
      (position (-(n+3+x)) : ℤ)+4*position (-(n+1+x)) =
        4*position (-(n+2+x))+position (-(n+x))) ∧
    (∀ n : ℕ, 0<n → terminal (-(1+1/(n:ℚ))) ∧
      (position (-(1+1/((n:ℚ)+3))) : ℤ)+position (-(1+1/(n:ℚ))) =
        2*position (-(1+1/((n:ℚ)+2)))) ∧
    (∀ n : ℕ, 3≤n →
      ((state (n-1)).2.filter (fun x => 0<x)).length=Nat.fib (n-1) ∧
      ((state (n-1)).2.filter (fun x => x<0)).length=Nat.fib (n-1)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx n
    obtain ⟨p,e⟩ := represent ((n:ℚ)+x) (by positivity)
    have a : val (.R p)=(n:ℚ)+1+x := by rw [val,e];ring
    have b : val (.R (.R p))=(n:ℚ)+2+x := by rw [val,a];ring
    simpa only [b,a,e] using pR p
  · intro x hx n
    have hn : 0<(n:ℚ)+x := by positivity
    obtain ⟨p,e⟩ := represent (1/((n:ℚ)+x)) (by positivity)
    have np : neg p= -((n:ℚ)+x) := by dsimp [neg]; rw [e]; field_simp
    have z := pL p
    simp only [neg_L,np] at z
    rw [show -((n:ℚ)+x)-1-1-1= -(n+3+x) by ring,
      show -((n:ℚ)+x)-1-1= -(n+2+x) by ring,
      show -((n:ℚ)+x)-1= -(n+1+x) by ring] at z
    exact z
  · intro n hn
    obtain ⟨p,e⟩ := represent (n:ℚ) (by exact_mod_cast hn)
    have sn (q : Path) : neg (.L q)= -(1+1/val q) := by rw [neg_L]; dsimp [neg]; ring
    rw [←e]
    refine ⟨sn p ▸ leaves p,?_⟩
    have z := terminal_pos p
    simp only [sn,val] at z
    rw [show val p+1+1+1=val p+3 by ring,show val p+1+1=val p+2 by ring] at z
    exact z
  · intro n hn
    obtain ⟨k,e⟩ : ∃ k, n-1=k+1 := ⟨n-2,by omega⟩
    rw [e,state_model]
    simpa only [←generation_size] using sign_count (layer k)

end RationalTree

theorem OMA.solution : type_of% @OMA.S_oeis_a232890.main := RationalTree.finish
