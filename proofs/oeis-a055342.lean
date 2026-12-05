import OMAStatements.S_oeis_a055342

open scoped List
namespace OMA.MobilesFourLeaves
open OMA.S_oeis_a055342

private def size (t : Tree) : ℕ := (counts t).1
private def leaves (t : Tree) : ℕ := (counts t).2

private def treeChildren : Tree → List Tree
  | .node ts => ts

private lemma size_forest (ts : List Tree) : (forest ts).1 = (ts.map size).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [forest,size,ih]

private lemma leaves_forest (ts : List Tree) : (forest ts).2 = (ts.map leaves).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [forest,leaves,ih]

private lemma size_tree (ts : List Tree) : size (.node ts) = 1+(ts.map size).sum := by
  cases ts with
  | nil => rfl
  | cons t ts => dsimp [size,counts]; rw [size_forest]; simp [size,Nat.add_assoc]

private lemma leaves_tree (ts : List Tree) :
    leaves (.node ts) = if ts=[] then 1 else (ts.map leaves).sum := by
  cases ts with
  | nil => rfl
  | cons t ts => simp [leaves,counts,leaves_forest]

private lemma size_pos (t : Tree) : 0 < size t := by
  cases t with
  | node ts => rw [size_tree]; omega

private lemma leaves_pos (t : Tree) : 0 < leaves t := by
  cases t with
  | node ts =>
    rw [leaves_tree]
    cases ts with
    | nil => decide
    | cons t ts =>
      simp only [List.cons_ne_nil,if_false,List.map_cons,List.sum_cons]
      have h := leaves_pos t
      omega
termination_by sizeOf t
decreasing_by simp_wf; omega

private lemma same_grades {a b : Tree} (h : Same a b) : size a=size b ∧ leaves a=leaves b := by
  induction h with
  | refl a => simp
  | symm h ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans h1 h2 ih1 ih2 => exact ⟨ih1.1.trans ih2.1,ih1.2.trans ih2.2⟩
  | rotate us vs =>
    simp only [size_tree,leaves_tree,List.append_eq_nil_iff,List.map_append,List.sum_append]
    constructor
    · omega
    · by_cases he : us=[] ∧ vs=[]
      · simp [he]
      · have h' : ¬(vs=[] ∧ us=[]) := fun h => he ⟨h.2,h.1⟩
        rw [if_neg he,if_neg h',add_comm]
  | child us vs _ ih =>
    simp [size_tree,leaves_tree,ih.1,ih.2]

private abbrev Mob := Quotient mobileSetoid

private def mq (t : Tree) : Mob := Quotient.mk _ t

private def nodes : Mob → ℕ :=
  Quotient.lift size (fun _ _ h => (same_grades h).1)

private def tips : Mob → ℕ :=
  Quotient.lift leaves (fun _ _ h => (same_grades h).2)

private lemma nodes_mq (t : Tree) : nodes (mq t)=size t := rfl

private lemma tips_mq (t : Tree) : tips (mq t)=leaves t := rfl

private lemma nodes_pos (q : Mob) : 0 < nodes q := by
  induction q using Quotient.inductionOn with | h t => exact size_pos t

private lemma tips_pos (q : Mob) : 0 < tips q := by
  induction q using Quotient.inductionOn with | h t => exact leaves_pos t

private def childList (t : Tree) : List Mob := (treeChildren t).map mq

private lemma childList_node (ts : List Tree) : childList (.node ts) = ts.map mq := rfl

private lemma children_rotate {a b : Tree} (h : Same a b) : (childList a).IsRotated (childList b) := by
  induction h with
  | refl a => exact List.IsRotated.refl _
  | symm h ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | rotate us vs => simpa only [childList_node,List.map_append] using
      (List.isRotated_append (l := us.map mq) (l' := vs.map mq))
  | child us vs h _ =>
    have e : mq _ = mq _ := Quotient.sound h
    simp only [childList_node,List.map_append,List.map_cons,e]
    exact List.IsRotated.refl _

private lemma same_list_aux (p : List Tree) {cs ds : List Tree} (h : cs.map mq=ds.map mq) :
    Same (.node (p++cs)) (.node (p++ds)) := by
  induction cs generalizing ds p with
  | nil =>
    have e : ds=[] := by simpa using h.symm
    subst ds
    exact Same.refl _
  | cons c cs ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      obtain ⟨he,ht⟩ := List.cons.inj h
      exact Same.trans (Same.child p cs (Quotient.exact he)) (by
        simpa only [List.append_assoc,List.singleton_append] using ih (p++[d]) ht)

private lemma same_list {cs ds : List Tree} (h : cs.map mq=ds.map mq) :
    Same (.node cs) (.node ds) := same_list_aux [] h

private lemma rotated_same {cs ds : List Tree} (h : (cs.map mq).IsRotated (ds.map mq)) :
    Same (.node cs) (.node ds) := by
  obtain ⟨r,hr,he⟩ := List.isRotated_iff_mod.mp h
  rw [←List.map_rotate] at he
  have hh : r≤cs.length := by simpa using hr
  have e : Same (.node cs) (.node (cs.rotate r)) := by
    rw [List.rotate_eq_drop_append_take hh]
    conv =>
      arg 1
      rw [←List.take_append_drop r cs]
    exact Same.rotate (cs.take r) (cs.drop r)
  exact Same.trans e (same_list he)

private noncomputable def root (qs : List Mob) : Mob :=
  mq (.node (qs.map Quotient.out))

private lemma map_out_mq (qs : List Mob) : (qs.map Quotient.out).map mq=qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,ih]
    exact congrArg (· :: qs) (Quotient.out_eq q)

private lemma root_rot (qs rs : List Mob) : root qs=root rs ↔ qs.IsRotated rs := by
  constructor
  · intro h
    have e := children_rotate (Quotient.exact h)
    simpa only [childList_node,map_out_mq] using e
  · intro h
    apply Quotient.sound
    apply rotated_same
    simpa only [map_out_mq] using h

private lemma nodes_root (qs : List Mob) : nodes (root qs)=1+(qs.map nodes).sum := by
  have e : size ∘ Quotient.out (s := mobileSetoid) = nodes := by
    funext q
    exact congrArg nodes (Quotient.out_eq q)
  simp only [root,nodes_mq,size_tree,List.map_map,e]

private lemma tips_root (qs : List Mob) :
    tips (root qs)=if qs=[] then 1 else (qs.map tips).sum := by
  have e : leaves ∘ Quotient.out (s := mobileSetoid) = tips := by
    funext q
    exact congrArg tips (Quotient.out_eq q)
  simp only [root,tips_mq,leaves_tree,List.map_eq_nil_iff,List.map_map,e]

private lemma root_surj : Function.Surjective root := by
  intro q
  induction q using Quotient.inductionOn with
  | h t =>
    cases t with
    | node ts =>
      refine ⟨ts.map mq,Quotient.sound (same_list ?_)⟩
      exact map_out_mq _

private lemma le_sum_member {α : Type*} (f : α→ℕ) {q : α} {qs : List α} (hq : q∈qs) :
    f q≤(qs.map f).sum := by
  induction qs with
  | nil => simp at hq
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hq with rfl | hn
    · omega
    · have h := ih hn
      omega

private lemma len_le_grade {α : Type*} (f : α→ℕ) (pos : ∀ q, 0<f q) (qs : List α) :
    qs.length≤(qs.map f).sum := by
  induction qs with
  | nil => simp
  | cons v vs ih =>
    have h := pos v
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

private lemma finite_lists {α : Type*} {s : Set α} (hs : s.Finite) (n : ℕ) :
    {l : List α | l.length≤n ∧ ∀ a∈l,a∈s}.Finite := by
  let : Finite s := hs.to_subtype
  let P (d : Fin (n+1)) : Set (List α) :=
    Set.range fun f : Fin d.val → s => List.ofFn (fun j => (f j).val)
  have hf : (⋃ d, P d).Finite := Set.finite_iUnion (fun d => Set.finite_range _)
  apply hf.subset
  intro l hl
  obtain ⟨h1,h2⟩ := hl
  let d : Fin (n+1) := ⟨l.length,by omega⟩
  apply Set.mem_iUnion.mpr
  exact ⟨d,⟨fun i => ⟨l.get i,h2 _ (List.get_mem _ _)⟩,by simp [d]⟩⟩

private lemma finite_nodes (n : ℕ) : {q : Mob | nodes q≤n}.Finite := by
  induction n with
  | zero =>
    apply Set.finite_empty.subset
    intro q (h : nodes q≤0)
    have := nodes_pos q
    omega
  | succ n ih =>
    apply (finite_lists ih n).image root |>.subset
    intro q (hq : nodes q≤n+1)
    obtain ⟨qs,rfl⟩ := root_surj q
    rw [nodes_root] at hq
    refine ⟨qs,⟨?_,?_⟩,rfl⟩
    · have h := len_le_grade nodes nodes_pos qs
      omega
    · intro v hv
      have h := le_sum_member nodes hv
      change nodes v≤n
      omega

private def leafTotal (qs : List Mob) : ℕ := if qs=[] then 1 else (qs.map tips).sum

private abbrev Fiber (n l : ℕ) := {q : Mob // nodes q=n ∧ tips q=l}

private abbrev Children (k n l : ℕ) :=
  {qs : List Mob // qs.length=k ∧ (qs.map nodes).sum=n ∧ leafTotal qs=l}

private abbrev Ordered (k n l : ℕ) :=
  {qs : List Mob // qs.length=k ∧ (qs.map nodes).sum=n ∧ (qs.map tips).sum=l}

private instance finite_fiber (n l : ℕ) : Finite (Fiber n l) :=
  ((finite_nodes n).subset (fun _ h => h.1.le)).to_subtype

private lemma finite_grade_lists (k n : ℕ) :
    {qs : List Mob | qs.length=k ∧ (qs.map nodes).sum=n}.Finite := by
  apply (finite_lists (finite_nodes n) k).subset
  intro qs h
  exact ⟨h.1.le,fun q hq => (le_sum_member nodes hq).trans_eq h.2⟩

private instance finite_children (k n l : ℕ) : Finite (Children k n l) :=
  ((finite_grade_lists k n).subset (fun _ h => ⟨h.1,h.2.1⟩)).to_subtype

private instance finite_ordered (k n l : ℕ) : Finite (Ordered k n l) :=
  ((finite_grade_lists k n).subset (fun _ h => ⟨h.1,h.2.1⟩)).to_subtype

private def rotRel (k n l : ℕ) : Setoid (Children k n l) :=
  Setoid.comap Subtype.val (List.IsRotated.setoid Mob)

private noncomputable def classes (k n l : ℕ) : ℕ := Nat.card (Quotient (rotRel k n l))

private noncomputable def c (n l : ℕ) : ℕ := Nat.card (Fiber n l)

private noncomputable def v (k n l : ℕ) : ℕ := Nat.card (Ordered k n l)

private lemma c_zero_nodes (l : ℕ) : c 0 l=0 := by
  apply Nat.card_eq_zero.mpr
  apply Or.inl
  exact ⟨fun q => (nodes_pos q.val).ne' q.2.1⟩

private lemma c_zero_tips (n : ℕ) : c n 0=0 := by
  apply Nat.card_eq_zero.mpr
  apply Or.inl
  exact ⟨fun q => (tips_pos q.val).ne' q.2.2⟩

private lemma as_c (n : ℕ) : a n = (c n 4 : ℤ) := by
  unfold a c
  apply congrArg (fun n : ℕ => (n : ℤ))
  change _ = Nat.card (↑({q : Mob | nodes q=n ∧ tips q=4} : Set Mob))
  rw [Nat.card_coe_set_eq]
  congr 1
  ext q
  constructor
  · rintro ⟨t,rfl,h⟩
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  · intro h
    induction q using Quotient.inductionOn with
    | h t => exact ⟨t,rfl,Prod.ext h.1 h.2⟩

private noncomputable def catRoot {k n l : ℕ} :
    Quotient (rotRel k n l) → Fiber (n+1) l :=
  Quotient.lift (fun q => ⟨root q.val,
    by rw [nodes_root,q.property.2.1,Nat.add_comm],
    by rw [tips_root]; exact q.property.2.2⟩)
    (fun _ _ h => Subtype.ext ((root_rot _ _).mpr h))

private lemma catRoot_inj {k n l : ℕ} : Function.Injective (@catRoot k n l) := by
  intro q p
  induction q using Quotient.inductionOn with
  | h u =>
    induction p using Quotient.inductionOn with
    | h v =>
      intro h
      exact Quotient.sound ((root_rot _ _).mp (congrArg Subtype.val h))

private noncomputable def rootMap (n l : ℕ)
    (p : Σ k : Fin (l+1), Quotient (rotRel k.val n l)) : Fiber (n+1) l := catRoot p.2

private lemma rootMap_surj (n l : ℕ) : Function.Surjective (rootMap n l) := by
  intro q
  obtain ⟨qs,hq⟩ := root_surj q.val
  have size : (qs.map nodes).sum=n := by
    have h := q.2.1
    rw [←hq,nodes_root] at h
    omega
  have ltips : leafTotal qs=l := by
    have h := q.2.2
    rw [←hq,tips_root] at h
    exact h
  have bound : qs.length≤l := by
    have hl := len_le_grade tips tips_pos qs
    cases qs with
    | nil => simp
    | cons x xs =>
      simp only [leafTotal,List.cons_ne_nil,if_false] at ltips
      exact hl.trans_eq ltips
  let k : Fin (l+1) := ⟨qs.length,by omega⟩
  exact ⟨⟨k,Quotient.mk _ ⟨qs,rfl,size,ltips⟩⟩,Subtype.ext hq⟩

private lemma rootMap_inj (n l : ℕ) : Function.Injective (rootMap n l) := by
  rintro ⟨k,q⟩ ⟨j,p⟩
  induction q using Quotient.inductionOn with
  | h qs =>
    induction p using Quotient.inductionOn with
    | h ps =>
      intro h
      have e : root qs.val=root ps.val := congrArg Subtype.val h
      have r := (root_rot _ _).mp e
      have len := r.perm.length_eq
      rw [qs.2.1,ps.2.1] at len
      have same : k=j := Fin.val_injective len
      subst j
      congr 1
      exact Quotient.sound r

private lemma root_count (n l : ℕ) : c (n+1) l = ∑ k : Fin (l+1), classes k.val n l := by
  rw [c,←Nat.card_congr (Equiv.ofBijective (rootMap n l) ⟨rootMap_inj n l,rootMap_surj n l⟩),
    Nat.card_sigma]
  rfl

private lemma classes_one (n l : ℕ) : classes 1 n l = c n l := by
  let f (q : Fiber n l) : Quotient (rotRel 1 n l) :=
    Quotient.mk _ ⟨[q.val],rfl,by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using q.2.1,
      by simpa [leafTotal] using q.2.2⟩
  have hi : Function.Injective f := by
    intro q v h
    have r : [q.val].IsRotated [v.val] := Quotient.exact h
    apply Subtype.ext
    simpa using List.isRotated_singleton_iff.mp r
  have hs : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | h q =>
      obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp q.2.1
      have h1 : nodes t=n := by simpa [ht] using q.2.2.1
      have h2 : tips t=l := by simpa [ht,leafTotal] using q.2.2.2
      refine ⟨⟨t,h1,h2⟩,Quotient.sound ?_⟩
      change [t].IsRotated q.val
      rw [ht]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

private lemma classes_zero (n l : ℕ) : classes 0 n l = if n=0 ∧ l=1 then 1 else 0 := by
  classical
  have hnil (q : Children 0 n l) : q.val=[] := List.length_eq_zero_iff.mp q.2.1
  have hc (q : Children 0 n l) : n=0 ∧ l=1 := by
    have h := q.2.2
    simpa [hnil q,leafTotal,eq_comm] using h
  by_cases e : n=0 ∧ l=1
  · rw [if_pos e]
    let : Unique (Quotient (rotRel 0 n l)) := {
      default := Quotient.mk _ ⟨[],rfl,e.1.symm,e.2.symm⟩
      uniq q := by
        induction q using Quotient.inductionOn with
        | h v =>
          apply Quotient.sound
          change v.val.IsRotated []
          rw [hnil v] }
    rw [classes,Nat.card_unique]
  · rw [if_neg e]
    apply Nat.card_eq_zero.mpr
    apply Or.inl
    exact ⟨fun q => Quotient.inductionOn q (fun x => e (hc x))⟩

private lemma v_zero (n l : ℕ) : v 0 n l = if n=0 ∧ l=0 then 1 else 0 := by
  classical
  have hnil (q : Ordered 0 n l) : q.val=[] := List.length_eq_zero_iff.mp q.2.1
  have hc (q : Ordered 0 n l) : n=0 ∧ l=0 := by
    have h := q.2.2
    simpa [hnil q,eq_comm] using h
  by_cases e : n=0 ∧ l=0
  · rw [if_pos e]
    let : Unique (Ordered 0 n l) := {
      default := ⟨[],rfl,e.1.symm,e.2.symm⟩
      uniq q := Subtype.ext (hnil q) }
    rw [v,Nat.card_unique]
  · rw [if_neg e]
    apply Nat.card_eq_zero.mpr
    apply Or.inl
    exact ⟨fun q => e (hc q)⟩

private noncomputable def glue (k n l : ℕ)
    (p : Σ i : Fin (n+1), Σ j : Fin (l+1), Fiber i.val j.val × Ordered k (n-i.val) (l-j.val)) :
    Ordered (k+1) n l := by
  obtain ⟨i,j,x,xs⟩ := p
  refine ⟨x.val::xs.val,by simp [xs.2.1],?_,?_⟩
  · have hi := i.isLt
    simp only [List.map_cons,List.sum_cons,x.2.1,xs.2.2.1]
    omega
  · have hj := j.isLt
    simp only [List.map_cons,List.sum_cons,x.2.2,xs.2.2.2]
    omega

private lemma glue_inj (k n l : ℕ) : Function.Injective (glue k n l) := by
  rintro ⟨i,j,x,xs⟩ ⟨i',j',y,ys⟩ h
  obtain ⟨head,tail⟩ := List.cons.inj (congrArg Subtype.val h)
  have eqi : i=i' := Fin.val_injective (x.2.1.symm.trans ((congrArg nodes head).trans y.2.1))
  have eqj : j=j' := Fin.val_injective (x.2.2.symm.trans ((congrArg tips head).trans y.2.2))
  subst i' j'
  have eqx : x=y := Subtype.ext head
  have eqxs : xs=ys := Subtype.ext tail
  subst y ys
  rfl

private lemma glue_surj (k n l : ℕ) : Function.Surjective (glue k n l) := by
  rintro ⟨xs,hk,hn,hl⟩
  cases xs with
  | nil => simp at hk
  | cons x xs =>
    simp only [List.length_cons,Nat.add_right_cancel_iff] at hk
    simp only [List.map_cons,List.sum_cons] at hn hl
    let i : Fin (n+1) := ⟨nodes x,by omega⟩
    let j : Fin (l+1) := ⟨tips x,by omega⟩
    refine ⟨⟨i,j,⟨x,rfl,rfl⟩,⟨xs,hk,?_,?_⟩⟩,rfl⟩
    · dsimp [i]; omega
    · dsimp [j]; omega

private lemma v_step (k n l : ℕ) :
    v (k+1) n l = ∑ i : Fin (n+1), ∑ j : Fin (l+1), c i.val j.val * v k (n-i.val) (l-j.val) := by
  rw [v,←Nat.card_congr (Equiv.ofBijective (glue k n l) ⟨glue_inj k n l,glue_surj k n l⟩),Nat.card_sigma]
  simp only [Nat.card_sigma,Nat.card_prod,c,v]

private lemma leafTotal_rotate (qs : List Mob) (r : ℕ) : leafTotal (qs.rotate r)=leafTotal qs := by
  by_cases e : qs=[]
  · simp [e,leafTotal]
  · have ne : qs.rotate r≠[] := by
      intro h
      apply e
      apply List.length_eq_zero_iff.mp
      simpa using congrArg List.length h
    rw [leafTotal,leafTotal,if_neg e,if_neg ne]
    exact ((List.rotate_perm qs r).map tips).sum_eq

private instance rotationAction (k n l : ℕ) [NeZero k] : AddAction (ZMod k) (Children k n l) where
  vadd g q := ⟨q.val.rotate g.val,
    by rw [List.length_rotate,q.2.1],
    (((List.rotate_perm q.val g.val).map nodes).sum_eq).trans q.2.2.1,
    (leafTotal_rotate q.val g.val).trans q.2.2.2⟩
  zero_vadd q := by
    apply Subtype.ext
    change q.val.rotate (ZMod.val (0 : ZMod k)) = q.val
    simp
  add_vadd g h q := by
    apply Subtype.ext
    change q.val.rotate (g+h).val = (q.val.rotate h.val).rotate g.val
    rw [ZMod.val_add,List.rotate_rotate,add_comm h.val]
    simpa only [q.2.1] using List.rotate_mod q.val (g.val+h.val)

private lemma orbit_iff {k n l : ℕ} [NeZero k] (u w : Children k n l) :
    (rotRel k n l).r u w ↔ (AddAction.orbitRel (ZMod k) (Children k n l)).r u w := by
  change u.val.IsRotated w.val ↔ ∃ g : ZMod k, g +ᵥ w=u
  constructor
  · intro h
    obtain ⟨r,hr⟩ := h.symm
    refine ⟨(r : ZMod k),Subtype.ext ?_⟩
    change w.val.rotate (r : ZMod k).val=u.val
    rw [ZMod.val_natCast]
    have he : w.val.rotate (r%k)=w.val.rotate r := by
      simpa only [w.2.1] using List.rotate_mod w.val r
    exact he.trans hr
  · rintro ⟨g,h⟩
    apply List.IsRotated.symm
    exact ⟨g.val,congrArg Subtype.val h⟩

private abbrev Fixed (k n l r : ℕ) := {q : Children k n l // q.val.rotate r=q.val}

private noncomputable def fc (k n l r : ℕ) : ℕ := Nat.card (Fixed k n l r)

private lemma fixed_card {k n l : ℕ} [NeZero k] (g : ZMod k) :
    Nat.card (AddAction.fixedBy (Children k n l) g) = fc k n l g.val := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro q
  change g +ᵥ q=q ↔ q.val.rotate g.val=q.val
  exact Subtype.ext_iff

private lemma burnside (k n l : ℕ) [NeZero k] :
    ∑ g : ZMod k, fc k n l g.val = classes k n l * k := by
  classical
  let : (∀ g : ZMod k, Fintype (AddAction.fixedBy (Children k n l) g)) :=
    fun g => Fintype.ofFinite _
  let : Fintype (Quotient (AddAction.orbitRel (ZMod k) (Children k n l))) := Fintype.ofFinite _
  have h := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (ZMod k) (Children k n l)
  have q :
      Nat.card (Quotient (AddAction.orbitRel (ZMod k) (Children k n l))) = classes k n l :=
    (Nat.card_congr (Quotient.congrRight (orbit_iff (k:=k) (n:=n) (l:=l)))).symm
  simp only [←Nat.card_eq_fintype_card,fixed_card,q,Nat.card_zmod] at h
  exact h

private lemma leafTotal_nonempty {qs : List Mob} (h : 0<qs.length) :
    leafTotal qs=(qs.map tips).sum := by
  cases qs with
  | nil => simp at h
  | cons x xs => simp [leafTotal]

private lemma fc_zero (k n l : ℕ) (hk : 0<k) : fc k n l 0 = v k n l := by
  have he (q : List Mob) (hlen : q.length=k) :
      leafTotal q=(q.map tips).sum := leafTotal_nonempty (hlen.symm ▸ hk)
  let e : Fixed k n l 0 ≃ Ordered k n l := {
    toFun := fun q => ⟨q.val.val,q.val.2.1,q.val.2.2.1,
      (he _ q.val.2.1).symm.trans q.val.2.2.2⟩
    invFun := fun q => ⟨⟨q.val,q.2.1,q.2.2.1,(he _ q.2.1).trans q.2.2.2⟩,List.rotate_zero _⟩
    left_inv := fun q => Subtype.ext (Subtype.ext rfl)
    right_inv := fun q => Subtype.ext rfl }
  exact Nat.card_congr e

private def repeated {α : Type*} (d : ℕ) (xs : List α) : List α :=
  (List.replicate d xs).flatten

private lemma repeated_succ {α : Type*} (d : ℕ) (xs : List α) :
    repeated (d+1) xs=xs++repeated d xs := by simp only [repeated,List.replicate_succ,List.flatten_cons]

private lemma length_repeated {α : Type*} (d : ℕ) (xs : List α) :
    (repeated d xs).length=d*xs.length := by
  induction d with
  | zero => simp [repeated]
  | succ d ih => simp [repeated_succ,ih,Nat.succ_mul,Nat.add_comm]

private lemma sum_repeated {α : Type*} (f : α→ℕ) (d : ℕ) (xs : List α) :
    ((repeated d xs).map f).sum=d*(xs.map f).sum := by
  induction d with
  | zero => simp [repeated]
  | succ d ih => simp [repeated_succ,ih,Nat.succ_mul,Nat.add_comm]

private lemma take_repeated {α : Type*} {d : ℕ} (hd : 0<d) (xs : List α) :
    (repeated d xs).take xs.length=xs := by
  cases d with
  | zero => omega
  | succ d => simp [repeated,List.replicate_succ]

private abbrev Scaled (j f n l : ℕ) :=
  {qs : List Mob // qs.length=j ∧ f*(qs.map nodes).sum=n ∧ f*(qs.map tips).sum=l}

private instance finite_scaled (j f n l : ℕ) [hf : NeZero f] : Finite (Scaled j f n l) :=
  ((finite_grade_lists j (n/f)).subset (fun _ h =>
    ⟨h.1,by rw [←h.2.1,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hf.out)]⟩)).to_subtype

private noncomputable def scaled (j f n l : ℕ) : ℕ := Nat.card (Scaled j f n l)

private lemma fc_scaled (k n l r j f : ℕ) (hk : 0<k) (hf : 0<f) (eq : k=f*j)
    (h : ∀ qs : List Mob, qs.length=k →
      (qs.rotate r=qs ↔ ∃ ts : List Mob, ts.length=j ∧ repeated f ts=qs)) :
    fc k n l r = scaled j f n l := by
  let glue (t : Scaled j f n l) : Fixed k n l r := by
    have he : (repeated f t.val).length=k := by rw [length_repeated,t.2.1,←eq]
    refine ⟨⟨repeated f t.val,he,?_,?_⟩,(h _ he).mpr ⟨t.val,t.2.1,rfl⟩⟩
    · rw [sum_repeated,t.2.2.1]
    · rw [leafTotal_nonempty (he.symm ▸ hk),sum_repeated,t.2.2.2]
  have hi : Function.Injective glue := by
    intro a b h
    have e : repeated f a.val=repeated f b.val := congrArg (fun u => u.val.val) h
    apply Subtype.ext
    have p := congrArg (List.take j) e
    simpa only [← a.2.1, take_repeated hf] using p.trans (by simpa only [← b.2.1] using take_repeated hf b.val)
  have hs : Function.Surjective glue := by
    intro q
    obtain ⟨t,ht,he⟩ := (h q.val.val q.val.2.1).mp q.2
    have hn := q.val.2.2.1
    have hl := q.val.2.2.2
    have hp : 0<q.val.val.length := q.val.2.1.symm ▸ hk
    rw [leafTotal_nonempty hp,←he,sum_repeated] at hl
    rw [←he,sum_repeated] at hn
    exact ⟨⟨t,ht,hn,hl⟩,Subtype.ext (Subtype.ext he)⟩
  exact (Nat.card_congr (Equiv.ofBijective glue ⟨hi,hs⟩)).symm

private lemma period21 (qs : List Mob) (h : qs.length=2) :
    qs.rotate 1=qs ↔ ∃ ts : List Mob, ts.length=1 ∧ repeated 2 ts=qs := by
  constructor
  · intro hf
    rcases qs with _|⟨a,_|⟨b,t⟩⟩ <;> simp at h
    subst t
    change [b,a] = [a,b] at hf
    simp only [List.cons.injEq] at hf
    have e : b=a := hf.1
    subst b
    exact ⟨[a],rfl,rfl⟩
  · rintro ⟨ts,ht,rfl⟩
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp ht
    rfl

private lemma period31 (qs : List Mob) (h : qs.length=3) :
    qs.rotate 1=qs ↔ ∃ ts : List Mob, ts.length=1 ∧ repeated 3 ts=qs := by
  constructor
  · intro hf
    rcases qs with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> simp at h
    subst t
    change [b,c,a] = [a,b,c] at hf
    simp only [List.cons.injEq] at hf
    have e : b=a := hf.1
    have e' : c=b := hf.2.1
    subst b c
    exact ⟨[a],rfl,rfl⟩
  · rintro ⟨ts,ht,rfl⟩
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp ht
    rfl

private lemma period32 (qs : List Mob) (h : qs.length=3) :
    qs.rotate 2=qs ↔ ∃ ts : List Mob, ts.length=1 ∧ repeated 3 ts=qs := by
  constructor
  · intro hf
    rcases qs with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> simp at h
    subst t
    change [c,a,b] = [a,b,c] at hf
    simp only [List.cons.injEq] at hf
    have e : b=a := hf.2.1.symm
    have e' : c=a := hf.1
    subst b c
    exact ⟨[a],rfl,rfl⟩
  · rintro ⟨ts,ht,rfl⟩
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp ht
    rfl

private lemma period41 (qs : List Mob) (h : qs.length=4) :
    qs.rotate 1=qs ↔ ∃ ts : List Mob, ts.length=1 ∧ repeated 4 ts=qs := by
  constructor
  · intro hf
    rcases qs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩ <;> simp at h
    subst t
    change [b,c,d,a] = [a,b,c,d] at hf
    simp only [List.cons.injEq] at hf
    have e : b=a := hf.1
    have e' : c=b := hf.2.1
    have e'' : d=c := hf.2.2.1
    subst b c d
    exact ⟨[a],rfl,rfl⟩
  · rintro ⟨ts,ht,rfl⟩
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp ht
    rfl

private lemma period42 (qs : List Mob) (h : qs.length=4) :
    qs.rotate 2=qs ↔ ∃ ts : List Mob, ts.length=2 ∧ repeated 2 ts=qs := by
  constructor
  · intro hf
    rcases qs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩ <;> simp at h
    subst t
    change [c,d,a,b] = [a,b,c,d] at hf
    simp only [List.cons.injEq] at hf
    have e : c=a := hf.1
    have e' : d=b := hf.2.1
    subst c d
    exact ⟨[a,b],rfl,rfl⟩
  · rintro ⟨ts,ht,rfl⟩
    rcases ts with _|⟨x,_|⟨y,t⟩⟩ <;> simp at ht
    subst t
    rfl

private lemma period43 (qs : List Mob) (h : qs.length=4) :
    qs.rotate 3=qs ↔ ∃ ts : List Mob, ts.length=1 ∧ repeated 4 ts=qs := by
  constructor
  · intro hf
    rcases qs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩ <;> simp at h
    subst t
    change [d,a,b,c] = [a,b,c,d] at hf
    simp only [List.cons.injEq] at hf
    have e : d=a := hf.1
    have e' : b=a := hf.2.1.symm
    have e'' : c=b := hf.2.2.1.symm
    subst b c d
    exact ⟨[a],rfl,rfl⟩
  · rintro ⟨ts,ht,rfl⟩
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp ht
    rfl

private lemma scaled_div (j f n l : ℕ) (hf : 0<f) :
    scaled j f n l = if f∣n ∧ f∣l then v j (n/f) (l/f) else 0 := by
  classical
  by_cases e : f∣n ∧ f∣l
  · rw [if_pos e]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro qs
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h1,by rw [←h2,Nat.mul_div_cancel_left _ hf],by rw [←h3,Nat.mul_div_cancel_left _ hf]⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h1,by rw [h2,Nat.mul_div_cancel' e.1],by rw [h3,Nat.mul_div_cancel' e.2]⟩
  · rw [if_neg e]
    apply Nat.card_eq_zero.mpr
    apply Or.inl
    exact ⟨fun a => e ⟨⟨_,a.2.2.1.symm⟩,⟨_,a.2.2.2.symm⟩⟩⟩

private lemma fixed_two (n l : ℕ) :
    classes 2 n l * 2 = v 2 n l+scaled 1 2 n l := by
  have h := burnside 2 n l
  change (∑ g : Fin 2, fc 2 n l g.val) = _ at h
  rw [Fin.sum_univ_two] at h
  simpa [fc_zero 2 n l (by decide),fc_scaled 2 n l 1 1 2 (by decide) (by decide) rfl period21] using h.symm

private lemma fixed_three (n l : ℕ) :
    classes 3 n l * 3 = v 3 n l+scaled 1 3 n l+scaled 1 3 n l := by
  have h := burnside 3 n l
  change (∑ g : Fin 3, fc 3 n l g.val) = _ at h
  rw [Fin.sum_univ_three] at h
  simpa [fc_zero 3 n l (by decide),fc_scaled 3 n l 1 1 3 (by decide) (by decide) rfl period31,
    fc_scaled 3 n l 2 1 3 (by decide) (by decide) rfl period32,add_assoc] using h.symm

private lemma fixed_four (n l : ℕ) :
    classes 4 n l * 4 = v 4 n l+scaled 1 4 n l+scaled 2 2 n l+scaled 1 4 n l := by
  have h := burnside 4 n l
  change (∑ g : Fin 4, fc 4 n l g.val) = _ at h
  rw [Fin.sum_univ_four] at h
  simpa [fc_zero 4 n l (by decide),fc_scaled 4 n l 1 1 4 (by decide) (by decide) rfl period41,
    fc_scaled 4 n l 2 2 2 (by decide) (by decide) rfl period42,
    fc_scaled 4 n l 3 1 4 (by decide) (by decide) rfl period43,add_assoc] using h.symm

open PowerSeries

private abbrev PS := PowerSeries ℚ

private noncomputable def L (l : ℕ) : PS := PowerSeries.mk fun n => (c n l:ℚ)

private noncomputable def V (k l : ℕ) : PS := PowerSeries.mk fun n => (v k n l:ℚ)

private noncomputable def C (k l : ℕ) : PS := PowerSeries.mk fun n => (classes k n l:ℚ)


private lemma L_zero : L 0=0 := by
  apply PowerSeries.ext
  intro n
  simp [L,c_zero_tips]

private lemma V_short {k l : ℕ} (h : l<k) : V k l=0 := by
  apply PowerSeries.ext
  intro n
  have e : v k n l=0 := by
    apply Nat.card_eq_zero.mpr
    apply Or.inl
    refine ⟨fun q => ?_⟩
    have p := len_le_grade tips tips_pos q.val
    exact h.not_ge (by simpa only [q.2.1,q.2.2.2] using p)
  simp [V,e]

private lemma V_zero (l : ℕ) : V 0 l = if l=0 then 1 else 0 := by
  apply PowerSeries.ext
  intro n
  by_cases h : l=0 <;> by_cases h' : n=0 <;>
    simp [V,v_zero,h,h',PowerSeries.coeff_one]

private lemma V_step (k l : ℕ) :
    V (k+1) l = ∑ j ∈ Finset.range (l+1), L j * V k (l-j) := by
  apply PowerSeries.ext
  intro n
  simp only [V,PowerSeries.coeff_mk,v_step,Nat.cast_sum,Nat.cast_mul,map_sum]
  conv_rhs =>
    arg 2
    intro j
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [L,V,PowerSeries.coeff_mk]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Fin (l+1), ∑ i ∈ Finset.range (n+1),
        (c i j.val:ℚ) * (v k (n-i) (l-j.val):ℚ) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Fin.sum_univ_eq_sum_range (fun i => (c i j.val:ℚ) * (v k (n-i) (l-j.val):ℚ)) _
    _ = _ := Fin.sum_univ_eq_sum_range
      (fun j => ∑ i ∈ Finset.range (n+1), (c i j:ℚ) * (v k (n-i) (l-j):ℚ)) _

private lemma V_one (l : ℕ) : V 1 l = L l := by
  rw [show (1:ℕ)=0+1 by decide,V_step]
  rw [Finset.sum_eq_single l]
  · simp [V_zero]
  · intro b _ h
    have hb : b<l := by
      have hh : b<l+1 := Finset.mem_range.mp ‹b∈Finset.range (l+1)›
      omega
    simp [V_zero,show l-b≠0 by omega]
  · exact fun h => False.elim (h (Finset.mem_range.mpr (by omega)))

private lemma V22 : V 2 2=L 1^2 := by
  rw [show (2:ℕ)=1+1 by decide,V_step]
  simp [V_one,L_zero,Finset.sum_range_succ,pow_two]

private lemma V23 : V 2 3=2*(L 1*L 2) := by
  rw [show (2:ℕ)=1+1 by decide,V_step]
  simp [V_one,L_zero,Finset.sum_range_succ]
  ring

private lemma V24 : V 2 4=2*(L 1*L 3)+L 2^2 := by
  rw [show (2:ℕ)=1+1 by decide,V_step]
  simp [V_one,L_zero,Finset.sum_range_succ]
  ring

private lemma V33 : V 3 3=L 1^3 := by
  rw [show (3:ℕ)=2+1 by decide,V_step]
  simp [L_zero,Finset.sum_range_succ,V22,V_short (by decide : 0<2),V_short (by decide : 1<2)]
  ring

private lemma V34 : V 3 4=3*(L 1^2*L 2) := by
  rw [show (3:ℕ)=2+1 by decide,V_step]
  simp [L_zero,Finset.sum_range_succ,V22,V23,V_short (by decide : 0<2),V_short (by decide : 1<2)]
  ring

private lemma V44 : V 4 4=L 1^4 := by
  rw [show (4:ℕ)=3+1 by decide,V_step]
  simp [L_zero,Finset.sum_range_succ,V33,V_short (by decide : 0<3),V_short (by decide : 1<3),
    V_short (by decide : 2<3)]
  ring

private lemma L_step (l : ℕ) : L l = X * ∑ k : Fin (l+1), C k.val l := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [L,c_zero_nodes,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [PowerSeries.coeff_succ_X_mul,map_sum,C,L,PowerSeries.coeff_mk,root_count,Nat.cast_sum]

private lemma C0 (l : ℕ) : C 0 l = if l=1 then 1 else 0 := by
  apply PowerSeries.ext
  intro n
  by_cases h:n=0 <;> by_cases h':l=1 <;>
    simp [C,classes_zero,h,h',PowerSeries.coeff_one]

private lemma C1 (l : ℕ) : C 1 l=L l := by
  apply PowerSeries.ext
  intro n
  simp [C,L,classes_one]

private noncomputable def expandBy (r : ℕ) [NeZero r] (x : PS) : PS := x.expand r (NeZero.ne r)

private lemma scaled_series (k r l : ℕ) [NeZero r] :
    (PowerSeries.mk fun n => (scaled k r n l:ℚ)) =
      if r∣l then expandBy r (V k (l/r)) else 0 := by
  apply PowerSeries.ext
  intro n
  have hr : 0<r := Nat.pos_of_ne_zero (NeZero.ne r)
  rw [PowerSeries.coeff_mk,scaled_div _ _ _ _ hr]
  by_cases hl : r∣l <;> by_cases hn : r∣n <;>
    simp [hl,hn,expandBy,PowerSeries.coeff_expand,V]

private lemma C_two (l : ℕ) :
    2*C 2 l = V 2 l + (if 2∣l then expandBy 2 (L (l/2)) else 0) := by
  have se : (PowerSeries.mk fun n => (scaled 1 2 n l:ℚ)) =
      if 2∣l then expandBy 2 (L (l/2)) else 0 := by rw [scaled_series,V_one]
  rw [←se,show (2:PS)=PowerSeries.C 2 by simp only [map_ofNat]]
  apply PowerSeries.ext
  intro n
  simp only [map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk,C,V]
  exact_mod_cast (by simpa [mul_comm] using fixed_two n l)

private lemma C_three (l : ℕ) :
    3*C 3 l = V 3 l + (if 3∣l then 2*expandBy 3 (L (l/3)) else 0) := by
  have se : (PowerSeries.mk fun n => (scaled 1 3 n l:ℚ)) =
      if 3∣l then expandBy 3 (L (l/3)) else 0 := by rw [scaled_series,V_one]
  have e : (if 3∣l then 2*expandBy 3 (L (l/3)) else 0) =
      (PowerSeries.mk fun n => (scaled 1 3 n l:ℚ)) +
      (PowerSeries.mk fun n => (scaled 1 3 n l:ℚ)) := by rw [se]; split <;> ring
  rw [e,show (3:PS)=PowerSeries.C 3 by simp only [map_ofNat]]
  apply PowerSeries.ext
  intro n
  simp only [map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk,C,V]
  exact_mod_cast (by simpa [mul_comm,add_assoc] using fixed_three n l)

private lemma C_four :
    4*C 4 4 = L 1^4+2*expandBy 4 (L 1)+expandBy 2 (L 1^2) := by
  have e1 : (PowerSeries.mk fun n => (scaled 1 4 n 4:ℚ)) = expandBy 4 (L 1) := by
    rw [scaled_series,V_one]; simp
  have e2 : (PowerSeries.mk fun n => (scaled 2 2 n 4:ℚ)) = expandBy 2 (L 1^2) := by
    rw [scaled_series]
    norm_num [V22]
  rw [←e1,←e2,show (4:PS)=PowerSeries.C 4 by simp only [map_ofNat],←V44,two_mul]
  apply PowerSeries.ext
  intro n
  simp only [map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk,C,V]
  exact_mod_cast (by have h := fixed_four n 4; omega)
private lemma L_step_range (l : ℕ) : L l = X * ∑ k ∈ Finset.range (l+1), C k l := by
  rw [L_step l,Fin.sum_univ_eq_sum_range (fun i => C i l)]


private lemma r1 : (1-X)*L 1=X := by
  have h := L_step_range 1
  norm_num [Finset.sum_range_succ,C0,C1] at h
  linear_combination h

private lemma r2 : 2*(1-X)*L 2=X*(L 1^2+expandBy 2 (L 1)) := by
  have h := L_step_range 2
  norm_num [Finset.sum_range_succ,C0,C1] at h
  have h2 := C_two 2
  norm_num [V22] at h2
  linear_combination 2*h+X*h2

private lemma nz_num (n : ℕ) (hn : n≠0) : (n:PS)≠0 := by
  intro h
  have e := congrArg (constantCoeff : PS →+* ℚ) h
  simp only [map_natCast,map_zero,Nat.cast_eq_zero] at e
  exact hn e

private lemma r3 : 3*(1-X)*L 3=X*(3*(L 1*L 2)+L 1^3+2*expandBy 3 (L 1)) := by
  have h := L_step_range 3
  norm_num [Finset.sum_range_succ,C0,C1] at h
  have h2 := C_two 3
  norm_num [V23] at h2
  have e : C 2 3=L 1*L 2 := h2.resolve_right (nz_num 2 (by decide))
  rw [e] at h
  have h3 := C_three 3
  norm_num [V33] at h3
  linear_combination 3*h+X*h3

private lemma r4 : 4*(1-X)*L 4 =
    X*(4*(L 1*L 3)+2*(L 2^2+expandBy 2 (L 2))+4*(L 1^2*L 2)+
      L 1^4+2*expandBy 4 (L 1)+(expandBy 2 (L 1))^2) := by
  have h := L_step_range 4
  norm_num [Finset.sum_range_succ,C0,C1] at h
  have h2 := C_two 4
  norm_num [V24] at h2
  have h3 := C_three 4
  norm_num [V34] at h3
  have e : C 3 4=L 1^2*L 2 := h3.resolve_right (nz_num 3 (by decide))
  rw [e] at h
  have h4 := C_four
  have p2 : expandBy 2 (L 1^2) = (expandBy 2 (L 1))^2 := by
    unfold expandBy
    rw [map_pow]
  rw [p2] at h4
  linear_combination 4*h+2*X*h2+X*h4

private abbrev K := FractionRing PS
private noncomputable def emb : PS →+* K := algebraMap PS K
private noncomputable def x : K := emb X

private lemma emb_inj : Function.Injective emb := IsFractionRing.injective PS K

private instance : CharZero PS :=
  charZero_of_injective_ringHom (f := (PowerSeries.C : ℚ →+* PS))
    (fun _ _ h => by simpa only [PowerSeries.constantCoeff_C] using congrArg (constantCoeff : PS →+* ℚ) h)

private instance : CharZero K := charZero_of_injective_ringHom emb_inj

private lemma emb_X : emb X=x := rfl

private lemma nonzero (n : ℕ) (hn : n≠0) : 1-x^n≠0 := by
  intro h
  have he : emb (1-X^n)=0 := by simpa only [map_sub,map_one,map_pow,x] using h
  have hh : (1:PS)-X^n=0 := emb_inj (by simpa only [map_zero] using he)
  have e := congrArg (constantCoeff : PS →+* ℚ) hh
  simp only [map_sub,map_pow,map_one,constantCoeff_X,zero_pow hn,map_zero,sub_zero,one_ne_zero] at e

private lemma nonzero1 : 1-x≠0 := by simpa only [pow_one] using nonzero 1 (by decide)

private lemma u1 : emb (L 1)=x/(1-x) := by
  apply (eq_div_iff nonzero1).mpr
  have h := congrArg emb r1
  simp only [map_mul,map_sub,map_one,emb_X] at h
  rwa [mul_comm]

private lemma u1_exp (p : ℕ) [NeZero p] : emb (expandBy p (L 1))=x^p/(1-x^p) := by
  apply (eq_div_iff (nonzero p (NeZero.ne p))).mpr
  have h := congrArg (fun f => emb (expandBy p f)) r1
  simp only [expandBy,map_mul,map_sub,map_one,PowerSeries.expand_X,map_pow,emb_X] at h
  rwa [mul_comm]

private lemma u2 : emb (L 2)=x^3/((1-x)^2*(1-x^2)) := by
  have h := congrArg emb r2
  simp only [map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,emb_X,u1,u1_exp] at h
  have e : emb (L 2) = x/(1-x) * ((x/(1-x))^2+x^2/(1-x^2))/2 := by
    apply (eq_div_iff (by norm_num : (2 : K)≠0)).mpr
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff nonzero1).mpr
    linear_combination h
  rw [e]
  field_simp [nonzero1,nonzero 2 (by decide)]
  ring

private lemma u2_clear : L 2*((1-X)^2*(1-X^2))=X^3 := by
  apply emb_inj
  simp only [map_mul,map_pow,map_sub,map_one,emb_X,u2]
  exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ nonzero1) (nonzero 2 (by decide)))

private lemma u2_exp : emb (expandBy 2 (L 2))=x^6/((1-x^2)^2*(1-x^4)) := by
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ (nonzero 2 (by decide))) (nonzero 4 (by decide)))).mpr
  have h := congrArg (fun f => emb (expandBy 2 f)) u2_clear
  simp only [expandBy,map_mul,map_sub,map_one,map_pow,PowerSeries.expand_X,emb_X,←pow_mul] at h
  simpa only [expandBy] using h

private lemma u3 :
    emb (L 3)=x^4*(1+x^2+2*x^3-x^4)/((1-x)^3*(1-x^2)*(1-x^3)) := by
  have h := congrArg emb r3
  simp only [map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,emb_X,u1,u2,u1_exp] at h
  have e : emb (L 3) = x/(1-x)*(3*(x/(1-x)*(x^3/((1-x)^2*(1-x^2))))+
      (x/(1-x))^3+2*(x^3/(1-x^3)))/3 := by
    apply (eq_div_iff (by norm_num : (3 : K)≠0)).mpr
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff nonzero1).mpr
    linear_combination h
  rw [e]
  field_simp [nonzero1,nonzero 2 (by decide),nonzero 3 (by decide)]
  ring

private noncomputable def denomPoly : PS := -(1-X)^3*(1-X^2)^2*(1-X^3)*(1-X^4)

private noncomputable def numerPoly : PS :=
  -X^5-X^6-5*X^7-6*X^8-9*X^9-5*X^10-2*X^11-2*X^12+X^14

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
private lemma mobile_gf : L 4*denomPoly=numerPoly := by
  apply emb_inj
  have h := congrArg emb r4
  simp only [map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,emb_X,u1,u2,u3,u1_exp,u2_exp] at h
  have div : emb (L 4) = ((4*(1-x))⁻¹) *
      (x*(4*(x/(1-x)*(x^4*(1+x^2+2*x^3-x^4)/((1-x)^3*(1-x^2)*(1-x^3)))) +
        2*((x^3/((1-x)^2*(1-x^2)))^2+x^6/((1-x^2)^2*(1-x^4))) +
        4*((x/(1-x))^2*(x^3/((1-x)^2*(1-x^2))))+
        (x/(1-x))^4+2*(x^4/(1-x^4))+(x^2/(1-x^2))^2)) := by
    apply (eq_inv_mul_iff_mul_eq₀ (mul_ne_zero (by norm_num) nonzero1)).mpr
    exact h
  simp only [denomPoly,numerPoly,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,map_neg,emb_X,div]
  field_simp [nonzero1,nonzero 2 (by decide),nonzero 3 (by decide),nonzero 4 (by decide)]
  ring

private noncomputable def packed (xs : List ℤ) : PS :=
  PowerSeries.mk fun n => ((xs[n]?.getD 0):ℚ)

private lemma packed_sum (xs : List ℤ) :
    packed xs = ∑ i ∈ Finset.range xs.length, PowerSeries.C ((xs[i]?.getD 0 : ℤ):ℚ) * (X : PS)^i := by
  apply PowerSeries.ext
  intro n
  simp only [packed,PowerSeries.coeff_mk,map_sum,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb
    simp [show n≠b from hb.symm]
  · intro hn
    have h : xs.length≤n := by simpa using hn
    simp [List.getElem?_eq_none h]

private lemma packed_den : packed den=denomPoly := by
  rw [packed_sum]
  norm_num [den,Finset.sum_range_succ,map_intCast,denomPoly]
  ring

private lemma packed_num : packed num=numerPoly := by
  rw [packed_sum]
  norm_num [num,Finset.sum_range_succ,map_intCast,numerPoly]
  ring

private lemma coefficient_identity (n : ℕ) :
    ((List.range (n+1)).map fun j => den[j]?.getD 0*a (n-j)).sum = num[n]?.getD 0 := by
  have e : packed den*L 4 = packed num := by rw [packed_den,packed_num,mul_comm,mobile_gf]
  have h := congrArg (PowerSeries.coeff n) e
  simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    packed,L,PowerSeries.coeff_mk] at h
  rw [←List.sum_toFinset _ (List.nodup_range),List.toFinset_range]
  simp only [as_c]
  exact_mod_cast h

end OMA.MobilesFourLeaves

open OMA.MobilesFourLeaves in
theorem OMA.solution : type_of% @OMA.S_oeis_a055342.main := coefficient_identity
