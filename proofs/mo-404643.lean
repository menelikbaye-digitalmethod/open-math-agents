import OMAStatements.S_mo_404643

open SimpleGraph Function
open scoped Finset

private theorem orientation {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (reg : ∀ v, G.degree v = 2*k) :
    ∃ f : G.edgeSet ≃ V × Fin k, ∀ e, (f e).1 ∈ e.val := by
  classical
  let r : G.edgeSet → V × Fin k → Prop := fun e x => x.1 ∈ e.val
  have Hall : ∀ S : Finset G.edgeSet, #S ≤ #(Finset.univ.filter fun x => ∃ e ∈ S, r e x) := by
    intro S
    let U : Finset V := Finset.univ.filter fun v => ∃ e ∈ S, v ∈ e.val
    have E : (Finset.univ.filter fun x => ∃ e ∈ S, r e x) = U ×ˢ (Finset.univ : Finset (Fin k)) := by
      ext x; simp [U,r]
    rw [E, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    let vE : Finset (Sym2 V) := S.image Subtype.val
    let D : Finset G.Dart := Finset.univ.filter fun d => d.edge ∈ vE
    have hd : #D = #S * 2 := by
      rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ vE Dart.edge]
      calc
        _ = #vE * 2 := Finset.sum_const_nat (fun e he => by
          obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
          exact G.dart_edge_fiber_card a.val a.prop)
        _ = _ := by rw [Finset.card_image_of_injective _ Subtype.val_injective]
    have hc : #D ≤ #U * (2*k) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun d : G.Dart => d.fst) (t := U) (s := D) (by
        intro d hd
        have hh : d.edge ∈ vE := (Finset.mem_filter.mp hd).2
        obtain ⟨a,ha,h⟩ := Finset.mem_image.mp hh
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a,ha, h ▸ (by simp [Dart.edge] : d.fst ∈ d.edge)⟩)]
      calc
        _ ≤ ∑ v ∈ U, #(Finset.univ.filter fun d : G.Dart => d.fst = v) := by
          apply Finset.sum_le_sum
          intro v hv
          exact Finset.card_le_card (by intro d hd; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩)
        _ = _ := Finset.sum_const_nat (fun v _ => (G.dart_fst_fiber_card_eq_degree v).trans (reg v))
    rw [hd, ← Nat.mul_assoc, Nat.mul_comm (#U) 2, Nat.mul_assoc] at hc
    omega
  obtain ⟨f,fi,fr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp Hall
  have card : Fintype.card G.edgeSet = Fintype.card V * k := by
    have h := G.sum_degrees_eq_twice_card_edges
    simp only [reg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [edgeFinset, Set.toFinset_card] at h
    have hh : Fintype.card V * (2*k) = 2 * Fintype.card G.edgeSet := h
    rw [← Nat.mul_assoc, Nat.mul_comm (Fintype.card V) 2, Nat.mul_assoc] at hh
    omega
  have eqc : Fintype.card G.edgeSet = Fintype.card (V × Fin k) := by simpa using card
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨fi,eqc⟩),fr⟩

private theorem relationHall {V : Type} [Fintype V] (R : V → V → Prop) [DecidableRel R]
    (n : ℕ) (hn : 0 < n)
    (out : ∀ x, #(Finset.univ.filter fun y => R x y) = n)
    (inc : ∀ y, #(Finset.univ.filter fun x => R x y) = n) :
    ∃ e : Equiv.Perm V, ∀ x, R x (e x) := by
  classical
  suffices Hall : ∀ S : Finset V, #S ≤ #(Finset.univ.filter fun y => ∃ x ∈ S, R x y) by
    obtain ⟨f,fi,fr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp Hall
    exact ⟨Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩,fr⟩
  intro S
  let U := Finset.univ.filter fun y => ∃ x ∈ S, R x y
  let P := (S ×ˢ (Finset.univ : Finset V)).filter fun p => R p.1 p.2
  have F (x : V) (hx : x ∈ S) :
      P.filter (fun p => p.1 = x) = (Finset.univ.filter fun y => R x y).image (Prod.mk x) := by
    ext ⟨a,b⟩
    simp only [P,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true,
      Finset.mem_image,Prod.mk.injEq,true_and]
    aesop
  have C : #P = #S*n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S) (s := P) (by
      intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    apply Finset.sum_const_nat
    intro x hx
    rw [F x hx,Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),out]
  have H : #P ≤ #U*n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := U) (s := P) (by
      intro p hp
      obtain ⟨hp,hr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.1,(Finset.mem_product.mp hp).1,hr⟩)]
    calc
      _ ≤ ∑ y ∈ U, n := by
        apply Finset.sum_le_sum
        intro y hy
        rw [← inc y]
        apply Finset.card_le_card_of_injOn Prod.fst
        · intro p hp
          obtain ⟨hp,hy⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy ▸ (Finset.mem_filter.mp hp).2⟩
        · intro a ha b hb h
          exact Prod.ext h ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      _ = _ := Finset.sum_const_nat (fun _ _ => rfl)
  exact Nat.le_of_mul_le_mul_right (C ▸ H) hn

private theorem permutations {V : Type} [Fintype V] (n : ℕ) (R : V → V → Prop) [DecidableRel R]
    (out : ∀ x, #(Finset.univ.filter fun y => R x y) = n)
    (inc : ∀ y, #(Finset.univ.filter fun x => R x y) = n) :
    ∃ f : Fin n → Equiv.Perm V, (∀ i x, R x (f i x)) ∧
      ∀ x y, R x y ↔ ∃! i, f i x = y := by
  classical
  induction n generalizing R with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, fun x y => ?_⟩
    have hx := Finset.card_eq_zero.mp (out x)
    constructor
    · intro h
      have H : y ∈ (Finset.univ.filter fun y => R x y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      simpa [hx] using H
    · rintro ⟨i,_,_⟩; exact i.elim0
  | succ n ih =>
    obtain ⟨e,he⟩ := relationHall R (n+1) (by omega) out inc
    let S : V → V → Prop := fun x y => R x y ∧ e x ≠ y
    have so (x : V) : #(Finset.univ.filter fun y => S x y) = n := by
      have C : (Finset.univ.filter fun y => S x y) = (Finset.univ.filter fun y => R x y).erase (e x) := by
        ext y; simp [S,ne_comm,and_comm]
      rw [C,Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he x⟩),out]; omega
    have si (y : V) : #(Finset.univ.filter fun x => S x y) = n := by
      have N (x : V) : e x ≠ y ↔ x ≠ e.symm y := not_congr e.apply_eq_iff_eq_symm_apply
      have C : (Finset.univ.filter fun x => S x y) = (Finset.univ.filter fun x => R x y).erase (e.symm y) := by
        ext x
        simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,S,N]
        tauto
      rw [C,Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using he (e.symm y)⟩),inc]; omega
    obtain ⟨f,mem,F⟩ := ih S so si
    let g : Fin (n+1) → Equiv.Perm V := Fin.cases e f
    have fst (x : V) : g 0 x = e x := rfl
    have nxt (i : Fin n) (x : V) : g i.succ x = f i x := by simp [g]
    have all (i : Fin (n+1)) (x : V) : R x (g i x) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [fst] using he x
      · simpa only [nxt] using (mem j x).1
    refine ⟨g,all,fun x y => ⟨?_,?_⟩⟩
    · intro hr
      by_cases eq : e x = y
      · refine ⟨0, (fst x).trans eq, fun j => Fin.cases (fun _ => rfl) (fun i h => ?_) j⟩
        exact ((mem i x).2 (eq.trans ((nxt i x).symm.trans h).symm)).elim
      · obtain ⟨i,hi,uniq⟩ := (F x y).mp ⟨hr,eq⟩
        refine ⟨i.succ, (nxt i x).trans hi, fun j => Fin.cases (fun h => ?_) (fun l h => ?_) j⟩
        · exact (eq ((fst x).symm.trans h)).elim
        · exact congrArg Fin.succ (uniq l ((nxt l x).symm.trans h))
    · rintro ⟨i,hi,_⟩
      exact hi ▸ all i x

private theorem edge_perms {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (reg : ∀ v, G.degree v = 2*k) :
    ∃ p : Fin k → Equiv.Perm V, ∃ E : V × Fin k ≃ G.edgeSet,
      ∀ x i, (E (x,i)).val = s(x,p i x) := by
  classical
  obtain ⟨o,ho⟩ := orientation G reg
  let R : V → V → Prop := fun x y => ∃ h : G.Adj x y, (o ⟨s(x,y),h⟩).1 = x
  have rr {x y : V} (h : G.Adj x y) : R x y ↔ (o ⟨s(x,y),h⟩).1 = x := by
    constructor
    · rintro ⟨h',H⟩; exact H
    · exact fun H => ⟨h,H⟩
  have opp (x y : V) (h : G.Adj x y) : R y x ↔ ¬R x y := by
    rw [rr h,rr h.symm]
    have e : (⟨s(y,x),h.symm⟩ : G.edgeSet) = ⟨s(x,y),h⟩ := Subtype.ext Sym2.eq_swap
    rw [e]
    have q := Sym2.mem_iff.mp (ho ⟨s(x,y),h⟩)
    have n := h.ne
    aesop
  have out (x : V) : #(Finset.univ.filter fun y => R x y) = k := by
    let j : {y // R x y} → Fin k := fun y =>
      (o ⟨s(x,y.val),y.prop.choose⟩).2
    have j1 (y : {y // R x y}) : (o ⟨s(x,y.val),y.prop.choose⟩).1 = x := y.prop.choose_spec
    have ji : Injective j := by
      intro a b hab
      have eq := o.injective (Prod.ext ((j1 a).trans (j1 b).symm) hab)
      have e := Sym2.eq_iff.mp (congrArg Subtype.val eq)
      apply Subtype.ext
      rcases e with e|e
      · exact e.2
      · exact (a.prop.choose.ne e.2.symm).elim
    have js : Surjective j := by
      intro i
      let e := o.symm (x,i)
      have O : o e = (x,i) := o.apply_symm_apply _
      have M : x ∈ e.val := by simpa [O] using ho e
      obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp M
      have A : G.Adj x y := by change s(x,y) ∈ G.edgeSet; rw [← ey]; exact e.prop
      have ee : (⟨s(x,y),A⟩ : G.edgeSet) = e := Subtype.ext ey.symm
      have F : R x y := ⟨A, by rw [ee,O]⟩
      refine ⟨⟨y,F⟩,?_⟩
      change (o ⟨s(x,y),F.choose⟩).2 = i
      rw [show (⟨s(x,y),F.choose⟩ : G.edgeSet) = e from Subtype.ext ey.symm,O]
    simpa only [Fintype.card_subtype,Fintype.card_fin] using
      (Fintype.card_congr (Equiv.ofBijective j ⟨ji,js⟩))
  have inc (y : V) : #(Finset.univ.filter fun x => R x y) = k := by
    have P := Finset.card_filter_add_card_filter_not (s := G.neighborFinset y) (p := R y)
    have A : (G.neighborFinset y).filter (R y) = Finset.univ.filter (R y) := by
      ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_neighborFinset]
      exact ⟨And.right, fun h => ⟨h.choose,h⟩⟩
    have B : (G.neighborFinset y).filter (fun x => ¬ R y x) = Finset.univ.filter (fun x => R x y) := by
      ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_neighborFinset]
      exact ⟨fun ⟨h,H⟩ => (opp y x h).mpr H, fun h => ⟨h.choose.symm,(opp y x h.choose.symm).mp h⟩⟩
    rw [A,B,out,card_neighborFinset_eq_degree,reg] at P
    omega
  obtain ⟨p,pm,pu⟩ := permutations k R out inc
  let E : V × Fin k → G.edgeSet := fun x => ⟨s(x.1,p x.2 x.1),(pm x.2 x.1).choose⟩
  have Ef (x : V × Fin k) : (o (E x)).1 = x.1 := (pm x.2 x.1).choose_spec
  have Ei : Injective E := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    have eq : x = y := (Ef (x,i)).symm.trans ((congrArg (fun e => (o e).1) h).trans (Ef (y,j)))
    subst y
    have hxy : p i x = p j x := by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with K|K
      · exact K.2
      · exact ((pm i x).choose.ne K.2.symm).elim
    obtain ⟨l,_,H⟩ := (pu x (p j x)).mp (pm j x)
    exact Prod.ext rfl ((H i hxy).trans (H j rfl).symm)
  have Es : Surjective E := by
    intro e
    let x := (o e).1
    obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp (ho e)
    have A : G.Adj x y := by change s(x,y) ∈ G.edgeSet; rw [← hy]; exact e.prop
    have Rxy : R x y := ⟨A, by rw [show (⟨s(x,y),A⟩ : G.edgeSet) = e from Subtype.ext hy.symm]⟩
    obtain ⟨i,hi,_⟩ := (pu x y).mp Rxy
    refine ⟨(x,i),Subtype.ext ?_⟩
    change s(x,p i x) = e.val
    rw [hi,hy]
  exact ⟨p,Equiv.ofBijective E ⟨Ei,Es⟩,fun _ _ => rfl⟩

private def transport {V W : Type} {T : SimpleGraph W}
    (step : ∀ {u v}, T.Adj u v → Equiv.Perm V) {u v} : T.Walk u v → Equiv.Perm V
  | .nil => Equiv.refl _
  | .cons h p => (step h).trans (transport step p)

private theorem transport_concat {V W : Type} {T : SimpleGraph W}
    (step : ∀ {u v}, T.Adj u v → Equiv.Perm V) {u v w}
    (p : T.Walk u v) (h : T.Adj v w) (x : V) :
    transport step (p.concat h) x = step h (transport step p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons h' p ih => exact ih h (step h' x)

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_404643.main := by
  intro V W _ _ G _ T k tree nk reg girth
  classical
  obtain ⟨perm,E,hE⟩ := edge_perms G reg
  let label : T.edgeSet ≃ Fin k := Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard _).trans nk)
  let root : W := tree.connected.nonempty.some
  let path (u v : W) : T.Walk u v := (tree.connected u v).exists_walk_length_eq_dist.choose
  have len (u v : W) : (path u v).length = T.dist u v := (tree.connected u v).exists_walk_length_eq_dist.choose_spec
  have pp (u v : W) : (path u v).IsPath := (path u v).isPath_of_length_eq_dist (len u v)
  let step {u v : W} (h : T.Adj u v) : Equiv.Perm V :=
    if T.dist root u < T.dist root v then perm (label ⟨s(u,v),h⟩) else (perm (label ⟨s(u,v),h⟩)).symm
  let F (u : W) : Equiv.Perm V := transport (@step) (path root u)
  have Eq {u v : W} (h : T.Adj u v) (lt : T.dist root u < T.dist root v) (a : V) :
      F v a = perm (label ⟨s(u,v),h⟩) (F u a) := by
    have H : u ∈ (path root v).support := by
      by_contra H
      have J := tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (pp root u) (pp root v) h H
      have L := tree.isAcyclic.path_concat (pp root v) (pp root u) h.symm J
      have Q := congrArg Walk.length L
      rw [Walk.length_concat,len,len] at Q
      omega
    have Z := tree.isAcyclic.path_concat (pp root u) (pp root v) h H
    show transport (@step) (path root v) a = _
    rw [Z,transport_concat]
    simp [step,lt,F]
  let f (a : V) (u : W) : V := F u a
  have edges (a : V) (e : T.edgeSet) :
      ∃ x, (E (x,label e)).val = e.val.map (f a) := by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.inductionOn with
    | _ u v =>
      have A := tree.dist_ne_of_adj root (show T.Adj u v from he)
      rcases lt_or_gt_of_ne A with H|H
      · refine ⟨F u a,?_⟩
        rw [hE,← Eq he H a]
        rfl
      · have er : (⟨s(v,u),he.symm⟩ : T.edgeSet) = ⟨s(u,v),he⟩ := Subtype.ext Sym2.eq_swap
        refine ⟨F v a,?_⟩
        rw [hE,← er,← Eq (he.symm) H a]
        rfl
  have hadj (a : V) (u v : W) (h : T.Adj u v) : G.Adj (f a u) (f a v) := by
    obtain ⟨x,hx⟩ := edges a ⟨s(u,v),h⟩
    change s(f a u,f a v) ∈ G.edgeSet
    rw [← show (E (x,label ⟨s(u,v),h⟩)).val = s(f a u,f a v) from hx]
    exact (E _).prop
  have coverInj : Injective (fun p : V × T.edgeSet => p.2.val.map (f p.1)) := by
    rintro ⟨a,e⟩ ⟨b,e'⟩ h
    obtain ⟨x,hx⟩ := edges a e
    obtain ⟨y,hy⟩ := edges b e'
    have same : (x,label e) = (y,label e') := E.injective (Subtype.ext (hx.trans (h.trans hy.symm)))
    have sameE := label.injective (congrArg Prod.snd same)
    subst e'
    refine Prod.ext (α := V) (β := T.edgeSet) ?_ (show e = e from rfl)
    obtain ⟨e,he⟩ := e
    induction e using Sym2.inductionOn with
    | _ u v =>
      have H := tree.dist_ne_of_adj root (show T.Adj u v from he)
      rcases lt_or_gt_of_ne H with H|H
      · have P (z : V) : (E (F u z,label ⟨s(u,v),he⟩)).val = (s(u,v) : Sym2 W).map (f z) := by
          rw [hE,← Eq he H z]; rfl
        exact (F u).injective (congrArg Prod.fst (E.injective (Subtype.ext ((P a).trans (h.trans (P b).symm)))))
      · have er : (⟨s(v,u),he.symm⟩ : T.edgeSet) = ⟨s(u,v),he⟩ := Subtype.ext Sym2.eq_swap
        have P (z : V) : (E (F v z,label ⟨s(u,v),he⟩)).val = (s(u,v) : Sym2 W).map (f z) := by
          rw [hE,← er,← Eq (he.symm) H z]
          exact Sym2.eq_swap
        exact (F v).injective (congrArg Prod.fst (E.injective (Subtype.ext ((P a).trans (h.trans (P b).symm)))))
  have coverSurj (e : G.edgeSet) : ∃ p : V × T.edgeSet, p.2.val.map (f p.1) = e.val := by
    let x := (E.symm e).1
    let d := label.symm (E.symm e).2
    have He : E (x,label d) = e := by simp [x,d]
    obtain ⟨d,hd⟩ := d
    induction d using Sym2.inductionOn with
    | _ u v =>
      have H := tree.dist_ne_of_adj root (show T.Adj u v from hd)
      rcases lt_or_gt_of_ne H with H|H
      · let a := (F u).symm x
        refine ⟨(a,⟨s(u,v),hd⟩),?_⟩
        rw [← He,hE]
        change s(F u a,F v a) = _
        rw [Eq hd H a,show F u a = x from (F u).apply_symm_apply x]
      · let a := (F v).symm x
        have er : (⟨s(v,u),hd.symm⟩ : T.edgeSet) = ⟨s(u,v),hd⟩ := Subtype.ext Sym2.eq_swap
        refine ⟨(a,⟨s(u,v),hd⟩),?_⟩
        rw [← He,hE]
        change s(F u a,F v a) = _
        have L : label ⟨s(v,u),hd.symm⟩ = label ⟨s(u,v),hd⟩ := congrArg label er
        rw [Eq hd.symm H a,show F v a = x from (F v).apply_symm_apply x,L]
        exact Sym2.eq_swap
  refine ⟨f,fun a => ⟨?_,hadj a⟩,?_⟩
  · intro u v H
    by_contra ne
    let hom : T →g G := ⟨f a,fun h => hadj a _ _ h⟩
    let p := path u v
    let q := (p.map hom).copy rfl H.symm
    have lenq : q.length = T.dist u v := by simp [q,p,len]
    have nt : q ≠ Walk.nil := by
      intro K
      have L : p.length = 0 := by simpa [q] using congrArg Walk.length K
      exact ne (p.eq_of_length_eq_zero L)
    have inj : Set.InjOn (Sym2.map (f a)) {e : Sym2 W | e ∈ p.edges} := by
      intro x hx y hy h
      have C := @coverInj (a,⟨x,p.edges_subset_edgeSet hx⟩) (a,⟨y,p.edges_subset_edgeSet hy⟩) h
      exact congrArg (fun p : V × T.edgeSet => p.2.val) C
    have tq : q.IsTrail := by
      rw [Walk.isTrail_def,Walk.edges_copy,Walk.edges_map]
      exact List.Nodup.map_on (fun _ hx _ hy h => inj hx hy h) (pp u v).isTrail.edges_nodup
    have cg : q.IsCircuit := ⟨tq,nt⟩
    exact (not_lt_of_ge cg.egirth_le_length) (by rw [lenq]; exact girth u v)
  · intro e he
    obtain ⟨p,hp⟩ := coverSurj ⟨e,he⟩
    exact ⟨p,hp,fun q hq => coverInj (hq.trans hp.symm)⟩
