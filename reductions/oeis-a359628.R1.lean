import OMAStatements.S_oeis_a359628

/-! Exact enumeration of Harrary’s and Howroyd’s star and triangle examples.
The forest recurrence is Pitman’s coalescent enumeration of rooted labelled forests.
See Jim Pitman, Coalescent Random Forests, JCTA 85 (1999), 165–193,
and Nachum Dershowitz and Shmuel Zaks, The Cycle Lemma and Some Applications,
European Journal of Combinatorics 11 (1990), 35–40. -/


namespace Harrary
open OMA.S_oeis_a359628

private theorem arc {n} (f : Fin n → Fin n) (x : Fin n) :
    (funGraph f).Reachable x (f x) := by
  by_cases e : x = f x
  · rw [←e]
  · exact (SimpleGraph.Adj.reachable (by
      exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨e,Or.inl rfl⟩ : (funGraph f).Adj x (f x)))

private theorem send {n m} (f : Fin n → Fin n) (g : Fin m → Fin m) (q : Fin n → Fin m)
    (h : ∀ x, (funGraph g).Reachable (q x) (q (f x))) {x y}
    (p : (funGraph f).Reachable x y) : (funGraph g).Reachable (q x) (q y) := by
  obtain ⟨w⟩ := p
  induction w with
  | nil => rfl
  | @cons u v z edge w ih =>
    obtain ⟨_,edge|edge⟩ := (SimpleGraph.fromRel_adj _ _ _).1 edge
    · exact (edge ▸ h u).trans ih
    · exact (edge ▸ h v).symm.trans ih

private def collapse {n} (w : Fin n) : Fin (n+1) → Fin n := Fin.cases w id
private def short {n} (w : Fin n) (f : Fin (n+1) → Fin (n+1)) (i : Fin n) := collapse w (f i.succ)

@[simp] theorem collapse_zero {n} (w : Fin n) : collapse w 0 = w := rfl
@[simp] theorem collapse_succ {n} (w i : Fin n) : collapse w i.succ = i := rfl

/-- Contract 0→w, redirecting every incoming arc to w. Reciprocal arrows may create a loop. -/
theorem contract_connected {n} (w : Fin n) (f : Fin (n+1) → Fin (n+1))
    (hw : f 0 = w.succ) : (funGraph f).Connected ↔ (funGraph (short w f)).Connected := by
  have retract (z : Fin (n+1)) : (funGraph f).Reachable z (collapse w z).succ := by
    induction z using Fin.cases with
    | zero => simpa [hw] using arc f 0
    | succ i => rfl
  constructor
  · intro h
    have : Nonempty (Fin n) := ⟨w⟩
    apply SimpleGraph.Connected.mk
    intro i j
    apply send f _ (collapse w) _ (h i.succ j.succ)
    intro z
    induction z using Fin.cases with
    | zero => simp [hw]
    | succ i => exact arc _ i
  · intro h
    apply SimpleGraph.Connected.mk
    intro i j
    apply (retract i).trans
    apply SimpleGraph.Reachable.trans _ (retract j).symm
    apply send _ f Fin.succ _ (h (collapse w i) (collapse w j))
    intro x
    exact (arc f x.succ).trans (retract (f x.succ))

private def rename {n : ℕ} (e : Equiv.Perm (Fin n)) (f : Fin n → Fin n) (i : Fin n) :=
  e (f (e.symm i))

theorem rename_connected {n : ℕ} (e : Equiv.Perm (Fin n)) (f : Fin n → Fin n)
    (h : (funGraph f).Connected) : (funGraph (rename e f)).Connected := by
  have : Nonempty (Fin n) := h.nonempty
  apply SimpleGraph.Connected.mk
  intro i j
  have tr (x : Fin n) : (funGraph (rename e f)).Reachable (e x) (e (f x)) := by
    simpa [rename] using arc (rename e f) (e x)
  simpa using send f (rename e f) e tr (h (e.symm i) (e.symm j))

end Harrary

namespace Harrary
open OMA.S_oeis_a359628
variable {m : ℕ}
private abbrev Witness {n : ℕ} (out : Fin n → Finset (Fin n)) :=
  {f : Fin n → Fin n // (∀ v, f v ∈ out v) ∧ (funGraph f).Connected}
private abbrev Loopless (m : ℕ) := {f : Fin m → Fin m // (∀ v, f v ≠ v) ∧ (funGraph f).Connected}
theorem card_witness {n : ℕ} (out : Fin n → Finset (Fin n)) :
    countConn out = Nat.card (Witness out) := by
  classical
  unfold countConn
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype _).symm

private def star (u : Fin m) : Fin (m+1) → Finset (Fin (m+1)) :=
  Fin.cases ((Finset.univ.erase u).map (Fin.succEmb m))
   (fun v => (Finset.univ.erase v).map (Fin.succEmb m))

theorem star_zero {u : Fin m} {t : Fin (m+1)} : t ∈ star u 0 ↔ ∃ i : Fin m, i ≠ u ∧ i.succ = t := by
  induction t using Fin.cases <;> simp [star]
theorem star_succ {u v : Fin m} {t : Fin (m+1)} : t ∈ star u v.succ ↔ ∃ i : Fin m, i ≠ v ∧ i.succ = t := by
  induction t using Fin.cases <;> simp [star]

private def attach (w : Fin m) (f : Fin m → Fin m) : Fin (m+1) → Fin (m+1) :=
  Fin.cases w.succ (fun i => (f i).succ)

theorem attach_connected (w : Fin m) (f : Fin m → Fin m) :
    (funGraph (attach w f)).Connected ↔ (funGraph f).Connected := by
  exact contract_connected w _ rfl

private def starMap (u : Fin m) (t : {i : Fin m // i ≠ u} × Loopless m) : Witness (star u) :=
  ⟨attach t.1.val t.2.val, (by
     intro i
     induction i using Fin.cases with
     | zero => exact star_zero.mpr ⟨_,t.1.property,rfl⟩
     | succ i => exact star_succ.mpr ⟨_,t.2.property.1 i,rfl⟩),
    (attach_connected _ _).mpr t.2.property.2⟩

theorem star_count (u : Fin m) : countConn (star u) = (m-1)*Nat.card (Loopless m) := by
  classical
  have bij : Function.Bijective (starMap u) := by
    constructor
    · intro s t ht
      have e := congrArg Subtype.val ht
      apply Prod.ext
      · apply Subtype.ext
        exact Fin.succ_inj.mp (congrFun e 0)
      · apply Subtype.ext
        funext i
        exact Fin.succ_inj.mp (congrFun e i.succ)
    · intro t
      obtain ⟨w,hw,h0⟩ := star_zero.mp (t.property.1 0)
      choose f hf he using fun i : Fin m => star_succ.mp (t.property.1 i.succ)
      have same : attach w f = t.val := by
        funext i
        induction i using Fin.cases with
        | zero => exact h0
        | succ i => exact he i
      have cc := (attach_connected w f).mp (same ▸ t.property.2)
      exact ⟨(⟨w,hw⟩,⟨f,hf,cc⟩),Subtype.ext same⟩
  rw [card_witness,←Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_prod]
  congr 1
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
end Harrary

namespace Harrary
open OMA.S_oeis_a359628
variable {m : ℕ}

private def triangle (u x : Fin m) : Fin (m+1) → Finset (Fin (m+1)) :=
  Fin.cases ((Finset.univ.erase u).map (Fin.succEmb m))
   (fun v => if v=u then insert 0 (((Finset.univ.erase u).erase x).map (Fin.succEmb m))
       else (Finset.univ.erase v).map (Fin.succEmb m))

private theorem tri_zero {u x : Fin m} {t : Fin (m+1)} :
    t ∈ triangle u x 0 ↔ ∃ i : Fin m, i ≠ u ∧ i.succ = t := star_zero
private theorem tri_row {u v x : Fin m} {t : Fin (m+1)} :
    t ∈ triangle u x v.succ ↔ (v=u ∧ t=0) ∨ ∃ i : Fin m, i≠v ∧ (v=u → i≠x) ∧ i.succ=t := by
  by_cases h : v=u <;> induction t using Fin.cases <;> simp_all [triangle,and_comm]

private def inflate (u w : Fin m) (f : Fin m → Fin m) : Fin (m+1) → Fin (m+1) :=
  Fin.cases w.succ fun i => if i=u then 0 else (f i).succ

private theorem short_inflate (u w : Fin m) (f : Fin m → Fin m) (h : f u=w) :
    short w (inflate u w f)=f := by
  funext i
  by_cases eq : i=u <;> simp_all [short,inflate]

private def switch (x w : Fin m) (f : Loopless m) : Loopless m :=
  ⟨rename (Equiv.swap x w) f.val,(by
      intro i h
      exact f.property.1 ((Equiv.swap x w).symm i) (by
        have e := congrArg (Equiv.swap x w).symm h
        simpa [rename] using e)),
    rename_connected _ _ f.property.2⟩

private theorem sw2 (x w : Fin m) (f : Loopless m) : switch x w (switch x w f) = f := by
  apply Subtype.ext
  funext i
  simp [switch,rename]

private theorem swa {u x w : Fin m} (ux : u≠x) (uw : u≠w) (f : Loopless m) :
    (switch x w f).val u = Equiv.swap x w (f.val u) := by
  simp [switch,rename,Equiv.swap_apply_of_ne_of_ne ux uw]

private abbrev Choices (u : Fin m) := {i : Fin m // i≠u} × Loopless m

private def triMap (u x : Fin m) (ux : u≠x) (t : Choices u) : Witness (triangle u x) := by
  let w := t.1.val
  let f := t.2
  have wu : w≠u := t.1.property
  by_cases marked : f.val u = x
  · let g := switch x w f
    have gu : g.val u=w := by simp [g,swa ux wu.symm,marked]
    refine ⟨inflate u w g.val,?_,?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact tri_zero.mpr ⟨w,wu,rfl⟩
      | succ i =>
        apply tri_row.mpr
        by_cases hi : i=u
        · exact Or.inl ⟨hi,by simp [inflate,hi]⟩
        · exact Or.inr ⟨_,g.property.1 i,fun h => False.elim (hi h),by simp [inflate,hi]⟩
    · apply (contract_connected w _ rfl).mpr
      rw [short_inflate u w _ gu]
      exact g.property.2
  · refine ⟨attach w f.val,?_,(attach_connected _ _).mpr f.property.2⟩
    intro i
    induction i using Fin.cases with
    | zero => exact tri_zero.mpr ⟨w,wu,rfl⟩
    | succ i => exact tri_row.mpr (Or.inr ⟨_,f.property.1 i,by rintro rfl; exact marked,rfl⟩)

private theorem triMap_val {u x : Fin m} (ux : u≠x) (t : Choices u) :
  (triMap u x ux t).val = if t.2.val u=x then inflate u t.1.val (switch x t.1.val t.2).val
   else attach t.1.val t.2.val := by
  by_cases h : t.2.val u=x <;> simp [triMap,h]

private theorem tri_at_zero {u x : Fin m} (ux : u≠x) (t : Choices u) :
    (triMap u x ux t).val 0=t.1.val.succ := by
  rw [triMap_val]
  split <;> rfl

private def decode (u x w : Fin m) (o : Fin (m+1) → Fin (m+1)) :=
  if o u.succ = 0 then rename (Equiv.swap x w) (short w o) else short w o

private theorem tri_decode {u x : Fin m} (ux : u≠x) (t : Choices u) :
    decode u x t.1.val (triMap u x ux t).val = t.2.val := by
  let w := t.1.val
  have wu : w≠u := t.1.property
  rw [triMap_val]
  by_cases h : t.2.val u=x
  · rw [if_pos h]
    have here : (switch x w t.2).val u=w := by simp [swa ux wu.symm,h]
    change decode u x w (inflate u w (switch x w t.2).val) = _
    rw [decode,if_pos (by simp [inflate]),short_inflate _ _ _ here]
    exact congrArg Subtype.val (sw2 x w t.2)
  · rw [if_neg h, decode,if_neg (by simp [attach])]
    rfl

theorem triangle_count (u x : Fin m) (ux : u≠x) :
    countConn (triangle u x) = (m-1)*Nat.card (Loopless m) := by
  classical
  have bij : Function.Bijective (triMap u x ux) := by
    constructor
    · rintro ⟨w,s⟩ ⟨z,t⟩ h
      have raw := congrArg Subtype.val h
      have e : w.val=z.val := Fin.succ_inj.mp ((tri_at_zero ux (w,s)).symm.trans
        ((congrFun raw 0).trans (tri_at_zero ux (z,t))))
      obtain rfl := Subtype.ext e
      have almost := congrArg (decode u x w.val) raw
      exact Prod.ext rfl (Subtype.ext ((tri_decode ux (w,s)).symm.trans (almost.trans (tri_decode ux (w,t)))))
    · intro t
      obtain ⟨w,wu,h0⟩ := tri_zero.mp (t.property.1 0)
      let base := short w t.val
      have fixed (i : Fin m) : base i ≠ i := by
        rcases tri_row.mp (t.property.1 i.succ) with ⟨rfl,zero⟩|⟨j,hj,_,he⟩
        · simpa [base,short,zero] using wu
        · simpa [base,short,←he] using hj
      let g : Loopless m := ⟨base,fixed,(contract_connected w _ h0.symm).mp t.property.2⟩
      by_cases special : t.val u.succ = 0
      · let f := switch x w g
        have gu : g.val u=w := by simp [g,base,short,special]
        have orig : f.val u=x := by simp [f,swa ux wu.symm,gu]
        refine ⟨(⟨w,wu⟩,f),Subtype.ext ?_⟩
        rw [triMap_val,if_pos orig]
        change inflate u w (switch x w (switch x w g)).val = _
        rw [sw2]
        funext i
        induction i using Fin.cases with
        | zero => exact h0
        | succ i =>
          by_cases eq : i=u
          · simpa [inflate,eq] using special.symm
          · rcases tri_row.mp (t.property.1 i.succ) with ⟨e,_⟩|⟨j,_,_,he⟩
            · exact (eq e).elim
            · simp [inflate,g,base,short,eq,←he]
      · have normal (i : Fin m) : ∃ j : Fin m, j≠i ∧ (i=u → j≠x) ∧ j.succ=t.val i.succ := by
          rcases tri_row.mp (t.property.1 i.succ) with ⟨rfl,e⟩|other
          · exact (special e).elim
          · exact other
        obtain ⟨j,_,hj,he⟩ := normal u
        have orig : g.val u≠x := by simpa [g,base,short,←he] using hj rfl
        refine ⟨(⟨w,wu⟩,g),Subtype.ext ?_⟩
        rw [triMap_val,if_neg orig]
        funext i
        induction i using Fin.cases with
        | zero => exact h0
        | succ i =>
          obtain ⟨k,_,_,hk⟩ := normal i
          simp [attach,g,base,short,←hk]
  rw [card_witness,← Nat.card_congr (Equiv.ofBijective _ bij)]
  change Nat.card ({i : Fin m // i≠u} × Loopless m) = _
  rw [Nat.card_prod]
  congr 1
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]

end Harrary

namespace Harrary
open Finset OMA.S_oeis_a359628

theorem star_regular {m} (u : Fin m) (i : Fin (m+1)) :
    i ∉ star u i ∧ (star u i).card = m-1 := by
  induction i using Fin.cases <;> simp [star]

theorem triangle_regular {m} (u x : Fin m) (hx : u≠x) (i : Fin (m+1)) :
    i ∉ triangle u x i ∧ (triangle u x i).card = m-1 := by
  induction i using Fin.cases with
  | zero => simp [triangle]
  | succ v =>
    by_cases h : v=u
    · subst v
      have hm : 1 < m := by
        by_contra! h
        exact hx (Fin.ext (by omega))
      simp [triangle, Finset.card_erase_of_mem, hx.symm, hx]
      omega
    · simp [triangle,h]

theorem lower {m} (u : Fin m) :
    (m-1)*Nat.card (Loopless m) ≤ T (m+1) (m-1) := by
  classical
  rw [←star_count u]
  unfold T
  exact Finset.le_sup (f := countConn) (Finset.mem_filter.mpr ⟨mem_univ _,star_regular u⟩)

end Harrary

namespace Harrary.Forest
variable {V : Type*} [DecidableEq V]
private def Rooted (f : V → V) := ∀ v, ∃ k : ℕ, f (f^[k] v)=f^[k] v
private noncomputable def depth {f : V → V} (h : Rooted f) (v : V) := Nat.find (h v)
private noncomputable def root {f : V → V} (h : Rooted f) (v : V) := f^[depth h v] v
theorem stable {f : V → V} (h : Rooted f) (v : V) : f (root h v)=root h v := Nat.find_spec (h v)
theorem depth_fixed {f : V → V} (h : Rooted f) (v : V) (hv : f v=v) : depth h v=0 := by
  exact Nat.le_zero.mp (Nat.find_min' (h v) (show f (f^[0] v)=f^[0] v from hv))
theorem depth_step {f : V → V} (h : Rooted f) (v : V) (hv : f v≠v) :
    depth h (f v)+1=depth h v := by
  have first : depth h v ≤ depth h (f v)+1 := by
    apply Nat.find_min'
    simpa [root,Function.iterate_succ_apply] using stable h (f v)
  cases he : depth h v with
  | zero => exact (hv (by simpa [root,he] using stable h v)).elim
  | succ b =>
    have upper : depth h (f v) ≤ b := by
      apply Nat.find_min'
      simpa [root,he,Function.iterate_succ_apply] using stable h v
    omega
theorem root_fixed {f : V → V} (h : Rooted f) (v : V) (hv : f v=v) : root h v=v := by
  simp [root, depth_fixed h v hv]
theorem root_step {f : V → V} (h : Rooted f) (v : V) : root h (f v)=root h v := by
  by_cases hv : f v=v
  · rw [hv]
  · unfold root; rw [←depth_step h v hv,Function.iterate_succ_apply]
theorem of_rank (f : V → V) (d : V → ℕ) (lower : ∀ x, f x≠x → d (f x)<d x) : Rooted f := by
  intro x
  induction x using (measure d).wf.induction with
  | h x ih =>
    by_cases hx : f x=x
    · exact ⟨0,hx⟩
    · obtain ⟨t, ht⟩ := ih (f x) (lower x hx)
      exact ⟨t+1,by simpa [Function.iterate_succ_apply] using ht⟩
theorem merge {f : V → V} (h : Rooted f) (x y : V)
    (hx : f x=x) (hy : root h y≠x) : Rooted (Function.update f x y) := by
  apply of_rank _ (fun z => if root h z=x then depth h z+depth h y+1 else depth h z)
  intro z hn
  by_cases eq : z=x
  · subst z
    simp [Function.update_self, hy,root_fixed h x hx]
  · simp [Function.update_of_ne eq] at hn ⊢
    rw [root_step,←depth_step h z hn]
    split <;> omega

theorem split {f : V → V} (h : Rooted f) (x : V) :
    Rooted (Function.update f x x) := by
  apply of_rank _ (depth h)
  intro z hz
  by_cases eq : z=x
  · simp [eq] at hz
  · simp [Function.update_of_ne eq] at hz ⊢
    have := depth_step h z hz
    omega
end Harrary.Forest


/-! Pitman's coalescent counting of rooted labeled forests, JCTA (1999). -/
namespace Harrary.Forest
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
private def roots (f : V → V) := Finset.univ.filter (fun x => f x=x)
@[simp] theorem mem_roots {f : V → V} {x : V} : x ∈ roots f ↔ f x=x := by simp [roots]
theorem roots_change (f : V → V) {x y : V} (hxy : y≠x) :
    roots (Function.update f x y)=(roots f).erase x := by
  ext z
  by_cases eq : z=x <;> simp [Function.update_of_ne,eq,hxy]
theorem roots_split (f : V → V) (x : V) :
    roots (Function.update f x x)=insert x (roots f) := by
  ext z
  by_cases eq : z=x <;> simp [Function.update_of_ne,eq]

omit [Fintype V] in
theorem outside_split {f : V → V} (h : Rooted f) (x : V) (hx : f x≠x) :
    root (split h x) (f x) ≠ x := by
  let g := Function.update f x x
  have step (z : V) : depth h (g z) ≤ depth h z := by
    by_cases eq : z=x
    · simp [g,eq]
    · by_cases fix : f z=z
      · simp [g,eq,fix]
      · simpa [g,eq] using (show depth h (f z) ≤ depth h z by have := depth_step h z fix; omega)
  have walk (k : ℕ) (z : V) : depth h (g^[k] z) ≤ depth h z := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih => exact (ih (g z)).trans (step z)
  intro eq
  have down := walk (depth (split h x) (f x)) (f x)
  change depth h (root (split h x) (f x)) ≤ _ at down
  rw [eq] at down
  have := depth_step h x hx
  omega

private abbrev Kind (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :=
  {f : V → V // Rooted f ∧ (roots f).card=k}
private abbrev Choice (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :=
  (f : Kind V (k+1)) × (y : V) × {x : V // x ∈ (roots f.val).erase (root f.property.1 y)}
private abbrev Cut (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :=
  (f : Kind V k) × {x : V // f.val x≠x}

private def joinChoice (k : ℕ) (c : Choice V k) : Cut V k := by
  rcases c with ⟨f,y,x,valid⟩
  have ne := (Finset.mem_erase.mp valid).1
  have rf := (Finset.mem_erase.mp valid).2
  have rootx : f.val x=x := mem_roots.mp rf
  have yx : y≠x := by rintro rfl; exact ne (root_fixed _ _ rootx).symm
  refine ⟨⟨Function.update f.val x y,merge f.property.1 x y rootx ne.symm,?_⟩,x,?_⟩
  · rw [roots_change _ yx,Finset.card_erase_of_mem rf,f.property.2]
    omega
  · simpa using yx

private def splitCut (k : ℕ) (c : Cut V k) : Choice V k := by
  rcases c with ⟨f,x,hx⟩
  let g := Function.update f.val x x
  let hg := split f.property.1 x
  have kg : (roots g).card = k+1 := by
    rw [roots_split,Finset.card_insert_of_notMem (by simpa using hx),f.property.2]
  refine ⟨⟨g,hg,kg⟩,f.val x,x,Finset.mem_erase.mpr ⟨(outside_split f.property.1 x hx).symm,?_⟩⟩
  simp [g]


private theorem ce {k : ℕ} {s t : Choice V k} (a : s.1.val=t.1.val)
    (b : s.2.1=t.2.1) (c : s.2.2.val=t.2.2.val) : s=t := by
  rcases s with ⟨⟨f,hf⟩,y,⟨x,hx⟩⟩
  rcases t with ⟨⟨g,hg⟩,z,⟨w,hw⟩⟩
  dsimp at a b c
  subst g; subst z; subst w; rfl

private theorem se {k : ℕ} {s t : Cut V k} (a : s.1.val=t.1.val)
    (b : s.2.val=t.2.val) : s=t := by
  rcases s with ⟨⟨f,hf⟩,x,hx⟩
  rcases t with ⟨⟨g,hg⟩,y,hy⟩
  dsimp at a b; subst g; subst y; rfl

private noncomputable def coalesce (k : ℕ) : Choice V k ≃ Cut V k where
  toFun := joinChoice k
  invFun := splitCut k
  left_inv := by
    rintro ⟨⟨f,hf,kf⟩,y,x,h⟩
    have rx : f x=x := mem_roots.mp (mem_erase.mp h).2
    apply ce
    · change Function.update (Function.update f x y) x x = f
      rw [Function.update_idem]
      conv_lhs => arg 3; rw [←rx]
      simp
    · exact Function.update_self _ _ _
    · rfl
  right_inv := by
    rintro ⟨⟨f,hf,kf⟩,x,h⟩
    apply se
    · change Function.update (Function.update f x x) x (f x) = f
      simp
    · rfl
end Harrary.Forest

namespace Harrary.Forest
open Finset
variable (V : Type*) [Fintype V] [DecidableEq V]
private noncomputable def F (k : ℕ) := Nat.card (Kind V k)

theorem recurrence (k : ℕ) :
    (Fintype.card V*k)*F V (k+1) = (Fintype.card V-k)*F V k := by
  classical
  have left (f : Kind V (k+1)) (y : V) :
      Nat.card {x : V // x∈(roots f.val).erase (root f.property.1 y)} = k := by
    rw [Nat.card_eq_finsetCard,card_erase_of_mem (mem_roots.mpr (stable _ _)),f.property.2]
    omega
  have right (f : Kind V k) : Nat.card {z : V // f.val z≠z} = Fintype.card V-k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    exact congrArg (fun w => Fintype.card V-w) ((Fintype.card_subtype _).trans f.property.2)
  have eq := Nat.card_congr (coalesce (V:=V) k)
  unfold Choice Cut at eq
  simp only [Nat.card_sigma,left,right,Finset.sum_const,Finset.card_univ,smul_eq_mul] at eq
  simpa [F,Nat.card_eq_fintype_card,mul_comm] using eq

theorem full : F V (Fintype.card V) = 1 := by
  classical
  have only (f : Kind V (Fintype.card V)) : f.val=id := by
    have e : roots f.val=univ := eq_univ_of_card _ f.property.2
    funext z
    exact mem_roots.mp (e ▸ mem_univ z)
  let idF : Kind V (Fintype.card V) :=
    ⟨id, (fun x => ⟨0,rfl⟩), by simp [roots]⟩
  have uniq : Unique (Kind V (Fintype.card V)) :=
    { default := idF, uniq := fun f => Subtype.ext (only f) }
  let := uniq
  exact Nat.card_unique
end Harrary.Forest

open Function
namespace Harrary.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]

private def cyclic (f : V → V) := (Finset.univ.filter fun v => f^[(Fintype.card V).factorial] v=v)
theorem mem_cyclic {f : V → V} {v : V} : v∈cyclic f ↔ v ∈ periodicPts f := by
  simpa [cyclic,IsPeriodicPt,IsFixedPt] using (mem_periodicPts_iff_isPeriodicPt_factorial_card (f:=f) (x:=v)).symm

private def sever (f : V → V) (v : V) := if v∈cyclic f then v else f v

private theorem enters (f : V → V) (x : V) : ∃ k : ℕ, f^[k] x∈cyclic f := by
  obtain ⟨a,b,e,ne⟩ : ∃ a b : ℕ, f^[a] x=f^[b] x ∧ a≠b := by
    simpa [Function.Injective] using not_injective_infinite_finite (fun i : ℕ => f^[i] x)
  wlog h : a<b generalizing a b
  · exact this b a e.symm ne.symm (by omega)
  refine ⟨a,mem_cyclic.mpr (mk_mem_periodicPts (n:=b-a) (by omega) ?_)⟩
  change f^[b-a] (f^[a] x) = _
  rw [←iterate_add_apply,Nat.sub_add_cancel h.le,e]

private theorem walk_sever {f : V → V} {k : ℕ} {v : V} (h : f^[k] v∈cyclic f) :
    ∃ t, (sever f)^[t] v∈cyclic f := by
  induction k generalizing v with
  | zero => exact ⟨0,h⟩
  | succ k ih =>
    by_cases hv : v∈cyclic f
    · exact ⟨0,hv⟩
    · obtain ⟨t,q⟩ := ih (v:=f v) h
      exact ⟨t+1,by simpa [Function.iterate_succ_apply,sever,hv] using q⟩

theorem sever_rooted (f : V → V) : Rooted (sever f) := by
  intro v
  obtain ⟨k,hk⟩ := enters f v
  obtain ⟨t,ht⟩ := walk_sever hk
  exact ⟨t,if_pos ht⟩

theorem roots_sever (f : V → V) : roots (sever f)=cyclic f := by
  ext x
  simp only [mem_roots,sever]
  by_cases hx : x∈cyclic f
  · simp [hx]
  · have hne : f x≠x := fun h => hx (mem_cyclic.mpr (mk_mem_periodicPts (n:=1) (by decide) h))
    simp [hx,hne]

end Harrary.Forest

open Function
namespace Harrary.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]

private def restore (g : V → V) (σ : Equiv.Perm (roots g)) (v : V) : V :=
  if hv : v∈roots g then (σ ⟨v,hv⟩).val else g v

theorem iter_root (g : V → V) (σ : Equiv.Perm (roots g)) (t : ℕ) (u : roots g) :
    (restore g σ)^[t] u.val = (σ^[t] u).val := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply,iterate_succ_apply]
    have s : restore g σ u.val = (σ u).val := dif_pos u.property
    rw [s,ih]

theorem cyclic_restore {g : V → V} (h : Rooted g) (σ : Equiv.Perm (roots g)) :
  cyclic (restore g σ)=roots g := by
  ext x
  constructor
  · intro hx
    by_contra hn
    have gx : g x≠x := fun q => hn (mem_roots.mpr q)
    have le (v : V) : depth h (restore g σ v) ≤ depth h v := by
      by_cases hv : v∈roots g
      · rw [restore,dif_pos hv,depth_fixed h _ (mem_roots.mp (σ ⟨v,hv⟩).property)]
        omega
      · rw [restore,dif_neg hv]
        have := depth_step h v (fun q => hv (mem_roots.mpr q))
        omega
    have step (t : ℕ) (v : V) : depth h ((restore g σ)^[t] v) ≤ depth h v := by
      induction t generalizing v with
      | zero => rfl
      | succ t ih => exact (ih (restore g σ v)).trans (le v)
    obtain ⟨t,ht,et⟩ := mem_cyclic.mp hx
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    change (restore g σ)^[s] (restore g σ x)=x at et
    have de := step s (restore g σ x)
    rw [et,restore,dif_neg hn] at de
    have := depth_step h x gx
    omega
  · intro hx
    let u : roots g := ⟨x,hx⟩
    obtain ⟨t,ht,eq⟩ := σ.injective.mem_periodicPts u
    apply mem_cyclic.mpr
    exact ⟨t,ht,(iter_root g σ t u).trans (congrArg Subtype.val eq)⟩

theorem sever_restore {g : V → V} (h : Rooted g) (σ : Equiv.Perm (roots g)) :
    sever (restore g σ)=g := by
  funext v
  rw [sever,cyclic_restore h]
  by_cases hv : v∈roots g
  · exact (if_pos hv).trans (mem_roots.mp hv).symm
  · rw [if_neg hv,restore,dif_neg hv]

private theorem in_core {f : V → V} {x : V} (hx : x∈roots (sever f)) :
    f x∈roots (sever f) := by
  rw [roots_sever,mem_cyclic] at hx ⊢
  exact (bijOn_periodicPts (f:=f)).mapsTo hx

private noncomputable def rotation (f : V → V) : Equiv.Perm (roots (sever f)) :=
  Equiv.ofBijective (fun v => ⟨f v.val, in_core v.property⟩) (by
    constructor
    · intro x y h
      apply Subtype.ext
      apply (bijOn_periodicPts (f:=f)).injOn _ _ (congrArg Subtype.val h)
      · exact mem_cyclic.mp (by simpa only [←roots_sever] using x.property)
      · exact mem_cyclic.mp (by simpa only [←roots_sever] using y.property)
    · intro y
      obtain ⟨x,hx,eq⟩ := (bijOn_periodicPts (f:=f)).surjOn (mem_cyclic.mp (by simpa only [←roots_sever] using y.property))
      exact ⟨⟨x,by rw [roots_sever]; exact mem_cyclic.mpr hx⟩,Subtype.ext eq⟩)

theorem restore_rotation (f : V → V) : restore (sever f) (rotation f)=f := by
  funext v
  rw [restore]
  split
  · rfl
  · rename_i hv
    rw [roots_sever] at hv
    exact if_neg hv

end Harrary.Forest

open Function
namespace Harrary.Forest
private def graph {V : Type*} (f : V → V) := SimpleGraph.fromRel (fun v w => f v=w)
private theorem link {V : Type*} (f : V → V) (v : V) : (graph f).Reachable v (f v) := by
  by_cases h : v=f v
  · rw [←h]
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨h,Or.inl rfl⟩)
private theorem along {V W : Type*} (f : V → V) (g : W → W) (q : V → W)
    (h : ∀ x, (graph g).Reachable (q x) (q (f x))) {x y}
    (p : (graph f).Reachable x y) : (graph g).Reachable (q x) (q y) := by
  obtain ⟨w⟩ := p
  induction w with
  | nil => rfl
  | @cons u v z edge w ih =>
    obtain ⟨_,e|e⟩ := (SimpleGraph.fromRel_adj _ _ _).1 edge
    · exact (e ▸ h u).trans ih
    · exact (e ▸ h v).symm.trans ih

variable {V : Type*} [Fintype V] [DecidableEq V]
private noncomputable def down {g : V → V} (hg : Rooted g) (v : V) : roots g := ⟨root hg v,mem_roots.mpr (stable hg v)⟩
@[simp] theorem down_fixed {g : V → V} (hg : Rooted g) (v : roots g) : down hg v.val=v :=
  Subtype.ext (root_fixed hg v.val (mem_roots.mp v.property))

theorem restore_connected {g : V → V} (hg : Rooted g) (σ : Equiv.Perm (roots g)) :
    (graph (restore g σ)).Connected ↔ (graph (σ : roots g → roots g)).Connected := by
  have up (v : roots g) : (graph (restore g σ)).Reachable v.val (σ v).val := by
    simpa [restore,v.property] using link (restore g σ) v.val
  have dn (v : V) : (graph (σ : roots g → roots g)).Reachable (down hg v) (down hg (restore g σ v)) := by
    by_cases h : v∈roots g
    · let r : roots g := ⟨v,h⟩
      have step : restore g σ v=(σ r).val := dif_pos h
      rw [step,down_fixed,show down hg v=r from down_fixed hg r]
      exact link _ r
    · have step : restore g σ v = g v := dif_neg h
      rw [step,show down hg (g v)=down hg v from Subtype.ext (root_step hg v)]
  have path (v : V) : (graph (restore g σ)).Reachable v (down hg v).val := by
    induction v using (measure (depth hg)).wf.induction with
    | h v ih =>
      by_cases eq : g v=v
      · change (graph _).Reachable v (root hg v)
        rw [root_fixed hg v eq]
      · have lt : depth hg (g v) < depth hg v := by have := depth_step hg v eq; omega
        have step : restore g σ v=g v := dif_neg (fun hv => eq (mem_roots.mp hv))
        have e := (link (restore g σ) v)
        rw [step] at e
        exact e.trans (by simpa only [show down hg (g v)=down hg v from Subtype.ext (root_step hg v)] using ih (g v) lt)
  constructor
  · intro hc
    have : Nonempty (roots g) := hc.nonempty.map (down hg)
    apply SimpleGraph.Connected.mk
    intro i j
    simpa using along _ _ (down hg) dn (hc i.val j.val)
  · intro hc
    have : Nonempty V := hc.nonempty.map Subtype.val
    apply SimpleGraph.Connected.mk
    intro i j
    exact (path i).trans ((along _ _ Subtype.val up (hc (down hg i) (down hg j))).trans (path j).symm)

theorem restore_free {g : V → V} (σ : Equiv.Perm (roots g)) :
  (∀ x, restore g σ x≠x) ↔ ∀ u, σ u≠u := by
  constructor
  · intro h u he
    exact h u.val ((dif_pos u.property).trans (congrArg Subtype.val he))
  · intro h x e
    by_cases hx : x∈roots g
    · exact h ⟨x,hx⟩ (Subtype.ext ((dif_pos hx).symm.trans e))
    · exact hx (mem_roots.mpr ((dif_neg hx).symm.trans e))

end Harrary.Forest

namespace Harrary.Forest
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
private def good {W : Type*} (f : W → W) := (∀ i, f i≠i) ∧ (graph f).Connected
private abbrev End (V : Type*) := {f : V → V // good f}
private abbrev Cycle (V : Type*) := {σ : Equiv.Perm V // good (σ : V → V)}
private abbrev TreeCycle (V : Type*) [Fintype V] [DecidableEq V] :=
  (g : {u : V → V // Rooted u}) × Cycle (roots g.val)
private def bind (s : TreeCycle V) : End V :=
  ⟨restore s.1.val s.2.val, (restore_free _).mpr s.2.property.1,
    (restore_connected s.1.property _).mpr s.2.property.2⟩

theorem bind_bij : Function.Bijective (bind (V:=V)) := by
  constructor
  · rintro ⟨⟨g,hg⟩,σ⟩ ⟨⟨j,hj⟩,τ⟩ he
    have e : restore g σ.val = restore j τ.val := congrArg Subtype.val he
    have gj : g=j := (sever_restore hg _).symm.trans ((congrArg sever e).trans (sever_restore hj _))
    subst j
    have se : σ=τ := by
      apply Subtype.ext
      apply Equiv.ext
      intro v
      apply Subtype.ext
      exact (dif_pos v.property).symm.trans ((congrFun e v.val).trans (dif_pos v.property))
    subst τ; rfl
  · rintro ⟨f,hf⟩
    let g := sever f
    let h := sever_rooted f
    let σ := rotation f
    have e : restore g σ=f := restore_rotation f
    refine ⟨⟨⟨g,h⟩,σ, (restore_free _).mp ?_,(restore_connected h _).mp ?_⟩,Subtype.ext e⟩
    · rw [e]; exact hf.1
    · rw [e]; exact hf.2

theorem sum_forests : Nat.card (End V) = ∑ g : {f : V → V // Rooted f}, Nat.card (Cycle (roots g.val)) := by
  classical
  rw [←Nat.card_congr (Equiv.ofBijective _ (bind_bij (V:=V)))]
  exact Nat.card_sigma

end Harrary.Forest

open OMA.S_oeis_a359628
namespace Harrary.Forest
private abbrev OrbitPerm (V : Type*) := {σ : Equiv.Perm V // (graph σ).Connected}

private theorem fixed_only {V : Type*} (σ : Equiv.Perm V) (h : (graph σ).Connected)
    (v : V) (hv : σ v=v) (x : V) : v=x := by
  obtain ⟨walk⟩ := h v x
  cases walk with
  | nil => rfl
  | cons e _ =>
    obtain ⟨ne,step|step⟩ := (SimpleGraph.fromRel_adj _ _ _).mp e
    · exact (ne (hv.symm.trans step)).elim
    · exact (ne (σ.injective (hv.trans step.symm))).elim

private def finSplice {n : ℕ} (w : Fin n) (f : Equiv.Perm (Fin n)) : Fin (n+1) → Fin (n+1) :=
  Fin.cases w.succ (fun i => if f i=w then 0 else (f i).succ)

private theorem splice_inj {n : ℕ} (w : Fin n) (f : Equiv.Perm (Fin n)) :
    Function.Injective (finSplice w f) := by
  intro x y
  induction x using Fin.cases <;> induction y using Fin.cases <;> simp [finSplice]
  all_goals split_ifs <;> (try simp_all) <;> grind [Equiv.injective]

private theorem collapse_good {n : ℕ} (w : Fin n) {x y : Fin (n+1)}
    (hx : x≠w.succ) (hy : y≠w.succ) (e : Harrary.collapse w x=Harrary.collapse w y) : x=y := by
  induction x using Fin.cases <;> induction y using Fin.cases <;> simp_all

private theorem short_inj {n : ℕ} (w : Fin n) (f : Equiv.Perm (Fin (n+1))) (hw : f 0=w.succ) :
    Function.Injective (Harrary.short w f) := by
  intro i j h
  apply Fin.succ_inj.mp
  apply f.injective
  apply collapse_good w _ _ h
  all_goals rw [←hw]; exact fun q => Fin.succ_ne_zero _ (f.injective q)

private theorem short_splice {n : ℕ} (w : Fin n) (f : Equiv.Perm (Fin n)) :
    Harrary.short w (finSplice w f)=f := by
  funext i
  by_cases h : f i=w <;> simp [Harrary.short,finSplice,h]

private noncomputable def insert0 {n : ℕ} (c : Fin n × OrbitPerm (Fin n)) : OrbitPerm (Fin (n+1)) := by
  let f := c.2.val
  let w := c.1
  let g := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (splice_inj w f))
  refine ⟨g,(Harrary.contract_connected w (finSplice w f) rfl).mpr ?_⟩
  rw [short_splice]
  exact c.2.property

private theorem insert0_bij {n : ℕ} (hn : 0<n) : Function.Bijective (@insert0 n) := by
  constructor
  · rintro ⟨w,f⟩ ⟨z,g⟩ e
    have raw : finSplice w f.val=finSplice z g.val :=
      congrArg (fun q : OrbitPerm (Fin (n+1)) => (q.val : Fin (n+1) → Fin (n+1))) e
    have wz := Fin.succ_inj.mp (show w.succ=z.succ from congrFun raw 0)
    subst z
    have fg := congrArg (Harrary.short w) raw
    rw [short_splice,short_splice] at fg
    exact Prod.ext rfl (Subtype.ext (Equiv.ext (congrFun fg)))
  · rintro ⟨f,cf⟩
    have ne : f 0≠0 := fun hf => Fin.succ_ne_zero (⟨0,hn⟩ : Fin n)
      (fixed_only f cf 0 hf (⟨0,hn⟩ : Fin n).succ).symm
    obtain ⟨w,hw⟩ := Fin.eq_succ_of_ne_zero ne
    let s := Harrary.short w f
    let g := Equiv.ofBijective s (Finite.injective_iff_bijective.mp (short_inj w f hw))
    have ass := (Harrary.contract_connected w f hw).mp cf
    refine ⟨(w,⟨g,ass⟩),Subtype.ext (Equiv.ext ?_)⟩
    intro i
    induction i using Fin.cases with
    | zero => exact hw.symm
    | succ i =>
      change (if s i=w then 0 else (s i).succ) = f i.succ
      have outside : f i.succ≠w.succ := fun e => Fin.succ_ne_zero _ (f.injective (e.trans hw.symm))
      generalize he : f i.succ=z at outside
      unfold s Harrary.short
      rw [he]
      induction z using Fin.cases with
      | zero => simp
      | succ j => simp_all

theorem orbit_fin (k : ℕ) : Nat.card (OrbitPerm (Fin (k+1)))=k.factorial := by
  induction k with
  | zero =>
    let e : OrbitPerm (Fin 1) := ⟨Equiv.refl _, ⟨fun x y => by have := Subsingleton.elim x y; subst y; rfl⟩⟩
    let : Unique (OrbitPerm (Fin 1)) := { default := e, uniq := fun x => Subtype.ext (Subsingleton.elim _ _) }
    simp
  | succ k ih =>
    rw [←Nat.card_congr (Equiv.ofBijective _ (insert0_bij (n:=k+1) (by omega))),Nat.card_prod,ih]
    simp [Nat.factorial_succ]

private theorem equiv_orbit {A B : Type*} (e : A ≃ B) :
    Nat.card (OrbitPerm A) = Nat.card (OrbitPerm B) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e.permCongr
  intro σ
  apply SimpleGraph.Iso.connected_iff
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro a b
  simp [graph,SimpleGraph.fromRel_adj,Equiv.permCongr_apply]

theorem cycle_count (V : Type*) [Fintype V] (hn : 0 < Fintype.card V) :
   Nat.card (Cycle V) = if Fintype.card V=1 then 0 else (Fintype.card V-1).factorial := by
  classical
  split
  next one =>
    have subV : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have nonV : Nonempty V := Fintype.card_pos_iff.mp hn
    have empty : IsEmpty (Cycle V) := ⟨fun q => by
      obtain ⟨v⟩ := nonV
      exact q.property.1 v (subV.elim _ _)⟩
    simp
  next many =>
    have co : Nat.card (Cycle V)=Nat.card (OrbitPerm V) := by
      apply Nat.card_congr
      refine Equiv.subtypeEquiv (Equiv.refl _) ?_
      intro σ
      constructor
      · exact fun h => h.2
      · intro hc
        refine ⟨?_,hc⟩
        intro v hv
        have subV : Subsingleton V := ⟨fun a b => (fixed_only σ hc v hv a).symm.trans (fixed_only σ hc v hv b)⟩
        have := Fintype.card_le_one_iff_subsingleton.mpr subV
        omega
    rw [co,equiv_orbit (Fintype.equivFin V)]
    generalize es : Fintype.card V = k at *
    cases k with
    | zero => omega
    | succ k => simpa using orbit_fin k

end Harrary.Forest

namespace Harrary.Forest
private theorem mass (n k : ℕ) (two : 1 ≤ k) (le : k≤n) :
    n * F (Fin n) k * (k-1).factorial = n.descFactorial k * n^(n-k) := by
  generalize et : n-k = t
  induction t generalizing k with
  | zero =>
    have kn : k=n := by omega
    subst k
    have fulln : F (Fin n) n=1 := by simpa using full (Fin n)
    rw [fulln, Nat.descFactorial_self]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n:=n) (by omega)
    simp [Nat.factorial_succ]
  | succ t ih =>
    have kn : k<n := by omega
    have rec0 := recurrence (Fin n) k
    simp only [Fintype.card_fin] at rec0
    have child := ih (k+1) (by omega) (by omega) (by omega)
    apply Nat.mul_left_cancel (n:=n-k) (by omega)
    have ss : k*(k-1).factorial=k.factorial := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n:=k) (by omega)
      simp [Nat.factorial_succ]
    calc
      (n-k)*(n*F (Fin n) k*(k-1).factorial)
        = n*((n-k)*F (Fin n) k)*(k-1).factorial := by ring
      _ = n*((n*k)*F (Fin n) (k+1))*(k-1).factorial := by rw [rec0]
      _ = n*(n*F (Fin n) (k+1)*k.factorial) := by rw [←ss]; ring
      _ = n*(n.descFactorial (k+1)*n^t) := by simpa using congrArg (fun z => n*z) child
      _ = (n-k)*(n.descFactorial k*n^(t+1)) := by rw [Nat.descFactorial_succ,pow_succ]; ring

theorem mass_div (n k : ℕ) (lo : 1 ≤ k) (hi : k ≤ n) :
    F (Fin n) k * (k-1).factorial = n.descFactorial k*n^(n-k)/n := by
  rw [←mass n k lo hi, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]

end Harrary.Forest

namespace Harrary.Forest
open Finset Classical OMA.S_oeis_a359628
theorem loopless_formula (n : ℕ) (hn : 0 < n) : Nat.card (Harrary.Loopless n)=A000435 n := by
  classical
  let U := {f : Fin n → Fin n // Rooted f}
  let K (g : U) := (roots g.val).card
  let f (k : ℕ) := n.descFactorial k * n^(n-k)/n
  have mag (g : U) : K g ∈ Icc 1 n := by
    refine mem_Icc.mpr ⟨?_,?_⟩
    · exact Finset.card_pos.mpr ⟨_,mem_roots.mpr (stable g.property (⟨0,hn⟩ : Fin n))⟩
    · exact (roots g.val).card_le_univ.trans_eq (Fintype.card_fin n)
  have co (k : ℕ) : (Finset.univ.filter (fun g : U => K g=k)).card = F (Fin n) k := by
    rw [←Fintype.card_subtype,←Nat.card_eq_fintype_card,F]
    apply Nat.card_congr
    exact { toFun := fun q => ⟨q.val.val,q.val.property,q.property⟩
            invFun := fun q => ⟨⟨q.val,q.property.1⟩,q.property.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  have per (g : U) : Nat.card (Cycle (roots g.val)) =
      if K g=1 then 0 else (K g-1).factorial := by
    have cap : Fintype.card (roots g.val)=K g := Fintype.card_coe _
    simpa only [cap] using cycle_count (roots g.val) (by rw [cap]; exact (mem_Icc.mp (mag g)).1)
  let I := Icc 1 n
  have one : 1∈I := mem_Icc.mpr ⟨by omega,hn⟩
  change Nat.card (End (Fin n)) = _
  rw [sum_forests]
  change (∑ g : U, Nat.card (Cycle (roots g.val))) = _
  simp_rw [per]
  rw [←Finset.sum_fiberwise_of_maps_to (t:=I) (g:=K) (fun i _ => mag i)]
  have eval (k : ℕ) (hk : k∈I) : (∑ g ∈ univ with K g=k, if K g=1 then 0 else (K g-1).factorial)
      = if k=1 then 0 else f k := by
    calc
      _ = ∑ _g ∈ univ with K _g=k, if k=1 then 0 else (k-1).factorial := by
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      _ = _ := by
        rw [Finset.sum_const,co,smul_eq_mul]
        by_cases eq : k=1
        · simp [eq]
        · rw [if_neg eq,if_neg eq]
          exact mass_div n k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  rw [sum_congr rfl eval]
  change (∑ k∈I, if k=1 then 0 else f k) = (∑ k∈I, f k)-n^(n-1)
  rw [←sum_erase_add _ _ one,←sum_erase_add _ f one]
  have e : (∑ k ∈ I.erase 1, if k=1 then 0 else f k) = ∑ k∈I.erase 1, f k := by
    apply sum_congr rfl
    exact fun k hk => if_neg (mem_erase.mp hk).1
  have f1 : f 1=n^(n-1) := by simp [f,Nat.mul_div_cancel_left _ hn]
  rw [e,if_pos rfl, f1]
  omega
end Harrary.Forest

namespace Harrary
open OMA.S_oeis_a359628
theorem sharp_lower {n : ℕ} (hn : 2 < n) :
    A000435 (n-1)*(n-2) ≤ T n (n-2) := by
  cases n with
  | zero => omega
  | succ m =>
    have h := lower (m:=m) ⟨0,by omega⟩
    simpa [Forest.loopless_formula m (by omega),mul_comm] using h
theorem sharp_star {m : ℕ} (u : Fin m) :
    countConn (star u) = A000435 m*(m-1) := by
  rw [star_count,Forest.loopless_formula m (Nat.zero_lt_of_lt u.isLt),mul_comm]
theorem sharp_triangle {m : ℕ} (u x : Fin m) (hx : u ≠ x) :
    countConn (triangle u x) = A000435 m*(m-1) := by
  rw [triangle_count u x hx,Forest.loopless_formula m (Nat.zero_lt_of_lt u.isLt),mul_comm]
end Harrary



namespace Harrary
open Finset Classical OMA.S_oeis_a359628
variable {n : ℕ}
private def cuts (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => S.Nonempty ∧ S ≠ Finset.univ

private def respects (S : Finset (Fin n)) (i j : Fin n) : Prop := i ∈ S ↔ j ∈ S

private theorem walk_respects {f : Fin n → Fin n} {S : Finset (Fin n)}
    (law : ∀ i, respects S i (f i)) {i j : Fin n} (hr : (funGraph f).Reachable i j) :
    respects S i j := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons x y z e _ ih =>
    rcases (SimpleGraph.fromRel_adj _ _ _).1 e with ⟨_,e|e⟩
    · exact ((e ▸ law x) : x∈S ↔ y∈S).trans ih
    · exact ((e ▸ law y) : y∈S ↔ x∈S).symm.trans ih

private theorem cut_criterion (f : Fin n → Fin n) (z : Fin n) :
    (funGraph f).Connected ↔ ∀ S ∈ cuts n, ¬ ∀ i, respects S i (f i) := by
  classical
  constructor
  · intro cc S hS law
    obtain ⟨⟨v,hv⟩,neq⟩ := (mem_filter.mp hS).2
    apply neq
    exact eq_univ_of_forall fun w => (walk_respects law (cc v w)).mp hv
  · intro h
    let S := univ.filter fun i => (funGraph f).Reachable z i
    have hz : z∈S := mem_filter.mpr ⟨mem_univ _,.rfl⟩
    have all : S=univ := by
      by_contra ne
      apply h S (mem_filter.mpr ⟨mem_univ _,⟨z,hz⟩,ne⟩)
      intro i
      have edge : (funGraph f).Reachable i (f i) := by
        by_cases eq : i=f i
        · rw [←eq]
        · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨eq,Or.inl rfl⟩)
      change i∈S ↔ f i∈S
      simp only [S,mem_filter,mem_univ,true_and]
      exact ⟨fun q => q.trans edge,fun q => q.trans edge.symm⟩
    have reach (i : Fin n) : (funGraph f).Reachable z i := (mem_filter.mp (all ▸ mem_univ i : i∈S)).2
    have : Nonempty (Fin n) := ⟨z⟩
    exact ⟨fun i j => (reach i).symm.trans (reach j)⟩

private noncomputable def cutCount (out : Fin n → Finset (Fin n)) : ℤ := by
  classical
  exact ∑ P ∈ (cuts n).powerset, (-1:ℤ)^P.card *
    ∏ i : Fin n, (((out i).filter fun j => ∀ S∈P, respects S i j).card:ℤ)

theorem cutCount_eq (out : Fin n → Finset (Fin n)) (z : Fin n) :
    cutCount out = (countConn out : ℤ) := by
  classical
  let A := (i : Fin n) → ↥(out i)
  let bad (S : Finset (Fin n)) : Finset A :=
    univ.filter fun f => ∀ i, respects S i (f i).val
  let U : Finset A := (cuts n).inf fun S => (bad S)ᶜ
  have hu (f : A) : f∈U ↔ (funGraph fun i => (f i).val).Connected := by
    simp [U,Finset.mem_inf,bad,cut_criterion _ z]
  have equ : ↥U ≃ Witness out := {
    toFun := fun f => ⟨fun i => (f.val i).val,(fun i => (f.val i).property), (hu _).mp f.property⟩
    invFun := fun t => ⟨fun i => ⟨t.val i,t.property.1 i⟩,(hu _).mpr t.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have inter (P : Finset (Finset (Fin n))) :
      (P.inf bad).card = ∏ i : Fin n, ((out i).filter fun j => ∀ S∈P, respects S i j).card := by
    let F (i : Fin n) := (out i).filter fun j => ∀ S∈P, respects S i j
    have law (f : A) : f∈P.inf bad ↔ ∀ i, (f i).val∈F i := by
      simp [Finset.mem_inf,bad,F]
      exact ⟨fun l i S hS => l S hS i,fun l S hS i => l i S hS⟩
    let r : ↥(P.inf bad) ≃ (∀ i : Fin n, ↥(F i)) := {
      toFun := fun q i => ⟨(q.val i).val,(law q.val).mp q.property i⟩
      invFun := fun q => ⟨fun i => ⟨(q i).val,(mem_filter.mp (q i).property).1⟩,
                           (law _).mpr (fun i => (q i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    simpa only [Fintype.card_pi, Fintype.card_coe] using Fintype.card_congr r
  have eq := inclusion_exclusion_card_inf_compl (cuts n) bad
  simp_rw [inter] at eq
  rw [card_witness,←Nat.card_congr equ,Nat.card_eq_finsetCard]
  simpa [cutCount,U] using eq.symm
end Harrary

namespace Harrary
open Finset Classical OMA.S_oeis_a359628
variable {n : ℕ}
private def rows (h : Fin n → Fin n) (i : Fin n) := (univ.erase i).erase (h i)
private def heads (h : Fin n → Fin n) := univ.image h
private def push (h : Fin n → Fin n) (a b : Fin n) (i : Fin n) := if h i=b then a else h i

private theorem push_free {h : Fin n → Fin n} (free : ∀ i, h i≠i) {a b}
    (hb : h a=h b) : ∀ i, push h a b i≠i := by
  intro i
  by_cases hi : h i=b
  · rw [push,if_pos hi]
    rintro rfl
    exact free b (hb.symm.trans hi)
  · simpa [push,hi] using free i

private theorem push_smaller {h : Fin n → Fin n} {a b}
    (ha : a∈heads h) (hb : b∈heads h) (ab : a≠b) :
    (heads (push h a b)).card < (heads h).card := by
  have sub : heads (push h a b) ⊆ (heads h).erase b := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    by_cases hi : h i=b
    · simpa [push,hi] using mem_erase.mpr ⟨ab,ha⟩
    · rw [push,if_neg hi]
      exact mem_erase.mpr ⟨hi,mem_image_of_mem h (mem_univ i)⟩
  exact (card_le_card sub).trans_lt (card_erase_lt_of_mem hb)

theorem normalize (h : Fin n → Fin n) (free : ∀ i, h i≠i)
    (step : ∀ (k : Fin n → Fin n) (a b : Fin n), (∀ i, k i≠i) →
      a∈heads k → b∈heads k → a≠b → k a=k b →
      cutCount (rows k) ≤ cutCount (rows (push k a b))) :
    ∃ k : Fin n → Fin n, (∀ i, k i≠i) ∧ Set.InjOn k (Set.range k) ∧
      cutCount (rows h) ≤ cutCount (rows k) := by
  induction h using (measure (fun h : Fin n → Fin n => (heads h).card)).wf.induction with
  | h h ih =>
    by_cases norm : Set.InjOn h (Set.range h)
    · exact ⟨h,free,norm,le_rfl⟩
    · obtain ⟨a,ha,b,hb,eq,ab⟩ : ∃ a∈Set.range h, ∃ b∈Set.range h, h a=h b ∧ a≠b := by
        simpa [Set.InjOn] using norm
      have aa : a∈heads h := by simpa [heads,Set.mem_range] using ha
      have bb : b∈heads h := by simpa [heads,Set.mem_range] using hb
      obtain ⟨k,f,n,b⟩ := ih (push h a b) (push_smaller aa bb ab) (push_free free eq)
      exact ⟨k,f,n,(step h a _ free aa bb ab eq).trans b⟩

theorem omitted {out : Fin n → Finset (Fin n)} (hn : 2<n)
    (hr : ∀ i, i∉out i ∧ (out i).card=n-2) : ∃ h : Fin n → Fin n,
      (∀ i, h i≠i) ∧ rows h=out := by
  classical
  have row (i : Fin n) : ∃ j : Fin n, j≠i ∧ (univ.erase i).erase j=out i := by
    let s := (univ.erase i) \ out i
    have sub : out i ⊆ univ.erase i := by
      intro k hk
      exact mem_erase.mpr ⟨fun he => (hr i).1 (he ▸ hk),mem_univ k⟩
    have s1 : s.card=1 := by
      rw [Finset.card_sdiff_of_subset sub,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,(hr i).2]
      omega
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp s1
    have sj (x : Fin n) : x≠i ∧ x∉out i ↔ x=j := by
      have e := show x∈s ↔ x∈({j}:Finset (Fin n)) by rw [hj]
      simpa [s] using e
    refine ⟨j,((sj j).mpr rfl).1,?_⟩
    ext x
    simp only [mem_erase,mem_univ,and_true]
    constructor
    · rintro ⟨hj,hi⟩
      by_contra no
      exact hj ((sj x).mp ⟨hi,no⟩)
    · intro hx
      exact ⟨fun eq => ((sj x).mpr eq).2 hx, fun eq => (hr i).1 (eq ▸ hx)⟩
  choose h hd he using row
  exact ⟨h,hd,funext he⟩
end Harrary


namespace OMA.R_oeis_a359628_R1
open Classical Finset OMA.S_oeis_a359628 Harrary
noncomputable section

/-- Local concentration at two distinct occupied heads having the same successor. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → ∀ (h : Fin n → Fin n) (a b : Fin n), (∀ i, h i ≠ i) →
    a ∈ Set.range h → b ∈ Set.range h → a ≠ b → h a = h b →
    countConn (fun i => (Finset.univ.erase i).erase (h i)) ≤
    countConn (fun i => (Finset.univ.erase i).erase (if h i = b then a else h i))

/-- A finite arithmetic inequality for permutations of the occupied heads with direct leaves. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ∀ h : Fin n → Fin n, (∀ i, h i ≠ i) → Set.InjOn h (Set.range h) →
    let cuts := (Finset.univ : Finset (Finset (Fin n))).filter fun S => S.Nonempty ∧ S ≠ Finset.univ
    let row (i : Fin n) := (Finset.univ.erase i).erase (h i)
    (∑ P ∈ cuts.powerset, (-1 : ℤ)^P.card *
      ∏ i : Fin n, ((((row i).filter fun j => ∀ S∈P, (i∈S ↔ j∈S)).card : ℤ))) ≤
      ((A000435 (n-1) * (n-2) : ℕ) : ℤ)

end

private theorem bridge1 (h : H1) {n : ℕ} (hn : 2<n) (k : Fin n → Fin n) (a b : Fin n) (f : ∀ i, k i≠i) 
    (ha : a∈heads k) (hb : b∈heads k) (ab : a≠b) (eq : k a=k b) :
    cutCount (rows k) ≤ cutCount (rows (push k a b)) := by
  let v : Fin n := ⟨0,by omega⟩
  rw [cutCount_eq _ v,cutCount_eq _ v]
  apply Int.ofNat_le.mpr
  exact h n hn k a b f (by simpa [heads, Set.mem_range] using ha)
    (by simpa [heads, Set.mem_range] using hb) ab eq

private theorem bridge2 (h : H2) {n : ℕ} (hn : 2<n) (k : Fin n → Fin n)
    (f : ∀ i,k i≠i) (inj : Set.InjOn k (Set.range k)) :
    cutCount (rows k) ≤ ((A000435 (n-1)*(n-2) : ℕ):ℤ) := by
  classical
  have e := h n hn k f inj
  apply le_trans _ e
  apply le_of_eq
  unfold cutCount
  apply Finset.sum_congr
  · apply congrArg Finset.powerset
    ext u
    simp [cuts]
  · intro P _
    apply congrArg (fun z : ℤ => (-1:ℤ)^P.card*z)
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg (fun s : Finset (Fin n) => (s.card : ℤ))
    exact Finset.filter_congr (fun _ _ => Iff.rfl)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359628.main := by
  classical
  intro local_est normal_est n hn
  apply le_antisymm _ (sharp_lower hn)
  unfold T
  apply Finset.sup_le
  intro out ho
  obtain ⟨h,free,he⟩ := omitted hn (Finset.mem_filter.mp ho).2
  let v : Fin n := ⟨0,by omega⟩
  obtain ⟨k,f,norm,le⟩ := normalize h free (bridge1 local_est hn)
  have bd := le.trans (bridge2 normal_est hn k f norm)
  rw [cutCount_eq _ v,he] at bd
  exact Int.ofNat_le.mp bd
end OMA.R_oeis_a359628_R1
