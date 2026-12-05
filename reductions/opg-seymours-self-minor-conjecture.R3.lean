import OMAStatements.S_opg_seymours_self_minor_conjecture
import Mathlib

/-!
# Shifts along rays in Seymour's countable self-minor conjecture

A proper model can contract the first edge of a ray and shift the remaining
branches whenever chords persist and each external adjacency at a positive
ray vertex survives a one-step shift. A single eventually unbranched ray
therefore suffices in any ambient graph.

For a connected locally finite graph, vertices with infinitely many geodesic
descendants yield a geodesic ray from each root. If no proper self-minor exists,
then every tail of such a ray has an external neighbour that misses the next
ray vertex. Root distances select a separated infinite subsequence whose
external neighbours are independent and form a matching with the selected sites.

PR 111293 and desk note 107720 proposed the clique-model and finite-vertex-cover
cases. Both are proved here. The component and universal-apex lemmas below are
from PR 112862 (desk note 468073), whose connected reduction is reused here.
Georgakopoulos, arXiv:2510.19285, establishes the rayless case in the literature.
The full countable conjecture remains open.
-/

-- uses note #468073

namespace OMA.R_opg_seymours_self_minor_conjecture_R3

open OMA.S_opg_seymours_self_minor_conjecture SimpleGraph

private theorem extendComponent {V : Type} (G : SimpleGraph V) (C : G.ConnectedComponent)
    {B : C → Set C} (hB : IsSelfMinorModel C.toSimpleGraph B) (hP : IsProperModel C.toSimpleGraph B) :
    ∃ D : V → Set V, IsSelfMinorModel G D ∧ IsProperModel G D := by
  classical
  let D (v : V) : Set V :=
    if hv : v ∈ C.supp then Subtype.val '' B ⟨v,hv⟩ else {v}
  have ins (v : C) : D v.val = Subtype.val '' B v := dif_pos v.property
  have outs {v : V} (hv : v ∉ C.supp) : D v = {v} := dif_neg hv
  have same {u v w : V} (hu : w ∈ D u) (hv : w ∈ D v) : u = v := by
    by_cases a : u ∈ C.supp <;> by_cases b : v ∈ C.supp
    · rw [ins ⟨_,a⟩] at hu
      rw [ins ⟨_,b⟩] at hv
      obtain ⟨x,hx,rfl⟩ := hu
      obtain ⟨y,hy,e⟩ := hv
      have hxy : y = x := Subtype.ext e
      subst y
      by_contra ne
      exact Set.disjoint_left.mp (hB.2.1 (show (⟨u,a⟩ : C) ≠ ⟨v,b⟩ from fun eq => ne (congrArg Subtype.val eq))) hx hy
    · rw [ins ⟨_,a⟩] at hu
      rw [outs b, Set.mem_singleton_iff] at hv
      obtain ⟨x,_,rfl⟩ := hu
      exact False.elim (b (hv ▸ x.property))
    · rw [ins ⟨_,b⟩] at hv
      rw [outs a, Set.mem_singleton_iff] at hu
      obtain ⟨x,_,rfl⟩ := hv
      exact False.elim (a (hu ▸ x.property))
    · simp_all
  refine ⟨D, ⟨?_, fun u v huv => Set.disjoint_left.mpr fun w hu hv => huv (same hu hv), ?_⟩, ?_⟩
  · intro v
    by_cases hv : v ∈ C.supp
    · rw [ins ⟨_,hv⟩]
      let S := B ⟨v,hv⟩
      let φ : (C.toSimpleGraph.induce S) →g (G.induce (Subtype.val '' S)) :=
        ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun h => h⟩
      exact (hB.1 ⟨v,hv⟩).map φ (by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
    · rw [outs hv]
      exact Connected.of_subsingleton
  · intro u v hadj
    by_cases hu : u ∈ C.supp
    · have hv := C.mem_supp_of_adj_mem_supp hu hadj
      obtain ⟨x,hx,y,hy,hxy⟩ := hB.2.2 ⟨u,hu⟩ ⟨v,hv⟩ hadj
      rw [ins ⟨_,hu⟩,ins ⟨_,hv⟩]
      exact ⟨x,⟨x,hx,rfl⟩,y,⟨y,hy,rfl⟩,hxy⟩
    · have hv : v ∉ C.supp := fun h => hu (C.mem_supp_of_adj_mem_supp h hadj.symm)
      rw [outs hu,outs hv]
      exact ⟨u,rfl,v,rfl,hadj⟩
  · rcases hP with ⟨w,hw⟩ | ⟨v,x,hx,y,hy,hne⟩ | ⟨u,v,x,y,huv,hna,hx,hy,hxy⟩
    · left
      refine ⟨w,fun v hv => ?_⟩
      by_cases h : v ∈ C.supp
      · rw [ins ⟨_,h⟩] at hv
        obtain ⟨z,hz,he⟩ := hv
        exact hw ⟨v,h⟩ ((Subtype.ext he : z = w) ▸ hz)
      · rw [outs h, Set.mem_singleton_iff] at hv
        exact h (hv ▸ w.property)
    · right; left
      refine ⟨v, x, ?_, y, ?_, fun h => hne (Subtype.ext h)⟩
      · rw [ins]; exact ⟨x,hx,rfl⟩
      · rw [ins]; exact ⟨y,hy,rfl⟩
    · right; right
      refine ⟨u,v,x,y,fun h => huv (Subtype.ext h), hna, ?_, ?_,hxy⟩
      · rw [ins]; exact ⟨x,hx,rfl⟩
      · rw [ins]; exact ⟨y,hy,rfl⟩

private theorem dropConnected {V : Type} [Nonempty V] {G : SimpleGraph V}
    {K : SimpleGraph (Option V)} (hss : ∀ x y, K.Adj (some x) (some y) ↔ G.Adj x y)
    {S : Set (Option V)} (hn : none ∉ S) (hc : (K.induce S).Connected) :
    (G.induce (Option.some ⁻¹' S)).Connected := by
  classical
  let unwrap (v : S) := v.val.getD (Classical.arbitrary V)
  have hv (v : S) : some (unwrap v) = v.val := by
    rcases v with ⟨_|x,hx⟩
    · exact (hn hx).elim
    · rfl
  let φ : (K.induce S) →g (G.induce (Option.some ⁻¹' S)) :=
    ⟨fun v => ⟨unwrap v, by change some (unwrap v) ∈ S; rw [hv]; exact v.property⟩,
     fun {v w} h => by
       change G.Adj (unwrap v) (unwrap w)
       apply (hss _ _).mp
       rw [hv,hv]
       exact h⟩
  exact hc.map φ (by rintro ⟨x,hx⟩; exact ⟨⟨some x,hx⟩,rfl⟩)

private theorem apexMem {V : Type} [Infinite V] (G : SimpleGraph V)
    (fin : ∀ C : G.ConnectedComponent, Finite C)
    {K : SimpleGraph (Option V)} (hns : ∀ v, K.Adj none (some v))
    (hss : ∀ x y, K.Adj (some x) (some y) ↔ G.Adj x y)
    {B : Option V → Set (Option V)} (hB : IsSelfMinorModel K B) : none ∈ B none := by
  classical
  by_contra hn
  let S := Option.some ⁻¹' B none
  have conn : (G.induce S).Connected := dropConnected hss hn (hB.1 none)
  obtain ⟨base⟩ := conn.nonempty
  let C := G.connectedComponentMk base.val
  have incl {x : V} (hx : some x ∈ B none) : x ∈ C.supp := by
    let inc : (G.induce S) →g G := ⟨Subtype.val, fun h => h⟩
    have hr : G.Reachable base x := (conn base ⟨x,hx⟩).map inc
    exact ConnectedComponent.sound hr.symm
  choose a ha b hb hab using fun v : V => hB.2.2 none (some v) (hns v)
  let avail : Set (Option V) := insert none (Option.some '' C.supp)
  have fav : avail.Finite := ((Set.finite_coe_iff.mp (fin C)).image _).insert _
  have mem (v : V) : b v ∈ avail := by
    rcases ea : a v with _|x
    · exact (hn (ea ▸ ha v)).elim
    rcases eb : b v with _|y
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨y,?_,rfl⟩
      exact C.mem_supp_of_adj_mem_supp (incl (ea ▸ ha v))
        ((hss x y).mp (by simpa only [ea,eb] using hab v))
  have hinj : Function.Injective (fun v => (⟨b v,mem v⟩ : avail)) := by
    intro i j hij
    by_contra h
    have e : b i = b j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hB.2.1 (show some i ≠ some j by simpa using h)) (hb i)
      (e.symm ▸ hb j)
  have : Finite avail := fav
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite V) (Finite.of_injective _ hinj)

private theorem dropModel {V : Type} [Nonempty V] (G : SimpleGraph V)
    {K : SimpleGraph (Option V)} (hns : ∀ v, K.Adj none (some v))
    (hss : ∀ x y, K.Adj (some x) (some y) ↔ G.Adj x y)
    {B : Option V → Set (Option V)} (hB : IsSelfMinorModel K B)
    (proper : IsProperModel K B) (apex : none ∈ B none) :
    ∃ D : V → Set V, IsSelfMinorModel G D ∧ IsProperModel G D := by
  classical
  let D (v : V) := Option.some ⁻¹' B (some v)
  have non {v : V} : none ∉ B (some v) :=
    Set.disjoint_left.mp (hB.2.1 (by simp : (none : Option V) ≠ some v)) apex
  have unused {v : V} (hv : some v ∈ B none) : IsProperModel G D := by
    left
    exact ⟨v,fun j => Set.disjoint_left.mp (hB.2.1 (by simp : (none : Option V) ≠ some j)) hv⟩
  refine ⟨D, ⟨fun v => dropConnected hss non (hB.1 (some v)), ?_, ?_⟩, ?_⟩
  · intro u v h
    exact (hB.2.1 (show some u ≠ some v by simpa using h)).preimage _
  · intro u v h
    obtain ⟨_|x,hx,_|y,hy,hxy⟩ := hB.2.2 (some u) (some v) ((hss _ _).mpr h)
    · exact (non hx).elim
    · exact (non hx).elim
    · exact (non hy).elim
    · exact ⟨x,hx,y,hy,(hss _ _).mp hxy⟩
  · rcases proper with ⟨_|w,hw⟩ | ⟨_|v,x,hx,y,hy,hxy⟩ | ⟨u,v,x,y,huv,hna,hx,hy,hxy⟩
    · exact (hw none apex).elim
    · exact Or.inl ⟨w,fun v => hw (some v)⟩
    · cases x with
      | some x => exact unused hx
      | none =>
        cases y with
        | some y => exact unused hy
        | none => exact (hxy rfl).elim
    · cases x with
      | none => exact (non hx).elim
      | some x =>
        cases y with
        | none => exact (non hy).elim
        | some y => exact Or.inr (Or.inl ⟨v,x,hx,y,hy,fun h => hxy (congrArg some h)⟩)
    · cases u with
      | none =>
        cases v with
        | none => exact (huv rfl).elim
        | some v => exact (hna (hns v)).elim
      | some u =>
        cases v with
        | none => exact (hna (hns u).symm).elim
        | some v =>
          cases x with
          | none => exact (non hx).elim
          | some x =>
            cases y with
            | none => exact (non hy).elim
            | some y =>
              exact Or.inr (Or.inr ⟨u,v,x,y,fun h => huv (congrArg some h),
                fun h => hna ((hss _ _).mpr h), hx,hy,(hss _ _).mp hxy⟩)

/-- The connected-to-general construction of PR 112862. Infinite components
lift directly. For finite components use its universal-apex argument. -/
theorem from_connected (connectedCase : ∀ (W : Type) [Countable W] [Infinite W] (F : SimpleGraph W),
    F.Connected → ∃ B : W → Set W, IsSelfMinorModel F B ∧ IsProperModel F B) :
    type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  classical
  intro V _ _ G
  by_cases inf : ∃ C : G.ConnectedComponent, Infinite C
  · obtain ⟨C,hC⟩ := inf
    obtain ⟨B,hB,hP⟩ := connectedCase C C.toSimpleGraph C.connected_toSimpleGraph
    exact extendComponent G C hB hP
  · have fin (C : G.ConnectedComponent) : Finite C :=
      not_infinite_iff_finite.mp (fun h => inf ⟨C,h⟩)
    let K : SimpleGraph (Option V) :=
      { Adj := fun u v => match u,v with
            | none, none => False
            | some x, some y => G.Adj x y
            | _,_ => True
        symm := ⟨by rintro (_|x) (_|y) h <;> first | exact h | exact h.symm⟩
        loopless := ⟨by rintro (_|x) <;> first | exact id | exact G.loopless.irrefl _⟩ }
    have hns (x : V) : K.Adj none (some x) := True.intro
    have hss (x y : V) : K.Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl
    have hK : K.Connected := K.connected_iff_exists_forall_reachable.mpr
      ⟨none, fun | none => .rfl | some x => (hns x).reachable⟩
    obtain ⟨B,hB,hP⟩ := connectedCase (Option V) K hK
    exact dropModel G hns hss hB hP (apexMem G fin hns hss hB)

/-- Shift an embedded sequence one place and fix the remainder of its ambient set. -/
theorem shift_along {V : Type*} (r : ℕ ↪ V) :
    ∃ s : V ↪ V, (∀ n, s (r n)=r (n+1)) ∧
      (∀ x ∉ Set.range r, s x=x) ∧ r 0 ∉ Set.range s := by
  classical
  let g (x : V) := if hx : x ∈ Set.range r then r (hx.choose+1) else x
  have ins (n : ℕ) : g (r n)=r (n+1) := by
    have h : r n ∈ Set.range r := ⟨n,rfl⟩
    change (if hx : r n ∈ Set.range r then r (hx.choose+1) else r n)=r (n+1)
    rw [dif_pos h,r.injective h.choose_spec]
  have out {x : V} (h : x ∉ Set.range r) : g x=x := dif_neg h
  have inj : Function.Injective g := by
    intro x y eq
    by_cases hx : x ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hx
      by_cases hy : y ∈ Set.range r
      · obtain ⟨j,rfl⟩ := hy
        rw [ins,ins] at eq
        exact congrArg r (Nat.add_right_cancel (r.injective eq))
      · rw [ins,out hy] at eq
        exact (hy ⟨_,eq⟩).elim
    · by_cases hy : y ∈ Set.range r
      · obtain ⟨j,rfl⟩ := hy
        rw [out hx,ins] at eq
        exact (hx ⟨_,eq.symm⟩).elim
      · simpa only [out hx,out hy] using eq
  refine ⟨⟨g,inj⟩,ins,fun _ h => out h,?_⟩
  rintro ⟨x,hx⟩
  change g x=r 0 at hx
  by_cases h : x ∈ Set.range r
  · obtain ⟨i,rfl⟩ := h
    rw [ins] at hx
    have := r.injective hx
    omega
  · rw [out h] at hx
    exact h ⟨0,hx.symm⟩

/-- An injective homomorphism missing a vertex gives a proper singleton model. -/
theorem singleton_model {V : Type*} (G : SimpleGraph V) (s : V ↪ V)
    (edges : ∀ u v, G.Adj u v → G.Adj (s u) (s v)) {z : V} (miss : z ∉ Set.range s) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  refine ⟨fun v => {s v},⟨fun _ => Connected.of_subsingleton,?_,?_⟩,Or.inl ⟨z,?_⟩⟩
  · intro u v ne
    exact Set.disjoint_singleton.mpr (fun h => ne (s.injective h))
  · intro u v edge
    exact ⟨s u,rfl,s v,rfl,edges u v edge⟩
  · intro v h
    exact miss ⟨v,h.symm⟩

/-- Add one unused adjacent vertex to one singleton branch. Edges incident to that
branch may use either representative; all other edges use the injection. -/
theorem contract_model {V : Type*} (G : SimpleGraph V) (s : V ↪ V) (a z : V)
    (miss : z ∉ Set.range s) (edge : G.Adj (s a) z)
    (lift : ∀ u v, G.Adj u v → G.Adj (s u) (s v) ∨
      (u=a ∧ G.Adj z (s v)) ∨ (v=a ∧ G.Adj (s u) z)) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  let B (v : V) : Set V := {x | x=s v ∨ v=a ∧ x=z}
  have own (v : V) : s v ∈ B v := Or.inl rfl
  have added : z ∈ B a := Or.inr ⟨rfl,rfl⟩
  refine ⟨B,⟨?_,?_,?_⟩,Or.inr (Or.inl ⟨a,s a,own a,z,added,fun eq => miss ⟨a,eq⟩⟩)⟩
  · intro v
    apply (G.induce (B v)).connected_iff_exists_forall_reachable.mpr
    refine ⟨⟨s v,own v⟩,?_⟩
    rintro ⟨x,hx⟩
    rcases hx with eq|⟨hv,hz⟩
    · subst x
      exact .rfl
    · subst v
      subst x
      exact (show (G.induce (B a)).Adj ⟨s a,own a⟩ ⟨z,added⟩ from edge).reachable
  · intro u v ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with h|⟨hu,hx⟩ <;> rcases hy with k|⟨hv,hy⟩
    · exact ne (s.injective (h.symm.trans k))
    · exact miss ⟨u,h.symm.trans hy⟩
    · exact miss ⟨v,k.symm.trans hx⟩
    · exact ne (hu.trans hv.symm)
  · intro u v e
    rcases lift u v e with h|⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨s u,own u,s v,own v,h⟩
    · exact ⟨z,added,s v,own v,h⟩
    · exact ⟨s u,own u,z,added,h⟩

/-- Shift along a ray whose chords survive translation and whose incident external
edges persist one step later, except at the initial vertex absorbed by contraction. -/
theorem shift_ray {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (path : ∀ n, G.Adj (r n) (r (n+1)))
    (chords : ∀ i j, G.Adj (r i) (r j) → G.Adj (r (i+1)) (r (j+1)))
    (outside : ∀ n x, x ∉ Set.range r → G.Adj (r (n+1)) x → G.Adj (r (n+2)) x) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨s,ins,out,miss⟩ := shift_along r
  apply contract_model G s (r 0) (r 0) miss (by rw [ins]; exact (path 0).symm)
  intro u v e
  by_cases hu : u ∈ Set.range r
  · obtain ⟨i,rfl⟩ := hu
    by_cases hv : v ∈ Set.range r
    · obtain ⟨j,rfl⟩ := hv
      exact Or.inl (by simpa only [ins] using chords i j e)
    · cases i with
      | zero => exact Or.inr (Or.inl ⟨rfl,by rwa [out v hv]⟩)
      | succ i => exact Or.inl (by simpa only [ins,out v hv] using outside i v hv e)
  · by_cases hv : v ∈ Set.range r
    · obtain ⟨j,rfl⟩ := hv
      cases j with
      | zero => exact Or.inr (Or.inr ⟨rfl,by rwa [out u hu]⟩)
      | succ j => exact Or.inl (by simpa only [out u hu,ins] using (outside j u hu e.symm).symm)
    · exact Or.inl (by rwa [out u hu,out v hv])

/-- A ray with no neighbour other than the predecessor and successor at its
positive vertices can be shortened, regardless of the rest of the graph. -/
theorem thin_ray {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (path : ∀ n, G.Adj (r n) (r (n+1)))
    (thin : ∀ n x, G.Adj (r (n+1)) x → x=r n ∨ x=r (n+2)) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  apply shift_ray G r path
  · intro i j e
    cases i with
    | zero =>
      cases j with
      | zero => exact (G.loopless.irrefl _ e).elim
      | succ j =>
        rcases thin j (r 0) e.symm with h|h
        · have eq := r.injective h
          subst j
          exact path 1
        · have := r.injective h
          omega
    | succ i =>
      rcases thin i (r j) e with h|h
      · rw [r.injective h]
        exact (path (i+1)).symm
      · rw [r.injective h]
        exact path (i+2)
  · intro n x hx e
    rcases thin n x e with rfl|rfl <;> exact (hx ⟨_,rfl⟩).elim

/-- Shift the start of the contraction beyond the last vertex with an extra neighbour. -/
theorem eventually_thin {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (path : ∀ n, G.Adj (r n) (r (n+1))) (N : ℕ)
    (thin : ∀ n ≥ N, ∀ x, G.Adj (r (n+1)) x → x=r n ∨ x=r (n+2)) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  let tail : ℕ ↪ V := ⟨fun k => r (N+k),fun _ _ e => Nat.add_left_cancel (r.injective e)⟩
  apply thin_ray G tail
  · intro n
    exact path (N+n)
  · intro n x e
    exact thin (N+n) (by omega) x e

/-- Any graph with no proper self-minor has a third neighbour arbitrarily far
along every ray. The third neighbour may also be the far end of a chord. -/
theorem branching_on_every_ray {V : Type*} (G : SimpleGraph V)
    (none : ¬∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B)
    (r : ℕ ↪ V) (path : ∀ n, G.Adj (r n) (r (n+1))) (N : ℕ) :
    ∃ n ≥ N, ∃ x, G.Adj (r (n+1)) x ∧ x≠r n ∧ x≠r (n+2) := by
  by_contra missing
  apply none (eventually_thin G r path N ?_)
  intro n hn x e
  by_cases pred : x=r n
  · exact Or.inl pred
  · exact Or.inr (by by_contra succ; exact missing ⟨n,hn,x,e,pred,succ⟩)

/-- A countable clique minor can model every edge after reserving its first branch. -/
theorem clique_model {V : Type} [Countable V] (G : SimpleGraph V) (C : ℕ → Set V)
    (conn : ∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty)
    (disj : Pairwise fun i j => Disjoint (C i) (C j))
    (cross : ∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat V
  let k (v : V) := g v+1
  have inj : Function.Injective k := fun x y h => hg (Nat.add_right_cancel h)
  obtain ⟨w,hw⟩ := (conn 0).2
  refine ⟨fun v => C (k v),⟨fun v => (conn _).1,?_,?_⟩,Or.inl ⟨w,?_⟩⟩
  · intro u v ne
    exact disj (inj.ne ne)
  · intro u v e
    exact cross _ _ (inj.ne e.ne)
  · intro v h
    exact Set.disjoint_left.mp (disj (show 0≠k v from Nat.zero_ne_add_one _)) hw h

/-- Shifting preserves edges if each internal chord persists and external neighbour
sets grow towards the tail. This criterion requires no edges along the sequence. -/
theorem shift_sequence {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (inside : ∀ i j, G.Adj (r i) (r j) → G.Adj (r (i+1)) (r (j+1)))
    (outside : ∀ i x, x ∉ Set.range r → G.Adj (r i) x → G.Adj (r (i+1)) x) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨s,ins,out,miss⟩ := shift_along r
  apply singleton_model G s _ miss
  intro u v e
  by_cases a : u ∈ Set.range r
  · obtain ⟨i,rfl⟩ := a
    by_cases b : v ∈ Set.range r
    · obtain ⟨j,rfl⟩ := b
      simpa only [ins] using inside i j e
    · simpa only [ins,out v b] using outside i v b e
  · by_cases b : v ∈ Set.range r
    · obtain ⟨j,rfl⟩ := b
      simpa only [ins,out u a] using (outside j u a e.symm).symm
    · simpa only [out u a,out v b] using e

/-- An infinite sequence with the same open neighbourhood at every vertex shifts.
There are no edges among these vertices because a vertex is never its own neighbour. -/
theorem open_twins {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (same : ∀ i j x, G.Adj (r i) x ↔ G.Adj (r j) x) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  apply shift_sequence G r
  · intro i j e
    exact (G.loopless.irrefl _ ((same i j (r j)).mp e)).elim
  · intro i x _ e
    exact (same i (i+1) x).mp e

/-- Outside a finite vertex cover there are finitely many neighbourhood profiles.
Infinitely many vertices share one, so shifting them produces a proper model. -/
theorem finite_cover {V : Type*} [Infinite V] (G : SimpleGraph V) (F : Finset V)
    (cover : ∀ u v, G.Adj u v → u ∈ F ∨ v ∈ F) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let U := {x : V // x ∉ F}
  have inf : ((F:Set V)ᶜ).Infinite := F.finite_toSet.infinite_compl
  let : Infinite U := inf.to_subtype
  let profile (x : U) : Set (↥F) := {y | G.Adj x.val y.val}
  obtain ⟨T,hT⟩ := Finite.exists_infinite_fiber profile
  let s := @Infinite.natEmbedding (profile ⁻¹' {T}) hT
  let r : ℕ ↪ V := ⟨fun n => (s n).val.val,fun _ _ h => s.injective (Subtype.ext (Subtype.ext h))⟩
  have notF (i : ℕ) : r i ∉ F := (s i).val.property
  have same (i : ℕ) : profile (s i).val=T := (s i).property
  apply open_twins G r
  intro i j x
  by_cases hx : x ∈ F
  · have eq := (same i).trans (same j).symm
    exact Set.ext_iff.mp eq ⟨x,hx⟩
  · have nowhere (k : ℕ) (e : G.Adj (r k) x) : False := (cover _ _ e).elim (notF k) hx
    exact ⟨fun e => (nowhere i e).elim,fun e => (nowhere j e).elim⟩

theorem closer_neighbor {V : Type*} (G : SimpleGraph V) (conn : G.Connected)
    {v u : V} (ne : v≠u) : ∃ w, G.Adj v w ∧ G.dist v u=G.dist w u+1 := by
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist v u
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ w _ edge tail =>
    have short := SimpleGraph.dist_le tail
    have tri : G.dist v u ≤ G.dist v w + G.dist w u := conn.dist_triangle
    rw [dist_eq_one_iff_adj.mpr edge] at tri
    simp only [Walk.length_cons] at hp
    exact ⟨w,edge,by omega⟩

/-- Select a successor with infinitely many geodesic descendants. Local finiteness
is used only to rule out a finite union of finite descendant sets. -/
theorem geodesic_ray {V : Type*} [Infinite V] (G : SimpleGraph V) (conn : G.Connected)
    (finiteNb : ∀ v, (G.neighborSet v).Finite) (o : V) :
    ∃ r : ℕ ↪ V, r 0=o ∧ (∀ n, G.Adj (r n) (r (n+1))) ∧ ∀ n, G.dist o (r n)=n := by
  classical
  let D (v : V) : Set V := {u | G.dist o u=G.dist o v+G.dist v u}
  have next (v : V) (inf : (D v).Infinite) : ∃ w, G.Adj v w ∧
      G.dist o w=G.dist o v+1 ∧ (D w).Infinite := by
    let S := {w | G.Adj v w ∧ G.dist o w=G.dist o v+1}
    have fs : S.Finite := (finiteNb v).subset (fun _ h => h.1)
    by_contra missing
    have small (w : V) (hw : w ∈ S) : (D w).Finite := by
      by_contra hinf
      exact missing ⟨w,hw.1,hw.2,hinf⟩
    apply inf ((fs.biUnion small).insert v |>.subset ?_)
    intro u hu
    by_cases same : u=v
    · exact Or.inl same
    · obtain ⟨w,edge,closer⟩ := closer_neighbor G conn (Ne.symm same)
      have tri1 : G.dist o u ≤ G.dist o w+G.dist w u := conn.dist_triangle
      have tri2 : G.dist o w ≤ G.dist o v+G.dist v w := conn.dist_triangle
      rw [dist_eq_one_iff_adj.mpr edge] at tri2
      change G.dist o u=G.dist o v+G.dist v u at hu
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨w,⟨edge,by omega⟩,by change G.dist o u=_; omega⟩)
  have start : (D o).Infinite := by
    have univ : D o=Set.univ := by ext u; simp [D]
    rw [univ]
    exact Set.infinite_univ
  let state := {v : V // (D v).Infinite}
  let go (v : state) : state := ⟨(next v v.property).choose,(next v v.property).choose_spec.2.2⟩
  let seq (n : ℕ) : state := Nat.rec (motive := fun _ => state) ⟨o,start⟩ (fun _ v => go v) n
  have adj (n : ℕ) : G.Adj (seq n).val (seq (n+1)).val := (next _ (seq n).property).choose_spec.1
  have dist (n : ℕ) : G.dist o (seq n).val=n := by
    induction n with
    | zero => exact G.dist_self
    | succ n ih => exact ((next _ (seq n).property).choose_spec.2.1).trans (congrArg (·+1) ih)
  exact ⟨⟨fun n => (seq n).val,fun i j h => (dist i).symm.trans ((congrArg (G.dist o) h).trans (dist j))⟩,
    rfl,adj,dist⟩

/-- Along a geodesic ray, a graph edge between two ray vertices joins consecutive indices. -/
theorem ray_chordless {V : Type*} (G : SimpleGraph V) (conn : G.Connected) (o : V) (r : ℕ ↪ V)
    (dist : ∀ n, G.dist o (r n)=n) {i j : ℕ} (edge : G.Adj (r i) (r j)) : i+1=j ∨ j+1=i := by
  have a : G.dist o (r j) ≤ G.dist o (r i)+G.dist (r i) (r j) := conn.dist_triangle
  have b : G.dist o (r i) ≤ G.dist o (r j)+G.dist (r j) (r i) := conn.dist_triangle
  rw [dist,dist,dist_eq_one_iff_adj.mpr edge] at a
  rw [dist,dist,dist_eq_one_iff_adj.mpr edge.symm] at b
  have ne : i≠j := fun eq => edge.ne (congrArg r eq)
  omega

/-- On each tail of each geodesic ray in a counterexample there is an external
neighbour whose edge to a ray vertex is absent one step later. -/
theorem escaping_neighbor {V : Type*} (G : SimpleGraph V) (conn : G.Connected)
    (none : ¬∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B)
    (o : V) (r : ℕ ↪ V) (path : ∀ n, G.Adj (r n) (r (n+1)))
    (dist : ∀ n, G.dist o (r n)=n) (N : ℕ) :
    ∃ n ≥ N, ∃ x ∉ Set.range r, G.Adj (r (n+1)) x ∧ ¬G.Adj (r (n+2)) x := by
  classical
  let tail : ℕ ↪ V := ⟨fun k => r (N+k),fun _ _ h => Nat.add_left_cancel (r.injective h)⟩
  have ts (i j : ℕ) (e : G.Adj (tail i) (tail j)) : i+1=j ∨ j+1=i := by
    have q := ray_chordless G conn o r dist (i:=N+i) (j:=N+j) e
    omega
  by_contra missing
  apply none (shift_ray G tail (fun n => path (N+n)) ?_ ?_)
  · intro i j e
    rcases ts i j e with h|h
    · subst j
      exact path (N+i+1)
    · subst i
      exact (path (N+j+1)).symm
  · intro n x out edge
    have outAll : x ∉ Set.range r := by
      rintro ⟨k,rfl⟩
      have q := ray_chordless G conn o r dist (i:=N+(n+1)) (j:=k) edge
      rcases q with h|h
      · exact out ⟨n+2,congrArg r (by omega)⟩
      · exact out ⟨n,congrArg r (by omega)⟩
    by_contra last
    exact missing ⟨N+n,by omega,x,outAll,edge,last⟩

theorem level_step {V : Type*} (G : SimpleGraph V) (conn : G.Connected)
    (o : V) {u v : V} (edge : G.Adj u v) : G.dist o v ≤ G.dist o u+1 := by
  have h : G.dist o v ≤ G.dist o u+G.dist u v := conn.dist_triangle
  simpa only [dist_eq_one_iff_adj.mpr edge] using h

/-- The chosen external vertices form an independent set, and each is adjacent
to exactly its own selected ray vertex among the selected sites. -/
theorem separated_teeth {V : Type*} (G : SimpleGraph V) (conn : G.Connected)
    (none : ¬∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B)
    (o : V) (r : ℕ ↪ V) (path : ∀ n, G.Adj (r n) (r (n+1)))
    (dist : ∀ n, G.dist o (r n)=n) :
    ∃ k : ℕ → ℕ, ∃ t : ℕ ↪ V, (∀ i, k i+6≤k (i+1)) ∧
      (∀ i, t i ∉ Set.range r ∧ ¬G.Adj (t i) (r (k i+2))) ∧
      (Pairwise fun i j => ¬G.Adj (t i) (t j)) ∧
      ∀ i j, G.Adj (t i) (r (k j+1)) ↔ i=j := by
  classical
  choose K bound X outside hit gone using escaping_neighbor G conn none o r path dist
  let L (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun _ l => K l+6) n
  let k (n : ℕ) := K (L n)
  let tooth (n : ℕ) := X (L n)
  have step (i : ℕ) : k i+6≤k (i+1) := bound (L (i+1))
  have mono : StrictMono k := strictMono_nat_of_lt_succ (fun i => by have := step i; omega)
  have gap {i j : ℕ} (lt : i<j) : k i+6≤k j := (step i).trans (mono.monotone lt)
  have edges (i : ℕ) : G.Adj (r (k i+1)) (tooth i) := hit (L i)
  have ranks (i : ℕ) : k i ≤ G.dist o (tooth i) ∧ G.dist o (tooth i) ≤ k i+2 := by
    have a := level_step G conn o (edges i)
    have b := level_step G conn o (edges i).symm
    rw [dist] at a b
    omega
  have far {i j : ℕ} (lt : i<j) : G.dist o (tooth i)+1<G.dist o (tooth j) := by
    have := gap lt
    have := ranks i
    have := ranks j
    omega
  have inj : Function.Injective tooth := by
    intro i j eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have h := far lt
      rw [eq] at h
      omega
    · have h := far gt
      rw [eq] at h
      omega
  refine ⟨k,⟨tooth,inj⟩,step,?_,?_,?_⟩
  · intro i
    exact ⟨outside (L i),fun e => gone (L i) e.symm⟩
  · intro i j ne edge
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (far lt).not_ge (level_step G conn o edge)
    · exact (far gt).not_ge (level_step G conn o edge.symm)
  · intro i j
    constructor
    · intro edge
      by_contra ne
      have a := level_step G conn o edge
      have b := level_step G conn o edge.symm
      rw [dist] at a b
      change G.dist o (tooth i) ≤ k j+1+1 at b
      change k j+1 ≤ G.dist o (tooth i)+1 at a
      have bounds := ranks i
      rcases lt_or_gt_of_ne ne with lt|gt
      · have := gap lt
        omega
      · have := gap gt
        omega
    · rintro rfl
      exact (edges i).symm

/-- Connected rayless graphs with a vertex of infinite degree, after the explicit
finite-cover and countable-clique classes have been settled. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∃ v, (G.neighborSet v).Infinite) →
    (¬∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))) →
    (¬∃ F : Finset V, ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- A locally finite counterexample must admit the displayed geodesic ray and
an independent family of external neighbours from every root. The selected
ray vertices and the neighbours form a matching. Each neighbour misses the
successor of its own selected vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) →
    (¬∃ F : Finset V, ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ o : V, ∃ r : ℕ ↪ V, r 0=o ∧ (∀ n, G.Adj (r n) (r (n+1))) ∧
      (∀ n, G.dist o (r n)=n) ∧
      ∃ k : ℕ → ℕ, ∃ t : ℕ ↪ V, (∀ i, k i+6≤k (i+1)) ∧
        (∀ i, t i ∉ Set.range r ∧ ¬G.Adj (t i) (r (k i+2))) ∧
        (Pairwise fun i j => ¬G.Adj (t i) (t j)) ∧
        (∀ i j, G.Adj (t i) (r (k j+1)) ↔ i=j)) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- In the remaining case with a vertex of infinite degree, every oriented ray
loses a chord or an external edge under the one-step translation. This also
applies after deleting any finite initial segment of the ray. -/
def H3 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∃ v, (G.neighborSet v).Infinite) →
    (∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))) →
    (¬∃ F : Finset V, ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ r : ℕ ↪ V, (∀ n, G.Adj (r n) (r (n+1))) →
      (∃ i j, G.Adj (r i) (r j) ∧ ¬G.Adj (r (i+1)) (r (j+1))) ∨
      (∃ i x, x ∉ Set.range r ∧ G.Adj (r (i+1)) x ∧ ¬G.Adj (r (i+2)) x)) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  classical
  intro one two three
  apply from_connected
  intro V _ _ G conn
  by_contra none
  have noCover : ¬∃ F : Finset V, ∀ u v, G.Adj u v → u ∈ F ∨ v ∈ F := by
    rintro ⟨F,hF⟩
    exact none (finite_cover G F hF)
  have noClique : ¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y) := by
    rintro ⟨C,hC,disj,cross⟩
    exact none (clique_model G C hC disj cross)
  by_cases lf : ∀ v, (G.neighborSet v).Finite
  · apply none (two V G conn lf noCover noClique ?_)
    intro o
    obtain ⟨r,first,path,dist⟩ := geodesic_ray G conn lf o
    exact ⟨r,first,path,dist,separated_teeth G conn none o r path dist⟩
  · have high : ∃ v, (G.neighborSet v).Infinite  := by
      obtain ⟨v,hv⟩ := not_forall.mp lf
      exact ⟨v,Set.not_finite.mp hv⟩
    by_cases ray : ∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))
    · apply none (three V G conn high ray noCover noClique ?_)
      intro r path
      by_contra missing
      apply none (shift_ray G r path ?_ ?_)
      · intro i j edge
        by_contra lost
        exact missing (Or.inl ⟨i,j,edge,lost⟩)
      · intro i x out edge
        by_contra lost
        exact missing (Or.inr ⟨i,x,out,edge,lost⟩)
    · exact none (one V G conn high ray noCover noClique)

theorem residual_equivalence :
    (type_of% @OMA.S_opg_seymours_self_minor_conjecture.main) ↔ H1 ∧ H2 ∧ H3 := by
  constructor
  · intro target
    exact ⟨fun V _ _ G _ _ _ _ _ => target V G,
      fun V _ _ G _ _ _ _ _ => target V G,
      fun V _ _ G _ _ _ _ _ _ => target V G⟩
  · rintro ⟨one,two,three⟩
    exact main one two three

end OMA.R_opg_seymours_self_minor_conjecture_R3
