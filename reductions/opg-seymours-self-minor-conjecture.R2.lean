import OMAStatements.S_opg_seymours_self_minor_conjecture

/-! Reduce Seymour's countable self-minor conjecture to connected graphs.
An infinite component can be treated in isolation. When every component is finite,
adjoin a universal apex. Its modeled branch must contain the actual apex, since a
connected branch in one finite component has only finitely many possible neighbors.
Removing that branch reflects properness, including the edge-deletion alternative.
References:
* A. Georgakopoulos, On better-quasi-ordering under graph minors, Corollary 1.2,
  https://arxiv.org/abs/2510.19285 (the rayless case).
* The source problem and the ordinary branch model are credited in the imported statement.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R2

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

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

/-- Every connected countably infinite graph without a ray has a proper self-minor.
The unrestricted rayless case is Georgakopoulos, Corollary 1.2, arXiv:2510.19285. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (¬ ∃ f : ℕ ↪ V, ∀ n, G.Adj (f n) (f (n+1))) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- The remaining case is connected and contains a ray. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∃ f : ℕ ↪ V, ∀ n, G.Adj (f n) (f (n+1))) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  classical
  intro h1 h2 V _ _ G
  have connectedCase (W : Type) [Countable W] [Infinite W] (F : SimpleGraph W)
      (hc : F.Connected) : ∃ B, IsSelfMinorModel F B ∧ IsProperModel F B := by
    by_cases hr : ∃ f : ℕ ↪ W, ∀ n, F.Adj (f n) (f (n+1))
    · exact h2 W F hc hr
    · exact h1 W F hc hr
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

end OMA.R_opg_seymours_self_minor_conjecture_R2
