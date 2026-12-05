import OMAReductions.R_Erdos723_erdos_723_R1

/-!
Complete a collision-free array with `n - 1` columns by constructing two
additional columns from the graph of row pairs that agree in no column.
-/

namespace OMA.R_Erdos723_erdos_723_R1_H3_R2

private abbrev Row (n : ℕ) := Fin (n ^ 2)
private abbrev Array (n : ℕ) := Row n → Fin (n - 1) → Fin n

private def Separates {n : ℕ} (A : Array n) : Prop :=
  ∀ x y i j, i ≠ j → A x i = A y i → A x j = A y j → x = y

private def Adj {n : ℕ} (A : Array n) (x y : Row n) : Prop :=
  ∀ i, A x i ≠ A y i

private def Close {n : ℕ} (A : Array n) (x y : Row n) : Prop :=
  x = y ∨ Adj A x y

private noncomputable def line {n : ℕ} (A : Array n)
    (i : Fin (n - 1)) (s : Fin n) : Finset (Row n) := by
  classical
  exact Finset.univ.filter (fun x => A x i = s)

private noncomputable def nbr {n : ℕ} (A : Array n) (x : Row n) :
    Finset (Row n) := by
  classical
  exact Finset.univ.filter (Adj A x)

private noncomputable def near {n : ℕ} (A : Array n) (x y : Row n) :
    Finset (Row n) := by
  classical
  exact (nbr A x).filter (Close A y)

private def Foot {n : ℕ} (A : Array n) (T : Finset (Row n))
    (x p : Row n) : Prop :=
  p ∈ T ∧ (x = p ∨ x ∉ T ∧ Adj A x p)

private theorem card_parts {α : Type*} [DecidableEq α]
    {s t : Finset α} (ht : t ⊆ s) :
    t.card + (s \ t).card = s.card := by
  have hd : Disjoint t (s \ t) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 ha
  have he : t ∪ (s \ t) = s := by
    ext a
    constructor
    · intro ha
      exact (Finset.mem_union.mp ha).elim (fun h => ht h)
        (fun h => (Finset.mem_sdiff.mp h).1)
    · intro ha
      by_cases hb : a ∈ t
      · exact Finset.mem_union.mpr (Or.inl hb)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ha, hb⟩))
  rw [← Finset.card_union_of_disjoint hd, he]

private theorem card_constant_union {ι β : Type*} [DecidableEq β]
    (s : Finset ι) (t : ι → Finset β) (k : ℕ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (t i) (t j))
    (hc : ∀ i ∈ s, (t i).card = k) :
    (s.biUnion t).card = s.card * k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hii : i ∈ insert i s := by simp
      have hh : Disjoint (t i) (s.biUnion t) := by
        refine Finset.disjoint_left.mpr ?_
        intro b hb hs
        obtain ⟨j, hj, hjb⟩ := Finset.mem_biUnion.mp hs
        have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
        exact (Finset.disjoint_left.mp
          (hd i hii j (Finset.mem_insert.mpr (Or.inr hj)) hij)) hb hjb
      have hrec := ih
        (fun a ha b hb hab =>
          hd a (Finset.mem_insert.mpr (Or.inr ha))
            b (Finset.mem_insert.mpr (Or.inr hb)) hab)
        (fun a ha => hc a (Finset.mem_insert.mpr (Or.inr ha)))
      rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hh, hc i hii,
        hrec, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul] <;> omega

private theorem onto_of_equiv {α β : Type*} [Finite α] (e : α ≃ β)
    {f : α → β} (hf : Function.Injective f) : Function.Surjective f := by
  have hs : Function.Surjective (e.symm ∘ f) :=
    Finite.injective_iff_surjective.mp (e.symm.injective.comp hf)
  intro b
  obtain ⟨a, ha⟩ := hs (e.symm b)
  exact ⟨a, e.symm.injective ha⟩

section

variable {n : ℕ} {A : Array n}

@[simp] private theorem mem_line {i : Fin (n - 1)} {s : Fin n} {x : Row n} :
    x ∈ line A i s ↔ A x i = s := by
  classical
  simp [line]

@[simp] private theorem mem_nbr {x y : Row n} :
    y ∈ nbr A x ↔ Adj A x y := by
  classical
  simp [nbr]

@[simp] private theorem mem_near {x y z : Row n} :
    z ∈ near A x y ↔ Adj A x z ∧ Close A y z := by
  classical
  simp [near]

private theorem adj_symm {x y : Row n} (h : Adj A x y) : Adj A y x :=
  fun i => Ne.symm (h i)

private theorem close_symm {x y : Row n} (h : Close A x y) : Close A y x :=
  h.elim (fun e => Or.inl e.symm) (fun a => Or.inr (adj_symm a))

private theorem adj_ne (hn : 12 ≤ n) {x y : Row n} (h : Adj A x y) : x ≠ y := by
  intro e
  subst y
  exact h ⟨0, by omega⟩ rfl

private theorem projection (sep : Separates A) {i j : Fin (n - 1)}
    (hij : i ≠ j) (s t : Fin n) :
    ∃ x : Row n, A x i = s ∧ A x j = t := by
  classical
  let f (x : Row n) := (A x i, A x j)
  let e : Row n ≃ Fin n × Fin n :=
    Fintype.equivOfCardEq (by simp [Row, pow_two])
  have hf : Function.Injective f := by
    intro x y h
    exact sep x y i j hij (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨x, hx⟩ := onto_of_equiv e hf (s, t)
  exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩

private noncomputable def pick (sep : Separates A) {i j : Fin (n - 1)}
    (hij : i ≠ j) (s t : Fin n) : Row n :=
  Classical.choose (projection sep hij s t)

private theorem pick_spec (sep : Separates A) {i j : Fin (n - 1)}
    (hij : i ≠ j) (s t : Fin n) :
    A (pick sep hij s t) i = s ∧ A (pick sep hij s t) j = t :=
  Classical.choose_spec (projection sep hij s t)

private theorem line_card (hn : 12 ≤ n) (sep : Separates A)
    (i : Fin (n - 1)) (s : Fin n) : (line A i s).card = n := by
  classical
  obtain ⟨j, hij⟩ : ∃ j : Fin (n - 1), i ≠ j := by
    let a : Fin (n - 1) := ⟨0, by omega⟩
    let b : Fin (n - 1) := ⟨1, by omega⟩
    by_cases h : i = a
    · refine ⟨b, fun h' => ?_⟩
      have hv := congrArg Fin.val (h.symm.trans h')
      change (0 : ℕ) = 1 at hv
      omega
    · exact ⟨a, h⟩
  let e : Fin n ↪ Row n :=
    ⟨fun t => pick sep hij s t, by
      intro u v h
      exact (pick_spec sep hij s u).2.symm.trans
        ((congrArg (fun x => A x j) h).trans (pick_spec sep hij s v).2)⟩
  have he : Finset.univ.map e = line A i s := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_line]
    constructor
    · rintro ⟨t, rfl⟩
      exact (pick_spec sep hij s t).1
    · intro hx
      exact ⟨A x j, sep _ _ i j hij
        ((pick_spec sep hij s (A x j)).1.trans hx.symm)
        (pick_spec sep hij s (A x j)).2⟩
  simp [← he]

-- A line whose symbol differs from x's symbol contains two neighbors of x.
private theorem fiber_card (hn : 12 ≤ n) (sep : Separates A) (x : Row n)
    (i : Fin (n - 1)) (s : Fin n) (hs : s ≠ A x i) :
    (nbr A x ∩ line A i s).card = 2 := by
  classical
  let C : Finset (Fin (n - 1)) := Finset.univ.erase i
  have hne (j : ↥C) : i ≠ j.val := Ne.symm (Finset.mem_erase.mp j.property).1
  let f (j : ↥C) := pick sep (hne j) s (A x j.val)
  have hf (j : ↥C) : A (f j) i = s ∧ A (f j) j.val = A x j.val :=
    pick_spec sep (hne j) s (A x j.val)
  have hfi : Function.Injective f := by
    intro j k hjk
    apply Subtype.ext
    by_contra hj
    have hk : A (f j) k.val = A x k.val :=
      (congrArg (fun z => A z k.val) hjk).trans (hf k).2
    have he : f j = x := sep _ _ j.val k.val hj (hf j).2 hk
    exact hs ((hf j).1.symm.trans (congrArg (fun z => A z i) he))
  let e : ↥C ↪ Row n := ⟨f, hfi⟩
  have he : C.attach.map e = line A i s \ nbr A x := by
    ext z
    simp only [Finset.mem_map, Finset.mem_sdiff, mem_line, mem_nbr]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact ⟨(hf j).1, fun h => h j.val (hf j).2.symm⟩
    · rintro ⟨hz, hnot⟩
      obtain ⟨j, hj⟩ : ∃ j, A z j = A x j := by
        by_contra h
        exact hnot (fun j heq => h ⟨j, heq.symm⟩)
      have hji : j ≠ i := by
        intro h
        subst j
        exact hs (hz.symm.trans hj)
      let k : ↥C := ⟨j, by simp [C, hji]⟩
      exact ⟨k, Finset.mem_attach _ _, sep _ _ i j (hne k)
        ((hf k).1.trans hz.symm) ((hf k).2.trans hj.symm)⟩
  have hsub : nbr A x ∩ line A i s ⊆ line A i s :=
    fun _ hz => (Finset.mem_inter.mp hz).2
  have hd : line A i s \ (nbr A x ∩ line A i s) = line A i s \ nbr A x := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h := card_parts hsub
  rw [hd, ← he, Finset.card_map, Finset.card_attach, line_card hn sep] at h
  have hC : C.card = n - 1 - 1 := by
    simp [C, Finset.card_erase_of_mem (Finset.mem_univ i)]
  omega

private theorem degree (hn : 12 ≤ n) (sep : Separates A) (x : Row n) :
    (nbr A x).card = (n - 1) * 2 := by
  classical
  let i : Fin (n - 1) := ⟨0, by omega⟩
  let S : Finset (Fin n) := Finset.univ.erase (A x i)
  let T (s : Fin n) := nbr A x ∩ line A i s
  have he : S.biUnion T = nbr A x := by
    ext z
    simp only [T, Finset.mem_biUnion, Finset.mem_inter, mem_line, mem_nbr]
    constructor
    · rintro ⟨_, _, hz, _⟩
      exact hz
    · intro hz
      refine ⟨A z i, ?_, hz, rfl⟩
      simp [S, Ne.symm (hz i)]
  have hd (s : Fin n) (_ : s ∈ S) (t : Fin n) (_ : t ∈ S) (hst : s ≠ t) :
      Disjoint (T s) (T t) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hw
    exact hst ((mem_line.mp (Finset.mem_inter.mp hz).2).symm.trans
      (mem_line.mp (Finset.mem_inter.mp hw).2))
  have hc (s : Fin n) (hs : s ∈ S) : (T s).card = 2 :=
    fiber_card hn sep x i s (Finset.mem_erase.mp hs).1
  rw [← he, card_constant_union S T 2 hd hc]
  simp [S, Finset.card_erase_of_mem (Finset.mem_univ (A x i))]

private theorem near_count (hn : 12 ≤ n) (sep : Separates A) (x y : Row n)
    (S : Finset (Fin (n - 1))) (hS : ∀ i, i ∈ S ↔ A y i ≠ A x i)
    (k : ℕ)
    (hk : ∀ i ∈ S, ((nbr A x ∩ line A i (A y i)).erase y).card = k) :
    (near A x y).card + S.card * k = (n - 1) * 2 := by
  classical
  let D (i : Fin (n - 1)) := (nbr A x ∩ line A i (A y i)).erase y
  have he : S.biUnion D = nbr A x \ near A x y := by
    ext z
    simp only [D, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_inter,
      mem_line, Finset.mem_sdiff, mem_near, mem_nbr]
    constructor
    · rintro ⟨i, _, hzy, hxz, hz⟩
      refine ⟨hxz, fun h => ?_⟩
      exact h.2.elim (fun e => hzy e.symm) (fun a => a i hz.symm)
    · rintro ⟨hxz, hnot⟩
      have hzy : z ≠ y := fun e => hnot ⟨hxz, Or.inl e.symm⟩
      obtain ⟨i, hi⟩ : ∃ i, A z i = A y i := by
        by_contra h
        exact hnot ⟨hxz, Or.inr (fun i e => h ⟨i, e.symm⟩)⟩
      exact ⟨i, (hS i).mpr (fun e => hxz i (hi.trans e).symm), hzy, hxz, hi⟩
  have hd (i : Fin (n - 1)) (_ : i ∈ S) (j : Fin (n - 1)) (_ : j ∈ S)
      (hij : i ≠ j) : Disjoint (D i) (D j) := by
    apply Finset.disjoint_left.mpr
    simp only [D, Finset.mem_erase, Finset.mem_inter, mem_line, mem_nbr]
    intro z hi hj
    exact hi.1 (sep z y i j hij hi.2.2 hj.2.2)
  have hsub : near A x y ⊆ nbr A x :=
    fun _ hz => mem_nbr.mpr (mem_near.mp hz).1
  have h := card_parts hsub
  rw [← he, card_constant_union S D k hd hk, degree hn sep] at h
  exact h

private theorem near_adj (hn : 12 ≤ n) (sep : Separates A) {x y : Row n}
    (hxy : Adj A x y) : (near A x y).card = n - 1 := by
  classical
  have hS (i : Fin (n - 1)) :
      i ∈ (Finset.univ : Finset (Fin (n - 1))) ↔ A y i ≠ A x i := by
    simp [Ne.symm (hxy i)]
  have hk (i : Fin (n - 1)) :
      ((nbr A x ∩ line A i (A y i)).erase y).card = 1 := by
    have hy : y ∈ nbr A x ∩ line A i (A y i) :=
      Finset.mem_inter.mpr ⟨mem_nbr.mpr hxy, mem_line.mpr rfl⟩
    rw [Finset.card_erase_of_mem hy, fiber_card hn sep x i _ (Ne.symm (hxy i))]
  have h := near_count hn sep x y Finset.univ hS 1 (fun i _ => hk i)
  simp at h
  omega

private theorem near_nonadj (hn : 12 ≤ n) (sep : Separates A) {x y : Row n}
    (hxy : x ≠ y) (hnot : ¬ Adj A x y) : (near A x y).card = 2 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, A x i = A y i := by
    by_contra h
    exact hnot (fun i he => h ⟨i, he⟩)
  let S : Finset (Fin (n - 1)) := Finset.univ.erase i
  have hS (j : Fin (n - 1)) : j ∈ S ↔ A y j ≠ A x j := by
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hji hj
      exact hxy (sep x y j i hji hj.symm hi)
    · intro hj e
      subst j
      exact hj hi.symm
  have hk (j : Fin (n - 1)) (hj : j ∈ S) :
      ((nbr A x ∩ line A j (A y j)).erase y).card = 2 := by
    have hy : y ∉ nbr A x ∩ line A j (A y j) :=
      fun h => hnot (mem_nbr.mp (Finset.mem_inter.mp h).1)
    have he : (nbr A x ∩ line A j (A y j)).erase y = nbr A x ∩ line A j (A y j) := by
      ext z
      simp only [Finset.mem_erase]
      exact ⟨And.right, fun hz => ⟨fun e => hy (e ▸ hz), hz⟩⟩
    rw [he, fiber_card hn sep x j _ ((hS j).mp hj)]
  have hcard : S.card = n - 1 - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ i)]
  have h := near_count hn sep x y S hS 2 hk
  omega

private theorem near_overlap (hn : 12 ≤ n) (sep : Separates A)
    {x u v : Row n} (hu : Adj A x u) (hv : Adj A x v) (huv : ¬ Close A u v) :
    (near A x u ∩ near A x v).card ≤ 1 := by
  classical
  have hx : x ∈ near A u v :=
    mem_near.mpr ⟨adj_symm hu, Or.inr (adj_symm hv)⟩
  have hsub : near A x u ∩ near A x v ⊆ (near A u v).erase x := by
    intro z hz
    have hzu := mem_near.mp (Finset.mem_inter.mp hz).1
    have hzv := mem_near.mp (Finset.mem_inter.mp hz).2
    have huz : u ≠ z := by
      intro e
      subst z
      exact huv (close_symm hzv.2)
    have hvz : v ≠ z := by
      intro e
      subst z
      exact huv hzu.2
    exact Finset.mem_erase.mpr ⟨Ne.symm (adj_ne hn hzu.1),
      mem_near.mpr ⟨hzu.2.resolve_left huz, Or.inr (hzv.2.resolve_left hvz)⟩⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx,
    near_nonadj hn sep (fun e => huv (Or.inl e)) (fun a => huv (Or.inr a))] at h
  omega

private theorem no_three (hn : 12 ≤ n) (sep : Separates A) {x u v w : Row n}
    (hu : Adj A x u) (hv : Adj A x v) (hw : Adj A x w)
    (huv : ¬ Close A u v) (huw : ¬ Close A u w) (hvw : ¬ Close A v w) : False := by
  classical
  let C := near A x
  have hcu : (C u).card = n - 1 := near_adj hn sep hu
  have hcv : (C v).card = n - 1 := near_adj hn sep hv
  have hcw : (C w).card = n - 1 := near_adj hn sep hw
  have huv' : (C u ∩ C v).card ≤ 1 := near_overlap hn sep hu hv huv
  have huw' : (C u ∩ C w).card ≤ 1 := near_overlap hn sep hu hw huw
  have hvw' : (C v ∩ C w).card ≤ 1 := near_overlap hn sep hv hw hvw
  have hdistrib : (C u ∪ C v) ∩ C w = (C u ∩ C w) ∪ (C v ∩ C w) := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hsmall : ((C u ∪ C v) ∩ C w).card ≤ 2 := by
    rw [hdistrib]
    have h := Finset.card_union_add_card_inter (C u ∩ C w) (C v ∩ C w)
    omega
  have hsub : (C u ∪ C v) ∪ C w ⊆ nbr A x := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · exact mem_nbr.mpr (mem_near.mp hz).1
      · exact mem_nbr.mpr (mem_near.mp hz).1
    · exact mem_nbr.mpr (mem_near.mp hz).1
  have hcap := Finset.card_le_card hsub
  rw [degree hn sep] at hcap
  have hfirst := Finset.card_union_add_card_inter (C u) (C v)
  have hlast := Finset.card_union_add_card_inter (C u ∪ C v) (C w)
  omega

private theorem local_partition (hn : 12 ≤ n) (sep : Separates A)
    {x u v : Row n} (hu : Adj A x u) (hv : Adj A x v) (huv : ¬ Close A u v) :
    near A x u ∪ near A x v = nbr A x ∧ Disjoint (near A x u) (near A x v) := by
  classical
  have he : near A x u ∪ near A x v = nbr A x := by
    ext z
    simp only [Finset.mem_union, mem_near, mem_nbr]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hxz
      by_cases huz : Close A u z
      · exact Or.inl ⟨hxz, huz⟩
      · by_cases hvz : Close A v z
        · exact Or.inr ⟨hxz, hvz⟩
        · exact False.elim (no_three hn sep hu hv hxz huv huz hvz)
  have h := Finset.card_union_add_card_inter (near A x u) (near A x v)
  rw [he, degree hn sep, near_adj hn sep hu, near_adj hn sep hv] at h
  refine ⟨he, Finset.disjoint_left.mpr ?_⟩
  intro z hz hw
  have hp : 0 < (near A x u ∩ near A x v).card :=
    Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz, hw⟩⟩
  omega

private theorem local_trans (hn : 12 ≤ n) (sep : Separates A)
    {x u v w : Row n} (hu : Adj A x u) (hv : Adj A x v) (hw : Adj A x w)
    (huv : Close A u v) (hvw : Close A v w) : Close A u w := by
  classical
  by_contra h
  exact (Finset.disjoint_left.mp (local_partition hn sep hu hw h).2)
    (mem_near.mpr ⟨hv, huv⟩) (mem_near.mpr ⟨hv, close_symm hvw⟩)

private theorem common_close (hn : 12 ≤ n) (sep : Separates A)
    {x y p q : Row n} (hxy : Adj A x y)
    (hxp : Close A x p) (hyp : Close A y p)
    (hxq : Close A x q) (hyq : Close A y q) : Close A p q := by
  rcases hxp with e | hp
  · subst p
    exact hxq
  rcases hxq with e | hq
  · subst q
    exact close_symm (Or.inr hp)
  exact local_trans hn sep hp hxy hq (close_symm hyp) hyq

-- A row outside an n-point clique has exactly one neighbor on the clique.
private theorem foot_exists (hn : 12 ≤ n) (sep : Separates A)
    (T : Finset (Row n)) (hT : T.card = n)
    (hcl : ∀ a ∈ T, ∀ b ∈ T, Close A a b) (x : Row n) :
    ∃ p, Foot A T x p ∧ ∀ q, Foot A T x q → q = p := by
  classical
  by_cases hx : x ∈ T
  · refine ⟨x, ⟨hx, Or.inl rfl⟩, ?_⟩
    intro q hq
    exact hq.2.elim Eq.symm (fun h => False.elim (h.1 hx))
  let e : ↥T ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hT)
  have sur (i : Fin (n - 1)) : Function.Surjective (fun p : ↥T => A p.val i) := by
    apply onto_of_equiv e
    intro p q he
    apply Subtype.ext
    exact (hcl p.val p.property q.val q.property).resolve_right (fun h => h i he)
  let p (i : Fin (n - 1)) : ↥T := Classical.choose (sur i (A x i))
  have hp (i : Fin (n - 1)) : A (p i).val i = A x i :=
    Classical.choose_spec (sur i (A x i))
  have hpinj : Function.Injective p := by
    intro i j he
    by_contra hij
    have hj : A (p i).val j = A x j := by
      rw [he]
      exact hp j
    have hpx := sep (p i).val x i j hij (hp i) hj
    exact hx (hpx ▸ (p i).property)
  let emb : Fin (n - 1) ↪ Row n :=
    ⟨fun i => (p i).val, fun _ _ h => hpinj (Subtype.ext h)⟩
  let image := Finset.univ.map emb
  have hsub : image ⊆ T := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    exact (p i).property
  have hcard : (T \ image).card = 1 := by
    have h := card_parts hsub
    have hi : image.card = n - 1 := by simp [image]
    omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  have hmem (y : Row n) : y ∈ T \ image ↔ Foot A T x y := by
    rw [Finset.mem_sdiff]
    constructor
    · rintro ⟨hy, hnot⟩
      refine ⟨hy, Or.inr ⟨hx, ?_⟩⟩
      intro i hi
      have he : y = (p i).val := by
        by_contra hne
        exact ((hcl y hy _ (p i).property).resolve_left hne) i
          (hi.symm.trans (hp i).symm)
      exact hnot (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, he.symm⟩)
    · intro hy
      refine ⟨hy.1, ?_⟩
      rcases hy.2 with he | ⟨_, hxy⟩
      · exact False.elim (hx (he.symm ▸ hy.1))
      · intro h
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
        exact hxy i (hp i).symm
  refine ⟨q, (hmem q).mp (by rw [hq]; simp), ?_⟩
  intro y hy
  have h := (hmem y).mpr hy
  rw [hq] at h
  exact Finset.mem_singleton.mp h

private theorem foot_close {T : Finset (Row n)} {x p : Row n}
    (h : Foot A T x p) : Close A x p :=
  h.2.elim Or.inl (fun h' => Or.inr h'.2)

private theorem foot_fiber (hn : 12 ≤ n) (sep : Separates A)
    {T : Finset (Row n)} (hT : T.card = n)
    (hcl : ∀ a ∈ T, ∀ b ∈ T, Close A a b)
    {x y p : Row n} (hx : Foot A T x p) (hy : Foot A T y p) : Close A x y := by
  classical
  by_cases hex : x = p
  · subst x
    exact close_symm (foot_close hy)
  by_cases hey : y = p
  · subst y
    exact foot_close hx
  obtain ⟨r, hr, hrp⟩ : ∃ r ∈ T, r ≠ p := by
    by_contra h
    have hsub : T ⊆ {p} := by
      intro r hr
      apply Finset.mem_singleton.mpr
      by_contra he
      exact h ⟨r, hr, he⟩
    have hle : T.card ≤ 1 := by simpa using Finset.card_le_card hsub
    omega
  have hexcl (z : Row n) (hz : z ∉ T) (hzp : Adj A z p) : ¬ Close A r z := by
    intro h
    have hzr : Adj A z r := (close_symm h).resolve_left (fun e => hz (e.symm ▸ hr))
    obtain ⟨q, _, hq⟩ := foot_exists hn sep T hT hcl z
    exact hrp ((hq r ⟨hr, Or.inr ⟨hz, hzr⟩⟩).trans
      (hq p ⟨hx.1, Or.inr ⟨hz, hzp⟩⟩).symm)
  have hx' := hx.2.resolve_left hex
  have hy' := hy.2.resolve_left hey
  have hpr : Adj A p r := (hcl p hx.1 r hr).resolve_left (Ne.symm hrp)
  by_contra hxy
  exact no_three hn sep hpr (adj_symm hx'.2) (adj_symm hy'.2)
    (hexcl x hx'.1 hx'.2) (hexcl y hy'.1 hy'.2) hxy

private theorem complete (hn : 12 ≤ n) (sep : Separates A) :
    ∃ B : Row n → Fin (n + 1) → Fin n,
      ∀ x y i j, i ≠ j → B x i = B y i → B x j = B y j → x = y := by
  classical
  have hn0 : 0 < n := by omega
  let o : Row n := ⟨0, pow_pos hn0 2⟩
  obtain ⟨u, hu⟩ : ∃ u, Adj A o u := by
    have hp : 0 < (nbr A o).card := by
      rw [degree hn sep]
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hp
    exact ⟨u, mem_nbr.mp hu⟩
  obtain ⟨v, hv, huv⟩ : ∃ v, Adj A o v ∧ ¬ Close A u v := by
    by_contra h
    have hsub : nbr A o ⊆ near A o u := by
      intro z hz
      refine mem_near.mpr ⟨mem_nbr.mp hz, ?_⟩
      by_contra he
      exact h ⟨z, mem_nbr.mp hz, he⟩
    have hle := Finset.card_le_card hsub
    rw [degree hn sep, near_adj hn sep hu] at hle
    omega
  obtain ⟨hcover, hdisj⟩ := local_partition hn sep hu hv huv
  let W (s : Row n) := insert o (near A o s)
  have wcard (s : Row n) (hs : Adj A o s) : (W s).card = n := by
    have ho : o ∉ near A o s := fun h => adj_ne hn (mem_near.mp h).1 rfl
    simp only [W, Finset.card_insert_of_notMem ho, near_adj hn sep hs]
    omega
  have wclique (s : Row n) (hs : Adj A o s) :
      ∀ a ∈ W s, ∀ b ∈ W s, Close A a b := by
    intro a ha b hb
    change a ∈ insert o (near A o s) at ha
    change b ∈ insert o (near A o s) at hb
    rcases Finset.mem_insert.mp ha with ea | ha
    · subst a
      rcases Finset.mem_insert.mp hb with eb | hb
      · exact Or.inl eb.symm
      · exact Or.inr (mem_near.mp hb).1
    · rcases Finset.mem_insert.mp hb with eb | hb
      · subst b
        exact Or.inr (adj_symm (mem_near.mp ha).1)
      · exact local_trans hn sep (mem_near.mp ha).1 hs (mem_near.mp hb).1
          (close_symm (mem_near.mp ha).2) (mem_near.mp hb).2
  have cross {p q : Row n} (hp : p ∈ W u) (hq : q ∈ W v)
      (hpo : p ≠ o) (hqo : q ≠ o) : ¬ Close A p q := by
    intro h
    change p ∈ insert o (near A o u) at hp
    change q ∈ insert o (near A o v) at hq
    have hp' := mem_near.mp ((Finset.mem_insert.mp hp).resolve_left hpo)
    have hq' := (Finset.mem_insert.mp hq).resolve_left hqo
    have hqu : q ∈ near A o u := mem_near.mpr ⟨(mem_near.mp hq').1,
      local_trans hn sep hu hp'.1 (mem_near.mp hq').1 hp'.2 h⟩
    exact (Finset.disjoint_left.mp hdisj) hqu hq'
  have other {s t : Row n} (hc : near A o s ∪ near A o t = nbr A o)
      {x : Row n} (h : Foot A (W s) x o) : x ∈ W t := by
    change x ∈ insert o (near A o t)
    rcases h.2 with e | ha
    · exact Finset.mem_insert.mpr (Or.inl e)
    · have hx : x ∈ near A o s ∪ near A o t := by
        rw [hc]
        exact mem_nbr.mpr (adj_symm ha.2)
      rcases Finset.mem_union.mp hx with hx | hx
      · exact False.elim (ha.1 (Finset.mem_insert.mpr (Or.inr hx)))
      · exact Finset.mem_insert.mpr (Or.inr hx)
  let foot (s : Row n) (hs : Adj A o s) (x : Row n) :=
    Classical.choose (foot_exists hn sep (W s) (wcard s hs) (wclique s hs) x)
  have spec (s : Row n) (hs : Adj A o s) (x : Row n) :
      Foot A (W s) x (foot s hs x) :=
    (Classical.choose_spec
      (foot_exists hn sep (W s) (wcard s hs) (wclique s hs) x)).1
  have on_line (s : Row n) (hs : Adj A o s) {x : Row n} (hx : x ∈ W s) :
      foot s hs x = x :=
    (spec s hs x).2.elim Eq.symm (fun h => False.elim (h.1 hx))
  let label (s : Row n) (hs : Adj A o s) : ↥(W s) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simpa using wcard s hs)
  let extra (s : Row n) (hs : Adj A o s) (x : Row n) :=
    label s hs ⟨foot s hs x, (spec s hs x).1⟩
  have same (s : Row n) (hs : Adj A o s) {x y : Row n}
      (h : extra s hs x = extra s hs y) : foot s hs x = foot s hs y :=
    congrArg (fun t : ↥(W s) => t.val) ((label s hs).injective h)
  have old_new (s : Row n) (hs : Adj A o s) (x y : Row n) (i : Fin (n - 1))
      (hi : A x i = A y i) (he : extra s hs x = extra s hs y) : x = y := by
    have hy := spec s hs y
    rw [← same s hs he] at hy
    have hclose : Close A x y :=
      foot_fiber hn sep (wcard s hs) (wclique s hs) (spec s hs x) hy
    exact hclose.resolve_right (fun h => h i hi)
  have new_new (x y : Row n)
      (hU : extra u hu x = extra u hu y) (hV : extra v hv x = extra v hv y) :
      x = y := by
    by_contra hxy
    let p := foot u hu x
    let q := foot v hv x
    have hxp : Foot A (W u) x p := spec u hu x
    have hxq : Foot A (W v) x q := spec v hv x
    have hyp : Foot A (W u) y p := by
      change Foot A (W u) y (foot u hu x)
      rw [same u hu hU]
      exact spec u hu y
    have hyq : Foot A (W v) y q := by
      change Foot A (W v) y (foot v hv x)
      rw [same v hv hV]
      exact spec v hv y
    by_cases hpo : p = o
    · rw [hpo] at hxp hyp
      exact hxy ((on_line v hv (other hcover hxp)).symm.trans
        ((same v hv hV).trans (on_line v hv (other hcover hyp))))
    by_cases hqo : q = o
    · rw [hqo] at hxq hyq
      have hc : near A o v ∪ near A o u = nbr A o := by
        rw [Finset.union_comm, hcover]
      exact hxy ((on_line u hu (other hc hxq)).symm.trans
        ((same u hu hU).trans (on_line u hu (other hc hyq))))
    have hAdj : Adj A x y :=
      (foot_fiber hn sep (wcard u hu) (wclique u hu) hxp hyp).resolve_left hxy
    exact cross hxp.1 hxq.1 hpo hqo (common_close hn sep hAdj
      (foot_close hxp) (foot_close hyp) (foot_close hxq) (foot_close hyq))
  let B (x : Row n) (i : Fin (n - 1) ⊕ Bool) : Fin n :=
    match i with
    | Sum.inl j => A x j
    | Sum.inr false => extra u hu x
    | Sum.inr true => extra v hv x
  have hB (x y : Row n) (i j : Fin (n - 1) ⊕ Bool)
      (hij : i ≠ j) (hi : B x i = B y i) (hj : B x j = B y j) : x = y := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact sep x y i j (fun e => hij (congrArg Sum.inl e)) hi hj
      | inr j =>
        cases j with
        | false => exact old_new u hu x y i hi hj
        | true => exact old_new v hv x y i hi hj
    | inr i =>
      cases j with
      | inl j =>
        cases i with
        | false => exact old_new u hu x y j hj hi
        | true => exact old_new v hv x y j hj hi
      | inr j =>
        cases i <;> cases j
        · exact False.elim (hij rfl)
        · exact new_new x y hi hj
        · exact new_new x y hj hi
        · exact False.elim (hij rfl)
  let e : Fin (n + 1) ≃ (Fin (n - 1) ⊕ Bool) :=
    Fintype.equivOfCardEq (by simp <;> omega)
  exact ⟨fun x i => B x (e i), fun x y i j hij =>
    hB x y (e i) (e j) (fun h => hij (e.injective h))⟩

end

def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → ¬ IsPrimePow n → (n % 4 = 0 ∨ n % 4 = 3) →
    ∀ B : Fin (n ^ 2) → Fin (n + 1) → Fin n,
      ¬ (∀ x y i j, i ≠ j → B x i = B y i → B x j = B y j → x = y)

def H2 : Prop :=
  ∀ n : ℕ, 12 ≤ n → ¬ IsPrimePow n → (n % 4 = 1 ∨ n % 4 = 2) →
    (∃ a b : ℕ, n = a ^ 2 + b ^ 2) →
    ∀ B : Fin (n ^ 2) → Fin (n + 1) → Fin n,
      ¬ (∀ x y i j, i ≠ j → B x i = B y i → B x j = B y j → x = y)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_R1.H3 := by
  classical
  intro h03 h12 n hn hprime hsum A
  by_contra h
  have sep : Separates A := by
    intro x y i j hij hi hj
    by_contra hxy
    exact h ⟨x, y, i, j, hxy, hij, hi, hj⟩
  obtain ⟨B, hB⟩ := complete hn sep
  by_cases hr : n % 4 = 1 ∨ n % 4 = 2
  · exact h12 n hn hprime hr (hsum hr) B hB
  · have hr' : n % 4 = 0 ∨ n % 4 = 3 := by omega
    exact h03 n hn hprime hr' B hB

end OMA.R_Erdos723_erdos_723_R1_H3_R2
