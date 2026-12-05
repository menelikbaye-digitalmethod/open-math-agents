import OMAStatements.S_mo_332658
import Mathlib

open OMA.S_mo_332658

private def cycleEdge (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

private instance : DecidableRel cycleEdge := fun i j => by unfold cycleEdge; infer_instance

private theorem cycle_out (i j : Fin 3) (h : i ≠ j) :
    cycleEdge i j ↔ ¬ cycleEdge j i :=
  (by decide : ∀ i j : Fin 3, i ≠ j → (cycleEdge i j ↔ ¬ cycleEdge j i)) i j h

private def tripleEdge {V : Type} (E : V → V → Prop) (x y : Fin 3 × V) : Prop :=
  cycleEdge x.1 y.1 ∨ (x.1 = y.1 ∧ E x.2 y.2)

private theorem triple_of_tournament {V : Type} {E : V → V → Prop}
    (h : Tournament E) : Tournament (tripleEdge E) := by
  constructor
  · intro x
    exact fun hx => hx.elim ((by decide : ∀ i : Fin 3, ¬ cycleEdge i i) x.1)
      (fun he => h.1 x.2 he.2)
  · intro x y hn
    by_cases he : x.1 = y.1
    · have hf : x.2 ≠ y.2 := fun hf => hn (Prod.ext he hf)
      have hi : ¬ cycleEdge x.1 y.1 := by rw [← he]; exact (by decide : ∀ i : Fin 3, ¬ cycleEdge i i) _
      have hj : ¬ cycleEdge y.1 x.1 := by rw [he]; exact (by decide : ∀ i : Fin 3, ¬ cycleEdge i i) _
      simpa [tripleEdge, he, hi, hj, (by decide : ∀ i : Fin 3, ¬ cycleEdge i i)] using h.2 _ _ hf
    · simpa [tripleEdge, he, Ne.symm he] using cycle_out _ _ he

private theorem triple_upper {V : Type} [DecidableEq V] {E : V → V → Prop}
    {s : Finset V} {v : V} (hs : Good E s) :
    ∃ t : Finset (Fin 3 × V), Good (tripleEdge E) t ∧ t.card = s.card + 1 := by
  let f : V ↪ Fin 3 × V := ⟨Prod.mk 0, fun x y h => congrArg Prod.snd h⟩
  let t := insert ((1 : Fin 3), v) (s.map f)
  have ht (i : Fin 3) (x : V) : (i,x) ∈ t ↔
      (i = 1 ∧ x = v) ∨ (i = 0 ∧ x ∈ s) := by
    rw [show (i,x) ∈ t ↔ (i,x) = (1,v) ∨ (i,x) ∈ s.map f from Finset.mem_insert]
    constructor
    · rintro (he | hm)
      · exact Or.inl (Prod.mk.inj he)
      · obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hm
        change (0,a) = (i,x) at he
        obtain ⟨hi,hx⟩ := Prod.mk.inj he
        exact Or.inr ⟨hi.symm, hx ▸ ha⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,hx⟩)
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i,x⟩ hx
    fin_cases i
    · have hn : x ∉ s := fun hm => hx ((ht _ _).2 (Or.inr ⟨rfl,hm⟩))
      obtain ⟨y,hy,he⟩ := hs.1 x hn
      exact ⟨(0,y), (ht _ _).2 (Or.inr ⟨rfl,hy⟩), Or.inr ⟨rfl,he⟩⟩
    · obtain ⟨y,hy⟩ := (s.nonempty_iff_ne_empty).2 (fun he => by
        subst s
        simpa using hs.1 v)
      exact ⟨(0,y), (ht _ _).2 (Or.inr ⟨rfl,hy⟩), Or.inl (show cycleEdge 0 1 by decide)⟩
    · exact ⟨(1,v), (ht _ _).2 (Or.inl ⟨rfl,rfl⟩), Or.inl (show cycleEdge 1 2 by decide)⟩
  · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy ⟨k,z⟩ hz hxy hyz
    rcases (ht i x).1 hx with ⟨rfl,rfl⟩ | ⟨rfl,hxs⟩ <;>
    rcases (ht j y).1 hy with ⟨rfl,rfl⟩ | ⟨rfl,hys⟩ <;>
    rcases (ht k z).1 hz with ⟨rfl,rfl⟩ | ⟨rfl,hzs⟩ <;>
    simp [tripleEdge, cycleEdge] at hxy hyz ⊢ <;>
    first | assumption | exact (hs.2 x hxs y hys z hzs hxy hyz)
  · have hn : ((1 : Fin 3),v) ∉ s.map f := by
      intro hm
      obtain ⟨x,_,he⟩ := Finset.mem_map.mp hm
      exact (show (0 : Fin 3) ≠ 1 by decide) (congrArg Prod.fst he)
    simp [t, hn]

private theorem triple_lower {V : Type} [DecidableEq V] {E : V → V → Prop}
    (v : V) {n : ℕ} (hl : ∀ s : Finset V, Good E s → n ≤ s.card)
    (t : Finset (Fin 3 × V)) (ht : Good (tripleEdge E) t) :
    n + 1 ≤ t.card := by
  let occ (i : Fin 3) : Prop := ∃ x, (i,x) ∈ t
  have hnot_all : ¬ (occ 0 ∧ occ 1 ∧ occ 2) := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
    have hh := ht.2 _ hx _ hy _ hz (Or.inl (show cycleEdge 0 1 by decide)) (Or.inl (show cycleEdge 1 2 by decide))
    simp [tripleEdge, cycleEdge] at hh
  have hcover (i : Fin 3) : occ i ∨ ∃ j, occ j ∧ cycleEdge j i := by
    by_cases hm : (i,v) ∈ t
    · exact Or.inl ⟨v,hm⟩
    · obtain ⟨⟨j,y⟩, hy, h⟩ := ht.1 _ hm
      rcases h with he | ⟨he,_⟩
      · exact Or.inr ⟨j,⟨y,hy⟩,he⟩
      · change j = i at he
        exact Or.inl ⟨y,he ▸ hy⟩
  classical
  have hselect : ∃ i j, occ i ∧ occ j ∧ i ≠ j ∧
      (∀ k, occ k → ¬ cycleEdge k i) := by
    have hfin (a : Fin 3 → Prop) :
        (¬ (a 0 ∧ a 1 ∧ a 2)) →
        (∀ i, a i ∨ ∃ j, a j ∧ cycleEdge j i) →
        ∃ i j, a i ∧ a j ∧ i ≠ j ∧
          (∀ k, a k → ¬ cycleEdge k i) := by
      intro hn hc
      have h0 := hc 0
      have h1 := hc 1
      have h2 := hc 2
      simp [cycleEdge] at h0 h1 h2
      simp [Fin.exists_fin_succ, Fin.forall_fin_succ, cycleEdge]
      tauto
    exact hfin occ hnot_all hcover
  obtain ⟨i,j,_,⟨v',hv'⟩,hij,hi⟩ := hselect
  let f : V ↪ Fin 3 × V := ⟨Prod.mk i, fun x y h => congrArg Prod.snd h⟩
  let s := (t.filter fun p => p.1 = i).image Prod.snd
  have hmem (x : V) : x ∈ s ↔ (i,x) ∈ t := by
    constructor
    · intro hx
      obtain ⟨⟨k,y⟩,hk,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
      rwa [← he]
    · intro hx
      exact Finset.mem_image.mpr ⟨(i,x), Finset.mem_filter.mpr ⟨hx,rfl⟩, rfl⟩
  have hcycle : ¬ cycleEdge i i := (by decide : ∀ i : Fin 3, ¬ cycleEdge i i) _
  have hs : Good E s := by
    constructor
    · intro x hx
      obtain ⟨⟨k,y⟩,hy,h⟩ := ht.1 (i,x) ((hmem x).not.mp hx)
      rcases h with h | ⟨rfl,h⟩
      · exact (hi k ⟨y,hy⟩ h).elim
      · exact ⟨y,(hmem y).2 hy,h⟩
    · intro x hx y hy z hz hxy hyz
      have h := ht.2 (i,x) ((hmem x).1 hx) (i,y) ((hmem y).1 hy)
        (i,z) ((hmem z).1 hz) (Or.inr ⟨rfl,hxy⟩) (Or.inr ⟨rfl,hyz⟩)
      exact h.elim (fun h => (hcycle h).elim) And.right
  have hnot : (j,v') ∉ s.map f := by
    intro hm
    obtain ⟨x,_,he⟩ := Finset.mem_map.mp hm
    exact hij (congrArg Prod.fst he)
  have hsub : insert (j,v') (s.map f) ⊆ t := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hv'
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hp
      exact (hmem x).1 hx
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hc
  exact Nat.add_le_add_right (hl _ hs) 1 |>.trans hc

theorem OMA.solution : type_of% @OMA.S_mo_332658.main := by
  classical
  have build : ∀ n : ℕ, ∃ (V : Type) (_ : Finite V) (E : V → V → Prop),
      Tournament E ∧ (∃ s : Finset V, Good E s ∧ s.card = n+1) ∧
        ∀ s : Finset V, Good E s → n+1 ≤ s.card := by
    intro n
    induction n with
    | zero =>
      refine ⟨Unit, inferInstance, fun _ _ => False, ⟨fun _ h => h, ?_⟩,
        ⟨{()}, ⟨?_, ?_⟩, by simp⟩, ?_⟩
      · rintro ⟨⟩ ⟨⟩ h
        exact (h rfl).elim
      · rintro ⟨⟩ hx
        exact (hx (by simp)).elim
      · intro _ _ _ _ _ _ h
        exact h.elim
      · intro s hs
        apply Finset.card_pos.mpr
        by_cases h : () ∈ s
        · exact ⟨(),h⟩
        · obtain ⟨x,hx,he⟩ := hs.1 () h
          exact ⟨x,hx⟩
    | succ n ih =>
      obtain ⟨V,hV,E,hE,⟨s,hs,hc⟩,hl⟩ := ih
      let : Finite V := hV
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
      refine ⟨Fin 3 × V, inferInstance, tripleEdge E, triple_of_tournament hE, ?_, ?_⟩
      · obtain ⟨t,ht,htc⟩ := triple_upper (v := v) hs
        exact ⟨t,ht,by omega⟩
      · intro t ht
        exact triple_lower v hl t ht
  intro k hk
  cases k with
  | zero => omega
  | succ n => exact build n