import OMAStatements.S_mo_300026
import Mathlib

open OMA.S_mo_300026

private theorem lift_iff {V : Type*} [DecidableEq V] (A : V → V → Prop)
    (es : List (V × V)) (x y : V) (s : Finset (V × V)) :
    (∃ t, LabelWalk (Locked A) (x,s) es (y,t)) ↔
    LabelWalk (Arc A) x es y ∧ es.Pairwise (fun e f => e.swap ≠ f) ∧
      ∀ e ∈ es, e.swap ∉ s := by
  induction es generalizing x s with
  | nil =>
    constructor
    · rintro ⟨t,h⟩; cases h; simp [LabelWalk.nil]
    · rintro ⟨h,-⟩; cases h; exact ⟨s, LabelWalk.nil _⟩
  | cons e es ih =>
    constructor
    · rintro ⟨t,h⟩
      cases h with
      | cons h₁ h₂ =>
        obtain ⟨ha,hn,he⟩ := h₁
        obtain ⟨hw,hp,hs⟩ := (ih _ _).1 ⟨_,h₂⟩
        refine ⟨LabelWalk.cons ha hw,List.pairwise_cons.mpr ⟨?_,hp⟩,?_⟩
        · intro f hf eq
          have H := hs f hf
          rw [he] at H
          apply H
          simp [← eq]
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hn
          · have H := hs f hf
            rw [he] at H
            exact fun hh => H (Finset.mem_insert_of_mem hh)
    · rintro ⟨hw,hp,hs⟩
      cases hw with
      | cons ha hw =>
        obtain ⟨hne,hp⟩ := List.pairwise_cons.mp hp
        obtain ⟨t,ht⟩ := (ih _ (insert e s)).2 ⟨hw,hp,by
          intro f hf hh
          rcases Finset.mem_insert.mp hh with he | hmem
          · exact hne f hf (by rw [← he]; simp)
          · exact hs f (List.mem_cons_of_mem _ hf) hmem⟩
        exact ⟨t, LabelWalk.cons ⟨ha,hs e (by simp),rfl⟩ ht⟩

private theorem spec {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (t : V) (n : ℕ) (x : V) (s : Finset V) (l : List V) :
    l ∈ search A t n x s ↔ Walk A x l t ∧ l.length ≤ n ∧ l.Nodup ∧ ∀ z ∈ l, z ∉ s := by
  induction n generalizing x s l with
  | zero =>
    cases l <;> by_cases h : x = t <;> simp [search,Walk,h]
  | succ n ih =>
    cases l with
    | nil => by_cases h : x = t <;> simp [search,Walk,h]
    | cons y ys =>
      have he : (y::ys) ∈ search A t (n+1) x s ↔ A x y ∧ y ∉ s ∧ ys ∈ search A t n y (insert y s) := by
        by_cases h : x = t <;> simp [search,h, and_assoc]
      rw [he,ih]
      simp [Walk,List.nodup_cons, Finset.mem_insert]
      grind

theorem OMA.solution : type_of% @OMA.S_mo_300026.main := by
  intro V _ _ A _ sym w ws
  refine ⟨?_,?_,?_⟩
  · intro x y es
    simpa using lift_iff A es x y ∅
  · intro x y _ ha hn
    refine ⟨⟨ha,sym ha,rfl⟩,?_,?_⟩
    · simp [cost,ws y x]; linarith
    · intro b
      have aux (n : ℕ) : ∃ l, Walk A x l y ∧ cost w x l = w x y + n * (2*w x y) := by
        induction n with
        | zero => exact ⟨[y],⟨ha,rfl⟩,by simp [cost]⟩
        | succ n ih =>
          obtain ⟨l,hw,hc⟩ := ih
          exact ⟨y::x::l,⟨ha,sym ha,hw⟩,by simp only [cost,ws y x,hc,Nat.cast_succ]; ring⟩
      obtain ⟨n,hn'⟩ := exists_nat_gt ((w x y - b) / (-(2*w x y)))
      have hh := (div_lt_iff₀ (by linarith : 0 < -(2*w x y))).1 hn'
      obtain ⟨l,hw,hc⟩ := aux n
      exact ⟨l,hw,by rw [hc]; linarith⟩
  · intro x t
    dsimp only
    have H (l : List V) : l ∈ search A t (Fintype.card V) x {x} ↔ Walk A x l t ∧ (x::l).Nodup := by
      rw [spec,List.nodup_cons]
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hw,_,hn,h⟩; exact ⟨hw,fun hx => h x hx rfl,hn⟩
      · rintro ⟨hw,hx,hn⟩; exact ⟨hw,hn.length_le_card,hn,by rintro z hz rfl; exact hx hz⟩
    refine ⟨H,?_⟩
    rintro ⟨l,hl⟩
    obtain ⟨p,hp,hm⟩ := Finset.exists_min_image _ (cost w x) ⟨l,(H l).2 hl⟩
    exact ⟨p,hp,fun q hq hn => hm q ((H q).2 ⟨hq,hn⟩)⟩
