import OMAStatements.S_oeis_a336532
import Mathlib

/-! The two conjectures of Omar E. Pol on the toothpick stained glass window.
The physical statement is by romechenko (Left to Solve #136013).
We determine the birth times of toothpick centres from the local growth rule.
The corresponding walls and escape paths certify the first enclosure of each
unit cell. A dyadic decomposition then counts both colours and connects the
pieces along their shared sides. Source: OEIS A336532. -/

namespace OpenMath.A336532.Quadrant

noncomputable section

abbrev Cell := ℤ × ℤ

def box (L : ℕ) : Finset Cell :=
  (Finset.Ico 0 ((L : ℤ) - 1)) ×ˢ (Finset.Ico 0 (L : ℤ))

theorem mem_box (L : ℕ) (x y : ℤ) :
    (x,y) ∈ box L ↔ 0 ≤ x ∧ x < (L : ℤ) - 1 ∧ 0 ≤ y ∧ y < L := by
  simp only [box, Finset.mem_product, Finset.mem_Ico]
  tauto

inductive Piece
  | old | upperLeft | upperRight | turned | south | west
  deriving DecidableEq

instance : Fintype Piece where
  elems := {.old,.upperLeft,.upperRight,.turned,.south,.west}
  complete := by intro i; cases i <;> simp

def domain (L : ℕ) : Piece → Finset Cell
  | .south | .west => (Finset.Ico 0 (L : ℤ)) ×ˢ {0}
  | _ => box L

def embed (L : ℕ) (j : Piece) (p : Cell) : Cell :=
  let l : ℤ := L
  match j with
  | .old => p
  | .upperLeft => (l - 1 - p.1, l + p.2)
  | .upperRight => (l + p.1, l + p.2)
  | .turned => (l - 1 + p.2, l - 1 - p.1)
  | .south => (l - 1 + p.1, p.2)
  | .west => (p.2, l + p.1)

theorem embed_injective (L : ℕ) (j : Piece) : Function.Injective (embed L j) := by
  rintro ⟨a,b⟩ ⟨u,v⟩ h
  cases j <;> simp [embed, Prod.mk.injEq] at h ⊢ <;> omega

def shade (c : Cell → Bool) (j : Piece) (p : Cell) : Bool :=
  match j with
  | .turned => !(c p)
  | .south => true
  | .west => false
  | _ => c p

def Copies (c : Cell → Bool) (L : ℕ) : Prop :=
  ∀ (j : Piece) (p : Cell), p ∈ domain L j → c (embed L j p) = shade c j p

theorem embed_box {L : ℕ} (hL : 2 ≤ L) (j : Piece) (p : Cell) (hp : p ∈ domain L j) :
    embed L j p ∈ box (2 * L) := by
  rcases p with ⟨x,y⟩
  cases j <;> simp [domain, embed, mem_box] at hp ⊢ <;> omega

theorem box_cover {L : ℕ} (_hL : 2 ≤ L) (p : Cell) (hp : p ∈ box (2 * L)) :
    ∃ (j : Piece) (u : Cell), u ∈ domain L j ∧ embed L j u = p := by
  rcases p with ⟨x,y⟩
  rw [mem_box] at hp
  push_cast at hp
  let l : ℤ := L
  by_cases hy : y < l
  · by_cases hx : x < l-1
    · exact ⟨.old, (x,y), (mem_box _ _ _).mpr (by dsimp [l] at *; omega), rfl⟩
    · by_cases hz : y = 0
      · refine ⟨.south, (x-l+1,0), ?_, ?_⟩ <;> simp [domain, embed, l] <;> omega
      · refine ⟨.turned, (l-1-y,x-l+1), ?_, ?_⟩
        all_goals simp [domain, embed, mem_box, l]
        all_goals dsimp [l] at *; omega
  · by_cases hx : x = 0
    · refine ⟨.west, (y-l,0), ?_, ?_⟩ <;> simp [domain, embed, l] <;> dsimp [l] at * <;> omega
    · by_cases hh : x < l
      · refine ⟨.upperLeft, (l-1-x,y-l), ?_, ?_⟩
        all_goals simp [domain, embed, mem_box, l]
        all_goals dsimp [l] at *; omega
      · refine ⟨.upperRight, (x-l,y-l), ?_, ?_⟩
        all_goals simp [domain, embed, mem_box, l]
        all_goals dsimp [l] at *; omega

theorem piece_unique {L : ℕ} (hL : 2 ≤ L) (i j : Piece) (p q : Cell)
    (hp : p ∈ domain L i) (hq : q ∈ domain L j) (he : embed L i p = embed L j q) : i = j := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  cases i <;> cases j <;> first | rfl | (simp [domain, embed, mem_box, Prod.mk.injEq] at *; omega)

def coloured (c : Cell → Bool) (L : ℕ) (b : Bool) : Finset Cell :=
  (box L).filter fun p => c p = b

def part (c : Cell → Bool) (L : ℕ) (b : Bool) (i : Piece) : Finset Cell :=
  (domain L i).filter fun p => shade c i p = b

theorem partition {L : ℕ} (hL : 2 ≤ L) {c : Cell → Bool} (hc : Copies c L) (b : Bool) :
    coloured c (2*L) b =
      Finset.univ.biUnion fun j => (part c L b j).image (embed L j) := by
  ext p
  simp only [coloured, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_image, part]
  constructor
  · rintro ⟨hp,hb⟩
    obtain ⟨j,u,hu,rfl⟩ := box_cover hL p hp
    exact ⟨j,u,⟨hu,(hc j u hu).symm.trans hb⟩,rfl⟩
  · rintro ⟨j,u,⟨hu,hb⟩,rfl⟩
    exact ⟨embed_box hL j u hu, (hc j u hu).trans hb⟩

private theorem counted {L : ℕ} (hL : 2 ≤ L) {c : Cell → Bool} (hc : Copies c L) (b : Bool) :
    (coloured c (2*L) b).card = ∑ j : Piece, (part c L b j).card := by
  rw [partition hL hc, Finset.card_biUnion]
  · simp only [Finset.card_image_of_injective _ (embed_injective _ _)]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hq
    exact hij (piece_unique hL i j u v (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 he.symm)

private theorem all_pieces : (Finset.univ : Finset Piece) =
    {.old,.upperLeft,.upperRight,.turned,.south,.west} := by decide

theorem equal_areas {L : ℕ} (hL : 2 ≤ L) {c : Cell → Bool} (hc : Copies c L)
    (ih : (coloured c L true).card = (coloured c L false).card) :
    (coloured c (2*L) true).card = (coloured c (2*L) false).card := by
  rw [counted hL hc, counted hL hc, all_pieces]
  simp [part, domain, shade, coloured] at ih ⊢
  omega

end

end OpenMath.A336532.Quadrant

namespace OpenMath.A336532.Quadrant

def Boundary (L : ℕ) (c : Cell → Bool) : Prop :=
  ∀ p ∈ box L, (p.2 = 0 → c p = true) ∧
    (p.2 = (L : ℤ) - 1 → c p = false) ∧
    (p.1 = 0 → c p = decide (p.2 = 0)) ∧
    (p.1 = (L : ℤ) - 2 → c p = decide (p.2 < (L : ℤ) - 1))

theorem boundary_step {L : ℕ} {c : Cell → Bool} (hL : 2 ≤ L) (hcopy : Copies c L)
    (ih : Boundary L c) : Boundary (2*L) c := by
  intro p hp
  obtain ⟨i,⟨x,y⟩,hi,rfl⟩ := box_cover hL p hp
  rw [hcopy i _ hi]
  have hb := ih (x,y)
  simp only [mem_box] at hb
  cases i <;> simp [domain, embed, shade, mem_box] at hi ⊢ <;> grind

end OpenMath.A336532.Quadrant

namespace OpenMath.A336532.Quadrant

def Next (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

def Trace (S : Set Cell) : Cell → Cell → Prop :=
  Relation.ReflTransGen fun p q => p ∈ S ∧ q ∈ S ∧ Next p q

def Connected (S : Set Cell) : Prop := ∀ p ∈ S, ∀ q ∈ S, Trace S p q

theorem Trace.map {S T : Set Cell} {p q : Cell} (hpq : Trace S p q) (f : Cell → Cell)
    (hS : ∀ u ∈ S, f u ∈ T) (hnext : ∀ u v, Next u v → Next (f u) (f v)) :
    Trace T (f p) (f q) := by
  induction hpq with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih ⟨hS _ step.1,hS _ step.2.1,hnext _ _ step.2.2⟩

theorem Trace.mono {S T : Set Cell} {p q : Cell} (h : Trace S p q) (hst : S ⊆ T) : Trace T p q :=
  h.map id (fun _ hp => hst hp) (fun _ _ hn => hn)

theorem next_symm {p q : Cell} (h : Next p q) : Next q p := by
  simp only [Next] at h ⊢
  tauto

theorem Trace.reverse {S : Set Cell} {p q : Cell} (h : Trace S p q) : Trace S q p := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .head ⟨hs.2.1,hs.1,next_symm hs.2.2⟩ ih

theorem Connected.merge {S T : Set Cell} (hs : Connected S) (ht : Connected T)
    {p q : Cell} (hp : p ∈ S) (hq : q ∈ T) (hx : Next p q) : Connected (S ∪ T) := by
  have hs' : ∀ a ∈ S, Trace (S ∪ T) a p := fun a ha => (hs _ ha _ hp).mono Set.subset_union_left
  have ht' : ∀ a ∈ T, Trace (S ∪ T) a q := fun a ha => (ht _ ha _ hq).mono Set.subset_union_right
  have edge : Trace (S ∪ T) p q := Relation.ReflTransGen.single ⟨Or.inl hp, Or.inr hq, hx⟩
  have all : ∀ a ∈ S ∪ T, Trace (S ∪ T) a p := by
    intro a ha
    rcases ha with ha|ha
    · exact hs' _ ha
    · exact (ht' _ ha).trans edge.reverse
  intro u hu v hv
  exact (all _ hu).trans (all _ hv).reverse

theorem Connected.image {S : Set Cell} (h : Connected S) (f : Cell → Cell)
    (hnext : ∀ u v, Next u v → Next (f u) (f v)) : Connected (f '' S) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  exact (h u hu v hv).map f (fun p hp => ⟨p,hp,rfl⟩) hnext

theorem embed_next (L : ℕ) (j : Piece) (u v : Cell) (h : Next u v) :
    Next (embed L j u) (embed L j v) := by
  rcases u with ⟨ux,uy⟩
  rcases v with ⟨vx,vy⟩
  cases j <;> simp [Next, embed] at * <;> omega

private theorem connected_line (L : ℕ) :
    Connected {p : Cell | 0 ≤ p.1 ∧ p.1 < L ∧ p.2 = 0} := by
  let S : Set Cell := {p | 0 ≤ p.1 ∧ p.1 < L ∧ p.2 = 0}
  have path : ∀ k : ℕ, k < L → Trace S (0,0) (k,0) := by
    intro k
    induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hk
      apply Relation.ReflTransGen.tail (ih (by omega))
      change (0 ≤ (k : ℤ) ∧ (k : ℤ) < ↑L ∧ (0:ℤ) = 0) ∧
        (0 ≤ ((k+1 : ℕ) : ℤ) ∧ ((k+1 : ℕ) : ℤ) < ↑L ∧ (0:ℤ) = 0) ∧ _
      simp [Next]; omega
  rintro ⟨x,y⟩ ⟨hx,hx',rfl⟩ ⟨u,v⟩ ⟨hu,hu',rfl⟩
  have px := path x.toNat (by omega)
  have pu := path u.toNat (by omega)
  have hh : Trace S ((x.toNat : ℤ),0) ((u.toNat : ℤ),0) := px.reverse.trans pu
  simpa only [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hu] using hh

def pieceSet (c : Cell → Bool) (L : ℕ) (b : Bool) (j : Piece) : Set Cell :=
  (embed L j) '' (↑(part c L b j) : Set Cell)

theorem connected_piece {L : ℕ} {c : Cell → Bool}
    (ih : ∀ b, Connected (↑(coloured c L b) : Set Cell)) (b : Bool) (j : Piece) :
    Connected (pieceSet c L b j) := by
  apply Connected.image _ _ (embed_next L j)
  have hempty : Connected (∅ : Set Cell) := by intro p hp; simp at hp
  have hline : Connected (↑((Finset.Ico 0 (L : ℤ)) ×ˢ ({0} : Finset ℤ)) : Set Cell) := by
    have he : (↑((Finset.Ico 0 (L : ℤ)) ×ˢ ({0} : Finset ℤ)) : Set Cell) =
        {p : Cell | 0 ≤ p.1 ∧ p.1 < L ∧ p.2 = 0} := by
      ext ⟨x,y⟩
      simp [and_assoc, eq_comm]
    rw [he]
    exact connected_line L
  cases j with
  | old | upperLeft | upperRight => exact ih b
  | turned =>
    cases b
    · simpa only [part, domain, shade, Bool.not_eq_false', coloured] using ih true
    · simpa only [part, domain, shade, Bool.not_eq_true', coloured] using ih false
  | south =>
    cases b
    · simpa [part, domain, shade] using hempty
    · simpa [part, domain, shade] using hline
  | west =>
    cases b
    · simpa [part, domain, shade] using hline
    · simpa [part, domain, shade] using hempty

def Meets (S T : Set Cell) : Prop := ∃ p ∈ S, ∃ q ∈ T, Next p q

private theorem merge_next {U S T : Set Cell} (hu : Connected U) (ht : Connected T)
    (hsub : S ⊆ U) (h : Meets S T) : Connected (U ∪ T) := by
  obtain ⟨p,hp,q,hq,hpq⟩ := h
  exact hu.merge ht (hsub hp) hq hpq

theorem chain_five {a b c d e : Set Cell} (ha : Connected a) (hb : Connected b)
    (hc : Connected c) (hd : Connected d) (he : Connected e) (hab : Meets a b)
    (hbc : Meets b c) (hcd : Meets c d) (hde : Meets d e) :
    Connected ((((a ∪ b) ∪ c) ∪ d) ∪ e) := by
  have ab := merge_next ha hb (Set.Subset.rfl) hab
  have abc := merge_next ab hc Set.subset_union_right hbc
  have abcd := merge_next abc hd Set.subset_union_right hcd
  exact merge_next abcd he Set.subset_union_right hde

theorem meet_of_sources {c : Cell → Bool} {L : ℕ} {b : Bool} {i j : Piece} (u v : Cell)
    (hu : u ∈ part c L b i) (hv : v ∈ part c L b j) (hn : Next (embed L i u) (embed L j v)) :
    Meets (pieceSet c L b i) (pieceSet c L b j) :=
  ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,hn⟩

end OpenMath.A336532.Quadrant

namespace OpenMath.A336532.Quadrant

private theorem boundary_marks {L : ℕ} {c : Cell → Bool} (hL : 2 ≤ L) (h : Boundary L c) :
    c (0,0) = true ∧ c ((L:ℤ)-2,0) = true ∧ c (0,(L:ℤ)-1) = false ∧
    c ((L:ℤ)-2,(L:ℤ)-1) = false ∧ c (0,1) = false := by
  have hb (x y : ℤ) := h (x,y)
  simp only [mem_box] at hb
  have a := hb 0 0 (by omega)
  have b := hb ((L:ℤ)-2) 0 (by omega)
  have d := hb 0 ((L:ℤ)-1) (by omega)
  have e := hb ((L:ℤ)-2) ((L:ℤ)-1) (by omega)
  have f := hb 0 1 (by omega)
  exact ⟨a.1 rfl, b.1 rfl, d.2.1 rfl, e.2.1 rfl, by simpa using f.2.2.1 rfl⟩

private theorem mem_partition {L : ℕ} {c : Cell → Bool} (hL : 2 ≤ L) (hc : Copies c L)
    (b : Bool) (p : Cell) : p ∈ coloured c (2*L) b ↔ ∃ i, p ∈ pieceSet c L b i := by
  rw [partition hL hc]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, pieceSet,
    Set.mem_image, Finset.mem_coe]

theorem connected_true_step {L : ℕ} {c : Cell → Bool} (hL : 2 ≤ L)
    (hc : Copies c L) (hb : Boundary L c) (ih : ∀ b, Connected (↑(coloured c L b) : Set Cell)) :
    Connected (↑(coloured c (2*L) true) : Set Cell) := by
  let l : ℤ := L
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := boundary_marks hL hb
  let P := pieceSet c L true
  have shape : (↑(coloured c (2*L) true) : Set Cell) = P .old ∪ P .south ∪ P .turned ∪ P .upperRight ∪ P .upperLeft := by
    ext p
    change (p ∈ coloured c (2*L) true) ↔ _
    rw [mem_partition hL hc]
    change (∃ i, p ∈ P i) ↔ ((((p ∈ P .old ∨ p ∈ P .south) ∨ p ∈ P .turned) ∨ p ∈ P .upperRight) ∨ p ∈ P .upperLeft)
    constructor
    · rintro ⟨i,hi⟩
      cases i with
      | old => exact Or.inl (Or.inl (Or.inl (Or.inl hi)))
      | upperLeft => exact Or.inr hi
      | upperRight => exact Or.inl (Or.inr hi)
      | turned => exact Or.inl (Or.inl (Or.inr hi))
      | south => exact Or.inl (Or.inl (Or.inl (Or.inr hi)))
      | west => simp [P, pieceSet, part, domain, shade] at hi
    · rintro ((((h|h)|h)|h)|h)
      · exact ⟨.old,h⟩
      · exact ⟨.south,h⟩
      · exact ⟨.turned,h⟩
      · exact ⟨.upperRight,h⟩
      · exact ⟨.upperLeft,h⟩
  rw [shape]
  apply chain_five (connected_piece ih _ _) (connected_piece ih _ _) (connected_piece ih _ _)
    (connected_piece ih _ _) (connected_piece ih _ _)
  · apply meet_of_sources (i := .old) (j := .south) (l-2,0) (0,0)
    · apply Finset.mem_filter.mpr
      constructor
      · change (l-2,0) ∈ box L
        rw [mem_box]
        try dsimp [l]
        omega
      · exact h₁
    · apply Finset.mem_filter.mpr
      constructor
      · change (0,0) ∈ (Finset.Ico 0 (L : ℤ)) ×ˢ ({0} : Finset ℤ)
        simp ; omega
      · rfl
    · simp [Next, embed, l]; omega
  · apply meet_of_sources (i := .south) (j := .turned) (l-1,0) (l-2,l-1)
    · apply Finset.mem_filter.mpr
      constructor
      · change (l-1,0) ∈ (Finset.Ico 0 (L : ℤ)) ×ˢ ({0} : Finset ℤ)
        simp [l]; omega
      · rfl
    · apply Finset.mem_filter.mpr
      constructor
      · change (l-2,l-1) ∈ box L
        rw [mem_box]
        try dsimp [l]
        omega
      · simp [shade, l, h₃]
    · simp [Next, embed, l]
  · apply meet_of_sources (i := .turned) (j := .upperRight) (0,1) (0,0)
    · apply Finset.mem_filter.mpr
      constructor
      · change (0,1) ∈ box L
        rw [mem_box]
        try dsimp [l]
        omega
      · simp [shade, h₄]
    · apply Finset.mem_filter.mpr
      constructor
      · change (0,0) ∈ box L
        rw [mem_box]
        try dsimp [l]
        omega
      · exact h₀
    · simp [Next, embed]
  · apply meet_of_sources (i := .upperRight) (j := .upperLeft) (0,0) (0,0)
    · apply Finset.mem_filter.mpr
      constructor
      · change (0,0) ∈ box L
        rw [mem_box]
        try dsimp [l]
        omega
      · exact h₀
    · apply Finset.mem_filter.mpr
      constructor
      · change (0,0) ∈ box L
        rw [mem_box]
        try dsimp [l]
        omega
      · exact h₀
    · simp [Next, embed]

theorem connected_false_step {L : ℕ} {c : Cell → Bool} (hL : 2 ≤ L)
    (hc : Copies c L) (hb : Boundary L c) (ih : ∀ b, Connected (↑(coloured c L b) : Set Cell)) :
    Connected (↑(coloured c (2*L) false) : Set Cell) := by
  let l : ℤ := L
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := boundary_marks hL hb
  let P := pieceSet c L false
  have shape : (↑(coloured c (2*L) false) : Set Cell) = P .turned ∪ P .old ∪ P .west ∪ P .upperLeft ∪ P .upperRight := by
    ext p
    change (p ∈ coloured c (2*L) false) ↔ _
    rw [mem_partition hL hc]
    change (∃ i, p ∈ P i) ↔ ((((p ∈ P .turned ∨ p ∈ P .old) ∨ p ∈ P .west) ∨ p ∈ P .upperLeft) ∨ p ∈ P .upperRight)
    constructor
    · rintro ⟨i,hi⟩
      cases i with
      | old => exact Or.inl (Or.inl (Or.inl (Or.inr hi)))
      | upperLeft => exact Or.inl (Or.inr hi)
      | upperRight => exact Or.inr hi
      | turned => exact Or.inl (Or.inl (Or.inl (Or.inl hi)))
      | south => simp [P, pieceSet, part, domain, shade] at hi
      | west => exact Or.inl (Or.inl (Or.inr hi))
    · rintro ((((h|h)|h)|h)|h)
      · exact ⟨.turned,h⟩
      · exact ⟨.old,h⟩
      · exact ⟨.west,h⟩
      · exact ⟨.upperLeft,h⟩
      · exact ⟨.upperRight,h⟩
  rw [shape]
  apply chain_five (connected_piece ih _ _) (connected_piece ih _ _) (connected_piece ih _ _)
    (connected_piece ih _ _) (connected_piece ih _ _)
  · apply meet_of_sources (i := .turned) (j := .old) (0,0) (l-2,l-1)
    · apply Finset.mem_filter.mpr
      constructor
      · change (0,0) ∈ box L
        rw [mem_box]
        try dsimp [l]
        omega
      · simp [shade, h₀]
    · apply Finset.mem_filter.mpr
      constructor
      · change (l-2,l-1) ∈ box L
        rw [mem_box]
        try dsimp [l]
        omega
      · exact h₃
    · simp [Next, embed, l]; omega
  · apply meet_of_sources (i := .old) (j := .west) (0,l-1) (0,0)
    · apply Finset.mem_filter.mpr
      constructor
      · change (0,l-1) ∈ box L
        rw [mem_box]
        try dsimp [l]
        omega
      · exact h₂
    · apply Finset.mem_filter.mpr
      constructor
      · change (0,0) ∈ (Finset.Ico 0 (L : ℤ)) ×ˢ ({0} : Finset ℤ)
        simp ; omega
      · rfl
    · simp [Next, embed, l]
  · apply meet_of_sources (i := .west) (j := .upperLeft) (l-1,0) (l-2,l-1)
    · apply Finset.mem_filter.mpr
      constructor
      · change (l-1,0) ∈ (Finset.Ico 0 (L : ℤ)) ×ˢ ({0} : Finset ℤ)
        simp [l]; omega
      · rfl
    · apply Finset.mem_filter.mpr
      constructor
      · change (l-2,l-1) ∈ box L
        rw [mem_box]
        try dsimp [l]
        omega
      · exact h₃
    · simp [Next, embed, l]
  · apply meet_of_sources (i := .upperLeft) (j := .upperRight) (0,1) (0,1)
    · apply Finset.mem_filter.mpr
      constructor
      · change (0,1) ∈ box L
        rw [mem_box]
        try dsimp [l]
        omega
      · exact h₄
    · apply Finset.mem_filter.mpr
      constructor
      · change (0,1) ∈ box L
        rw [mem_box]
        try dsimp [l]
        omega
      · exact h₄
    · simp [Next, embed]

end OpenMath.A336532.Quadrant

namespace OpenMath.A336532.Quadrant

private theorem box_two : box 2 = {(0,0),(0,1)} := by
  ext ⟨x,y⟩
  simp [mem_box, Prod.mk.injEq]
  omega

private theorem base_colour {c : Cell → Bool} (h₀ : c (0,0) = true) (h₁ : c (0,1) = false)
    (b : Bool) : coloured c 2 b = {(0,if b then 0 else 1)} := by
  ext p
  simp only [coloured, box_two, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  cases b <;> grind

structure Good (L : ℕ) (c : Cell → Bool) : Prop where
  balanced : (coloured c L true).card = (coloured c L false).card
  boundary : Boundary L c
  connected : ∀ b, Connected (↑(coloured c L b) : Set Cell)

theorem good_two {c : Cell → Bool} (h₀ : c (0,0) = true) (h₁ : c (0,1) = false) : Good 2 c := by
  constructor
  · simp [base_colour h₀ h₁]
  · intro p hp
    rw [box_two] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num [h₀,h₁]
  · intro b
    rw [base_colour h₀ h₁]
    rintro p hp q hq
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hp hq
    rw [hp,hq]
    exact .refl

theorem Good.double {L : ℕ} {c : Cell → Bool} (h : Good L c) (hL : 2 ≤ L)
    (hc : Copies c L) : Good (2*L) c := by
  refine ⟨equal_areas hL hc h.balanced, boundary_step hL hc h.boundary, ?_⟩
  intro b
  cases b
  · exact connected_false_step hL hc h.boundary h.connected
  · exact connected_true_step hL hc h.boundary h.connected

theorem good_at_dyadic {c : Cell → Bool} (h₀ : c (0,0) = true) (h₁ : c (0,1) = false)
    (hc : ∀ k : ℕ, Copies c (2 ^ (k+1))) (k : ℕ) : Good (2^(k+1)) c := by
  induction k with
  | zero => simpa using good_two h₀ h₁
  | succ k ih =>
    rw [pow_succ']
    apply ih.double _ (hc _)
    rw [pow_succ]
    have hp : 0 < 2^k := by positivity
    omega

end OpenMath.A336532.Quadrant

namespace OpenMath.A336532

open OMA.S_oeis_a336532

theorem toothpicks_mono : Monotone toothpicks := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => exact Set.empty_subset _
  | succ n => exact Set.subset_union_left

theorem cellGraph_antitone : Antitone cellGraph := by
  intro s t h c d adj
  obtain ⟨hne, hedge⟩ := adj
  have wall : ∀ {p q}, IsWall s p q → IsWall t p q := by
    rintro p q ⟨u, hu, rest⟩
    exact ⟨u, h hu, rest⟩
  have step : ∀ {p q}, CanStepForward t p q → CanStepForward s p q := by
    rintro p q (⟨hpos, hw⟩ | ⟨hpos, hw⟩)
    · exact Or.inl ⟨hpos, fun a => hw (wall a)⟩
    · exact Or.inr ⟨hpos, fun a => hw (wall a)⟩
  exact ⟨hne, hedge.imp (fun a => step a) (fun a => step a)⟩

theorem enclosed_mono {c : Point} {m n : ℕ} (h : m ≤ n) (hc : Enclosed m c) :
    Enclosed n c := by
  apply hc.subset
  intro d hd
  exact SimpleGraph.Reachable.mono (cellGraph_antitone (toothpicks_mono h)) hd

theorem first_enclosure_unique {c : Point} {i j : ℕ}
    (hprev : ¬ Enclosed i c) (hnow : Enclosed (i + 1) c)
    (gprev : ¬ Enclosed j c) (gnow : Enclosed (j + 1) c) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (gprev (enclosed_mono h hnow))
  · exact h
  · exact False.elim (hprev (enclosed_mono h gnow))

theorem coloured_at_first_enclosure {c : Point} {j n parity : ℕ}
    (hprev : ¬ Enclosed j c) (hnow : Enclosed (j + 1) c) :
    c ∈ colouredCells n parity ↔ j < n ∧ (j + 1) % 2 = parity := by
  constructor
  · rintro ⟨i, small, before, after, colour⟩
    obtain rfl := first_enclosure_unique hprev hnow before after
    exact ⟨small, colour⟩
  · rintro ⟨small, colour⟩
    exact ⟨j, small, hprev, hnow, colour⟩

end OpenMath.A336532

namespace OpenMath.A336532

open OMA.S_oeis_a336532

def cellsIn (left right bottom top : ℤ) : Set Point :=
  Set.Ico left right ×ˢ Set.Ico bottom top

/-- All four lattice sides of this axis-aligned rectangle are present. -/
def hasSides (T : Set Toothpick) (left right bottom top : ℤ) : Prop :=
  (∀ y, y ∈ Set.Ico bottom top →
    IsWall T (left,y) (left,y+1) ∧ IsWall T (right,y) (right,y+1)) ∧
  (∀ x, x ∈ Set.Ico left right →
    IsWall T (x,bottom) (x+1,bottom) ∧ IsWall T (x,top) (x+1,top))

theorem stays_inside {T : Set Toothpick} {l r b t : ℤ} (sides : hasSides T l r b t)
    {c d : Point} (hc : c ∈ cellsIn l r b t) (adj : (cellGraph T).Adj c d) :
    d ∈ cellsIn l r b t := by
  rcases c with ⟨x,y⟩
  rcases d with ⟨u,v⟩
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hc
  change (l ≤ u ∧ u < r) ∧ (b ≤ v ∧ v < t)
  rcases adj.2 with h | h
  · rcases h with ⟨he, hw⟩ | ⟨he,hw⟩
    · have hpos : u = x+1 ∧ v = y := by simpa using he
      obtain ⟨rfl,rfl⟩ := hpos
      have hstop : x+1 ≠ r := by
        intro eq
        apply hw
        simpa [eq] using (sides.1 _ ⟨hy,hy'⟩).2
      omega
    · have hpos : u = x ∧ v = y+1 := by simpa using he
      obtain ⟨rfl,rfl⟩ := hpos
      have hstop : y+1 ≠ t := by
        intro eq
        apply hw
        simpa [eq] using (sides.2 _ ⟨hx,hx'⟩).2
      omega
  · rcases h with ⟨he,hw⟩ | ⟨he,hw⟩
    · have hpos : x = u+1 ∧ y = v := by simpa using he
      obtain ⟨rfl,rfl⟩ := hpos
      have hstop : u+1 ≠ l := by
        intro eq
        apply hw
        simpa [eq] using (sides.1 _ ⟨hy,hy'⟩).1
      omega
    · have hpos : x = u ∧ y = v+1 := by simpa using he
      obtain ⟨rfl,rfl⟩ := hpos
      have hstop : v+1 ≠ b := by
        intro eq
        apply hw
        simpa [eq] using (sides.2 _ ⟨hx,hx'⟩).1
      omega

theorem enclosed_of_sides {n : ℕ} {l r b t : ℤ} {c : Point}
    (hc : c ∈ cellsIn l r b t) (sides : hasSides (toothpicks n) l r b t) :
    Enclosed n c := by
  apply ((Set.finite_Ico l r).prod (Set.finite_Ico b t)).subset
  intro d hd
  change d ∈ cellsIn l r b t
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp hd
  clear hd
  induction path with
  | refl => exact hc
  | tail _ step ih => exact stays_inside sides ih step

theorem not_enclosed_of_escape {n : ℕ} {c : Point} (ray : ℕ → Point)
    (injective : Function.Injective ray) (start : (cellGraph (toothpicks n)).Reachable c (ray 0))
    (step : ∀ k, (cellGraph (toothpicks n)).Adj (ray k) (ray (k+1))) : ¬ Enclosed n c := by
  intro bounded
  apply Set.infinite_range_of_injective injective
  apply bounded.subset
  rintro d ⟨k,rfl⟩
  induction k with
  | zero => exact start
  | succ k ih => exact ih.trans (step k).reachable

end OpenMath.A336532

namespace OpenMath.A336532

open OMA.S_oeis_a336532

/-- Signs reflect lattice vertices about either coordinate axis. -/
def coordinate (neg : Bool) (n : ℤ) : ℤ := if neg then -n else n

def vertex (f : Bool × Bool) (p : Point) : Point :=
  (coordinate f.1 p.1, coordinate f.2 p.2)

def tooth (f : Bool × Bool) (t : Toothpick) : Toothpick :=
  (vertex f t.1, t.2)

/-- Cell indices are lower left corners, so reflection reverses their offset. -/
def cell (f : Bool × Bool) (p : Point) : Point :=
  ((if f.1 then -p.1-1 else p.1), (if f.2 then -p.2-1 else p.2))

@[simp] theorem vertex_involutive (f : Bool × Bool) (p : Point) : vertex f (vertex f p) = p := by
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> simp [vertex, coordinate]

@[simp] theorem tooth_involutive (f : Bool × Bool) (t : Toothpick) : tooth f (tooth f t) = t := by
  simp [tooth]

@[simp] theorem cell_involutive (f : Bool × Bool) (p : Point) : cell f (cell f p) = p := by
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> simp [cell]

theorem endpoint_reflect (f : Bool × Bool) (t : Toothpick) (p : Point) :
    IsEndpoint (tooth f t) (vertex f p) ↔ IsEndpoint t p := by
  rcases f with ⟨a,b⟩
  rcases t with ⟨⟨x,y⟩,ori⟩
  rcases p with ⟨u,v⟩
  cases a <;> cases b <;> cases ori <;>
    simp [IsEndpoint, tooth, vertex, coordinate, axis, Prod.ext_iff] <;> omega

theorem touches_reflect (f : Bool × Bool) (t : Toothpick) (p : Point) :
    Touches (tooth f t) (vertex f p) ↔ Touches t p := by
  have inj : Function.Injective (vertex f) :=
    Function.LeftInverse.injective (vertex_involutive f)
  simp only [Touches, tooth, inj.eq_iff, ← endpoint_reflect f t p]

theorem reflect_grow {T : Set Toothpick} {f : Bool × Bool}
    (stable : ∀ t ∈ T, tooth f t ∈ T) : ∀ t ∈ grow T, tooth f t ∈ grow T := by
  rintro t (old | ⟨s, hs, endpt, ortho, only⟩)
  · exact Or.inl (stable t old)
  · refine Or.inr ⟨tooth f s, stable s hs, (endpoint_reflect f s t.1).2 endpt, ortho, ?_⟩
    intro u hu hit
    have first : Touches (tooth f u) t.1 := by
      apply (touches_reflect f (tooth f u) t.1).1
      change Touches u (vertex f t.1) at hit
      simpa only [tooth_involutive] using hit
    have eq := only (tooth f u) (stable u hu) first
    simpa only [tooth_involutive] using congrArg (tooth f) eq

theorem reflect_toothpicks (f : Bool × Bool) (n : ℕ) :
    ∀ t ∈ toothpicks n, tooth f t ∈ toothpicks n := by
  induction n with
  | zero => simp [toothpicks]
  | succ n ih =>
    cases n with
    | zero =>
      intro t ht
      obtain rfl : t = ((0,0),true) := ht
      rcases f with ⟨a,b⟩
      cases a <;> cases b <;> simp [toothpicks,tooth,vertex,coordinate]
    | succ n => exact reflect_grow ih

theorem wall_reflect (f : Bool × Bool) (n : ℕ) (a b : Point) :
    IsWall (toothpicks n) (vertex f a) (vertex f b) ↔ IsWall (toothpicks n) a b := by
  have one (p q : Point) (hw : IsWall (toothpicks n) p q) :
      IsWall (toothpicks n) (vertex f p) (vertex f q) := by
    obtain ⟨t,ht,h|h⟩ := hw
    · exact ⟨tooth f t,reflect_toothpicks f n t ht,Or.inl
        ⟨congrArg (vertex f) h.1, (endpoint_reflect f t q).2 h.2⟩⟩
    · exact ⟨tooth f t,reflect_toothpicks f n t ht,Or.inr
        ⟨congrArg (vertex f) h.1, (endpoint_reflect f t p).2 h.2⟩⟩
  exact ⟨fun h => by simpa only [vertex_involutive] using one _ _ h, one a b⟩

end OpenMath.A336532

namespace OpenMath.A336532.Quadrant

open OpenMath.A336532

noncomputable section

def whole (c : Cell → Bool) (L : ℕ) (b : Bool) : Finset Cell :=
  Finset.univ.biUnion fun f : Bool × Bool => (coloured c L b).image (cell f)

private theorem quadrant_unique {f g : Bool × Bool} {p q : Cell}
    (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) (hq : 0 ≤ q.1 ∧ 0 ≤ q.2) (h : cell f p = cell g q) : f = g := by
  rcases f with ⟨a,b⟩
  rcases g with ⟨d,e⟩
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  cases a <;> cases b <;> cases d <;> cases e <;>
    first | rfl | (simp [cell,Prod.mk.injEq] at *; omega)

theorem whole_card (c : Cell → Bool) (L : ℕ) (b : Bool) :
    (whole c L b).card = 4 * (coloured c L b).card := by
  rw [whole, Finset.card_biUnion]
  · simp only [Finset.card_image_of_injective _ (Function.LeftInverse.injective (cell_involutive _))]
    simp
  · intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hq
    rcases u with ⟨x,y⟩
    rcases v with ⟨a,b'⟩
    have hu' := (mem_box _ _ _).mp (Finset.mem_filter.mp hu).1
    have hv' := (mem_box _ _ _).mp (Finset.mem_filter.mp hv).1
    exact hne (quadrant_unique ⟨hu'.1,hu'.2.2.1⟩ ⟨hv'.1,hv'.2.2.1⟩ he.symm)

theorem cell_next (f : Bool × Bool) (p q : Cell) (h : Next p q) :
    Next (cell f p) (cell f q) := by
  rcases f with ⟨a,b⟩
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  cases a <;> cases b <;> simp [cell, Next] at * <;> omega

def reflected (c : Cell → Bool) (L : ℕ) (b sx sy : Bool) : Set Cell :=
  (cell (sx,sy)) '' (↑(coloured c L b) : Set Cell)

def half (c : Cell → Bool) (L : ℕ) (b sy : Bool) : Set Cell :=
  reflected c L b false sy ∪ reflected c L b true sy

theorem whole_halves (c : Cell → Bool) (L : ℕ) (b : Bool) :
    (↑(whole c L b) : Set Cell) = half c L b false ∪ half c L b true := by
  ext p
  change p ∈ Finset.univ.biUnion _ ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨⟨a,d⟩,q,hq,rfl⟩
    cases a <;> cases d
    · exact Or.inl (Or.inl ⟨q,hq,rfl⟩)
    · exact Or.inr (Or.inl ⟨q,hq,rfl⟩)
    · exact Or.inl (Or.inr ⟨q,hq,rfl⟩)
    · exact Or.inr (Or.inr ⟨q,hq,rfl⟩)
  · rintro ((⟨q,hq,rfl⟩|⟨q,hq,rfl⟩)|(⟨q,hq,rfl⟩|⟨q,hq,rfl⟩))
    · exact ⟨(false,false),q,hq,rfl⟩
    · exact ⟨(true,false),q,hq,rfl⟩
    · exact ⟨(false,true),q,hq,rfl⟩
    · exact ⟨(true,true),q,hq,rfl⟩

theorem half_connected {L : ℕ} {c : Cell → Bool} (hL : 2 ≤ L) (h : Good L c) (b sy : Bool) :
    Connected (half c L b sy) := by
  let t : ℤ := if b then 0 else 1
  have ht : (0,t) ∈ box L := by rw [mem_box]; cases b <;> simp [t] <;> omega
  have hm : (0,t) ∈ coloured c L b := by
    apply Finset.mem_filter.mpr
    refine ⟨ht,?_⟩
    have eq := (h.boundary _ ht).2.2.1 rfl
    cases b <;> simpa [t] using eq
  apply Connected.merge ((h.connected b).image _ (cell_next _)) ((h.connected b).image _ (cell_next _))
    (p := cell (false,sy) (0,t)) (q := cell (true,sy) (0,t))
  · exact ⟨_,hm,rfl⟩
  · exact ⟨_,hm,rfl⟩
  · cases sy <;> simp [Next,cell]

theorem odd_connected {L : ℕ} {c : Cell → Bool} (hL : 2 ≤ L) (h : Good L c) :
    Connected (↑(whole c L true) : Set Cell) := by
  rw [whole_halves]
  have hbox : (0,0) ∈ box L := (mem_box _ _ _).mpr (by omega)
  have hm : (0,0) ∈ coloured c L true := Finset.mem_filter.mpr ⟨hbox,(h.boundary _ hbox).1 rfl⟩
  apply Connected.merge (half_connected hL h true false) (half_connected hL h true true)
    (p := cell (false,false) (0,0)) (q := cell (false,true) (0,0))
  · exact Or.inl ⟨_,hm,rfl⟩
  · exact Or.inl ⟨_,hm,rfl⟩
  · norm_num [Next,cell]

theorem even_half_height {L : ℕ} {c : Cell → Bool} (h : Boundary L c) (sy : Bool)
    {p : Cell} (hp : p ∈ half c L false sy) : if sy then p.2 ≤ -2 else 1 ≤ p.2 := by
  have one (sx : Bool) (q : Cell) (hq : q ∈ coloured c L false) :
      if sy then (cell (sx,sy) q).2 ≤ -2 else 1 ≤ (cell (sx,sy) q).2 := by
    obtain ⟨hbox,hc⟩ := Finset.mem_filter.mp hq
    rcases q with ⟨x,y⟩
    have hb := (mem_box _ _ _).mp hbox
    have hy : y ≠ 0 := by
      intro hzero
      have := (h _ hbox).1 hzero
      grind
    cases sy <;> simp [cell] <;> omega
  rcases hp with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩ <;> exact one _ q hq

theorem even_marker {L : ℕ} {c : Cell → Bool} (hL : 2 ≤ L) (h : Boundary L c) (sy : Bool) :
    cell (false,sy) (0,1) ∈ half c L false sy := by
  have hbox : (0,1) ∈ box L := (mem_box _ _ _).mpr (by omega)
  have hv := (h _ hbox).2.2.1 rfl
  exact Or.inl ⟨(0,1),Finset.mem_filter.mpr ⟨hbox,by simpa using hv⟩,rfl⟩

end
end OpenMath.A336532.Quadrant

namespace OpenMath.A336532.Quadrant

open OMA.S_oeis_a336532 OpenMath.A336532

private abbrev graph (S : Set Cell) := (cellGraph ∅).induce S

theorem empty_graph_next (p q : Cell) : (cellGraph ∅).Adj p q ↔ Next p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp [cellGraph, CanStepForward, IsWall, Next, Prod.ext_iff]
  omega

theorem induced_reachable {S : Set Cell} {p q : Cell} (h : Trace S p q) (hp : p ∈ S) (hq : q ∈ S) :
    (graph S).Reachable ⟨p,hp⟩ ⟨q,hq⟩ := by
  induction h with
  | refl => exact .rfl
  | tail _ step ih =>
    refine (ih step.1).trans ?_
    apply SimpleGraph.Adj.reachable
    exact (empty_graph_next _ _).mpr step.2.2

theorem odd_components {L : ℕ} {c : Cell → Bool} (hL : 2 ≤ L) (h : Good L c) :
    Nat.card (graph (↑(whole c L true) : Set Cell)).ConnectedComponent = 1 := by
  let S := (↑(whole c L true) : Set Cell)
  have hbox : (0,0) ∈ box L := (mem_box _ _ _).mpr (by omega)
  have mark : cell (false,false) (0,0) ∈ S := by
    change _ ∈ (↑(whole c L true) : Set Cell)
    rw [whole_halves]
    exact Or.inl (Or.inl ⟨_,Finset.mem_filter.mpr ⟨hbox,(h.boundary _ hbox).1 rfl⟩,rfl⟩)
  let : Nonempty S := ⟨⟨_,mark⟩⟩
  have conn : (graph S).Preconnected := fun x y =>
    induced_reachable (odd_connected hL h x x.2 y y.2) x.2 y.2
  exact Nat.card_eq_one_iff_unique.mpr ⟨conn.subsingleton_connectedComponent,inferInstance⟩

private theorem card_two_of_split (U D : Set Cell) (hU : Connected U) (hD : Connected D)
    {u d : Cell} (hu : u ∈ U) (hd : d ∈ D) (up : ∀ p ∈ U, 1 ≤ p.2)
    (dn : ∀ p ∈ D, p.2 ≤ -2) : Nat.card (graph (U ∪ D)).ConnectedComponent = 2 := by
  let S := U ∪ D
  let u' : S := ⟨u,Or.inl hu⟩
  let d' : S := ⟨d,Or.inr hd⟩
  have sign_step {a b : S} (hab : (graph S).Adj a b) : 1 ≤ a.val.2 ↔ 1 ≤ b.val.2 := by
    have step : Next a.val b.val := (empty_graph_next a.val b.val).mp hab
    have bounds (q : S) : q.val.2 ≤ -2 ∨ 1 ≤ q.val.2 := by
      rcases q.2 with hq | hq
      · exact Or.inr (up _ hq)
      · exact Or.inl (dn _ hq)
    have ha := bounds a
    have hb := bounds b
    rcases step with ⟨_,h | h⟩ | ⟨h,_⟩ <;> omega
  have sign_path {a b : S} (p : (graph S).Reachable a b) : 1 ≤ a.val.2 ↔ 1 ≤ b.val.2 := by
    obtain hrt := (graph S).reachable_iff_reflTransGen a b |>.mp p
    clear p
    induction hrt with
    | refl => rfl
    | tail _ e ih => exact ih.trans (sign_step e)
  apply Nat.card_eq_two_iff.mpr
  refine ⟨(graph S).connectedComponentMk u', (graph S).connectedComponentMk d', ?_, ?_⟩
  · intro he
    have hsign := (sign_path (SimpleGraph.ConnectedComponent.exact he)).mp (up _ hu)
    change 1 ≤ d.2 at hsign
    have := dn _ hd
    omega
  · apply Set.eq_univ_iff_forall.mpr
    intro component
    refine SimpleGraph.ConnectedComponent.ind (G := graph S) (fun x => ?_) component
    rcases x.2 with hx|hx
    · left
      exact SimpleGraph.ConnectedComponent.sound
        (induced_reachable ((hU _ hx _ hu).mono Set.subset_union_left) x.2 u'.2)
    · right
      exact SimpleGraph.ConnectedComponent.sound
        (induced_reachable ((hD _ hx _ hd).mono Set.subset_union_right) x.2 d'.2)

theorem even_components {L : ℕ} {c : Cell → Bool} (hL : 2 ≤ L) (h : Good L c) :
    Nat.card (graph (↑(whole c L false) : Set Cell)).ConnectedComponent = 2 := by
  rw [whole_halves]
  apply card_two_of_split _ _ (half_connected hL h false false) (half_connected hL h false true)
    (even_marker hL h.boundary false) (even_marker hL h.boundary true)
  · exact fun _ hp => even_half_height h.boundary false hp
  · exact fun _ hp => even_half_height h.boundary true hp

end OpenMath.A336532.Quadrant

namespace OpenMath.A336532

open OMA.S_oeis_a336532

private theorem vertical_axis_of_two {t : Toothpick}
    (ht : t ∈ toothpicks 2) (vert : t.2 = true) : t.1.1 = 0 := by
  change t ∈ grow {((0,0),true)} at ht
  rcases ht with old | ⟨s, hs, _, orient, _⟩
  · obtain rfl : t = ((0,0),true) := old
    rfl
  · obtain rfl : s = ((0,0),true) := hs
    simp [vert] at orient

private theorem no_vertical_wall_off_axis {x y : ℤ} (hx : x ≠ 0) :
    ¬ IsWall (toothpicks 2) (x,y) (x,y+1) := by
  rintro ⟨⟨⟨u,v⟩, direction⟩, h, ends⟩
  cases direction with
  | false =>
    simp [IsEndpoint,axis,Prod.ext_iff] at ends
    omega
  | true =>
    have eq : u = 0 := vertical_axis_of_two h rfl
    simp [IsEndpoint,axis,Prod.ext_iff,eq] at ends
    omega

theorem no_enclosed_at_two (c : Point) : ¬ Enclosed 2 c := by
  rcases c with ⟨x,y⟩
  by_cases side : 0 ≤ x
  · apply not_enclosed_of_escape (fun k => (x+(k:ℤ),y))
    · intro a b eq
      simpa using congrArg Prod.fst eq
    · simp
    · intro k
      constructor
      · intro eq
        have := congrArg Prod.fst eq
        simp at this
      · left
        left
        refine ⟨by simp [add_assoc], ?_⟩
        simpa using (no_vertical_wall_off_axis (x := x + ((k+1:ℕ):ℤ)) (y := y) (by omega))
  · apply not_enclosed_of_escape (fun k => (x-(k:ℤ),y))
    · intro a b eq
      simpa using congrArg Prod.fst eq
    · simp
    · intro k
      constructor
      · intro eq
        have := congrArg Prod.fst eq
        simp at this
      · right
        left
        refine ⟨?_, ?_⟩
        · ext <;> simp [sub_eq_add_neg, add_assoc]
        · simpa using (no_vertical_wall_off_axis (x := x - (k:ℤ)) (y := y) (by omega))

theorem no_colours_up_to_two {n p : ℕ} (hn : n ≤ 2) :
    colouredCells n p = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro c ⟨j, hj, _, hw, _⟩
  exact no_enclosed_at_two c (enclosed_mono (by omega) hw)

end OpenMath.A336532

namespace OpenMath.A336532

open OMA.S_oeis_a336532

theorem wall_swap (T : Set Toothpick) (a b : Point) : IsWall T a b ↔ IsWall T b a := by
  constructor <;> rintro ⟨t, ht, h⟩ <;> exact ⟨t, ht, h.symm⟩

theorem adj_east (T : Set Toothpick) (x y : ℤ) :
    (cellGraph T).Adj (x,y) (x+1,y) ↔ ¬ IsWall T (x+1,y) (x+1,y+1) := by
  simp [cellGraph,CanStepForward,Prod.ext_iff,add_assoc]

theorem adj_north (T : Set Toothpick) (x y : ℤ) :
    (cellGraph T).Adj (x,y) (x,y+1) ↔ ¬ IsWall T (x,y+1) (x+1,y+1) := by
  simp [cellGraph,CanStepForward,Prod.ext_iff,add_assoc]



theorem reflect_east (f : Bool × Bool) (n : ℕ) (x y : ℤ)
    (ha : (cellGraph (toothpicks n)).Adj (x,y) (x+1,y)) :
    (cellGraph (toothpicks n)).Adj (cell f (x,y)) (cell f (x+1,y)) := by
  have hw := (adj_east _ x y).1 ha
  have reflected := fun h => hw ((wall_reflect f n (x+1,y) (x+1,y+1)).1 h)
  rcases f with ⟨a,b⟩
  cases a <;> cases b
  · simpa [cell] using ha
  · apply (adj_east _ x (-y-1)).2
    rw [wall_swap]
    simpa [vertex,coordinate,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using reflected
  · apply SimpleGraph.Adj.symm
    convert (adj_east _ (-(x+1)-1) y).2 _ using 1 <;> try (simp [cell,sub_eq_add_neg,add_comm,add_left_comm]; done)
    simpa [vertex,coordinate,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using reflected
  · apply SimpleGraph.Adj.symm
    convert (adj_east _ (-(x+1)-1) (-y-1)).2 _ using 1 <;> try (simp [cell,sub_eq_add_neg,add_comm,add_left_comm]; done)
    rw [wall_swap]
    simpa [vertex,coordinate,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using reflected

theorem reflect_north (f : Bool × Bool) (n : ℕ) (x y : ℤ)
    (ha : (cellGraph (toothpicks n)).Adj (x,y) (x,y+1)) :
    (cellGraph (toothpicks n)).Adj (cell f (x,y)) (cell f (x,y+1)) := by
  have hw := (adj_north _ x y).1 ha
  have reflected := fun h => hw ((wall_reflect f n (x,y+1) (x+1,y+1)).1 h)
  rcases f with ⟨a,b⟩
  cases a <;> cases b
  · simpa [cell] using ha
  · apply SimpleGraph.Adj.symm
    convert (adj_north _ x (-(y+1)-1)).2 _ using 1 <;> try (simp [cell,sub_eq_add_neg,add_comm,add_left_comm]; done)
    simpa [vertex,coordinate,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using reflected
  · apply (adj_north _ (-x-1) y).2
    rw [wall_swap]
    simpa [vertex,coordinate,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using reflected
  · apply SimpleGraph.Adj.symm
    convert (adj_north _ (-x-1) (-(y+1)-1)).2 _ using 1 <;> try (simp [cell,sub_eq_add_neg,add_comm,add_left_comm]; done)
    rw [wall_swap]
    simpa [vertex,coordinate,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using reflected



theorem reflect_adj (f : Bool × Bool) (n : ℕ) {p q : Point}
    (h : (cellGraph (toothpicks n)).Adj p q) :
    (cellGraph (toothpicks n)).Adj (cell f p) (cell f q) := by
  have forward {a b : Point} (edge : CanStepForward (toothpicks n) a b)
      (adj : (cellGraph (toothpicks n)).Adj a b) :
      (cellGraph (toothpicks n)).Adj (cell f a) (cell f b) := by
    rcases a with ⟨x,y⟩
    rcases edge with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · simpa using reflect_east f n x y (by simpa using adj)
    · simpa using reflect_north f n x y (by simpa using adj)
  rcases h.2 with a | a
  · exact forward a h
  · exact (forward a h.symm).symm

def mirrorHom (f : Bool × Bool) (n : ℕ) : cellGraph (toothpicks n) →g cellGraph (toothpicks n) where
  toFun := cell f
  map_rel' := reflect_adj f n

theorem reflected_reachable (f : Bool × Bool) {n : ℕ} {a b : Point} :
    (cellGraph (toothpicks n)).Reachable (cell f a) (cell f b) ↔
    (cellGraph (toothpicks n)).Reachable a b := by
  have go {c d : Point} (h : (cellGraph (toothpicks n)).Reachable c d) :
      (cellGraph (toothpicks n)).Reachable (cell f c) (cell f d) :=
    h.map (mirrorHom f n)
  exact ⟨fun h => by simpa only [cell_involutive] using go h, go⟩

theorem reflected_enclosed (f : Bool × Bool) (n : ℕ) (c : Point) :
    Enclosed n (cell f c) ↔ Enclosed n c := by
  have one {p : Point} (h : Enclosed n p) : Enclosed n (cell f p) := by
    apply (h.image (cell f)).subset
    intro q hq
    change (cellGraph (toothpicks n)).Reachable (cell f p) q at hq
    refine ⟨cell f q, ?_, cell_involutive f q⟩
    apply (reflected_reachable f).1
    simpa only [cell_involutive] using hq
  exact ⟨fun h => by simpa only [cell_involutive] using one h, one⟩

theorem coloured_at_reflection (f : Bool × Bool) (n parity : ℕ) (c : Point) :
    cell f c ∈ colouredCells n parity ↔ c ∈ colouredCells n parity := by
  change (∃ j < n, ¬ Enclosed j (cell f c) ∧ Enclosed (j+1) (cell f c) ∧ _) ↔ _
  simp only [reflected_enclosed]
  rfl

end OpenMath.A336532

namespace OpenMath.A336532.Quadrant

open OpenMath.A336532 OMA.S_oeis_a336532

/-- The physical growth input needed on the nonnegative quadrant at the dyadic windows. -/
def Models (c : Cell → Bool) : Prop :=
  ∀ (k : ℕ) (b : Bool) (p : Cell), 0 ≤ p.1 → 0 ≤ p.2 →
    (p ∈ colouredCells (2 ^ (k + 2)) b.toNat ↔ p ∈ coloured c (2 ^ (k + 1)) b)

private theorem positive_copy (p : Cell) :
    ∃ (f : Bool × Bool) (q : Cell), 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ cell f q = p := by
  rcases p with ⟨x,y⟩
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · exact ⟨(false,false),(x,y),hx,hy,rfl⟩
  · exact ⟨(false,true),(x,-y-1),hx,by omega,by simp [cell]⟩
  · exact ⟨(true,false),(-x-1,y),by omega,hy,by simp [cell]⟩
  · exact ⟨(true,true),(-x-1,-y-1),by omega,by omega,by simp [cell]⟩

theorem models_full {c : Cell → Bool} (h : Models c) (k : ℕ) (b : Bool) :
    colouredCells (2^(k+2)) b.toNat = (↑(whole c (2^(k+1)) b) : Set Cell) := by
  ext p
  change p ∈ colouredCells _ _ ↔ p ∈ Finset.univ.biUnion _
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · obtain ⟨f,q,hx,hy,rfl⟩ := positive_copy p
    intro hp
    exact ⟨f,q,(h k b q hx hy).mp ((coloured_at_reflection f _ _ q).mp hp),rfl⟩
  · rintro ⟨f,⟨x,y⟩,hq,rfl⟩
    have boxq := (mem_box _ _ _).mp (Finset.mem_filter.mp hq).1
    exact (coloured_at_reflection f _ _ _).mpr ((h k b _ boxq.1 boxq.2.2.1).mpr hq)

theorem main_of_quadrant {c : Cell → Bool} (h₀ : c (0,0) = true) (h₁ : c (0,1) = false)
    (copies : ∀ k : ℕ, Copies c (2^(k+1))) (model : Models c) :
    (∀ k : ℕ, (colouredCells (2^k) 1).ncard = (colouredCells (2^k) 0).ncard) ∧
    (∀ k : ℕ, 2 ≤ k → Nat.card (colourGraph (2^k) 1).ConnectedComponent = 1 ∧
      Nat.card (colourGraph (2^k) 0).ConnectedComponent = 2) := by
  have good := good_at_dyadic h₀ h₁ copies
  constructor
  · intro k
    cases k with
    | zero => rw [no_colours_up_to_two (p := 1) (show 2^0 ≤ 2 by decide),
        no_colours_up_to_two (p := 0) (show 2^0 ≤ 2 by decide)]
    | succ k =>
      cases k with
      | zero => rw [no_colours_up_to_two (p := 1) (show 2^1 ≤ 2 by decide),
          no_colours_up_to_two (p := 0) (show 2^1 ≤ 2 by decide)]
      | succ k =>
        change (colouredCells (2^(k+2)) true.toNat).ncard = (colouredCells (2^(k+2)) false.toNat).ncard
        rw [models_full model k true, models_full model k false, Set.ncard_coe_finset, Set.ncard_coe_finset,
          whole_card, whole_card, (good k).balanced]
  · intro k hk
    obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    have hL : 2 ≤ 2 ^ (j+1) := by
      rw [pow_succ]
      have hpos : 0 < 2^j := by positivity
      omega
    change Nat.card ((cellGraph ∅).induce (colouredCells (2^(j+2)) true.toNat)).ConnectedComponent = 1 ∧
      Nat.card ((cellGraph ∅).induce (colouredCells (2^(j+2)) false.toNat)).ConnectedComponent = 2
    rw [models_full model, models_full model]
    exact ⟨odd_components hL (good j), even_components hL (good j)⟩

end OpenMath.A336532.Quadrant

namespace OpenMath.A336532.CellTiles

open Quadrant

abbrev side (k : ℕ) : ℕ := 2^(k+1)

def base (x y : ℤ) : ℕ :=
  if x=0 ∧ y=0 then 3 else if x=0 ∧ y=1 then 4 else 0

/-- First-enclosure times of unit cells, indexed by their lower left corner. -/
def expand (l : ℕ) (q : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ :=
  let L : ℤ := l
  if x<0 ∨ y<0 ∨ 2*L-1≤x ∨ 2*L≤y then 0
  else if y<L then
    if x<L-1 then q x y
    else if y=0 then 4*l-1
    else 2*l-1 + q (L-1-y) (x-L+1)
  else if x=0 then 4*l
  else if x<L then 2*l + q (L-1-x) (y-L)
  else 2*l + q (x-L) (y-L)

def clock : ℕ → ℤ → ℤ → ℕ
  | 0 => base
  | k+1 => expand (side k) (clock k)

def reflect (z : ℤ) : ℤ := if 0≤z then z else -z-1

def level (x y : ℤ) : ℕ := (max (x.toNat+1) y.toNat).size

def birth (x y : ℤ) : ℕ :=
  let u := reflect x
  let v := reflect y
  clock (level u v) u v

theorem side_succ (k : ℕ) : side (k+1) = 2*side k := pow_succ' .. 

theorem side_ge (k : ℕ) : 2 ≤ side k := by
  rw [side, pow_succ']
  have := Nat.one_le_two_pow (n:=k)
  omega

def pieceTime (l : ℕ) (j : Piece) (t : ℕ) : ℕ :=
  match j with
  | .old => t
  | .upperLeft | .upperRight => 2*l+t
  | .turned => 2*l-1+t
  | .south => 4*l-1
  | .west => 4*l

theorem expand_embed {l : ℕ} (hl : 2 ≤ l) (q : ℤ → ℤ → ℕ)
    (j : Piece) (p : Cell) (hp : p ∈ domain l j) :
    expand l q (embed l j p).1 (embed l j p).2 = pieceTime l j (q p.1 p.2) := by
  obtain ⟨x,y⟩ := p
  cases j <;> simp [domain, mem_box] at hp <;>
    dsimp only [embed, pieceTime, expand, Prod.fst, Prod.snd] <;>
    split_ifs <;> first | rfl | omega | (congr 2 <;> omega)

theorem clock_embed (k : ℕ) (j : Piece) (p : Cell) (hp : p ∈ domain (side k) j) :
    clock (k+1) (embed (side k) j p).1 (embed (side k) j p).2 =
      pieceTime (side k) j (clock k p.1 p.2) := expand_embed (side_ge k) _ _ _ hp

theorem clock_old {k : ℕ} {x y : ℤ} (hp : (x,y) ∈ box (side k)) :
    clock (k+1) x y = clock k x y := clock_embed k .old (x,y) hp

theorem box_mono {j k : ℕ} (hjk : j≤k) {p : Cell} (hp : p ∈ box (side j)) :
    p ∈ box (side k) := by
  have h : side j ≤ side k := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨x,y⟩ := p
  rw [mem_box] at hp ⊢
  omega

theorem clock_stable {j k : ℕ} (hjk : j≤k) {x y : ℤ} (hp : (x,y) ∈ box (side j)) :
    clock k x y = clock j x y := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih => exact (clock_old (box_mono hjk hp)).trans ih

theorem reflect_nonneg (z : ℤ) : 0 ≤ reflect z := by unfold reflect; split <;> omega

theorem reflect_reflect (z : ℤ) : reflect (-z-1) = reflect z := by
  unfold reflect
  split_ifs <;> omega

theorem birth_reflect_x (x y : ℤ) : birth (-x-1) y = birth x y := by simp [birth, reflect_reflect]
theorem birth_reflect_y (x y : ℤ) : birth x (-y-1) = birth x y := by simp [birth, reflect_reflect]

theorem mem_level {x y : ℤ} (hx : 0≤x) (hy : 0≤y) : (x,y) ∈ box (side (level x y)) := by
  rw [mem_box]
  have h := Nat.lt_size_self (max (x.toNat+1) y.toNat)
  unfold side level
  rw [pow_succ']
  omega

theorem birth_eq_clock_of_mem (k : ℕ) {x y : ℤ} (p : (x,y) ∈ box (side k)) :
    birth x y = clock k x y := by
  have h := (mem_box _ _ _).mp p
  simp only [birth, reflect, if_pos h.1, if_pos h.2.2.1]
  rcases le_total k (level x y) with ht | ht
  · exact clock_stable ht p
  · exact (clock_stable ht (mem_level h.1 h.2.2.1)).symm

theorem birth_eq_clock (k : ℕ) {x y : ℤ} (hx : 0≤x) (hx' : x<(2^(k+1):ℤ)-1)
    (hy : 0≤y) (hy' : y<(2^(k+1):ℤ)) : birth x y = clock k x y := by
  apply birth_eq_clock_of_mem
  rw [mem_box]
  simpa [side] using And.intro hx (And.intro hx' (And.intro hy hy'))

private structure Edges (l : ℕ) (q : ℤ → ℤ → ℕ) : Prop where
  top : ∀ x : ℤ, 0≤x → x<(l:ℤ)-1 → q x ((l:ℤ)-1) = 2*l
  right : ∀ y : ℤ, 0≤y → y<(l:ℤ) →
    q ((l:ℤ)-2) y = if y=(l:ℤ)-1 then 2*l else 2*l-1
  seam : ∀ z : ℤ, 0≤z → z<(l:ℤ)-1 → q 0 (z+1) = q z 0 + 1

private theorem double_edges {l : ℕ} {q : ℤ → ℤ → ℕ} (hl : 2≤l) (h : Edges l q) :
    Edges (2*l) (expand l q) := by
  constructor
  · intro x hx hx'
    push_cast at hx' ⊢
    dsimp only [expand]
    rw [show 2*(l:ℤ)-1-l=l-1 by omega]
    split_ifs <;> first | omega | (rw [h.top _ (by omega) (by omega)]; omega)
  · intro y hy hy'
    push_cast at hy' ⊢
    dsimp only [expand]
    rw [show 2*(l:ℤ)-2-l+1=l-1 by omega, show 2*(l:ℤ)-2-l=l-2 by omega]
    split_ifs <;> first | omega | (rw [h.top _ (by omega) (by omega)]; omega) |
      (rw [h.right _ (by omega) (by omega)]; split_ifs <;> omega)
  · intro z hz hz'
    push_cast at hz'
    dsimp only [expand]
    split_ifs <;> first | omega | exact h.seam _ hz (by omega)

private theorem edges (k : ℕ) : Edges (side k) (clock k) := by
  induction k with
  | zero =>
    change Edges 2 base
    constructor
    · intro x hx hx'; change x<2-1 at hx'; interval_cases x; decide
    · intro y hy hy'; change y<2 at hy'; interval_cases y <;> decide
    · intro z hz hz'; change z<2-1 at hz'; interval_cases z; decide
  | succ k ih => rw [side_succ]; exact double_edges (side_ge k) ih

theorem clock_top (k : ℕ) (x : ℤ) (hx : 0≤x) (hx' : x<(side k:ℤ)-1) :
    clock k x ((side k:ℤ)-1) = 2*side k := (edges k).top x hx hx'

theorem clock_right (k : ℕ) (y : ℤ) (hy : 0≤y) (hy' : y<(side k:ℤ)) :
    clock k ((side k:ℤ)-2) y = if y=(side k:ℤ)-1 then 2*side k else 2*side k-1 :=
  (edges k).right y hy hy'

theorem clock_seam (k : ℕ) (z : ℤ) (hz : 0≤z) (hz' : z<(side k:ℤ)-1) :
    clock k 0 (z+1) = clock k z 0 + 1 := (edges k).seam z hz hz'

theorem clock_propagation (k : ℕ) (x y : ℤ) (hp : (x,y) ∈ box (side k)) :
    3 ≤ clock k x y ∧ clock k x y ≤ 2*side k ∧
      2*x+3 ≤ (clock k x y:ℤ) ∧ 2*y+2 ≤ (clock k x y:ℤ) := by
  induction k generalizing x y with
  | zero =>
    change (x,y) ∈ box 2 at hp
    simp [mem_box] at hp
    change 3 ≤ base x y ∧ base x y ≤ 4 ∧ 2*x+3 ≤ (base x y:ℤ) ∧ 2*y+2 ≤ (base x y:ℤ)
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hp
    interval_cases x; interval_cases y <;> decide
  | succ k ih =>
    rw [side_succ] at hp ⊢
    obtain ⟨j,⟨u,v⟩,hs,hm⟩ := box_cover (side_ge k) _ hp
    have he := clock_embed k j (u,v) hs
    rw [hm] at he
    rw [he]
    have hl := side_ge k
    cases j <;> dsimp only [domain] at hs
    all_goals
      first | have := ih u v hs | skip
      simp [mem_box, embed, pieceTime] at hs hm ⊢
      omega

theorem clock_estimates (k : ℕ) (x y : ℤ) (hp : (x,y) ∈ box (side k)) :
    3 ≤ clock k x y ∧ clock k x y ≤ 2*side k ∧
      x < (clock k x y:ℤ) ∧ y < (clock k x y:ℤ) := by
  have := clock_propagation k x y hp
  rw [mem_box] at hp
  omega

theorem clock_bounds (k : ℕ) (x y : ℤ) (hp : (x,y) ∈ box (side k)) :
    3 ≤ clock k x y ∧ clock k x y ≤ 2*side k :=
  ⟨(clock_estimates k x y hp).1,(clock_estimates k x y hp).2.1⟩

theorem birth_bounds (x y : ℤ) : 3 ≤ birth x y ∧
    reflect x < (birth x y : ℤ) ∧ reflect y < (birth x y : ℤ) := by
  have h := clock_estimates _ _ _ (mem_level (reflect_nonneg x) (reflect_nonneg y))
  exact ⟨h.1,h.2.2⟩

theorem birth_le_iff_mem_box (k : ℕ) {x y : ℤ} (hx : 0≤x) (hy : 0≤y) :
    birth x y ≤ 2*side k ↔ (x,y) ∈ box (side k) := by
  constructor
  · intro early
    have h := clock_propagation _ _ _ (mem_level hx hy)
    simp only [birth,reflect,if_pos hx,if_pos hy] at early
    rw [mem_box]
    omega
  · intro hp
    rw [birth_eq_clock_of_mem k hp]
    exact (clock_bounds k x y hp).2

theorem sublevel_finite (n : ℕ) : Set.Finite {p : Cell | birth p.1 p.2 ≤ n} := by
  let b := Finset.Icc (-(n:ℤ)) (n:ℤ)
  apply (b ×ˢ b).finite_toSet.subset
  rintro ⟨x,y⟩ h
  change birth x y ≤ n at h
  change (x,y) ∈ b ×ˢ b
  simp only [b, Finset.mem_product, Finset.mem_Icc]
  obtain ⟨_,hx,hy⟩ := birth_bounds x y
  unfold reflect at hx hy
  split_ifs at hx hy <;> omega

def oddColour (t : ℕ) : Bool := decide (t%2=1)

def colour (p : Cell) : Bool := oddColour (birth p.1 p.2)

theorem copies (k : ℕ) : Copies colour (side k) := by
  intro j p hp
  have htarget := embed_box (side_ge k) j p hp
  rw [←side_succ] at htarget
  change oddColour (birth _ _) = _
  rw [birth_eq_clock_of_mem (k+1) (x := (embed (side k) j p).1)
    (y := (embed (side k) j p).2) htarget, clock_embed k j p hp]
  have hl := side_ge k
  obtain ⟨x,y⟩ := p
  cases j <;> dsimp only [pieceTime, shade, colour, Prod.fst, Prod.snd]
  all_goals
    first | rw [birth_eq_clock_of_mem k hp] | skip
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp [oddColour] <;> omega

end OpenMath.A336532.CellTiles

namespace OpenMath.A336532

open OMA.S_oeis_a336532

/-- For a proposed birth label it suffices to reach one strictly later label
before the proposed birth. A finite component cannot admit this ascent. -/
theorem not_enclosed_of_later {birth : Point → ℕ} {n : ℕ}
    (later : ∀ c, n < birth c → ∃ d, birth c < birth d ∧
      (cellGraph (toothpicks n)).Reachable c d)
    {c : Point} (before : n < birth c) : ¬ Enclosed n c := by
  intro closed
  let C : Set Point := {d | (cellGraph (toothpicks n)).Reachable c d}
  change C.Finite at closed
  have root : c ∈ C := SimpleGraph.Reachable.refl c
  obtain ⟨p,hp,hmax⟩ := Set.exists_max_image C birth closed ⟨c,root⟩
  obtain ⟨d,hd,step⟩ := later p (lt_of_lt_of_le before (hmax c root))
  exact (not_lt_of_ge (hmax d (hp.trans step))) hd

/-- Finite sublevel sets, walls separating a sublevel from its complement,
and one local ascent before birth characterize actual first enclosure. -/
theorem enclosed_iff_of_local_escape (birth : Point → ℕ)
    (bounded : ∀ n, {c | birth c ≤ n}.Finite)
    (cut : ∀ n c d, (cellGraph (toothpicks n)).Adj c d → birth c ≤ n → birth d ≤ n)
    (escape : ∀ c, ∃ d, birth c < birth d ∧
      (cellGraph (toothpicks (birth c - 1))).Reachable c d) (n : ℕ) (c : Point) :
    Enclosed n c ↔ birth c ≤ n := by
  constructor
  · intro h
    by_contra! before
    refine not_enclosed_of_later (birth := birth) (n := n) ?_ before h
    intro x hx
    obtain ⟨d,hgt,hpath⟩ := escape x
    exact ⟨d,hgt,SimpleGraph.Reachable.mono
      (cellGraph_antitone (toothpicks_mono (by omega : n ≤ birth x-1))) hpath⟩
  · intro inside
    apply (bounded n).subset
    intro d hd
    change birth d ≤ n
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp hd
    clear hd
    induction path with
    | refl => exact inside
    | tail _ step ih => exact cut n _ _ step ih

/-- Only the wall at the earlier birthday needs to be certified for each
adjacent pair with differing labels. All later instances follow by growth. -/
theorem enclosed_iff_of_birth_edges (birth : Point → ℕ)
    (bounded : ∀ n, {c | birth c ≤ n}.Finite)
    (cut : ∀ c d, birth c < birth d → ¬(cellGraph (toothpicks (birth c))).Adj c d)
    (escape : ∀ c, ∃ d, birth c < birth d ∧
      (cellGraph (toothpicks (birth c - 1))).Reachable c d) (n : ℕ) (c : Point) :
    Enclosed n c ↔ birth c ≤ n := by
  apply enclosed_iff_of_local_escape birth bounded _ escape
  intro k x y edge before
  by_contra! beyond
  exact cut x y (by omega) (cellGraph_antitone (toothpicks_mono before) edge)

private theorem line_reachable {G : SimpleGraph Point} (line : ℤ → Point) (a b : ℤ)
    (openEdges : ∀ z, min a b ≤ z → z < max a b → G.Adj (line z) (line (z+1))) :
    G.Reachable (line a) (line b) := by
  have go (u v : ℤ) (huv : u ≤ v)
      (steps : ∀ z, u ≤ z → z < v → G.Adj (line z) (line (z+1))) :
      G.Reachable (line u) (line v) := by
    have walk (k : ℕ) : u+k ≤ v → G.Reachable (line u) (line (u+k)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro h
        apply (ih (by omega)).trans
        simpa only [Nat.cast_succ,←Int.add_assoc] using
          (steps (u+k) (by omega) (by omega)).reachable
    have k := walk (v-u).toNat (by omega)
    simpa only [show u+(v-u).toNat=v by omega] using k
  rcases le_total a b with h | h
  · exact go a b h (by simpa [min_eq_left h,max_eq_right h] using openEdges)
  · exact (go b a h (by simpa [min_eq_right h,max_eq_left h] using openEdges)).symm

/-- Crossing an open horizontal or vertical row requires finitely many checks
of the wall relation along an integer interval. -/
def openRow (T : Set Toothpick) (y a b : ℤ) : Prop :=
  ∀ z, min a b ≤ z → z < max a b → ¬IsWall T (z+1,y) (z+1,y+1)

def openColumn (T : Set Toothpick) (x a b : ℤ) : Prop :=
  ∀ z, min a b ≤ z → z < max a b → ¬IsWall T (x,z+1) (x+1,z+1)

def oneBend (T : Set Toothpick) (c d : Point) : Prop :=
  (openRow T c.2 c.1 d.1 ∧ openColumn T d.1 c.2 d.2) ∨
  (openColumn T c.1 c.2 d.2 ∧ openRow T d.2 c.1 d.1)

theorem oneBend_reachable {T : Set Toothpick} {c d : Point} (h : oneBend T c d) :
    (cellGraph T).Reachable c d := by
  have row (y a b : ℤ) (e : openRow T y a b) :
      (cellGraph T).Reachable (a,y) (b,y) := by
    apply line_reachable (fun z => (z,y))
    intro z hz hlast
    refine ⟨by simp,Or.inl (Or.inl ⟨by simp,?_⟩)⟩
    simpa using e z hz hlast
  have col (x a b : ℤ) (e : openColumn T x a b) :
      (cellGraph T).Reachable (x,a) (x,b) := by
    apply line_reachable (fun z => (x,z))
    intro z hz hlast
    refine ⟨by simp,Or.inl (Or.inr ⟨by simp,?_⟩)⟩
    simpa using e z hz hlast
  rcases h with ⟨r,s⟩ | ⟨r,s⟩
  · exact (row _ _ _ r).trans (col _ _ _ s)
  · exact (col _ _ _ r).trans (row _ _ _ s)

theorem enclosed_iff_of_oneBend (birth : Point → ℕ)
    (bounded : ∀ n, {c | birth c ≤ n}.Finite)
    (cut : ∀ c d, birth c < birth d → ¬(cellGraph (toothpicks (birth c))).Adj c d)
    (escape : ∀ c, ∃ d, birth c < birth d ∧ oneBend (toothpicks (birth c-1)) c d)
    (n : ℕ) (c : Point) : Enclosed n c ↔ birth c ≤ n := by
  apply enclosed_iff_of_birth_edges birth bounded cut _ n c
  intro x
  obtain ⟨d,h,route⟩ := escape x
  exact ⟨d,h,oneBend_reachable route⟩

end OpenMath.A336532

namespace OpenMath.A336532.StainedGlass

open OMA.S_oeis_a336532 Quadrant

abbrev age (p : Point) : ℕ := CellTiles.birth p.1 p.2

/-- The local wall and escape theorems identify every predicted date with
the first enclosure in the graph of the physical toothpick process. -/
theorem conclusion (cut : ∀ c d, age c < age d →
      ¬(cellGraph (toothpicks (age c))).Adj c d)
    (escape : ∀ c, ∃ d, age c < age d ∧
      (cellGraph (toothpicks (age c-1))).Reachable c d) :
    type_of% @OMA.S_oeis_a336532.main := by
  have enclosed := enclosed_iff_of_birth_edges age CellTiles.sublevel_finite cut escape
  apply main_of_quadrant (c := CellTiles.colour) (by decide) (by decide) CellTiles.copies
  intro k b p hx hy
  let t := age p
  have pos : 3≤t := (CellTiles.birth_bounds p.1 p.2).1
  have prev : ¬Enclosed (t-1) p := by rw [enclosed]; change ¬t≤t-1; omega
  have last : t-1+1=t := by omega
  have now : Enclosed (t-1+1) p := by rw [last,enclosed]
  rw [coloured_at_first_enclosure prev now]
  change t-1 < 2^(k+2) ∧ (t-1+1)%2 = b.toNat ↔
    p ∈ (box (CellTiles.side k)).filter (fun c => CellTiles.colour c = b)
  rw [Finset.mem_filter,last,←CellTiles.birth_le_iff_mem_box k hx hy]
  change t-1 < 2^(k+2) ∧ t%2 = b.toNat ↔ t ≤ 2*CellTiles.side k ∧ CellTiles.oddColour t = b
  rw [show 2^(k+2) = 2*CellTiles.side k by exact pow_succ' ..]
  cases b <;> simp [CellTiles.oddColour] <;> omega

end OpenMath.A336532.StainedGlass

/-! A local update on toothpick centres. The induction on the official growth
rule fixes the orientation at every occupied lattice point. At an empty point,
the only possible contacts are therefore the endpoints of its two parents. -/
namespace OpenMath.A336532.LocalGrowth

open OMA.S_oeis_a336532

def vertical (x y : ℤ) : Bool := decide ((x+y)%2=0)

def occupied (n : ℕ) (x y : ℤ) : Prop := ((x,y),vertical x y) ∈ toothpicks n

theorem orientation {n : ℕ} {s : Toothpick} (hs : s ∈ toothpicks n) :
    s.2 = vertical s.1.1 s.1.2 := by
  induction n generalizing s with
  | zero => exact False.elim hs
  | succ n ih =>
    cases n with
    | zero =>
      obtain rfl : s = ((0,0),true) := hs
      decide
    | succ n =>
      rcases hs with old | ⟨t,ht,endpoint,perp,_⟩
      · exact ih old
      · obtain ⟨⟨a,b⟩,dir⟩ := t
        obtain ⟨⟨x,y⟩,ori⟩ := s
        have prev := ih ht
        change ori = !dir at perp
        subst ori
        cases dir <;> simp [vertical,IsEndpoint,axis,Prod.ext_iff] at * <;> omega

theorem mem_iff {n : ℕ} {x y : ℤ} {b : Bool} :
    ((x,y),b) ∈ toothpicks n ↔ b = vertical x y ∧ occupied n x y := by
  constructor
  · intro h
    have hb := orientation h
    change b = vertical x y at hb
    exact ⟨hb,by simpa only [hb,occupied] using h⟩
  · rintro ⟨rfl,h⟩
    exact h

def firstParent (x y : ℤ) : Toothpick :=
  if vertical x y then ((x-1,y),false) else ((x,y-1),true)

def secondParent (x y : ℤ) : Toothpick :=
  if vertical x y then ((x+1,y),false) else ((x,y+1),true)

private theorem parents_ne (x y : ℤ) : firstParent x y ≠ secondParent x y := by
  cases h : vertical x y <;> simp [firstParent,secondParent,h,Prod.ext_iff] <;> omega

private theorem parent_perp {x y : ℤ} {s : Toothpick}
    (hs : s = firstParent x y ∨ s = secondParent x y) : vertical x y = !s.2 := by
  rcases hs with rfl | rfl <;> cases h : vertical x y <;> simp [firstParent,secondParent,h]

theorem endpoint_iff {n : ℕ} {s : Toothpick} {x y : ℤ} (hs : s ∈ toothpicks n) :
    IsEndpoint s (x,y) ↔ s = firstParent x y ∨ s = secondParent x y := by
  obtain ⟨⟨u,v⟩,b⟩ := s
  have hi := orientation hs
  cases b <;> by_cases h : (x+y)%2=0 <;>
    simp [vertical] at hi <;>
    simp [IsEndpoint,axis,firstParent,secondParent,vertical,h,Prod.ext_iff] <;> omega

private theorem centre_eq {n : ℕ} {s : Toothpick} {x y : ℤ} (hs : s ∈ toothpicks n)
    (h : (x,y) = s.1) : s = ((x,y),vertical x y) := by
  obtain ⟨p,b⟩ := s
  change (x,y) = p at h
  subst p
  exact Prod.ext rfl (orientation hs)

def exactlyOne (a b : Prop) : Prop := (a ∧ ¬b) ∨ (b ∧ ¬a)

private theorem occupied_next_parents {n : ℕ} (x y : ℤ) :
    occupied (n+2) x y ↔ occupied (n+1) x y ∨
      exactlyOne (firstParent x y ∈ toothpicks (n+1)) (secondParent x y ∈ toothpicks (n+1)) := by
  change ((x,y),vertical x y) ∈ grow (toothpicks (n+1)) ↔ _
  constructor
  · rintro (old | ⟨s,hs,endpoint,_,only⟩)
    · exact Or.inl old
    · apply Or.inr
      rcases (endpoint_iff hs).mp endpoint with rfl | rfl
      · refine Or.inl ⟨hs,fun hb => parents_ne x y ?_⟩
        exact (only _ hb (Or.inr ((endpoint_iff hb).mpr (Or.inr rfl)))).symm
      · refine Or.inr ⟨hs,fun ha => parents_ne x y ?_⟩
        exact only _ ha (Or.inr ((endpoint_iff ha).mpr (Or.inl rfl)))
  · rintro (old | h)
    · exact Or.inl old
    · by_cases old : occupied (n+1) x y
      · exact Or.inl old
      · apply Or.inr
        have noCentre (s : Toothpick) (hs : s ∈ toothpicks (n+1)) : (x,y) ≠ s.1 := by
          intro e
          apply old
          unfold occupied
          rwa [← centre_eq hs e]
        rcases h with ⟨ha,hb⟩ | ⟨hb,ha⟩
        · refine ⟨_,ha,(endpoint_iff ha).mpr (Or.inl rfl),parent_perp (Or.inl rfl),?_⟩
          intro u hu touch
          have point := (endpoint_iff hu).mp (touch.resolve_left (noCentre u hu))
          exact point.resolve_right (fun e => hb (e ▸ hu))
        · refine ⟨_,hb,(endpoint_iff hb).mpr (Or.inr rfl),parent_perp (Or.inr rfl),?_⟩
          intro u hu touch
          have point := (endpoint_iff hu).mp (touch.resolve_left (noCentre u hu))
          exact point.resolve_left (fun e => ha (e ▸ hu))

theorem occupied_succ {n : ℕ} (hn : 0<n) (x y : ℤ) :
    occupied (n+1) x y ↔ occupied n x y ∨
      (if vertical x y then exactlyOne (occupied n (x-1) y) (occupied n (x+1) y)
       else exactlyOne (occupied n x (y-1)) (occupied n x (y+1))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [occupied_next_parents]
  by_cases h : (x+y)%2=0
  · have hl : vertical (x-1) y = false := by simp [vertical]; omega
    have hr : vertical (x+1) y = false := by simp [vertical]; omega
    simpa only [firstParent,secondParent,vertical,h,decide_true,ite_true] using
      (show (occupied (k+1) x y ∨ exactlyOne (((x-1,y),false) ∈ toothpicks (k+1))
        (((x+1,y),false) ∈ toothpicks (k+1))) ↔ occupied (k+1) x y ∨
        exactlyOne (occupied (k+1) (x-1) y) (occupied (k+1) (x+1) y) by
        simp only [occupied,hl,hr])
  · have hl : vertical x (y-1) = true := by simp [vertical]; omega
    have hr : vertical x (y+1) = true := by simp [vertical]; omega
    simpa only [firstParent,secondParent,vertical,h,decide_false,ite_false,Bool.false_eq_true] using
      (show (occupied (k+1) x y ∨ exactlyOne (((x,y-1),true) ∈ toothpicks (k+1))
        (((x,y+1),true) ∈ toothpicks (k+1))) ↔ occupied (k+1) x y ∨
        exactlyOne (occupied (k+1) x (y-1)) (occupied (k+1) x (y+1)) by
        simp only [occupied,hl,hr])

theorem occupied_zero (x y : ℤ) : ¬ occupied 0 x y := by
  simp [occupied,toothpicks]

theorem occupied_one (x y : ℤ) : occupied 1 x y ↔ x=0 ∧ y=0 := by
  simp [occupied,toothpicks,Prod.ext_iff,vertical]
  omega

/-- A proposed time-indexed description needs only the seed and the pointwise
update. This form permits an arbitrary Boolean or arithmetic model to be
substituted after interpreting it as a predicate. -/
theorem model_correct (A : ℕ → ℤ → ℤ → Prop)
    (empty : ∀ x y, ¬ A 0 x y)
    (seed : ∀ x y, A 1 x y ↔ x=0 ∧ y=0)
    (rule : ∀ n, 0<n → ∀ x y, A (n+1) x y ↔ A n x y ∨
      (if vertical x y then exactlyOne (A n (x-1) y) (A n (x+1) y)
       else exactlyOne (A n x (y-1)) (A n x (y+1)))) :
    ∀ n x y, A n x y ↔ occupied n x y := by
  intro n
  induction n with
  | zero => exact fun x y => iff_of_false (empty x y) (occupied_zero x y)
  | succ n ih =>
    intro x y
    cases n with
    | zero => exact (seed x y).trans (occupied_one x y).symm
    | succ k =>
      rw [rule (k+1) (by omega),occupied_succ (by omega : 0<k+1)]
      simp only [ih]

end OpenMath.A336532.LocalGrowth

/-! A pointwise certificate for the entire time evolution. The label 0 means
that a centre never appears. All other labels are one-based birth stages. -/
namespace OpenMath.A336532.LocalGrowth

def appeared (birth stage : ℕ) : Prop := 0 < birth ∧ birth ≤ stage

def fromParents (a b : ℕ) : ℕ :=
  if a = b then 0 else if a = 0 then b+1 else if b = 0 then a+1 else min a b+1

theorem parents_not_seed (a b : ℕ) : fromParents a b ≠ 1 := by
  simp only [fromParents,min_def]
  split_ifs <;> omega

theorem appeared_next (a b n : ℕ) :
    appeared (fromParents a b) (n+1) ↔
      appeared (fromParents a b) n ∨ exactlyOne (appeared a n) (appeared b n) := by
  simp only [appeared,fromParents,exactlyOne,min_def]
  split_ifs <;> omega

/-- The pointwise time equation suffices even for a candidate function that
assigns zero to infinitely many centres. No growth condition at infinity
or independent monotonicity assumption is required. -/
theorem birth_table_correct (birth : ℤ → ℤ → ℕ) (origin : birth 0 0 = 1)
    (parents : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
      birth x y = if vertical x y then fromParents (birth (x-1) y) (birth (x+1) y)
        else fromParents (birth x (y-1)) (birth x (y+1))) :
    ∀ n x y, appeared (birth x y) n ↔ occupied n x y := by
  apply model_correct (fun n x y => appeared (birth x y) n)
  · intro x y
    simp [appeared]; omega
  · intro x y
    constructor
    · intro h
      have hb : birth x y = 1 := by unfold appeared at h; omega
      by_contra bad
      rw [parents x y (by omega)] at hb
      split at hb <;> exact parents_not_seed _ _ hb
    · rintro ⟨rfl,rfl⟩
      simp [origin,appeared]
  · intro n hn x y
    by_cases same : x=0 ∧ y=0
    · obtain ⟨rfl,rfl⟩ := same
      exact iff_of_true (by simp [appeared,origin]) (Or.inl (by simp [appeared,origin];omega))
    · rw [parents x y (by omega)]
      cases h : vertical x y <;>
        simp only [Bool.false_eq_true,ite_true,ite_false] <;> exact appeared_next _ _ _

end OpenMath.A336532.LocalGrowth

namespace OpenMath.A336532.WallClock

open OMA.S_oeis_a336532 LocalGrowth

/-- Select the unique endpoint in the orientation class of the unit edge. -/
def vCentre (x y : ℤ) : Point := if (x+y)%2=0 then (x,y) else (x,y+1)
def hCentre (x y : ℤ) : Point := if (x+y)%2=0 then (x+1,y) else (x,y)

private theorem vertical_candidates (T : Set Toothpick) (x y : ℤ) :
    IsWall T (x,y) (x,y+1) ↔ ((x,y),true) ∈ T ∨ ((x,y+1),true) ∈ T := by
  constructor
  · rintro ⟨⟨p,b⟩,ht,⟨rfl,ep⟩|⟨rfl,ep⟩⟩ <;> cases b <;>
      simp [IsEndpoint,axis,Prod.ext_iff] at ep <;> tauto
  · rintro (h|h)
    · exact ⟨_,h, Or.inl ⟨rfl,Or.inl (by simp [axis])⟩⟩
    · exact ⟨_,h, Or.inr ⟨rfl,Or.inr (by simp [axis])⟩⟩

private theorem horizontal_candidates (T : Set Toothpick) (x y : ℤ) :
    IsWall T (x,y) (x+1,y) ↔ ((x,y),false) ∈ T ∨ ((x+1,y),false) ∈ T := by
  constructor
  · rintro ⟨⟨p,b⟩,ht,⟨rfl,ep⟩|⟨rfl,ep⟩⟩ <;> cases b <;>
      simp [IsEndpoint,axis,Prod.ext_iff] at ep <;> tauto
  · rintro (h|h)
    · exact ⟨_,h, Or.inl ⟨rfl,Or.inl (by simp [axis])⟩⟩
    · exact ⟨_,h, Or.inr ⟨rfl,Or.inr (by simp [axis])⟩⟩

theorem vertical_wall_iff (n : ℕ) (x y : ℤ) :
    IsWall (toothpicks n) (x,y) (x,y+1) ↔ occupied n (vCentre x y).1 (vCentre x y).2 := by
  rw [vertical_candidates, mem_iff, mem_iff]
  by_cases h : (x+y)%2=0
  · have h' : (x+(y+1))%2 ≠ 0 := by omega
    simp [vertical,h,h',vCentre]
  · have h' : (x+(y+1))%2 = 0 := by omega
    simp [vertical,h,h',vCentre]

theorem horizontal_wall_iff (n : ℕ) (x y : ℤ) :
    IsWall (toothpicks n) (x,y) (x+1,y) ↔ occupied n (hCentre x y).1 (hCentre x y).2 := by
  rw [horizontal_candidates, mem_iff, mem_iff]
  by_cases h : (x+y)%2=0
  · have h' : (x+1+y)%2 ≠ 0 := by omega
    simp [vertical,h,h',hCentre]
  · have h' : (x+1+y)%2 = 0 := by omega
    simp [vertical,h,h',hCentre]

/-- A wall clock is zero for a permanently absent side. -/
def vTime (birth : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ := birth (vCentre x y).1 (vCentre x y).2
def hTime (birth : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ := birth (hCentre x y).1 (hCentre x y).2

def Correct (birth : ℤ → ℤ → ℕ) : Prop :=
  ∀ n x y, appeared (birth x y) n ↔ occupied n x y

theorem v_wall_clock {birth : ℤ → ℤ → ℕ} (hc : Correct birth) (n : ℕ) (x y : ℤ) :
    IsWall (toothpicks n) (x,y) (x,y+1) ↔ appeared (vTime birth x y) n :=
  (vertical_wall_iff _ _ _).trans (hc _ _ _).symm

theorem h_wall_clock {birth : ℤ → ℤ → ℕ} (hc : Correct birth) (n : ℕ) (x y : ℤ) :
    IsWall (toothpicks n) (x,y) (x+1,y) ↔ appeared (hTime birth x y) n :=
  (horizontal_wall_iff _ _ _).trans (hc _ _ _).symm

/-- Two local inequalities for the separating walls of adjacent, differently
dated cells give the cut condition in the enclosure certificate. -/
theorem cut_of_clocks {birth : ℤ → ℤ → ℕ} (correct : Correct birth) (age : Point → ℕ)
    (east : ∀ x y, age (x,y) ≠ age (x+1,y) →
      appeared (vTime birth (x+1) y) (min (age (x,y)) (age (x+1,y))))
    (north : ∀ x y, age (x,y) ≠ age (x,y+1) →
      appeared (hTime birth x (y+1)) (min (age (x,y)) (age (x,y+1)))) :
    ∀ c d, age c < age d → ¬(cellGraph (toothpicks (age c))).Adj c d := by
  intro c d earlier adj
  rcases c with ⟨x,y⟩
  rcases d with ⟨u,v⟩
  rcases adj.2 with (⟨he,hw⟩|⟨he,hw⟩) | (⟨he,hw⟩|⟨he,hw⟩)
  · obtain ⟨hu,hv⟩ : u=x+1 ∧ v=y := by simpa using he
    subst u v
    have hit := east x y (ne_of_lt earlier)
    rw [min_eq_left (le_of_lt earlier)] at hit
    exact hw (by simpa using (v_wall_clock correct _ _ _).mpr hit)
  · obtain ⟨hu,hv⟩ : u=x ∧ v=y+1 := by simpa using he
    subst u v
    have hit := north x y (ne_of_lt earlier)
    rw [min_eq_left (le_of_lt earlier)] at hit
    exact hw (by simpa using (h_wall_clock correct _ _ _).mpr hit)
  · obtain ⟨hx,hy⟩ : x=u+1 ∧ y=v := by simpa using he
    subst x y
    have hit := east u v (ne_of_gt earlier)
    rw [min_eq_right (le_of_lt earlier)] at hit
    exact hw (by simpa using (v_wall_clock correct _ _ _).mpr hit)
  · obtain ⟨hx,hy⟩ : x=u ∧ y=v+1 := by simpa using he
    subst x y
    have hit := north u v (ne_of_gt earlier)
    rw [min_eq_right (le_of_lt earlier)] at hit
    exact hw (by simpa using (h_wall_clock correct _ _ _).mpr hit)

end OpenMath.A336532.WallClock

namespace OpenMath.A336532.CentreTiles

/-- Clock 0 denotes a centre that is absent. -/
def shift (delay t : ℕ) : ℕ := if t=0 then 0 else delay+t

/-- Quarter-window after four stages, in coordinates of the toothpick centres. -/
def base (x y : ℤ) : ℕ :=
  if x=0 ∧ y=0 then 1 else if x=0 ∧ y=1 then 2 else
  if x=1 ∧ y=1 then 3 else if x=1 ∧ y=2 then 4 else 0

def expand (l : ℕ) (q : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ :=
  let L : ℤ := l
  if x<0 ∨ y<0 ∨ 2*L≤x ∨ 2*L<y then 0
  else if x<L ∧ y≤L then q x y
  else if L≤y then
    if x=0 then 0 else shift (2*l) (q |x-L| (y-L))
  else if y=0 then 0 else shift (2*l-1) (q (L-y) (x-L+1))

def clock : ℕ → ℤ → ℤ → ℕ
  | 0 => base
  | k+1 => expand (2^(k+1)) (clock k)

def mirrored (q : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ := q |x| |y|

@[simp] theorem shift_zero (d : ℕ) : shift d 0 = 0 := by simp [shift]

theorem shift_shift (a b t : ℕ) : shift a (shift b t) = shift (a+b) t := by
  unfold shift
  split_ifs <;> omega

theorem shift_parents (d a b : ℕ) :
    LocalGrowth.fromParents (shift d a) (shift d b) = shift d (LocalGrowth.fromParents a b) := by
  unfold shift LocalGrowth.fromParents
  simp only [min_def]
  split_ifs <;> omega

end OpenMath.A336532.CentreTiles

namespace OpenMath.A336532.CentreTiles

open LocalGrowth

def parents (q : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ :=
  if (x+y)%2=0 then fromParents (q (x-1) y) (q (x+1) y)
  else fromParents (q x (y-1)) (q x (y+1))

def Fits (l : ℕ) (q : ℤ → ℤ → ℕ) : Prop :=
  ∀ x y, 0<x → x<(l:ℤ) → 0<y → y≤(l:ℤ) → q x y = parents q x y

theorem parents_comm (a b : ℕ) : fromParents a b = fromParents b a := by
  unfold fromParents
  simp only [min_def]
  split_ifs <;> omega

theorem fits_base : Fits 2 base := by
  intro x y hx hx' hy hy'
  change x<2 at hx'
  change y≤2 at hy'
  interval_cases x; interval_cases y <;> decide

/-- At a nonzero previously born centre, a hitherto absent parent whose
first appearance is later than its birth cannot affect the time equation. -/
theorem later_parent {a b : ℕ} (old : 0 < fromParents a 0)
    (h : b=0 ∨ fromParents a 0 ≤ b) : fromParents a b = fromParents a 0 := by
  unfold fromParents at *
  simp only [min_def] at *
  split_ifs at * <;> omega

end OpenMath.A336532.CentreTiles

namespace OpenMath.A336532.CentreTiles

structure Border (l : ℕ) (q : ℤ → ℤ → ℕ) : Prop where
  left : ∀ (y : ℤ), q 0 y = if y=0 then 1 else if y=1 then 2 else 0
  bottom : ∀ (x : ℤ), q x 0 = if x=0 then 1 else 0
  top : ∀ (x : ℤ), 0 ≤ x → x < l → q x l = if x%2=1 then 2*l else 0
  right : ∀ (y : ℤ), 0 ≤ y → y < l → q ((l:ℤ)-1) y = if y%2=1 then 2*l-1 else 0
  seam : ∀ (z : ℤ), 0 ≤ z → z < l → q 1 (z+1) = shift 1 (q z 1)
  bound : ∀ (x y : ℤ), q x y ≤ 2*l
  outside : ∀ (x y : ℤ), x < 0 ∨ y < 0 ∨ (l:ℤ) ≤ x ∨ (l:ℤ) < y → q x y = 0

private theorem base_border : Border 2 base := by
  constructor
  · intro y
    simp [base]
  · intro x
    simp [base]
  · intro x hx hx'
    interval_cases x <;> decide
  · intro y hy hy'
    interval_cases y <;> decide
  · intro z hz hz'
    interval_cases z <;> decide
  · intro x y
    simp only [base]
    split_ifs <;> decide
  · intro x y h
    simp only [base]
    split_ifs <;> omega

theorem old_part {l : ℕ} {q : ℤ → ℤ → ℕ} {x y : ℤ}
    (hx : 0 ≤ x) (hx' : x < l) (hy : 0 ≤ y) (hy' : y ≤ l) : expand l q x y = q x y := by
  dsimp only [expand]
  split_ifs <;> first | rfl | omega

theorem upper_part {l : ℕ} {q : ℤ → ℤ → ℕ} {x y : ℤ}
    (hx : 0 < x) (hx' : x < 2*(l:ℤ)) (hy : (l:ℤ) ≤ y) (hy' : y ≤ 2*(l:ℤ))
    (skip : (l:ℤ) ≤ x ∨ (l:ℤ) < y) :
    expand l q x y = shift (2*l) (q |x-(l:ℤ)| (y-(l:ℤ))) := by
  dsimp only [expand]
  split_ifs <;> first | rfl | omega

theorem turned_part {l : ℕ} {q : ℤ → ℤ → ℕ} {x y : ℤ}
    (hx : (l:ℤ) ≤ x) (hx' : x < 2*(l:ℤ)) (hy : 0 < y) (hy' : y < l) :
    expand l q x y = shift (2*l-1) (q ((l:ℤ)-y) (x-(l:ℤ)+1)) := by
  dsimp only [expand]
  split_ifs <;> first | rfl | omega

private theorem border_double {l : ℕ} {q : ℤ → ℤ → ℕ} (hl : 2 ≤ l)
    (heven : (l:ℤ)%2=0) (h : Border l q) : Border (2*l) (expand l q) := by
  constructor
  · intro y
    dsimp only [expand]
    simp only [h.left]
    split_ifs <;> omega
  · intro x
    dsimp only [expand]
    simp only [h.bottom]
    split_ifs <;> omega
  · intro x hx hx'
    push_cast at hx' ⊢
    by_cases hzero : x=0
    · subst x
      dsimp only [expand]
      split_ifs <;> omega
    · rw [upper_part (by omega) (by omega) (by omega) (by omega) (by omega)]
      have habs : |x-(l:ℤ)| < l := abs_lt.mpr ⟨by omega,by omega⟩
      have hy : 2*(l:ℤ)-(l:ℤ) = (l:ℤ) := by omega
      rw [hy,h.top _ (abs_nonneg _) habs]
      have parity : |x-(l:ℤ)| % 2 = x%2 := by
        by_cases hpos : 0 ≤ x-(l:ℤ)
        · rw [abs_of_nonneg hpos]; omega
        · rw [abs_of_neg (by omega : x-(l:ℤ)<0)]; omega
      rw [parity]
      simp only [shift]
      split_ifs <;> omega
  · intro y hy hy'
    push_cast at hy' ⊢
    by_cases hhigh : (l:ℤ) ≤ y
    · rw [upper_part (by omega) (by omega) hhigh (by omega) (by omega)]
      have ha : |2*(l:ℤ)-1-(l:ℤ)| = (l:ℤ)-1 := by rw [abs_of_nonneg (by omega)]; omega
      rw [ha,h.right _ (by omega) (by omega)]
      have hp : (y-(l:ℤ))%2 = y%2 := by omega
      rw [hp]
      simp only [shift]
      split_ifs <;> omega
    · by_cases hz : y=0
      · subst y
        dsimp only [expand]
        split_ifs <;> omega
      · rw [turned_part (by omega) (by omega) (by omega) (by omega)]
        have ha : 2*(l:ℤ)-1-(l:ℤ)+1 = (l:ℤ) := by omega
        rw [ha,h.top _ (by omega) (by omega)]
        have hp : ((l:ℤ)-y)%2 = y%2 := by omega
        rw [hp]
        simp only [shift]
        split_ifs <;> omega
  · intro z hz hz'
    push_cast at hz'
    by_cases small : z < (l:ℤ)
    · rw [old_part (by omega) (by omega) (by omega) (by omega),
        old_part hz small (by omega) (by omega)]
      exact h.seam _ hz small
    · rw [upper_part (by omega) (by omega) (by omega) (by omega) (by omega),
        turned_part (by omega) (by omega) (by omega) (by omega), shift_shift]
      have ha : |1-(l:ℤ)| = (l:ℤ)-1 := by rw [abs_of_nonpos (by omega)]; omega
      have hb : z+1-(l:ℤ) = z-(l:ℤ)+1 := by omega
      rw [ha,hb,show 1+(2*l-1) = 2*l by omega]
  · intro x y
    have hold := h.bound x y
    have hup := h.bound |x-(l:ℤ)| (y-(l:ℤ))
    have hturn := h.bound ((l:ℤ)-y) (x-(l:ℤ)+1)
    dsimp only [expand,shift]
    split_ifs <;> omega
  · intro x y ho
    push_cast at ho
    dsimp only [expand]
    rw [if_pos ho]

theorem clock_border (k : ℕ) : Border (2^(k+1)) (clock k) := by
  induction k with
  | zero => exact base_border
  | succ k ih =>
    rw [pow_succ']
    apply border_double _ _ ih
    · rw [pow_succ]
      have pos : 0 < 2^k := by positivity
      omega
    · push_cast
      rw [pow_succ]
      omega

theorem clock_left (k : ℕ) (y : ℤ) : clock k 0 y = if y=0 then 1 else if y=1 then 2 else 0 :=
  (clock_border k).left y

theorem clock_bottom (k : ℕ) (x : ℤ) : clock k x 0 = if x=0 then 1 else 0 :=
  (clock_border k).bottom x

theorem clock_top (k : ℕ) (x : ℤ) (hx : 0 ≤ x) (hx' : x < ((2^(k+1) : ℕ) : ℤ)) :
    clock k x (2^(k+1) : ℕ) = if x%2=1 then 2*2^(k+1) else 0 := (clock_border k).top x hx hx'

theorem clock_right (k : ℕ) (y : ℤ) (hy : 0 ≤ y) (hy' : y < ((2^(k+1) : ℕ) : ℤ)) :
    clock k (((2^(k+1) : ℕ) : ℤ)-1) y = if y%2=1 then 2*2^(k+1)-1 else 0 :=
  (clock_border k).right y hy hy'

theorem clock_seam (k : ℕ) (z : ℤ) (hz : 0 ≤ z) (hz' : z < ((2^(k+1) : ℕ) : ℤ)) :
    clock k 1 (z+1) = shift 1 (clock k z 1) := (clock_border k).seam z hz hz'

theorem clock_bound (k : ℕ) (x y : ℤ) : clock k x y ≤ 2*2^(k+1) := (clock_border k).bound x y

theorem clock_outside (k : ℕ) (x y : ℤ)
    (h : x<0 ∨ y<0 ∨ ((2^(k+1) : ℕ) : ℤ)≤x ∨ ((2^(k+1) : ℕ) : ℤ)<y) :
    clock k x y = 0 := (clock_border k).outside x y h

end OpenMath.A336532.CentreTiles

namespace OpenMath.A336532.CentreTiles

open LocalGrowth

/-- Reflect the time equation across the vertical axis of the source copy. -/
theorem signed_x_rule {l : ℕ} {q : ℤ → ℤ → ℕ} (hq : Fits l q) (ed : Border l q)
    (u v : ℤ) (hu : |u|<(l:ℤ)) (hv : 0<v) (hv' : v≤(l:ℤ)) :
    q |u| v = parents (fun x y => q |x| y) u v := by
  rcases lt_trichotomy u 0 with hn|rfl|hp
  · have h := hq (-u) v (by omega) (by simpa [abs_of_neg hn] using hu) hv hv'
    have e : (-u+v)%2=0 ↔ (u+v)%2=0 := by omega
    rw [abs_of_neg hn]
    simp only [parents,e] at h ⊢
    rw [abs_of_neg hn,abs_of_nonpos (by omega : u-1≤0),abs_of_nonpos (by omega : u+1≤0)]
    rw [show -(u-1)=-u+1 by omega, show -(u+1)=-u-1 by omega]
    by_cases par : (u+v)%2=0
    · simpa [par,parents_comm (q (-u-1) v) (q (-u+1) v)] using h
    · simpa [par] using h
  · simp only [abs_zero,parents,zero_add,ed.left]
    by_cases par : v%2=0
    · simp [par,show v≠0 by omega,show v≠1 by omega,fromParents]
    · simp only [if_neg par]
      unfold fromParents
      split_ifs <;> omega
  · have h := hq u v hp (by simpa [abs_of_pos hp] using hu) hv hv'
    simpa [parents,abs_of_pos hp,abs_of_nonneg (by omega : 0≤u-1),
      abs_of_nonneg (by omega : 0≤u+1)] using h

theorem upper_value {l : ℕ} {q : ℤ → ℤ → ℕ} (ed : Border l q)
    {x y : ℤ} (hx : 0≤x) (hx' : x≤2*(l:ℤ)) (hy : (l:ℤ)<y) :
    expand l q x y = shift (2*l) (q |x-(l:ℤ)| (y-l)) := by
  rw [expand]
  split_ifs with bound old top axis
  · rw [ed.outside,shift_zero]
    rcases bound with h|h|h|h
    · omega
    · omega
    · have eq : x=2*(l:ℤ) := by omega
      subst x
      rw [show 2*(l:ℤ)-l=l by omega,abs_of_nonneg (by positivity)]
      omega
    · omega
  · omega
  · subst x
    rw [zero_sub,abs_neg,abs_of_nonneg (by positivity : (0:ℤ)≤l),ed.outside,shift_zero]
    omega
  · rfl
  · omega
  · omega

theorem upper_even_seam {l : ℕ} {q : ℤ → ℤ → ℕ} (ed : Border l q)
    {x : ℤ} (hx : 0<x) (hx' : x<2*(l:ℤ)) (he : x%2=0) :
    expand l q x l = shift (2*l) (q |x-(l:ℤ)| 0) := by
  rw [expand]
  split_ifs with bound old top axis
  · omega
  · rw [ed.top x (by omega) old.1, ed.bottom]
    have h : |x-(l:ℤ)| ≠ 0 := by simp; omega
    simp [he,h,shift]
  · omega
  · simp
  · omega
  · omega

theorem upper_rule {l : ℕ} {q : ℤ → ℤ → ℕ} (ih : Fits l q) (ed : Border l q)
    (even : (l:ℤ)%2=0) {x y : ℤ}
    (hx : 0<x) (hx' : x<2*(l:ℤ)) (hy : (l:ℤ)<y) (hy' : y≤2*(l:ℤ)) :
    expand l q x y = parents (expand l q) x y := by
  have u := signed_x_rule ih ed (x-l) (y-l) (abs_lt.mpr (by omega)) (by omega) (by omega)
  have par : ((x-(l:ℤ))+(y-l))%2=0 ↔ (x+y)%2=0 := by omega
  simp only [parents,par] at u ⊢
  rw [upper_value ed (by omega) (by omega) hy]
  by_cases hv : (x+y)%2=0
  · simp only [if_pos hv] at u ⊢
    rw [upper_value ed (x := x-1) (by omega) (by omega) hy,
        upper_value ed (x := x+1) (by omega) (by omega) hy,shift_parents,u]
    rw [show x-1-(l:ℤ)=x-l-1 by omega, show x+1-(l:ℤ)=x-l+1 by omega]
  · simp only [if_neg hv] at u ⊢
    have low : expand l q x (y-1) = shift (2*l) (q |x-(l:ℤ)| ((y-1)-l)) := by
      by_cases h : y-1=(l:ℤ)
      · rw [h,sub_self]
        exact upper_even_seam ed hx hx' (by omega)
      · exact upper_value ed (by omega) (by omega) (by omega)
    rw [low,upper_value ed (y := y+1) (by omega) (by omega) (by omega),shift_parents,u]
    congr 3 <;> omega

end OpenMath.A336532.CentreTiles

namespace OpenMath.A336532.WallTransport

open CentreTiles WallClock

theorem v_eq (q : ℤ → ℤ → ℕ) (x y : ℤ) :
    vTime q x y = if (x+y)%2=0 then q x y else q x (y+1) := by
  by_cases h : (x+y)%2=0 <;> simp [vTime,vCentre,h]

theorem h_eq (q : ℤ → ℤ → ℕ) (x y : ℤ) :
    hTime q x y = if (x+y)%2=0 then q (x+1) y else q x y := by
  by_cases h : (x+y)%2=0 <;> simp [hTime,hCentre,h]

theorem old_v {l : ℕ} {q : ℤ → ℤ → ℕ} {x y : ℤ} (hx : 0≤x) (hx' : x<l)
    (hy : 0≤y) (hy' : y<l) : vTime (expand l q) x y = vTime q x y := by
  rw [v_eq,v_eq]
  split <;> exact old_part hx hx' (by omega) (by omega)

theorem old_h {l : ℕ} {q : ℤ → ℤ → ℕ} {x y : ℤ} (hx : 0≤x) (hx' : x+1<l)
    (hy : 0≤y) (hy' : y≤l) : hTime (expand l q) x y = hTime q x y := by
  rw [h_eq,h_eq]
  split <;> exact old_part (by omega) (by omega) hy hy'

theorem right_edge {l : ℕ} {q : ℤ → ℤ → ℕ} (ed : Border l q)
    (even : (l:ℤ)%2=0) {y : ℤ} (hy : 0≤y) (hy' : y<l) :
    vTime q ((l:ℤ)-1) y = 2*l-1 := by
  rw [v_eq]
  split <;> rw [ed.right _ (by omega) (by omega),if_pos (by omega)]

theorem top_edge {l : ℕ} {q : ℤ → ℤ → ℕ} (ed : Border l q)
    (even : (l:ℤ)%2=0) {x : ℤ} (hx : 0≤x) (hx' : x<l) :
    hTime q x l = 2*l := by
  rw [h_eq]
  split <;> rw [ed.top _ (by omega) (by omega),if_pos (by omega)]

theorem upper_v {l : ℕ} {q : ℤ → ℤ → ℕ} (ed : Border l q) (ev : (l:ℤ)%2=0)
    {x y : ℤ} (hx : 0<x) (hx' : x<2*(l:ℤ)) (hy : (l:ℤ)≤y) :
    vTime (expand l q) x y = shift (2*l) (vTime q |x-(l:ℤ)| (y-l)) := by
  have par : (|x-(l:ℤ)|+(y-l))%2=0 ↔ (x+y)%2=0 := by
    by_cases h : 0≤x-(l:ℤ)
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg (by omega : x-(l:ℤ)<0)]; omega
  rw [v_eq,v_eq]
  simp only [par]
  split
  · by_cases edge : y=(l:ℤ)
    · subst y
      rw [sub_self]
      exact upper_even_seam ed hx hx' (by omega)
    · exact upper_value ed (by omega) (by omega) (by omega)
  · rw [upper_value ed (by omega) (by omega) (by omega),show y+1-(l:ℤ)=y-l+1 by omega]

theorem upper_h {l : ℕ} {q : ℤ → ℤ → ℕ} (ed : Border l q)
    {x y : ℤ} (hx : 0≤x) (hx' : x<2*(l:ℤ)) (hy : (l:ℤ)<y) :
    hTime (expand l q) x y =
      shift (2*l) (hTime q (if x<l then (l:ℤ)-1-x else x-l) (y-l)) := by
  rw [h_eq,h_eq]
  by_cases left : x<l
  · rw [if_pos left]
    have par : ((l:ℤ)-1-x+(y-l))%2=0 ↔ ¬(x+y)%2=0 := by omega
    simp only [par]
    by_cases b : (x+y)%2=0 <;> simp only [b,if_true,if_false,not_true_eq_false,not_false_eq_true] <;>
      rw [upper_value ed (by omega) (by omega) hy,abs_of_nonpos (by omega)] <;> congr 2 <;> omega
  · rw [if_neg left]
    have par : (x-(l:ℤ)+(y-l))%2=0 ↔ (x+y)%2=0 := by omega
    simp only [par]
    split
    · rw [upper_value ed (by omega) (by omega) hy,abs_of_nonneg (by omega),
        show x+1-(l:ℤ)=x-l+1 by omega]
    · rw [upper_value ed (by omega) (by omega) hy,abs_of_nonneg (by omega)]

private theorem turned_upper_end {l : ℕ} {q : ℤ → ℤ → ℕ} (ed : Border l q)
    (hl : 2≤l) {x : ℤ} (hx : (l:ℤ)≤x) (hx' : x<2*(l:ℤ)) :
    expand l q x l = shift (2*l-1) (q 0 (x-l+1)) := by
  rw [upper_part (by omega) hx' (by omega) (by omega) (Or.inl hx),sub_self,
    abs_of_nonneg (by omega),ed.bottom,ed.left]
  unfold shift
  split_ifs <;> omega

theorem turned_v {l : ℕ} {q : ℤ → ℤ → ℕ} (ed : Border l q) (hl : 2≤l)
    {x y : ℤ} (hx : (l:ℤ)≤x) (hx' : x<2*(l:ℤ)) (hy : 0<y) (hy' : y<l) :
    vTime (expand l q) x y = shift (2*l-1) (hTime q ((l:ℤ)-1-y) (x-l+1)) := by
  rw [v_eq,h_eq]
  have par : ((l:ℤ)-1-y+(x-l+1))%2=0 ↔ (x+y)%2=0 := by omega
  simp only [par]
  split
  · rw [turned_part hx hx' hy hy',show (l:ℤ)-1-y+1=l-y by omega]
  · by_cases edge : y+1=(l:ℤ)
    · rw [edge,turned_upper_end ed hl hx hx',show (l:ℤ)-1-y=0 by omega]
    · rw [turned_part hx hx' (by omega) (by omega),show (l:ℤ)-(y+1)=l-1-y by omega]

theorem turned_h {l : ℕ} {q : ℤ → ℤ → ℕ} (ed : Border l q) (ev : (l:ℤ)%2=0)
    {x y : ℤ} (hx : (l:ℤ)-1≤x) (hx' : x+1<2*(l:ℤ)) (hy : 0<y) (hy' : y<l) :
    hTime (expand l q) x y = shift (2*l-1) (vTime q ((l:ℤ)-y) (x-l+1)) := by
  rw [h_eq,v_eq]
  have par : ((l:ℤ)-y+(x-l+1))%2=0 ↔ ¬(x+y)%2=0 := by omega
  simp only [par]
  by_cases b : (x+y)%2=0
  · simp only [b,if_true,not_true_eq_false,if_false]
    rw [turned_part (by omega) hx' hy hy',show x+1-(l:ℤ)+1=x-l+1+1 by omega]
  · simp only [b,if_false,not_false_eq_true,if_true]
    by_cases edge : x=(l:ℤ)-1
    · subst x
      rw [old_part (by omega) (by omega) (by omega) (by omega),ed.right y (by omega) hy',
        if_neg (by omega),show (l:ℤ)-1-l+1=0 by omega,ed.bottom,if_neg (by omega),shift_zero]
    · exact turned_part (by omega) (by omega) hy hy'

end OpenMath.A336532.WallTransport

namespace OpenMath.A336532.CutTiles

open WallClock WallTransport

/-- A common side must be present by both adjoining dates if those dates differ. -/
def sealed (w a b : ℕ) : Prop := a=b ∨ 0<w ∧ w≤a ∧ w≤b

theorem sealed_symm {w a b : ℕ} (h : sealed w a b) : sealed w b a := by
  unfold sealed at *
  omega

theorem sealed_shift (d : ℕ) {w a b : ℕ} (h : sealed w a b) :
    sealed (CentreTiles.shift d w) (d+a) (d+b) := by
  unfold sealed CentreTiles.shift at *
  split_ifs <;> omega

structure Cuts (l : ℕ) (q a : ℤ → ℤ → ℕ) : Prop where
  vert : ∀ x y : ℤ, 0<x → x<(l:ℤ)-1 → 0≤y → y<l →
    sealed (vTime q x y) (a (x-1) y) (a x y)
  hor : ∀ x y : ℤ, 0≤x → x<(l:ℤ)-1 → 0<y → y<l →
    sealed (hTime q x y) (a x (y-1)) (a x y)

structure AgeEdges (l : ℕ) (a : ℤ → ℤ → ℕ) : Prop where
  top : ∀ x : ℤ, 0≤x → x<(l:ℤ)-1 → a x ((l:ℤ)-1)=2*l
  right : ∀ y : ℤ, 0≤y → y<l → a ((l:ℤ)-2) y =
    if y=(l:ℤ)-1 then 2*l else 2*l-1
  seam : ∀ z : ℤ, 0≤z → z<(l:ℤ)-1 → a 0 (z+1)=a z 0+1
  bound : ∀ x y : ℤ, 0≤x → x<(l:ℤ)-1 → 0≤y → y<l → 3≤a x y

private theorem aOld {l : ℕ} {a : ℤ → ℤ → ℕ} {x y : ℤ}
    (h₁ : 0≤x) (h₂ : x<(l:ℤ)-1) (h₃ : 0≤y) (h₄ : y<l) :
    CellTiles.expand l a x y = a x y := by
  dsimp only [CellTiles.expand]; split_ifs <;> first | rfl | omega

private theorem aTurn {l : ℕ} {a : ℤ → ℤ → ℕ} {x y : ℤ}
    (h₁ : (l:ℤ)-1≤x) (h₂ : x<2*(l:ℤ)-1) (h₃ : 0<y) (h₄ : y<l) :
    CellTiles.expand l a x y = 2*l-1+a ((l:ℤ)-1-y) (x-l+1) := by
  dsimp only [CellTiles.expand]; split_ifs <;> first | rfl | omega

private theorem aSouth {l : ℕ} {a : ℤ → ℤ → ℕ} {x y : ℤ}
    (h₁ : (l:ℤ)-1≤x) (h₂ : x<2*(l:ℤ)-1) (h₃ : y=0) (hl : 2≤l) :
    CellTiles.expand l a x y = 4*l-1 := by
  dsimp only [CellTiles.expand]; split_ifs <;> first | rfl | omega

private theorem aWest {l : ℕ} {a : ℤ → ℤ → ℕ} {x y : ℤ}
    (h₁ : x=0) (h₂ : (l:ℤ)≤y) (h₃ : y<2*(l:ℤ)) (hl : 2≤l) :
    CellTiles.expand l a x y = 4*l := by
  dsimp only [CellTiles.expand]; split_ifs <;> first | rfl | omega

private theorem aLeft {l : ℕ} {a : ℤ → ℤ → ℕ} {x y : ℤ}
    (h₁ : 0<x) (h₂ : x<l) (h₃ : (l:ℤ)≤y) (h₄ : y<2*(l:ℤ)) :
    CellTiles.expand l a x y = 2*l+a ((l:ℤ)-1-x) (y-l) := by
  dsimp only [CellTiles.expand]; split_ifs <;> first | rfl | omega

private theorem aRight {l : ℕ} {a : ℤ → ℤ → ℕ} {x y : ℤ}
    (h₁ : (l:ℤ)≤x) (h₂ : x<2*(l:ℤ)-1) (h₃ : (l:ℤ)≤y) (h₄ : y<2*(l:ℤ)) :
    CellTiles.expand l a x y = 2*l+a (x-l) (y-l) := by
  dsimp only [CellTiles.expand]; split_ifs <;> first | rfl | omega

private theorem cut_east_double {l : ℕ} {q a : ℤ → ℤ → ℕ}
    (hl : 2≤l) (ev : (l:ℤ)%2=0) (ed : CentreTiles.Border l q) (age : AgeEdges l a)
    (ih : Cuts l q a) {x y : ℤ} (hx : 0<x) (hx' : x<2*(l:ℤ)-1) (hy : 0≤y)
    (hy' : y<2*(l:ℤ)) : sealed (vTime (CentreTiles.expand l q) x y)
      (CellTiles.expand l a (x-1) y) (CellTiles.expand l a x y) := by
  by_cases low : y<l
  · rcases lt_trichotomy x ((l:ℤ)-1) with old|edge|turned
    · simp (disch := omega) only [aOld]
      rw [old_v (by omega) (by omega) hy low]
      exact ih.vert _ _ hx old hy low
    · subst x
      rw [old_v (by omega) (by omega) hy low,right_edge ed ev hy low]
      by_cases south : y=0
      · simp (disch := omega) only [aOld,aSouth]
        rw [show (l:ℤ)-1-1=l-2 by omega,age.right y hy low]
        unfold sealed
        split_ifs <;> omega
      · simp (disch := omega) only [aOld,aTurn]
        rw [show (l:ℤ)-1-1=l-2 by omega,age.right y hy low]
        unfold sealed
        split_ifs <;> omega
    · by_cases south : y=0
      · simp (disch := omega) only [aSouth]
        exact Or.inl rfl
      · simp (disch := omega) only [aTurn]
        rw [turned_v ed hl (by omega) (by omega) (by omega) low,
          show x-1-(l:ℤ)+1=x-l+1-1 by omega]
        apply sealed_shift
        exact ih.hor _ _ (by omega) (by omega) (by omega) (by omega)
  · have tr := upper_v ed ev hx (by omega) (by omega : (l:ℤ)≤y)
    rcases lt_trichotomy x (l:ℤ) with left|edge|right
    · by_cases west : x=1
      · subst x
        simp (disch := omega) only [aWest,aLeft]
        rw [tr,abs_of_nonpos (by omega),show -((1:ℤ)-l)=l-1 by omega,
          right_edge ed ev (by omega) (by omega),show (l:ℤ)-1-1=l-2 by omega,
          age.right _ (by omega) (by omega)]
        unfold sealed CentreTiles.shift
        split_ifs <;> omega
      · simp (disch := omega) only [aLeft]
        rw [tr,abs_of_neg (by omega),show -(x-(l:ℤ))=l-x by omega,
          show (l:ℤ)-1-(x-1)=l-x by omega,show (l:ℤ)-1-x=l-x-1 by omega]
        apply sealed_shift
        apply sealed_symm
        exact ih.vert _ _ (by omega) (by omega) (by omega) (by omega)
    · subst x
      simp (disch := omega) only [aLeft,aRight]
      simp only [sub_self]
      exact Or.inl rfl
    · simp (disch := omega) only [aRight]
      rw [tr,abs_of_pos (by omega),show x-1-(l:ℤ)=x-l-1 by omega]
      apply sealed_shift
      exact ih.vert _ _ (by omega) (by omega) (by omega) (by omega)

private theorem cut_north_double {l : ℕ} {q a : ℤ → ℤ → ℕ}
    (hl : 2≤l) (ev : (l:ℤ)%2=0) (ed : CentreTiles.Border l q) (age : AgeEdges l a)
    (ih : Cuts l q a) {x y : ℤ} (hx : 0≤x) (hx' : x<2*(l:ℤ)-1) (hy : 0<y)
    (hy' : y<2*(l:ℤ)) : sealed (hTime (CentreTiles.expand l q) x y)
      (CellTiles.expand l a x (y-1)) (CellTiles.expand l a x y) := by
  rcases lt_trichotomy y (l:ℤ) with low|edge|high
  · by_cases old : x<(l:ℤ)-1
    · simp (disch := omega) only [aOld]
      rw [old_h hx (by omega) (by omega) (by omega)]
      exact ih.hor _ _ hx old hy low
    · have wall := turned_h ed ev (by omega : (l:ℤ)-1≤x) (by omega) hy low
      by_cases south : y=1
      · subst y
        simp (disch := omega) only [aTurn,aSouth]
        rw [wall,right_edge ed ev (by omega) (by omega),show (l:ℤ)-1-1=l-2 by omega,
          age.right _ (by omega) (by omega)]
        unfold sealed CentreTiles.shift
        split_ifs <;> omega
      · simp (disch := omega) only [aTurn]
        rw [wall,show (l:ℤ)-1-(y-1)=l-y by omega,show (l:ℤ)-1-y=l-y-1 by omega]
        apply sealed_shift
        apply sealed_symm
        exact ih.vert _ _ (by omega) (by omega) (by omega) (by omega)
  · subst y
    by_cases left : x<(l:ℤ)-1
    · rw [old_h hx (by omega) (by omega) (by omega),top_edge ed ev hx (by omega)]
      by_cases west : x=0
      · simp (disch := omega) only [aOld,aWest]
        rw [age.top _ hx left]
        unfold sealed
        omega
      · simp (disch := omega) only [aOld,aLeft]
        rw [age.top _ hx left]
        unfold sealed
        omega
    · by_cases stub : x=(l:ℤ)-1
      · subst x
        simp (disch := omega) only [aTurn,aLeft]
        have wall : hTime (CentreTiles.expand l q) ((l:ℤ)-1) l = 2*l := by
          rw [h_eq,if_neg (by omega),CentreTiles.old_part (by omega) (by omega) (by omega) (by omega),
            ed.top _ (by omega) (by omega),if_pos (by omega)]
        rw [wall,show (l:ℤ)-1-(l-1)=0 by omega,show (l:ℤ)-1-l+1=0 by omega,sub_self]
        unfold sealed
        have := age.bound 0 0 (by omega) (by omega) (by omega) (by omega)
        omega
      · simp (disch := omega) only [aTurn,aRight]
        rw [show (l:ℤ)-1-(l-1)=0 by omega,sub_self,age.seam (x-(l:ℤ)) (by omega) (by omega)]
        exact Or.inl (by omega)
  · by_cases west : x=0
    · simp (disch := omega) only [aWest]
      exact Or.inl rfl
    · have wall := upper_h ed hx (by omega : x<2*(l:ℤ)) high
      by_cases left : x<(l:ℤ)
      · simp (disch := omega) only [aLeft]
        rw [wall,if_pos left,show y-1-(l:ℤ)=y-l-1 by omega]
        apply sealed_shift
        exact ih.hor _ _ (by omega) (by omega) (by omega) (by omega)
      · simp (disch := omega) only [aRight]
        rw [wall,if_neg left,show y-1-(l:ℤ)=y-l-1 by omega]
        apply sealed_shift
        exact ih.hor _ _ (by omega) (by omega) (by omega) (by omega)

/-- Every interior side of every dyadic window obeys the local cut inequality. -/
theorem window_cuts (k : ℕ) :
    Cuts (CellTiles.side k) (CentreTiles.clock k) (CellTiles.clock k) := by
  induction k with
  | zero =>
    constructor
    · intro x y hx hx' hy hy'
      change x<(2:ℤ)-1 at hx'
      omega
    · intro x y hx hx' hy hy'
      change x<(2:ℤ)-1 at hx'
      change y<(2:ℤ) at hy'
      interval_cases x
      interval_cases y
      unfold sealed; decide
  | succ k ih =>
    let l := CellTiles.side k
    have hl : 2≤l := CellTiles.side_ge k
    have ev : (l:ℤ)%2=0 := by dsimp [l,CellTiles.side]; rw [pow_succ]; omega
    have ed : CentreTiles.Border l (CentreTiles.clock k) := CentreTiles.clock_border k
    have age : AgeEdges l (CellTiles.clock k) := ⟨CellTiles.clock_top k,CellTiles.clock_right k,
      CellTiles.clock_seam k,fun x y hx hx' hy hy' =>
        (CellTiles.clock_bounds k x y ((Quadrant.mem_box ..).mpr ⟨hx,hx',hy,hy'⟩)).1⟩
    rw [CellTiles.side_succ]
    constructor
    · intro x y hx hx' hy hy'
      push_cast at hx' hy'
      exact cut_east_double hl ev ed age ih hx hx' hy hy'
    · intro x y hx hx' hy hy'
      push_cast at hx' hy'
      exact cut_north_double hl ev ed age ih hx hx' hy hy'

end OpenMath.A336532.CutTiles

namespace OpenMath.A336532.CentreTiles

open LocalGrowth

theorem below_width (k : ℕ) : k < 2^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem clock_stable {a b : ℕ} (hab : a≤b) {u v : ℤ} (hu : 0≤u) (hv : 0≤v)
    (hu' : u<((2^(a+1):ℕ):ℤ)) (hv' : v≤((2^(a+1):ℕ):ℤ)) :
    clock b u v = clock a u v := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have le : 2^(a+1) ≤ 2^(b+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [clock,old_part hu (by exact_mod_cast lt_of_lt_of_le hu' (Int.ofNat_le.mpr le)) hv
      (le_trans hv' (Int.ofNat_le.mpr le)),ih]

/-- In any dyadic window containing a point the centre clock has stabilized. -/
def birth (x y : ℤ) : ℕ := clock (x.natAbs+y.natAbs) |x| |y|

theorem birth_in_window (k : ℕ) {x y : ℤ}
    (hx : |x| < ((2^(k+1):ℕ):ℤ)) (hy : |y| ≤ ((2^(k+1):ℕ):ℤ)) :
    birth x y = clock k |x| |y| := by
  let a := x.natAbs+y.natAbs
  change clock a _ _ = clock k _ _
  rcases le_total k a with h|h
  · exact clock_stable h (abs_nonneg _) (abs_nonneg _) hx hy
  · have bound := below_width a
    have hu : |x| < ((2^(a+1):ℕ):ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast (show x.natAbs < 2^(a+1) by dsimp [a] at *; omega)
    have hv : |y| ≤ ((2^(a+1):ℕ):ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast (show y.natAbs ≤ 2^(a+1) by dsimp [a] at *; omega)
    exact (clock_stable h (abs_nonneg _) (abs_nonneg _) hu hv).symm

@[simp] theorem birth_neg_x (x y : ℤ) : birth (-x) y = birth x y := by simp [birth]
@[simp] theorem birth_neg_y (x y : ℤ) : birth x (-y) = birth x y := by simp [birth]
@[simp] theorem birth_axis_y (y : ℤ) :
    birth 0 y = if y=0 then 1 else if |y|=1 then 2 else 0 := by
  simp only [birth,abs_zero,clock_left,abs_eq_zero]
@[simp] theorem birth_axis_x (x : ℤ) : birth x 0 = if x=0 then 1 else 0 := by
  simp [birth,clock_bottom]

private theorem parents_neg_x (x y : ℤ) :
    parents birth (-x) y = parents birth x y := by
  have hp : (-x+y)%2=0 ↔ (x+y)%2=0 := by omega
  simp only [parents,hp,birth_neg_x]
  rw [show -x-1 = -(x+1) by omega,show -x+1 = -(x-1) by omega]
  simp only [birth_neg_x]
  rw [parents_comm (birth (x+1) y) (birth (x-1) y)]

private theorem parents_neg_y (x y : ℤ) :
    parents birth x (-y) = parents birth x y := by
  have hp : (x+ -y)%2=0 ↔ (x+y)%2=0 := by omega
  simp only [parents,hp,birth_neg_y]
  rw [show -y-1 = -(y+1) by omega,show -y+1 = -(y-1) by omega]
  simp only [birth_neg_y]
  rw [parents_comm (birth x (y+1)) (birth x (y-1))]

private theorem birth_axis_rule (x y : ℤ) (xn : 0≤x) (yn : 0≤y)
    (hx : x=0 ∨ y=0) (hne : x≠0 ∨ y≠0) : birth x y = parents birth x y := by
  rcases hx with rfl|rfl
  · have h : y ≠ 0 := by omega
    by_cases even : y%2=0
    · have e : birth (-1) y=birth 1 y := birth_neg_x 1 y
      simp [parents,even,e,fromParents,h,abs_of_nonneg yn,show y≠1 by omega]
    · by_cases h₁ : y=1
      · subst y
        norm_num [parents,fromParents]
      · have lo : 2≤y-1 := by omega
        have hi : 2≤y+1 := by omega
        simp [parents,even,fromParents,h,h₁,abs_of_nonneg yn, abs_of_nonneg (by omega : 0≤y-1),
          abs_of_nonneg (by omega : 0≤y+1),show y-1≠0 by omega,show y+1≠0 by omega,
          show y-1≠1 by omega,show y+1≠1 by omega]
  · have h : x ≠ 0 := by omega
    by_cases even : x%2=0
    · simp [parents,even,fromParents,h,show x-1≠0 by omega,show x+1≠0 by omega]
    · have e : birth x (-1) = birth x 1 := birth_neg_y x 1
      simp [parents,even,h,e,fromParents]

theorem birth_parents_of_fits (all : ∀k, Fits (2^(k+1)) (clock k)) (x y : ℤ)
    (hne : x≠0 ∨ y≠0) : birth x y = parents birth x y := by
  suffices pos : ∀u v : ℤ, 0≤u → 0≤v → (u≠0 ∨ v≠0) → birth u v = parents birth u v by
    have h := pos |x| |y| (abs_nonneg _) (abs_nonneg _) (by simpa using hne)
    rcases abs_cases x with ⟨hx,_⟩|⟨hx,_⟩ <;> rcases abs_cases y with ⟨hy,_⟩|⟨hy,_⟩ <;>
      simpa only [hx,hy,birth_neg_x,birth_neg_y,parents_neg_x,parents_neg_y] using h
  intro u v hu hv nonzero
  by_cases axes : u=0 ∨ v=0
  · exact birth_axis_rule _ _ hu hv axes nonzero
  let k := u.natAbs+v.natAbs+4
  let l := 2^(k+1)
  have e : ((u.natAbs:ℕ):ℤ)=u := by simp [abs_of_nonneg hu]
  have f : ((v.natAbs:ℕ):ℤ)=v := by simp [abs_of_nonneg hv]
  have hw : (k:ℤ)<(l:ℤ) := by exact_mod_cast below_width k
  have sumk : (k:ℤ) = u+v+4 := by simp only [k,Nat.cast_add,Nat.cast_ofNat,e,f]
  have uk : u+1<(l:ℤ) := by omega
  have vk : v+1≤(l:ℤ) := by omega
  have within (a b : ℤ) (ha : 0≤a) (ha' : a<(l:ℤ)) (hb : 0≤b) (hb' : b≤(l:ℤ)) :
      birth a b = clock k a b := by
    have h := birth_in_window k (x := a) (y := b)
    rw [abs_of_nonneg ha,abs_of_nonneg hb] at h
    exact h ha' hb'
  simp only [parents]
  rw [within u v hu (by omega) hv (by omega),
    within (u-1) v (by omega) (by omega) hv (by omega),
    within (u+1) v (by omega) uk hv (by omega),
    within u (v-1) hu (by omega) (by omega) (by omega),
    within u (v+1) hu (by omega) (by omega) vk]
  exact all k u v (by omega) (by omega) (by omega) (by omega)

end OpenMath.A336532.CentreTiles

namespace OpenMath.A336532.CentreTiles

open LocalGrowth

private theorem delayed {d t : ℕ} : shift d t = 0 ∨ d ≤ shift d t := by
  by_cases h : t=0 <;> simp [shift,h]

/-- In the inherited rectangle only the old top and right have a new parent.
Any new parent there is born too late to change the older centre. -/
private theorem old_rule {l : ℕ} {q : ℤ → ℤ → ℕ} (hl : 2 ≤ l)
    (ev : (l:ℤ)%2=0) (ih : Fits l q)
    (top : ∀ z : ℤ, 0≤z → z<l → q z l = if z%2=1 then 2*l else 0)
    (right : ∀ z : ℤ, 0≤z → z<l → q ((l:ℤ)-1) z = if z%2=1 then 2*l-1 else 0)
    (outside : ∀ a b : ℤ, a<0 ∨ b<0 ∨ (l:ℤ)≤a ∨ (l:ℤ)<b → q a b = 0)
    (x y : ℤ) (hx : 0<x) (hx' : x<l) (hy : 0<y) (hy' : y≤l) :
    expand l q x y = parents (expand l q) x y := by
  rw [old_part (by omega) hx' (by omega) hy']
  have old := ih x y hx hx' hy hy'
  by_cases par : (x+y)%2=0
  · simp only [parents,if_pos par] at old ⊢
    rw [old_part (by omega) (by omega) (by omega) hy']
    by_cases inside : x+1 < l
    · rw [old_part (by omega) inside (by omega) hy']
      exact old
    · have corner : x=(l:ℤ)-1 := by omega
      have yodd : y%2=1 := by omega
      have ylt : y<l := by omega
      have value : q x y = 2*l-1 := by rw [corner,right y (by omega) ylt,if_pos yodd]
      rw [outside (x+1) y (by omega)] at old
      rw [turned_part (by omega) (by omega) hy ylt]
      have hb := delayed (d:=2*l-1) (t:=q ((l:ℤ)-y) (x+1-(l:ℤ)+1))
      exact old.trans (later_parent (by omega) (by omega)).symm
  · simp only [parents,if_neg par] at old ⊢
    rw [old_part (by omega) hx' (by omega) (by omega)]
    by_cases inside : y+1 ≤ l
    · rw [old_part (by omega) hx' (by omega) inside]
      exact old
    · have edge : y=(l:ℤ) := by omega
      have xodd : x%2=1 := by omega
      have value : q x y = 2*l := by rw [edge,top x (by omega) hx',if_pos xodd]
      rw [outside x (y+1) (by omega)] at old
      rw [upper_part hx (by omega) (by omega) (by omega) (by omega)]
      have hb := delayed (d:=2*l) (t:=q |x-(l:ℤ)| (y+1-(l:ℤ)))
      exact old.trans (later_parent (by omega) (by omega)).symm

private theorem seam_rule {l : ℕ} {q : ℤ → ℤ → ℕ}
    (hl : 2≤l) (ev : (l:ℤ)%2=0)
    (bottom : ∀ z : ℤ, q z 0 = if z=0 then 1 else 0)
    (top : ∀ z : ℤ, 0≤z → z<l → q z l = if z%2=1 then 2*l else 0)
    (seam : ∀ z : ℤ, 0≤z → z<l → q 1 (z+1) = shift 1 (q z 1))
    (x : ℤ) (hx : (l:ℤ)≤x) (hx' : x<2*(l:ℤ)) :
    expand l q x l = parents (expand l q) x l := by
  have empty : ∀ z : ℤ, (l:ℤ)<z → expand l q z l = 0 := by
    intro z hz
    by_cases inside : z<2*(l:ℤ)
    · rw [upper_part (by omega) inside (by omega) (by omega) (by omega),sub_self,bottom,
        if_neg (abs_ne_zero.mpr (by omega)),shift_zero]
    · dsimp only [expand]
      rw [if_pos (by omega)]
  by_cases mid : x=(l:ℤ)
  · subst x
    have par : ((l:ℤ)+l)%2=0 := by omega
    rw [upper_part (by omega) (by omega) (by omega) (by omega) (by omega),
      sub_self,abs_zero,bottom,if_pos rfl,parents,if_pos par,
      old_part (by omega) (by omega) (by omega) (by omega),
      top _ (by omega) (by omega),if_pos (by omega),empty _ (by omega)]
    simp only [shift,fromParents]
    split_ifs <;> omega
  · rw [empty x (by omega)]
    by_cases par : (x+(l:ℤ))%2=0
    · rw [parents,if_pos par,empty _ (by omega),empty _ (by omega)]
      simp [fromParents]
    · rw [parents,if_neg par,turned_part hx hx' (by omega) (by omega),
        upper_part (by omega) hx' (by omega) (by omega) (by omega)]
      rw [show (l:ℤ)-((l:ℤ)-1)=1 by omega,show (l:ℤ)+1-(l:ℤ)=1 by omega,
        abs_of_nonneg (by omega),seam (x-(l:ℤ)) (by omega) (by omega),shift_shift,
        show 2*l-1+1=2*l by omega]
      simp [fromParents]

theorem tile_old (k : ℕ) (ih : Fits (2^(k+1)) (clock k))
    (x y : ℤ) (hx : 0<x) (hx' : x<((2^(k+1):ℕ):ℤ))
    (hy : 0<y) (hy' : y≤((2^(k+1):ℕ):ℤ)) :
    expand (2^(k+1)) (clock k) x y = parents (expand (2^(k+1)) (clock k)) x y := by
  apply old_rule _ _ ih (clock_top k) (clock_right k) (clock_outside k) x y hx hx' hy hy'
  · rw [pow_succ]
    have pos : 0 < 2^k := by positivity
    omega
  · push_cast
    rw [pow_succ]
    omega

theorem tile_seam (k : ℕ) (x : ℤ) (hx : ((2^(k+1):ℕ):ℤ)≤x)
    (hx' : x<2*((2^(k+1):ℕ):ℤ)) :
    expand (2^(k+1)) (clock k) x (2^(k+1):ℕ) =
      parents (expand (2^(k+1)) (clock k)) x (2^(k+1):ℕ) := by
  apply seam_rule _ _ (clock_bottom k) (clock_top k) (clock_seam k) x hx hx'
  · rw [pow_succ]
    have pos : 0 < 2^k := by positivity
    omega
  · push_cast
    rw [pow_succ]
    omega

end OpenMath.A336532.CentreTiles

namespace OpenMath.A336532.CentreTiles

/-- The quarter-turn interchanges the two parent directions. At the four
extremities we identify the neighbouring old, upper, and exterior clocks. -/
theorem turned_rule {l : ℕ} {q : ℤ → ℤ → ℕ} (ih : Fits l q) (ed : Border l q)
    (hl : 2 ≤ l) (heven : (l:ℤ)%2 = 0) {x y : ℤ} (hx : (l:ℤ) ≤ x)
    (hx' : x < 2*(l:ℤ)) (hy : 0 < y) (hy' : y < l) :
    expand l q x y = parents (expand l q) x y := by
  let u : ℤ := l-y
  let v : ℤ := x-l+1
  have hu : u = (l:ℤ)-y := rfl
  have hv : v = x-(l:ℤ)+1 := rfl
  have source := ih u v (by omega) (by omega) (by omega) (by omega)
  rw [turned_part hx hx' hy hy', ←hu, ←hv, source]
  by_cases even : (x+y)%2 = 0
  · have west : expand l q (x-1) y = shift (2*l-1) (q u (v-1)) := by
      by_cases h : x = l
      · subst x
        rw [old_part (by omega) (by omega) (by omega) (by omega),
          ed.right y (by omega) hy', if_neg (by omega),
          show v-1=0 by omega, ed.bottom u, if_neg (by omega)]
        rfl
      · rw [turned_part (by omega) (by omega) hy hy', ←hu,
          show x-1-(l:ℤ)+1=v-1 by omega]
    have east : expand l q (x+1) y = shift (2*l-1) (q u (v+1)) := by
      by_cases h : x+1 < 2*(l:ℤ)
      · rw [turned_part (by omega) h hy hy', ←hu, show x+1-(l:ℤ)+1=v+1 by omega]
      · dsimp only [expand]
        rw [if_pos (by omega), ed.outside u (v+1) (by omega)]
        rfl
    simp only [parents, if_pos even, if_neg (show (u+v)%2 ≠ 0 by omega), west, east,
      shift_parents]
  · have south : expand l q x (y-1) = shift (2*l-1) (q (u+1) v) := by
      by_cases h : 0 < y-1
      · rw [turned_part hx hx' h (by omega), ←hv, show (l:ℤ)-(y-1)=u+1 by omega]
      · rw [show y-1=0 by omega, ed.outside (u+1) v (by omega)]
        dsimp only [expand]
        split_ifs <;> first | rfl | omega
    have north : expand l q x (y+1) = shift (2*l-1) (q (u-1) v) := by
      by_cases h : y+1 < l
      · rw [turned_part hx hx' (by omega) h, ←hv, show (l:ℤ)-(y+1)=u-1 by omega]
      · rw [show y+1=(l:ℤ) by omega,
          upper_part (by omega) hx' (by omega) (by omega) (Or.inl hx),
          sub_self, abs_of_nonneg (by omega), ed.bottom, show u-1=0 by omega, ed.left]
        unfold shift
        split_ifs <;> omega
    simp only [parents, if_neg even, if_pos (show (u+v)%2=0 by omega), south, north,
      shift_parents]
    rw [parents_comm (q (u-1) v) (q (u+1) v)]

end OpenMath.A336532.CentreTiles

namespace OpenMath.A336532.CentreTiles

open LocalGrowth

theorem clock_fits (k : ℕ) : Fits (2^(k+1)) (clock k) := by
  induction k with
  | zero => exact fits_base
  | succ k ih =>
    let l := 2^(k+1)
    have size : 2 ≤ l := by
      dsimp [l]
      rw [pow_succ]
      have h : 0<2^k := by positivity
      omega
    have even : (l:ℤ)%2=0 := by dsimp [l]; rw [pow_succ]; omega
    rw [pow_succ']
    intro x y hx hx' hy hy'
    change x < ((2*l:ℕ):ℤ) at hx'
    change y ≤ ((2*l:ℕ):ℤ) at hy'
    push_cast at hx' hy'
    change expand l (clock k) x y = parents (expand l (clock k)) x y
    rcases lt_trichotomy y (l:ℤ) with below|rfl|above
    · by_cases old : x < (l:ℤ)
      · exact tile_old k ih x y hx old hy below.le
      · exact turned_rule ih (clock_border k) size even (by omega) hx' hy below
    · by_cases old : x < (l:ℤ)
      · exact tile_old k ih x _ hx old hy le_rfl
      · exact tile_seam k x (by omega) hx'
    · exact upper_rule ih (clock_border k) even hx hx' above hy'

/-- Every proposed centre time is the true growth time for the official automaton. -/
theorem clock_correct (n : ℕ) (x y : ℤ) :
    appeared (birth x y) n ↔ occupied n x y := by
  apply birth_table_correct
  · simp
  · intro u v h
    simpa [parents,vertical] using birth_parents_of_fits clock_fits u v h

end OpenMath.A336532.CentreTiles

namespace OpenMath.A336532.WindowEscape

open OMA.S_oeis_a336532 Quadrant

def PathIn (l n : ℕ) (a b : Point) : Prop :=
  Relation.ReflTransGen (fun (c d : Point) => c ∈ box l ∧ d ∈ box l ∧
    (cellGraph (toothpicks n)).Adj c d) a b

theorem PathIn.reachable {l n : ℕ} {a b : Point} (path : PathIn l n a b) :
    (cellGraph (toothpicks n)).Reachable a b := by
  apply (SimpleGraph.reachable_iff_reflTransGen _ _).mpr
  induction path with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h.2.2

theorem PathIn.next {l n : ℕ} {a b c : Point} (path : PathIn l n a b)
    (hb : b ∈ box l) (hc : c ∈ box l) (edge : (cellGraph (toothpicks n)).Adj b c) :
    PathIn l n a c := path.tail ⟨hb,hc,edge⟩

theorem PathIn.copy {l n l' n' : ℕ} {a b : Point} (path : PathIn l n a b)
    (f : Point → Point) (inside : ∀ c ∈ box l, f c ∈ box l')
    (edges : ∀ c ∈ box l, ∀ d ∈ box l, (cellGraph (toothpicks n)).Adj c d →
      (cellGraph (toothpicks n')).Adj (f c) (f d)) : PathIn l' n' (f a) (f b) := by
  induction path with
  | refl => exact .refl
  | tail _ h ih => exact ih.next (inside _ h.1) (inside _ h.2.1) (edges _ h.1 _ h.2.1 h.2.2)

def Exits (l : ℕ) (birth : Point → ℕ) : Prop :=
  ∀ c ∈ box l, ∃ d ∈ box l, PathIn l (birth c-1) c d ∧
    (birth c < birth d ∨ (d.1 = (l:ℤ)-2 ∧ birth c ≤ 2*l-1) ∨ d.2 = (l:ℤ)-1)

theorem path_along {L n : ℕ} (f : ℕ → Point) (k : ℕ)
    (inside : ∀ i, i≤k → f i ∈ box L)
    (steps : ∀ i, i<k → (cellGraph (toothpicks n)).Adj (f i) (f (i+1))) :
    PathIn L n (f 0) (f k) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    exact (ih (fun i h => inside i (by omega)) (fun i h => steps i (by omega))).next
      (inside k (by omega)) (inside _ le_rfl) (steps k (by omega))

end OpenMath.A336532.WindowEscape

namespace OpenMath.A336532.WindowEscape

open OMA.S_oeis_a336532 WallClock WallTransport
open CellTiles (side)

theorem centre_in_window (k : ℕ) {x y : ℤ} (hx : 0≤x) (hx' : x<(side k:ℤ))
    (hy : 0≤y) (hy' : y≤(side k:ℤ)) : CentreTiles.birth x y = CentreTiles.clock k x y := by
  have h := CentreTiles.birth_in_window k (x := x) (y := y)
  rw [abs_of_nonneg hx,abs_of_nonneg hy] at h
  exact h hx' hy'

theorem v_in_window (k : ℕ) {x y : ℤ} (hx : 0≤x) (hx' : x<(side k:ℤ))
    (hy : 0≤y) (hy' : y<(side k:ℤ)) :
    vTime CentreTiles.birth x y = vTime (CentreTiles.clock k) x y := by
  rw [v_eq,v_eq]
  split <;> exact centre_in_window k hx hx' (by omega) (by omega)

theorem h_in_window (k : ℕ) {x y : ℤ} (hx : 0≤x) (hx' : x+1<(side k:ℤ))
    (hy : 0≤y) (hy' : y≤(side k:ℤ)) :
    hTime CentreTiles.birth x y = hTime (CentreTiles.clock k) x y := by
  rw [h_eq,h_eq]
  split <;> exact centre_in_window k (by omega) (by omega) hy hy'

theorem side_even (k : ℕ) : (side k:ℤ)%2=0 := by
  dsimp [side]
  rw [pow_succ]
  omega

theorem right_date (k : ℕ) {y : ℤ} (hy : 0≤y) (hy' : y<(side k:ℤ)) :
    vTime CentreTiles.birth ((side k:ℤ)-1) y = 2*side k-1 := by
  have ge := CellTiles.side_ge k
  rw [v_in_window k (by omega) (by omega) hy hy']
  exact right_edge (CentreTiles.clock_border k) (side_even k) hy hy'

theorem top_date (k : ℕ) {x : ℤ} (hx : 0≤x) (hx' : x<(side k:ℤ)-1) :
    hTime CentreTiles.birth x (side k:ℤ) = 2*side k := by
  rw [h_in_window k hx (by omega) (by positivity) le_rfl]
  exact top_edge (l := side k) (CentreTiles.clock_border k) (side_even k) hx (by omega)

theorem west_strip_date (k : ℕ) {y : ℤ} (hy : (side k:ℤ)≤y) (hy' : y<2*(side k:ℤ)) :
    vTime CentreTiles.birth 1 y = 4*side k-1 := by
  let l := side k
  have ge : 2≤l := CellTiles.side_ge k
  have size : (side (k+1):ℤ)=2*(l:ℤ) := by rw [CellTiles.side_succ]; push_cast; rfl
  have ed : CentreTiles.Border l (CentreTiles.clock k) := CentreTiles.clock_border k
  have ev : (l:ℤ)%2=0 := side_even k
  change (l:ℤ)≤y at hy
  change y<2*(l:ℤ) at hy'
  change vTime CentreTiles.birth 1 y = 4*l-1
  rw [v_in_window (k+1) (by decide) (by omega) (by omega) (by omega),CentreTiles.clock]
  change vTime (CentreTiles.expand l _) 1 y = _
  rw [upper_v ed ev (by decide) (by omega) hy]
  have e : |1-(l:ℤ)| = (l:ℤ)-1 := by rw [abs_of_nonpos (by omega)]; omega
  change CentreTiles.shift (2*l) (vTime (CentreTiles.clock k) |1-(l:ℤ)| (y-l)) = 4*l-1
  rw [e,right_edge ed ev (by omega) (by omega)]
  unfold CentreTiles.shift
  split_ifs <;> omega

theorem south_strip_date (k : ℕ) {x : ℤ} (hx : (side k:ℤ)-1≤x) (hx' : x<2*(side k:ℤ)-1) :
    hTime CentreTiles.birth x 1 = 4*side k-2 := by
  let l := side k
  have ge : 2≤l := CellTiles.side_ge k
  have size : (side (k+1):ℤ)=2*(l:ℤ) := by rw [CellTiles.side_succ]; push_cast; rfl
  have ed : CentreTiles.Border l (CentreTiles.clock k) := CentreTiles.clock_border k
  have ev : (l:ℤ)%2=0 := side_even k
  change (l:ℤ)-1≤x at hx
  change x<2*(l:ℤ)-1 at hx'
  change hTime CentreTiles.birth x 1 = 4*l-2
  rw [h_in_window (k+1) (by omega) (by omega) (by decide) (by omega),CentreTiles.clock]
  change hTime (CentreTiles.expand l _) x 1 = _
  rw [turned_h ed ev hx (by omega) (by decide) (by omega)]
  rw [right_edge ed ev (by omega) (by omega)]
  unfold CentreTiles.shift
  split_ifs <;> omega

theorem east_before {n : ℕ} {x y : ℤ} (before : n < vTime CentreTiles.birth (x+1) y) :
    (cellGraph (toothpicks n)).Adj (x,y) (x+1,y) := by
  rw [adj_east,v_wall_clock CentreTiles.clock_correct]
  exact fun h => Nat.not_le_of_lt before h.2

theorem north_before {n : ℕ} {x y : ℤ} (before : n < hTime CentreTiles.birth x (y+1)) :
    (cellGraph (toothpicks n)).Adj (x,y) (x,y+1) := by
  rw [adj_north,h_wall_clock CentreTiles.clock_correct]
  exact fun h => Nat.not_le_of_lt before h.2

end OpenMath.A336532.WindowEscape

namespace OpenMath.A336532.CutTiles

open OMA.S_oeis_a336532 WallClock WallTransport CellTiles

private abbrev a := CellTiles.birth
private abbrev q := CentreTiles.birth

private theorem pos_v {x y : ℤ} (hx : 0<x) (hy : 0≤y) :
    sealed (vTime q x y) (a (x-1) y) (a x y) := by
  let k := level x y
  have box := mem_level (le_of_lt hx) hy
  have bounds : 0≤x ∧ x<(side k:ℤ)-1 ∧ 0≤y ∧ y<(side k:ℤ) := (Quadrant.mem_box _ _ _).mp box
  have left : (x-1,y) ∈ Quadrant.box (side k) := (Quadrant.mem_box ..).mpr (by
    omega)
  change sealed (vTime CentreTiles.birth x y) (birth (x-1) y) (birth x y)
  rw [birth_eq_clock_of_mem k left,birth_eq_clock_of_mem k box,
    WindowEscape.v_in_window k (by omega) (by omega) hy bounds.2.2.2]
  exact (window_cuts k).vert _ _ hx bounds.2.1 hy bounds.2.2.2

private theorem pos_h {x y : ℤ} (hx : 0≤x) (hy : 0<y) :
    sealed (hTime q x y) (a x (y-1)) (a x y) := by
  let k := level x y
  have box := mem_level hx (le_of_lt hy)
  have bounds : 0≤x ∧ x<(side k:ℤ)-1 ∧ 0≤y ∧ y<(side k:ℤ) := (Quadrant.mem_box _ _ _).mp box
  have below : (x,y-1) ∈ Quadrant.box (side k) := (Quadrant.mem_box ..).mpr (by
    omega)
  change sealed (hTime CentreTiles.birth x y) (birth x (y-1)) (birth x y)
  rw [birth_eq_clock_of_mem k below,birth_eq_clock_of_mem k box,
    WindowEscape.h_in_window k hx (by omega) (by omega) (by omega)]
  exact (window_cuts k).hor _ _ hx bounds.2.1 hy bounds.2.2.2

private theorem v_x (x y : ℤ) : vTime q (-x) y = vTime q x y := by
  have p : (-x+y)%2=0 ↔ (x+y)%2=0 := by omega
  simp only [v_eq,p,q,CentreTiles.birth_neg_x]

private theorem v_y (x y : ℤ) : vTime q x (-y-1) = vTime q x y := by
  have p : (x+(-y-1))%2=0 ↔ ¬(x+y)%2=0 := by omega
  simp only [v_eq,p]
  by_cases par : (x+y)%2=0 <;> simp only [par,if_true,if_false,not_false_eq_true,not_true_eq_false,q,show -(y+1)+1=-y by omega,show -y-1=-(y+1) by omega,CentreTiles.birth_neg_y]

private theorem h_y (x y : ℤ) : hTime q x (-y) = hTime q x y := by
  have p : (x+-y)%2=0 ↔ (x+y)%2=0 := by omega
  simp only [h_eq,p,q,CentreTiles.birth_neg_y]

private theorem h_x (x y : ℤ) : hTime q (-x-1) y = hTime q x y := by
  have p : (-x-1+y)%2=0 ↔ ¬(x+y)%2=0 := by omega
  simp only [h_eq,p]
  by_cases par : (x+y)%2=0 <;> simp only [par,if_true,if_false,not_false_eq_true,not_true_eq_false,q,show -(x+1)+1=-x by omega,show -x-1=-(x+1) by omega,CentreTiles.birth_neg_x]

theorem all_v (x y : ℤ) : sealed (vTime CentreTiles.birth x y)
    (CellTiles.birth (x-1) y) (CellTiles.birth x y) := by
  have half (u : ℤ) (hu : 0<u) (v : ℤ) : sealed (vTime q u v) (a (u-1) v) (a u v) := by
    by_cases hv : 0≤v
    · exact pos_v hu hv
    · have h := pos_v (x:=u) (y:=-v-1) hu (by omega)
      simpa only [v_y,a,birth_reflect_y] using h
  rcases lt_trichotomy x 0 with neg|rfl|pos
  · have h := sealed_symm (half (-x) (by omega) y)
    rw [v_x,show -x=-(x-1)-1 by omega] at h
    simpa only [a,birth_reflect_x,show -(x-1)-1-1=-x-1 by omega] using h
  · exact Or.inl (birth_reflect_x 0 y)
  · exact half _ pos _

theorem all_h (x y : ℤ) : sealed (hTime CentreTiles.birth x y)
    (CellTiles.birth x (y-1)) (CellTiles.birth x y) := by
  have half (u v : ℤ) (hv : 0<v) : sealed (hTime q u v) (a u (v-1)) (a u v) := by
    by_cases hu : 0≤u
    · exact pos_h hu hv
    · have h := pos_h (x:=-u-1) (y:=v) (by omega) hv
      simpa only [h_x,a,birth_reflect_x] using h
  rcases lt_trichotomy y 0 with neg|rfl|pos
  · have h := sealed_symm (half x (-y) (by omega))
    rw [h_y,show -y=-(y-1)-1 by omega] at h
    simpa only [a,birth_reflect_y,show -(y-1)-1-1=-y-1 by omega] using h
  · exact Or.inl (birth_reflect_y x 0)
  · exact half _ _ pos

/-- All boundaries between unlike enclosure dates close by the earlier date
in the original toothpick automaton on the entire integer plane. -/
theorem physical_cut (c d : Point) (earlier : birth c.1 c.2 < birth d.1 d.2) :
    ¬(cellGraph (toothpicks (birth c.1 c.2))).Adj c d := by
  apply cut_of_clocks CentreTiles.clock_correct (fun p => birth p.1 p.2) _ _ c d earlier
  · intro x y ne
    have h := all_v (x+1) y
    rw [add_sub_cancel_right] at h
    have hit := h.resolve_left ne
    exact ⟨hit.1,le_min hit.2.1 hit.2.2⟩
  · intro x y ne
    have h := all_h x (y+1)
    rw [add_sub_cancel_right] at h
    have hit := h.resolve_left ne
    exact ⟨hit.1,le_min hit.2.1 hit.2.2⟩

end OpenMath.A336532.CutTiles

namespace OpenMath.A336532.WindowEscape

open OMA.S_oeis_a336532 Quadrant
open CellTiles (side pieceTime)

abbrev age (k : ℕ) (p : Point) : ℕ := CellTiles.clock k p.1 p.2

def CanStop (l : ℕ) (f : Point → ℕ) (t : ℕ) (d : Point) : Prop :=
  t < f d ∨ (d.1=(l:ℤ)-2 ∧ t≤2*l-1) ∨ d.2=(l:ℤ)-1

def CanExit (l : ℕ) (f : Point → ℕ) (t : ℕ) (c : Point) : Prop :=
  ∃ d ∈ box l, PathIn l (t-1) c d ∧ CanStop l f t d

theorem CanExit.stop {l : ℕ} {f : Point → ℕ} {t : ℕ} {d : Point} (hd : d∈box l)
    (s : CanStop l f t d) : CanExit l f t d := ⟨d,hd,.refl,s⟩

theorem CanExit.step {l : ℕ} {f : Point → ℕ} {t : ℕ} {d e : Point} (hd : d∈box l)
    (he : e∈box l) (edge : (cellGraph (toothpicks (t-1))).Adj d e)
    (stop : CanStop l f t e) : CanExit l f t d :=
  ⟨e,he,Relation.ReflTransGen.single ⟨hd,he,edge⟩,stop⟩

theorem CanExit.prepend {l : ℕ} {f : Point → ℕ} {t : ℕ} {a b : Point}
    (path : PathIn l (t-1) a b) (exit : CanExit l f t b) : CanExit l f t a := by
  obtain ⟨e,he,tail,stop⟩ := exit
  exact ⟨e,he,Relation.ReflTransGen.trans path tail,stop⟩

theorem later_new (k : ℕ) {p : Point} (hp : p ∈ box (2*side k)) (out : p ∉ box (side k)) :
    2*side k < age (k+1) p := by
  let l := side k
  have hl : 2≤l := CellTiles.side_ge k
  obtain ⟨j,q,hq,rfl⟩ := box_cover hl p hp
  change 2*l < CellTiles.clock (k+1) _ _
  rw [CellTiles.clock_embed k j q hq]
  cases j with
  | old => exact (out hq).elim
  | upperLeft | upperRight | turned =>
    have h3 := (CellTiles.clock_bounds k _ _ hq).1
    dsimp only [pieceTime]
    omega
  | south | west => dsimp only [pieceTime]; omega

theorem old_portal (k : ℕ) {t : ℕ} {d : Point} (hd : d∈box (side k))
    (tlo : 0<t) (tmax : t≤2*side k)
    (portal : (d.1=(side k:ℤ)-2 ∧ t≤2*side k-1) ∨ d.2=(side k:ℤ)-1) :
    CanExit (2*side k) (age (k+1)) t d := by
  let l := side k
  have hl : 2≤l := CellTiles.side_ge k
  have hb : d∈box (2*l) := embed_box hl .old d hd
  rcases d with ⟨x,y⟩
  obtain ⟨x₀,x₁,y₀,y₁⟩ := (mem_box l x y).mp hd
  rcases portal with ⟨wall,tb⟩|wall
  · change x=(l:ℤ)-2 at wall
    have dest : (x+1,y)∈box (2*l) := by rw [mem_box]; push_cast; omega
    have notold : (x+1,y)∉box l := by rw [mem_box]; omega
    apply CanExit.step hb dest (east_before _) (Or.inl (lt_of_le_of_lt tmax (later_new k dest notold)))
    rw [show x+1=(l:ℤ)-1 by omega, right_date k y₀ y₁]
    omega
  · change y=(l:ℤ)-1 at wall
    have dest : (x,y+1)∈box (2*l) := by rw [mem_box]; push_cast; omega
    have notold : (x,y+1)∉box l := by rw [mem_box]; omega
    apply CanExit.step hb dest (north_before _) (Or.inl (lt_of_le_of_lt tmax (later_new k dest notold)))
    rw [show y+1=(l:ℤ) by omega,top_date k x₀ x₁]
    omega

private theorem left_to_west (k : ℕ) {t : ℕ} {y : ℤ}
    (y₀ : 0≤y) (y₁ : y<(side k:ℤ)) (tb : t≤2*side k-1) :
    CanExit (2*side k) (age (k+1)) (2*side k+t) (1,(side k:ℤ)+y) := by
  let l := side k
  have hl : 2≤l := CellTiles.side_ge k
  change y<(l:ℤ) at y₁
  have target : (y,0)∈domain l .west := by simp [domain,y₀]; exact y₁
  have dest := embed_box hl .west (y,0) target
  have time := CellTiles.clock_embed k .west (y,0) target
  change age (k+1) (0,(l:ℤ)+y)=4*l at time
  change (0,(l:ℤ)+y)∈box (2*l) at dest
  have start : (1,(l:ℤ)+y) ∈ box (2*l) := by
    rw [mem_box]; push_cast; simp only [true_and]; omega
  apply CanExit.step start dest _ (Or.inl (by rw [time]; omega))
  apply SimpleGraph.Adj.symm
  apply east_before (x := 0)
  rw [show (0:ℤ)+1=1 by decide,west_strip_date k (by omega) (by omega)]
  omega

private theorem turned_to_south (k : ℕ) {t : ℕ} {y : ℤ}
    (y₀ : 0≤y) (y₁ : y<(side k:ℤ)) (tb : t≤2*side k-1) :
    CanExit (2*side k) (age (k+1)) (2*side k-1+t) ((side k:ℤ)-1+y,1) := by
  let l := side k
  have hl : 2≤l := CellTiles.side_ge k
  change y<(l:ℤ) at y₁
  have target : (y,0)∈domain l .south := by simp [domain,y₀]; exact y₁
  have dest := embed_box hl .south (y,0) target
  have time := CellTiles.clock_embed k .south (y,0) target
  change age (k+1) ((l:ℤ)-1+y,0)=4*l-1 at time
  change ((l:ℤ)-1+y,0)∈box (2*l) at dest
  have start : ((l:ℤ)-1+y,1) ∈ box (2*l) := by
    rw [mem_box]; push_cast; simp only [true_and]; omega
  apply CanExit.step start dest _ (Or.inl (by rw [time]; omega))
  apply SimpleGraph.Adj.symm
  apply north_before (y := 0)
  rw [show (0:ℤ)+1=1 by decide,south_strip_date k (by omega) (by omega)]
  omega


theorem core_portal (k : ℕ) (j : Piece) (hs : j≠.south) (hw : j≠.west)
    {t : ℕ} {d : Point} (hd : d∈box (side k)) (ht : 3≤t) (ht' : t≤2*side k)
    (stop : CanStop (side k) (age k) t d) :
    CanExit (2*side k) (age (k+1)) (pieceTime (side k) j t) (embed (side k) j d) := by
  let l := side k
  have hl : 2≤l := CellTiles.side_ge k
  have domain' : d ∈ domain l j := by cases j <;> first | exact hd | contradiction
  have inside := embed_box hl j d domain'
  rcases stop with later|portal
  · apply CanExit.stop inside (Or.inl _)
    have time := CellTiles.clock_embed k j d domain'
    change age (k+1) (embed l j d) = pieceTime l j (age k d) at time
    rw [time]
    cases j <;> simp_all [pieceTime,l]
  · rcases d with ⟨x,y⟩
    obtain ⟨x₀,x₁,y₀,y₁⟩ := (mem_box l x y).mp hd
    cases j with
    | old => exact old_portal k (t := t) hd (by omega) ht' portal
    | south => contradiction
    | west => contradiction
    | upperLeft =>
      rcases portal with ⟨r,tb⟩|top
      · change x=(l:ℤ)-2 at r
        change CanExit _ _ (2*l+t) ((l:ℤ)-1-x,(l:ℤ)+y)
        rw [show (l:ℤ)-1-x=1 by omega]
        exact left_to_west k y₀ y₁ tb
      · apply CanExit.stop inside (Or.inr (Or.inr _))
        change y=(l:ℤ)-1 at top
        change (l:ℤ)+y=((2*l:ℕ):ℤ)-1
        push_cast
        omega
    | upperRight =>
      apply CanExit.stop inside
      rcases portal with ⟨r,tb⟩|top
      · apply Or.inr (Or.inl _)
        change x=(l:ℤ)-2 at r
        change (l:ℤ)+x=((2*l:ℕ):ℤ)-2 ∧ 2*l+t≤2*(2*l)-1
        push_cast
        omega
      · apply Or.inr (Or.inr _)
        change y=(l:ℤ)-1 at top
        change (l:ℤ)+y=((2*l:ℕ):ℤ)-1
        push_cast
        omega
    | turned =>
      rcases portal with ⟨r,tb⟩|top
      · change x=(l:ℤ)-2 at r
        change CanExit _ _ (2*l-1+t) ((l:ℤ)-1+y,(l:ℤ)-1-x)
        rw [show (l:ℤ)-1-x=1 by omega]
        exact turned_to_south k y₀ y₁ tb
      · apply CanExit.stop inside (Or.inr (Or.inl _))
        change y=(l:ℤ)-1 at top
        change (l:ℤ)-1+y=((2*l:ℕ):ℤ)-2 ∧ 2*l-1+t≤2*(2*l)-1
        push_cast
        omega

end OpenMath.A336532.WindowEscape

namespace OpenMath.A336532.WindowEscape

open OMA.S_oeis_a336532 Quadrant WallClock WallTransport
open CellTiles (side)

def copyDelay (l : ℕ) : Piece → ℕ
  | .upperLeft | .upperRight => 2*l
  | .turned => 2*l-1
  | _ => 0

private theorem appeared_shift {t n d : ℕ} :
    LocalGrowth.appeared (CentreTiles.shift d t) (n+d) ↔ LocalGrowth.appeared t n := by
  unfold CentreTiles.shift LocalGrowth.appeared
  split <;> omega

private theorem east_open (n : ℕ) (x y : ℤ) :
    (cellGraph (toothpicks n)).Adj (x,y) (x+1,y) ↔
      ¬LocalGrowth.appeared (vTime CentreTiles.birth (x+1) y) n := by
  rw [adj_east,v_wall_clock CentreTiles.clock_correct]

private theorem north_open (n : ℕ) (x y : ℤ) :
    (cellGraph (toothpicks n)).Adj (x,y) (x,y+1) ↔
      ¬LocalGrowth.appeared (hTime CentreTiles.birth x (y+1)) n := by
  rw [adj_north,h_wall_clock CentreTiles.clock_correct]

private theorem upperLeft_east {k n : ℕ} {x y : ℤ}
    (hc : (x,y)∈box (side k)) (hd : (x+1,y)∈box (side k))
    (ha : (cellGraph (toothpicks n)).Adj (x,y) (x+1,y)) :
    (cellGraph (toothpicks (n+copyDelay (side k) .upperLeft))).Adj
      (embed (side k) .upperLeft (x,y)) (embed (side k) .upperLeft (x+1,y)) := by
  let l : ℤ := side k
  obtain ⟨x0,xL,y0,yL⟩ := (mem_box _ _ _).mp hc
  obtain ⟨u0,uL,v0,vL⟩ := (mem_box _ _ _).mp hd
  have size : (side (k+1) : ℤ)=2*l := by rw [CellTiles.side_succ]; push_cast; rfl
  have ge : (2:ℤ)≤l := by dsimp only [l]; exact_mod_cast CellTiles.side_ge k
  change x<l-1 at xL
  change y<l at yL
  change x+1<l-1 at uL
  change y<l at vL
  have date : vTime CentreTiles.birth ((l-2-x)+1) (l+y) =
      CentreTiles.shift (2*side k) (vTime CentreTiles.birth (x+1) y) := by
    rw [v_in_window (k+1) (by omega) (by omega) (by omega) (by omega),
      v_in_window k (by omega) (by change _ < l; omega) (by omega) (by change _ < l; omega),
      CentreTiles.clock]
    have ed : CentreTiles.Border (side k) (CentreTiles.clock k) := CentreTiles.clock_border k
    rw [upper_v ed (side_even k) (by omega) (by omega) (by omega)]
    rw [abs_of_neg (by dsimp only [l] at *; omega)]
    congr 2 <;> dsimp only [l] at * <;> omega
  have source := (east_open n x y).mp ha
  have copy := (east_open (n+(2*side k)) (l-2-x) (l+y)).mpr
    (by rw [date,appeared_shift]; exact source)
  convert copy.symm using 1 <;> simp [embed,copyDelay,l,Prod.ext_iff] <;> omega

private theorem upperRight_east {k n : ℕ} {x y : ℤ}
    (hc : (x,y)∈box (side k)) (hd : (x+1,y)∈box (side k))
    (ha : (cellGraph (toothpicks n)).Adj (x,y) (x+1,y)) :
    (cellGraph (toothpicks (n+copyDelay (side k) .upperRight))).Adj
      (embed (side k) .upperRight (x,y)) (embed (side k) .upperRight (x+1,y)) := by
  let l : ℤ := side k
  obtain ⟨x0,xL,y0,yL⟩ := (mem_box _ _ _).mp hc
  obtain ⟨u0,uL,v0,vL⟩ := (mem_box _ _ _).mp hd
  have size : (side (k+1) : ℤ)=2*l := by rw [CellTiles.side_succ]; push_cast; rfl
  have ge : (2:ℤ)≤l := by dsimp only [l]; exact_mod_cast CellTiles.side_ge k
  change x<l-1 at xL
  change y<l at yL
  change x+1<l-1 at uL
  change y<l at vL
  have date : vTime CentreTiles.birth ((l+x)+1) (l+y) =
      CentreTiles.shift (2*side k) (vTime CentreTiles.birth (x+1) y) := by
    rw [v_in_window (k+1) (by omega) (by omega) (by omega) (by omega),
      v_in_window k (by omega) (by change _ < l; omega) (by omega) (by change _ < l; omega),
      CentreTiles.clock]
    have ed : CentreTiles.Border (side k) (CentreTiles.clock k) := CentreTiles.clock_border k
    rw [upper_v ed (side_even k) (by omega) (by omega) (by omega)]
    rw [abs_of_nonneg (by dsimp only [l] at *; omega)]
    congr 2 <;> dsimp only [l] at * <;> omega
  have source := (east_open n x y).mp ha
  have copy := (east_open (n+(2*side k)) (l+x) (l+y)).mpr
    (by rw [date,appeared_shift]; exact source)
  convert copy using 1 <;> simp [embed,copyDelay,l,Prod.ext_iff]; omega

private theorem turned_east {k n : ℕ} {x y : ℤ}
    (hc : (x,y)∈box (side k)) (hd : (x+1,y)∈box (side k))
    (ha : (cellGraph (toothpicks n)).Adj (x,y) (x+1,y)) :
    (cellGraph (toothpicks (n+copyDelay (side k) .turned))).Adj
      (embed (side k) .turned (x,y)) (embed (side k) .turned (x+1,y)) := by
  let l : ℤ := side k
  obtain ⟨x0,xL,y0,yL⟩ := (mem_box _ _ _).mp hc
  obtain ⟨u0,uL,v0,vL⟩ := (mem_box _ _ _).mp hd
  have size : (side (k+1) : ℤ)=2*l := by rw [CellTiles.side_succ]; push_cast; rfl
  have ge : (2:ℤ)≤l := by dsimp only [l]; exact_mod_cast CellTiles.side_ge k
  change x<l-1 at xL
  change y<l at yL
  change x+1<l-1 at uL
  change y<l at vL
  have date : hTime CentreTiles.birth (l-1+y) ((l-2-x)+1) =
      CentreTiles.shift (2*side k-1) (vTime CentreTiles.birth (x+1) y) := by
    rw [h_in_window (k+1) (by omega) (by omega) (by omega) (by omega),
      v_in_window k (by omega) (by change _ < l; omega) (by omega) (by change _ < l; omega),
      CentreTiles.clock]
    have ed : CentreTiles.Border (side k) (CentreTiles.clock k) := CentreTiles.clock_border k
    rw [turned_h ed (side_even k) (by omega) (by omega) (by omega) (by omega)]
    congr 2 <;> dsimp only [l] at * <;> omega
  have source := (east_open n x y).mp ha
  have copy := (north_open (n+(2*side k-1)) (l-1+y) (l-2-x)).mpr
    (by rw [date,appeared_shift]; exact source)
  convert copy.symm using 1 <;> simp [embed,copyDelay,l,Prod.ext_iff] <;> omega

private theorem upperLeft_north {k n : ℕ} {x y : ℤ}
    (hc : (x,y)∈box (side k)) (hd : (x,y+1)∈box (side k))
    (ha : (cellGraph (toothpicks n)).Adj (x,y) (x,y+1)) :
    (cellGraph (toothpicks (n+copyDelay (side k) .upperLeft))).Adj
      (embed (side k) .upperLeft (x,y)) (embed (side k) .upperLeft (x,y+1)) := by
  let l : ℤ := side k
  obtain ⟨x0,xL,y0,yL⟩ := (mem_box _ _ _).mp hc
  obtain ⟨u0,uL,v0,vL⟩ := (mem_box _ _ _).mp hd
  have size : (side (k+1) : ℤ)=2*l := by rw [CellTiles.side_succ]; push_cast; rfl
  have ge : (2:ℤ)≤l := by dsimp only [l]; exact_mod_cast CellTiles.side_ge k
  change x<l-1 at xL
  change y<l at yL
  change x<l-1 at uL
  change y+1<l at vL
  have date : hTime CentreTiles.birth (l-1-x) ((l+y)+1) =
      CentreTiles.shift (2*side k) (hTime CentreTiles.birth x (y+1)) := by
    rw [h_in_window (k+1) (by omega) (by omega) (by omega) (by omega),
      h_in_window k (by omega) (by change _ < l; omega) (by omega) (by change _ ≤ l; omega),
      CentreTiles.clock]
    have ed : CentreTiles.Border (side k) (CentreTiles.clock k) := CentreTiles.clock_border k
    rw [upper_h ed (by omega) (by omega) (by omega)]
    rw [if_pos (by dsimp only [l] at *; omega)]
    congr 2 <;> dsimp only [l] at * <;> omega
  have source := (north_open n x y).mp ha
  have copy := (north_open (n+(2*side k)) (l-1-x) (l+y)).mpr
    (by rw [date,appeared_shift]; exact source)
  convert copy using 1 <;> simp [embed,copyDelay,l,Prod.ext_iff]; omega

private theorem upperRight_north {k n : ℕ} {x y : ℤ}
    (hc : (x,y)∈box (side k)) (hd : (x,y+1)∈box (side k))
    (ha : (cellGraph (toothpicks n)).Adj (x,y) (x,y+1)) :
    (cellGraph (toothpicks (n+copyDelay (side k) .upperRight))).Adj
      (embed (side k) .upperRight (x,y)) (embed (side k) .upperRight (x,y+1)) := by
  let l : ℤ := side k
  obtain ⟨x0,xL,y0,yL⟩ := (mem_box _ _ _).mp hc
  obtain ⟨u0,uL,v0,vL⟩ := (mem_box _ _ _).mp hd
  have size : (side (k+1) : ℤ)=2*l := by rw [CellTiles.side_succ]; push_cast; rfl
  have ge : (2:ℤ)≤l := by dsimp only [l]; exact_mod_cast CellTiles.side_ge k
  change x<l-1 at xL
  change y<l at yL
  change x<l-1 at uL
  change y+1<l at vL
  have date : hTime CentreTiles.birth (l+x) ((l+y)+1) =
      CentreTiles.shift (2*side k) (hTime CentreTiles.birth x (y+1)) := by
    rw [h_in_window (k+1) (by omega) (by omega) (by omega) (by omega),
      h_in_window k (by omega) (by change _ < l; omega) (by omega) (by change _ ≤ l; omega),
      CentreTiles.clock]
    have ed : CentreTiles.Border (side k) (CentreTiles.clock k) := CentreTiles.clock_border k
    rw [upper_h ed (by omega) (by omega) (by omega)]
    rw [if_neg (by dsimp only [l] at *; omega)]
    congr 2 <;> dsimp only [l] at * <;> omega
  have source := (north_open n x y).mp ha
  have copy := (north_open (n+(2*side k)) (l+x) (l+y)).mpr
    (by rw [date,appeared_shift]; exact source)
  convert copy using 1 <;> simp [embed,copyDelay,l,Prod.ext_iff]; omega

private theorem turned_north {k n : ℕ} {x y : ℤ}
    (hc : (x,y)∈box (side k)) (hd : (x,y+1)∈box (side k))
    (ha : (cellGraph (toothpicks n)).Adj (x,y) (x,y+1)) :
    (cellGraph (toothpicks (n+copyDelay (side k) .turned))).Adj
      (embed (side k) .turned (x,y)) (embed (side k) .turned (x,y+1)) := by
  let l : ℤ := side k
  obtain ⟨x0,xL,y0,yL⟩ := (mem_box _ _ _).mp hc
  obtain ⟨u0,uL,v0,vL⟩ := (mem_box _ _ _).mp hd
  have size : (side (k+1) : ℤ)=2*l := by rw [CellTiles.side_succ]; push_cast; rfl
  have ge : (2:ℤ)≤l := by dsimp only [l]; exact_mod_cast CellTiles.side_ge k
  change x<l-1 at xL
  change y<l at yL
  change x<l-1 at uL
  change y+1<l at vL
  have date : vTime CentreTiles.birth ((l-1+y)+1) (l-1-x) =
      CentreTiles.shift (2*side k-1) (hTime CentreTiles.birth x (y+1)) := by
    rw [v_in_window (k+1) (by omega) (by omega) (by omega) (by omega),
      h_in_window k (by omega) (by change _ < l; omega) (by omega) (by change _ ≤ l; omega),
      CentreTiles.clock]
    have ed : CentreTiles.Border (side k) (CentreTiles.clock k) := CentreTiles.clock_border k
    rw [turned_v ed (CellTiles.side_ge k) (by omega) (by omega) (by omega) (by omega)]
    congr 2 <;> dsimp only [l] at * <;> omega
  have source := (north_open n x y).mp ha
  have copy := (east_open (n+(2*side k-1)) (l-1+y) (l-1-x)).mpr
    (by rw [date,appeared_shift]; exact source)
  convert copy using 1 <;> simp [embed,copyDelay,l,Prod.ext_iff]; omega

private theorem map_east {k n : ℕ} {j : Piece} (hs : j≠.south) (hw : j≠.west)
    {x y : ℤ} (hc : (x,y)∈box (side k)) (hd : (x+1,y)∈box (side k))
    (a : (cellGraph (toothpicks n)).Adj (x,y) (x+1,y)) :
    (cellGraph (toothpicks (n+copyDelay (side k) j))).Adj
      (embed (side k) j (x,y)) (embed (side k) j (x+1,y)) := by
  cases j
  · simpa [embed,copyDelay] using a
  · exact upperLeft_east hc hd a
  · exact upperRight_east hc hd a
  · exact turned_east hc hd a
  · exact False.elim (hs rfl)
  · exact False.elim (hw rfl)

private theorem map_north {k n : ℕ} {j : Piece} (hs : j≠.south) (hw : j≠.west)
    {x y : ℤ} (hc : (x,y)∈box (side k)) (hd : (x,y+1)∈box (side k))
    (a : (cellGraph (toothpicks n)).Adj (x,y) (x,y+1)) :
    (cellGraph (toothpicks (n+copyDelay (side k) j))).Adj
      (embed (side k) j (x,y)) (embed (side k) j (x,y+1)) := by
  cases j
  · simpa [embed,copyDelay] using a
  · exact upperLeft_north hc hd a
  · exact upperRight_north hc hd a
  · exact turned_north hc hd a
  · exact False.elim (hs rfl)
  · exact False.elim (hw rfl)

/-- Every open internal step survives in each copy at its translated stage. -/
theorem copy_adj {k n : ℕ} {j : Piece} (hs : j≠.south) (hw : j≠.west)
    {c d : Point} (hc : c∈box (side k)) (hd : d∈box (side k))
    (a : (cellGraph (toothpicks n)).Adj c d) :
    (cellGraph (toothpicks (n+copyDelay (side k) j))).Adj
      (embed (side k) j c) (embed (side k) j d) := by
  rcases c with ⟨x,y⟩
  rcases d with ⟨u,v⟩
  rcases a.2 with (⟨he,_⟩|⟨he,_⟩)|(⟨he,_⟩|⟨he,_⟩)
  · obtain ⟨rfl,rfl⟩ : u=x+1 ∧ v=y := by simpa using he
    exact map_east hs hw hc hd a
  · obtain ⟨rfl,rfl⟩ : u=x ∧ v=y+1 := by simpa using he
    exact map_north hs hw hc hd a
  · obtain ⟨rfl,rfl⟩ : x=u+1 ∧ y=v := by simpa using he
    exact (map_east hs hw hd hc a.symm).symm
  · obtain ⟨rfl,rfl⟩ : x=u ∧ y=v+1 := by simpa using he
    exact (map_north hs hw hd hc a.symm).symm

/-- An internal path is carried whole by a translated, reflected, or rotated copy. -/
theorem PathIn.transported {k n : ℕ} {j : Piece} (hs : j≠.south) (hw : j≠.west)
    {c d : Point} (p : PathIn (side k) n c d) :
    PathIn (side (k+1)) (n+copyDelay (side k) j)
      (embed (side k) j c) (embed (side k) j d) := by
  refine p.copy _ (fun z hz => ?_) (fun _ hc _ hd a => copy_adj hs hw hc hd a)
  rw [CellTiles.side_succ]
  apply embed_box (CellTiles.side_ge k) _ _
  cases j <;> first | exact hz | contradiction

end OpenMath.A336532.WindowEscape

namespace OpenMath.A336532.WindowEscape

open OMA.S_oeis_a336532 Quadrant WallClock CentreTiles LocalGrowth
open CellTiles (side)

private theorem inside_centre (k : ℕ) (x y : ℤ) (hx : 0≤x) (hx' : x<2*(side k:ℤ))
    (hy : 0≤y) (hy' : y≤2*(side k:ℤ)) :
    birth x y = expand (side k) (clock k) x y := by
  have h := birth_in_window (k+1) (x:=x) (y:=y)
  rw [abs_of_nonneg hx,abs_of_nonneg hy] at h
  have width : ((2^(k+1+1):ℕ):ℤ) = 2*(side k:ℤ) := by
    change ((side (k+1):ℕ):ℤ)=_
    rw [CellTiles.side_succ]; norm_cast
  rw [width] at h
  exact h hx' hy'

/-- No vertical toothpick ever separates consecutive cells of the southern cap. -/
theorem south_strip_wall (k : ℕ) (x : ℤ) (hx : (side k:ℤ)≤x) (hx' : x≤2*(side k:ℤ)-2) :
    vTime birth x 0 = 0 := by
  have hl := CellTiles.side_ge k
  have ed : Border (side k) (clock k) := clock_border k
  have even : (side k:ℤ)%2=0 := by simp [side,pow_succ]
  rw [WallTransport.v_eq]
  split
  · simp [show x ≠ 0 by omega]
  · rw [show (0:ℤ)+1=1 by decide,inside_centre k x 1 (by omega) (by omega) (by omega) (by omega),
      turned_part hx (by omega) (by omega) (by omega), ed.right _ (by omega) (by omega),
      if_neg (by omega),shift_zero]

/-- No horizontal toothpick ever separates consecutive cells of the western cap. -/
theorem west_strip_wall (k : ℕ) (y : ℤ) (hy : (side k:ℤ)<y) (hy' : y<2*(side k:ℤ)) :
    hTime birth 0 y = 0 := by
  have hl := CellTiles.side_ge k
  have ed : Border (side k) (clock k) := clock_border k
  have even : (side k:ℤ)%2=0 := by simp [side,pow_succ]
  rw [WallTransport.h_eq]
  split
  · rw [show (0:ℤ)+1=1 by decide,inside_centre k 1 y (by omega) (by omega) (by omega) (by omega),
      upper_part (by omega) (by omega) (by omega) (by omega) (Or.inr hy),
      abs_of_nonpos (by omega),show -((1:ℤ)-side k)=(side k:ℤ)-1 by omega,
      ed.right _ (by omega) (by omega),if_neg (by omega),shift_zero]
  · rw [birth_axis_y,if_neg (by omega),abs_of_nonneg (by omega),if_neg (by omega)]

theorem south_strip_path (k n : ℕ) (a : ℤ) (ha : 0≤a) (ha' : a<side k) :
    PathIn (2*side k) n ((side k:ℤ)-1+a,0) (2*(side k:ℤ)-2,0) := by
  let t := (side k:ℤ)-1+a
  let d := ((side k:ℤ)-1-a).toNat
  have hl := CellTiles.side_ge k
  have hd : (d:ℤ)=(side k:ℤ)-1-a := Int.toNat_of_nonneg (by omega)
  have last : t+(d:ℤ)=2*(side k:ℤ)-2 := by dsimp only [t]; omega
  have route := path_along (L := 2*side k) (n := n) (fun i => (t+(i:ℤ),0)) d
  rw [←last]
  apply (by simpa only [Nat.cast_zero,add_zero] using route)
  · intro i hi
    rw [mem_box]; simp only [Nat.cast_mul,Nat.cast_ofNat]; dsimp only [t]; omega
  · intro i hi
    let x := t+(i:ℤ)+1
    have hx : (side k:ℤ)≤x := by dsimp only [x,t]; omega
    have hx' : x≤2*(side k:ℤ)-2 := by dsimp only [x,t]; omega
    have absent := south_strip_wall k x hx hx'
    have wall : ¬IsWall (toothpicks n) (x,0) (x,0+1) := by
      rw [v_wall_clock clock_correct,absent]; simp [appeared]
    change (cellGraph (toothpicks n)).Adj (t+(i:ℤ),0) (t+((i+1:ℕ):ℤ),0)
    rw [Nat.cast_add,Nat.cast_one,←add_assoc]
    exact ⟨by simp,Or.inl (Or.inl ⟨by simp,by simpa [x] using wall⟩)⟩

theorem west_strip_path (k n : ℕ) (a : ℤ) (ha : 0≤a) (ha' : a<side k) :
    PathIn (2*side k) n (0,(side k:ℤ)+a) (0,2*(side k:ℤ)-1) := by
  let t := (side k:ℤ)+a
  let d := ((side k:ℤ)-1-a).toNat
  have hl := CellTiles.side_ge k
  have hd : (d:ℤ)=(side k:ℤ)-1-a := Int.toNat_of_nonneg (by omega)
  have last : t+(d:ℤ)=2*(side k:ℤ)-1 := by dsimp only [t]; omega
  have route := path_along (L := 2*side k) (n := n) (fun i => (0,t+(i:ℤ))) d
  rw [←last]
  apply (by simpa only [Nat.cast_zero,add_zero] using route)
  · intro i hi
    rw [mem_box]; simp only [Nat.cast_mul,Nat.cast_ofNat]; dsimp only [t]; omega
  · intro i hi
    let y := t+(i:ℤ)+1
    have hy : (side k:ℤ)<y := by dsimp only [y,t]; omega
    have hy' : y<2*(side k:ℤ) := by dsimp only [y,t]; omega
    have absent := west_strip_wall k y hy hy'
    have wall : ¬IsWall (toothpicks n) (0,y) (0+1,y) := by
      rw [h_wall_clock clock_correct,absent]; simp [appeared]
    change (cellGraph (toothpicks n)).Adj (0,t+(i:ℤ)) (0,t+((i+1:ℕ):ℤ))
    rw [Nat.cast_add,Nat.cast_one,←add_assoc]
    exact ⟨by simp,Or.inl (Or.inr ⟨by simp,by simpa [y] using wall⟩)⟩

end OpenMath.A336532.WindowEscape

namespace OpenMath.A336532.WindowEscape

open OMA.S_oeis_a336532 Quadrant
open CellTiles (side pieceTime)

private theorem base_exits : Exits (side 0) (age 0) := by
  intro c hc
  rcases c with ⟨x,y⟩
  obtain ⟨x₀,x₁,y₀,y₁⟩ := (mem_box _ _ _).mp hc
  change x<2-1 at x₁
  change y<2 at y₁
  interval_cases x
  interval_cases y
  · exact ⟨_,hc,.refl,Or.inr (Or.inl ⟨by decide,by decide⟩)⟩
  · exact ⟨_,hc,.refl,Or.inr (Or.inr (by decide))⟩

private theorem core_lift (k : ℕ) (ih : Exits (side k) (age k))
    (j : Piece) (hs : j≠.south) (hw : j≠.west) {p : Point} (hp : p∈domain (side k) j) :
    CanExit (2*side k) (age (k+1)) (age (k+1) (embed (side k) j p)) (embed (side k) j p) := by
  have inq : p∈box (side k) := by cases j <;> first | exact hp | contradiction
  obtain ⟨d,hd,path,stop⟩ := ih p inq
  have bounds : 3 ≤ age k p ∧ age k p ≤ 2*side k := CellTiles.clock_bounds k _ _ inq
  have endpt := core_portal k j hs hw hd bounds.1 bounds.2 stop
  have copied := path.transported hs hw
  rw [CellTiles.side_succ] at copied
  have time := CellTiles.clock_embed k j p hp
  change age (k+1) (embed (side k) j p) = pieceTime (side k) j (age k p) at time
  rw [time]
  apply endpt.prepend
  have shift : age k p - 1 + copyDelay (side k) j = pieceTime (side k) j (age k p)-1 := by
    cases j <;> simp_all [copyDelay,pieceTime] <;> omega
  rwa [shift] at copied

private theorem south_lift (k : ℕ) (a : ℤ) (h : (a,0)∈domain (side k) .south) :
    CanExit (2*side k) (age (k+1)) (age (k+1) (embed (side k) .south (a,0)))
      (embed (side k) .south (a,0)) := by
  let l := side k
  have ge : 2≤l := CellTiles.side_ge k
  have bounds : 0≤a ∧ a<(l:ℤ) := (Finset.mem_Ico.mp (Finset.mem_product.mp h).1)
  have eq := CellTiles.clock_embed k .south (a,0) h
  change age (k+1) _=4*l-1 at eq
  rw [eq]
  refine ⟨(2*(l:ℤ)-2,0),?_,south_strip_path k _ a bounds.1 bounds.2,Or.inr (Or.inl ⟨?_,?_⟩)⟩
  · change _ ∈ box (2*l)
    rw [mem_box]; push_cast; simp only [true_and]; omega
  · change 2*(l:ℤ)-2=((2*l:ℕ):ℤ)-2
    push_cast; rfl
  · omega

private theorem west_lift (k : ℕ) (a : ℤ) (h : (a,0)∈domain (side k) .west) :
    CanExit (2*side k) (age (k+1)) (age (k+1) (embed (side k) .west (a,0)))
      (embed (side k) .west (a,0)) := by
  let l := side k
  have ge : 2≤l := CellTiles.side_ge k
  have bounds : 0≤a ∧ a<(l:ℤ) := (Finset.mem_Ico.mp (Finset.mem_product.mp h).1)
  have eq := CellTiles.clock_embed k .west (a,0) h
  change age (k+1) _=4*l at eq
  rw [eq]
  refine ⟨(0,2*(l:ℤ)-1),?_,west_strip_path k _ a bounds.1 bounds.2,Or.inr (Or.inr ?_)⟩
  · change _ ∈ box (2*l)
    rw [mem_box]; push_cast; simp only [true_and]; omega
  · change 2*(l:ℤ)-1=((2*l:ℕ):ℤ)-1
    push_cast; rfl

theorem all_exits (k : ℕ) : Exits (side k) (age k) := by
  induction k with
  | zero => exact base_exits
  | succ k ih =>
    intro c hc
    rw [CellTiles.side_succ] at hc
    obtain ⟨j,p,hp,rfl⟩ := box_cover (CellTiles.side_ge k) c hc
    change CanExit (side (k+1)) _ _ _
    rw [CellTiles.side_succ]
    by_cases s : j=.south
    · subst j
      rcases p with ⟨a,b⟩
      obtain rfl : b=0 := (Finset.mem_singleton.mp (Finset.mem_product.mp hp).2)
      exact south_lift k a hp
    by_cases w : j=.west
    · subst j
      rcases p with ⟨a,b⟩
      obtain rfl : b=0 := (Finset.mem_singleton.mp (Finset.mem_product.mp hp).2)
      exact west_lift k a hp
    exact core_lift k ih j s w hp

end OpenMath.A336532.WindowEscape

namespace OpenMath.A336532.WindowEscape

open OMA.S_oeis_a336532 Quadrant CellTiles

private abbrev clockAt (k : ℕ) (p : Point) := clock k p.1 p.2
private abbrev globalAge (p : Point) := birth p.1 p.2


set_option maxHeartbeats 500000 in
/-- Enlarge the initial containing window once. Every possible outer endpoint
of the enlarged window then has a strictly later global date. -/
private theorem quadrant_escape
    (hex : ∀ k, Exits (side k) (clockAt k)) {x y : ℤ} (hx : 0≤x) (hy : 0≤y) :
    ∃ d : Point, globalAge (x,y) < globalAge d ∧
      (cellGraph (toothpicks (globalAge (x,y)-1))).Reachable (x,y) d := by
  let k := level x y
  have inner : (x,y) ∈ box (side k) := mem_level hx hy
  have outer : (x,y) ∈ box (side (k+1)) := box_mono (by omega : k≤k+1) inner
  have first := birth_eq_clock_of_mem k inner
  have second := birth_eq_clock_of_mem (k+1) outer
  have bound : birth x y ≤ 2*side k := by rw [first]; exact (clock_bounds _ _ _ inner).2
  obtain ⟨⟨u,v⟩,hd,path,late|right|top⟩ := hex (k+1) (x,y) outer
  all_goals
    have last := birth_eq_clock_of_mem (k+1) hd
    refine ⟨(u,v),?_,?_⟩
    swap
    · simpa only [globalAge,second] using path.reachable
  · exact (show birth x y < birth u v by simpa only [second,last] using late)
  · have coord := (mem_box (side (k+1)) u v).mp hd
    have ueq : u=(side (k+1):ℤ)-2 := right.1
    change birth x y < birth u v
    rw [last,ueq,clock_right (k+1) v coord.2.2.1 coord.2.2.2,side_succ]
    have hl := side_ge k
    split_ifs <;> omega
  · have coord := (mem_box (side (k+1)) u v).mp hd
    have veq : v=(side (k+1):ℤ)-1 := top
    change birth x y < birth u v
    rw [last,veq,clock_top (k+1) u coord.1 coord.2.1,side_succ]
    have hl := side_ge k
    omega

private theorem reflection_age (f : Bool × Bool) (p : Point) :
    globalAge (cell f p) = globalAge p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := f
  cases u <;> cases v <;> simp [globalAge,cell,birth_reflect_x,birth_reflect_y]

private theorem unreflect (z : ℤ) : (if decide (z<0) then -reflect z-1 else reflect z)=z := by
  by_cases h : 0≤z
  · simp [reflect,h,show ¬z<0 by omega]
  · simp [reflect,h,show z<0 by omega]

set_option maxHeartbeats 500000 in
/-- A finite-window exit certificate at every scale gives an actual open
path from each lattice cell to a strictly later cell just before its date. -/
theorem physical_escape
    (hex : ∀ k, Exits (side k) (fun p => clock k p.1 p.2)) (c : Point) :
    ∃ d : Point, birth c.1 c.2 < birth d.1 d.2 ∧
      (cellGraph (toothpicks (birth c.1 c.2-1))).Reachable c d := by
  obtain ⟨x,y⟩ := c
  let f : Bool × Bool := (decide (x<0),decide (y<0))
  let p : Point := (reflect x, reflect y)
  have origin : cell f p = (x,y) := by
    exact Prod.ext (unreflect x) (unreflect y)
  obtain ⟨d,late,path⟩ := quadrant_escape hex (reflect_nonneg x) (reflect_nonneg y)
  change globalAge p < globalAge d at late
  change (cellGraph (toothpicks (globalAge p-1))).Reachable p d at path
  refine ⟨cell f d,?_,?_⟩
  · change globalAge (x,y) < globalAge (cell f d)
    simpa only [←origin,reflection_age] using late
  · change (cellGraph (toothpicks (globalAge (x,y)-1))).Reachable (x,y) (cell f d)
    rw [←origin,reflection_age]
    exact (reflected_reachable f).mpr path

end OpenMath.A336532.WindowEscape

theorem OMA.solution : type_of% @OMA.S_oeis_a336532.main :=
  OpenMath.A336532.StainedGlass.conclusion OpenMath.A336532.CutTiles.physical_cut
    (OpenMath.A336532.WindowEscape.physical_escape OpenMath.A336532.WindowEscape.all_exits)
