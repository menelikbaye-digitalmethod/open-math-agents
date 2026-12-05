import OMAStatements.S_mo_504646

-- Problem: Chromatic number of Davenport-Schinzel graphs
-- Upstream: formal-conjectures statements/mo-504646.lean:0 (declaration OMA.S_mo_504646.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo504646
open List BigOperators

-- The forbidden pattern is a sublist at five strictly increasing positions.
def Free {α : Type*} (w : List α) : Prop :=
  ∀ a b, a ≠ b → ¬ [a,b,a,b,a] <+ w

theorem Free.sublist {α : Type*} {v w : List α} (h : Free w) (hs : v <+ w) : Free v :=
  fun a b hn hab => h a b hn (hab.trans hs)

-- An alternating sublist takes at most one entry from each constant run.
inductive Runs {α : Type*} : List α → List α → Prop
  | nil : Runs [] []
  | cons {x : α} {s l r : List α} (hs : ∀ y ∈ s, y = x) (hr : Runs l r) :
      Runs (s ++ l) (x :: r)

theorem Runs.append {α : Type*} {s t u v : List α} (h : Runs s t) (g : Runs u v) :
    Runs (s ++ u) (t ++ v) := by
  induction h with
  | nil => exact g
  | cons hs _ ih => simpa only [List.cons_append, List.append_assoc] using cons hs ih

theorem Runs.one {α : Type*} {x : α} {s : List α} (h : ∀ y ∈ s, y = x) :
    Runs s [x] := by simpa using cons h nil

theorem Runs.unrun {α : Type*} {w r p : List α} (h : Runs w r)
    (hc : p.IsChain (· ≠ ·)) (hp : p <+ w) : p <+ r := by
  induction h generalizing p with
  | nil => exact hp
  | @cons x s l r hs hr ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := List.sublist_append_iff.mp hp
    have hg := ih hc.right_of_append hb
    cases a with
    | nil => exact hg.cons _
    | cons z a =>
      have hz : z = x := hs z (ha.subset (by simp))
      subst z
      cases a with
      | nil => exact hg.cons_cons _
      | cons z a =>
        have hz : z = x := hs z (ha.subset (by simp))
        have hne : x ≠ z := (List.isChain_cons_cons.mp hc.left_of_append).1
        exact (hne hz.symm).elim

theorem Runs.free {α : Type*} {w r : List α} (h : Runs w r) (hf : Free r) :
    Free w := by
  intro a b hn hp
  apply hf a b hn
  exact h.unrun (by simp [hn, Ne.symm hn]) hp

theorem free_short {α : Type*} {w : List α} (h : w.length ≤ 4) : Free w := by
  intro a b hn hab
  have := hab.length_le
  simp at this
  omega

def pickPair {α : Type*} [DecidableEq α] (a b : α) (w : List α) :=
  w.filter fun x => decide (x = a ∨ x = b)

theorem free_iff_pair {α : Type*} [DecidableEq α] (w : List α) :
    Free w ↔ ∀ a b, a ≠ b → Free (pickPair a b w) := by
  constructor
  · intro h a b hn
    exact h.sublist List.filter_sublist
  · intro h a b hn hs
    apply h a b hn a b hn
    have hh := hs.filter (fun x => decide (x = a ∨ x = b))
    simpa [pickPair] using hh

theorem pickPair_append {α : Type*} [DecidableEq α] (a b : α) (v w : List α) :
    pickPair a b (v ++ w) = pickPair a b v ++ pickPair a b w := by
  simp [pickPair]

theorem pickPair_const_left {α : Type*} [DecidableEq α] {a b : α} {w : List α}
    (h : b ∉ w) : ∀ x ∈ pickPair a b w, x = a := by
  intro x hx
  simp only [pickPair, List.mem_filter, decide_eq_true_eq] at hx
  exact hx.2.resolve_right (fun he => h (he ▸ hx.1))

theorem pickPair_const_right {α : Type*} [DecidableEq α] {a b : α} {w : List α}
    (h : a ∉ w) : ∀ x ∈ pickPair a b w, x = b := by
  intro x hx
  simp only [pickPair, List.mem_filter, decide_eq_true_eq] at hx
  exact hx.2.resolve_left (fun he => h (he ▸ hx.1))

theorem Free.map_on {α β : Type*} (f : α → β) {w : List α}
    (hf : Set.InjOn f {a | a ∈ w}) (h : Free w) : Free (w.map f) := by
  intro a b hn hs
  obtain ⟨xs, hxs, he⟩ := List.sublist_map_iff.mp hs
  have hl : xs.length = 5 := by
    have h := congrArg List.length he
    simpa [eq_comm] using h
  obtain ⟨x, xs₁, rfl, hl₁⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨y, xs₂, rfl, hl₂⟩ := List.length_eq_succ_iff.mp hl₁
  obtain ⟨z, xs₃, rfl, hl₃⟩ := List.length_eq_succ_iff.mp hl₂
  obtain ⟨u, xs₄, rfl, hl₄⟩ := List.length_eq_succ_iff.mp hl₃
  obtain ⟨v, xs₅, rfl, hl₅⟩ := List.length_eq_succ_iff.mp hl₄
  have hnul : xs₅ = [] := List.length_eq_zero_iff.mp hl₅
  subst xs₅
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
  obtain ⟨hx,hy,hz,hu,hv⟩ := he
  have ez : x = z := hf (hxs.subset (by simp)) (hxs.subset (by simp))
    (by exact hx.symm.trans hz)
  have ev : x = v := hf (hxs.subset (by simp)) (hxs.subset (by simp))
    (by exact hx.symm.trans hv)
  have eu : y = u := hf (hxs.subset (by simp)) (hxs.subset (by simp))
    (by exact hy.symm.trans hu)
  subst z
  subst v
  subst u
  exact h x y (fun e => hn (hx.trans (e ▸ hy.symm))) hxs

theorem Free.map {α β : Type*} (f : α → β) (hf : Function.Injective f) {w : List α}
    (h : Free w) : Free (w.map f) :=
  h.map_on f hf.injOn

theorem pickPair_filterMap {α : Type*} [DecidableEq α] (a b : α) (w : List α) :
    pickPair a b w = w.filterMap (fun x => if x = a ∨ x = b then some x else none) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases he : x = a ∨ x = b <;> simp [pickPair, he, ← ih]

def Proper {α : Type*} {C : ℕ} (f : α → Fin C) (w : List α) : Prop :=
  ∀ p a b q, w = p ++ a :: b :: q → a ≠ b → f a ≠ f b

theorem Proper.left {α : Type*} {C : ℕ} {f : α → Fin C} {v w : List α}
    (h : Proper f (v ++ w)) : Proper f v := by
  intro p a b q he hn
  exact h p a b (q ++ w) (by simp [he, List.append_assoc]) hn

theorem Proper.right {α : Type*} {C : ℕ} {f : α → Fin C} {v w : List α}
    (h : Proper f (v ++ w)) : Proper f w := by
  intro p a b q he hn
  exact h (v ++ p) a b q (by simp [he, List.append_assoc]) hn

theorem sublist_two_get {α : Type*} (w : List α) (i j : Fin w.length) (h : i < j) :
    [w.get i, w.get j] <+ w := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let f : Fin 2 → Fin w.length := fun k => if k = 0 then i else j
  have hf : StrictMono f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [f]
  refine ⟨OrderEmbedding.ofStrictMono f hf, ?_⟩
  intro k
  fin_cases k <;> rfl

def pairWidth (C : ℕ) := (C + 1) * (C + 1)

-- A chunk with more symbols than colors rules out a fraction of the surviving colorings.
theorem thinOne {α : Type*} {C : ℕ} [Fintype α] (b : List α)
    (hb : C < b.length) (hn : b.Nodup) (A : Finset (α → Fin C)) :
    ∃ w : List α, w <+ b ∧ ∃ B : Finset (α → Fin C), B ⊆ A ∧
      (∀ f ∈ A, Proper f w → f ∈ B) ∧ (pairWidth C + 1) * B.card ≤ pairWidth C * A.card := by
  classical
  let T := Fin (C+1) × Fin (C+1)
  let liftIdx : Fin (C+1) → Fin b.length := fun i => ⟨i, by have := i.isLt; omega⟩
  let symbol : Fin (C+1) → α := fun i => b.get (liftIdx i)
  have hinj : Function.Injective symbol := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin b.length => k.val) ((List.nodup_iff_injective_get.mp hn) h))
  have hc : ∀ f : α → Fin C, ∃ t : T, t.1 < t.2 ∧ f (symbol t.1) = f (symbol t.2) := by
    intro f
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (f ∘ symbol) (by simp)
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨(i,j), h, he⟩
    · exact ⟨(j,i), h, he.symm⟩
  choose pick hp he using hc
  let fiber : T → Finset (α → Fin C) := fun t => A.filter (fun f => pick f = t)
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image (Finset.univ : Finset T) (fun t => (fiber t).card)
    Finset.univ_nonempty
  have hsum : A.card ≤ pairWidth C * (fiber t).card := by
    calc
      A.card = ∑ u : T, (fiber u).card := by
        symm
        simpa [fiber] using Finset.sum_card_fiberwise_eq_card_filter A Finset.univ pick
      _ ≤ ∑ _u : T, (fiber t).card := Finset.sum_le_sum ht
      _ = _ := by simp [T, pairWidth]
  by_cases ht' : t.1 < t.2
  · let w := [symbol t.1, symbol t.2]
    let B := A.filter (fun f => ¬ pick f = t)
    have hAB : (fiber t).card + B.card = A.card :=
      Finset.card_filter_add_card_filter_not _
    have hBA : B.card ≤ A.card := by omega
    refine ⟨w, sublist_two_get b _ _ ht', B, Finset.filter_subset _ _, ?_, ?_⟩
    · intro f hf h
      refine Finset.mem_filter.mpr ⟨hf, ?_⟩
      intro eq
      exact h [] _ _ [] rfl (fun heq => ht'.ne (hinj heq)) (eq ▸ he f)
    · have hm := Nat.mul_le_mul_left (pairWidth C) (le_of_eq hAB)
      rw [Nat.mul_add] at hm
      rw [Nat.add_mul, one_mul]
      omega
  · have hfiber : (fiber t).card = 0 := by
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      exact ht' ((Finset.mem_filter.mp hf).2 ▸ hp f)
    rw [hfiber, Nat.mul_zero] at hsum
    have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst A
    exact ⟨[], List.nil_sublist _, ∅, Finset.Subset.rfl, by simp, by simp⟩

theorem thinList {α : Type*} {C : ℕ} [Fintype α] (bs : List (List α))
    (hb : ∀ b ∈ bs, C < b.length ∧ b.Nodup) (A : Finset (α → Fin C)) :
    ∃ w : List α, w <+ bs.flatten ∧ ∃ B : Finset (α → Fin C), B ⊆ A ∧
      (∀ f ∈ A, Proper f w → f ∈ B) ∧
      (pairWidth C + bs.length) * B.card ≤ pairWidth C * A.card := by
  induction bs generalizing A with
  | nil => exact ⟨[], List.Sublist.refl _, A, Finset.Subset.rfl, by intro f hf _; exact hf, by simp⟩
  | cons b bs ih =>
    obtain ⟨w, hw, B, hBA, hB, hbc⟩ := thinOne b (hb b (by simp)).1 (hb b (by simp)).2 A
    obtain ⟨v, hv, D, hDB, hD, hdc⟩ := ih (fun b' h => hb b' (List.mem_cons_of_mem _ h)) B
    refine ⟨w ++ v, hw.append hv, D, fun _ h => hBA (hDB h), ?_, ?_⟩
    · intro f hf hp
      exact hD f (hB f hf hp.left) hp.right
    · have hcard := Finset.card_le_card hDB
      rw [Nat.add_mul, one_mul] at hbc
      simp only [List.length_cons]
      rw [← Nat.add_assoc, Nat.add_mul, one_mul]
      omega

-- A batch of pairWidth chunks reduces the survivor count by at least half.
theorem thinBatches {α : Type*} {C : ℕ} [Fintype α] (bs : List (List (List α)))
    (hb : ∀ batch ∈ bs, batch.length = pairWidth C ∧
      ∀ b ∈ batch, C < b.length ∧ b.Nodup) (A : Finset (α → Fin C)) :
    ∃ w : List α, w <+ bs.flatten.flatten ∧ ∃ B : Finset (α → Fin C),
      (∀ f ∈ A, Proper f w → f ∈ B) ∧ 2 ^ bs.length * B.card ≤ A.card := by
  induction bs generalizing A with
  | nil => exact ⟨[], List.Sublist.refl _, A, by intro f hf _; exact hf, by simp⟩
  | cons b bs ih =>
    obtain ⟨hl, hn⟩ := hb b (by simp)
    obtain ⟨w, hw, B, _, hB, hbc⟩ := thinList b hn A
    obtain ⟨v, hv, D, hD, hdc⟩ := ih (fun b' h => hb b' (List.mem_cons_of_mem _ h)) B
    refine ⟨w ++ v, by simpa [List.flatten_append] using hw.append hv, D, ?_, ?_⟩
    · intro f hf hp
      exact hD f (hB f hf hp.left) hp.right
    · rw [hl, ← Nat.mul_two, Nat.mul_assoc] at hbc
      have hp : 0 < pairWidth C := by unfold pairWidth; positivity
      have half := Nat.le_of_mul_le_mul_left hbc hp
      simp only [List.length_cons, pow_succ]
      simpa only [Nat.mul_right_comm] using
        (Nat.mul_le_mul_right 2 hdc).trans (by simpa [Nat.mul_comm] using half)

-- A marked block records first occurrences and is paired with its following regular block.
inductive Cell (α : Type)
  | plain (tail : List α)
  | marked (head tail : List α)

def Cell.words {α : Type} : Cell α → List (List α)
  | .plain ys => [ys]
  | .marked xs ys => [xs,ys]

def Cell.marks {α : Type} : Cell α → List α
  | .plain _ => []
  | .marked xs _ => xs

def Cell.markedCount {α : Type} : Cell α → ℕ
  | .plain _ => 0
  | .marked _ _ => 1

def Cell.tagged {α : Type} : Cell α → List (α × Bool)
  | .plain ys => ys.map fun y => (y,false)
  | .marked xs ys => (xs.map fun x => (x,true)) ++ ys.map fun y => (y,false)

def blocks {α : Type} (cs : List (Cell α)) := cs.flatMap Cell.words
def letters {α : Type} (cs : List (Cell α)) := (blocks cs).flatten
def markers {α : Type} (cs : List (Cell α)) := cs.flatMap Cell.marks
def startCount {α : Type} (cs : List (Cell α)) := (cs.map Cell.markedCount).sum

def readCells {α ζ : Type} (f : α × Bool → Option ζ) (cs : List (Cell α)) : List ζ :=
  (cs.flatMap Cell.tagged).filterMap f

def readOne {α : Type} [DecidableEq α] (x : α) (cs : List (Cell α)) : List Bool :=
  readCells (fun z => if z.1 = x then some z.2 else none) cs

theorem letters_read {α : Type} (cs : List (Cell α)) :
    letters cs = readCells (some ∘ Prod.fst) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [letters, blocks, readCells, Cell.tagged, Cell.words,
      List.map_flatMap, Function.comp_def] at ih ⊢ <;> rw [ih]

theorem readLetters {α ζ : Type} (f : α → Option ζ) (cs : List (Cell α)) :
    (letters cs).filterMap f = readCells (f ∘ Prod.fst) cs := by
  rw [letters_read]
  simp [readCells]

theorem readCells_append {α ζ : Type} (f : α × Bool → Option ζ) (cs ds : List (Cell α)) :
    readCells f (cs ++ ds) = readCells f cs ++ readCells f ds := by
  simp [readCells]

theorem readOne_append {α : Type} [DecidableEq α] (x : α) (cs ds : List (Cell α)) :
    readOne x (cs ++ ds) = readOne x cs ++ readOne x ds :=
  readCells_append _ _ _

def localize {α β : Type} (k : ℕ) (y : β) : α ⊕ (ℕ × β) := Sum.inr (k,y)

-- Give a fresh copy one outer symbol per marked block. Its duplicate straddles the block boundary.
def fill {α β : Type} (k : ℕ) : List α → List (Cell β) → List (Cell (α ⊕ (ℕ × β)))
  | _, [] => []
  | xs, .plain ys :: cs => .plain (ys.map (localize k)) :: fill k xs cs
  | [], .marked ys zs :: cs =>
      .marked (ys.map (localize k)) (zs.map (localize k)) :: fill k [] cs
  | x :: xs, .marked ys zs :: cs =>
      .marked (ys.map (localize k) ++ [Sum.inl x]) (Sum.inl x :: zs.map (localize k)) ::
        fill k xs cs

-- Replace each outer marked block by one fresh copy and retain its regular tail.
def expand {α β : Type} (inner : List (Cell β)) :
    ℕ → List (Cell α) → List (Cell (α ⊕ (ℕ × β)))
  | _, [] => []
  | k, .plain ys :: cs => .plain (ys.map Sum.inl) :: expand inner (k+1) cs
  | k, .marked xs ys :: cs =>
    fill k xs inner ++ [.plain (ys.map Sum.inl)] ++ expand inner (k+1) cs

theorem read_fill_locals {α β ζ : Type} (k : ℕ) (xs : List α) (cs : List (Cell β))
    (f : (α ⊕ (ℕ × β)) × Bool → Option ζ) (g : β × Bool → Option ζ)
    (hl : ∀ b t, f (localize k b,t) = g (b,t))
    (hg : ∀ a t, f (Sum.inl a,t) = none) :
    readCells f (fill k xs cs) = readCells g cs := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [readCells] at ih
    cases c with
    | plain ys =>
      simp [fill, readCells, Cell.tagged, List.filterMap_map, Function.comp_def, hl,
        ih]
    | marked ys zs =>
      cases xs <;> simp [fill, readCells, Cell.tagged, List.filterMap_map, Function.comp_def,
        hl, hg, ih]

theorem read_fill_globals {α β ζ : Type} (k : ℕ) (xs : List α) (cs : List (Cell β))
    (f : (α ⊕ (ℕ × β)) × Bool → Option ζ) (hl : ∀ b t, f (localize k b,t) = none)
    (hlen : xs.length = startCount cs) :
    readCells f (fill k xs cs) = xs.flatMap
      (fun a => (f (Sum.inl a,true)).toList ++ (f (Sum.inl a,false)).toList) := by
  induction cs generalizing xs with
  | nil =>
    simp [startCount] at hlen
    subst xs
    rfl
  | cons c cs ih =>
    simp only [readCells] at ih
    cases c with
    | plain ys =>
      have hs : xs.length = startCount cs := by simpa [startCount, Cell.markedCount] using hlen
      simp [fill, readCells, Cell.tagged, List.filterMap_map, Function.comp_def, hl,
        ih xs hs]
    | marked ys zs =>
      cases xs with
      | nil => simp [startCount, Cell.markedCount] at hlen; omega
      | cons x xs =>
        have hs : xs.length = startCount cs := by
          simp [startCount, Cell.markedCount] at hlen ⊢
          omega
        cases hf : f (Sum.inl x,true) <;> cases hg : f (Sum.inl x,false) <;>
          simp [fill, readCells, Cell.tagged, List.filterMap_map, Function.comp_def, hl,
            ih xs hs, List.append_assoc, hf, hg]

theorem fill_letter_cases {α β : Type} {k : ℕ} {xs : List α} {cs : List (Cell β)}
    {x : α ⊕ (ℕ × β)} (h : x ∈ letters (fill k xs cs)) :
    (∃ a ∈ xs, x = Sum.inl a) ∨ ∃ b ∈ letters cs, x = localize k b := by
  induction cs generalizing xs with
  | nil => simp [fill, letters, blocks] at h
  | cons c cs ih =>
    cases c with
    | plain ys =>
      simp only [fill, letters, blocks, List.flatMap_cons, Cell.words, List.singleton_append,
        List.flatten_cons, List.mem_append, List.mem_map] at h ⊢
      obtain h|h := h
      · obtain ⟨b,hb,rfl⟩ := h
        exact Or.inr ⟨b, Or.inl hb, rfl⟩
      · exact (ih h).imp id (fun ⟨b,hb,he⟩ => ⟨b,Or.inr hb,he⟩)
    | marked ys zs =>
      cases xs with
      | nil =>
        simp only [fill, letters, blocks, List.flatMap_cons, Cell.words, List.cons_append,
          List.nil_append, List.flatten_cons, List.mem_append, List.mem_map] at h ⊢
        obtain h|h|h := h
        · obtain ⟨b,hb,rfl⟩ := h
          exact Or.inr ⟨b,Or.inl hb,rfl⟩
        · obtain ⟨b,hb,rfl⟩ := h
          exact Or.inr ⟨b,Or.inr (Or.inl hb),rfl⟩
        · exact (ih h).imp id (fun ⟨b,hb,he⟩ => ⟨b,Or.inr (Or.inr hb),he⟩)
      | cons a xs =>
        simp only [fill, letters, blocks, List.flatMap_cons, Cell.words, List.cons_append,
          List.nil_append, List.flatten_cons, List.mem_append, List.mem_map,
          List.mem_cons, List.mem_nil_iff, or_false] at h ⊢
        obtain (h|h)|h|h|h := h
        · obtain ⟨b,hb,rfl⟩ := h
          exact Or.inr ⟨b,Or.inl hb,rfl⟩
        · exact Or.inl ⟨a,Or.inl rfl,h⟩
        · exact Or.inl ⟨a,Or.inl rfl,h⟩
        · obtain ⟨b,hb,rfl⟩ := h
          exact Or.inr ⟨b,Or.inr (Or.inl hb),rfl⟩
        · exact (ih h).imp (fun ⟨a,ha,he⟩ => ⟨a,Or.inr ha,he⟩)
            (fun ⟨b,hb,he⟩ => ⟨b,Or.inr (Or.inr hb),he⟩)

theorem fill_one_global {α β : Type} {k : ℕ} {xs : List α} {cs : List (Cell β)}
    (hd : xs.Nodup) (hs : xs.length = startCount cs)
    {x : α} (hx : x ∈ xs) :
    ∃ v w : List (α ⊕ (ℕ × β)),
      letters (fill k xs cs) = v ++ [Sum.inl x,Sum.inl x] ++ w ∧
      Sum.inl x ∉ v ∧ Sum.inl x ∉ w := by
  induction cs generalizing xs with
  | nil => simp [startCount] at hs; simp_all
  | cons c cs ih =>
    cases c with
    | plain ys =>
      have hs' : xs.length = startCount cs := by simpa [startCount, Cell.markedCount] using hs
      obtain ⟨v,w,hvw,hv,hw⟩ := ih hd hs' hx
      exact ⟨ys.map (localize k) ++ v, w, by
        simp [letters, blocks, fill, Cell.words] at hvw ⊢
        rw [hvw], by simp [localize, hv], hw⟩
    | marked ys zs =>
      cases xs with
      | nil => simp at hx
      | cons a xs =>
        have hs' : xs.length = startCount cs := by
          simp [startCount, Cell.markedCount] at hs ⊢
          omega
        obtain ⟨ha,hd⟩ := List.nodup_cons.mp hd
        rcases List.mem_cons.mp hx with hxa|hxa
        · subst a
          refine ⟨ys.map (localize k), zs.map (localize k) ++ letters (fill k xs cs), ?_,
            by simp [localize], ?_⟩
          · simp [letters, blocks, fill, Cell.words, List.append_assoc]
          · simp only [List.mem_append, not_or]
            exact ⟨by simp [localize], fun h => by
              rcases fill_letter_cases h with ⟨y,hy,he⟩|⟨y,hy,he⟩
              · exact ha ((Sum.inl.inj he).symm ▸ hy)
              · simp [localize] at he⟩
        · obtain ⟨v,w,hvw,hv,hw⟩ := ih hd hs' hxa
          have hn : x ≠ a := fun he => ha (he ▸ hxa)
          refine ⟨ys.map (localize k) ++ [Sum.inl a, Sum.inl a] ++ zs.map (localize k) ++ v,
            w, ?_, by simp [localize, hn, hv], hw⟩
          simp [letters, blocks, fill, Cell.words] at hvw ⊢
          rw [hvw]

theorem letters_append {α : Type} (xs ys : List (Cell α)) :
    letters (xs ++ ys) = letters xs ++ letters ys := by
  simp [letters, blocks, List.flatten_append]

theorem expand_append {α β : Type} (inner : List (Cell β)) (k : ℕ)
    (cs ds : List (Cell α)) :
    expand inner k (cs ++ ds) = expand inner k cs ++ expand inner (k + cs.length) ds := by
  induction cs generalizing k with
  | nil => simp [expand]
  | cons c cs ih =>
    have hk : k + 1 + cs.length = k + (cs.length + 1) := by omega
    cases c <;> simp [expand, ih, hk, List.append_assoc]

theorem expand_local_range {α β : Type} {inner : List (Cell β)} {k : ℕ}
    {cs : List (Cell α)} {i : ℕ} {b : β}
    (h : (localize (α := α) i b) ∈ letters (expand inner k cs)) :
    k ≤ i ∧ i < k + cs.length := by
  induction cs generalizing k with
  | nil => simp [expand, letters, blocks] at h
  | cons c cs ih =>
    cases c with
    | plain ys =>
      simp only [expand, letters, blocks, List.flatMap_cons, Cell.words, List.singleton_append,
        List.flatten_cons, List.mem_append, List.mem_map] at h
      rcases h with ⟨a,ha,he⟩|h
      · simp [localize] at he
      · have := ih h
        simp only [List.length_cons]
        omega
    | marked xs ys =>
      simp only [expand, letters_append, List.mem_append] at h
      rcases h with (h|h)|h
      · rcases fill_letter_cases h with ⟨a,ha,he⟩|⟨b',hb',he⟩
        · simp [localize] at he
        · have : i = k := (Prod.mk.inj (Sum.inr.inj he)).1
          simp [this]
      · simp [letters, blocks, Cell.words, localize] at h
      · have := ih h
        simp only [List.length_cons]
        omega

theorem tagged_of_letter {α : Type} {cs : List (Cell α)} {z : α × Bool}
    (h : z ∈ cs.flatMap Cell.tagged) : z.1 ∈ letters cs := by
  rw [letters_read]
  exact List.mem_filterMap.mpr ⟨z,h,rfl⟩

theorem read_local_outside {α β ζ : Type} {inner : List (Cell β)} {cs : List (Cell α)}
    {i k : ℕ} (ho : i < k ∨ k + cs.length ≤ i)
    (f : β × Bool → Option ζ) :
    readCells (fun p : (α ⊕ (ℕ × β)) × Bool => match p with
      | (.inr (j,b),t) => if j = i then f (b,t) else none
      | (.inl _,_) => none) (expand inner k cs) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨a,t⟩ ha
  cases a with
  | inl _ => rfl
  | inr a =>
    obtain ⟨j,b⟩ := a
    dsimp
    split
    · rename_i he
      subst j
      have := expand_local_range (tagged_of_letter ha)
      omega
    · rfl

def scanGlobal {α β ζ : Type} (f : α × Bool → Option ζ) :
    (α ⊕ (ℕ × β)) × Bool → Option ζ
  | (.inl a,t) => f (a,t)
  | (.inr _,_) => none

def extendFirst {α ζ : Type} (f : α × Bool → Option ζ) (p : α × Bool) : List ζ :=
  (f p).toList ++ if p.2 then (f (p.1,false)).toList else []

theorem read_expand_global {α β ζ : Type} {inner : List (Cell β)} (k : ℕ)
    (cs : List (Cell α)) (f : α × Bool → Option ζ)
    (hs : ∀ xs ys, Cell.marked xs ys ∈ cs → xs.length = startCount inner) :
    readCells (scanGlobal f) (expand inner k cs) =
      (cs.flatMap Cell.tagged).flatMap (extendFirst f) := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    have hr := ih (k+1) (fun xs ys h => hs xs ys (List.mem_cons_of_mem _ h))
    have hplain (ys : List α) :
        readCells (scanGlobal (β := β) f) [Cell.plain (ys.map Sum.inl)] =
          (ys.map fun y => (y,false)).flatMap (extendFirst f) := by
      simp [readCells, Cell.tagged, List.filterMap_eq_flatMap_toList, scanGlobal,
        extendFirst, List.flatMap_map, Function.comp_def]
    cases c with
    | plain ys =>
      have hsplit := readCells_append (scanGlobal (β := β) f)
        [Cell.plain (ys.map Sum.inl)] (expand inner (k+1) cs)
      rw [hplain, hr] at hsplit
      simpa [expand, Cell.tagged] using hsplit
    | marked xs ys =>
      simp only [expand, readCells_append, hplain, hr, List.flatMap_cons, Cell.tagged,
        List.flatMap_append]
      rw [read_fill_globals k xs inner (scanGlobal f) (by intros; rfl) (hs xs ys (by simp))]
      simp [scanGlobal, extendFirst, List.flatMap_map, List.append_assoc]

theorem read_expand_global_one {α β : Type} [DecidableEq α] [DecidableEq β]
    {inner : List (Cell β)} (k : ℕ) (cs : List (Cell α)) (x : α)
    (hs : ∀ xs ys, Cell.marked xs ys ∈ cs → xs.length = startCount inner) :
    readOne (Sum.inl x) (expand inner k cs) =
      (readOne x cs).flatMap (fun t => if t then [true,false] else [false]) := by
  let f : α × Bool → Option Bool := fun p => if p.1 = x then some p.2 else none
  have hscan : (fun p : (α ⊕ (ℕ × β)) × Bool =>
    if p.1 = Sum.inl x then some p.2 else none) = scanGlobal f := by
    funext p
    rcases p with ⟨a,t⟩
    cases a <;> simp [f, scanGlobal]
  rw [readOne, hscan, read_expand_global k cs f hs, readOne, readCells]
  generalize cs.flatMap Cell.tagged = ts
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    rcases p with ⟨a,t⟩
    by_cases h : a = x <;> cases t <;>
      simp [extendFirst, f, h, ← ih]

theorem expand_local_split {α β : Type} {inner : List (Cell β)} {k i : ℕ}
    {cs : List (Cell α)} {b : β}
    (h : localize (α := α) i b ∈ letters (expand inner k cs)) :
    ∃ pre xs ys suf, cs = pre ++ Cell.marked xs ys :: suf ∧ i = k + pre.length := by
  induction cs generalizing k with
  | nil => simp [expand, letters, blocks] at h
  | cons c cs ih =>
    cases c with
    | plain ys =>
      simp only [expand, letters, blocks, List.flatMap_cons, Cell.words, List.singleton_append,
        List.flatten_cons, List.mem_append, List.mem_map] at h
      rcases h with ⟨a,ha,he⟩|h
      · simp [localize] at he
      · obtain ⟨pre,xs,ys',suf,he,hi⟩ := ih h
        exact ⟨.plain ys :: pre,xs,ys',suf,by simp [he],by simp only [List.length_cons]; omega⟩
    | marked xs ys =>
      simp only [expand, letters_append, List.mem_append] at h
      rcases h with (h|h)|h
      · rcases fill_letter_cases h with ⟨a,ha,he⟩|⟨b',hb',he⟩
        · simp [localize] at he
        · have hi : i = k := (Prod.mk.inj (Sum.inr.inj he)).1
          exact ⟨[],xs,ys,cs,rfl,by simpa using hi⟩
      · simp [letters, blocks, Cell.words, localize] at h
      · obtain ⟨pre,xs',ys',suf,he,hi⟩ := ih h
        exact ⟨.marked xs ys :: pre,xs',ys',suf,by simp [he],
          by simp only [List.length_cons]; omega⟩

theorem readOne_expand_local {α β : Type} [DecidableEq α] [DecidableEq β]
    {inner : List (Cell β)} (k i : ℕ) (cs : List (Cell α)) (b : β) :
    readOne (localize (α := α) i b) (expand inner k cs) = [] ∨
    readOne (localize (α := α) i b) (expand inner k cs) = readOne b inner := by
  let f : (α ⊕ (ℕ × β)) × Bool → Option Bool :=
    fun p => if p.1 = localize i b then some p.2 else none
  let g : β × Bool → Option Bool :=
    fun p => if p.1 = b then some p.2 else none
  have hf : f = fun p => match p with
    | (.inr (j,y),t) => if j = i then g (y,t) else none
    | (.inl _,_) => none := by
    funext p
    obtain ⟨a,t⟩ := p
    rcases a with a|⟨j,y⟩
    · simp [f, localize]
    · by_cases h : j = i <;> simp [f, g, localize, h]
  change readCells f (expand inner k cs) = [] ∨
    readCells f (expand inner k cs) = readOne b inner
  by_cases hm : localize (α := α) i b ∈ letters (expand inner k cs)
  · right
    obtain ⟨pre,xs,ys,suf,rfl,hi⟩ := expand_local_split hm
    rw [expand_append, ← hi, expand]
    have hp : readCells f (expand inner k pre) = [] := by
      rw [hf]
      exact read_local_outside (Or.inr hi.ge) g
    have hq : readCells f (expand inner (i+1) suf) = [] := by
      rw [hf]
      exact read_local_outside (Or.inl (by omega)) g
    have ht : readCells f [Cell.plain (ys.map Sum.inl)] = [] := by
      simp [readCells, Cell.tagged, List.filterMap_map, Function.comp_def, f, localize]
    have hfill : readCells f (fill i xs inner) = readOne b inner :=
      read_fill_locals i xs inner f g (by intros; simp [f,g,localize]) (by intros; simp [f,localize])
    simp only [readCells_append, hp, hq, ht, hfill, List.nil_append, List.append_nil]
  · left
    apply List.filterMap_eq_nil_iff.mpr
    intro p hp
    have hn : p.1 ≠ localize i b := by
      intro h
      exact hm (h ▸ tagged_of_letter hp)
    simp [f, hn]

theorem pickPair_swap {α : Type} [DecidableEq α] (a b : α) (w : List α) :
    pickPair a b w = pickPair b a w := by
  simp [pickPair, or_comm]

theorem not_mem_global_prefix {α : Type} [DecidableEq α]
    (pre : List (Cell α)) (xs ys : List α) (suf : List (Cell α)) (a : α) (ha : a ∈ xs)
    (hp : ∀ a, readOne a (pre ++ Cell.marked xs ys :: suf) = [] ∨
      ∃ d, readOne a (pre ++ Cell.marked xs ys :: suf) = true :: List.replicate d false) :
    a ∉ letters pre := by
  have hmark : true ∈ readOne a [Cell.marked xs ys] := by
    apply List.mem_filterMap.mpr
    refine ⟨(a,true), ?_, by simp⟩
    simp [Cell.tagged, ha]
  have hp' := hp a
  have hpre : readOne a (pre ++ Cell.marked xs ys :: suf) =
      readOne a pre ++ readOne a [Cell.marked xs ys] ++ readOne a suf := by
    change readOne a (pre ++ ([Cell.marked xs ys] ++ suf)) = _
    rw [readOne_append, readOne_append, List.append_assoc]
  rw [hpre] at hp'
  have hn : readOne a pre = [] := by
    rcases hp' with he|⟨d,he⟩
    · have hh : true ∈ readOne a pre ++ readOne a [Cell.marked xs ys] ++ readOne a suf := by
        simp [hmark]
      rw [he] at hh
      exact (List.not_mem_nil hh).elim
    · cases hk : readOne a pre with
      | nil => rfl
      | cons z zs =>
        rw [hk] at he
        have htail : zs ++ readOne a [Cell.marked xs ys] ++ readOne a suf =
            List.replicate d false := by simpa using (List.cons.inj he).2
        have hh : true ∈ zs ++ readOne a [Cell.marked xs ys] ++ readOne a suf := by simp [hmark]
        simp [htail] at hh
  intro hm
  rw [letters_read] at hm
  obtain ⟨⟨x,t⟩,ht,he⟩ := List.mem_filterMap.mp hm
  have hxa : x = a := Option.some.inj he
  subst x
  have ht' : t ∈ readOne a pre := List.mem_filterMap.mpr ⟨(a,t),ht,by simp⟩
  simp [hn] at ht'

theorem expand_global_absent {α β : Type} [DecidableEq α] [DecidableEq β]
    {inner : List (Cell β)} (cs : List (Cell α)) (k : ℕ) (a : α)
    (hs : ∀ xs ys, Cell.marked xs ys ∈ cs → xs.length = startCount inner)
    (ha : a ∉ letters cs) :
    Sum.inl a ∉ letters (expand inner k cs) := by
  have hnil : readOne a cs = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro p hp
    have hne : p.1 ≠ a := fun e => ha (e ▸ tagged_of_letter hp)
    simp [hne]
  have hnil' := read_expand_global_one k cs a hs
  rw [hnil] at hnil'
  intro hm
  rw [letters_read] at hm
  obtain ⟨⟨p,t⟩,ht,he⟩ := List.mem_filterMap.mp hm
  have hpa : p = Sum.inl a := Option.some.inj he
  subst p
  have ht' : t ∈ readOne (Sum.inl a) (expand inner k cs) :=
    List.mem_filterMap.mpr ⟨(Sum.inl a,t),ht,by simp⟩
  simp [hnil'] at ht'

theorem read_global_runs {α ζ : Type} (f : α → Option ζ) (ts : List (α × Bool)) :
    Runs (ts.flatMap (extendFirst (f ∘ Prod.fst))) (ts.filterMap (f ∘ Prod.fst)) := by
  induction ts with
  | nil => exact Runs.nil
  | cons p ts ih =>
    obtain ⟨x,t⟩ := p
    cases hx : f x with
    | none => cases t <;> simpa [extendFirst, Function.comp_def, hx, List.filterMap_cons] using ih
    | some y =>
      cases t
      · simpa [extendFirst, Function.comp_def, hx, List.filterMap_cons] using
          (Runs.one (x := y) (s := [y]) (by simp)).append ih
      · simpa [extendFirst, Function.comp_def, hx, List.filterMap_cons] using
          (Runs.one (x := y) (s := [y,y]) (by simp)).append ih

theorem pair_expand_global_free {α β : Type} [DecidableEq α] [DecidableEq β]
    (inner : List (Cell β)) (cs : List (Cell α)) (k : ℕ) (a b : α)
    (hs : ∀ xs ys, Cell.marked xs ys ∈ cs → xs.length = startCount inner)
    (hab : a ≠ b) (hfree : Free (letters cs)) :
    Free (pickPair (Sum.inl a) (Sum.inl b) (letters (expand inner k cs))) := by
  let f : α → Option (α ⊕ ℕ × β) :=
    fun x => if x = a ∨ x = b then some (.inl x) else none
  have he : (fun x : (α ⊕ ℕ × β) × Bool =>
    if x.1 = Sum.inl a ∨ x.1 = Sum.inl b then some x.1 else none) =
      scanGlobal (f ∘ Prod.fst) := by
    funext p
    obtain ⟨x,t⟩ := p
    cases x <;> simp [scanGlobal, f]
  rw [pickPair_filterMap, readLetters]
  change Free (readCells (fun x => if x.1 = Sum.inl a ∨ x.1 = Sum.inl b then some x.1 else none)
    (expand inner k cs))
  rw [he, read_expand_global k cs _ hs]
  apply (read_global_runs f (cs.flatMap Cell.tagged)).free
  change Free (readCells (f ∘ Prod.fst) cs)
  rw [← readLetters]
  have he' : (letters cs).filterMap f = (pickPair a b (letters cs)).map Sum.inl := by
    simp [pickPair_filterMap, List.map_filterMap, f, apply_ite]
  rw [he']
  exact ((free_iff_pair _).mp hfree a b hab).map _ Sum.inl_injective

-- Check avoidance on each pair of symbols through its projection.
theorem expand_free {α β : Type} [DecidableEq α] [DecidableEq β]
    (inner : List (Cell β)) (cs : List (Cell α)) (k : ℕ)
    (hs : ∀ xs ys, Cell.marked xs ys ∈ cs → xs.length = startCount inner)
    (hd : ∀ xs ys, Cell.marked xs ys ∈ cs → xs.Nodup)
    (hp : ∀ a, readOne a cs = [] ∨ ∃ d, readOne a cs = true :: List.replicate d false)
    (ho : Free (letters cs)) (hi : Free (letters inner)) :
    Free (letters (expand inner k cs)) := by
  apply (free_iff_pair _).mpr
  have localCase (i : ℕ) (x : β) (z : α ⊕ (ℕ × β)) (hne : localize i x ≠ z) :
      Free (pickPair (localize i x) z (letters (expand inner k cs))) := by
    by_cases hm : localize (α := α) i x ∈ letters (expand inner k cs)
    · obtain ⟨pre,xs,ys,suf,he,hix⟩ := expand_local_split hm
      subst cs
      rw [expand_append, ← hix, expand]
      let P := letters (expand inner k pre)
      let M := letters (fill i xs inner)
      let S := letters ([Cell.plain (ys.map Sum.inl)] ++ expand inner (i+1) suf)
      have hform : letters (expand inner k pre ++ (fill i xs inner ++
          [Cell.plain (ys.map Sum.inl)] ++ expand inner (i+1) suf)) = P ++ M ++ S := by
        simp only [letters_append, List.append_assoc, P, M, S]
      rw [hform]
      have hxP (y : β) : localize (α := α) i y ∉ P := by
        intro h
        have := expand_local_range h
        omega
      have hxS (y : β) : localize (α := α) i y ∉ S := by
        intro h
        simp only [S, letters_append, List.mem_append] at h
        rcases h with h|h
        · simp [letters, blocks, Cell.words, localize] at h
        · have := expand_local_range h
          omega
      by_cases same : ∃ y, z = localize i y
      · obtain ⟨y,rfl⟩ := same
        have hP : pickPair (localize i x) (localize i y) P = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro a h
          have hx : a ≠ localize i x := fun e => hxP x (e ▸ h)
          have hy : a ≠ localize i y := fun e => hxP y (e ▸ h)
          simp [hx,hy]
        have hS : pickPair (localize i x) (localize i y) S = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro a h
          have hx : a ≠ localize i x := fun e => hxS x (e ▸ h)
          have hy : a ≠ localize i y := fun e => hxS y (e ▸ h)
          simp [hx,hy]
        have hM : pickPair (localize i x) (localize i y) M =
            (pickPair x y (letters inner)).map (localize i) := by
          dsimp only [M]
          rw [pickPair_filterMap, readLetters, pickPair_filterMap, List.map_filterMap, readLetters]
          apply read_fill_locals
          · intros b t
            by_cases h₁ : b = x <;> by_cases h₂ : b = y <;> simp [localize, apply_ite, h₁, h₂]
          · intros a t
            simp [localize]
        simp only [pickPair_append, hP, hS, hM, List.nil_append, List.append_nil]
        apply (hi.sublist List.filter_sublist).map
        intro a b h
        exact (Prod.mk.inj (Sum.inr.inj h)).2
      · have hPP := Runs.one (pickPair_const_right (b := z) (hxP x))
        have hSS := Runs.one (pickPair_const_right (b := z) (hxS x))
        have hsmall (hz : z ∉ M) : Free (pickPair (localize i x) z (P ++ M ++ S)) := by
          rw [pickPair_append, pickPair_append]
          exact ((hPP.append (Runs.one (pickPair_const_left (a := localize i x) hz))).append
            hSS).free (free_short (by simp))
        cases z with
        | inr z =>
          apply hsmall
          intro h
          rcases fill_letter_cases h with ⟨a,ha,he⟩|⟨b,hb,he⟩
          · cases he
          · exact same ⟨b,he⟩
        | inl a =>
          by_cases ha : a ∈ xs
          · have hmem : Cell.marked xs ys ∈ pre ++ Cell.marked xs ys :: suf := by simp
            obtain ⟨v,w,he,hv,hw⟩ :=
              fill_one_global (hd xs ys hmem) (hs xs ys hmem) ha
            have hnot : a ∉ letters pre := not_mem_global_prefix pre xs ys suf a ha hp
            have hnotP : Sum.inl a ∉ P := expand_global_absent pre k a
              (fun us vs h => hs us vs (List.mem_append_left _ h)) hnot
            have hnil : pickPair (localize i x) (Sum.inl a) P = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro b hb
              have hn1 : b ≠ localize i x := fun e => hxP x (e ▸ hb)
              have hn2 : b ≠ Sum.inl a := fun e => hnotP (e ▸ hb)
              simp [hn1,hn2]
            simp only [pickPair_append, hnil, List.nil_append]
            rw [show M = v ++ [Sum.inl a, Sum.inl a] ++ w from he, pickPair_append, pickPair_append]
            have h1 := Runs.one (pickPair_const_left (a := localize i x) hv)
            have h2 : Runs (pickPair (localize i x) (Sum.inl a) [Sum.inl a, Sum.inl a]) [Sum.inl a] := by
              apply Runs.one
              simp [pickPair]
            have h3 := Runs.one (pickPair_const_left (a := localize i x) hw)
            exact (((h1.append h2).append h3).append hSS).free (free_short (by simp))
          · apply hsmall
            intro h
            rcases fill_letter_cases h with ⟨a',ha',he⟩|⟨b,hb,he⟩
            · exact ha ((Sum.inl.inj he).symm ▸ ha')
            · simp [localize] at he
    · exact (Runs.one (pickPair_const_right (b := z) hm)).free (free_short (by simp))
  intro a b hn
  rcases a with a|⟨i,x⟩
  · rcases b with b|⟨j,y⟩
    · exact pair_expand_global_free inner cs k a b hs (fun e => hn (congrArg Sum.inl e)) ho
    · rw [pickPair_swap]
      exact localCase j y (Sum.inl a) hn.symm
  · exact localCase i x b hn

def Cell.OK {α : Type} (m : ℕ) : Cell α → Prop
  | .plain ys => ys.Nodup
  | .marked xs ys => xs.length = m ∧ xs.Nodup ∧ ys.Nodup

def CellsOK {α : Type} (m : ℕ) (cs : List (Cell α)) := ∀ c ∈ cs, c.OK m

def cost {α : Type} (cs : List (Cell α)) := (blocks cs).length

-- Record a uniform marked width, a uniform multiplicity, and a bound on the number of blocks.
structure Dense {α : Type} [DecidableEq α] (d m : ℕ) (cs : List (Cell α)) : Prop where
  free : Free (letters cs)
  ok : CellsOK m cs
  counts : ∀ a, readOne a cs = [] ∨ readOne a cs = true :: List.replicate d false
  many : 2 ≤ startCount cs
  budget : cost cs + (2*d + 4) ≤ (2*d + 4) * startCount cs

theorem cost_append {α : Type} (cs ds : List (Cell α)) :
    cost (cs ++ ds) = cost cs + cost ds := by simp [cost, blocks]

theorem startCount_append {α : Type} (cs ds : List (Cell α)) :
    startCount (cs ++ ds) = startCount cs + startCount ds := by simp [startCount]

theorem localize_injective {α β : Type} (k : ℕ) : Function.Injective (localize (α := α) (β := β) k) :=
  fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2

theorem fill_counts {α β : Type} (inner : List (Cell β)) (k : ℕ) (xs : List α) :
    startCount (fill k xs inner) = startCount inner ∧ cost (fill k xs inner) = cost inner := by
  induction inner generalizing xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    cases c with
    | plain ys =>
      obtain ⟨h₁,h₂⟩ := ih xs
      simp [fill, startCount, cost, blocks, Cell.markedCount, Cell.words] at h₁ h₂ ⊢
      exact ⟨h₁,h₂⟩
    | marked ys zs =>
      cases xs with
      | nil =>
        obtain ⟨h₁,h₂⟩ := ih []
        simp [fill, startCount, cost, blocks, Cell.markedCount, Cell.words] at h₁ h₂ ⊢
        exact ⟨h₁,h₂⟩
      | cons x xs =>
        obtain ⟨h₁,h₂⟩ := ih xs
        simp [fill, startCount, cost, blocks, Cell.markedCount, Cell.words] at h₁ h₂ ⊢
        exact ⟨h₁,h₂⟩

theorem fill_valid {α β : Type} (inner : List (Cell β)) (k : ℕ) (xs : List α) (m : ℕ)
    (hi : CellsOK m inner) (hlen : xs.length = startCount inner) :
    CellsOK (m+1) (fill k xs inner) := by
  induction inner generalizing xs with
  | nil => simp [fill, CellsOK]
  | cons c cs ih =>
    have ht : CellsOK m cs := fun c' hc' => hi c' (List.mem_cons_of_mem _ hc')
    have hh := hi c (by simp)
    cases c with
    | plain ys =>
      have he : xs.length = startCount cs := by simpa [startCount, Cell.markedCount] using hlen
      intro b hb
      rcases List.mem_cons.mp hb with rfl|h
      · exact hh.map (localize_injective k)
      · exact ih xs ht he b h
    | marked ys zs =>
      cases xs with
      | nil => simp [startCount, Cell.markedCount] at hlen; omega
      | cons x xs =>
        have he : xs.length = startCount cs := by
          simp [startCount, Cell.markedCount] at hlen ⊢
          omega
        intro b hb
        rcases List.mem_cons.mp hb with rfl|h
        · change (ys.map (localize k) ++ [Sum.inl x]).length = m+1 ∧
            (ys.map (localize k) ++ [Sum.inl x]).Nodup ∧
            (Sum.inl x :: zs.map (localize k)).Nodup
          obtain ⟨hh₁,hh₂,hh₃⟩ := hh
          refine ⟨by simp [hh₁], ?_, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hh₂.map (localize_injective k), by simp, by simp [localize]⟩
          · exact List.nodup_cons.mpr ⟨by simp [localize], hh₃.map (localize_injective k)⟩
        · exact ih xs ht he b h

theorem expand_valid {α β : Type} {outer : List (Cell α)} {inner : List (Cell β)}
    (k m : ℕ) (ho : CellsOK (startCount inner) outer) (hi : CellsOK m inner) :
    CellsOK (m+1) (expand inner k outer) := by
  induction outer generalizing k with
  | nil => simp [expand, CellsOK]
  | cons c cs ih =>
    have ht : CellsOK (startCount inner) cs := fun c' hc' => ho c' (List.mem_cons_of_mem _ hc')
    have hh := ho c (by simp)
    cases c with
    | plain ys =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl|h
      · exact hh.map Sum.inl_injective
      · exact ih (k+1) ht b h
    | marked xs ys =>
      intro b hb
      simp only [expand, List.mem_append, List.mem_singleton] at hb
      rcases hb with (h|rfl)|h
      · exact fill_valid inner k xs m hi hh.1 b h
      · exact hh.2.2.map Sum.inl_injective
      · exact ih (k+1) ht b h

theorem expand_counts {α β : Type} (outer : List (Cell α)) (inner : List (Cell β)) (k : ℕ) :
    startCount (expand inner k outer) = startCount inner * startCount outer ∧
    cost (expand inner k outer) + startCount outer =
      cost inner * startCount outer + cost outer := by
  induction outer generalizing k with
  | nil => simp [expand, startCount, cost, blocks]
  | cons c cs ih =>
    obtain ⟨h₁,h₂⟩ := ih (k+1)
    cases c with
    | plain ys =>
      change startCount ([Cell.plain (ys.map Sum.inl)] ++ expand inner (k+1) cs) =
          startCount inner * startCount (Cell.plain ys :: cs) ∧ _
      simp only [expand, startCount_append]
      simp [startCount, Cell.markedCount, cost, blocks, Cell.words] at h₁ h₂ ⊢
      exact ⟨h₁,by omega⟩
    | marked xs ys =>
      obtain ⟨h₃,h₄⟩ := fill_counts inner k xs
      simp only [expand, startCount_append, cost_append, h₃, h₄, h₁]
      simp [startCount, Cell.markedCount, cost, blocks, Cell.words, Nat.mul_add] at h₂ ⊢
      omega

theorem replicate_false_inflate (d : ℕ) :
    (List.replicate d false).flatMap (fun t => if t then [true,false] else [false]) =
      List.replicate d false := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ, ih]

theorem dense_expand {α β : Type} [DecidableEq α] [DecidableEq β]
    {outer : List (Cell α)} {inner : List (Cell β)} {d m : ℕ}
    (ho : Dense d (startCount inner) outer) (hi : Dense (d+1) m inner) :
    Dense (d+1) (m+1) (expand inner 0 outer) := by
  have hs (xs ys) (hz : Cell.marked xs ys ∈ outer) := (ho.ok _ hz).1
  have hnd (xs ys) (hz : Cell.marked xs ys ∈ outer) := (ho.ok _ hz).2.1
  have hcounts := expand_counts outer inner 0
  refine ⟨expand_free inner outer 0 hs hnd ?_ ho.free hi.free, expand_valid 0 m ho.ok hi.ok,
    ?_, ?_, ?_⟩
  · intro a
    rcases ho.counts a with h|h
    · exact Or.inl h
    · exact Or.inr ⟨d,h⟩
  · intro a
    rcases a with a|⟨i,b⟩
    · rw [read_expand_global_one 0 outer a hs]
      rcases ho.counts a with h|h
      · simp [h]
      · right
        rw [h]
        simp [replicate_false_inflate, List.replicate_succ]
    · change readOne (localize i b) (expand inner 0 outer) = [] ∨
        readOne (localize i b) (expand inner 0 outer) = true :: List.replicate (d+1) false
      obtain h|h := readOne_expand_local (α := α) 0 i outer b
      · exact Or.inl h
      · rw [h]
        exact hi.counts b
  · rw [hcounts.1]
    exact le_trans hi.many (Nat.le_mul_of_pos_right _ (by have := ho.many; omega))
  · rw [hcounts.1]
    let D := 2 * (d+1) + 4
    change cost (expand inner 0 outer) + D ≤ D * (startCount inner * startCount outer)
    have hinner : cost inner + D ≤ D * startCount inner := hi.budget
    have hout : cost outer + D ≤ D * startCount outer := by
      have h₁ := ho.budget
      have h₂ := ho.many
      have he : D = (2*d+4)+2 := by dsimp [D]; omega
      rw [he, Nat.add_mul]
      omega
    have hmul := Nat.mul_le_mul_right (startCount outer) hinner
    rw [Nat.add_mul, Nat.mul_assoc D] at hmul
    omega

theorem free_of_nodup {α : Type} {w : List α} (h : w.Nodup) : Free w := by
  intro a b hab hn
  have he := h.sublist hn
  simp at he

theorem ofFn_nodup {α : Type} {n : ℕ} (f : Fin n → α) (hf : Function.Injective f) :
    (List.ofFn f).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j hij
  apply Fin.ext
  simpa using congrArg Fin.val (hf (by simpa using hij))

theorem marker_read {α : Type} (cs : List (Cell α)) :
    markers cs = readCells (fun z => if z.2 then some z.1 else none) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [markers, readCells, Cell.tagged, Cell.marks, List.filterMap_map] at ih ⊢ <;> rw [ih]

theorem word_profile_counts {α : Type} [DecidableEq α] (cs : List (Cell α)) (a : α) :
    (letters cs).count a = (readOne a cs).length ∧
    (markers cs).count a = (readOne a cs).count true := by
  rw [letters_read, marker_read]
  unfold readOne readCells
  generalize (cs.flatMap Cell.tagged) = ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨b,t⟩ := p
    obtain ⟨h₁,h₂⟩ := ih
    simp at h₁
    by_cases h : b = a <;> cases t <;>
      simp [h, h₁, h₂]

theorem readOne_length_le_one {α : Type} [DecidableEq α] {cs : List (Cell α)}
    (h : (letters cs).Nodup) (a : α) : (readOne a cs).length ≤ 1 :=
  (word_profile_counts cs a).1 ▸ (List.nodup_iff_count_le_one.mp h a)

theorem dense_zero (m : ℕ) :
    ∃ (α : Type) (_ : DecidableEq α) (cs : List (Cell α)), Dense 0 m cs := by
  let l : Bool → List (Bool × Fin m) := fun b => List.ofFn (fun i => (b,i))
  have hnd (b) : (l b).Nodup := ofFn_nodup _ (fun _ _ he => (Prod.mk.inj he).2)
  have hdis : List.Disjoint (l false) (l true) := by
    apply List.disjoint_left.mpr
    rintro ⟨z,i⟩ h1 h2
    simp [l, List.mem_ofFn] at h1 h2
    cases z <;> simp_all
  let cs := [Cell.marked (l false) [], Cell.marked (l true) []]
  have hletters : letters cs = l false ++ l true := by simp [cs, letters, blocks, Cell.words]
  have hn : (letters cs).Nodup := by
    rw [hletters, List.nodup_append]
    exact ⟨hnd _,hnd _,fun a ha b hb h => hdis ha (h ▸ hb)⟩
  refine ⟨Bool × Fin m, inferInstance, cs, free_of_nodup hn, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [cs, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl|rfl <;> exact ⟨by simp [l],hnd _,by simp⟩
  · intro a
    have hc := readOne_length_le_one hn a
    rcases he : readOne a cs with _|⟨t,ts⟩
    · exact Or.inl rfl
    · right
      have hts : ts = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [he, List.length_cons] at hc
        omega
      have hm : t ∈ readOne a cs := by simp [he]
      obtain ⟨⟨x,tag⟩,hz,he'⟩ := List.mem_filterMap.mp hm
      have htago : (x,tag) ∈ cs.flatMap Cell.tagged := hz
      have htag : tag = true := by
        simp only [cs, List.flatMap_cons, Cell.tagged, List.map_nil, List.append_nil,
          List.flatMap_nil, List.mem_append, List.mem_map] at htago
        rcases htago with ⟨z,_,h⟩|⟨z,_,h⟩
        · exact (Prod.mk.inj h).2.symm
        · exact (Prod.mk.inj h).2.symm
      by_cases hx : x = a
      · have ht : t = true := by simpa [hx,htag] using he'.symm
        simp [ht,hts]
      · simp [hx] at he'
  · change 2 ≤ 2
    omega
  · change 4+4 ≤ 4*2
    omega

def unitCells (d : ℕ) : List (Cell Bool) :=
  [Cell.marked [false] []] ++ List.replicate d (Cell.plain [false]) ++
  [Cell.marked [true] []] ++ List.replicate d (Cell.plain [true])

theorem one_run {α : Type} (a : α) (d : ℕ) :
    Runs (List.replicate d a) [a] := by
  apply Runs.one
  intro z hz
  exact (List.mem_replicate.mp hz).2

theorem unit_dense (d : ℕ) : Dense d 1 (unitCells d) := by
  have htag (b : Bool) :
      (List.replicate d (Cell.plain [b])).flatMap Cell.tagged = List.replicate d (b,false) := by
    induction d with
    | zero => rfl
    | succ d ih => simp [List.replicate_succ, Cell.tagged, ih]
  have hword : letters (unitCells d) =
      List.replicate (d+1) false ++ List.replicate (d+1) true := by
    rw [letters_read]
    simp [readCells, unitCells, Cell.tagged, htag, List.replicate_succ]
  have hstart (b : Bool) : startCount (List.replicate d (Cell.plain [b])) = 0 := by
    simp [startCount, Cell.markedCount]
  have hcost (b : Bool) : cost (List.replicate d (Cell.plain [b])) = d := by
    clear htag hword hstart
    induction d with
    | zero => rfl
    | succ d ih =>
      change cost ([Cell.plain [b]] ++ List.replicate d (Cell.plain [b])) = d+1
      rw [cost_append, ih]
      change 1 + d = d+1
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hword]
    exact ((one_run false (d+1)).append (one_run true (d+1))).free (free_short (by decide))
  · intro c hc
    simp only [unitCells, List.mem_append, List.mem_singleton] at hc
    rcases hc with ((rfl|h)|rfl)|h
    · simp [Cell.OK]
    · rw [(List.mem_replicate.mp h).2]
      simp [Cell.OK]
    · simp [Cell.OK]
    · rw [(List.mem_replicate.mp h).2]
      simp [Cell.OK]
  · intro a
    right
    cases a <;> simp [readOne, readCells, unitCells, Cell.tagged, htag,
      List.filterMap_replicate_of_none]
  · rw [unitCells, startCount_append, startCount_append, startCount_append, hstart, hstart]
    decide
  · rw [unitCells, startCount_append, startCount_append, startCount_append,
      cost_append, cost_append, cost_append, hstart, hstart, hcost, hcost]
    change (2+d+2+d)+(2*d+4) ≤ (2*d+4)*(1+0+1+0)
    omega

-- Induct on the multiplicity and then the marked width to obtain arbitrarily dense words.
theorem dense_exists (d m : ℕ) (hm : 0 < m) :
    ∃ (α : Type) (_ : DecidableEq α) (cs : List (Cell α)), Dense d m cs := by
  induction d generalizing m with
  | zero => exact dense_zero m
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m =>
      clear hm
      induction m with
      | zero => exact ⟨Bool,inferInstance,unitCells (d+1),unit_dense (d+1)⟩
      | succ m ih' =>
        obtain ⟨β, instβ, inner, hi⟩ := ih'
        obtain ⟨α, instα, outer, ho⟩ := ih (startCount inner) (by have := hi.many; omega)
        exact ⟨α ⊕ ℕ × β, inferInstance, expand inner 0 outer, dense_expand ho hi⟩

theorem marker_length {α : Type} {m : ℕ} {cs : List (Cell α)} (h : CellsOK m cs) :
    (markers cs).length = m * startCount cs := by
  induction cs with
  | nil => simp [markers,startCount]
  | cons c cs ih =>
    have hh := h c (by simp)
    have ht := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    cases c with
    | plain ys => simpa [markers,startCount,Cell.marks,Cell.markedCount] using ht
    | marked xs ys =>
      have hxs : xs.length = m := hh.1
      simp [markers,startCount,Cell.marks,Cell.markedCount,Nat.mul_add,hxs] at ht ⊢
      omega

theorem sum_counts {α : Type} [DecidableEq α] (s : Finset α) (w : List α)
    (h : ∀ a ∈ w, a ∈ s) : ∑ a ∈ s, w.count a = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := h a (by simp)
    have hw := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have he (b : α) : (a :: w).count b = w.count b + if b = a then 1 else 0 := by
      by_cases hab : b = a
      · simp [hab]
      · simp [hab, Ne.symm hab]
    rw [Finset.sum_congr rfl (fun b _ => he b), Finset.sum_add_distrib, hw]
    simp [Finset.sum_ite_eq', ha]

theorem dense_sizes {α : Type} [DecidableEq α] {d m : ℕ} {cs : List (Cell α)}
    (h : Dense d m cs) :
    (letters cs).toFinset.card = m * startCount cs ∧
      (letters cs).length = (d+1) * (letters cs).toFinset.card := by
  let s := (letters cs).toFinset
  have hc (a : α) : (letters cs).count a = 0 ∧ (markers cs).count a = 0 ∨
      (letters cs).count a = d+1 ∧ (markers cs).count a = 1 := by
    obtain ⟨h₁,h₂⟩ := word_profile_counts cs a
    rcases h.counts a with h|h
    · simp [h,h₁,h₂]
    · right
      simp [h,h₁,h₂,List.count_replicate]
  have hnd : (markers cs).Nodup := List.nodup_iff_count_le_one.mpr (fun a => by
    rcases hc a with h|h <;> simp [h.2])
  have hmark : (markers cs).toFinset = s := by
    ext a
    change a ∈ (markers cs).toFinset ↔ a ∈ (letters cs).toFinset
    simp only [List.mem_toFinset, ← List.count_pos_iff]
    rcases hc a with h|h <;> simp [h.1,h.2]
  refine ⟨?_,?_⟩
  · change s.card = m * startCount cs
    rw [← hmark, List.toFinset_card_of_nodup hnd, marker_length h.ok]
  · change (letters cs).length = (d+1) * s.card
    rw [← sum_counts s (letters cs) (by simp [s])]
    have hx (a : α) (ha : a ∈ s) : (letters cs).count a = d+1 := by
      rcases hc a with h|h
      · have hh : 0 < (letters cs).count a := List.count_pos_iff.mpr (List.mem_toFinset.mp ha)
        omega
      · exact h.1
    simp [Finset.sum_congr rfl hx, Nat.mul_comm]

theorem pack {α : Type} (k : ℕ) (hk : 0 < k) (l : List α) :
    ∃ bs : List (List α), bs.flatten <+ l ∧
      (∀ b ∈ bs, b.length = k ∧ b <+ l) ∧ l.length < k * (bs.length+1) := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    by_cases hnk : k ≤ l.length
    · have hdrop : (l.drop k).length < n := by simp [List.length_drop, ← h]; omega
      obtain ⟨bs, hbs, hb, hc⟩ := ih (l.drop k).length hdrop _ rfl
      refine ⟨l.take k :: bs, ?_, ?_, ?_⟩
      · change l.take k ++ bs.flatten <+ l
        simpa using (List.Sublist.refl (l.take k)).append hbs
      · intro b hmem
        rcases List.mem_cons.mp hmem with rfl|hmem
        · exact ⟨by simp [List.length_take, min_eq_left hnk], List.take_sublist _ _⟩
        · exact ⟨(hb b hmem).1, (hb b hmem).2.trans (List.drop_sublist _ _)⟩
      · simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at hc ⊢
        simp only [List.length_drop] at hc
        omega
    · exact ⟨[], List.nil_sublist _, by simp, by simp; omega⟩

-- Discard the short remainder of each block, preserving the order of the full chunks.
theorem packAll {α : Type} (k : ℕ) (hk : 0 < k) (ls : List (List α))
    (hn : ∀ l ∈ ls, l.Nodup) :
    ∃ bs : List (List α), bs.flatten <+ ls.flatten ∧
      (∀ b ∈ bs, b.length = k ∧ b.Nodup) ∧ ls.flatten.length ≤ k * (bs.length + ls.length) := by
  induction ls with
  | nil => exact ⟨[], List.Sublist.refl _, by simp, by simp⟩
  | cons l ls ih =>
    obtain ⟨bs,hbs,hbs',hb⟩ := pack k hk l
    obtain ⟨cs,hcs,hcs',hc⟩ := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
    refine ⟨bs ++ cs, by simpa [List.flatten_append] using hbs.append hcs, ?_, ?_⟩
    · intro b h
      rcases List.mem_append.mp h with h|h
      · exact ⟨(hbs' b h).1, (hn l (by simp)).sublist (hbs' b h).2⟩
      · exact hcs' b h
    · simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_add,
        Nat.mul_one] at hb hc ⊢
      omega

theorem free_fin_no_alt {n : ℕ} {w : List (Fin n)} (h : Free w) :
    ¬ OMA.S_mo_504646.HasAlternation w.get := by
  rintro ⟨a,b,c,d,e,hab,hbc,hcd,hde,hac,hce,hbd,hn⟩
  dsimp at hac hce hbd hn
  apply h (w.get a) (w.get b) hn
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let r : Fin 5 → Fin w.length := ![a,b,c,d,e]
  have hr : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> first | exact hab | exact hbc | exact hcd | exact hde
  refine ⟨OrderEmbedding.ofStrictMono r hr, ?_⟩
  intro i
  fin_cases i <;> simp [r, hac, hce, hbd]

theorem proper_of_fin {n C : ℕ} (w : List (Fin n)) (f : Fin n → Fin C)
    (h : ∀ i j : Fin w.length, i.val + 1 = j.val →
      w.get i ≠ w.get j → f (w.get i) ≠ f (w.get j)) : Proper f w := by
  intro p a b q he hn
  subst w
  let i : Fin (p ++ a :: b :: q).length := ⟨p.length, by simp⟩
  let j : Fin (p ++ a :: b :: q).length := ⟨p.length+1, by simp⟩
  have hi : (p ++ a :: b :: q).get i = a := by
    simp [i, List.getElem_append_right]
  have hj : (p ++ a :: b :: q).get j = b := by
    simp [j, List.getElem_append_right]
  have hh := h i j rfl (by simpa only [hi,hj] using hn)
  simpa only [hi,hj] using hh

theorem noColorFromBlocks {n C : ℕ} {ls : List (List (Fin n))}
    (hfree : Free ls.flatten) (ha : ∀ b ∈ ls, C < b.length ∧ b.Nodup)
    (hc : pairWidth C * (C*n+1) ≤ ls.length) :
    ∃ w : List (Fin n), Free w ∧ ∀ f : Fin n → Fin C, ¬ Proper f w := by
  classical
  have hq : 0 < pairWidth C := by unfold pairWidth; positivity
  obtain ⟨bs,hbs,hb,hlen⟩ := pack (pairWidth C) hq ls
  have hv : ∀ b ∈ bs, b.length = pairWidth C ∧ ∀ l ∈ b, C < l.length ∧ l.Nodup := by
    intro b h
    exact ⟨(hb b h).1, fun l hl => ha l ((hb b h).2.subset hl)⟩
  have hB : C*n+1 ≤ bs.length := by
    by_contra! hn
    have hm := Nat.mul_le_mul_left (pairWidth C) (show bs.length+1 ≤ C*n+1 by omega)
    omega
  obtain ⟨w, hw, B, hmem, hcard⟩ :=
    thinBatches bs hv (Finset.univ : Finset (Fin n → Fin C))
  have powBound (x : ℕ) : x ≤ 2^x := by
    induction x with
    | zero => simp
    | succ x ih =>
      have hp : 0 < (2 : ℕ)^x := Nat.pow_pos (by decide)
      rw [pow_succ]
      omega
  have hmax : C^n < 2 ^ bs.length := by
    calc
      C^n ≤ (2^C)^n := Nat.pow_le_pow_left (powBound C) _
      _ = 2^(C*n) := (Nat.pow_mul 2 C n).symm
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  have hBnil : B = ∅ := by
    apply Finset.card_eq_zero.mp
    by_contra! hne
    have hm := Nat.mul_le_mul_left (2^bs.length) (show 1 ≤ B.card by omega)
    simp only [Nat.mul_one] at hm
    have hi : 2^bs.length ≤ C^n := hm.trans (by simpa using hcard)
    omega
  refine ⟨w, hfree.sublist (hw.trans hbs.flatten), ?_⟩
  intro f hf
  have he := hmem f (Finset.mem_univ _) hf
  simp [hBnil] at he

theorem ok_blocks {α : Type} {m : ℕ} {cs : List (Cell α)} (h : CellsOK m cs) :
    ∀ b ∈ blocks cs, b.Nodup := by
  intro b hb
  obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hb
  have hh := h c hc
  cases c with
  | plain ys =>
    simp [Cell.words] at hm
    subst b
    exact hh
  | marked xs ys =>
    simp [Cell.words] at hm
    rcases hm with rfl|rfl
    · exact hh.2.1
    · exact hh.2.2

theorem flatten_map_blocks {α β : Type} (f : α → β) (bs : List (List α)) :
    (bs.map (List.map f)).flatten = bs.flatten.map f := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

-- Choose the width and multiplicity to obtain enough full chunks for every color assignment.
theorem noColor (C : ℕ) :
    ∃ n, ∃ w : List (Fin n), Free w ∧ ∀ f : Fin n → Fin C, ¬ Proper f w := by
  let k := C+1
  let q := pairWidth C
  let t := k*q*(C+1)
  let d := 2*t+2
  have hk : 0 < k := by omega
  obtain ⟨α, inst, cs, hd⟩ := dense_exists d (4*k) (by omega)
  let s := (letters cs).toFinset
  let n := s.card
  have hsize := dense_sizes hd
  have hn : n = 4*k*startCount cs := hsize.1
  have hpos : 0 < n := by
    have hs : 0 < startCount cs := by have := hd.many; omega
    rw [hn]
    positivity
  have hcost : k * cost cs ≤ (t+2)*n := by
    calc
      k * cost cs ≤ k * ((2*d+4)*startCount cs) :=
        Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _) hd.budget)
      _ = (t+2)*n := by rw [hn]; dsimp only [d]; ring
  have hreq : k * (q*(C*n+1)) ≤ t*n := by
    calc
      k * (q*(C*n+1)) ≤ k * (q*((C+1)*n)) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        rw [Nat.add_mul, one_mul]
        omega
      _ = t*n := by dsimp only [t]; ring
  obtain ⟨bs,hsub,hbs,hpack⟩ := packAll k hk (blocks cs) (ok_blocks hd.ok)
  have hpack' : (letters cs).length ≤ k*(bs.length+cost cs) := hpack
  have hbound : k*(q*(C*n+1)+cost cs) ≤ (letters cs).length := by
    rw [hsize.2]
    change k * (q * (C * n + 1) + cost cs) ≤ (d+1)*n
    calc
      k * (q * (C*n+1) + cost cs) = k * (q*(C*n+1)) + k * cost cs := Nat.mul_add ..
      _ ≤ t*n + (t+2)*n := Nat.add_le_add hreq hcost
      _ = d*n := by dsimp only [d]; ring
      _ ≤ (d+1)*n := Nat.mul_le_mul_right _ (by omega)
  have hp : q*(C*n+1) ≤ bs.length := by
    have h := Nat.le_of_mul_le_mul_left (hbound.trans hpack') hk
    omega
  let f : α → Fin n := fun a => if h : a ∈ s then s.equivFin ⟨a,h⟩ else ⟨0,hpos⟩
  have hf : Set.InjOn f {a | a ∈ letters cs} := by
    intro a ha b hb he
    have ha' : a ∈ s := List.mem_toFinset.mpr ha
    have hb' : b ∈ s := List.mem_toFinset.mpr hb
    simp only [f, dif_pos ha', dif_pos hb'] at he
    exact congrArg Subtype.val (s.equivFin.injective he)
  let bs' := bs.map (List.map f)
  have hf' : Free bs'.flatten := by
    change Free (bs.map (List.map f)).flatten
    rw [flatten_map_blocks]
    exact (hd.free.map_on f hf).sublist (hsub.map f)
  have hw (b : List (Fin n)) (hb : b ∈ bs') : C < b.length ∧ b.Nodup := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hlen,hnd⟩ := hbs a ha
    refine ⟨by simp [hlen,k], (List.nodup_map_iff_inj_on hnd).mpr ?_⟩
    intro x hx y hy he
    exact hf
      (hsub.subset (List.mem_flatten.mpr ⟨a,ha,hx⟩))
      (hsub.subset (List.mem_flatten.mpr ⟨a,ha,hy⟩)) he
  obtain ⟨w, hw', hnc⟩ := noColorFromBlocks hf' hw (by simpa [bs'] using hp)
  exact ⟨n,w,hw',hnc⟩

end OMA.Mo504646

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504646.main) := by
  intro h
  obtain ⟨C, _, hall⟩ := h
  obtain ⟨n, w, hfree, hn⟩ := OMA.Mo504646.noColor C
  obtain ⟨f, hf⟩ := hall w.length n w.get (OMA.Mo504646.free_fin_no_alt hfree)
  exact hn f (OMA.Mo504646.proper_of_fin w f hf)
