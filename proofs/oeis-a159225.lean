import OMAStatements.S_oeis_a159225

/-!
# The generating function of A159225

A block of four squares with sum 25 is one of three multisets. This gives two
global families of boards, represented by pairs of binary arrays with one mark
per block. In one family the two arrays must have disjoint marks. We count both
families by classifying their binary arrays into row and column stripes, then
sum the resulting even and odd coefficients as formal power series.

Source: https://oeis.org/A159225
Credit: @darylmartis
-/

namespace A159225

def Fits (t : Bool) (x : Fin 6) : Prop :=
  if t then x = 1 ∨ x = 2 ∨ x = 4 else x = 0 ∨ x = 3 ∨ x = 4 ∨ x = 5

instance (t : Bool) (x : Fin 6) : Decidable (Fits t x) := by
  unfold Fits
  infer_instance

def firstMark (t : Bool) (x : Fin 6) : Bool :=
  if t then x == 1 else x == 3 || x == 5

def secondMark (t : Bool) (x : Fin 6) : Bool :=
  if t then x == 4 else x == 4 || x == 5

def writeRoot (t a b : Bool) : Fin 6 :=
  if t then (if a then 1 else if b then 4 else 2)
  else (if a then (if b then 5 else 3) else if b then 4 else 0)

def rootSum (a b c d : Fin 6) : ℕ := a.val ^ 2 + b.val ^ 2 + c.val ^ 2 + d.val ^ 2

def markSum (a b c d : Bool) : ℕ := a.toNat + b.toNat + c.toNat + d.toNat

theorem read_write_root : ∀ (t a b : Bool), (t = true → a = true → b = false) →
    firstMark t (writeRoot t a b) = a ∧ secondMark t (writeRoot t a b) = b := by decide

theorem write_read_root : ∀ t x, Fits t x →
    writeRoot t (firstMark t x) (secondMark t x) = x := by decide

theorem write_root_fits : ∀ t a b, Fits t (writeRoot t a b) := by decide

theorem true_marks_apart : ∀ x, firstMark true x = true → secondMark true x = false := by decide

def edgeBit (a b : Fin 6) : Bool := a == 1 || a == 2 || b == 1 || b == 2

theorem edgeBit_of_fit : ∀ (t : Bool) (a b : Fin 6), a.val ^ 2 + b.val ^ 2 ≤ 25 →
    Fits t a → Fits t b → edgeBit a b = t := by decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem read_block : ∀ t a b c d, rootSum a b c d = 25 →
    Fits t a → Fits t b → Fits t c → Fits t d →
    markSum (firstMark t a) (firstMark t b) (firstMark t c) (firstMark t d) = 1 ∧
    markSum (secondMark t a) (secondMark t b) (secondMark t c) (secondMark t d) = 1 := by
  decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem write_block : ∀ t a b c d a' b' c' d',
    markSum a b c d = 1 → markSum a' b' c' d' = 1 →
    (t = true → a = true → a' = false) → (t = true → b = true → b' = false) →
    (t = true → c = true → c' = false) → (t = true → d = true → d' = false) →
    rootSum (writeRoot t a a') (writeRoot t b b') (writeRoot t c c')
      (writeRoot t d d') = 25 := by decide

end A159225

namespace A159225

open OMA.S_oeis_a159225

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem uniform_block : ∀ a b c d, rootSum a b c d = 25 →
    edgeBit a b = edgeBit c d ∧ edgeBit a b = edgeBit a c ∧ edgeBit a b = edgeBit b d ∧
    Fits (edgeBit a b) a ∧ Fits (edgeBit a b) b ∧ Fits (edgeBit a b) c ∧ Fits (edgeBit a b) d := by
  decide

theorem cover_index {k : ℕ} (x : Fin (k + 2)) :
    ∃ i : Fin (k + 1), x = i.castSucc ∨ x = i.succ := by
  by_cases h : x.val < k + 1
  · exact ⟨⟨x.val, h⟩, Or.inl (Fin.ext rfl)⟩
  · refine ⟨Fin.last k, Or.inr (Fin.ext ?_)⟩
    simp
    omega

theorem familyUniform {k} (b : ValidArray k) : ∃ t : Bool, ∀ i j, Fits t (b.val i j) := by
  let kind (i j : Fin (k+1)) := edgeBit (b.val i.castSucc j.castSucc) (b.val i.castSucc j.succ)
  have blocks (i j : Fin (k+1)) := uniform_block _ _ _ _ (b.property i j)
  have vert (i : Fin k) (j : Fin (k+1)) : kind i.castSucc j = kind i.succ j :=
    (blocks i.castSucc j).1
  have horiz (i : Fin (k+1)) (j : Fin k) : kind i j.castSucc = kind i j.succ :=
    (blocks i j.castSucc).2.2.1.trans (blocks i j.succ).2.1.symm
  have rows (i j : Fin (k+1)) : kind i j = kind 0 j := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (vert i j).symm.trans ih
  have cols (j : Fin (k+1)) : kind 0 j = kind 0 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact (horiz 0 j).symm.trans ih
  refine ⟨kind 0 0, ?_⟩
  intro x y
  obtain ⟨i, hi⟩ := cover_index x
  obtain ⟨j, hj⟩ := cover_index y
  rw [← (rows i j).trans (cols j)]
  have fits := (blocks i j).2.2.2
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact fits.1
  · exact fits.2.1
  · exact fits.2.2.1
  · exact fits.2.2.2

end A159225

namespace A159225

abbrev Board (k : ℕ) := Fin (k + 2) → Fin (k + 2) → Bool

def Single {k : ℕ} (b : Board k) : Prop :=
  ∀ i j : Fin (k + 1),
    (b i.castSucc j.castSucc).toNat + (b i.castSucc j.succ).toNat +
    (b i.succ j.castSucc).toNat + (b i.succ j.succ).toNat = 1

def Apart {k : ℕ} (b c : Board k) : Prop := ∀ i j, b i j = true → c i j = false

abbrev Layer (k : ℕ) := {b : Board k // Single b}

abbrev SeparateLayers (k : ℕ) := {p : Layer k × Layer k // Apart p.1.val p.2.val}

end A159225

namespace A159225

open OMA.S_oeis_a159225

abbrev MarkedPair (k : ℕ) (t : Bool) :=
  {p : Layer k × Layer k // t = true → Apart p.1.val p.2.val}

def joinLayers {k t} (p : MarkedPair k t) : ValidArray k :=
  ⟨fun i j => writeRoot t (p.val.1.val i j) (p.val.2.val i j), fun i j =>
    write_block t _ _ _ _ _ _ _ _ (p.val.1.property i j) (p.val.2.property i j)
      (fun h => p.property h _ _) (fun h => p.property h _ _)
      (fun h => p.property h _ _) (fun h => p.property h _ _)⟩

def splitLayers {k} (b : ValidArray k) (t : Bool) (fit : ∀ i j, Fits t (b.val i j)) :
    MarkedPair k t := by
  have blocks (i j : Fin (k + 1)) :=
    read_block t _ _ _ _ (b.property i j)
      (fit i.castSucc j.castSucc) (fit i.castSucc j.succ)
      (fit i.succ j.castSucc) (fit i.succ j.succ)
  exact ⟨(⟨fun i j => firstMark t (b.val i j), fun i j => (blocks i j).1⟩,
      ⟨fun i j => secondMark t (b.val i j), fun i j => (blocks i j).2⟩),
    fun h i j => by subst t; exact true_marks_apart _⟩

theorem join_split {k} (b : ValidArray k) (t) (fit : ∀ i j, Fits t (b.val i j)) :
    joinLayers (splitLayers b t fit) = b := by
  apply Subtype.ext
  funext i j
  exact write_read_root t _ (fit i j)

theorem join_injective {k t} : Function.Injective (@joinLayers k t) := by
  intro p q h
  have cell (i j : Fin (k + 2)) := congrArg (fun b : ValidArray k => b.val i j) h
  have both (i j : Fin (k + 2)) :
      p.val.1.val i j = q.val.1.val i j ∧ p.val.2.val i j = q.val.2.val i j := by
    have hp := read_write_root t _ _ (fun ht => p.property ht i j)
    have hq := read_write_root t _ _ (fun ht => q.property ht i j)
    have hcell : writeRoot t (p.val.1.val i j) (p.val.2.val i j) =
        writeRoot t (q.val.1.val i j) (q.val.2.val i j) := cell i j
    rw [hcell] at hp
    exact ⟨hp.1.symm.trans hq.1, hp.2.symm.trans hq.2⟩
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;> funext i j
  · exact (both i j).1
  · exact (both i j).2

def boardBit {k} (b : ValidArray k) : Bool :=
  let z : Fin (k + 1) := 0
  edgeBit (b.val z.castSucc z.castSucc) (b.val z.castSucc z.succ)

theorem boardBit_of_fit {k} (b : ValidArray k) (t) (fit : ∀ i j, Fits t (b.val i j)) :
    boardBit b = t := by
  let z : Fin (k + 1) := 0
  have h := b.property z z
  apply edgeBit_of_fit t _ _ _ (fit _ _) (fit _ _)
  dsimp [z] at h ⊢
  omega

theorem join_tag {k t} (p : MarkedPair k t) : boardBit (joinLayers p) = t :=
  boardBit_of_fit _ _ (fun _ _ => write_root_fits _ _ _)

def joinEither {k} : (Layer k × Layer k) ⊕ SeparateLayers k → ValidArray k
  | .inl p => joinLayers (t := false) ⟨p, by simp⟩
  | .inr p => joinLayers (t := true) ⟨p.val, fun _ => p.property⟩

theorem joinEither_injective {k} : Function.Injective (@joinEither k) := by
  intro x y h
  cases x with
  | inl p =>
    cases y with
    | inl q => exact congrArg Sum.inl (congrArg Subtype.val (join_injective (t := false) h))
    | inr q =>
      have e := congrArg boardBit h
      simp only [joinEither, join_tag] at e
      cases e
  | inr p =>
    cases y with
    | inl q =>
      have e := congrArg boardBit h
      simp only [joinEither, join_tag] at e
      cases e
    | inr q =>
      exact congrArg Sum.inr (Subtype.ext
        (congrArg (fun r : MarkedPair k true => r.val) (join_injective (t := true) h)))

theorem joinEither_surjective {k}
    (uniform : ∀ b : ValidArray k, ∃ t, ∀ i j, Fits t (b.val i j)) :
    Function.Surjective (@joinEither k) := by
  intro b
  obtain ⟨t, h⟩ := uniform b
  cases t with
  | false => exact ⟨.inl (splitLayers b false h).val, join_split b false h⟩
  | true =>
    let p := splitLayers b true h
    exact ⟨.inr ⟨p.val, p.property rfl⟩, join_split b true h⟩

theorem card_layer_split {k}
    (uniform : ∀ b : ValidArray k, ∃ t, ∀ i j, Fits t (b.val i j)) :
    Nat.card (ValidArray k) = Nat.card (Layer k) ^ 2 + Nat.card (SeparateLayers k) := by
  classical
  letI : Finite (Layer k) := inferInstanceAs (Finite {b : Board k // Single b})
  letI : Finite (SeparateLayers k) := inferInstanceAs (Finite {p : Layer k × Layer k // _})
  have h := Nat.card_congr (Equiv.ofBijective (@joinEither k)
    ⟨joinEither_injective, joinEither_surjective uniform⟩)
  simpa [Nat.card_sum, Nat.card_prod, pow_two] using h.symm

end A159225

namespace A159225

def parity (i : ℕ) : Bool := decide (i % 2 = 1)

def RowStripe {k : ℕ} (b : Board k) : Prop :=
  ∃ p : Bool, ∃ q : Fin (k+2) → Bool,
    ∀ i j, b i j = ((parity i.val == p) && (parity j.val == q i))

lemma parity_succ (n : ℕ) : parity (n + 1) = !(parity n) := by
  unfold parity
  by_cases h : n % 2 = 1
  · have h' : (n + 1) % 2 ≠ 1 := by omega
    simp [h, h']
  · have h' : (n + 1) % 2 = 1 := by omega
    simp [h, h']

private def rowPair {k : ℕ} (b : Board k) (i : Fin (k + 2)) (j : Fin (k + 1)) :=
  (b i j.castSucc).toNat + (b i j.succ).toNat

private def phase {k : ℕ} (b : Board k) (j : Fin (k + 1)) :=
  decide (rowPair b 0 j = 0)

private lemma phase_spec {k : ℕ} {b : Board k} (h : Single b) (j : Fin (k + 1)) :
    ∀ i, rowPair b i j = (parity i.val == phase b j).toNat := by
  have step (i : Fin (k + 1)) : rowPair b i.castSucc j + rowPair b i.succ j = 1 := by
    simpa only [rowPair, Nat.add_assoc] using h i j
  apply Fin.induction
  · have h₀ := step 0
    change rowPair b 0 j + _ = 1 at h₀
    change rowPair b 0 j = (false == decide (rowPair b 0 j = 0)).toNat
    by_cases hz : rowPair b 0 j = 0
    · simp [hz]
    · have ho : rowPair b 0 j = 1 := by omega
      simp [ho]
  · intro i ih
    have hs := step i
    change rowPair b i.castSucc j = (parity i.val == phase b j).toNat at ih
    change rowPair b i.succ j = (parity (i.val + 1) == phase b j).toNat
    rw [parity_succ]
    cases hp : parity i.val <;> cases hq : phase b j <;> simp [hp, hq] at ih ⊢ <;> omega

private lemma row_pattern {k : ℕ} (r : Fin (k + 2) → Bool) (a : Bool)
    (h : ∀ j : Fin (k + 1), (r j.castSucc).toNat + (r j.succ).toNat = a.toNat) :
    ∀ j, r j = (a && (parity j.val == !(r 0))) := by
  apply Fin.induction
  · have hh := h 0
    change (r 0).toNat + _ = a.toNat at hh
    change r 0 = (a && (false == !(r 0)))
    cases ha : a <;> cases hr : r 0 <;> simp [ha, hr] at hh ⊢
  · intro j ih
    have hh := h j
    change r j.castSucc = (a && (parity j.val == !(r 0))) at ih
    change r j.succ = (a && (parity (j.val + 1) == !(r 0)))
    rw [parity_succ]
    rw [ih] at hh
    have binary_step (u v w y : Bool)
        (hs : (u && (v == !w)).toNat + y.toNat = u.toNat) :
        y = (u && ((!v) == !w)) := by decide +revert
    exact binary_step _ _ _ _ hh

private lemma stripe_of_phase {k : ℕ} {b : Board k} (h : Single b) (p : Bool)
    (hp : ∀ j, phase b j = p) : RowStripe b := by
  refine ⟨p, fun i => !(b i 0), fun i => row_pattern (b i) (parity i.val == p) ?_⟩
  intro j
  exact (phase_spec h j i).trans (by rw [hp])

private lemma phase_of_mark {k : ℕ} {b : Board k} (h : Single b)
    (i : Fin (k + 2)) (j : Fin (k + 1))
    (hm : b i j.castSucc = true ∨ b i j.succ = true) :
    phase b j = parity i.val := by
  have hh := phase_spec h j i
  have pos : 0 < rowPair b i j := by
    rcases hm with hm | hm <;> simp [rowPair, hm]
  cases hp : phase b j <;> cases hi : parity i.val <;> simp [hi, hp] at hh ⊢ <;> omega

lemma single_transpose {k : ℕ} {b : Board k} (h : Single b) :
    Single (fun i j => b j i) := by
  intro i j
  have hh := h j i
  dsimp
  omega

lemma rowStripe_single {k : ℕ} {b : Board k} (hs : RowStripe b) : Single b := by
  obtain ⟨p, q, hb⟩ := hs
  intro i j
  simp only [hb, Fin.val_castSucc, Fin.val_succ, parity_succ]
  have square (u v p q r : Bool) :
      ((u == p) && (v == q)).toNat + ((u == p) && ((!v) == q)).toNat +
      (((!u) == p) && (v == r)).toNat + (((!u) == p) && ((!v) == r)).toNat = 1 := by
    decide +revert
  exact square _ _ _ _ _

lemma single_stripes {k : ℕ} {b : Board k} (h : Single b) :
    RowStripe b ∨ RowStripe (fun i j => b j i) := by
  classical
  by_cases empty : ∃ i, ∀ j, b i j = false
  · obtain ⟨i, hi⟩ := empty
    left
    apply stripe_of_phase h (!(parity i.val))
    intro j
    have hh := phase_spec h j i
    simp only [rowPair, hi, Bool.toNat_false, Nat.add_zero] at hh
    cases hp : phase b j <;> cases hr : parity i.val <;> simp_all
  · push Not at empty
    let t : Board k := fun i j => b j i
    have ht : Single t := single_transpose h
    right
    change RowStripe t
    apply stripe_of_phase ht (phase t 0)
    apply Fin.induction
    · rfl
    · intro i ih
      obtain ⟨j, hj⟩ := empty i.succ.castSucc
      have hm : b i.succ.castSucc j = true := by simpa using hj
      have hl : phase t i.castSucc = parity j.val :=
        phase_of_mark ht j i.castSucc (Or.inr hm)
      have hr : phase t i.succ = parity j.val :=
        phase_of_mark ht j i.succ (Or.inl hm)
      exact (hr.trans hl.symm).trans ih

end A159225

namespace A159225

def gridBoard (k : ℕ) (p q : Bool) : Board k :=
  fun i j => (parity i.val == p) && (parity j.val == q)

def IsGrid {k : ℕ} (b : Board k) := ∃ p q, b = gridBoard k p q

private def representative (k : ℕ) (p : Bool) : Fin (k+2) :=
  if p then ⟨1, by omega⟩ else 0

private lemma representative_parity (k : ℕ) (p : Bool) :
    parity (representative k p).val = p := by
  cases p <;> rfl

lemma row_col_iff_grid {k : ℕ} (b : Board k) :
    RowStripe b ∧ RowStripe (fun i j => b j i) ↔ IsGrid b := by
  constructor
  · rintro ⟨⟨p,r,hr⟩,⟨q,s,hs⟩⟩
    refine ⟨p, q, funext fun i => funext fun j => ?_⟩
    rw [hr]
    dsimp only [gridBoard]
    by_cases hp : parity i.val = p
    · have hm := hr i (representative k (r i))
      rw [representative_parity, hp] at hm
      simp only [beq_self_eq_true, Bool.and_self] at hm
      have hh := hs (representative k (r i)) i
      change b i (representative k (r i)) = _ at hh
      rw [hm, representative_parity] at hh
      have hq : r i = q := by
        by_contra hn
        simp [hn] at hh
      rw [hq]
    · simp [beq_eq_false_iff_ne.mpr hp]
  · rintro ⟨p, q, rfl⟩
    exact ⟨⟨p, fun _ => q, fun _ _ => rfl⟩,
      ⟨q, fun _ => p, fun _ _ => Bool.and_comm _ _⟩⟩

lemma apart_mixed_grid {k : ℕ} {b c : Board k}
    (hb : RowStripe b) (hc : RowStripe (fun i j => c j i)) (hd : Apart b c) :
    IsGrid b ∨ IsGrid c := by
  obtain ⟨p, r, hr⟩ := hb
  obtain ⟨q, s, hs⟩ := hc
  change ∀ i j, c j i = _ at hs
  by_cases x : ∃ i, parity i.val = p ∧ r i = q
  · obtain ⟨a, hap, har⟩ := x
    right
    refine ⟨!p, q, funext fun i => funext fun j => ?_⟩
    rw [hs j i]
    dsimp only [gridBoard]
    by_cases hq : parity j.val = q
    · have hm : b a j = true := by simp [hr, hap, har, hq]
      have hn := hd a j hm
      rw [hs j a] at hn
      have hs' : s j = !p := by
        cases ha : s j <;> cases hp : p <;> simp_all
      simp [hq, hs']
    · simp [beq_eq_false_iff_ne.mpr hq]
  · left
    refine ⟨p, !q, funext fun i => funext fun j => ?_⟩
    rw [hr]
    dsimp only [gridBoard]
    by_cases hp : parity i.val = p
    · have hn : r i ≠ q := fun h => x ⟨i, hp, h⟩
      have hr' : r i = !q := by cases hv : r i <;> cases hq : q <;> simp_all
      rw [hr']
    · simp [beq_eq_false_iff_ne.mpr hp]

private def keyedGrid (k : ℕ) (s : Bool × Bool) := gridBoard k s.1 s.2

private lemma keyedGrid_mark (k : ℕ) (s : Bool × Bool) :
    keyedGrid k s (representative k s.1) (representative k s.2) = true := by
  simp [keyedGrid, gridBoard, representative_parity]

private lemma keyedGrid_injective (k : ℕ) : Function.Injective (keyedGrid k) := by
  intro s t h
  have hm := keyedGrid_mark k s
  rw [h] at hm
  simpa [keyedGrid, gridBoard, representative_parity, Prod.ext_iff] using hm

private def gridMap (k : ℕ) (s : Bool × Bool) : {b : Board k // IsGrid b} :=
  ⟨keyedGrid k s, s.1, s.2, rfl⟩

noncomputable def gridEquiv (k : ℕ) : (Bool × Bool) ≃ {b : Board k // IsGrid b} :=
  Equiv.ofBijective (gridMap k) ⟨fun _ _ h => keyedGrid_injective k (congrArg Subtype.val h),
    fun ⟨_, p, q, h⟩ => ⟨(p,q), Subtype.ext h.symm⟩⟩

lemma card_grid (k : ℕ) : Nat.card {b : Board k // IsGrid b} = 4 := by
  rw [Nat.card_congr (gridEquiv k).symm, Nat.card_eq_fintype_card]
  decide

private lemma apart_keyedGrid (k : ℕ) (s t : Bool × Bool) :
    Apart (keyedGrid k s) (keyedGrid k t) ↔ s ≠ t := by
  constructor
  · rintro h rfl
    have hn := h _ _ (keyedGrid_mark k s)
    rw [keyedGrid_mark] at hn
    contradiction
  · intro h i j hm
    by_contra hn
    have ht : keyedGrid k t i j = true := by simpa using hn
    simp [keyedGrid, gridBoard] at hm ht
    exact h (Prod.ext (hm.1.symm.trans ht.1) (hm.2.symm.trans ht.2))

abbrev DisjointGridPair (k : ℕ) :=
  {a : Board k × Board k // IsGrid a.1 ∧ IsGrid a.2 ∧ Apart a.1 a.2}

private abbrev GridKeyPair := {a : (Bool × Bool) × (Bool × Bool) // a.1 ≠ a.2}

private def gridPairMap (k : ℕ) (s : GridKeyPair) : DisjointGridPair k :=
  ⟨(keyedGrid k s.val.1, keyedGrid k s.val.2),
    (gridMap k s.val.1).property, (gridMap k s.val.2).property,
    (apart_keyedGrid k _ _).mpr s.property⟩

lemma card_disjoint_grid (k : ℕ) : Nat.card (DisjointGridPair k) = 12 := by
  have eqv : GridKeyPair ≃ DisjointGridPair k := Equiv.ofBijective (gridPairMap k) (by
    constructor
    · intro t u h
      apply Subtype.ext
      apply Prod.ext
      · exact keyedGrid_injective k (congrArg (fun x : DisjointGridPair k => x.val.1) h)
      · exact keyedGrid_injective k (congrArg (fun x : DisjointGridPair k => x.val.2) h)
    · rintro ⟨⟨a,b⟩, ha, hb, h⟩
      obtain ⟨p,q,ha⟩ := ha
      obtain ⟨r,s,hb⟩ := hb
      change a = _ at ha
      change b = _ at hb
      subst a
      subst b
      exact ⟨⟨((p,q),(r,s)), (apart_keyedGrid k _ _).mp h⟩, rfl⟩)
  rw [Nat.card_congr eqv.symm, Nat.card_eq_fintype_card]
  decide

end A159225

namespace A159225

theorem card_union_inter {α : Type*} [Finite α] (P Q U I : α → Prop)
    (hu : ∀ x, U x ↔ P x ∨ Q x) (hi : ∀ x, I x ↔ P x ∧ Q x) :
    Nat.card {x // U x} + Nat.card {x // I x} =
      Nat.card {x // P x} + Nat.card {x // Q x} := by
  classical
  letI := Fintype.ofFinite α
  let p := Finset.univ.filter P
  let q := Finset.univ.filter Q
  have union : Finset.univ.filter U = p ∪ q := by
    ext x
    simp [p, q, hu]
  have inter : Finset.univ.filter I = p ∩ q := by
    ext x
    simp [p, q, hi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, union, inter]
  exact Finset.card_union_add_card_inter p q

def pairIn {k} (P : Board k → Prop) (p : Board k × Board k) : Prop :=
  P p.1 ∧ P p.2 ∧ Apart p.1 p.2

def flatSeparate {k} : SeparateLayers k ≃ {p : Board k × Board k // pairIn Single p} where
  toFun p := ⟨(p.val.1.val, p.val.2.val), p.val.1.property, p.val.2.property, p.property⟩
  invFun p := ⟨(⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2.1⟩), p.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem transpose_counts {k} (P : Board k → Prop) :
    Nat.card {b : Board k // P (fun i j => b j i)} = Nat.card {b // P b} :=
  Nat.card_congr
    { toFun := fun b => ⟨fun i j => b.val j i, b.property⟩
      invFun := fun b => ⟨fun i j => b.val j i, b.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem transpose_pair_counts {k} (P : Board k → Prop) :
    Nat.card {p // pairIn (fun b : Board k => P (fun i j => b j i)) p} =
      Nat.card {p // pairIn P p} := by
  apply Nat.card_congr
  exact {
    toFun := fun p =>
      ⟨(fun i j => p.val.1 j i, fun i j => p.val.2 j i),
        p.property.1, p.property.2.1, fun i j => p.property.2.2 j i⟩
    invFun := fun p =>
      ⟨(fun i j => p.val.1 j i, fun i j => p.val.2 j i),
        p.property.1, p.property.2.1, fun i j => p.property.2.2 j i⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end A159225

namespace A159225

abbrev ColStripe {k : ℕ} (b : Board k) := RowStripe (fun i j => b j i)

theorem single_union {k} (b : Board k) : Single b ↔ RowStripe b ∨ ColStripe b := by
  refine ⟨single_stripes, ?_⟩
  rintro (h | h)
  · exact rowStripe_single h
  · exact single_transpose (rowStripe_single h)

theorem apart_symm {k} {b c : Board k} (h : Apart b c) : Apart c b := by
  intro i j hc
  cases hb : b i j with
  | false => rfl
  | true => exact hc.symm.trans (h i j hb)

theorem pair_union {k} (p : Board k × Board k) :
    pairIn Single p ↔ pairIn RowStripe p ∨ pairIn ColStripe p := by
  constructor
  · rintro ⟨a, b, d⟩
    rcases single_stripes a with ar | ac <;> rcases single_stripes b with br | bc
    · exact Or.inl ⟨ar, br, d⟩
    · rcases apart_mixed_grid ar bc d with g | g
      · exact Or.inr ⟨((row_col_iff_grid _).2 g).2, bc, d⟩
      · exact Or.inl ⟨ar, ((row_col_iff_grid _).2 g).1, d⟩
    · rcases apart_mixed_grid br ac (apart_symm d) with g | g
      · exact Or.inr ⟨ac, ((row_col_iff_grid _).2 g).2, d⟩
      · exact Or.inl ⟨((row_col_iff_grid _).2 g).1, br, d⟩
    · exact Or.inr ⟨ac, bc, d⟩
  · rintro (⟨a,b,d⟩ | ⟨a,b,d⟩)
    · exact ⟨rowStripe_single a, rowStripe_single b, d⟩
    · exact ⟨(single_union _).2 (Or.inr a), (single_union _).2 (Or.inr b), d⟩

theorem card_single_count (k : ℕ) :
    Nat.card (Layer k) + 4 = 2 * Nat.card {b : Board k // RowStripe b} := by
  have h := card_union_inter (@RowStripe k) ColStripe Single IsGrid single_union
    (fun b => (row_col_iff_grid b).symm)
  rw [card_grid, transpose_counts] at h
  simpa [two_mul] using h

theorem card_separate_count (k : ℕ) :
    Nat.card (SeparateLayers k) + 12 = 2 * Nat.card {p // pairIn (@RowStripe k) p} := by
  have inter (p : Board k × Board k) :
      pairIn IsGrid p ↔ pairIn RowStripe p ∧ pairIn ColStripe p := by
    simp only [pairIn, ← row_col_iff_grid]
    tauto
  have h := card_union_inter (pairIn (@RowStripe k)) (pairIn ColStripe)
    (pairIn Single) (pairIn IsGrid) pair_union inter
  have hg : Nat.card {p : Board k × Board k // pairIn IsGrid p} = 12 := card_disjoint_grid k
  have ht : Nat.card {p // pairIn (@ColStripe k) p} =
      Nat.card {p // pairIn (@RowStripe k) p} := transpose_pair_counts RowStripe
  rw [← Nat.card_congr (@flatSeparate k), hg, ht] at h
  simpa [two_mul] using h

end A159225

namespace A159225

abbrev RowIndices (k : ℕ) (p : Bool) := {i : Fin (k + 2) // parity i.val = p}
abbrev RowChoices (k : ℕ) (p : Bool) := RowIndices k p → Bool
abbrev RowCode (k : ℕ) := (p : Bool) × RowChoices k p
abbrev StripedBoards (k : ℕ) := {b : Board k // RowStripe b}
abbrev StripedPairs (k : ℕ) := {x : Board k × Board k // RowStripe x.1 ∧ RowStripe x.2 ∧ Apart x.1 x.2}

private def parityRep (k : ℕ) (p : Bool) : Fin (k + 2) :=
  ⟨p.toNat, by cases p <;> simp⟩

private lemma parity_rep (k : ℕ) (p : Bool) : parity (parityRep k p).val = p := by
  cases p <;> rfl

private def stripeAt {k : ℕ} (p : Bool) (q : RowChoices k p) : Board k :=
  fun i j => if h : parity i.val = p then parity j.val == q ⟨i,h⟩ else false

private lemma stripeAt_active {k : ℕ} {p : Bool} (q : RowChoices k p) (i : RowIndices k p)
    (j : Fin (k + 2)) : stripeAt p q i.val j = (parity j.val == q i) := by
  simp [stripeAt, i.property]

private lemma stripeAt_stripe {k : ℕ} (p : Bool) (q : RowChoices k p) :
    RowStripe (stripeAt p q) := by
  refine ⟨p, fun i => if h : parity i.val = p then q ⟨i,h⟩ else false, ?_⟩
  intro i j
  by_cases h : parity i.val = p <;> simp [stripeAt, h]

private lemma exists_stripeAt {k : ℕ} {b : Board k} (h : RowStripe b) :
    ∃ p q, stripeAt p q = b := by
  obtain ⟨p, q, h⟩ := h
  refine ⟨p, fun i => q i.val, ?_⟩
  funext i j
  rw [h]
  by_cases h' : parity i.val = p <;> simp [stripeAt, h']

private lemma stripeAt_phase {k : ℕ} {p r : Bool} {q : RowChoices k p} {s : RowChoices k r}
    (h : stripeAt p q = stripeAt r s) : p = r := by
  by_contra hn
  let i : RowIndices k p := ⟨parityRep k p, parity_rep k p⟩
  have he := congrFun (congrFun h i.val) (parityRep k (q i))
  rw [stripeAt_active, parity_rep] at he
  have hr : parity i.val.val ≠ r := by rw [i.property]; exact hn
  simp [stripeAt, hr] at he

private lemma stripeAt_inj {k : ℕ} {p : Bool} {q s : RowChoices k p}
    (h : stripeAt p q = stripeAt p s) : q = s := by
  funext i
  have he := congrFun (congrFun h i.val) (parityRep k (q i))
  simpa [stripeAt_active, parity_rep] using he.symm

private noncomputable def codeEquiv (k : ℕ) : RowCode k ≃ StripedBoards k :=
  Equiv.ofBijective (fun ⟨p,q⟩ => ⟨stripeAt p q, stripeAt_stripe p q⟩) (by
    constructor
    · rintro ⟨p,q⟩ ⟨r,s⟩ h
      have he := congrArg Subtype.val h
      change stripeAt p q = stripeAt r s at he
      obtain rfl := stripeAt_phase he
      rw [stripeAt_inj he]
    · rintro ⟨b,h⟩
      obtain ⟨p,q,hq⟩ := exists_stripeAt h
      exact ⟨⟨p,q⟩, Subtype.ext hq⟩)

private def indicesEquiv (k : ℕ) (p : Bool) :
    RowIndices k p ≃ Fin ((k + 3 - p.toNat) / 2) where
  toFun i := ⟨i.val.val / 2, by
    have hi := i.val.isLt
    have hp := i.property
    cases p <;> simp [parity] at hp ⊢ <;> omega⟩
  invFun i := ⟨⟨2*i.val + p.toNat, by
    have hi := i.isLt
    cases p <;> simp at hi ⊢ <;> omega⟩, by
    cases p <;> simp [parity]⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have hp := i.property
    cases p <;> simp [parity] at hp ⊢ <;> omega
  right_inv i := by
    apply Fin.ext
    cases p <;> simp <;> omega

private lemma card_choices (k : ℕ) (p : Bool) :
    Nat.card (RowChoices k p) = 2 ^ ((k + 3 - p.toNat) / 2) := by
  classical
  rw [Nat.card_fun, Nat.card_congr (indicesEquiv k p)]
  simp

theorem card_rowStripe (k : ℕ) :
    Nat.card (StripedBoards k) = 2 ^ ((k + 3) / 2) + 2 ^ ((k + 2) / 2) := by
  classical
  rw [← Nat.card_congr (codeEquiv k)]
  change Nat.card (Sigma _) = _
  rw [Nat.card_sigma, Fintype.sum_bool, card_choices, card_choices]
  change 2 ^ ((k+3-1)/2) + 2 ^ ((k+3-0)/2) = _
  rw [show k+3-1=k+2 by omega, Nat.sub_zero, Nat.add_comm]

private def flipChoices {k : ℕ} {p : Bool} (q : RowChoices k p) : RowChoices k p :=
  fun i => !(q i)

private lemma apart_same {k : ℕ} {p : Bool} (q s : RowChoices k p) :
    Apart (stripeAt p q) (stripeAt p s) ↔ s = flipChoices q := by
  constructor
  · intro h
    funext i
    have ha : stripeAt p q i.val (parityRep k (q i)) = true := by
      simp [stripeAt_active, parity_rep]
    have hs := h i.val _ ha
    rw [stripeAt_active, parity_rep] at hs
    change s i = !(q i)
    cases hq : q i <;> cases hr : s i <;> simp_all
  · rintro rfl i j h
    by_cases hi : parity i.val = p
    · have hj : parity j.val = q ⟨i,hi⟩ := by simpa [stripeAt, hi] using h
      simp [stripeAt, hi, hj, flipChoices]
    · simp [stripeAt, hi] at h

private lemma apart_opposite {k : ℕ} (p : Bool) (q : RowChoices k p) (s : RowChoices k (!p)) :
    Apart (stripeAt p q) (stripeAt (!p) s) := by
  intro i j h
  by_cases hi : parity i.val = p
  · have hj : parity i.val ≠ !p := by rw [hi]; cases p <;> decide
    simp [stripeAt, hj]
  · simp [stripeAt, hi] at h

private abbrev OppositeCode (k : ℕ) := (p : Bool) × (RowChoices k p × RowChoices k (!p))

private def pairOfCode {k : ℕ} : RowCode k ⊕ OppositeCode k → StripedPairs k
  | .inl ⟨p,q⟩ =>
    ⟨(stripeAt p q, stripeAt p (flipChoices q)), stripeAt_stripe _ _, stripeAt_stripe _ _,
      (apart_same q _).2 rfl⟩
  | .inr ⟨p,q,s⟩ =>
    ⟨(stripeAt p q, stripeAt (!p) s), stripeAt_stripe _ _, stripeAt_stripe _ _, apart_opposite p q s⟩

private lemma pairOfCode_inj (k : ℕ) : Function.Injective (@pairOfCode k) := by
  intro x y h
  have hf := congrArg (fun z : StripedPairs k => z.val.1) h
  have hs := congrArg (fun z : StripedPairs k => z.val.2) h
  rcases x with ⟨p,q⟩ | ⟨p,q,s⟩ <;> rcases y with ⟨r,u⟩ | ⟨r,u,v⟩ <;>
    dsimp [pairOfCode] at hf hs <;> obtain rfl := stripeAt_phase hf <;> obtain rfl := stripeAt_inj hf
  · rfl
  · have he := stripeAt_phase hs
    cases p <;> contradiction
  · have he := stripeAt_phase hs
    cases p <;> contradiction
  · rw [stripeAt_inj hs]

private lemma pairOfCode_surj (k : ℕ) : Function.Surjective (@pairOfCode k) := by
  rintro ⟨⟨b,c⟩,hb,hc,h⟩
  obtain ⟨p,q,rfl⟩ := exists_stripeAt hb
  obtain ⟨r,s,rfl⟩ := exists_stripeAt hc
  by_cases hpr : r = p
  · subst r
    obtain rfl := (apart_same q s).1 h
    exact ⟨.inl ⟨p,q⟩, rfl⟩
  · have he : r = !p := by cases p <;> cases r <;> simp_all
    subst r
    exact ⟨.inr ⟨p,q,s⟩, rfl⟩

private lemma card_opposite (k : ℕ) : Nat.card (OppositeCode k) = 2 * 2 ^ (k + 2) := by
  classical
  change Nat.card (Sigma _) = _
  rw [Nat.card_sigma]
  simp only [Nat.card_prod, card_choices, Fintype.sum_bool, Bool.not_false, Bool.not_true,
    Bool.toNat_false, Bool.toNat_true, Nat.sub_zero, ← Nat.pow_add]
  rw [show (k+3)/2 + (k+3-1)/2 = k+2 by omega,
    show (k+3-1)/2 + (k+3)/2 = k+2 by omega]
  omega

theorem card_rowPairs (k : ℕ) :
    Nat.card (StripedPairs k) =
      2 * 2 ^ (k+2) + (2 ^ ((k+3)/2) + 2 ^ ((k+2)/2)) := by
  classical
  let e := Equiv.ofBijective (@pairOfCode k) ⟨pairOfCode_inj k, pairOfCode_surj k⟩
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_congr (codeEquiv k), card_rowStripe,
    card_opposite, Nat.add_comm]

end A159225

namespace A159225

/-- At side length `k + 2`, count the binary arrays with one fixed orientation. -/
def stripeChoices (k : ℕ) : ℚ :=
  2 ^ ((k + 3) / 2) + 2 ^ ((k + 2) / 2)

theorem quarterParity (f : ℕ → ℚ)
    (h : ∀ k, 4 * f k = (2 * stripeChoices k - 4) ^ 2 +
      4 * (2 : ℚ) ^ (k + 2) + 2 * stripeChoices k - 12) :
    (∀ m : ℕ, f (2 * m) = 1 - 14 * 2 ^ m + 20 * 4 ^ m) ∧
    (∀ m : ℕ, f (2 * m + 1) = 1 - 21 * 2 ^ m + 44 * 4 ^ m) := by
  have fourPow (m : ℕ) : (4 : ℚ) ^ m = ((2 : ℚ) ^ m) ^ 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
  constructor
  · intro m
    have hm := h (2 * m)
    unfold stripeChoices at hm
    rw [show (2*m+3)/2 = m+1 by omega, show (2*m+2)/2 = m+1 by omega,
      pow_add (2 : ℚ) (2*m) 2,
      pow_mul, pow_succ (2 : ℚ) m] at hm
    norm_num at hm
    rw [fourPow] at hm ⊢
    linear_combination hm / 4
  · intro m
    have hm := h (2 * m + 1)
    unfold stripeChoices at hm
    rw [show (2*m+1+3)/2 = m+2 by omega, show (2*m+1+2)/2 = m+1 by omega,
      show 2*m+1+2 = 2*m+3 by omega, pow_add (2 : ℚ) (2*m) 3,
      pow_mul, pow_add (2 : ℚ) m 2, pow_succ (2 : ℚ) m] at hm
    norm_num at hm
    rw [fourPow] at hm ⊢
    linear_combination hm / 4

end A159225

open PowerSeries

namespace A159225

noncomputable def paritySeries (c a b : ℚ) : PowerSeries ℚ :=
  mk fun n => (if n % 2 = 0 then a else b) * c ^ (n / 2)

lemma paritySeries_mul (c a b : ℚ) :
    paritySeries c a b * (1 - C c * X ^ 2) = C a + C b * X := by
  rw [mul_sub, mul_one, ← mul_assoc]
  ext n
  cases n with
  | zero =>
    simp [paritySeries, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    cases n with
    | zero =>
      simp [paritySeries, coeff_mul_X_pow', coeff_succ_mul_X, coeff_C]
    | succ n =>
      change coeff (n + 2) _ = coeff (n + 2) _
      have hd : (n + 2) / 2 = n / 2 + 1 := by omega
      have hm : (n + 2) % 2 = n % 2 := by omega
      rw [map_sub, map_add, coeff_mul_X_pow, coeff_mul_C,
        coeff_C, if_neg (by omega), zero_add, coeff_succ_mul_X, coeff_C,
        if_neg (by omega), sub_eq_zero]
      simp only [paritySeries, coeff_mk, hm, hd, pow_succ, mul_assoc]

lemma series_of_parity (f : ℕ → ℚ)
    (he : ∀ m, f (2 * m) = 1 - 14 * 2 ^ m + 20 * 4 ^ m)
    (ho : ∀ m, f (2 * m + 1) = 1 - 21 * 2 ^ m + 44 * 4 ^ m) :
    X ^ 2 * PowerSeries.mk f *
        ((X - 1) * (2 * X + 1) * (2 * X - 1) * (2 * X ^ 2 - 1)) =
      X ^ 2 * (-7 - 12 * X ^ 4 + 20 * X ^ 3 + 13 * X ^ 2 - 17 * X) := by
  let J : PowerSeries ℚ := mk fun _ => 1
  have hj : J * (1 - X) = 1 := by
    rw [mul_sub, mul_one]
    ext n
    cases n with
    | zero => simp [J, coeff_zero_eq_constantCoeff_apply]
    | succ n => simp [J, coeff_succ_mul_X, coeff_one]
  have split : mk f = J - paritySeries 2 14 21 + paritySeries 4 20 44 := by
    ext n
    let m := n / 2
    rcases (show n = 2 * m ∨ n = 2 * m + 1 by dsimp [m]; omega) with h | h
    · rw [h, coeff_mk, he]
      simp [J, paritySeries, Nat.mul_comm 2 m]
    · rw [h, coeff_mk, ho]
      have hd : (m * 2 + 1) / 2 = m := by omega
      simp [J, paritySeries, Nat.mul_comm 2 m, hd]
  have hc (k : ℕ) [k.AtLeastTwo] :
      C (OfNat.ofNat k : ℚ) = (OfNat.ofNat k : PowerSeries ℚ) := by
    simpa only [Nat.cast_ofNat] using map_natCast (C (R := ℚ)) (OfNat.ofNat k)
  have h2 : paritySeries 2 14 21 * (1 - 2 * X ^ 2) = 14 + 21 * X := by
    simpa only [hc 2, hc 14, hc 21] using paritySeries_mul 2 14 21
  have h4 : paritySeries 4 20 44 * (1 - 4 * X ^ 2) = 20 + 44 * X := by
    simpa only [hc 4, hc 20, hc 44] using paritySeries_mul 4 20 44
  rw [split]
  linear_combination
    -X ^ 2 * (1 - 4 * X ^ 2) * (1 - 2 * X ^ 2) * hj +
    X ^ 2 * (1 - X) * (1 - 4 * X ^ 2) * h2 -
    X ^ 2 * (1 - X) * (1 - 2 * X ^ 2) * h4

end A159225

namespace A159225

open OMA.S_oeis_a159225

theorem quarter_from_counts (k : ℕ) :
    4 * quarterCount k = (2 * stripeChoices k - 4) ^ 2 +
      4 * (2 : ℚ) ^ (k + 2) + 2 * stripeChoices k - 12 := by
  have hs := card_single_count k
  change Nat.card (Layer k) + 4 = 2 * Nat.card (StripedBoards k) at hs
  rw [card_rowStripe] at hs
  have hp := card_separate_count k
  change Nat.card (SeparateLayers k) + 12 = 2 * Nat.card (StripedPairs k) at hp
  rw [card_rowPairs] at hp
  have hs' : (Nat.card (Layer k) : ℚ) + 4 = 2 * stripeChoices k := by
    unfold stripeChoices
    exact_mod_cast hs
  have hp' : (Nat.card (SeparateLayers k) : ℚ) + 12 =
      2 * (2 * (2 : ℚ) ^ (k + 2) + stripeChoices k) := by
    unfold stripeChoices
    exact_mod_cast hp
  have hs'' : (Nat.card (Layer k) : ℚ) = 2 * stripeChoices k - 4 := by linarith
  unfold quarterCount
  rw [card_layer_split familyUniform, Nat.cast_add, Nat.cast_pow, hs'']
  linear_combination hp'

end A159225

theorem OMA.solution : type_of% @OMA.S_oeis_a159225.main := by
  obtain ⟨he, ho⟩ := A159225.quarterParity _ A159225.quarter_from_counts
  exact A159225.series_of_parity _ he ho
