import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2
import Mathlib

/-! Split the weight-four step by the first-column bracelet.
The step covers the eight weight-four bracelets 170, 204, 210, 212, 216, 228, 232
and 240 at once. Each bracelet needs its own resolution refutation, and the eight
certificates together do not fit in one proof file under the 512 KiB cap.
Each hypothesis below is the same statement restricted to two of the bracelets,
paired so that every proof file fits: 170 and 228, 204 and 210, 212 and 240,
216 and 232. The statement text is copied from the parent step unchanged
apart from the list of allowed first columns. -/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R1

def H1 : Prop :=
  let maskG : Nat := 0xcb94e332f53ae143a3b6933356490b
  let bit := fun (m i j : Nat) => m.testBit (j * (j-1) / 2 + i)
  let edge := fun m i j => if i < j then bit m i j else bit m j i
  let aut := fun (n m : Nat) (p : Fin n → Fin n) =>
    Function.Injective p ∧ ∀ i j, i ≠ j → edge m (p i).val (p j).val = edge m i.val j.val
  let rec lex (f : Nat → Nat → Bool) : List (Nat × Nat) → Nat
    | [] => 0
    | (i,j) :: t => (if f i j then 2 ^ t.length else 0) + lex f t
  let score := fun (r : Fin 8 → Fin 16 → Bool) => lex
    (fun i j => if h : i < 8 ∧ j < 16 then r ⟨i,h.1⟩ ⟨j,h.2⟩ else false)
    ((List.range 16).flatMap fun j => (List.range 8).map fun i => (i,j))
  ∀ r : Fin 8 → Fin 16 → Bool,
    (∀ p q, aut 8 59186376 p → aut 16 maskG q →
      score (fun i j => r (p i) (q j)) ≤ score r) →
    lex (fun i _ => r (Fin.ofNat 8 i) 0) ((List.range 8).map fun i => (i,0)) ∈ [170,228] →
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → bit 59186376 i.val j.val = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j → bit maskG i.val j.val = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, r i j = c

def H2 : Prop :=
  let maskG : Nat := 0xcb94e332f53ae143a3b6933356490b
  let bit := fun (m i j : Nat) => m.testBit (j * (j-1) / 2 + i)
  let edge := fun m i j => if i < j then bit m i j else bit m j i
  let aut := fun (n m : Nat) (p : Fin n → Fin n) =>
    Function.Injective p ∧ ∀ i j, i ≠ j → edge m (p i).val (p j).val = edge m i.val j.val
  let rec lex (f : Nat → Nat → Bool) : List (Nat × Nat) → Nat
    | [] => 0
    | (i,j) :: t => (if f i j then 2 ^ t.length else 0) + lex f t
  let score := fun (r : Fin 8 → Fin 16 → Bool) => lex
    (fun i j => if h : i < 8 ∧ j < 16 then r ⟨i,h.1⟩ ⟨j,h.2⟩ else false)
    ((List.range 16).flatMap fun j => (List.range 8).map fun i => (i,j))
  ∀ r : Fin 8 → Fin 16 → Bool,
    (∀ p q, aut 8 59186376 p → aut 16 maskG q →
      score (fun i j => r (p i) (q j)) ≤ score r) →
    lex (fun i _ => r (Fin.ofNat 8 i) 0) ((List.range 8).map fun i => (i,0)) ∈ [204,210] →
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → bit 59186376 i.val j.val = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j → bit maskG i.val j.val = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, r i j = c

def H3 : Prop :=
  let maskG : Nat := 0xcb94e332f53ae143a3b6933356490b
  let bit := fun (m i j : Nat) => m.testBit (j * (j-1) / 2 + i)
  let edge := fun m i j => if i < j then bit m i j else bit m j i
  let aut := fun (n m : Nat) (p : Fin n → Fin n) =>
    Function.Injective p ∧ ∀ i j, i ≠ j → edge m (p i).val (p j).val = edge m i.val j.val
  let rec lex (f : Nat → Nat → Bool) : List (Nat × Nat) → Nat
    | [] => 0
    | (i,j) :: t => (if f i j then 2 ^ t.length else 0) + lex f t
  let score := fun (r : Fin 8 → Fin 16 → Bool) => lex
    (fun i j => if h : i < 8 ∧ j < 16 then r ⟨i,h.1⟩ ⟨j,h.2⟩ else false)
    ((List.range 16).flatMap fun j => (List.range 8).map fun i => (i,j))
  ∀ r : Fin 8 → Fin 16 → Bool,
    (∀ p q, aut 8 59186376 p → aut 16 maskG q →
      score (fun i j => r (p i) (q j)) ≤ score r) →
    lex (fun i _ => r (Fin.ofNat 8 i) 0) ((List.range 8).map fun i => (i,0)) ∈ [212,240] →
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → bit 59186376 i.val j.val = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j → bit maskG i.val j.val = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, r i j = c

def H4 : Prop :=
  let maskG : Nat := 0xcb94e332f53ae143a3b6933356490b
  let bit := fun (m i j : Nat) => m.testBit (j * (j-1) / 2 + i)
  let edge := fun m i j => if i < j then bit m i j else bit m j i
  let aut := fun (n m : Nat) (p : Fin n → Fin n) =>
    Function.Injective p ∧ ∀ i j, i ≠ j → edge m (p i).val (p j).val = edge m i.val j.val
  let rec lex (f : Nat → Nat → Bool) : List (Nat × Nat) → Nat
    | [] => 0
    | (i,j) :: t => (if f i j then 2 ^ t.length else 0) + lex f t
  let score := fun (r : Fin 8 → Fin 16 → Bool) => lex
    (fun i j => if h : i < 8 ∧ j < 16 then r ⟨i,h.1⟩ ⟨j,h.2⟩ else false)
    ((List.range 16).flatMap fun j => (List.range 8).map fun i => (i,j))
  ∀ r : Fin 8 → Fin 16 → Bool,
    (∀ p q, aut 8 59186376 p → aut 16 maskG q →
      score (fun i j => r (p i) (q j)) ≤ score r) →
    lex (fun i _ => r (Fin.ofNat 8 i) 0) ((List.range 8).map fun i => (i,0)) ∈ [216,232] →
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → bit 59186376 i.val j.val = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j → bit maskG i.val j.val = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, r i j = c

theorem lex_eq1 (f : Nat → Nat → Bool) (L : List (Nat × Nat)) :
    H1.lex f L = OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex f L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨u,v⟩
    simp only [H1.lex, OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex, ih]

theorem lex_eq2 (f : Nat → Nat → Bool) (L : List (Nat × Nat)) :
    H2.lex f L = OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex f L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨u,v⟩
    simp only [H2.lex, OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex, ih]

theorem lex_eq3 (f : Nat → Nat → Bool) (L : List (Nat × Nat)) :
    H3.lex f L = OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex f L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨u,v⟩
    simp only [H3.lex, OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex, ih]

theorem lex_eq4 (f : Nat → Nat → Bool) (L : List (Nat × Nat)) :
    H4.lex f L = OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex f L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨u,v⟩
    simp only [H4.lex, OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex, ih]

set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2 := by
  intro h1 h2 h3 h4
  show ∀ r : Fin 8 → Fin 16 → Bool, _
  intro r hm hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h
  · apply h1 r
    · intro p q hp hq
      have hpq := hm p q hp hq
      change OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ ≤ OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ at hpq
      change H1.lex _ _ ≤ H1.lex _ _
      simp only [lex_eq1]
      exact hpq
    · rw [lex_eq1, h]
      simp
  · apply h2 r
    · intro p q hp hq
      have hpq := hm p q hp hq
      change OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ ≤ OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ at hpq
      change H2.lex _ _ ≤ H2.lex _ _
      simp only [lex_eq2]
      exact hpq
    · rw [lex_eq2, h]
      simp
  · apply h2 r
    · intro p q hp hq
      have hpq := hm p q hp hq
      change OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ ≤ OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ at hpq
      change H2.lex _ _ ≤ H2.lex _ _
      simp only [lex_eq2]
      exact hpq
    · rw [lex_eq2, h]
      simp
  · apply h3 r
    · intro p q hp hq
      have hpq := hm p q hp hq
      change OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ ≤ OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ at hpq
      change H3.lex _ _ ≤ H3.lex _ _
      simp only [lex_eq3]
      exact hpq
    · rw [lex_eq3, h]
      simp
  · apply h4 r
    · intro p q hp hq
      have hpq := hm p q hp hq
      change OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ ≤ OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ at hpq
      change H4.lex _ _ ≤ H4.lex _ _
      simp only [lex_eq4]
      exact hpq
    · rw [lex_eq4, h]
      simp
  · apply h1 r
    · intro p q hp hq
      have hpq := hm p q hp hq
      change OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ ≤ OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ at hpq
      change H1.lex _ _ ≤ H1.lex _ _
      simp only [lex_eq1]
      exact hpq
    · rw [lex_eq1, h]
      simp
  · apply h4 r
    · intro p q hp hq
      have hpq := hm p q hp hq
      change OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ ≤ OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ at hpq
      change H4.lex _ _ ≤ H4.lex _ _
      simp only [lex_eq4]
      exact hpq
    · rw [lex_eq4, h]
      simp
  · apply h3 r
    · intro p q hp hq
      have hpq := hm p q hp hq
      change OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ ≤ OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex _ _ at hpq
      change H3.lex _ _ ≤ H3.lex _ _
      simp only [lex_eq3]
      exact hpq
    · rw [lex_eq3, h]
      simp

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R1
