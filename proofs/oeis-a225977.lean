import OMAStatements.S_oeis_a225977
import Mathlib

/-!
Proof for A225977. Read A row by row from the top. A state records the previous row of the sum
M = A + B (entries 0..2), one flag per pair of adjacent columns that are still equal, and the number
of ones of B used so far; Acc m q X says that some B continues the state q along the rows X. For a
set S of states, W m S counts the arrays accepted by some state of S, and W (m + 1) S is a sum of
W m over the image sets. The reachable sets are listed with their transition table; the kernel
checks the coded one-step images, the tables of W at the first levels and the recurrence at its
first level, and the recurrence then holds at every level for every reachable set. The overall
shape follows the subset-construction proofs of the A227xxx indicator arrays in this fleet and the
merged proofs of the n X 2 members (A225894, A225976) by @Volkopat.
-/


theorem lexLt_ofFn {α : Type*} [LinearOrder α] : ∀ {n : ℕ} (f g : Fin n → α),
    List.ofFn f < List.ofFn g ↔ ∃ i : Fin n, (∀ j : Fin n, j < i → f j = g j) ∧ f i < g i
  | 0, f, g => by simp
  | n + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, List.cons_lt_cons_iff, lexLt_ofFn]
    constructor
    · rintro (h | ⟨h1, i, hi, h2⟩)
      · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩
      · refine ⟨i.succ, fun j hj => ?_, h2⟩
        cases j using Fin.cases with
        | zero => exact h1
        | succ j => exact hi j (Fin.succ_lt_succ_iff.mp hj)
    · rintro ⟨i, hi, h2⟩
      cases i using Fin.cases with
      | zero => exact Or.inl h2
      | succ i =>
        exact Or.inr ⟨hi 0 (Fin.succ_pos i), i, fun j hj => hi j.succ (Fin.succ_lt_succ_iff.mpr hj), h2⟩

theorem toLex_le_iff_ofFn {α : Type*} [LinearOrder α] {n : ℕ} (f g : Fin n → α) :
    toLex f ≤ toLex g ↔ List.ofFn f ≤ List.ofFn g := by
  have hlt : toLex f < toLex g ↔ ∃ i : Fin n, (∀ j : Fin n, j < i → f j = g j) ∧ f i < g i :=
    Iff.rfl
  rw [le_iff_eq_or_lt, le_iff_eq_or_lt, lexLt_ofFn, List.ofFn_inj]
  exact or_congr (toLex.injective.eq_iff) hlt

theorem toLex_le_iff_exists {α : Type*} [LinearOrder α] {n : ℕ} (f g : Fin n → α) :
    toLex f ≤ toLex g ↔ f = g ∨ ∃ i : Fin n, (∀ j : Fin n, j < i → f j = g j) ∧ f i < g i := by
  rw [toLex_le_iff_ofFn, le_iff_eq_or_lt, lexLt_ofFn, List.ofFn_inj]

theorem toLex3_le {α : Type*} [LinearOrder α] (r s : Fin 3 → α) :
    toLex r ≤ toLex s ↔ r 0 < s 0 ∨ (r 0 = s 0 ∧ (r 1 < s 1 ∨ (r 1 = s 1 ∧ r 2 ≤ s 2))) := by
  rw [toLex_le_iff_exists]
  constructor
  · rintro (rfl | ⟨i, hi, hlt⟩)
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
    · fin_cases i
      · exact Or.inl hlt
      · exact Or.inr ⟨hi 0 (by decide), Or.inl hlt⟩
      · exact Or.inr ⟨hi 0 (by decide), Or.inr ⟨hi 1 (by decide), hlt.le⟩⟩
  · rintro (h | ⟨h0, h | ⟨h1, h2⟩⟩)
    · exact Or.inr ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩
    · refine Or.inr ⟨1, fun j hj => ?_, h⟩
      fin_cases j
      · exact h0
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    · rcases lt_or_eq_of_le h2 with h2 | h2
      · refine Or.inr ⟨2, fun j hj => ?_, h2⟩
        fin_cases j
        · exact h0
        · exact h1
        · exact absurd hj (by decide)
      · left; funext j; fin_cases j
        · exact h0
        · exact h1
        · exact h2

theorem monotone_fin_iff {β : Type*} [Preorder β] {n : ℕ} (f : Fin n → β) :
    Monotone f ↔ ∀ i j : Fin n, j.val = i.val + 1 → f i ≤ f j := by
  constructor
  · intro h i j hij; exact h (by rw [Fin.le_iff_val_le_val]; omega)
  · intro h
    cases n with
    | zero => intro a; exact a.elim0
    | succ k =>
      rw [Fin.monotone_iff_le_succ]
      intro i
      exact h _ _ (by simp)

theorem monotone_fin3 {β : Type*} [Preorder β] (f : Fin 3 → β) :
    Monotone f ↔ f 0 ≤ f 1 ∧ f 1 ≤ f 2 := by
  rw [monotone_fin_iff]
  constructor
  · intro h; exact ⟨h 0 1 rfl, h 1 2 rfl⟩
  · rintro ⟨h01, h12⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> assumption

namespace OMA.P_oeis_a225977

namespace Q3

/-- Lexicographic order on rows of length 3. -/
def lexRow3 (a0 a1 a2 b0 b1 b2 : ℕ) : Prop :=
  a0 < b0 ∨ (a0 = b0 ∧ (a1 < b1 ∨ (a1 = b1 ∧ a2 ≤ b2)))

/-- Lexicographic order on columns of length n, read from the top row down. -/
def lexCol (n : ℕ) (f g : Fin n → ℕ) : Prop :=
  f = g ∨ ∃ r : Fin n, (∀ j : Fin n, j.1 < r.1 → f j = g j) ∧ f r < g r

/-- The rows and the columns of the n X 3 array M are in lexicographically nondecreasing order. -/
def isLexValid (n : ℕ) (M : Fin n → Fin 3 → ℕ) : Prop :=
  (∀ r : Fin (n - 1), lexRow3 (M ⟨r.1, by omega⟩ 0) (M ⟨r.1, by omega⟩ 1) (M ⟨r.1, by omega⟩ 2)
      (M ⟨r.1 + 1, by omega⟩ 0) (M ⟨r.1 + 1, by omega⟩ 1) (M ⟨r.1 + 1, by omega⟩ 2)) ∧
    lexCol n (fun r => M r 0) (fun r => M r 1) ∧ lexCol n (fun r => M r 1) (fun r => M r 2)

/-- A is valid: its sum with some binary array B containing at most 2 ones is lexicographically
sorted by rows and by columns. -/
def isValid (n : ℕ) (A : Fin n → Fin 3 → Fin 2) : Prop :=
  ∃ B : Fin n → Fin 3 → Fin 2,
    (∑ r : Fin n, ∑ c : Fin 3, (B r c).1) ≤ 2 ∧
    isLexValid n (fun r c => (A r c).1 + (B r c).1)

instance (n : ℕ) (A : Fin n → Fin 3 → Fin 2) : Decidable (isValid n A) := by
  unfold isValid isLexValid lexRow3 lexCol
  infer_instance

/-- A225977(n), with a 0 = 0. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else Fintype.card {A : Fin n → Fin 3 → Fin 2 // isValid n A}


end Q3


open Q3 PowerSeries Finset

abbrev Row := Fin 3 → Fin 2
abbrev St := (Fin 3 → Fin 3) × (Fin 2 → Bool) × Fin 3

/-- The previous row of M recorded in the state q. -/
def zz (q : St) : Fin 3 → ℕ := fun c => (q.1 c).val

def lexle3 (z z' : Fin 3 → ℕ) : Prop := lexRow3 (z 0) (z 1) (z 2) (z' 0) (z' 1) (z' 2)

/-- The rows of Z follow z and each other in lexicographic order. -/
def Chain (m : ℕ) (z : Fin 3 → ℕ) (Z : Fin m → Fin 3 → ℕ) : Prop :=
  (∀ h : 0 < m, lexle3 z (Z ⟨0, h⟩)) ∧
    ∀ r : Fin (m - 1), lexRow3 (Z ⟨r.1, by omega⟩ 0) (Z ⟨r.1, by omega⟩ 1) (Z ⟨r.1, by omega⟩ 2)
      (Z ⟨r.1 + 1, by omega⟩ 0) (Z ⟨r.1 + 1, by omega⟩ 1) (Z ⟨r.1 + 1, by omega⟩ 2)

/-- The flagged adjacent column pairs of Z are in lexicographic order. -/
def ColOK (m : ℕ) (g : Fin 2 → Bool) (Z : Fin m → Fin 3 → ℕ) : Prop :=
  ∀ j : Fin 2, g j = true → lexCol m (fun r => Z r j.castSucc) (fun r => Z r j.succ)

def ones {m : ℕ} (Y : Fin m → Row) : ℕ := ∑ r : Fin m, ∑ c : Fin 3, (Y r c).1

def sumA {m : ℕ} (X Y : Fin m → Row) : Fin m → Fin 3 → ℕ := fun r c => (X r c).1 + (Y r c).1

/-- Some B continues the state q along the rows X. -/
def Acc (m : ℕ) (q : St) (X : Fin m → Row) : Prop :=
  ∃ Y : Fin m → Row, q.2.2.val + ones Y ≤ 2 ∧ Chain m (zz q) (sumA X Y) ∧ ColOK m q.2.1 (sumA X Y)

def sY (y : Row) : ℕ := (y 0).1 + (y 1).1 + (y 2).1

def okS (q : St) (x y : Row) : Prop :=
  q.2.2.val + sY y ≤ 2 ∧ lexle3 (zz q) (fun c => (x c).1 + (y c).1) ∧
    ∀ j : Fin 2, q.2.1 j = true → (x j.castSucc).1 + (y j.castSucc).1 ≤ (x j.succ).1 + (y j.succ).1

instance (q : St) (x y : Row) : Decidable (okS q x y) := by
  unfold okS lexle3 lexRow3; infer_instance

def zS (x y : Row) : Fin 3 → Fin 3 := fun c =>
  ⟨(x c).1 + (y c).1, by have := (x c).isLt; have := (y c).isLt; omega⟩

def gS (g : Fin 2 → Bool) (x y : Row) : Fin 2 → Bool := fun j =>
  g j && decide ((x j.castSucc).1 + (y j.castSucc).1 = (x j.succ).1 + (y j.succ).1)

def stepS (q : St) (x y : Row) : St :=
  (zS x y, gS q.2.1 x y, ⟨(q.2.2.val + sY y) % 3, Nat.mod_lt _ (by norm_num)⟩)

/-- One step of the automaton, reading the row x of A. -/
def Trans (q : St) (x : Row) (q' : St) : Prop := ∃ y : Row, okS q x y ∧ q' = stepS q x y

theorem sum3 (y : Row) : ∑ c : Fin 3, (y c).1 = sY y := by
  rw [Fin.sum_univ_three]; rfl

theorem ones_cons {m : ℕ} (y : Row) (Y : Fin m → Row) : ones (Fin.cons y Y : Fin (m + 1) → Row) = sY y + ones Y := by
  unfold ones
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [sum3]

theorem lexCol_zero (f g : Fin 0 → ℕ) : lexCol 0 f g := Or.inl (funext fun i => i.elim0)

theorem lexCol_succ (m : ℕ) (f g : Fin (m + 1) → ℕ) :
    lexCol (m + 1) f g ↔ f 0 < g 0 ∨ (f 0 = g 0 ∧ lexCol m (fun i => f i.succ) (fun i => g i.succ)) := by
  unfold lexCol
  constructor
  · rintro (h | ⟨r, hr, hlt⟩)
    · subst h; exact Or.inr ⟨rfl, Or.inl rfl⟩
    · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩
      · exact Or.inl hlt
      · refine Or.inr ⟨hr 0 (by simp), Or.inr ⟨s, fun j hj => hr j.succ (by simpa using hj), hlt⟩⟩
  · rintro (h | ⟨h0, h | ⟨s, hs, hlt⟩⟩)
    · exact Or.inr ⟨0, fun j hj => absurd hj (by simp), h⟩
    · left; funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨s, rfl⟩
      · exact h0
      · exact congrFun h s
    · refine Or.inr ⟨s.succ, fun j hj => ?_, hlt⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact h0
      · exact hs j' (by simpa using hj)

theorem chain_zero (z : Fin 3 → ℕ) (Z : Fin 0 → Fin 3 → ℕ) : Chain 0 z Z :=
  ⟨fun h => absurd h (lt_irrefl 0), fun r => r.elim0⟩

theorem chain_succ (m : ℕ) (z : Fin 3 → ℕ) (Z : Fin (m + 1) → Fin 3 → ℕ) :
    Chain (m + 1) z Z ↔ lexle3 z (Z 0) ∧ Chain m (Z 0) (fun i => Z i.succ) := by
  unfold Chain
  constructor
  · rintro ⟨h0, hr⟩
    refine ⟨h0 (Nat.succ_pos m), fun h => hr ⟨0, by omega⟩, fun r => hr ⟨r.1 + 1, by omega⟩⟩
  · rintro ⟨h0, h1, hr⟩
    refine ⟨fun _ => h0, fun r => ?_⟩
    rcases r with ⟨r, hr'⟩
    rcases r with _ | r
    · exact h1 (by omega)
    · exact hr ⟨r, by omega⟩

theorem acc_zero (q : St) (X : Fin 0 → Row) : Acc 0 q X :=
  ⟨fun i => i.elim0, by
    have := q.2.2.isLt
    simp only [ones, Finset.univ_eq_empty, Finset.sum_empty]
    omega, chain_zero _ _, fun _ _ => lexCol_zero _ _⟩

theorem acc_succ (m : ℕ) (q : St) (x : Row) (X : Fin m → Row) :
    Acc (m + 1) q (Fin.cons x X) ↔ ∃ q', Trans q x q' ∧ Acc m q' X := by
  constructor
  · rintro ⟨Y, hb, hch, hcol⟩
    rw [← Fin.cons_self_tail Y, ones_cons] at hb
    rw [chain_succ] at hch
    have hsum : sumA (Fin.cons x X : Fin (m + 1) → Row) Y = Fin.cons (fun c => (x c).1 + (Y 0 c).1) (sumA X (Fin.tail Y)) := by
      funext r c
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩ <;> rfl
    have hu : q.2.2.val + sY (Y 0) < 3 := by omega
    refine ⟨stepS q x (Y 0), ⟨Y 0, ⟨by omega, ?_, ?_⟩, rfl⟩, Fin.tail Y, ?_, ?_, ?_⟩
    · exact hch.1
    · intro j hj
      have h := (lexCol_succ m _ _).1 (hcol j hj)
      rcases h with h | ⟨h, -⟩
      · exact le_of_lt h
      · exact le_of_eq h
    · show (q.2.2.val + sY (Y 0)) % 3 + ones (Fin.tail Y) ≤ 2
      rw [Nat.mod_eq_of_lt hu]; omega
    · exact hch.2
    · intro j hj
      simp only [stepS, gS, Bool.and_eq_true, decide_eq_true_eq] at hj
      have h := (lexCol_succ m _ _).1 (hcol j hj.1)
      rcases h with h | ⟨-, h⟩
      · exact absurd hj.2 (ne_of_lt h)
      · exact h
  · rintro ⟨q', ⟨y, ⟨hb1, hlex, hle⟩, rfl⟩, Y', hb, hch, hcol⟩
    have hu : q.2.2.val + sY y < 3 := by omega
    have hb' : (q.2.2.val + sY y) % 3 + ones Y' ≤ 2 := hb
    rw [Nat.mod_eq_of_lt hu] at hb'
    refine ⟨Fin.cons y Y', ?_, ?_, ?_⟩
    · rw [ones_cons]; omega
    · rw [chain_succ]
      exact ⟨hlex, hch⟩
    · intro j hj
      rw [lexCol_succ]
      have h1 := hle j hj
      rcases lt_or_eq_of_le h1 with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, hcol j ?_⟩
        simp only [stepS, gS, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hj, h⟩

/-- The start state: a zero row above the array, every column pair flagged, no ones used. -/
def q0 : St := (fun _ => 0, fun _ => true, 0)

theorem lexle3_zero (z : Fin 3 → ℕ) : lexle3 (fun _ => 0) z := by
  show lexRow3 0 0 0 (z 0) (z 1) (z 2)
  unfold lexRow3; omega

theorem isValid_iff (n : ℕ) (A : Fin n → Row) : isValid n A ↔ Acc n q0 A := by
  unfold isValid Acc
  refine exists_congr fun B => ?_
  have e : ∀ M : Fin n → Fin 3 → ℕ, isLexValid n M ↔ Chain n (zz q0) M ∧ ColOK n q0.2.1 M := by
    intro M
    unfold isLexValid Chain ColOK
    constructor
    · rintro ⟨hr, h01, h12⟩
      refine ⟨⟨fun _ => lexle3_zero _, hr⟩, fun j _ => ?_⟩
      fin_cases j
      · exact h01
      · exact h12
    · rintro ⟨⟨-, hr⟩, hc⟩
      exact ⟨hr, hc 0 rfl, hc 1 rfl⟩
  rw [e]
  show _ ↔ 0 + ones B ≤ 2 ∧ _
  rw [Nat.zero_add]
  rfl

open Classical in
/-- The number of arrays accepted by some state of S. -/
noncomputable def W (m : ℕ) (S : St → Prop) : ℕ :=
  (univ.filter fun X : Fin m → Row => ∃ q, S q ∧ Acc m q X).card

theorem W_succ (m : ℕ) (S : St → Prop) :
    W (m + 1) S = ∑ b : Row, W m (fun q' => ∃ q, S q ∧ Trans q b q') := by
  unfold W
  rw [Finset.card_filter, ← (Fin.consEquiv fun _ => Row).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  have e : (∃ q, S q ∧ Acc (m + 1) q (Fin.cons b B)) ↔
      ∃ q', (∃ q, S q ∧ Trans q b q') ∧ Acc m q' B := by
    simp only [acc_succ]
    constructor
    · rintro ⟨q, hq, q', ht, ha⟩; exact ⟨q', ⟨q, hq, ht⟩, ha⟩
    · rintro ⟨q', ⟨q, hq, ht⟩, ha⟩; exact ⟨q, hq, q', ht, ha⟩
  simp only [Fin.consEquiv_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (e.1 h1) h2
  · exact absurd (e.2 h2) h1
  · rfl

open Classical in
theorem W_zero (S : St → Prop) : W 0 S = if ∃ q, S q then 1 else 0 := by
  unfold W
  rw [Finset.card_filter, Fintype.sum_unique]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (let ⟨q, hq, _⟩ := h1; ⟨q, hq⟩) h2
  · exact absurd (let ⟨q, hq⟩ := h2; ⟨q, hq, acc_zero q _⟩) h1
  · rfl

theorem a_W (n : ℕ) (hn : 1 ≤ n) : a n = W n (fun q => q = q0) := by
  classical
  unfold a W
  rw [if_neg (by omega), Fintype.card_subtype]
  congr 1
  ext X
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, exists_eq_left]
  exact isValid_iff n X

/-- The code of a state. -/
def enc (q : St) : ℕ := (q.1 0).val + 3 * (q.1 1).val + 9 * (q.1 2).val + 27 * (q.2.1 0).toNat +
  54 * (q.2.1 1).toNat + 108 * q.2.2.val

/-- The state of a code. -/
def dec (t : ℕ) : St :=
  (fun c => ⟨t / 3 ^ c.val % 3, Nat.mod_lt _ (by norm_num)⟩, fun j => decide (t / (27 * 2 ^ j.val) % 2 = 1),
    ⟨t / 108 % 3, Nat.mod_lt _ (by norm_num)⟩)

/-- The code of a row. -/
def encX (x : Row) : ℕ := (x 0).val + 2 * (x 1).val + 4 * (x 2).val

/-- The row of a code. -/
def decX (c : ℕ) : Row := fun j => ⟨c / 2 ^ j.val % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The coded step condition. -/
def okC (t c yc : ℕ) : Bool :=
  let z0 := t % 3; let z1 := t / 3 % 3; let z2 := t / 9 % 3
  let g0 := t / 27 % 2; let g1 := t / 54 % 2; let u := t / 108
  let w0 := c % 2 + yc % 2; let w1 := c / 2 % 2 + yc / 2 % 2; let w2 := c / 4 % 2 + yc / 4 % 2
  decide (u + (yc % 2 + yc / 2 % 2 + yc / 4 % 2) ≤ 2) &&
    (decide (z0 < w0) || (decide (z0 = w0) && (decide (z1 < w1) || (decide (z1 = w1) && decide (z2 ≤ w2))))) &&
    (decide (g0 = 0) || decide (w0 ≤ w1)) && (decide (g1 = 0) || decide (w1 ≤ w2))

/-- The coded next state. -/
def stepC (t c yc : ℕ) : ℕ :=
  let g0 := t / 27 % 2; let g1 := t / 54 % 2; let u := t / 108
  let w0 := c % 2 + yc % 2; let w1 := c / 2 % 2 + yc / 2 % 2; let w2 := c / 4 % 2 + yc / 4 % 2
  w0 + 3 * w1 + 9 * w2 + 27 * (if g0 = 1 ∧ w0 = w1 then 1 else 0) + 54 * (if g1 = 1 ∧ w1 = w2 then 1 else 0) +
    108 * ((u + (yc % 2 + yc / 2 % 2 + yc / 4 % 2)) % 3)

theorem st_eta (q : St) : q = (![q.1 0, q.1 1, q.1 2], ![q.2.1 0, q.2.1 1], q.2.2) := by
  obtain ⟨r, g, u⟩ := q
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> funext j <;> fin_cases j <;> rfl

theorem row_eta (x : Row) : x = ![x 0, x 1, x 2] := by
  funext j; fin_cases j <;> rfl

theorem forall_st {P : St → Prop}
    (h : ∀ a0 a1 a2 : Fin 3, ∀ g0 g1 : Bool, ∀ u : Fin 3, P (![a0, a1, a2], ![g0, g1], u)) :
    ∀ q, P q := fun q => by rw [st_eta q]; exact h _ _ _ _ _ _

theorem dec_enc : ∀ q, dec (enc q) = q := forall_st (by decide +kernel)

theorem enc_inj {q q' : St} (h : enc q = enc q') : q = q' := by
  rw [← dec_enc q, ← dec_enc q', h]

theorem enc_dec : ∀ t, t < 324 → enc (dec t) = t := by decide +kernel

theorem encX_decX : ∀ c, c < 8 → encX (decX c) = c := by decide +kernel

theorem encX_lt (x : Row) : encX x < 8 := by
  have h : ∀ x0 x1 x2 : Fin 2, encX ![x0, x1, x2] < 8 := by decide
  rw [row_eta x]; exact h _ _ _

theorem code_ok' : ∀ a0 a1 a2 : Fin 3, ∀ g0 g1 : Bool, ∀ u : Fin 3, ∀ x0 x1 x2 y0 y1 y2 : Fin 2,
    (okS (![a0, a1, a2], ![g0, g1], u) ![x0, x1, x2] ![y0, y1, y2] ↔
      okC (enc (![a0, a1, a2], ![g0, g1], u)) (encX ![x0, x1, x2]) (encX ![y0, y1, y2]) = true) ∧
    enc (stepS (![a0, a1, a2], ![g0, g1], u) ![x0, x1, x2] ![y0, y1, y2]) =
      stepC (enc (![a0, a1, a2], ![g0, g1], u)) (encX ![x0, x1, x2]) (encX ![y0, y1, y2]) := by
  decide +kernel

theorem code_ok (q : St) (x y : Row) :
    (okS q x y ↔ okC (enc q) (encX x) (encX y) = true) ∧ enc (stepS q x y) = stepC (enc q) (encX x) (encX y) := by
  rw [st_eta q, row_eta x, row_eta y]; exact code_ok' _ _ _ _ _ _ _ _ _ _ _ _

/-- The one-step image mask of the state code t under the row code c. -/
def imgC (t c : ℕ) : ℕ :=
  (List.range 8).foldr (fun yc acc => if okC t c yc = true then 2 ^ stepC t c yc ||| acc else acc) 0

theorem testBit_imgC_aux (l : List ℕ) (t c u : ℕ) :
    (l.foldr (fun yc acc => if okC t c yc = true then 2 ^ stepC t c yc ||| acc else acc) 0).testBit u = true ↔
      ∃ yc ∈ l, okC t c yc = true ∧ stepC t c yc = u := by
  induction l with
  | nil => simp
  | cons yc l ih =>
    simp only [List.foldr_cons, List.mem_cons]
    split_ifs with h
    · rw [Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow]
      constructor
      · rintro (h1 | ⟨y', hy', h2⟩)
        · exact ⟨yc, Or.inl rfl, h, of_decide_eq_true h1⟩
        · exact ⟨y', Or.inr hy', h2⟩
      · rintro ⟨y', (rfl | hy'), h2, h3⟩
        · exact Or.inl (decide_eq_true h3)
        · exact Or.inr ⟨y', hy', h2, h3⟩
    · rw [ih]
      constructor
      · rintro ⟨y', hy', h2⟩; exact ⟨y', Or.inr hy', h2⟩
      · rintro ⟨y', (rfl | hy'), h2, h3⟩
        · exact absurd h2 h
        · exact ⟨y', hy', h2, h3⟩

/-- The image mask of a list of state codes under the row code c. -/
def dmL (l : List ℕ) (c : ℕ) : ℕ := l.foldr (fun t acc => imgC t c ||| acc) 0

theorem testBit_dmL (l : List ℕ) (c u : ℕ) :
    (dmL l c).testBit u = true ↔ ∃ t ∈ l, (imgC t c).testBit u = true := by
  induction l with
  | nil => simp [dmL]
  | cons t l ih =>
    simp only [dmL, List.foldr_cons, List.mem_cons] at ih ⊢
    rw [Nat.testBit_lor, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨t', ht', h⟩)
      · exact ⟨t, Or.inl rfl, h⟩
      · exact ⟨t', Or.inr ht', h⟩
    · rintro ⟨t', (rfl | ht'), h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t', ht', h⟩

/-- The mask of a list of codes. -/
def maskOf (l : List ℕ) : ℕ := l.foldr (fun t acc => 2 ^ t ||| acc) 0

theorem testBit_maskOf (l : List ℕ) (u : ℕ) : (maskOf l).testBit u = true ↔ u ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons t l ih =>
    simp only [maskOf, List.foldr_cons, List.mem_cons] at ih ⊢
    rw [Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

/-- The reachable sets of states, as lists of state codes. -/
def SLT : List (List ℕ) :=
  [[81],
   [81, 144, 282],
   [310],
   [174, 310],
   [202],
   [36, 153, 174, 237, 310],
   [202, 265],
   [66, 129, 202, 265, 294],
   [94, 157, 295],
   [81, 144, 219, 252, 282],
   [247, 271, 310],
   [111, 174, 222, 228, 247, 310],
   [139, 202, 223, 256],
   [36, 144, 153, 174, 228, 237, 261, 310],
   [202, 226, 256, 265],
   [66, 120, 129, 202, 231, 237, 256, 265, 282, 294],
   [94, 148, 157, 232, 265, 283, 295],
   [],
   [271],
   [163, 226, 272],
   [282],
   [283],
   [226, 282],
   [118, 227, 235, 283],
   [174, 237, 283],
   [175, 238, 284, 310],
   [111, 144, 219, 228, 247, 271],
   [139, 163, 217, 226, 247, 256, 272],
   [3, 111, 114, 120, 139, 222, 223, 228, 231, 247, 256, 282],
   [31, 115, 139, 148, 220, 223, 232, 251, 256, 283],
   [36, 120, 153, 226, 228, 237, 256, 261, 282],
   [118, 148, 226, 227, 235, 256, 265, 283],
   [12, 120, 123, 129, 148, 174, 231, 232, 237, 240, 256, 265, 283],
   [40, 124, 148, 157, 175, 229, 232, 238, 241, 260, 265, 284, 310],
   [163, 217, 226, 282],
   [55, 109, 118, 164, 218, 220, 226, 227, 271, 283],
   [174, 220, 222, 283],
   [112, 175, 221, 223, 229, 284, 310],
   [118, 174, 226, 235, 237, 283],
   [10, 118, 119, 127, 175, 226, 227, 229, 235, 236, 238, 284, 310],
   [66, 129, 175, 229, 231, 237, 238, 294, 310],
   [67, 121, 130, 176, 202, 230, 232, 238, 239, 265, 283, 295],
   [202, 223],
   [94, 157, 232, 265, 295],
   [217, 247, 271, 310],
   [111, 174, 219, 222, 228, 247, 310],
   [139, 202, 220, 223, 247, 256],
   [36, 144, 153, 174, 228, 237, 252, 261, 310],
   [66, 120, 129, 202, 228, 231, 237, 256, 265, 282, 294],
   [94, 148, 157, 229, 232, 256, 265, 283, 295],
   [247],
   [226],
   [256, 283, 310],
   [217, 219, 271],
   [109, 163, 217, 218, 220, 226, 272],
   [111, 220, 222, 228, 282],
   [112, 220, 221, 223, 229, 247, 283],
   [226, 228, 282],
   [118, 226, 227, 229, 235, 283],
   [120, 174, 228, 229, 231, 237, 283],
   [121, 175, 229, 230, 232, 238, 256, 284, 310],
   [139, 223, 256, 310],
   [256, 310],
   [148, 202, 232, 256, 265],
   [111, 144, 219, 228, 247, 252, 271],
   [3, 111, 114, 120, 139, 219, 222, 223, 228, 231, 247, 256, 282],
   [31, 115, 139, 148, 220, 223, 232, 247, 251, 256, 283],
   [36, 120, 144, 153, 226, 228, 237, 256, 261, 282],
   [12, 120, 123, 129, 148, 174, 228, 231, 232, 237, 240, 256, 265, 283],
   [40, 124, 148, 157, 175, 229, 232, 238, 241, 256, 260, 265, 284, 310],
   [220, 310],
   [226, 310],
   [202, 229, 256, 265],
   [55, 109, 118, 164, 217, 218, 220, 226, 227, 271, 283],
   [174, 220, 222, 228, 283],
   [112, 175, 220, 221, 223, 229, 284, 310],
   [118, 174, 226, 228, 235, 237, 283],
   [66, 120, 129, 175, 229, 231, 237, 238, 282, 294, 310],
   [67, 121, 130, 176, 202, 229, 230, 232, 238, 239, 256, 265, 283, 295],
   [202, 223, 256],
   [202, 256, 265],
   [220, 283],
   [118, 226, 227, 235, 283],
   [175, 229, 238, 284],
   [220],
   [229, 283],
   [218, 220, 226],
   [112, 220, 221, 223, 229],
   [118, 227, 229, 235],
   [229],
   [121, 229, 230, 232, 238, 283],
   [163, 217, 226, 272],
   [175, 229, 238, 283, 284],
   [272],
   [227, 283],
   [217, 219, 252],
   [109, 217, 218, 220, 226, 247, 271],
   [111, 219, 220, 222, 228, 247],
   [112, 139, 220, 221, 223, 229, 247, 256],
   [144, 226, 228, 261],
   [118, 226, 227, 229, 235, 256],
   [120, 228, 229, 231, 237, 256],
   [121, 148, 229, 230, 232, 238, 256, 265, 283],
   [163, 217, 226, 247, 272],
   [139, 220, 223, 247, 256, 283],
   [118, 226, 227, 235, 256, 283],
   [256, 283],
   [148, 175, 229, 232, 238, 256, 265, 284],
   [109, 111, 217, 219, 220, 226, 228],
   [1, 109, 110, 112, 118, 217, 218, 220, 221, 226, 227, 229, 247, 271],
   [3, 111, 112, 114, 120, 220, 222, 223, 228, 229, 231, 247],
   [4, 112, 113, 115, 121, 139, 220, 221, 223, 224, 229, 230, 232, 247, 256],
   [118, 120, 226, 228, 229, 235, 237],
   [10, 118, 119, 121, 127, 226, 227, 229, 230, 235, 236, 238, 256],
   [12, 120, 121, 123, 129, 228, 229, 231, 232, 237, 238, 240, 256, 282],
   [13, 121, 122, 124, 130, 148, 229, 230, 232, 233, 238, 239, 241, 256, 265, 283],
   [139, 218, 247, 256],
   [139, 223, 247, 256],
   [31, 115, 139, 148, 220, 221, 223, 232, 251, 256],
   [256],
   [148, 227, 256, 265],
   [148, 232, 256, 265],
   [40, 124, 148, 157, 229, 230, 232, 241, 256, 260, 265, 283],
   [111, 144, 217, 219, 228, 247],
   [109, 139, 217, 218, 220, 226, 247, 256, 271],
   [3, 111, 114, 120, 139, 219, 220, 222, 223, 228, 231, 247, 256],
   [31, 112, 115, 139, 148, 220, 221, 223, 229, 232, 247, 251, 256],
   [36, 120, 153, 226, 228, 237, 256, 261],
   [118, 148, 226, 227, 229, 235, 256, 265],
   [12, 120, 123, 129, 148, 228, 229, 231, 232, 237, 240, 256, 265, 282],
   [40, 121, 124, 148, 157, 229, 230, 232, 238, 241, 256, 260, 265, 283],
   [112, 220, 221, 223, 229, 256],
   [229, 256],
   [109, 217, 220, 226, 228, 271],
   [1, 109, 110, 112, 118, 163, 217, 218, 220, 221, 226, 227, 229, 272],
   [112, 114, 120, 220, 222, 223, 228, 229, 231, 282],
   [4, 112, 113, 115, 121, 220, 221, 223, 224, 229, 230, 232, 256, 283],
   [118, 120, 226, 228, 229, 235, 237, 282],
   [10, 118, 119, 121, 127, 226, 227, 229, 230, 235, 236, 238, 256, 283],
   [12, 120, 121, 123, 129, 174, 229, 231, 232, 237, 238, 240, 256, 283],
   [13, 121, 122, 124, 130, 148, 175, 229, 230, 232, 233, 238, 239, 241, 256, 265, 283, 284],
   [218, 256, 272],
   [223, 256],
   [115, 148, 221, 223, 232, 251, 256, 283],
   [148, 227, 256, 265, 283],
   [148, 232, 256, 265, 283],
   [40, 124, 148, 157, 175, 229, 230, 232, 238, 241, 260, 265, 284, 310],
   [163, 217, 226, 271, 272],
   [282, 283],
   [163, 217, 226],
   [55, 109, 118, 164, 218, 220, 226, 227, 271, 272, 283],
   [112, 175, 220, 221, 223, 229, 284],
   [118, 226, 235, 283],
   [10, 118, 119, 127, 175, 226, 227, 229, 235, 236, 238, 284],
   [175, 229, 238],
   [67, 121, 130, 176, 229, 230, 232, 238, 239, 283, 284, 295],
   [218, 220, 272],
   [112, 221, 223, 229, 283],
   [227, 229, 283],
   [121, 175, 229, 230, 232, 238, 284, 310],
   [163, 217, 218, 220, 226, 272],
   [220, 282],
   [112, 220, 221, 223, 229, 283],
   [174, 229, 237, 283],
   [121, 175, 229, 230, 232, 238, 283, 284],
   [220, 226],
   [110, 112, 118, 218, 220, 221, 226, 227, 229, 272],
   [112, 220, 223, 229],
   [4, 112, 113, 115, 121, 220, 221, 223, 224, 229, 230, 232, 283],
   [118, 226, 229, 235],
   [10, 118, 119, 121, 127, 226, 227, 229, 230, 235, 236, 238, 283],
   [121, 229, 232, 238, 283],
   [13, 121, 122, 124, 130, 175, 229, 230, 232, 233, 238, 239, 241, 284, 310],
   [55, 109, 118, 164, 217, 218, 220, 226, 227, 271, 272, 283],
   [112, 175, 220, 221, 223, 229, 283, 284],
   [10, 118, 119, 127, 175, 226, 227, 229, 235, 236, 238, 283, 284],
   [66, 129, 175, 229, 231, 237, 238, 283, 294],
   [67, 121, 130, 175, 176, 229, 230, 232, 238, 239, 283, 284, 295, 310],
   [164, 218, 227, 283],
   [175, 221, 223, 229, 284, 310],
   [119, 175, 227, 229, 236, 238, 284, 310],
   [175, 229, 238, 310],
   [67, 121, 130, 176, 202, 230, 232, 238, 239, 265, 283, 284, 295],
   [217, 271],
   [220, 247],
   [229, 256, 283, 310],
   [111, 219, 220, 222, 228, 282],
   [139, 220, 223, 247, 256, 310],
   [148, 202, 229, 232, 256, 265],
   [36, 120, 144, 153, 226, 228, 237, 252, 256, 261, 282],
   [66, 120, 129, 175, 228, 229, 231, 237, 238, 282, 294, 310],
   [219],
   [228],
   [121, 175, 229, 230, 232, 238, 284],
   [217, 219],
   [109, 217, 218, 220, 226, 271],
   [111, 220, 222, 228],
   [226, 228],
   [118, 226, 227, 229, 235],
   [120, 228, 229, 231, 237, 282],
   [218, 220],
   [112, 220, 221, 223, 229, 247],
   [227, 229],
   [121, 229, 230, 232, 238, 256, 283],
   [228, 282],
   [220, 222, 228, 282],
   [218, 272],
   [221, 223, 229, 283],
   [139, 223, 256],
   [148, 232, 256, 265, 310],
   [223, 256, 310],
   [144, 226, 228, 252, 261],
   [3, 111, 112, 114, 120, 219, 220, 222, 223, 228, 229, 231, 247],
   [31, 115, 139, 148, 220, 221, 223, 232, 247, 251, 256],
   [111, 144, 217, 219, 228, 247, 252],
   [36, 120, 144, 153, 226, 228, 237, 256, 261],
   [12, 120, 121, 123, 129, 174, 228, 229, 231, 232, 237, 238, 240, 256, 283],
   [40, 124, 148, 157, 175, 229, 230, 232, 238, 241, 256, 260, 265, 284, 310],
   [229, 310],
   [174, 228, 237, 283],
   [174, 228, 229, 237, 283],
   [66, 120, 129, 175, 229, 231, 237, 238, 282, 283, 294],
   [67, 121, 130, 176, 202, 229, 230, 232, 238, 239, 256, 265, 283, 284, 295],
   [121, 229, 230, 232, 238],
   [218],
   [221, 223, 229],
   [217],
   [252],
   [109, 217, 218, 220, 226],
   [111, 219, 220, 222, 228],
   [120, 228, 229, 231, 237],
   [121, 229, 230, 232, 238, 256],
   [218, 220, 247],
   [227, 229, 256],
   [121, 148, 229, 230, 232, 238, 256, 265],
   [219, 252],
   [217, 247],
   [111, 219, 222, 228, 247],
   [139, 220, 223, 247, 256],
   [144, 228, 261],
   [226, 256],
   [120, 228, 231, 237, 256],
   [148, 229, 232, 256, 265],
   [220, 222, 228],
   [221, 223, 229, 256],
   [220, 247, 283],
   [175, 229, 238, 256, 284],
   [148, 229, 232, 256, 265, 283],
   [223, 256, 283],
   [227, 256, 283],
   [109, 217, 220, 226],
   [1, 109, 110, 112, 118, 217, 218, 220, 221, 226, 227, 229, 271],
   [4, 112, 113, 115, 121, 220, 221, 223, 224, 229, 230, 232, 247],
   [10, 118, 119, 121, 127, 226, 227, 229, 230, 235, 236, 238],
   [121, 229, 232, 238],
   [13, 121, 122, 124, 130, 229, 230, 232, 233, 238, 239, 241, 256, 283],
   [1, 109, 110, 112, 118, 217, 218, 220, 221, 226, 227, 229],
   [3, 111, 112, 114, 120, 220, 222, 223, 228, 229, 231],
   [12, 120, 121, 123, 129, 228, 229, 231, 232, 237, 238, 240],
   [13, 121, 122, 124, 130, 229, 230, 232, 233, 238, 239, 241, 256],
   [110, 112, 218, 220, 221, 227, 229, 247],
   [112, 220, 223, 229, 247],
   [119, 121, 227, 229, 230, 236, 238, 256],
   [121, 229, 232, 238, 256],
   [13, 121, 122, 124, 130, 148, 229, 230, 232, 233, 238, 239, 241, 256, 265],
   [110, 112, 118, 218, 220, 221, 226, 227, 229],
   [4, 112, 113, 115, 121, 220, 221, 223, 224, 229, 230, 232],
   [109, 217, 220, 226, 228],
   [112, 114, 120, 220, 222, 223, 228, 229, 231],
   [12, 120, 121, 123, 129, 228, 229, 231, 232, 237, 238, 240, 282],
   [110, 218, 221, 227, 229],
   [223, 229],
   [113, 115, 121, 221, 223, 224, 229, 230, 232, 256],
   [40, 124, 148, 157, 229, 230, 232, 241, 256, 260, 265],
   [218, 256],
   [115, 148, 221, 223, 232, 251, 256],
   [109, 217, 218, 220, 226, 247],
   [1, 109, 110, 112, 118, 217, 218, 220, 221, 226, 227, 229, 247],
   [12, 120, 121, 123, 129, 228, 229, 231, 232, 237, 238, 240, 256],
   [139, 218, 220, 247, 256],
   [148, 227, 229, 256, 265],
   [40, 121, 124, 148, 157, 229, 230, 232, 238, 241, 256, 260, 265],
   [109, 139, 217, 218, 220, 226, 247, 256],
   [12, 120, 123, 129, 148, 228, 229, 231, 232, 237, 240, 256, 265],
   [4, 112, 113, 115, 121, 220, 221, 223, 224, 229, 230, 232, 256],
   [115, 148, 221, 223, 229, 232, 251, 256],
   [228, 229],
   [109, 217, 220, 226, 271],
   [13, 121, 122, 124, 130, 175, 229, 230, 232, 233, 238, 239, 241, 284],
   [110, 112, 218, 220, 221, 227, 229],
   [119, 121, 227, 229, 230, 236, 238],
   [12, 120, 121, 123, 129, 174, 229, 231, 232, 237, 238, 240, 283],
   [13, 121, 122, 124, 130, 175, 229, 230, 232, 233, 238, 239, 241, 256, 283, 284],
   [110, 218, 221, 227, 229, 272],
   [113, 115, 121, 221, 223, 224, 229, 230, 232, 256, 283],
   [119, 121, 227, 229, 230, 236, 238, 256, 283],
   [121, 229, 232, 238, 256, 283],
   [221, 223, 256],
   [227, 256],
   [148, 230, 232, 256, 265, 283],
   [175, 221, 223, 229, 284],
   [119, 175, 227, 229, 236, 238, 284],
   [112, 221, 223, 229],
   [13, 121, 122, 124, 130, 229, 230, 232, 233, 238, 239, 241, 283],
   [113, 115, 121, 221, 223, 224, 229, 230, 232, 283],
   [119, 121, 227, 229, 230, 236, 238, 283],
   [13, 121, 122, 124, 130, 175, 229, 230, 232, 233, 238, 239, 241, 283, 284],
   [67, 121, 130, 175, 176, 229, 230, 232, 238, 239, 283, 284, 295],
   [164, 218, 227, 272, 283],
   [175, 221, 223, 229, 283, 284],
   [119, 175, 227, 229, 236, 238, 283, 284],
   [175, 229, 238, 283],
   [227],
   [283, 284],
   [175, 229, 238, 284, 310],
   [221, 283],
   [175, 229, 230, 238, 284, 310],
   [148, 229, 232, 256, 265, 310],
   [36, 120, 144, 153, 226, 228, 237, 252, 256, 261],
   [66, 120, 129, 175, 228, 229, 231, 237, 238, 282, 283, 294],
   [144, 228, 252, 261],
   [3, 111, 112, 114, 120, 219, 220, 222, 223, 228, 229, 231],
   [12, 120, 121, 123, 129, 174, 228, 229, 231, 232, 237, 238, 240, 283],
   [229, 256, 283],
   [13, 121, 122, 124, 130, 229, 230, 232, 233, 238, 239, 241],
   [113, 115, 121, 221, 223, 224, 229, 230, 232],
   [221],
   [229, 230],
   [148, 230, 232, 256, 265],
   [148, 229, 230, 232, 256, 265],
   [175, 229, 230, 238, 284],
   [175, 229, 230, 238, 283, 284]]

/-- The masks of the reachable sets. -/
def MT : List ℕ :=
  [2417851639229258349412352,
   7770675568902916283677847627294075626569649656953756615630393592525529018440689385472,
   2085924839766513752338888384931203236916703635113918720651407820138886450957656787131798913024,
   2085924839766513752338888384931203236916727580356744750164819669311185674538650829930583031808,
   6427752177035961102167848369364650410088811975131171341205504,
   2085924839766513752339109240814300534957925492555755596520945783846761414664011991865526059008,
   59285549689505892063296096501484169923042080518172619198291094987182693716852736,
   31828687189511894787450355944692630267913363574073014999096155596380303332175988125597696,
   63657374260452690195888927762793067532858569989765174195244184309969133719066127445786624,
   7770675576139921861852608174615719683195988119252494115784089608196020908969747808256,
   2085924839770308027745173186314476005140130400573548241534849468941410623709993678329295667200,
   2085924839766513752565045247321969772301286323790833484259738650863291034876333506877869522944,
   115792089250796175184898481941982518261526456821191519512531041399897573031936,
   2085924839766517457685965266291700763639682485241070594219744393162262973674132591104944504832,
   59401341778851048045388270045671525891243429025532808340020714861115021287489536,
   31836457865196590017278106258436818420178186633285822075735840790512152479913819643052032,
   63672915670876045724863921861706563795994674284440772089163246834191206882935599808905216,
   0,
   3794275180128377091639574036764685364535950857523710002444946112771297432041422848,
   7588550360256862023065816676088561089145348440793460182946244118096676525984186368,
   7770675568902916283677847627294075626569627356208558085007249638955617140820833992704,
   15541351137805832567355695254588151253139254712417116170014499277911234281641667985408,
   7770675568902916391517634295896634805237687704287080779555827329117907065235274989568,
   15541351137805887997006042916303569088522273624778113474982378250296481382429410459648,
   15541351137806053423238792552629373110569673606745006454673907953861993525215613681664,
   2085924870849216027950995231408788342175449856253265934141420729486702358681643837563026276352,
   3794275406285233584917775982120973715237435412097012319566499737976392499419152384,
   7588666378502523841519017770850023267983524002324383343352874007540520974488174592,
   7770675684921165847737956315106832993403063322495640745838169563389061596802061434888,
   15541351257216431510249338575981751862605075458397288043913302874772081610965261484032,
   7770679390042082510194327246190574718809899100868120866420112047865603993021540466688,
   15541410539147666848054081876821437724087419512281946133110572753691729740063452430336,
   15541410539149609366131343414719947017101295480916850364617799811415789786828902502400,
   2085924870849277166177653992954168895698961902753487875989420165674143951435476451242897571840,
   7770675568902916391728258879233749190325536858301644989823096181649269444991357288448,
   15545145412985961270072940667803737231850358458478396257335590071804101438772302839808,
   15541351137805832575780678588072750134215522956624162604698406133536157224785330307072,
   2085924870849216027950554399210853761882677332889447418527919778221178774155919162514316722176,
   15541351137806108745049353545742231767284632171027481065093209236084950701588915159040,
   2085924870849216027951162059558764670334499255742624411787167300593696958380522065714342790144,
   2085956668453643978684653210635843271676478838078414328197055530424318950928882444926900502528,
   63672915670876047051724657038620204203143238168969591588219196132400694480394046148706304,
   13479979761327496933294609711358184701468982300082261371723146330112,
   63657374319738239892296566166451975644741534672916431796503262070341803286280174045233152,
   2085924839770308027745173186525100588477244773969384296902190333579200814511091900837917622272,
   2085924839766513752565045248164468105649743817374177705729102109414451798080726396912357343232,
   116018245676772805045782059009244300274491101677093920265579392773732004003840,
   2085924839766517464922970843623962977612869048284064835049118434764798226140231591599515107328,
   31836457865196590017709465405111228656892858874678136166514035101272801639611477407039488,
   63672915670991837814963956350478955254432706675078670255385276019751962786338828466520064,
   226156424291633194186662080095093570025917938800079226639565593765455331328,
   107839786668602559178668060348078522694548577690162289924414440996864,
   2085924855307865005936810189603093915075839896941081286338508655793949768326475076686596538368,
   3794275180128378144762490722336552343716227694228033191395900118262409975151198208,
   7588550360256864339936233384346668443341957481543620235745659783630690432866844672,
   7770675568902916723461977635188887277075310963216286044861597299062520004071640793088,
   15541351138031989872900585131261351621412403939397216945625595351173391381977712558080,
   7770675568902916822876780970306871519909929096601171557750138089767066762893038977024,
   15541351137805888967564122933726601696534816757484817725919577461757090702159379431424,
   15541351137806058168189405971141976971964328922201334242807111236875654006511297888256,
   2085924870849216143743093958626210602771642587730484418324060971393672964166548808067524329472,
   2085924839766513868130977635727371994063008541135334814329495276679995874676723055858030739456,
   2085924839766513868130977622247398660487688643801826573921392485779450490415240795044928552960,
   59401341785644954605510231273927614049984299131779338999072431488726915165978624,
   3794282643290810917179989955307536758231676241471053922101752204075392993989754880,
   7770675684921165848580454648455290486986407543965004204389330326593454486836549255176,
   15541351257442587934540971770168413942700169028423205982713382101411647204730716815360,
   7770679390042082510194327246190574718809921401613319397043253583583876641383046447104,
   15541410539149609797490490089130183731773536873230941142812110572064949484486666489856,
   2085924870849277281969743230270364319269946911441395729259404831314707990893060459156027211776,
   2085924839766513752338888386616199903613618622280607163590134737241207977366442567200774553600,
   2085924839766513752338888492770989905519262813781979068729930514687464141119946711546239909888,
   59401341779605926552068487959922202313679978684394648383851850890585922374467584,
   15545145412985961270283565251140851605246194513845737121973380262605199661280924794880,
   15541351137805833007139825262482986848887764348938253382892716894185316922443094294528,
   2085924870849216027950554400895850428579592320056135861466646695323500300564704942583292362752,
   15541351137806109176408500220152468481956873563341571843287519996734110399246679146496,
   2085956676224319547587569494313690898970554464648041684406942843427353505757403392808014839808,
   63672915670991839141824691527392595661581270559607489754441225317961450383797274806321152,
   115792089250796175184898481941982517564628169367109546339539845379636275970048,
   59401341778743208258719667486492857830895350502838259762330552571190606846492672,
   15541351137805832569040691921285066240305943155355843087116820804320020061710643625984,
   15541351137805888104845829584906128267190333972856636169530955940458771306843851456512,
   31082702275612107709195878454079219650483829998118194465736437429022306445746755338240,
   1684996666696914987166688442938726917102321526408785780068975640576,
   15541351137805833430073988603408624682483737497045297726403120799209553676957195960320,
   109946032501973702912626420901751931340926479598173272149500660547584,
   881253256682486538288178055656954182836811016846622591506570589241344,
   56292368641010535891264727501696989178861356500493683566496103270449152,
   862718293348820473429344482784628181556388621521298319395315527974912,
   15541351137806283769023116687695754800303751072958728617255124748678085645783359553536,
   7588550360256862233690400013202934484981403808134324820736434919194899034606141440,
   46624053413417940276551573708667370903623084710535310635750936706933540727388423323648,
   7588550360256754183279148073529370729071901715047420004889892225542594864082845696,
   15541351137805832783035268591793269610475375408574161559111654658235814130470549979136,
   7237005578385385130658758430022174517666078364791486206471590113037680377856,
   3794275406284911539929853534244051481886478002714503403901278580160829518820409344,
   226156864918261535429931224184121398503009357205587649950861347050749952000,
   116018246542861085300244185376961057777148372895333633285710937128510471274496,
   3705346856133317186897284316171353375345777321303864079249172410523653859442688,
   115792145637524623102709435452083469898337686221545642223303440428430841085952,
   115792314838149906140124786782270156033540790889260876774841009689983975424000,
   15541410539148062512231368979611064257200836612384038580834741561911044079002960527360,
   7588550586413286525323594199865014580074973834052263620815661558760492800061472768,
   15541351253824078244128493872618033226422452819059848482458009454678651924202330783744,
   15541351253597977342162025008477113275878241826126620835171519979916355314756981096448,
   15541351253597921804671890678159136261827162565687100835655063317368818289554797625344,
   31082761676953893354150477536558316542136777814568956880425026412641820041490580111360,
   541937052926395282747486170460168047958219697515492994346244496162816,
   3794275406285993307789872953665812495866844665734080464340630523393248686663270402,
   226161191147203279759160774656698643685724206896184294519398133687633575944,
   116018255197003965455599559465072900710452529511817148101256796481853214162960,
   277471771098314384766712919275606040554608485127932413105277182035361792,
   115792699502668953045453377091241417629803709676490590418238439042366385947648,
   7770675684697446582405073538394628965471574315613442794047919193536621286546988863488,
   15541410539152493433386008521562597370464418464112226220394327121391032990487319420928,
   116018245662029077784431875835574674230928871787798196820690542066957125943296,
   116018245675087801951332966986116509663704005395341188650358631862491687157760,
   119410598946263636654787430583799197631857625708103446649678418889461544779776,
   115792089237316195423570985008687907853269984665640564039457584007913129639936,
   59401341778958887825629120427814233206235582355352676772193557538282048482967552,
   59401341785644954599082479096891652947816450762414688588983619513595743824773120,
   15541412391824582291653857929323595167016350076791463384619747952719289693865724870656,
   226156856703902785282470661746537539921914166954911744426303317575999684608,
   3794391198374148856125277105229060169795028170986623126438491028940857693247111168,
   116018249566587603687858129847583468630695173036484402214046623126084690903048,
   119636756233273563197794566093238773986511730395589005932443932409038857306112,
   3821139166226516479618896499092240271744659562781412862408909986852200706473984,
   59401341835143416679971053759900292647584493011519484694997078814853737312419840,
   7770734970246694376530935810656557589305566272137152765021183230826657696182576353280,
   15541412391825024003420052525405990991391535806423078711585536689204627709536608714752,
   115792090118569452106057523296865963510224167502451580886080175514483718881280,
   115792090100034488772391458438032390637898166222029185560755903403228657614848,
   3794275180128918186194167083589939267362189556205613522552430987558488393885155328,
   7588550360257946107796252803768429457322324144563197296185011726863109600709705730,
   7770675568902921050533417712866574321131232429868361756954925439421635415494847627264,
   15541351253597931340068027516001048638117061155945440288949594979537269149468129755152,
   7770675568903193755448945941678842339488902962249112693492377571368722418002869354496,
   15541351253598532070024648300041528344380672342220825846505089696149673324008053933056,
   15541351253600362434723774491278491822611786309021321950033157295424072772508842987520,
   46624112814764158568097399030738947767228579947973282258767924124375489639368223629312,
   7588666152345991920723738318743126208651865719713814921034313285323047794456395776,
   115792089250796168757146304906021415396779800002459136250727870248464934764544,
   15541351257216431511934335242678666849771763204437727506933651228189671370770792579072,
   15541410539147611526243520883708579067372460947999471522691271471468772563690150952960,
   15541410539147618212310294337067248144792202528867878584703088261530747877385492758528,
   2085924870849277166177655718390755593339908761442453445245783278451386994032115241873953521664,
   11382825540385239325329974049967619849517354665658034823181381031966196466647564288,
   23312026706708748851033542881882226879708882068625674255021748916866851422462501978112,
   108050411251939673563755909502093086904815846542693652304170523295744,
   15552733963346218024256219815877266602579430360193443677340479964029644033636385685504,
   31082702275611666015964647191662888684942217140815238875184613849607048155451493449728,
   15541351137805887889166256247701009909854213276699590780433800560134191458014969462784,
   31082702275612273674627561433417795620628705691135759480454810507422865278582543877120,
   442574484487944902917144205320573283962125707438873199837882463419367424,
   63703998313866109028216194659182104477594691238136973483942994554186720281169951295799296,
   7588550360256756289524981444673104687432455388456066382791800236524819950302396416,
   15541351137805833446923955270377774554150621926432572089723194598125040008143281586176,
   15541351137805833645753561940613743039819858193202343115500276179534133525786077954048,
   2085924870849216027951004721310015179200657579042576565054076305753108924708964800154394689536,
   7588550360256864339936233384346668443341957481542971198638342930177124120825692160,
   7770675568902916285362844293990990613736315799147285002109571165364402920889809633280,
   15541351137805833448608951937074689541317310369371299006825516124533825788212257226752,
   15541351137806054285957085901449846539914156391373188011062529475160312920531141656576,
   46624053413417948903734507196872105197067912556819784655628721751662542294664263761920,
   109524783335299474165834748791017249611650899216571075704483416637440,
   7588550360257945897171669466654044369473170129998337991808842342047163532586254336,
   877883263349092708313844678771076729002606373793805019946432637960192,
   15541351137805842102751832092430063629429153302675455623309030940079685141555000115216,
   56184528854341933332086059441348910656166807922803521276571688829452288,
   15541351137806442832708452876470543335692764488950841180864525656692089316094924293120,
   15541351137806282043586529990054807941614785503702365504477881706081446855152303603712,
   2085924870849216027955435642464654721152190692306158416782263945312694484188953711638753583104,
   15552733963346218024466844399214380975975266415560784541978270154830742256145007640576,
   46624053413417498583320342446251039938081471853232355045199113127518282437093161435136,
   46624053413418106241983256688005946873767960403552875650469309785334099560224211862528,
   31844228481364151597393060335289347926456103750319962763880299931777882459939436769574912,
   2085988543764827618447916601125862419021229120290808916651715461478039084839926042680662949888,
   15541351137805832783456517758467498380651073716603289979646192363298538889982714576896,
   2085924870849216027950554399210853761882677332889447418527914585924320239328290632017987502080,
   2085924870849216027951106737748203677221640599027665847334551506713926444425877585625157206016,
   2085924839766513752339330959415691181819620779319239293935369945846325324157494669595218280448,
   63703998373151658716859368429129380505649516678394425820559225130956516948957329484677120,
   3794275180128377302264157373879058760372006224864574640235136913869519940663377920,
   226156425976629860883577067261782012964644855902400753048351373834430971904,
   2085924855307865005936811052321387263896313326285564070966690212182571289624794472002124513280,
   7770675568902916724304475968537344770658655184685649503412758062266912894106128613376,
   2085924839766513868357134061704001854946585608397116827294140132582396627725074429692461711360,
   59401341786507672898859051747356958532768927313335727620593729808122230693953536,
   7770679397279088087526589460163761281852915642442693438645788836049975641877617049600,
   2085956676224319547587569925672837573380791179320283076721033621621664266406563090465778827264,
   842498333348457493583344221469363458551160763204392890034487820288,
   431359146674410236714672241392314090778194310760649159697657763987456,
   31082702275612116336378811942283953943928657844402668485614222473751308013022595776512,
   1053122916685571866979180276836704323188950954005491112543109775360,
   3794275180128487248296659347581971386792907976796564603822051940595235753365078016,
   439784130007894811650505683607007727959854347660106902863250806800384,
   539198933343012795893340301740392613472742888450811449622072204984320,
   56400208427679138450443395562045067701555905078183845856420517711446016,
   7770675568903141884511558343847877400151875536479364308627562374339042822891679776768,
   2106245833371143733958360553673408646377901908010982225086219550720,
   226157305544889876673200368273149226980100775611096073262157100336044572672,
   1078397866686025591786680603480785226945485776901622899244144409968640,
   15541351253598373006339312111266739808991658926228713282895688788135669653696489193472,
   7770675568902916715036994301704312341241868748522648863201560399604776838478597980160,
   7770675568902916723461977635188887277075310963216283448713168031648705738823476183040,
   7588550360256754604528314747758117520744012449729149280470273827739039881326755840,
   15541351137805833446923955270377774554150621926432566897426336063297411477646952366080,
   115792089250796168757146304906021416093678087456541109423719066268726231826432,
   2085924839766573153680674029885802319395800526766866537102170234827475434577170382875623686144,
   2085924839766513868130977635727371994063008541135334117431207822598022701685527035596733677568,
   3712583861710649449111257502734396369586606695345466614501638509524148430045184,
   226161191989701613107618268240042865155087665447345057723791023722121396232,
   119636755370555269848974092663894291201883543646903525876317984483227000111104,
   7463162434036164999255657224789531780751288208557446996892402318070570287104,
   3821139166226516479618896499092240294045404761312036003944628259500562212454400,
   15541351253600362866082921165688728537284027701335412728227468056073232470166606974976,
   2085924870849277281969744955706951016910893770130361298515767944091951033489699249787083161600,
   2085924839766513752338889247649496585737177064458401505279589376527507972255976182447326887936,
   15541351137806053854597939227039609825241914999059097232868218714511153222873377669120,
   15541351137806054717316232575860083254586397783687278789256840235809472618188905644032,
   31851999156933054513676738182916642002082673377676172651193302966332710980887317883912192,
   63703998373267450806959402917901771964087549069032323986781254316517272852360558142291968,
   451201667421433107603547164496360541612447240625470766851364141691568128,
   421249166674228746791672110734681729275580381602196445017243910144,
   879568260015789623301011367214015450727411836785386177196005284380672,
   210624583337114373395836055367340864637790190801098222508621955072,
   7237005577332262213973186563042994240829374041602535252466099000494570602496,
   110156657085310817286022256957119272854601377105827823938321323655168,
   440626628341243269144089027828477091418405508423311295753285294620672,
   225600833710716553801773582248180270806223620312735383425682070845784064,
   115792540438983616856678588555852404213811597112881189510224435372054821208064,
   226156426397879027557805814053454123699326585177981134650547818851674882048,
   115792090315714062109596576795368511334055211611126340941080483252057539608576,
   59401342229944875673725022913004061581899966922410820242283999809797361292541952,
   7237005578174760547321644056626338462298737500153696015670491890529058422784,
   226156424502257777523776453490929625393258803437869417440663816274077286400,
   226156863233264868733016237017432955564282440103266123542075566981774311424,
   116018245676772798618029881973283198106642732312443510176767417642560662798336,
   3705346856025477400228681756992685314997698798609315501559010120599239418445824,
   115792089345155982092173544187355968201348507360189141729619873932327570636800,
   115792313975431612791304313352925673248912609332872255253542690294668447449088,
   59401341786507672892431299570320997430601078943971077210504917832991059352748032,
   439784130007894811650505683607007725363705918392693088598002642190336,
   115792090116884455439360608309699275067285435393052400824843761203918414020608,
   15541351138031988993332325115471728320401036725381761025916900030959585655476098957312,
   31082702391404196946512073877650204659171737851388179131377001468479890453659884978176,
   15541410539147619075028587685887721574136685313496060141091709782829067272701020733440,
   15541351253597921818151864011734456159160670109196916172473635528639104530106602749952,
   15541351253597922020351464015364254619163283261844146224752218697693398138383679619072,
   109735407918636588539230584846384591125325796724225627493304079745024,
   3794275180129569016156678767003732400773274639816141664261403883827654921207939074,
   226165959687770032028574456384992160284257392094610888808016453678787461136,
   610265352757621882392082553509776533725010850026378780855034453256307712,
   449476230834735466656688475530791285249334463382428170212573510635618304,
   15541351253602803927493951653218272922255240777956900922455274347615658565180848087040,
   1191924517104730239047036237323782292431661816457771056357489166516226,
   4766855570085572498694561605073659806268096105067879832539922178244616,
   2441061411030487529568330214039106134900043400105515123420137813025230848,
   115796971360138256398630121669115986065539784752440775069704424283539180101632,
   226157508165739046977227575067434490362013855239474257625554286254447656960,
   226157302174896543279370393939772341102646941406453020444585540198093291520,
   115792644180858392052340518434526459065351093882610819904283794562277200363520,
   115792538713547030159037641697163438644555234000103946467627796581423765258240,
   59401346660866030313266974446117325163751695110050379827843479798708845651435520,
   1191713892521393124673640401268414950917986918950116504568668503408640,
   9535396136837841912376289898590258339453294531662168450859913332129808,
   541094554593046825253902826238698681903520107484874787190961843732480,
   4766855570085572498694561605073659803671947675800466018274674013634560,
   7770675568905357345088878114823643956783666462343458128407355154079037278633859223552,
   1082189109186093650507805652477397363807040214969749574381923687464960,
   876198266682395793326677990328137996893207193732568605635867333099520,
   115792098771027335594715982397811118000589592009535915640389620557261156909056,
   61254018749724298162674735443913877095364374347214605248674808055412224056885248,
   115792089237737444590245213755479579964004666394916144421059780452930373550080,
   119410598944578639988090515596632508492020611336919151950278437089129124593664,
   226156534448290279497479366117350527145190793401456332467389532086778986496,
   226157616216150298916901127131330893808210370461895684410621951254621847554,
   115794530298727225911100553338901946959404884709040669554581004145726154870784,
   116018245663714074451128790822741362673867598704900518347099327847026101583872,
   59401341779821606118977940901243577689020210536909065393714855857677364010942464,
   61254019191436064357270817839738252281094005962541571037411293393427894940729344,
   116018245771764485703068464374805259077313462913123993544916169560261205688320,
   59401343778092853088183362481962735938915928594680013933591871040555361742360576,
   115792098772712332261412897384977806443528324118935095701626034867826461769744,
   119410599807296933336910989025976991276648792893307773471576756484444652568576,
   1294077440023230710144016724176942272334582932281947479092973291962368,
   3794275180128486827047492673353224595120797242114835328241670338398790736121167872,
   31082702275616547257533451484235487057192239696130856125173808033231296924506954670080,
   1083874105852790565494972340920336095916439395030985988692488992325632,
   554943542196628769533425838551212081109216970255864826210554364070723584,
   15541351137808273197407579067707506813923878455751337284392593255966488764595713347584,
   46624053529214469062205342162394623319019402261817956960828871350600115214061752295424,
   7588550360257836372388334167179878534724379112411227045104861975116976787770310656,
   15541351253597931338383030849304133650950372713006708179550414918300854838902824894464,
   15541351253598476748214087306928669687665713777768210052625319182195028843918868348928,
   15541351253598371280902725413625792950302693356972350170118445745539030863065433243648,
   115792089254166162090540134880354792282657253836663779303545441808602886045696,
   115792089452995768760776103366024028549427030054737719419782163856742011633664,
   15541410539147619937746881034708195003481168098124241697480331304127386668016548708352,
   31082702275611666014279650524965973697775528697876506765785433788370633844886188589056,
   31082702275612218352817000440304936963913747126683143686575039993468220798493358292992,
   879568260015789623301011367214015455919708695320213805726501613600768,
   15541351137810714690177756229647287913567332924686916256814710308158074557267718447104,
   15541351137805842101066835425733148642262464859736723513909850878843270830989695254528,
   15541351137806387510897891883357684678977805924498225386984755142737444836005738708992,
   46624053413422379824889146738823638310331494408547972295188307311142531206148622655488,
   63703998313866109028216194659182104525485176890196000307641339152633882269255548864036864,
   15548939688166089537639796906541027751380145618318337399651082255524081484846797422592,
   46624053413417498581635345779554124950914783410293622935799933066281868126527856574464,
   46624053413418050920172695694893088217053001839100259856589539271379455080135026278400,
   15541351137806275141840183199491068397344575285701078295721938151111072164105087352832,
   215679573337205118357336120696157045389097155380324579848828881993728,
   46624053413417497702067085763764453759417764137251348510043497833733702844925003956224,
   2085924870849216027950996094127081690995923285597748718769602285875323879979963232878554251264,
   15541351137805832570725688587981981227472631598294570004219142330728805841779619266560,
   2085924870849216027950997819563668388636870144286714288025965398652566922576602023509610201088,
   2085924839766573153680674892604095668216273956111349321730351791216096955875489778191151661056,
   3828376171803848741832869685655283288286234135353638539197094358501056783056896,
   31851999156933054514108097329591052238797345619068486741971497277093360140584975647899648,
   3712583861602809662442654943555728309238528172650918036811476219599733989048320,
   4767698068418920956188144949295129169726647265831084225429956666064904,
   15541351137808273628766725742117743528596119848065428062586904016615648462253477335040,
   15541351253597922667390184026979609691171645350315282392043684838667137684870325600256,
   4882122822060975059136660428078212269800086800211030246840275626050461696,
   9533711140171144997389123210147319607343895351600932036549348027269120,
   3369993333393829974333376885877453834204643052817571560137951281152,
   2588154880046461420288033448353884544669165864563894958185946583924736,
   59401341787370391185780120043750341913385707125527465832026216152386374880722944,
   59401341788233109479128940517179686396170335307083854453547514471781690408697856,
   31082702275612109434632465151720166509172795567374557578513680471618945236377811288064,
   46624053413417942001988160406308317762312050279791673748528179749530179518019479273472]

/-- The transition table of the reachable sets. -/
def sgT : List (List ℕ) :=
  [[1, 2, 3, 4, 5, 6, 7, 8],
   [9, 10, 11, 12, 13, 14, 15, 16],
   [17, 17, 17, 17, 17, 17, 17, 2],
   [18, 19, 20, 21, 22, 23, 24, 25],
   [17, 17, 17, 2, 17, 2, 2, 6],
   [26, 27, 28, 29, 30, 31, 32, 33],
   [17, 17, 17, 2, 17, 2, 2, 6],
   [34, 35, 36, 37, 38, 39, 40, 41],
   [17, 2, 2, 42, 2, 6, 6, 43],
   [9, 44, 45, 46, 47, 14, 48, 49],
   [17, 18, 17, 50, 17, 51, 17, 52],
   [53, 54, 55, 56, 57, 58, 59, 60],
   [17, 50, 50, 61, 17, 62, 62, 63],
   [64, 27, 65, 66, 67, 31, 68, 69],
   [17, 17, 17, 70, 17, 71, 2, 72],
   [34, 73, 74, 75, 76, 39, 77, 78],
   [17, 2, 2, 79, 2, 80, 80, 16],
   [17, 17, 17, 17, 17, 17, 17, 17],
   [17, 18, 17, 17, 17, 51, 17, 21],
   [18, 19, 17, 81, 51, 82, 21, 83],
   [17, 18, 17, 17, 17, 51, 20, 21],
   [17, 17, 17, 17, 17, 17, 17, 21],
   [17, 18, 17, 84, 17, 51, 20, 85],
   [17, 86, 84, 87, 51, 88, 89, 90],
   [18, 91, 20, 81, 22, 82, 24, 92],
   [17, 93, 17, 21, 17, 94, 21, 25],
   [95, 96, 97, 98, 99, 100, 101, 102],
   [18, 103, 50, 104, 51, 105, 106, 107],
   [108, 109, 110, 111, 112, 113, 114, 115],
   [50, 116, 117, 118, 119, 120, 121, 122],
   [123, 124, 125, 126, 127, 128, 129, 130],
   [17, 86, 84, 131, 51, 100, 132, 102],
   [133, 134, 135, 136, 137, 138, 139, 140],
   [17, 141, 142, 143, 119, 144, 145, 146],
   [18, 147, 17, 81, 51, 82, 148, 92],
   [149, 150, 81, 151, 152, 153, 154, 155],
   [18, 91, 20, 81, 22, 82, 24, 92],
   [17, 156, 84, 157, 17, 158, 85, 159],
   [18, 160, 161, 162, 22, 58, 163, 164],
   [165, 166, 167, 168, 169, 170, 171, 172],
   [34, 173, 36, 174, 38, 175, 176, 177],
   [17, 178, 21, 179, 21, 180, 181, 182],
   [17, 17, 17, 2, 17, 2, 2, 6],
   [17, 2, 2, 42, 2, 6, 6, 43],
   [17, 183, 17, 184, 17, 51, 17, 185],
   [53, 54, 186, 56, 57, 58, 59, 60],
   [17, 50, 50, 187, 17, 62, 62, 188],
   [64, 27, 65, 66, 189, 31, 68, 69],
   [34, 73, 74, 75, 76, 39, 190, 78],
   [17, 2, 2, 79, 2, 80, 80, 49],
   [17, 17, 17, 50, 17, 17, 17, 119],
   [17, 17, 17, 84, 17, 51, 17, 89],
   [17, 17, 17, 17, 17, 17, 17, 52],
   [17, 183, 191, 84, 17, 51, 192, 85],
   [183, 54, 84, 162, 51, 58, 85, 193],
   [194, 195, 196, 87, 197, 198, 199, 90],
   [17, 200, 84, 201, 17, 202, 89, 203],
   [17, 183, 17, 84, 17, 51, 204, 85],
   [17, 86, 84, 87, 51, 198, 89, 90],
   [183, 54, 205, 162, 57, 58, 59, 164],
   [17, 206, 17, 207, 17, 158, 85, 60],
   [17, 50, 50, 208, 17, 119, 119, 209],
   [17, 17, 17, 17, 17, 17, 17, 62],
   [17, 17, 17, 210, 17, 62, 62, 63],
   [95, 96, 97, 98, 211, 100, 101, 102],
   [108, 109, 212, 111, 112, 113, 114, 115],
   [50, 116, 117, 213, 119, 120, 121, 122],
   [214, 124, 125, 126, 215, 128, 129, 130],
   [133, 134, 135, 136, 137, 138, 216, 140],
   [17, 141, 142, 143, 119, 144, 145, 217],
   [17, 17, 17, 84, 17, 17, 17, 218],
   [17, 17, 17, 84, 17, 51, 17, 218],
   [17, 17, 17, 2, 17, 2, 2, 72],
   [149, 173, 81, 151, 152, 153, 154, 155],
   [18, 91, 20, 81, 22, 82, 219, 92],
   [17, 156, 84, 162, 17, 158, 85, 159],
   [18, 160, 161, 162, 22, 58, 220, 164],
   [34, 173, 74, 174, 76, 175, 221, 177],
   [17, 178, 21, 179, 21, 180, 181, 222],
   [17, 17, 17, 2, 17, 2, 2, 80],
   [17, 17, 17, 2, 17, 2, 2, 80],
   [17, 17, 17, 84, 17, 17, 17, 85],
   [17, 86, 84, 87, 51, 198, 89, 90],
   [17, 93, 17, 21, 17, 94, 21, 83],
   [17, 17, 17, 84, 17, 17, 17, 89],
   [17, 17, 17, 17, 17, 17, 17, 85],
   [17, 17, 17, 84, 17, 51, 17, 89],
   [17, 200, 84, 87, 17, 202, 89, 223],
   [17, 86, 84, 87, 51, 88, 89, 223],
   [17, 17, 17, 17, 17, 17, 17, 89],
   [17, 224, 17, 225, 17, 202, 89, 90],
   [18, 91, 17, 81, 51, 82, 21, 83],
   [17, 93, 17, 21, 17, 94, 21, 92],
   [17, 17, 17, 17, 17, 17, 17, 17],
   [17, 17, 17, 17, 17, 17, 17, 21],
   [17, 226, 191, 184, 227, 51, 192, 132],
   [226, 195, 84, 201, 51, 198, 89, 203],
   [194, 228, 229, 201, 197, 198, 230, 231],
   [17, 232, 184, 98, 17, 233, 132, 234],
   [235, 236, 237, 238, 239, 240, 241, 242],
   [17, 86, 84, 87, 51, 198, 89, 231],
   [226, 228, 243, 87, 197, 198, 230, 231],
   [17, 224, 17, 244, 17, 233, 132, 102],
   [18, 91, 17, 245, 51, 82, 21, 246],
   [17, 50, 50, 238, 17, 119, 119, 247],
   [17, 86, 84, 87, 51, 198, 89, 203],
   [17, 17, 17, 17, 17, 17, 17, 106],
   [17, 93, 17, 248, 17, 249, 106, 107],
   [194, 228, 229, 87, 197, 198, 230, 223],
   [250, 251, 167, 252, 169, 253, 254, 255],
   [108, 256, 257, 252, 112, 253, 258, 259],
   [84, 260, 261, 111, 89, 262, 263, 264],
   [226, 228, 243, 87, 197, 198, 230, 223],
   [165, 265, 167, 266, 169, 253, 254, 259],
   [267, 251, 268, 266, 112, 253, 269, 255],
   [17, 270, 271, 272, 89, 262, 263, 115],
   [17, 50, 50, 117, 17, 119, 119, 121],
   [17, 50, 50, 117, 17, 119, 119, 121],
   [50, 116, 117, 118, 119, 120, 121, 273],
   [17, 17, 17, 17, 17, 17, 17, 119],
   [17, 17, 17, 142, 17, 119, 119, 121],
   [17, 17, 17, 142, 17, 119, 119, 121],
   [17, 274, 142, 275, 119, 120, 121, 122],
   [95, 276, 97, 98, 99, 100, 101, 234],
   [226, 96, 184, 98, 51, 100, 132, 102],
   [108, 277, 212, 111, 112, 113, 278, 264],
   [50, 279, 238, 126, 119, 280, 242, 281],
   [123, 282, 125, 126, 127, 128, 283, 281],
   [17, 86, 84, 131, 51, 100, 132, 234],
   [267, 251, 268, 284, 112, 113, 114, 115],
   [17, 274, 142, 285, 119, 280, 242, 130],
   [17, 200, 84, 87, 17, 202, 89, 231],
   [17, 17, 17, 17, 17, 17, 17, 132],
   [226, 195, 84, 87, 51, 198, 286, 90],
   [287, 134, 167, 168, 169, 170, 171, 288],
   [226, 195, 243, 87, 197, 198, 199, 90],
   [84, 289, 167, 266, 89, 290, 254, 255],
   [226, 195, 243, 87, 197, 198, 199, 90],
   [165, 265, 167, 266, 169, 253, 254, 255],
   [133, 134, 135, 168, 137, 170, 291, 292],
   [17, 293, 271, 294, 89, 295, 296, 140],
   [17, 17, 17, 17, 17, 17, 17, 119],
   [17, 17, 17, 17, 17, 17, 17, 119],
   [17, 224, 17, 297, 17, 298, 119, 299],
   [17, 17, 17, 142, 17, 119, 119, 145],
   [17, 17, 17, 142, 17, 119, 119, 145],
   [17, 141, 142, 143, 119, 144, 145, 146],
   [18, 147, 17, 81, 51, 82, 21, 92],
   [17, 18, 17, 17, 17, 51, 20, 21],
   [18, 91, 17, 81, 51, 82, 21, 83],
   [149, 150, 81, 151, 152, 153, 154, 155],
   [17, 156, 84, 162, 17, 158, 85, 193],
   [17, 86, 84, 87, 51, 198, 89, 90],
   [165, 166, 167, 168, 169, 170, 171, 288],
   [17, 93, 17, 21, 17, 94, 21, 83],
   [17, 178, 21, 300, 21, 301, 154, 155],
   [17, 17, 17, 84, 17, 17, 17, 89],
   [17, 200, 84, 302, 17, 202, 89, 90],
   [17, 17, 17, 17, 17, 17, 17, 85],
   [17, 206, 17, 207, 17, 158, 85, 159],
   [18, 91, 17, 81, 51, 82, 21, 83],
   [17, 18, 17, 84, 17, 51, 20, 85],
   [17, 200, 84, 87, 17, 202, 89, 90],
   [18, 91, 20, 81, 22, 82, 24, 92],
   [17, 206, 17, 207, 17, 158, 85, 164],
   [17, 17, 17, 84, 17, 51, 17, 89],
   [17, 86, 84, 87, 51, 198, 89, 223],
   [17, 200, 84, 87, 17, 202, 89, 223],
   [84, 289, 167, 266, 89, 290, 254, 303],
   [17, 86, 84, 87, 51, 198, 89, 223],
   [165, 265, 167, 266, 169, 253, 254, 303],
   [17, 224, 17, 225, 17, 202, 89, 90],
   [17, 293, 271, 304, 89, 305, 171, 172],
   [149, 173, 81, 151, 152, 153, 154, 155],
   [17, 156, 84, 162, 17, 158, 85, 164],
   [165, 166, 167, 168, 169, 170, 171, 306],
   [34, 173, 36, 174, 38, 175, 176, 307],
   [17, 308, 21, 309, 21, 310, 311, 177],
   [17, 93, 17, 17, 17, 312, 17, 313],
   [17, 93, 17, 21, 17, 94, 21, 314],
   [17, 93, 17, 315, 17, 94, 21, 316],
   [17, 93, 17, 21, 17, 94, 21, 314],
   [17, 178, 21, 179, 21, 180, 181, 182],
   [17, 183, 17, 84, 17, 51, 17, 85],
   [17, 17, 17, 184, 17, 17, 17, 132],
   [17, 17, 17, 17, 17, 17, 17, 185],
   [194, 195, 229, 87, 197, 198, 199, 90],
   [17, 50, 50, 238, 17, 119, 119, 317],
   [17, 17, 17, 210, 17, 62, 62, 188],
   [214, 124, 125, 126, 318, 128, 129, 130],
   [34, 173, 74, 174, 76, 175, 319, 177],
   [17, 226, 191, 84, 17, 51, 192, 89],
   [17, 226, 17, 84, 17, 51, 192, 89],
   [17, 206, 17, 207, 17, 158, 85, 193],
   [17, 226, 191, 84, 17, 51, 192, 89],
   [226, 195, 84, 87, 51, 198, 89, 90],
   [194, 228, 196, 87, 197, 198, 230, 223],
   [17, 226, 17, 84, 17, 51, 192, 89],
   [17, 86, 84, 87, 51, 198, 89, 223],
   [226, 195, 243, 87, 197, 198, 199, 90],
   [17, 17, 17, 84, 17, 17, 17, 89],
   [17, 200, 84, 201, 17, 202, 89, 231],
   [17, 17, 17, 17, 17, 17, 17, 89],
   [17, 224, 17, 225, 17, 202, 89, 203],
   [17, 183, 17, 84, 17, 51, 204, 85],
   [17, 183, 17, 84, 17, 51, 204, 85],
   [17, 17, 17, 17, 17, 17, 17, 17],
   [17, 17, 17, 17, 17, 17, 17, 85],
   [17, 50, 50, 208, 17, 119, 119, 121],
   [17, 17, 17, 142, 17, 119, 119, 209],
   [17, 17, 17, 17, 17, 17, 17, 62],
   [235, 236, 237, 238, 320, 240, 241, 242],
   [108, 256, 321, 252, 112, 253, 258, 259],
   [50, 116, 117, 213, 119, 120, 121, 273],
   [95, 276, 97, 98, 211, 100, 101, 234],
   [214, 282, 125, 126, 215, 128, 283, 281],
   [133, 134, 135, 168, 137, 170, 322, 292],
   [17, 141, 142, 143, 119, 144, 145, 217],
   [17, 17, 17, 17, 17, 17, 17, 218],
   [18, 91, 20, 81, 22, 82, 219, 92],
   [18, 91, 20, 81, 22, 82, 219, 92],
   [34, 173, 74, 174, 76, 175, 221, 307],
   [17, 178, 21, 179, 21, 180, 181, 222],
   [17, 224, 17, 225, 17, 202, 89, 223],
   [17, 17, 17, 17, 17, 17, 17, 17],
   [17, 17, 17, 17, 17, 17, 17, 89],
   [17, 226, 17, 84, 17, 51, 17, 89],
   [17, 17, 191, 50, 227, 17, 192, 119],
   [226, 228, 84, 87, 51, 198, 89, 223],
   [194, 228, 229, 87, 197, 198, 230, 223],
   [226, 228, 243, 87, 197, 198, 230, 223],
   [17, 224, 17, 225, 17, 202, 89, 231],
   [17, 17, 17, 184, 17, 17, 17, 132],
   [17, 17, 17, 17, 17, 17, 17, 132],
   [17, 224, 17, 244, 17, 233, 132, 234],
   [17, 226, 191, 184, 227, 51, 192, 132],
   [17, 226, 17, 184, 17, 51, 17, 132],
   [194, 228, 229, 201, 197, 198, 230, 231],
   [17, 50, 50, 238, 17, 119, 119, 242],
   [235, 236, 237, 238, 239, 240, 241, 242],
   [17, 17, 17, 84, 17, 51, 17, 132],
   [226, 228, 243, 87, 197, 198, 230, 231],
   [17, 17, 17, 142, 17, 119, 119, 242],
   [17, 226, 17, 84, 17, 51, 192, 89],
   [17, 17, 17, 17, 17, 17, 17, 132],
   [17, 17, 17, 184, 17, 17, 17, 323],
   [17, 93, 17, 21, 17, 94, 21, 246],
   [17, 17, 17, 142, 17, 119, 119, 247],
   [17, 17, 17, 17, 17, 17, 17, 106],
   [17, 17, 17, 17, 17, 17, 17, 106],
   [226, 228, 84, 87, 51, 198, 89, 223],
   [250, 251, 167, 266, 169, 253, 254, 303],
   [84, 289, 167, 252, 89, 290, 254, 259],
   [165, 265, 167, 266, 169, 253, 254, 324],
   [17, 224, 17, 225, 17, 202, 89, 223],
   [17, 270, 271, 325, 89, 290, 254, 255],
   [250, 256, 167, 266, 169, 253, 254, 324],
   [108, 256, 257, 266, 112, 253, 258, 324],
   [267, 256, 268, 266, 112, 253, 258, 324],
   [17, 270, 271, 325, 89, 290, 254, 259],
   [17, 200, 84, 201, 17, 202, 89, 231],
   [17, 200, 84, 201, 17, 202, 89, 231],
   [17, 224, 17, 225, 17, 202, 89, 231],
   [17, 224, 17, 225, 17, 202, 89, 231],
   [17, 270, 271, 272, 89, 262, 263, 264],
   [17, 86, 84, 87, 51, 198, 89, 223],
   [84, 289, 167, 266, 89, 290, 254, 324],
   [226, 228, 84, 87, 51, 198, 286, 223],
   [226, 228, 243, 87, 197, 198, 230, 223],
   [267, 251, 268, 266, 112, 253, 269, 303],
   [17, 224, 17, 326, 17, 312, 17, 327],
   [17, 17, 17, 17, 17, 17, 17, 89],
   [17, 224, 17, 225, 17, 202, 89, 231],
   [17, 274, 142, 275, 119, 120, 121, 273],
   [17, 17, 17, 17, 17, 17, 17, 119],
   [17, 224, 17, 297, 17, 298, 119, 328],
   [226, 228, 84, 201, 51, 198, 89, 231],
   [250, 256, 167, 252, 169, 253, 254, 259],
   [267, 256, 268, 266, 112, 253, 258, 259],
   [17, 50, 50, 238, 17, 119, 119, 242],
   [17, 17, 17, 142, 17, 119, 119, 242],
   [17, 274, 142, 285, 119, 280, 242, 281],
   [226, 276, 184, 98, 51, 100, 132, 234],
   [267, 256, 268, 284, 112, 113, 278, 264],
   [84, 289, 167, 266, 89, 290, 254, 259],
   [17, 224, 17, 297, 17, 298, 119, 329],
   [17, 226, 17, 84, 17, 51, 192, 89],
   [226, 195, 84, 87, 51, 198, 89, 90],
   [17, 293, 271, 304, 89, 305, 171, 288],
   [17, 200, 84, 87, 17, 202, 89, 223],
   [17, 224, 17, 225, 17, 202, 89, 223],
   [133, 134, 135, 168, 137, 170, 291, 306],
   [17, 293, 271, 304, 89, 305, 171, 292],
   [17, 224, 17, 326, 17, 312, 17, 327],
   [17, 224, 17, 225, 17, 202, 89, 203],
   [17, 224, 17, 225, 17, 202, 89, 203],
   [17, 224, 17, 225, 17, 202, 89, 203],
   [17, 17, 17, 17, 17, 17, 17, 119],
   [17, 17, 17, 17, 17, 17, 17, 119],
   [17, 17, 17, 142, 17, 119, 119, 145],
   [17, 93, 17, 21, 17, 94, 21, 83],
   [17, 93, 17, 315, 17, 94, 21, 330],
   [17, 200, 84, 302, 17, 202, 89, 223],
   [17, 270, 271, 325, 89, 290, 254, 303],
   [17, 224, 17, 225, 17, 202, 89, 90],
   [17, 224, 17, 225, 17, 202, 89, 90],
   [17, 293, 271, 304, 89, 305, 171, 306],
   [17, 308, 21, 309, 21, 310, 311, 307],
   [17, 93, 17, 17, 17, 312, 17, 313],
   [17, 93, 17, 21, 17, 94, 21, 92],
   [17, 93, 17, 315, 17, 94, 21, 331],
   [17, 93, 17, 21, 17, 94, 21, 92],
   [17, 17, 17, 17, 17, 17, 17, 17],
   [17, 17, 17, 17, 17, 17, 17, 21],
   [17, 93, 17, 21, 17, 94, 21, 314],
   [17, 17, 17, 17, 17, 17, 17, 21],
   [17, 93, 17, 21, 17, 94, 21, 314],
   [17, 17, 17, 142, 17, 119, 119, 317],
   [214, 282, 125, 126, 318, 128, 283, 281],
   [34, 173, 74, 174, 76, 175, 319, 307],
   [235, 236, 237, 238, 320, 240, 241, 242],
   [108, 256, 321, 266, 112, 253, 258, 324],
   [133, 134, 135, 168, 137, 170, 322, 306],
   [17, 17, 17, 17, 17, 17, 17, 323],
   [17, 270, 271, 325, 89, 290, 254, 324],
   [17, 224, 17, 225, 17, 202, 89, 223],
   [17, 17, 17, 17, 17, 17, 17, 17],
   [17, 17, 17, 17, 17, 17, 17, 89],
   [17, 17, 17, 142, 17, 119, 119, 121],
   [17, 17, 17, 142, 17, 119, 119, 242],
   [17, 93, 17, 21, 17, 94, 21, 83],
   [17, 93, 17, 21, 17, 94, 21, 92]]

def SL (i : ℕ) : List ℕ := SLT.getD i []

def M (i : ℕ) : ℕ := MT.getD i 0

def sg (i c : ℕ) : ℕ := (sgT.getD i []).getD c 0

theorem check_sg : ∀ i, i < 332 → ∀ c, c < 8 → sg i c < 332 := by decide +kernel

theorem check_M : ∀ i, i < 332 → maskOf (SL i) = M i := by decide +kernel

theorem check_lt : ∀ i, i < 332 → ∀ t ∈ SL i, t < 324 := by decide +kernel

theorem check_dm : ∀ i, i < 332 → ∀ c, c < 8 → dmL (SL i) c = M (sg i c) := by decide +kernel

/-- The set of states with number i. -/
def S (i : ℕ) (q : St) : Prop := (M i).testBit (enc q) = true

theorem S_iff (i : ℕ) (hi : i < 332) (t : ℕ) : (M i).testBit t = true ↔ t ∈ SL i := by
  rw [← check_M i hi, testBit_maskOf]

theorem delta_eq (i : ℕ) (hi : i < 332) (x : Row) :
    (fun q' => ∃ q, S i q ∧ Trans q x q') = S (sg i (encX x)) := by
  funext q'
  apply propext
  unfold S
  rw [← check_dm i hi (encX x) (encX_lt x), testBit_dmL]
  constructor
  · rintro ⟨q, hq, y, hok, rfl⟩
    refine ⟨enc q, (S_iff i hi _).1 hq, (testBit_imgC_aux _ _ _ _).2 ⟨encX y, List.mem_range.2 (encX_lt y), (code_ok q x y).1.1 hok, (code_ok q x y).2.symm⟩⟩
  · rintro ⟨t, ht, hI⟩
    obtain ⟨yc, hyc, hok, hst⟩ := (testBit_imgC_aux _ _ _ _).1 hI
    have htl := check_lt i hi t ht
    have hyl := List.mem_range.1 hyc
    refine ⟨dec t, ?_, decX yc, ?_, ?_⟩
    · rw [enc_dec t htl]; exact (S_iff i hi t).2 ht
    · rw [(code_ok _ _ _).1, enc_dec t htl, encX_decX yc hyl]; exact hok
    · apply enc_inj
      rw [(code_ok _ _ _).2, enc_dec t htl, encX_decX yc hyl]; exact hst.symm

/-- W at the reachable set number i. -/
noncomputable def cnt (m i : ℕ) : ℕ := W m (S i)

theorem cnt_succ (m i : ℕ) (hi : i < 332) : cnt (m + 1) i = ∑ b : Row, cnt m (sg i (encX b)) := by
  unfold cnt
  rw [W_succ]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [delta_eq i hi b]

theorem sum_row (f : Row → ℕ) : ∑ b : Row, f b = ∑ b0 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2, f ![b0, b1, b2] := by
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b0 _ => ?_)
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b1 _ => ?_)
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b2 _ => ?_)
  rw [Fintype.sum_unique]
  congr 1 <;> funext j <;> fin_cases j <;> rfl

/-- The class of each reachable set under the coarsest congruence, and a representative of each class. -/
def clsT : List ℕ :=
  [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 9, 10, 11, 5, 12, 6, 7, 13, 14, 15, 16, 2, 17, 18, 19, 20, 21, 22, 23, 24, 25, 18, 26, 27, 28, 29, 19, 30, 31, 32, 6, 33, 4, 7, 34, 10, 11, 5, 6, 7, 35, 36, 2, 37, 38, 10, 30, 39, 18, 40, 20, 11, 2, 4, 21, 23, 24, 25, 26, 27, 35, 36, 4, 29, 19, 30, 31, 6, 33, 4, 4, 35, 18, 20, 35, 2, 36, 30, 18, 2, 20, 15, 20, 41, 2, 42, 38, 10, 30, 43, 18, 40, 20, 15, 11, 18, 2, 20, 10, 44, 23, 45, 40, 32, 26, 46, 11, 11, 24, 2, 4, 4, 27, 21, 38, 23, 24, 25, 18, 26, 27, 30, 2, 47, 44, 40, 45, 40, 32, 26, 46, 2, 2, 48, 4, 4, 27, 15, 16, 15, 29, 30, 18, 32, 20, 33, 35, 30, 2, 20, 15, 17, 30, 19, 20, 36, 18, 30, 45, 18, 32, 20, 46, 29, 30, 32, 6, 33, 49, 20, 20, 20, 33, 34, 35, 2, 10, 11, 4, 25, 6, 37, 39, 20, 37, 38, 10, 39, 18, 40, 35, 30, 2, 20, 39, 39, 41, 2, 11, 4, 2, 43, 23, 24, 21, 25, 26, 27, 2, 19, 19, 6, 33, 20, 41, 2, 34, 50, 38, 10, 40, 20, 35, 2, 20, 42, 34, 10, 11, 43, 36, 40, 4, 39, 2, 35, 20, 4, 2, 2, 38, 44, 45, 32, 20, 46, 44, 23, 26, 46, 30, 30, 20, 20, 46, 18, 45, 47, 40, 26, 51, 2, 20, 27, 2, 48, 38, 44, 26, 11, 4, 27, 38, 26, 45, 48, 39, 38, 46, 30, 20, 26, 46, 51, 20, 20, 20, 2, 2, 4, 20, 20, 30, 46, 20, 20, 46, 33, 49, 20, 20, 20, 41, 2, 20, 2, 20, 4, 25, 6, 43, 23, 26, 2, 46, 20, 41, 2, 4, 4, 20, 20]

def repT : List ℕ :=
  [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 37, 38, 39, 41, 44, 50, 51, 53, 54, 57, 59, 93, 95, 99, 109, 111, 115, 133, 143, 178, 227, 270]

def nxT : List (List ℕ) :=
  [[1, 2, 3, 4, 5, 4, 6, 7],
   [8, 9, 10, 11, 5, 12, 6, 7],
   [13, 13, 13, 13, 13, 13, 13, 2],
   [14, 15, 16, 2, 17, 18, 19, 20],
   [13, 13, 13, 2, 13, 2, 2, 4],
   [21, 22, 23, 24, 25, 18, 26, 27],
   [28, 29, 19, 30, 31, 32, 6, 33],
   [13, 2, 2, 4, 2, 4, 4, 7],
   [8, 34, 10, 11, 5, 12, 6, 7],
   [13, 14, 13, 35, 13, 36, 13, 2],
   [37, 38, 10, 30, 39, 18, 40, 20],
   [13, 35, 35, 11, 13, 2, 2, 4],
   [13, 13, 13, 35, 13, 36, 2, 4],
   [13, 13, 13, 13, 13, 13, 13, 13],
   [13, 14, 13, 13, 13, 36, 13, 2],
   [14, 15, 13, 35, 36, 18, 2, 20],
   [13, 14, 13, 13, 13, 36, 16, 2],
   [13, 14, 13, 35, 13, 36, 16, 2],
   [13, 36, 35, 30, 36, 18, 2, 20],
   [14, 15, 16, 35, 17, 18, 19, 20],
   [13, 41, 13, 2, 13, 2, 2, 20],
   [42, 38, 10, 30, 43, 18, 40, 20],
   [14, 15, 35, 11, 36, 18, 2, 20],
   [10, 44, 23, 45, 40, 32, 26, 46],
   [35, 11, 11, 24, 2, 4, 4, 27],
   [21, 38, 23, 24, 25, 18, 26, 27],
   [47, 44, 40, 45, 40, 32, 26, 46],
   [13, 2, 2, 48, 2, 4, 4, 27],
   [14, 15, 13, 35, 36, 18, 16, 20],
   [15, 29, 35, 30, 18, 32, 20, 33],
   [13, 35, 35, 30, 13, 2, 2, 20],
   [14, 15, 17, 30, 17, 18, 19, 20],
   [36, 18, 30, 45, 18, 32, 20, 46],
   [13, 49, 2, 20, 2, 20, 20, 33],
   [13, 34, 13, 35, 13, 36, 13, 2],
   [13, 13, 13, 35, 13, 13, 13, 2],
   [13, 13, 13, 35, 13, 36, 13, 2],
   [13, 34, 37, 35, 13, 36, 39, 2],
   [34, 38, 35, 30, 36, 18, 2, 20],
   [13, 34, 13, 35, 13, 36, 39, 2],
   [34, 38, 39, 30, 39, 18, 40, 20],
   [13, 13, 13, 13, 13, 13, 13, 13],
   [13, 34, 37, 35, 50, 36, 39, 2],
   [42, 34, 10, 11, 43, 36, 40, 4],
   [38, 44, 30, 45, 18, 32, 20, 46],
   [35, 30, 30, 45, 2, 20, 20, 46],
   [13, 51, 2, 20, 2, 20, 20, 46],
   [34, 38, 35, 30, 36, 18, 39, 20],
   [13, 41, 13, 2, 13, 2, 2, 4],
   [13, 41, 13, 13, 13, 41, 13, 2],
   [13, 13, 37, 35, 50, 13, 39, 2],
   [13, 41, 13, 41, 13, 41, 13, 2]]

def cls (i : ℕ) : ℕ := clsT.getD i 0

def repOf (k : ℕ) : ℕ := repT.getD k 0

def nx (k c : ℕ) : ℕ := (nxT.getD k []).getD c 0

theorem C1 : ∀ i, i < 332 → cls i < 52 := by decide +kernel

theorem C2 : ∀ k, k < 52 → repOf k < 332 := by decide +kernel

theorem C3 : ∀ i, i < 332 → ∀ c, c < 8 → cls (sg i c) = cls (sg (repOf (cls i)) c) := by decide +kernel

theorem C4 : ∀ i, i < 332 → (SL i ≠ [] ↔ SL (repOf (cls i)) ≠ []) := by decide +kernel

theorem C5 : ∀ k, k < 52 → ∀ c, c < 8 → nx k c = cls (sg (repOf k) c) := by decide +kernel

theorem C6 : ∀ k, k < 52 → ∀ c, c < 8 → nx k c < 52 := by decide +kernel

theorem ex_iff (i : ℕ) (hi : i < 332) : (∃ q, S i q) ↔ SL i ≠ [] := by
  constructor
  · rintro ⟨q, hq⟩ h
    have := (S_iff i hi _).1 hq
    rw [h] at this; simp at this
  · intro h
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ h
    refine ⟨dec t, ?_⟩
    unfold S
    rw [enc_dec t (check_lt i hi t ht)]; exact (S_iff i hi t).2 ht

theorem cnt_cls (m : ℕ) : ∀ i, i < 332 → cnt m i = cnt m (repOf (cls i)) := by
  induction m with
  | zero =>
    intro i hi
    have hk := C2 _ (C1 i hi)
    unfold cnt
    rw [W_zero, W_zero]
    have e : (∃ q, S i q) ↔ (∃ q, S (repOf (cls i)) q) := by
      rw [ex_iff i hi, ex_iff _ hk]; exact C4 i hi
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (e.1 h1) h2
    · exact absurd (e.2 h2) h1
    · rfl
  | succ m ih =>
    intro i hi
    have hk := C2 _ (C1 i hi)
    rw [cnt_succ m i hi, cnt_succ m _ hk]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih _ (check_sg i hi _ (encX_lt b)), ih _ (check_sg _ hk _ (encX_lt b)), C3 i hi _ (encX_lt b)]

/-- The tables of cnt at the class representatives, at the first levels. -/
def tb : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [8, 8, 1, 8, 4, 8, 8, 7, 8, 4, 8, 6, 4, 0, 3, 7, 4, 5, 7, 8, 5, 8, 8, 8, 8, 8, 8, 7, 7, 8, 6, 8, 8, 7, 4, 2, 3, 6, 8, 5, 8, 0, 7, 8, 8, 8, 7, 8, 5, 3, 5, 4],
   [48, 53, 1, 40, 7, 62, 60, 22, 53, 9, 53, 16, 10, 0, 7, 28, 11, 13, 27, 41, 8, 57, 34, 63, 38, 62, 63, 23, 31, 50, 17, 46, 51, 27, 10, 3, 6, 21, 36, 15, 48, 0, 26, 48, 57, 40, 28, 40, 7, 1, 19, 1],
   [252, 285, 1, 136, 10, 367, 323, 46, 286, 17, 225, 31, 17, 0, 14, 80, 25, 28, 68, 138, 11, 263, 96, 403, 111, 369, 375, 47, 90, 211, 33, 154, 204, 54, 20, 4, 10, 56, 108, 35, 176, 0, 75, 214, 264, 122, 55, 122, 10, 1, 59, 1],
   [1178, 1312, 1, 365, 13, 1732, 1207, 79, 1315, 29, 712, 51, 25, 0, 25, 188, 50, 54, 137, 368, 14, 910, 219, 1824, 245, 1744, 1494, 80, 212, 665, 54, 400, 571, 90, 35, 5, 15, 126, 255, 70, 486, 0, 185, 761, 865, 270, 91, 289, 13, 1, 155, 1],
   [4722, 5150, 1, 837, 16, 6653, 3567, 121, 5156, 46, 1854, 76, 34, 0, 41, 385, 91, 96, 241, 841, 17, 2604, 436, 6313, 459, 6689, 4552, 122, 434, 1724, 80, 894, 1289, 135, 56, 6, 21, 252, 516, 126, 1121, 0, 407, 2258, 2257, 503, 136, 585, 16, 1, 357, 1],
   [16361, 17507, 1, 1713, 19, 21416, 8964, 172, 17517, 69, 4207, 106, 44, 0, 63, 712, 154, 160, 387, 1718, 20, 6494, 788, 18025, 772, 21496, 11564, 173, 802, 3877, 111, 1797, 2528, 189, 84, 7, 28, 462, 938, 210, 2283, 0, 819, 5809, 5039, 840, 190, 1063, 19, 1, 742, 1],
   [49811, 52495, 1, 3215, 22, 59699, 19986, 232, 52510, 99, 8618, 141, 55, 0, 92, 1218, 246, 253, 582, 3221, 23, 14574, 1324, 44676, 1203, 59849, 25790, 233, 1371, 7831, 147, 3331, 4491, 252, 120, 8, 36, 792, 1576, 330, 4243, 0, 1534, 13355, 10053, 1300, 253, 1785, 22, 1, 1422, 1],
   [135672, 141340, 1, 5636, 25, 148231, 40630, 301, 141361, 137, 16311, 181, 67, 0, 129, 1960, 375, 383, 833, 5643, 26, 30078, 2101, 99424, 1771, 148483, 52158, 302, 2205, 14552, 188, 5789, 7414, 324, 165, 9, 45, 1287, 2493, 495, 7351, 0, 2709, 28069, 18425, 1902, 325, 2822, 25, 1, 2553, 1],
   [336189, 347219, 1, 9350, 28, 335150, 76745, 379, 347247, 184, 28984, 226, 80, 0, 175, 3003, 550, 559, 1147, 9358, 29, 57980, 3184, 203310, 2495, 335542, 97748, 380, 3377, 25306, 234, 9545, 11566, 405, 220, 10, 55, 2002, 3760, 715, 12046, 0, 4555, 54856, 31606, 2665, 406, 4254, 28, 1, 4345, 1],
   [768900, 788995, 1, 14822, 31, 701786, 136536, 466, 789031, 241, 48917, 276, 94, 0, 231, 4420, 781, 791, 1531, 14831, 32, 105611, 4646, 388331, 3394, 702362, 172337, 467, 4969, 41700, 285, 15064, 17249, 495, 286, 11, 66, 3003, 5456, 1001, 18866, 0, 7348, 100970, 51413, 3608, 496, 6170, 31, 1, 7073, 1],
   [1642668, 1677347, 1, 22618, 34, 1378679, 231129, 562, 1677392, 309, 79091, 331, 109, 0, 298, 6292, 1079, 1090, 1992, 22628, 35, 183405, 6568, 701217, 4487, 1379489, 289005, 563, 7072, 65723, 341, 22912, 24798, 594, 364, 12, 78, 4368, 7668, 1365, 28458, 0, 11441, 176760, 80070, 4750, 595, 8668, 34, 1, 11089, 1],
   [3310404, 3367602, 1, 33415, 37, 2566726, 375197, 667, 3367657, 389, 123318, 391, 125, 0, 377, 8708, 1456, 1468, 2537, 33426, 38, 305786, 9039, 1207984, 5793, 2567826, 464802, 668, 9786, 99787, 402, 33766, 34581, 702, 455, 13, 91, 6188, 10491, 1820, 41588, 0, 17277, 296557, 120249, 6110, 703, 11855, 37, 1, 16835, 1]]

def look (m k : ℕ) : ℕ := (tb.getD m []).getD k 0

def CT (m : ℕ) : Prop := ∀ k, k < 52 → cnt m (repOf k) = look m k

theorem ct0_check : ∀ k, k < 52 → (SL (repOf k) ≠ [] ↔ look 0 k = 1) := by decide +kernel

theorem look0 : ∀ k, k < 52 → look 0 k ≤ 1 := by decide +kernel

theorem CT0 : CT 0 := by
  intro k hk
  have hr := C2 k hk
  unfold cnt
  rw [W_zero]
  split_ifs with h
  · exact ((ct0_check k hk).1 ((ex_iff _ hr).1 h)).symm
  · have h1 : look 0 k ≠ 1 := fun h1 => h ((ex_iff _ hr).2 ((ct0_check k hk).2 h1))
    have := look0 k hk
    omega

theorem tstep (m : ℕ) (hm : ∀ k, k < 52 → look (m + 1) k = ∑ b0 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2, look m (nx k (encX ![b0, b1, b2])))
    (h : CT m) : CT (m + 1) := by
  intro k hk
  have hr := C2 k hk
  rw [cnt_succ m _ hr, hm k hk, ← sum_row (fun b => look m (nx k (encX b)))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cnt_cls m _ (check_sg _ hr _ (encX_lt b)), ← C5 k hk _ (encX_lt b)]
  exact h _ (C6 k hk _ (encX_lt b))

theorem CT1 : CT 1 := tstep 0 (by decide +kernel) CT0

theorem CT2 : CT 2 := tstep 1 (by decide +kernel) CT1

theorem CT3 : CT 3 := tstep 2 (by decide +kernel) CT2

theorem CT4 : CT 4 := tstep 3 (by decide +kernel) CT3

theorem CT5 : CT 5 := tstep 4 (by decide +kernel) CT4

theorem CT6 : CT 6 := tstep 5 (by decide +kernel) CT5

theorem CT7 : CT 7 := tstep 6 (by decide +kernel) CT6

theorem CT8 : CT 8 := tstep 7 (by decide +kernel) CT7

theorem CT9 : CT 9 := tstep 8 (by decide +kernel) CT8

theorem CT10 : CT 10 := tstep 9 (by decide +kernel) CT9

theorem CT11 : CT 11 := tstep 10 (by decide +kernel) CT10

theorem CT12 : CT 12 := tstep 11 (by decide +kernel) CT11

theorem rec_base : ∀ k, k < 52 → look 12 k + 45 * look 10 k + 210 * look 8 k + 210 * look 6 k + 45 * look 4 k + look 2 k = 10 * look 11 k + 120 * look 9 k + 252 * look 7 k + 120 * look 5 k + 10 * look 3 k := by decide +kernel

theorem crec (m : ℕ) : ∀ k, k < 52 → cnt (m + 12) (repOf k) + 45 * cnt (m + 10) (repOf k) + 210 * cnt (m + 8) (repOf k) + 210 * cnt (m + 6) (repOf k) + 45 * cnt (m + 4) (repOf k) + cnt (m + 2) (repOf k) = 10 * cnt (m + 11) (repOf k) + 120 * cnt (m + 9) (repOf k) + 252 * cnt (m + 7) (repOf k) + 120 * cnt (m + 5) (repOf k) + 10 * cnt (m + 3) (repOf k) := by
  induction m with
  | zero =>
    intro k hk
    simp only [Nat.zero_add]
    rw [CT2 k hk, CT3 k hk, CT4 k hk, CT5 k hk, CT6 k hk, CT7 k hk, CT8 k hk, CT9 k hk, CT10 k hk, CT11 k hk, CT12 k hk]
    exact rec_base k hk
  | succ m ih =>
    intro k hk
    have hr := C2 k hk
    rw [show m + 1 + 2 = m + 2 + 1 from by omega, show m + 1 + 3 = m + 3 + 1 from by omega, show m + 1 + 4 = m + 4 + 1 from by omega, show m + 1 + 5 = m + 5 + 1 from by omega, show m + 1 + 6 = m + 6 + 1 from by omega, show m + 1 + 7 = m + 7 + 1 from by omega, show m + 1 + 8 = m + 8 + 1 from by omega, show m + 1 + 9 = m + 9 + 1 from by omega, show m + 1 + 10 = m + 10 + 1 from by omega, show m + 1 + 11 = m + 11 + 1 from by omega, show m + 1 + 12 = m + 12 + 1 from by omega]
    simp only [cnt_succ _ _ hr, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ∀ j, cnt j (sg (repOf k) (encX b)) = cnt j (repOf (nx k (encX b))) := fun j => by
      rw [cnt_cls j _ (check_sg _ hr _ (encX_lt b)), C5 k hk _ (encX_lt b)]
    simp only [e]
    exact ih _ (C6 k hk _ (encX_lt b))

theorem S0_eq : (fun q => q = q0) = S 0 := by
  funext q
  apply propext
  revert q
  refine forall_st ?_
  unfold S
  decide +kernel

theorem a_cnt (n : ℕ) (hn : 1 ≤ n) : a n = cnt n (repOf (cls 0)) := by
  rw [a_W n hn, S0_eq, ← cnt_cls n 0 (by norm_num)]; rfl

theorem k0 : cls 0 < 52 := C1 0 (by norm_num)

theorem val1 : a 1 = 8 := by rw [a_cnt 1 (by norm_num), CT1 _ k0]; rfl

theorem val2 : a 2 = 48 := by rw [a_cnt 2 (by norm_num), CT2 _ k0]; rfl

theorem val3 : a 3 = 252 := by rw [a_cnt 3 (by norm_num), CT3 _ k0]; rfl

theorem val4 : a 4 = 1178 := by rw [a_cnt 4 (by norm_num), CT4 _ k0]; rfl

theorem val5 : a 5 = 4722 := by rw [a_cnt 5 (by norm_num), CT5 _ k0]; rfl

theorem val6 : a 6 = 16361 := by rw [a_cnt 6 (by norm_num), CT6 _ k0]; rfl

theorem val7 : a 7 = 49811 := by rw [a_cnt 7 (by norm_num), CT7 _ k0]; rfl

theorem val8 : a 8 = 135672 := by rw [a_cnt 8 (by norm_num), CT8 _ k0]; rfl

theorem val9 : a 9 = 336189 := by rw [a_cnt 9 (by norm_num), CT9 _ k0]; rfl

theorem val10 : a 10 = 768900 := by rw [a_cnt 10 (by norm_num), CT10 _ k0]; rfl

theorem val11 : a 11 = 1642668 := by rw [a_cnt 11 (by norm_num), CT11 _ k0]; rfl

theorem val12 : a 12 = 3310404 := by rw [a_cnt 12 (by norm_num), CT12 _ k0]; rfl

theorem val0 : a 0 = 0 := rfl

theorem recurrence (n : ℕ) (hn : 11 < n) : (a n : ℤ) = 10 * (a (n - 1) : ℤ) - 45 * (a (n - 2) : ℤ) + 120 * (a (n - 3) : ℤ) - 210 * (a (n - 4) : ℤ) + 252 * (a (n - 5) : ℤ) - 210 * (a (n - 6) : ℤ) + 120 * (a (n - 7) : ℤ) - 45 * (a (n - 8) : ℤ) + 10 * (a (n - 9) : ℤ) - (a (n - 10) : ℤ) := by
  rcases Nat.lt_or_ge n 12 with h | h
  · omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    have hc := crec m _ k0
    simp only [show m + 12 - 1 = m + 11 from by omega, show m + 12 - 2 = m + 10 from by omega, show m + 12 - 3 = m + 9 from by omega, show m + 12 - 4 = m + 8 from by omega, show m + 12 - 5 = m + 7 from by omega, show m + 12 - 6 = m + 6 from by omega, show m + 12 - 7 = m + 5 from by omega, show m + 12 - 8 = m + 4 from by omega, show m + 12 - 9 = m + 3 from by omega, show m + 12 - 10 = m + 2 from by omega]
    rw [a_cnt (m + 12) (by omega), a_cnt (m + 11) (by omega), a_cnt (m + 10) (by omega), a_cnt (m + 9) (by omega), a_cnt (m + 8) (by omega), a_cnt (m + 7) (by omega), a_cnt (m + 6) (by omega), a_cnt (m + 5) (by omega), a_cnt (m + 4) (by omega), a_cnt (m + 3) (by omega), a_cnt (m + 2) (by omega)]
    have hz := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at hz
    linarith

theorem gf :
    (PowerSeries.mk fun n => (a n : ℚ)) * (1 - PowerSeries.X) ^ 10 =
      PowerSeries.X * (8 - 32 * PowerSeries.X + 132 * PowerSeries.X ^ 2 - 142 * PowerSeries.X ^ 3 + 202 * PowerSeries.X ^ 4 - 25 * PowerSeries.X ^ 5 - 165 * PowerSeries.X ^ 6 + 163 * PowerSeries.X ^ 7 - 72 * PowerSeries.X ^ 8 + 16 * PowerSeries.X ^ 9 - PowerSeries.X ^ 10) := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * (1 - X) ^ 10 = A - C (10 : ℚ) * (A * X ^ 1) + C (45 : ℚ) * (A * X ^ 2) - C (120 : ℚ) * (A * X ^ 3) + C (210 : ℚ) * (A * X ^ 4) - C (252 : ℚ) * (A * X ^ 5) + C (210 : ℚ) * (A * X ^ 6) - C (120 : ℚ) * (A * X ^ 7) + C (45 : ℚ) * (A * X ^ 8) - C (10 : ℚ) * (A * X ^ 9) + (A * X ^ 10) := by
    simp only [map_ofNat]; ring
  have e2 : (PowerSeries.X * (8 - 32 * PowerSeries.X + 132 * PowerSeries.X ^ 2 - 142 * PowerSeries.X ^ 3 + 202 * PowerSeries.X ^ 4 - 25 * PowerSeries.X ^ 5 - 165 * PowerSeries.X ^ 6 + 163 * PowerSeries.X ^ 7 - 72 * PowerSeries.X ^ 8 + 16 * PowerSeries.X ^ 9 - PowerSeries.X ^ 10) : ℚ⟦X⟧) = X ^ 1 * C (8 : ℚ) - X ^ 2 * C (32 : ℚ) + X ^ 3 * C (132 : ℚ) - X ^ 4 * C (142 : ℚ) + X ^ 5 * C (202 : ℚ) - X ^ 6 * C (25 : ℚ) - X ^ 7 * C (165 : ℚ) + X ^ 8 * C (163 : ℚ) - X ^ 9 * C (72 : ℚ) + X ^ 10 * C (16 : ℚ) - X ^ 11 * C (1 : ℚ) := by
    simp only [map_ofNat, map_one]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = (a k : ℚ) := fun k => by rw [hA, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 12 with hn | hn
  · interval_cases n <;> norm_num [val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 12 := ⟨n - 12, by omega⟩
    have hr := recurrence (q + 12) (by omega)
    simp only [show q + 12 - 1 = q + 11 by omega, show q + 12 - 2 = q + 10 by omega, show q + 12 - 3 = q + 9 by omega, show q + 12 - 4 = q + 8 by omega, show q + 12 - 5 = q + 7 by omega, show q + 12 - 6 = q + 6 by omega, show q + 12 - 7 = q + 5 by omega, show q + 12 - 8 = q + 4 by omega, show q + 12 - 9 = q + 3 by omega, show q + 12 - 10 = q + 2 by omega] at hr ⊢
    simp only [show 1 ≤ q + 12 by omega, show 2 ≤ q + 12 by omega, show 3 ≤ q + 12 by omega, show 4 ≤ q + 12 by omega, show 5 ≤ q + 12 by omega, show 6 ≤ q + 12 by omega, show 7 ≤ q + 12 by omega, show 8 ≤ q + 12 by omega, show 9 ≤ q + 12 by omega, show 10 ≤ q + 12 by omega, show ¬ q + 12 = 0 by omega, show ¬ q + 12 = 1 by omega, show ¬ q + 12 = 2 by omega, show ¬ q + 12 = 3 by omega, show ¬ q + 12 = 4 by omega, show ¬ q + 12 = 5 by omega, show ¬ q + 12 = 6 by omega, show ¬ q + 12 = 7 by omega, show ¬ q + 12 = 8 by omega, show ¬ q + 12 = 9 by omega, show ¬ q + 12 = 10 by omega, show ¬ q + 12 = 11 by omega, if_true, if_false]
    have hq : ((a (q + 12) : ℤ) : ℚ) = _ := congrArg (Int.cast : ℤ → ℚ) hr
    push_cast at hq
    rw [hq]
    ring

theorem conjecture :
    (PowerSeries.mk fun n => (a n : ℚ)) * (1 - PowerSeries.X) ^ 10 =
      PowerSeries.X * (8 - 32 * PowerSeries.X + 132 * PowerSeries.X ^ 2 - 142 * PowerSeries.X ^ 3 + 202 * PowerSeries.X ^ 4 - 25 * PowerSeries.X ^ 5 - 165 * PowerSeries.X ^ 6 + 163 * PowerSeries.X ^ 7 - 72 * PowerSeries.X ^ 8 + 16 * PowerSeries.X ^ 9 - PowerSeries.X ^ 10) ∧
    ∀ n : ℕ, 11 < n → (a n : ℤ) = 10 * (a (n - 1) : ℤ) - 45 * (a (n - 2) : ℤ) + 120 * (a (n - 3) : ℤ) - 210 * (a (n - 4) : ℤ) + 252 * (a (n - 5) : ℤ) - 210 * (a (n - 6) : ℤ) + 120 * (a (n - 7) : ℤ) - 45 * (a (n - 8) : ℤ) + 10 * (a (n - 9) : ℤ) - (a (n - 10) : ℤ) :=
  ⟨gf, recurrence⟩


theorem ones_eq {n : ℕ} (C : Fin n → Fin 3 → Fin 2) :
    OMA.S_oeis_a225977.ones C = ∑ r : Fin n, ∑ c : Fin 3, (C r c).1 := by
  unfold OMA.S_oeis_a225977.ones
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
  generalize C r c = v
  fin_cases v <;> rfl

theorem lexCol_iff {n : ℕ} (f g : Fin n → ℕ) : Q3.lexCol n f g ↔ toLex f ≤ toLex g := by
  rw [toLex_le_iff_exists]; rfl

theorem sorted_iff {n : ℕ} (S : Fin n → Fin 3 → ℕ) :
    OMA.S_oeis_a225977.Sorted S ↔ Q3.isLexValid n S := by
  unfold OMA.S_oeis_a225977.Sorted Q3.isLexValid
  rw [monotone_fin_iff, monotone_fin3, lexCol_iff, lexCol_iff]
  simp only [toLex3_le, Q3.lexRow3]
  refine and_congr ⟨fun h r => h _ _ rfl, fun h i j hij => ?_⟩ Iff.rfl
  have := h ⟨i.1, by omega⟩
  have e1 : (⟨i.1, by omega⟩ : Fin n) = i := rfl
  have e2 : (⟨i.1 + 1, by omega⟩ : Fin n) = j := Fin.ext hij.symm
  simpa only [e1, e2] using this

theorem bridge (n : ℕ) (hn : 1 ≤ n) : OMA.S_oeis_a225977.a n = Q3.a n := by
  classical
  unfold OMA.S_oeis_a225977.a Q3.a
  rw [if_neg (by omega), ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun B => by
    simp only [Q3.isValid, ones_eq, sorted_iff]))

theorem polyM : ∀ m : ℕ, (Q3.a (m + 2) : ℚ) = (1 / 4320) * ((m + 2 : ℕ) : ℚ) ^ 9 + (23 / 6720) * ((m + 2 : ℕ) : ℚ) ^ 8 + (5 / 336) * ((m + 2 : ℕ) : ℚ) ^ 7 - (1 / 288) * ((m + 2 : ℕ) : ℚ) ^ 6 + (659 / 1440) * ((m + 2 : ℕ) : ℚ) ^ 5 + (443 / 2880) * ((m + 2 : ℕ) : ℚ) ^ 4 + (80 / 27) * ((m + 2 : ℕ) : ℚ) ^ 3 - (6203 / 1008) * ((m + 2 : ℕ) : ℚ) ^ 2 + (2459 / 140) * ((m + 2 : ℕ) : ℚ) - 6
  | 0 => by rw [val2]; norm_num
  | 1 => by rw [val3]; norm_num
  | 2 => by rw [val4]; norm_num
  | 3 => by rw [val5]; norm_num
  | 4 => by rw [val6]; norm_num
  | 5 => by rw [val7]; norm_num
  | 6 => by rw [val8]; norm_num
  | 7 => by rw [val9]; norm_num
  | 8 => by rw [val10]; norm_num
  | 9 => by rw [val11]; norm_num
  | m + 10 => by
    have h := recurrence (m + 10 + 2) (by omega)
    have e1 : m + 10 + 2 - 1 = m + 9 + 2 := by omega
    have e2 : m + 10 + 2 - 2 = m + 8 + 2 := by omega
    have e3 : m + 10 + 2 - 3 = m + 7 + 2 := by omega
    have e4 : m + 10 + 2 - 4 = m + 6 + 2 := by omega
    have e5 : m + 10 + 2 - 5 = m + 5 + 2 := by omega
    have e6 : m + 10 + 2 - 6 = m + 4 + 2 := by omega
    have e7 : m + 10 + 2 - 7 = m + 3 + 2 := by omega
    have e8 : m + 10 + 2 - 8 = m + 2 + 2 := by omega
    have e9 : m + 10 + 2 - 9 = m + 1 + 2 := by omega
    have e10 : m + 10 + 2 - 10 = m + 2 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at h
    have hq : (Q3.a (m + 10 + 2) : ℚ) = 10 * Q3.a (m + 9 + 2) - 45 * Q3.a (m + 8 + 2) + 120 * Q3.a (m + 7 + 2) - 210 * Q3.a (m + 6 + 2) + 252 * Q3.a (m + 5 + 2) - 210 * Q3.a (m + 4 + 2) + 120 * Q3.a (m + 3 + 2) - 45 * Q3.a (m + 2 + 2) + 10 * Q3.a (m + 1 + 2) - Q3.a (m + 2) := by exact_mod_cast h
    rw [hq, polyM (m + 9), polyM (m + 8), polyM (m + 7), polyM (m + 6), polyM (m + 5), polyM (m + 4), polyM (m + 3), polyM (m + 2), polyM (m + 1), polyM m]
    push_cast
    ring

end OMA.P_oeis_a225977

open OMA.P_oeis_a225977 in
theorem OMA.solution : type_of% @OMA.S_oeis_a225977.main := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [bridge _ (by omega)]
    exact polyM m
  · have hf : (fun n => if n = 0 then (0 : ℚ) else (OMA.S_oeis_a225977.a n : ℚ)) =
        fun n => (Q3.a n : ℚ) := by
      funext n
      by_cases h : n = 0
      · subst h; simp [val0]
      · rw [if_neg h, bridge n (by omega)]
    rw [hf]
    exact gf
  · have e : ∀ k, k ≤ 10 → OMA.S_oeis_a225977.a (n - k) = Q3.a (n - k) :=
      fun k hk => bridge _ (by omega)
    rw [bridge n (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
      e 5 (by omega), e 6 (by omega), e 7 (by omega), e 8 (by omega), e 9 (by omega),
      e 10 (by omega)]
    exact recurrence n hn
