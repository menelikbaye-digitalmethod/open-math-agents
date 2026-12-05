import OMAStatements.S_oeis_a202457

namespace OMA.S_oeis_a202457

open PowerSeries





/-- The 11 good rows. -/
def R : Fin 11 → Fin 6 → Bool :=
  ![![false, false, false, false, false, false],
    ![false, false, false, false, false, true],
    ![false, false, false, false, true, false],
    ![false, false, false, false, true, true],
    ![false, false, false, true, false, false],
    ![false, false, false, true, false, true],
    ![false, false, false, true, true, false],
    ![false, false, false, true, true, true],
    ![false, false, true, true, true, true],
    ![false, true, true, true, true, true],
    ![true, true, true, true, true, true]]

lemma rowR : ∀ r : Fin 6 → Bool, windowsOK (List.ofFn r) = true ↔ ∃ c, R c = r := by
  decide +kernel

lemma R_inj : Function.Injective R := by
  decide +kernel

/-- The column condition on four consecutive rows. -/
def step4 (r0 r1 r2 r3 : Fin 6 → Bool) : Bool :=
  decide (∀ j, win (r0 j) (r1 j) (r2 j) ≤ win (r1 j) (r2 j) (r3 j))

/-- The column condition along a list of rows. -/
def chain : List (Fin 6 → Bool) → Bool
  | r0 :: r1 :: r2 :: r3 :: rest => step4 r0 r1 r2 r3 && chain (r1 :: r2 :: r3 :: rest)
  | _ => true

theorem windows_map : ∀ l : List (Fin 6 → Bool),
    (∀ j, windowsOK (l.map fun r => r j) = true) ↔ chain l = true
  | r0 :: r1 :: r2 :: r3 :: rest => by
    have ih := windows_map (r1 :: r2 :: r3 :: rest)
    simp only [List.map_cons] at ih ⊢
    simp only [windowsOK, chain, step4, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    rw [← ih]
    constructor
    · intro h
      exact ⟨fun j => (h j).1, fun j => (h j).2⟩
    · rintro ⟨h1, h2⟩ j
      exact ⟨h1 j, h2 j⟩
  | [] => by simp [windowsOK, chain]
  | [_] => by simp [windowsOK, chain]
  | [_, _] => by simp [windowsOK, chain]
  | [_, _, _] => by simp [windowsOK, chain]

theorem good_iff {r : ℕ} (x : Fin r → Fin 6 → Bool) :
    good x = true ↔ (∀ i, ∃ c, R c = x i) ∧ chain (List.ofFn x) = true := by
  unfold good
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ← windows_map]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (rowR (x i)).1 (h1 i), fun j => ?_⟩
    rw [List.map_ofFn]
    exact h2 j
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (rowR (x i)).2 (h1 i), fun j => ?_⟩
    have := h2 j
    rwa [List.map_ofFn] at this

/-- The column condition on codes of rows. -/
def step4C (a b c d : Fin 11) : Bool := step4 (R a) (R b) (R c) (R d)

/-- The column condition along a list of codes. -/
def chainC : List (Fin 11) → Bool
  | a :: b :: c :: d :: rest => step4C a b c d && chainC (b :: c :: d :: rest)
  | _ => true

theorem chain_map : ∀ l : List (Fin 11), chain (l.map R) = chainC l
  | a :: b :: c :: d :: rest => by
    simp only [List.map_cons, chain, chainC, step4C]
    rw [← List.map_cons, ← List.map_cons, ← List.map_cons, chain_map (b :: c :: d :: rest)]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl

/-- The count over codes of rows. -/
theorem a_codes (n : ℕ) :
    a n = (Finset.univ.filter fun y : Fin (n + 2) → Fin 11 => chainC (List.ofFn y) = true).card := by
  symm
  unfold a
  apply Finset.card_bij (fun y _ => fun i => R (y i))
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [good_iff]
    refine ⟨fun i => ⟨y i, rfl⟩, ?_⟩
    rw [show List.ofFn (fun i => R (y i)) = (List.ofFn y).map R by rw [List.map_ofFn]; rfl, chain_map]
    exact hy
  · intro y₁ _ y₂ _ h
    funext i
    exact R_inj (congrFun h i)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [good_iff] at hx
    obtain ⟨h1, h2⟩ := hx
    choose y hy using h1
    refine ⟨y, ?_, funext hy⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← chain_map, show (List.ofFn y).map R = List.ofFn x by rw [List.map_ofFn]; exact congrArg _ (funext hy)]
    exact h2

theorem sum_cons (m : ℕ) (f : List (Fin 11) → ℕ) :
    ∑ x : Fin (m + 1) → Fin 11, f (List.ofFn x) = ∑ c : Fin 11, ∑ y : Fin m → Fin 11, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => Fin 11).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ]

/-- The continuations by m rows of the column condition from the rows a, b, c. -/
def G (a b c : Fin 11) (m : ℕ) : ℕ :=
  ∑ y : Fin m → Fin 11, if chainC (a :: b :: c :: List.ofFn y) = true then 1 else 0

theorem G_zero (a b c : Fin 11) : G a b c 0 = 1 := by
  simp [G, chainC]

theorem G_succ (a b c : Fin 11) (m : ℕ) :
    G a b c (m + 1) = ∑ d : Fin 11, if step4C a b c d = true then G b c d m else 0 := by
  unfold G
  rw [sum_cons m (fun l => if chainC (a :: b :: c :: l) = true then 1 else 0)]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : step4C a b c d = true
  · rw [if_pos hd]
    apply Finset.sum_congr rfl
    intro y _
    simp only [chainC, hd, Bool.true_and]
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro y _
    have hd' := Bool.eq_false_iff.mpr hd
    simp [chainC, hd']

/-- The total count over the first three rows. -/
def T (m : ℕ) : ℕ := ∑ a : Fin 11, ∑ b : Fin 11, ∑ c : Fin 11, G a b c m

theorem a_T (m : ℕ) : a (m + 1) = T m := by
  rw [a_codes, Finset.card_filter]
  rw [show m + 1 + 2 = (m + 2) + 1 from rfl, sum_cons (m + 2) (fun l => if chainC l = true then 1 else 0)]
  unfold T G
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_cons (m + 1) (fun l => if chainC (a :: l) = true then 1 else 0)]
  apply Finset.sum_congr rfl
  intro b _
  rw [sum_cons m (fun l => if chainC (a :: b :: l) = true then 1 else 0)]

/-- A window comparison: the first bit forces the other three. -/
lemma win_le (b0 b1 b2 b3 : Bool) :
    win b0 b1 b2 ≤ win b1 b2 b3 ↔ (b0 = true → b1 = true ∧ b2 = true ∧ b3 = true) := by
  revert b0 b1 b2 b3
  decide

/-- The 1-set of row a lies in that of row b. -/
def subT (a b : Fin 11) : Bool := (([[true, true, true, true, true, true, true, true, true, true, true], [false, true, false, true, false, true, false, true, true, true, true], [false, false, true, true, false, false, true, true, true, true, true], [false, false, false, true, false, false, false, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, true, false, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, true]] : List (List Bool)).getD a.val []).getD b.val false

lemma subT_eq : ∀ a b : Fin 11, subT a b = decide (∀ j, R a j = true → R b j = true) := by
  decide +kernel

lemma step4C_eq (a b c d : Fin 11) : step4C a b c d = (subT a b && subT a c && subT a d) := by
  rw [subT_eq, subT_eq, subT_eq]
  unfold step4C step4
  simp only [win_le]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2.1⟩, fun j hj => (h j hj).2.2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩ j hj
    exact ⟨h1 j hj, h2 j hj, h3 j hj⟩

/-- A table lookup. -/
def look (t : List (List (List ℕ))) (a b c : Fin 11) : ℕ := ((t.getD a.val []).getD b.val []).getD c.val 0

/-- The table of G_1. -/
def t1 : List (List (List ℕ)) :=
  let r0 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let r1 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  let r2 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2]
  let r3 := [0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3]
  let r4 := [0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4]
  let r5 := [0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5]
  let r6 := [0, 0, 0, 0, 0, 5, 0, 5, 5, 5, 5]
  let r7 := [0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7]
  let r8 := [0, 0, 0, 5, 0, 0, 0, 5, 5, 5, 5]
  let r9 := [0, 0, 7, 7, 0, 0, 7, 7, 7, 7, 7]
  let r10 := [0, 7, 0, 7, 0, 7, 0, 7, 7, 7, 7]
  let r11 := [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11]
  [
  [r11, r11, r11, r11, r11, r11, r11, r11, r11, r11, r11],
  [r0, r10, r0, r10, r0, r10, r0, r10, r10, r10, r10],
  [r0, r0, r9, r9, r0, r0, r9, r9, r9, r9, r9],
  [r0, r0, r0, r8, r0, r0, r0, r8, r8, r8, r8],
  [r0, r0, r0, r0, r7, r7, r7, r7, r7, r7, r7],
  [r0, r0, r0, r0, r0, r6, r0, r6, r6, r6, r6],
  [r0, r0, r0, r0, r0, r0, r5, r5, r5, r5, r5],
  [r0, r0, r0, r0, r0, r0, r0, r4, r4, r4, r4],
  [r0, r0, r0, r0, r0, r0, r0, r0, r3, r3, r3],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r2, r2],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r0, r1]]

def t2 : List (List (List ℕ)) :=
  let r0 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let r1 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  let r2 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4]
  let r3 := [0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9]
  let r4 := [0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16]
  let r5 := [0, 0, 0, 0, 0, 0, 25, 25, 25, 25, 25]
  let r6 := [0, 0, 0, 0, 0, 25, 0, 25, 25, 25, 25]
  let r7 := [0, 0, 0, 0, 49, 49, 49, 49, 49, 49, 49]
  let r8 := [0, 0, 0, 25, 0, 0, 0, 25, 25, 25, 25]
  let r9 := [0, 0, 49, 49, 0, 0, 49, 49, 49, 49, 49]
  let r10 := [0, 49, 0, 49, 0, 49, 0, 49, 49, 49, 49]
  let r11 := [121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121]
  [
  [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1],
  [r0, r10, r0, r8, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r9, r8, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r8, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r7, r6, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r0, r1]]

def t3 : List (List (List ℕ)) :=
  let r0 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let r1 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  let r2 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 1]
  let r3 := [0, 0, 0, 0, 0, 0, 0, 0, 27, 8, 1]
  let r4 := [0, 0, 0, 0, 0, 0, 0, 64, 27, 8, 1]
  let r5 := [0, 0, 0, 0, 0, 0, 125, 64, 27, 8, 1]
  let r6 := [0, 0, 0, 0, 0, 125, 0, 64, 27, 8, 1]
  let r7 := [0, 0, 0, 0, 343, 125, 125, 64, 27, 8, 1]
  let r8 := [0, 0, 0, 125, 0, 0, 0, 64, 27, 8, 1]
  let r9 := [0, 0, 343, 125, 0, 0, 125, 64, 27, 8, 1]
  let r10 := [0, 343, 0, 125, 0, 125, 0, 64, 27, 8, 1]
  let r11 := [1331, 343, 343, 125, 343, 125, 125, 64, 27, 8, 1]
  [
  [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1],
  [r0, r10, r0, r8, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r9, r8, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r8, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r7, r6, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r0, r1]]

def t4 : List (List (List ℕ)) :=
  let r0 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let r1 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  let r2 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 1]
  let r3 := [0, 0, 0, 0, 0, 0, 0, 0, 36, 9, 1]
  let r4 := [0, 0, 0, 0, 0, 0, 0, 100, 36, 9, 1]
  let r5 := [0, 0, 0, 0, 0, 0, 225, 100, 36, 9, 1]
  let r6 := [0, 0, 0, 0, 0, 225, 0, 100, 36, 9, 1]
  let r7 := [0, 0, 0, 0, 693, 225, 225, 100, 36, 9, 1]
  let r8 := [0, 0, 0, 225, 0, 0, 0, 100, 36, 9, 1]
  let r9 := [0, 0, 693, 225, 0, 0, 225, 100, 36, 9, 1]
  let r10 := [0, 693, 0, 225, 0, 225, 0, 100, 36, 9, 1]
  let r11 := [2835, 693, 693, 225, 693, 225, 225, 100, 36, 9, 1]
  [
  [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1],
  [r0, r10, r0, r8, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r9, r8, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r8, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r7, r6, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r0, r1]]

def t5 : List (List (List ℕ)) :=
  let r0 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let r1 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  let r2 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 1]
  let r3 := [0, 0, 0, 0, 0, 0, 0, 0, 46, 10, 1]
  let r4 := [0, 0, 0, 0, 0, 0, 0, 146, 46, 10, 1]
  let r5 := [0, 0, 0, 0, 0, 0, 371, 146, 46, 10, 1]
  let r6 := [0, 0, 0, 0, 0, 371, 0, 146, 46, 10, 1]
  let r7 := [0, 0, 0, 0, 1289, 371, 371, 146, 46, 10, 1]
  let r8 := [0, 0, 0, 371, 0, 0, 0, 146, 46, 10, 1]
  let r9 := [0, 0, 1289, 371, 0, 0, 371, 146, 46, 10, 1]
  let r10 := [0, 1289, 0, 371, 0, 371, 0, 146, 46, 10, 1]
  let r11 := [5735, 1289, 1289, 371, 1289, 371, 371, 146, 46, 10, 1]
  [
  [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1],
  [r0, r10, r0, r8, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r9, r8, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r8, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r7, r6, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r0, r1]]

def t6 : List (List (List ℕ)) :=
  let r0 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let r1 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  let r2 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 1]
  let r3 := [0, 0, 0, 0, 0, 0, 0, 0, 57, 11, 1]
  let r4 := [0, 0, 0, 0, 0, 0, 0, 203, 57, 11, 1]
  let r5 := [0, 0, 0, 0, 0, 0, 574, 203, 57, 11, 1]
  let r6 := [0, 0, 0, 0, 0, 574, 0, 203, 57, 11, 1]
  let r7 := [0, 0, 0, 0, 2234, 574, 574, 203, 57, 11, 1]
  let r8 := [0, 0, 0, 574, 0, 0, 0, 203, 57, 11, 1]
  let r9 := [0, 0, 2234, 574, 0, 0, 574, 203, 57, 11, 1]
  let r10 := [0, 2234, 0, 574, 0, 574, 0, 203, 57, 11, 1]
  let r11 := [10918, 2234, 2234, 574, 2234, 574, 574, 203, 57, 11, 1]
  [
  [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1],
  [r0, r10, r0, r8, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r9, r8, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r8, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r7, r6, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r0, r1]]

def t7 : List (List (List ℕ)) :=
  let r0 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let r1 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  let r2 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1]
  let r3 := [0, 0, 0, 0, 0, 0, 0, 0, 69, 12, 1]
  let r4 := [0, 0, 0, 0, 0, 0, 0, 272, 69, 12, 1]
  let r5 := [0, 0, 0, 0, 0, 0, 846, 272, 69, 12, 1]
  let r6 := [0, 0, 0, 0, 0, 846, 0, 272, 69, 12, 1]
  let r7 := [0, 0, 0, 0, 3654, 846, 846, 272, 69, 12, 1]
  let r8 := [0, 0, 0, 846, 0, 0, 0, 272, 69, 12, 1]
  let r9 := [0, 0, 3654, 846, 0, 0, 846, 272, 69, 12, 1]
  let r10 := [0, 3654, 0, 846, 0, 846, 0, 272, 69, 12, 1]
  let r11 := [19614, 3654, 3654, 846, 3654, 846, 846, 272, 69, 12, 1]
  [
  [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1],
  [r0, r10, r0, r8, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r9, r8, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r8, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r7, r6, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r0, r1]]

def t8 : List (List (List ℕ)) :=
  let r0 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let r1 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  let r2 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1]
  let r3 := [0, 0, 0, 0, 0, 0, 0, 0, 82, 13, 1]
  let r4 := [0, 0, 0, 0, 0, 0, 0, 354, 82, 13, 1]
  let r5 := [0, 0, 0, 0, 0, 0, 1200, 354, 82, 13, 1]
  let r6 := [0, 0, 0, 0, 0, 1200, 0, 354, 82, 13, 1]
  let r7 := [0, 0, 0, 0, 5700, 1200, 1200, 354, 82, 13, 1]
  let r8 := [0, 0, 0, 1200, 0, 0, 0, 354, 82, 13, 1]
  let r9 := [0, 0, 5700, 1200, 0, 0, 1200, 354, 82, 13, 1]
  let r10 := [0, 5700, 0, 1200, 0, 1200, 0, 354, 82, 13, 1]
  let r11 := [33468, 5700, 5700, 1200, 5700, 1200, 1200, 354, 82, 13, 1]
  [
  [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1],
  [r0, r10, r0, r8, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r9, r8, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r8, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r7, r6, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r0, r1]]

def t9 : List (List (List ℕ)) :=
  let r0 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let r1 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  let r2 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 1]
  let r3 := [0, 0, 0, 0, 0, 0, 0, 0, 96, 14, 1]
  let r4 := [0, 0, 0, 0, 0, 0, 0, 450, 96, 14, 1]
  let r5 := [0, 0, 0, 0, 0, 0, 1650, 450, 96, 14, 1]
  let r6 := [0, 0, 0, 0, 0, 1650, 0, 450, 96, 14, 1]
  let r7 := [0, 0, 0, 0, 8550, 1650, 1650, 450, 96, 14, 1]
  let r8 := [0, 0, 0, 1650, 0, 0, 0, 450, 96, 14, 1]
  let r9 := [0, 0, 8550, 1650, 0, 0, 1650, 450, 96, 14, 1]
  let r10 := [0, 8550, 0, 1650, 0, 1650, 0, 450, 96, 14, 1]
  let r11 := [54618, 8550, 8550, 1650, 8550, 1650, 1650, 450, 96, 14, 1]
  [
  [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1],
  [r0, r10, r0, r8, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r9, r8, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r8, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r7, r6, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r0, r1]]

def t10 : List (List (List ℕ)) :=
  let r0 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let r1 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  let r2 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 1]
  let r3 := [0, 0, 0, 0, 0, 0, 0, 0, 111, 15, 1]
  let r4 := [0, 0, 0, 0, 0, 0, 0, 561, 111, 15, 1]
  let r5 := [0, 0, 0, 0, 0, 0, 2211, 561, 111, 15, 1]
  let r6 := [0, 0, 0, 0, 0, 2211, 0, 561, 111, 15, 1]
  let r7 := [0, 0, 0, 0, 12411, 2211, 2211, 561, 111, 15, 1]
  let r8 := [0, 0, 0, 2211, 0, 0, 0, 561, 111, 15, 1]
  let r9 := [0, 0, 12411, 2211, 0, 0, 2211, 561, 111, 15, 1]
  let r10 := [0, 12411, 0, 2211, 0, 2211, 0, 561, 111, 15, 1]
  let r11 := [85779, 12411, 12411, 2211, 12411, 2211, 2211, 561, 111, 15, 1]
  [
  [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1],
  [r0, r10, r0, r8, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r9, r8, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r8, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r7, r6, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r6, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r5, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r4, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r3, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r2, r1],
  [r0, r0, r0, r0, r0, r0, r0, r0, r0, r0, r1]]

lemma G1 (a b c : Fin 11) : G a b c 1 = look t1 a b c := by
  rw [G_succ]
  simp only [G_zero, step4C_eq]
  revert a b c
  decide +kernel

lemma G2 (a b c : Fin 11) : G a b c 2 = look t2 a b c := by
  rw [G_succ]
  simp only [G1, step4C_eq]
  revert a b c
  decide +kernel

lemma G3 (a b c : Fin 11) : G a b c 3 = look t3 a b c := by
  rw [G_succ]
  simp only [G2, step4C_eq]
  revert a b c
  decide +kernel

lemma G4 (a b c : Fin 11) : G a b c 4 = look t4 a b c := by
  rw [G_succ]
  simp only [G3, step4C_eq]
  revert a b c
  decide +kernel

lemma G5 (a b c : Fin 11) : G a b c 5 = look t5 a b c := by
  rw [G_succ]
  simp only [G4, step4C_eq]
  revert a b c
  decide +kernel

lemma G6 (a b c : Fin 11) : G a b c 6 = look t6 a b c := by
  rw [G_succ]
  simp only [G5, step4C_eq]
  revert a b c
  decide +kernel

lemma G7 (a b c : Fin 11) : G a b c 7 = look t7 a b c := by
  rw [G_succ]
  simp only [G6, step4C_eq]
  revert a b c
  decide +kernel

lemma G8 (a b c : Fin 11) : G a b c 8 = look t8 a b c := by
  rw [G_succ]
  simp only [G7, step4C_eq]
  revert a b c
  decide +kernel

lemma G9 (a b c : Fin 11) : G a b c 9 = look t9 a b c := by
  rw [G_succ]
  simp only [G8, step4C_eq]
  revert a b c
  decide +kernel

lemma G10 (a b c : Fin 11) : G a b c 10 = look t10 a b c := by
  rw [G_succ]
  simp only [G9, step4C_eq]
  revert a b c
  decide +kernel

/-- (E - 1)^7 G = 0 from m = 3 on, on every state. -/
theorem G_rec (m : ℕ) : ∀ a b c : Fin 11, (G a b c (m + 10) : ℤ) = 7 * G a b c (m + 9) - 21 * G a b
    c (m + 8) + 35 * G a b c (m + 7) - 35 * G a b c (m + 6) + 21 * G a b c (m + 5) - 7 * G a b c
    (m + 4) + G a b c (m + 3) := by
  induction m with
  | zero =>
    intro a b c
    rw [G10, G9, G8, G7, G6, G5, G4, G3]
    revert a b c
    decide +kernel
  | succ m ih =>
    intro a b c
    rw [G_succ a b c (m + 10), G_succ a b c (m + 9), G_succ a b c (m + 8), G_succ a b c (m + 7),
      G_succ a b c (m + 6), G_succ a b c (m + 5), G_succ a b c (m + 4), G_succ a b c (m + 3)]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    split_ifs
    · exact ih _ _ _
    · simp

lemma T_vals : T 0 = 1331 ∧ T 1 = 2835 ∧ T 2 = 5735 ∧ T 3 = 10918 ∧ T 4 = 19614 ∧ T 5 = 33468 ∧ T
    6 = 54618 ∧ T 7 = 85779 ∧ T 8 = 130333 ∧ T 9 = 192425 := by
  unfold T
  simp only [G_zero, G1, G2, G3, G4, G5, G6, G7, G8, G9]
  decide +kernel

/-- The order-7 recurrence of T, for all m. -/
theorem T_rec (m : ℕ) : (T (m + 7) : ℤ) = 7 * T (m + 6) - 21 * T (m + 5) + 35 * T (m + 4) - 35 * T
    (m + 3) + 21 * T (m + 2) - 7 * T (m + 1) + T m := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := T_vals
    interval_cases m <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] <;> norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    unfold T
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl
      (fun c _ => ?_)))
    have h := G_rec k a b c
    rw [show k + 3 + 7 = k + 10 by omega, show k + 3 + 6 = k + 9 by omega, show k + 3 + 5 = k + 8 by
      omega, show k + 3 + 4 = k + 7 by omega, show k + 3 + 3 = k + 6 by omega, show k + 3 + 2 = k +
      5 by omega, show k + 3 + 1 = k + 4 by omega]
    linarith

/-- Barker's recurrence, for n > 7. -/
theorem recurrence (n : ℕ) (hn : 7 < n) : (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n -
    3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  rw [show k + 8 = (k + 7) + 1 from rfl, show k + 7 + 1 - 1 = (k + 6) + 1 by omega, show k + 7 + 1 -
    2 = (k + 5) + 1 by omega, show k + 7 + 1 - 3 = (k + 4) + 1 by omega, show k + 7 + 1 - 4 = (k +
    3) + 1 by omega, show k + 7 + 1 - 5 = (k + 2) + 1 by omega, show k + 7 + 1 - 6 = (k + 1) + 1 by
    omega, show k + 7 + 1 - 7 = k + 1 by omega]
  simp only [a_T]
  exact T_rec k

lemma values : a 1 = 1331 ∧ a 2 = 2835 ∧ a 3 = 5735 ∧ a 4 = 10918 ∧ a 5 = 19614 ∧ a 6 = 33468 ∧ a
    7 = 54618 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := T_vals
  exact ⟨by rw [a_T, v0], by rw [a_T, v1], by rw [a_T, v2], by rw [a_T, v3], by rw [a_T, v4], by rw
    [a_T, v5], by rw [a_T, v6]⟩

/-- Barker's g.f., as A(x) (1 - x)^7 = N(x) in Z[[x]]. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 7 =
    X * (1331 - 6482 * X + 13841 * X ^ 2 - 16277 * X ^ 3 + 10983 * X ^ 4 - 4003 * X ^ 5 + 613 * X ^
      6) := by
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hA
  have e1 : A * (1 - X) ^ 7 =
      A - C 7 * (A * X ^ 1) + C 21 * (A * X ^ 2) - C 35 * (A * X ^ 3) + C 35 * (A * X ^ 4) - C 21 *
        (A * X ^ 5) + C 7 * (A * X ^ 6) - A * X ^ 7 := by
    simp only [map_ofNat]; ring
  have e2 : (X * (1331 - 6482 * X + 13841 * X ^ 2 - 16277 * X ^ 3 + 10983 * X ^ 4 - 4003 * X ^ 5 +
    613 * X ^ 6) : ℤ⟦X⟧) =
      X ^ 1 * C 1331 - X ^ 2 * C 6482 + X ^ 3 * C 13841 - X ^ 4 * C 16277 + X ^ 5 * C 10983 - X ^
        6 * C 4003 + X ^ 7 * C 613 := by
    simp only [map_ofNat]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = if k = 0 then (0 : ℤ) else a k := fun k => by rw [hA, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  have v := values
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp_all
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 8 := ⟨n - 8, by omega⟩
    have h := recurrence (q + 8) (by omega)
    simp only [show q + 8 - 1 = q + 7 by omega, show q + 8 - 2 = q + 6 by omega, show q + 8 - 3 =
      q + 5 by omega, show q + 8 - 4 = q + 4 by omega, show q + 8 - 5 = q + 3 by omega, show q + 8 -
      6 = q + 2 by omega, show q + 8 - 7 = q + 1 by omega] at h ⊢
    simp only [show ¬ q + 8 = 0 by omega, show ¬ q + 7 = 0 by omega, show ¬ q + 6 = 0 by omega, show
      ¬ q + 5 = 0 by omega, show ¬ q + 4 = 0 by omega, show ¬ q + 3 = 0 by omega, show ¬ q + 2 = 0
      by omega, show ¬ q + 1 = 0 by omega, show 1 ≤ q + 8 by omega, show 2 ≤ q + 8 by omega, show 3
      ≤ q + 8 by omega, show 4 ≤ q + 8 by omega, show 5 ≤ q + 8 by omega, show 6 ≤ q + 8 by omega,
      show 7 ≤ q + 8 by omega, show ¬ q + 8 = 1 by omega, show ¬ q + 8 = 2 by omega, show ¬ q + 8 =
      3 by omega, show ¬ q + 8 = 4 by omega, show ¬ q + 8 = 5 by omega, show ¬ q + 8 = 6 by omega,
      show ¬ q + 8 = 7 by omega, if_true, if_false]
    rw [h]
    ring

/-- Hardin's empirical formula, for n >= 1. -/
theorem empirical (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = 1 / 120 * n ^ 6 + 17 / 40 * n ^ 5 + 27 / 4 * n
    ^ 4 + 1195 / 24 * n ^ 3 + 22769 / 120 * n ^ 2 + 28277 / 60 * n + 613 := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := values
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 8 with h7 | h7
    · interval_cases n
      · rw [w1]; norm_num
      · rw [w2]; norm_num
      · rw [w3]; norm_num
      · rw [w4]; norm_num
      · rw [w5]; norm_num
      · rw [w6]; norm_num
      · rw [w7]; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
      have h := recurrence (k + 8) (by omega)
      simp only [show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega, show k + 8 - 3 =
        k + 5 by omega, show k + 8 - 4 = k + 4 by omega, show k + 8 - 5 = k + 3 by omega, show k +
        8 - 6 = k + 2 by omega, show k + 8 - 7 = k + 1 by omega] at h
      have h' : (a (k + 8) : ℚ) = 7 * a (k + 7) - 21 * a (k + 6) + 35 * a (k + 5) - 35 * a (k + 4) +
          21 * a (k + 3) - 7 * a (k + 2) + a (k + 1) := by exact_mod_cast h
      rw [h', ih (k + 7) (by omega) (by omega), ih (k + 6) (by omega) (by omega), ih (k + 5) (by
        omega) (by omega), ih (k + 4) (by omega) (by omega), ih (k + 3) (by omega) (by omega), ih
        (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega)]
      push_cast
      ring

/-- Controls: the entry's data a(1..28). -/
theorem controls : a 1 = 1331 ∧ a 2 = 2835 ∧ a 3 = 5735 ∧ a 4 = 10918 ∧ a 5 = 19614 ∧ a 6 = 33468 ∧
    a 7 = 54618 ∧ a 8 = 85779 ∧ a 9 = 130333 ∧ a 10 = 192425 ∧ a 11 = 277065 ∧ a 12 = 390236 ∧
    a 13 = 539008 ∧ a 14 = 731658 ∧ a 15 = 977796 ∧ a 16 = 1288497 ∧ a 17 = 1676439 ∧
    a 18 = 2156047 ∧ a 19 = 2743643 ∧ a 20 = 3457602 ∧ a 21 = 4318514 ∧ a 22 = 5349352 ∧
    a 23 = 6575646 ∧ a 24 = 8025663 ∧ a 25 = 9730593 ∧ a 26 = 11724741 ∧ a 27 = 14045725 ∧
    a 28 = 16734680 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [← Nat.cast_inj (R := ℚ), empirical _ (by norm_num)]
    norm_num

/-- Both of Barker's conjectures. -/
theorem conjecture :
    (∀ n : ℕ, 7 < n → (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
      21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 7 =
      X * (1331 - 6482 * X + 13841 * X ^ 2 - 16277 * X ^ 3 + 10983 * X ^ 4 - 4003 * X ^ 5 + 613 * X
        ^ 6) :=
  ⟨recurrence, gf⟩

end OMA.S_oeis_a202457

theorem OMA.solution : type_of% @OMA.S_oeis_a202457.main :=
  OMA.S_oeis_a202457.conjecture
