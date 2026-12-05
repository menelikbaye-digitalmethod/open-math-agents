import OMAStatements.S_oeis_a202458

namespace OMA.S_oeis_a202458

open PowerSeries





/-- The 12 good rows. -/
def R : Fin 12 → Fin 7 → Bool :=
  ![![false, false, false, false, false, false, false],
    ![false, false, false, false, false, false, true],
    ![false, false, false, false, false, true, false],
    ![false, false, false, false, false, true, true],
    ![false, false, false, false, true, false, false],
    ![false, false, false, false, true, false, true],
    ![false, false, false, false, true, true, false],
    ![false, false, false, false, true, true, true],
    ![false, false, false, true, true, true, true],
    ![false, false, true, true, true, true, true],
    ![false, true, true, true, true, true, true],
    ![true, true, true, true, true, true, true]]

lemma rowR : ∀ r : Fin 7 → Bool, windowsOK (List.ofFn r) = true ↔ ∃ c, R c = r := by
  decide +kernel

lemma R_inj : Function.Injective R := by
  decide +kernel

/-- The column condition on four consecutive rows. -/
def step4 (r0 r1 r2 r3 : Fin 7 → Bool) : Bool :=
  decide (∀ j, win (r0 j) (r1 j) (r2 j) ≤ win (r1 j) (r2 j) (r3 j))

/-- The column condition along a list of rows. -/
def chain : List (Fin 7 → Bool) → Bool
  | r0 :: r1 :: r2 :: r3 :: rest => step4 r0 r1 r2 r3 && chain (r1 :: r2 :: r3 :: rest)
  | _ => true

theorem windows_map : ∀ l : List (Fin 7 → Bool),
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

theorem good_iff {r : ℕ} (x : Fin r → Fin 7 → Bool) :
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
def step4C (a b c d : Fin 12) : Bool := step4 (R a) (R b) (R c) (R d)

/-- The column condition along a list of codes. -/
def chainC : List (Fin 12) → Bool
  | a :: b :: c :: d :: rest => step4C a b c d && chainC (b :: c :: d :: rest)
  | _ => true

theorem chain_map : ∀ l : List (Fin 12), chain (l.map R) = chainC l
  | a :: b :: c :: d :: rest => by
    simp only [List.map_cons, chain, chainC, step4C]
    rw [← List.map_cons, ← List.map_cons, ← List.map_cons, chain_map (b :: c :: d :: rest)]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl

/-- The count over codes of rows. -/
theorem a_codes (n : ℕ) :
    a n = (Finset.univ.filter fun y : Fin (n + 2) → Fin 12 => chainC (List.ofFn y) = true).card := by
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

theorem sum_cons (m : ℕ) (f : List (Fin 12) → ℕ) :
    ∑ x : Fin (m + 1) → Fin 12, f (List.ofFn x) = ∑ c : Fin 12, ∑ y : Fin m → Fin 12, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => Fin 12).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ]

/-- The continuations by m rows of the column condition from the rows a, b, c. -/
def G (a b c : Fin 12) (m : ℕ) : ℕ :=
  ∑ y : Fin m → Fin 12, if chainC (a :: b :: c :: List.ofFn y) = true then 1 else 0

theorem G_zero (a b c : Fin 12) : G a b c 0 = 1 := by
  simp [G, chainC]

theorem G_succ (a b c : Fin 12) (m : ℕ) :
    G a b c (m + 1) = ∑ d : Fin 12, if step4C a b c d = true then G b c d m else 0 := by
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
def T (m : ℕ) : ℕ := ∑ a : Fin 12, ∑ b : Fin 12, ∑ c : Fin 12, G a b c m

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
def subT (a b : Fin 12) : Bool := (([[true, true, true, true, true, true, true, true, true, true, true, true], [false, true, false, true, false, true, false, true, true, true, true, true], [false, false, true, true, false, false, true, true, true, true, true, true], [false, false, false, true, false, false, false, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, false, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, true]] : List (List Bool)).getD a.val []).getD b.val false

lemma subT_eq : ∀ a b : Fin 12, subT a b = decide (∀ j, R a j = true → R b j = true) := by
  decide +kernel

lemma step4C_eq (a b c d : Fin 12) : step4C a b c d = (subT a b && subT a c && subT a d) := by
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
def look (t : List (List (List ℕ))) (a b c : Fin 12) : ℕ := ((t.getD a.val []).getD b.val []).getD c.val 0
/-- A table lookup for the last two rows, with the first row selected by `subT`. -/
def look2 (t : List (List ℕ)) (a b c : Fin 12) : ℕ :=
  if subT a b then (t.getD b.val []).getD c.val 0 else 0


/-- The table of G_1. -/
def t1 : List (List (List ℕ)) :=
  [[[12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 8, 0, 8, 0, 8, 0, 8, 8, 8, 8, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 8, 0, 8, 0, 8, 0, 8, 8, 8, 8, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 8, 0, 8, 0, 8, 0, 8, 8, 8, 8, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 8, 0, 8, 0, 8, 0, 8, 8, 8, 8, 8], [0, 8, 0, 8, 0, 8, 0, 8, 8, 8, 8, 8], [0, 8, 0, 8, 0, 8, 0, 8, 8, 8, 8, 8], [0, 8, 0, 8, 0, 8, 0, 8, 8, 8, 8, 8], [0, 8, 0, 8, 0, 8, 0, 8, 8, 8, 8, 8]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 8, 8, 0, 0, 8, 8, 8, 8, 8, 8], [0, 0, 8, 8, 0, 0, 8, 8, 8, 8, 8, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 8, 8, 0, 0, 8, 8, 8, 8, 8, 8], [0, 0, 8, 8, 0, 0, 8, 8, 8, 8, 8, 8], [0, 0, 8, 8, 0, 0, 8, 8, 8, 8, 8, 8], [0, 0, 8, 8, 0, 0, 8, 8, 8, 8, 8, 8], [0, 0, 8, 8, 0, 0, 8, 8, 8, 8, 8, 8], [0, 0, 8, 8, 0, 0, 8, 8, 8, 8, 8, 8]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 6, 0, 0, 0, 6, 6, 6, 6, 6], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 6, 0, 0, 0, 6, 6, 6, 6, 6], [0, 0, 0, 6, 0, 0, 0, 6, 6, 6, 6, 6], [0, 0, 0, 6, 0, 0, 0, 6, 6, 6, 6, 6], [0, 0, 0, 6, 0, 0, 0, 6, 6, 6, 6, 6], [0, 0, 0, 6, 0, 0, 0, 6, 6, 6, 6, 6]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 6, 0, 6, 6, 6, 6, 6], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 6, 0, 6, 6, 6, 6, 6], [0, 0, 0, 0, 0, 6, 0, 6, 6, 6, 6, 6], [0, 0, 0, 0, 0, 6, 0, 6, 6, 6, 6, 6], [0, 0, 0, 0, 0, 6, 0, 6, 6, 6, 6, 6], [0, 0, 0, 0, 0, 6, 0, 6, 6, 6, 6, 6]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6], [0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6], [0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6], [0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6], [0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6], [0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5], [0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5], [0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5], [0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5], [0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4], [0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4], [0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4], [0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]]

/-- The table of G_2, by the last two row indices. -/
def t2 : List (List ℕ) :=
  [[144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144],
    [0, 64, 0, 64, 0, 64, 0, 64, 64, 64, 64, 64],
    [0, 0, 64, 64, 0, 0, 64, 64, 64, 64, 64, 64],
    [0, 0, 0, 36, 0, 0, 0, 36, 36, 36, 36, 36],
    [0, 0, 0, 0, 64, 64, 64, 64, 64, 64, 64, 64],
    [0, 0, 0, 0, 0, 36, 0, 36, 36, 36, 36, 36],
    [0, 0, 0, 0, 0, 0, 36, 36, 36, 36, 36, 36],
    [0, 0, 0, 0, 0, 0, 0, 25, 25, 25, 25, 25],
    [0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The table of G_3, by the last two row indices. -/
def t3 : List (List ℕ) :=
  [[1728, 512, 512, 216, 512, 216, 216, 125, 64, 27, 8, 1],
    [0, 512, 0, 216, 0, 216, 0, 125, 64, 27, 8, 1],
    [0, 0, 512, 216, 0, 0, 216, 125, 64, 27, 8, 1],
    [0, 0, 0, 216, 0, 0, 0, 125, 64, 27, 8, 1],
    [0, 0, 0, 0, 512, 216, 216, 125, 64, 27, 8, 1],
    [0, 0, 0, 0, 0, 216, 0, 125, 64, 27, 8, 1],
    [0, 0, 0, 0, 0, 0, 216, 125, 64, 27, 8, 1],
    [0, 0, 0, 0, 0, 0, 0, 125, 64, 27, 8, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 64, 27, 8, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 8, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The table of G_4, by the last two row indices. -/
def t4 : List (List ℕ) :=
  [[4137, 1169, 1169, 441, 1169, 441, 441, 225, 100, 36, 9, 1],
    [0, 1169, 0, 441, 0, 441, 0, 225, 100, 36, 9, 1],
    [0, 0, 1169, 441, 0, 0, 441, 225, 100, 36, 9, 1],
    [0, 0, 0, 441, 0, 0, 0, 225, 100, 36, 9, 1],
    [0, 0, 0, 0, 1169, 441, 441, 225, 100, 36, 9, 1],
    [0, 0, 0, 0, 0, 441, 0, 225, 100, 36, 9, 1],
    [0, 0, 0, 0, 0, 0, 441, 225, 100, 36, 9, 1],
    [0, 0, 0, 0, 0, 0, 0, 225, 100, 36, 9, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 100, 36, 9, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 9, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The table of G_5, by the last two row indices. -/
def t5 : List (List ℕ) :=
  [[9338, 2422, 2422, 812, 2422, 812, 812, 371, 146, 46, 10, 1],
    [0, 2422, 0, 812, 0, 812, 0, 371, 146, 46, 10, 1],
    [0, 0, 2422, 812, 0, 0, 812, 371, 146, 46, 10, 1],
    [0, 0, 0, 812, 0, 0, 0, 371, 146, 46, 10, 1],
    [0, 0, 0, 0, 2422, 812, 812, 371, 146, 46, 10, 1],
    [0, 0, 0, 0, 0, 812, 0, 371, 146, 46, 10, 1],
    [0, 0, 0, 0, 0, 0, 812, 371, 146, 46, 10, 1],
    [0, 0, 0, 0, 0, 0, 0, 371, 146, 46, 10, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 146, 46, 10, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 10, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The table of G_6, by the last two row indices. -/
def t6 : List (List ℕ) :=
  [[19614, 4620, 4620, 1386, 4620, 1386, 1386, 574, 203, 57, 11, 1],
    [0, 4620, 0, 1386, 0, 1386, 0, 574, 203, 57, 11, 1],
    [0, 0, 4620, 1386, 0, 0, 1386, 574, 203, 57, 11, 1],
    [0, 0, 0, 1386, 0, 0, 0, 574, 203, 57, 11, 1],
    [0, 0, 0, 0, 4620, 1386, 1386, 574, 203, 57, 11, 1],
    [0, 0, 0, 0, 0, 1386, 0, 574, 203, 57, 11, 1],
    [0, 0, 0, 0, 0, 0, 1386, 574, 203, 57, 11, 1],
    [0, 0, 0, 0, 0, 0, 0, 574, 203, 57, 11, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 203, 57, 11, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 11, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The table of G_7, by the last two row indices. -/
def t7 : List (List ℕ) :=
  [[38478, 8238, 8238, 2232, 8238, 2232, 2232, 846, 272, 69, 12, 1],
    [0, 8238, 0, 2232, 0, 2232, 0, 846, 272, 69, 12, 1],
    [0, 0, 8238, 2232, 0, 0, 2232, 846, 272, 69, 12, 1],
    [0, 0, 0, 2232, 0, 0, 0, 846, 272, 69, 12, 1],
    [0, 0, 0, 0, 8238, 2232, 2232, 846, 272, 69, 12, 1],
    [0, 0, 0, 0, 0, 2232, 0, 846, 272, 69, 12, 1],
    [0, 0, 0, 0, 0, 0, 2232, 846, 272, 69, 12, 1],
    [0, 0, 0, 0, 0, 0, 0, 846, 272, 69, 12, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 272, 69, 12, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 69, 12, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The table of G_8, by the last two row indices. -/
def t8 : List (List ℕ) :=
  [[71088, 13902, 13902, 3432, 13902, 3432, 3432, 1200, 354, 82, 13, 1],
    [0, 13902, 0, 3432, 0, 3432, 0, 1200, 354, 82, 13, 1],
    [0, 0, 13902, 3432, 0, 0, 3432, 1200, 354, 82, 13, 1],
    [0, 0, 0, 3432, 0, 0, 0, 1200, 354, 82, 13, 1],
    [0, 0, 0, 0, 13902, 3432, 3432, 1200, 354, 82, 13, 1],
    [0, 0, 0, 0, 0, 3432, 0, 1200, 354, 82, 13, 1],
    [0, 0, 0, 0, 0, 0, 3432, 1200, 354, 82, 13, 1],
    [0, 0, 0, 0, 0, 0, 0, 1200, 354, 82, 13, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 354, 82, 13, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 82, 13, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The table of G_9, by the last two row indices. -/
def t9 : List (List ℕ) :=
  [[124740, 22416, 22416, 5082, 22416, 5082, 5082, 1650, 450, 96, 14, 1],
    [0, 22416, 0, 5082, 0, 5082, 0, 1650, 450, 96, 14, 1],
    [0, 0, 22416, 5082, 0, 0, 5082, 1650, 450, 96, 14, 1],
    [0, 0, 0, 5082, 0, 0, 0, 1650, 450, 96, 14, 1],
    [0, 0, 0, 0, 22416, 5082, 5082, 1650, 450, 96, 14, 1],
    [0, 0, 0, 0, 0, 5082, 0, 1650, 450, 96, 14, 1],
    [0, 0, 0, 0, 0, 0, 5082, 1650, 450, 96, 14, 1],
    [0, 0, 0, 0, 0, 0, 0, 1650, 450, 96, 14, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 450, 96, 14, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 14, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The table of G_10, by the last two row indices. -/
def t10 : List (List ℕ) :=
  [[209445, 34791, 34791, 7293, 34791, 7293, 7293, 2211, 561, 111, 15, 1],
    [0, 34791, 0, 7293, 0, 7293, 0, 2211, 561, 111, 15, 1],
    [0, 0, 34791, 7293, 0, 0, 7293, 2211, 561, 111, 15, 1],
    [0, 0, 0, 7293, 0, 0, 0, 2211, 561, 111, 15, 1],
    [0, 0, 0, 0, 34791, 7293, 7293, 2211, 561, 111, 15, 1],
    [0, 0, 0, 0, 0, 7293, 0, 2211, 561, 111, 15, 1],
    [0, 0, 0, 0, 0, 0, 7293, 2211, 561, 111, 15, 1],
    [0, 0, 0, 0, 0, 0, 0, 2211, 561, 111, 15, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 561, 111, 15, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 111, 15, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The table of G_11, by the last two row indices. -/
def t11 : List (List ℕ) :=
  [[338596, 52276, 52276, 10192, 52276, 10192, 10192, 2899, 688, 127, 16, 1],
    [0, 52276, 0, 10192, 0, 10192, 0, 2899, 688, 127, 16, 1],
    [0, 0, 52276, 10192, 0, 0, 10192, 2899, 688, 127, 16, 1],
    [0, 0, 0, 10192, 0, 0, 0, 2899, 688, 127, 16, 1],
    [0, 0, 0, 0, 52276, 10192, 10192, 2899, 688, 127, 16, 1],
    [0, 0, 0, 0, 0, 10192, 0, 2899, 688, 127, 16, 1],
    [0, 0, 0, 0, 0, 0, 10192, 2899, 688, 127, 16, 1],
    [0, 0, 0, 0, 0, 0, 0, 2899, 688, 127, 16, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 688, 127, 16, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 127, 16, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]


lemma G1 (a b c : Fin 12) : G a b c 1 = look t1 a b c := by
  rw [G_succ]
  simp only [G_zero, step4C_eq]
  revert a b c
  decide +kernel

lemma G2 (a b c : Fin 12) : G a b c 2 = look2 t2 a b c := by
  rw [G_succ]
  simp only [G1, step4C_eq]
  revert a b c
  decide +kernel

lemma G3 (a b c : Fin 12) : G a b c 3 = look2 t3 a b c := by
  rw [G_succ]
  simp only [G2, step4C_eq]
  revert a b c
  decide +kernel

lemma G4 (a b c : Fin 12) : G a b c 4 = look2 t4 a b c := by
  rw [G_succ]
  simp only [G3, step4C_eq]
  revert a b c
  decide +kernel

lemma G5 (a b c : Fin 12) : G a b c 5 = look2 t5 a b c := by
  rw [G_succ]
  simp only [G4, step4C_eq]
  revert a b c
  decide +kernel

lemma G6 (a b c : Fin 12) : G a b c 6 = look2 t6 a b c := by
  rw [G_succ]
  simp only [G5, step4C_eq]
  revert a b c
  decide +kernel

lemma G7 (a b c : Fin 12) : G a b c 7 = look2 t7 a b c := by
  rw [G_succ]
  simp only [G6, step4C_eq]
  revert a b c
  decide +kernel

lemma G8 (a b c : Fin 12) : G a b c 8 = look2 t8 a b c := by
  rw [G_succ]
  simp only [G7, step4C_eq]
  revert a b c
  decide +kernel

lemma G9 (a b c : Fin 12) : G a b c 9 = look2 t9 a b c := by
  rw [G_succ]
  simp only [G8, step4C_eq]
  revert a b c
  decide +kernel

lemma G10 (a b c : Fin 12) : G a b c 10 = look2 t10 a b c := by
  rw [G_succ]
  simp only [G9, step4C_eq]
  revert a b c
  decide +kernel

lemma G11 (a b c : Fin 12) : G a b c 11 = look2 t11 a b c := by
  rw [G_succ]
  simp only [G10, step4C_eq]
  revert a b c
  decide +kernel

/-- (E - 1)^8 G = 0 from m = 3 on, on every state. -/
theorem G_rec (m : ℕ) : ∀ a b c : Fin 12, (G a b c (m + 11) : ℤ) = 8 * G a b c (m + 10) - 28 * G a b
    c (m + 9) + 56 * G a b c (m + 8) - 70 * G a b c (m + 7) + 56 * G a b c (m + 6) - 28 * G a b c
    (m + 5) + 8 * G a b c (m + 4) - G a b c (m + 3) := by
  induction m with
  | zero =>
    intro a b c
    rw [G11, G10, G9, G8, G7, G6, G5, G4, G3]
    revert a b c
    decide +kernel
  | succ m ih =>
    intro a b c
    rw [G_succ a b c (m + 11), G_succ a b c (m + 10), G_succ a b c (m + 9), G_succ a b c (m + 8),
      G_succ a b c (m + 7), G_succ a b c (m + 6), G_succ a b c (m + 5), G_succ a b c (m + 4), G_succ
      a b c (m + 3)]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    split_ifs
    · exact ih _ _ _
    · simp

lemma T_vals : T 0 = 1728 ∧ T 1 = 4137 ∧ T 2 = 9338 ∧ T 3 = 19614 ∧ T 4 = 38478 ∧ T 5 = 71088 ∧ T
    6 = 124740 ∧ T 7 = 209445 ∧ T 8 = 338596 ∧ T 9 = 529731 ∧ T 10 = 805398 := by
  unfold T
  simp only [G_zero, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10]
  decide +kernel

/-- The order-8 recurrence of T, for all m. -/
theorem T_rec (m : ℕ) : (T (m + 8) : ℤ) = 8 * T (m + 7) - 28 * T (m + 6) + 56 * T (m + 5) - 70 * T
    (m + 4) + 56 * T (m + 3) - 28 * T (m + 2) + 8 * T (m + 1) - T m := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := T_vals
    interval_cases m <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    unfold T
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl
      (fun c _ => ?_)))
    have h := G_rec k a b c
    rw [show k + 3 + 8 = k + 11 by omega, show k + 3 + 7 = k + 10 by omega, show k + 3 + 6 = k + 9
      by omega, show k + 3 + 5 = k + 8 by omega, show k + 3 + 4 = k + 7 by omega, show k + 3 + 3 =
      k + 6 by omega, show k + 3 + 2 = k + 5 by omega, show k + 3 + 1 = k + 4 by omega]
    linarith

/-- Barker's recurrence, for n > 8. -/
theorem recurrence (n : ℕ) (hn : 8 < n) : (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n -
    3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
  rw [show k + 9 = (k + 8) + 1 from rfl, show k + 8 + 1 - 1 = (k + 7) + 1 by omega, show k + 8 + 1 -
    2 = (k + 6) + 1 by omega, show k + 8 + 1 - 3 = (k + 5) + 1 by omega, show k + 8 + 1 - 4 = (k +
    4) + 1 by omega, show k + 8 + 1 - 5 = (k + 3) + 1 by omega, show k + 8 + 1 - 6 = (k + 2) + 1 by
    omega, show k + 8 + 1 - 7 = (k + 1) + 1 by omega, show k + 8 + 1 - 8 = k + 1 by omega]
  simp only [a_T]
  exact T_rec k

lemma values : a 1 = 1728 ∧ a 2 = 4137 ∧ a 3 = 9338 ∧ a 4 = 19614 ∧ a 5 = 38478 ∧ a 6 = 71088 ∧ a
    7 = 124740 ∧ a 8 = 209445 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := T_vals
  exact ⟨by rw [a_T, v0], by rw [a_T, v1], by rw [a_T, v2], by rw [a_T, v3], by rw [a_T, v4], by rw
    [a_T, v5], by rw [a_T, v6], by rw [a_T, v7]⟩

/-- Barker's g.f., as A(x) (1 - x)^8 = N(x) in Z[[x]]. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 8 =
    X * (1728 - 9687 * X + 24626 * X ^ 2 - 36022 * X ^ 3 + 32318 * X ^ 4 - 17650 * X ^ 5 + 5408 * X
      ^ 6 - 715 * X ^ 7) := by
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hA
  have e1 : A * (1 - X) ^ 8 =
      A - C 8 * (A * X ^ 1) + C 28 * (A * X ^ 2) - C 56 * (A * X ^ 3) + C 70 * (A * X ^ 4) - C 56 *
        (A * X ^ 5) + C 28 * (A * X ^ 6) - C 8 * (A * X ^ 7) + A * X ^ 8 := by
    simp only [map_ofNat]; ring
  have e2 : (X * (1728 - 9687 * X + 24626 * X ^ 2 - 36022 * X ^ 3 + 32318 * X ^ 4 - 17650 * X ^ 5 +
    5408 * X ^ 6 - 715 * X ^ 7) : ℤ⟦X⟧) =
      X ^ 1 * C 1728 - X ^ 2 * C 9687 + X ^ 3 * C 24626 - X ^ 4 * C 36022 + X ^ 5 * C 32318 - X ^
        6 * C 17650 + X ^ 7 * C 5408 - X ^ 8 * C 715 := by
    simp only [map_ofNat]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = if k = 0 then (0 : ℤ) else a k := fun k => by rw [hA, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  have v := values
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp_all
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 9 := ⟨n - 9, by omega⟩
    have h := recurrence (q + 9) (by omega)
    simp only [show q + 9 - 1 = q + 8 by omega, show q + 9 - 2 = q + 7 by omega, show q + 9 - 3 =
      q + 6 by omega, show q + 9 - 4 = q + 5 by omega, show q + 9 - 5 = q + 4 by omega, show q + 9 -
      6 = q + 3 by omega, show q + 9 - 7 = q + 2 by omega, show q + 9 - 8 = q + 1 by omega] at h ⊢
    simp only [show ¬ q + 9 = 0 by omega, show ¬ q + 8 = 0 by omega, show ¬ q + 7 = 0 by omega, show
      ¬ q + 6 = 0 by omega, show ¬ q + 5 = 0 by omega, show ¬ q + 4 = 0 by omega, show ¬ q + 3 = 0
      by omega, show ¬ q + 2 = 0 by omega, show ¬ q + 1 = 0 by omega, show 1 ≤ q + 9 by omega, show
      2 ≤ q + 9 by omega, show 3 ≤ q + 9 by omega, show 4 ≤ q + 9 by omega, show 5 ≤ q + 9 by omega,
      show 6 ≤ q + 9 by omega, show 7 ≤ q + 9 by omega, show 8 ≤ q + 9 by omega, show ¬ q + 9 = 1 by
      omega, show ¬ q + 9 = 2 by omega, show ¬ q + 9 = 3 by omega, show ¬ q + 9 = 4 by omega, show ¬
      q + 9 = 5 by omega, show ¬ q + 9 = 6 by omega, show ¬ q + 9 = 7 by omega, show ¬ q + 9 = 8 by
      omega, if_true, if_false]
    rw [h]
    ring

/-- Hardin's empirical formula, for n >= 1. -/
theorem empirical (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = 1 / 840 * n ^ 7 + 3 / 40 * n ^ 6 + 47 / 30 * n
    ^ 5 + 16 * n ^ 4 + 10847 / 120 * n ^ 3 + 11557 / 40 * n ^ 2 + 258737 / 420 * n + 715 := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := values
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 9 with h7 | h7
    · interval_cases n
      · rw [w1]; norm_num
      · rw [w2]; norm_num
      · rw [w3]; norm_num
      · rw [w4]; norm_num
      · rw [w5]; norm_num
      · rw [w6]; norm_num
      · rw [w7]; norm_num
      · rw [w8]; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
      have h := recurrence (k + 9) (by omega)
      simp only [show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega, show k + 9 - 3 =
        k + 6 by omega, show k + 9 - 4 = k + 5 by omega, show k + 9 - 5 = k + 4 by omega, show k +
        9 - 6 = k + 3 by omega, show k + 9 - 7 = k + 2 by omega, show k + 9 - 8 = k + 1 by omega] at h
      have h' : (a (k + 9) : ℚ) = 8 * a (k + 8) - 28 * a (k + 7) + 56 * a (k + 6) - 70 * a (k + 5) +
          56 * a (k + 4) - 28 * a (k + 3) + 8 * a (k + 2) - a (k + 1) := by exact_mod_cast h
      rw [h', ih (k + 8) (by omega) (by omega), ih (k + 7) (by omega) (by omega), ih (k + 6) (by
        omega) (by omega), ih (k + 5) (by omega) (by omega), ih (k + 4) (by omega) (by omega), ih
        (k + 3) (by omega) (by omega), ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by
        omega)]
      push_cast
      ring

/-- Controls: the entry's data a(1..27). -/
theorem controls : a 1 = 1728 ∧ a 2 = 4137 ∧ a 3 = 9338 ∧ a 4 = 19614 ∧ a 5 = 38478 ∧ a 6 = 71088 ∧
    a 7 = 124740 ∧ a 8 = 209445 ∧ a 9 = 338596 ∧ a 10 = 529731 ∧ a 11 = 805398 ∧ a 12 = 1194128 ∧
    a 13 = 1731522 ∧ a 14 = 2461458 ∧ a 15 = 3437424 ∧ a 16 = 4723983 ∧ a 17 = 6398376 ∧
    a 18 = 8552269 ∧ a 19 = 11293650 ∧ a 20 = 14748882 ∧ a 21 = 19064918 ∧ a 22 = 24411684 ∧
    a 23 = 30984636 ∧ a 24 = 39007497 ∧ a 25 = 48735180 ∧ a 26 = 60456903 ∧ a 27 = 74499502 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [← Nat.cast_inj (R := ℚ), empirical _ (by norm_num)]
    norm_num

/-- Both of Barker's conjectures. -/
theorem conjecture :
    (∀ n : ℕ, 8 < n → (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) +
      56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 8 =
      X * (1728 - 9687 * X + 24626 * X ^ 2 - 36022 * X ^ 3 + 32318 * X ^ 4 - 17650 * X ^ 5 + 5408 *
        X ^ 6 - 715 * X ^ 7) :=
  ⟨recurrence, gf⟩

end OMA.S_oeis_a202458

theorem OMA.solution : type_of% @OMA.S_oeis_a202458.main :=
  OMA.S_oeis_a202458.conjecture
