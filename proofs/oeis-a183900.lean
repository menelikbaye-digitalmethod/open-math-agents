import OMAStatements.S_oeis_a183900
import Mathlib

/-!
# A183900: Barker's g.f. and recurrence for nondecreasing arrangements in 0..5

The method is the one of the A183911 proof in this repository (multiplicity vectors, capped
series and a Kronecker check), with sums of three others mod 6 in place of two.

An arrangement only matters through the multiplicities c(0), ..., c(5) of its numbers. A copy of
v is the sum mod 6 of three other copies exactly when some a, b, d = v - a - b mod 6 have enough
copies besides the one of v; the test compares multiplicities with at most 3, plus one for v
itself, and a = b = d = v forces 2v = 0 mod 6. So it only depends on min(c(v), 4) for v = 0, 3
and min(c(v), 3) otherwise (6400 capped vectors). Summing the capped series and multiplying by
(1 - x)^6 gives a polynomial of degree at most 30 with coefficients at most 2^6 in absolute
value, identified with (1 - x)^6 + x^4 (3 + 6x + ... - 6x^9) through its value at x = 2^30.
-/

namespace OMA.P183900

open OMA.S_oeis_a183900 PowerSeries
/-! ### The test on multiplicities -/


/-- All of p 0, ..., p (n - 1). -/
def allN (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allN p n

/-- One of p 0, ..., p (n - 1). -/
def anyN (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => p n || anyN p n


/-- The copies of x other than the one at the position under test, which holds v. -/
def avl (c : ℕ → ℕ) (v x : ℕ) : ℕ := c x - (if x = v then 1 else 0)

/-- How many of a, b, d equal x. -/
def need (a b d x : ℕ) : ℕ :=
  (if a = x then 1 else 0) + (if b = x then 1 else 0) + (if d = x then 1 else 0)

/-- The third summand d with a + b + d = v mod 6. -/
def thd (v a b : ℕ) : ℕ := (v + 12 - a - b) % 6

/-- With c x copies of each number x, a copy of v is a + b + d mod 6 for three other copies. -/
def availN (c : ℕ → ℕ) (v a b : ℕ) : Bool :=
  decide (need a b (thd v a b) a ≤ avl c v a) && decide (need a b (thd v a b) b ≤ avl c v b) &&
    decide (need a b (thd v a b) (thd v a b) ≤ avl c v (thd v a b))

/-- Every number present is the sum mod 6 of three other copies. -/
def QBn (c : ℕ → ℕ) : Bool :=
  allN (fun v => decide (c v = 0) || anyN (fun a => anyN (fun b => availN c v a b) 6) 6) 6

lemma allN_iff (p : ℕ → Bool) (n : ℕ) : allN p n = true ↔ ∀ v < n, p v = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    simp only [allN, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | rfl
      · exact h2 v h
      · exact h1
    · intro h
      exact ⟨h n (by omega), fun v hv => h v (by omega)⟩

lemma anyN_iff (p : ℕ → Bool) (n : ℕ) : anyN p n = true ↔ ∃ v < n, p v = true := by
  induction n with
  | zero => simp [anyN]
  | succ n ih =>
    simp only [anyN, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨v, hv, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨v, by omega, h⟩
    · rintro ⟨v, hv, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h' | rfl
      · exact Or.inr ⟨v, h', h⟩
      · exact Or.inl h

lemma QBn_iff (c : ℕ → ℕ) : QBn c = true ↔
    ∀ v < 6, c v = 0 ∨ ∃ a < 6, ∃ b < 6, availN c v a b = true := by
  simp only [QBn, allN_iff, Bool.or_eq_true, decide_eq_true_eq, anyN_iff]

lemma QBn_congr (c c' : ℕ → ℕ) (h : ∀ v < 6, c v = c' v) : QBn c = QBn c' := by
  have hav : ∀ v < 6, ∀ a < 6, ∀ b < 6, availN c v a b = availN c' v a b := by
    intro v hv a ha b hb
    unfold availN avl
    rw [h a ha, h b hb, h (thd v a b) (Nat.mod_lt _ (by norm_num))]
  apply Bool.eq_iff_iff.mpr
  rw [QBn_iff, QBn_iff]
  constructor
  · intro H v hv
    rcases H v hv with h1 | ⟨a, ha, b, hb, h2⟩
    · exact Or.inl (by rw [← h v hv]; exact h1)
    · exact Or.inr ⟨a, ha, b, hb, by rw [← hav v hv a ha b hb]; exact h2⟩
  · intro H v hv
    rcases H v hv with h1 | ⟨a, ha, b, hb, h2⟩
    · exact Or.inl (by rw [h v hv]; exact h1)
    · exact Or.inr ⟨a, ha, b, hb, by rw [hav v hv a ha b hb]; exact h2⟩

/-- Only 0 and 3 can need four copies of themselves (3v = v mod 6); others need at most three. -/
def capv (v : ℕ) : ℕ := if v = 0 ∨ v = 3 then 4 else 3

lemma capv_cases (x : ℕ) : capv x = 3 ∨ capv x = 4 := by
  unfold capv; split_ifs <;> simp

lemma need_le (a b d x : ℕ) : need a b d x ≤ 3 := by
  unfold need; split_ifs <;> omega

lemma need_three (a b d x : ℕ) (h : need a b d x = 3) : a = x ∧ b = x ∧ d = x := by
  unfold need at h; split_ifs at h <;> omega

lemma cap_le (c : ℕ → ℕ) (v x n : ℕ) (hn : n ≤ 3) (hx : x = v → n = 3 → capv x = 4) :
    (n ≤ avl (fun y => min (c y) (capv y)) v x) ↔ (n ≤ avl c v x) := by
  simp only [avl]
  rcases capv_cases x with h | h
  · rw [h]
    split_ifs with hxv
    · have : n ≠ 3 := fun h3 => by have := hx hxv h3; omega
      omega
    · omega
  · rw [h]
    split_ifs <;> omega

lemma availN_cap (c : ℕ → ℕ) (v a b : ℕ) (_hv : v < 6) (_ha : a < 6) (_hb : b < 6) :
    availN (fun x => min (c x) (capv x)) v a b = availN c v a b := by
  have hx : ∀ x, x = v → need a b (thd v a b) x = 3 → capv x = 4 := by
    intro x hxv h3
    obtain ⟨h1, h2, h3'⟩ := need_three _ _ _ _ h3
    unfold capv
    rw [if_pos]
    unfold thd at h3'
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [availN, Bool.and_eq_true, decide_eq_true_eq]
  rw [cap_le c v a _ (need_le _ _ _ _) (hx a), cap_le c v b _ (need_le _ _ _ _) (hx b),
    cap_le c v _ _ (need_le _ _ _ _) (hx _)]

lemma QBn_cap (c : ℕ → ℕ) : QBn (fun x => min (c x) (capv x)) = QBn c := by
  apply Bool.eq_iff_iff.mpr
  rw [QBn_iff, QBn_iff]
  have h0 : ∀ v, min (c v) (capv v) = 0 ↔ c v = 0 := by
    intro v; rcases capv_cases v with h | h <;> rw [h] <;> omega
  constructor
  · intro H v hv
    rcases H v hv with h1 | ⟨a, ha, b, hb, h2⟩
    · exact Or.inl ((h0 v).mp h1)
    · exact Or.inr ⟨a, ha, b, hb, by rw [← availN_cap c v a b hv ha hb]; exact h2⟩
  · intro H v hv
    rcases H v hv with h1 | ⟨a, ha, b, hb, h2⟩
    · exact Or.inl ((h0 v).mpr h1)
    · exact Or.inr ⟨a, ha, b, hb, by rw [availN_cap c v a b hv ha hb]; exact h2⟩

/-! ### From arrangements to multiplicities -/

/-- The number of positions of s holding the number v. -/
def cnt {N : ℕ} (s : Fin N → Fin 6) (v : ℕ) : ℕ :=
  (Finset.univ.filter fun i => (s i : ℕ) = v).card

lemma cnt_split {N : ℕ} (s : Fin N → Fin 6) (i : Fin N) (x : ℕ) :
    cnt s x = (Finset.univ.filter fun j => j ≠ i ∧ (s j : ℕ) = x).card +
      if (s i : ℕ) = x then 1 else 0 := by
  unfold cnt
  split_ifs with h
  · have e : Finset.univ.filter (fun j => (s j : ℕ) = x) =
        insert i (Finset.univ.filter fun j => j ≠ i ∧ (s j : ℕ) = x) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr ⟨hji, hj⟩
      · rintro (rfl | ⟨_, hj⟩)
        · exact h
        · exact hj
    rw [e, Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      refine ⟨?_, hj⟩
      rintro rfl
      exact h hj
    · exact fun hj => hj.2

/-- The positions other than i holding x. -/
def T {N : ℕ} (s : Fin N → Fin 6) (i : Fin N) (x : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j => j ≠ i ∧ (s j : ℕ) = x

lemma mem_T {N : ℕ} (s : Fin N → Fin 6) (i : Fin N) (x : ℕ) (j : Fin N) :
    j ∈ T s i x ↔ j ≠ i ∧ (s j : ℕ) = x := by
  simp [T]

lemma tri_iff {N : ℕ} (s : Fin N → Fin 6) (i : Fin N) (a b d : ℕ) :
    (∃ j₁ j₂ j₃ : Fin N, j₁ ≠ i ∧ j₂ ≠ i ∧ j₃ ≠ i ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
      (s j₁ : ℕ) = a ∧ (s j₂ : ℕ) = b ∧ (s j₃ : ℕ) = d) ↔
    (need a b d a ≤ (T s i a).card ∧ need a b d b ≤ (T s i b).card ∧
      need a b d d ≤ (T s i d).card) := by
  by_cases hab : a = b <;> by_cases had : a = d <;> by_cases hbd : b = d
  · subst hab; subst had
    simp only [need, eq_self_iff_true, if_true]
    constructor
    · rintro ⟨j₁, j₂, j₃, h₁, h₂, h₃, h12, h13, h23, e₁, e₂, e₃⟩
      have : 2 < (T s i a).card := Finset.two_lt_card_iff.mpr ⟨j₁, j₂, j₃,
        (mem_T _ _ _ _).mpr ⟨h₁, e₁⟩, (mem_T _ _ _ _).mpr ⟨h₂, e₂⟩, (mem_T _ _ _ _).mpr ⟨h₃, e₃⟩,
        h12, h13, h23⟩
      omega
    · rintro ⟨h, -, -⟩
      obtain ⟨j₁, j₂, j₃, m₁, m₂, m₃, h12, h13, h23⟩ :=
        Finset.two_lt_card_iff.mp (show 2 < (T s i a).card by omega)
      rw [mem_T] at m₁ m₂ m₃
      exact ⟨j₁, j₂, j₃, m₁.1, m₂.1, m₃.1, h12, h13, h23, m₁.2, m₂.2, m₃.2⟩
  · exfalso; exact hbd (hab.symm.trans had)
  · exfalso; exact had (hab.trans hbd)
  · subst hab
    simp only [need, eq_self_iff_true, if_true, if_neg had, if_neg (Ne.symm had)]
    constructor
    · rintro ⟨j₁, j₂, j₃, h₁, h₂, h₃, h12, h13, h23, e₁, e₂, e₃⟩
      have : 1 < (T s i a).card := Finset.one_lt_card_iff.mpr ⟨j₁, j₂,
        (mem_T _ _ _ _).mpr ⟨h₁, e₁⟩, (mem_T _ _ _ _).mpr ⟨h₂, e₂⟩, h12⟩
      have : 0 < (T s i d).card := Finset.card_pos.mpr ⟨j₃, (mem_T _ _ _ _).mpr ⟨h₃, e₃⟩⟩
      omega
    · rintro ⟨h, -, h'⟩
      obtain ⟨j₁, j₂, m₁, m₂, h12⟩ := Finset.one_lt_card_iff.mp (show 1 < (T s i a).card by omega)
      obtain ⟨j₃, m₃⟩ := Finset.card_pos.mp (show 0 < (T s i d).card by omega)
      rw [mem_T] at m₁ m₂ m₃
      refine ⟨j₁, j₂, j₃, m₁.1, m₂.1, m₃.1, h12, ?_, ?_, m₁.2, m₂.2, m₃.2⟩
      · rintro rfl; exact had (m₁.2.symm.trans m₃.2)
      · rintro rfl; exact had (m₂.2.symm.trans m₃.2)
  · exfalso; exact hab (had.trans hbd.symm)
  · subst had
    simp only [need, eq_self_iff_true, if_true, if_neg hab, if_neg (Ne.symm hab)]
    constructor
    · rintro ⟨j₁, j₂, j₃, h₁, h₂, h₃, h12, h13, h23, e₁, e₂, e₃⟩
      have : 1 < (T s i a).card := Finset.one_lt_card_iff.mpr ⟨j₁, j₃,
        (mem_T _ _ _ _).mpr ⟨h₁, e₁⟩, (mem_T _ _ _ _).mpr ⟨h₃, e₃⟩, h13⟩
      have : 0 < (T s i b).card := Finset.card_pos.mpr ⟨j₂, (mem_T _ _ _ _).mpr ⟨h₂, e₂⟩⟩
      omega
    · rintro ⟨h, h', -⟩
      obtain ⟨j₁, j₃, m₁, m₃, h13⟩ := Finset.one_lt_card_iff.mp (show 1 < (T s i a).card by omega)
      obtain ⟨j₂, m₂⟩ := Finset.card_pos.mp (show 0 < (T s i b).card by omega)
      rw [mem_T] at m₁ m₂ m₃
      refine ⟨j₁, j₂, j₃, m₁.1, m₂.1, m₃.1, ?_, h13, ?_, m₁.2, m₂.2, m₃.2⟩
      · rintro rfl; exact hab (m₁.2.symm.trans m₂.2)
      · rintro rfl; exact hab (m₃.2.symm.trans m₂.2)
  · subst hbd
    simp only [need, eq_self_iff_true, if_true, if_neg hab, if_neg (Ne.symm hab)]
    constructor
    · rintro ⟨j₁, j₂, j₃, h₁, h₂, h₃, h12, h13, h23, e₁, e₂, e₃⟩
      have : 1 < (T s i b).card := Finset.one_lt_card_iff.mpr ⟨j₂, j₃,
        (mem_T _ _ _ _).mpr ⟨h₂, e₂⟩, (mem_T _ _ _ _).mpr ⟨h₃, e₃⟩, h23⟩
      have : 0 < (T s i a).card := Finset.card_pos.mpr ⟨j₁, (mem_T _ _ _ _).mpr ⟨h₁, e₁⟩⟩
      omega
    · rintro ⟨h', h, -⟩
      obtain ⟨j₂, j₃, m₂, m₃, h23⟩ := Finset.one_lt_card_iff.mp (show 1 < (T s i b).card by omega)
      obtain ⟨j₁, m₁⟩ := Finset.card_pos.mp (show 0 < (T s i a).card by omega)
      rw [mem_T] at m₁ m₂ m₃
      refine ⟨j₁, j₂, j₃, m₁.1, m₂.1, m₃.1, ?_, ?_, h23, m₁.2, m₂.2, m₃.2⟩
      · rintro rfl; exact hab (m₁.2.symm.trans m₂.2)
      · rintro rfl; exact hab (m₁.2.symm.trans m₃.2)
  · simp only [need, eq_self_iff_true, if_true, if_neg hab, if_neg (Ne.symm hab), if_neg had, if_neg (Ne.symm had),
      if_neg hbd, if_neg (Ne.symm hbd)]
    constructor
    · rintro ⟨j₁, j₂, j₃, h₁, h₂, h₃, h12, h13, h23, e₁, e₂, e₃⟩
      have : 0 < (T s i a).card := Finset.card_pos.mpr ⟨j₁, (mem_T _ _ _ _).mpr ⟨h₁, e₁⟩⟩
      have : 0 < (T s i b).card := Finset.card_pos.mpr ⟨j₂, (mem_T _ _ _ _).mpr ⟨h₂, e₂⟩⟩
      have : 0 < (T s i d).card := Finset.card_pos.mpr ⟨j₃, (mem_T _ _ _ _).mpr ⟨h₃, e₃⟩⟩
      omega
    · rintro ⟨h₁, h₂, h₃⟩
      obtain ⟨j₁, m₁⟩ := Finset.card_pos.mp (show 0 < (T s i a).card by omega)
      obtain ⟨j₂, m₂⟩ := Finset.card_pos.mp (show 0 < (T s i b).card by omega)
      obtain ⟨j₃, m₃⟩ := Finset.card_pos.mp (show 0 < (T s i d).card by omega)
      rw [mem_T] at m₁ m₂ m₃
      refine ⟨j₁, j₂, j₃, m₁.1, m₂.1, m₃.1, ?_, ?_, ?_, m₁.2, m₂.2, m₃.2⟩
      · rintro rfl; exact hab (m₁.2.symm.trans m₂.2)
      · rintro rfl; exact had (m₁.2.symm.trans m₃.2)
      · rintro rfl; exact hbd (m₂.2.symm.trans m₃.2)

lemma avl_T {N : ℕ} (s : Fin N → Fin 6) (i : Fin N) (x : ℕ) :
    avl (cnt s) (s i) x = (T s i x).card := by
  rw [avl, cnt_split s i x, T]
  by_cases h : x = (s i : ℕ)
  · rw [if_pos h, if_pos h.symm]; omega
  · rw [if_neg h, if_neg (Ne.symm h)]; omega

lemma avail_sem {N : ℕ} (s : Fin N → Fin 6) (i : Fin N) (a b : ℕ) :
    availN (cnt s) (s i) a b = true ↔ ∃ j₁ j₂ j₃ : Fin N, j₁ ≠ i ∧ j₂ ≠ i ∧ j₃ ≠ i ∧
      j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
      (s j₁ : ℕ) = a ∧ (s j₂ : ℕ) = b ∧ (s j₃ : ℕ) = thd (s i) a b := by
  rw [tri_iff]
  simp only [availN, Bool.and_eq_true, decide_eq_true_eq, avl_T, and_assoc]

lemma good_iff {N : ℕ} (s : Fin N → Fin 6) :
    (∀ i : Fin N, ∃ j₁ j₂ j₃ : Fin N, j₁ ≠ i ∧ j₂ ≠ i ∧ j₃ ≠ i ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
      ((s j₁ : ℕ) + (s j₂ : ℕ) + (s j₃ : ℕ)) % 6 = (s i : ℕ)) ↔ QBn (cnt s) = true := by
  rw [QBn_iff]
  have hP : ∀ i : Fin N, (∃ j₁ j₂ j₃ : Fin N, j₁ ≠ i ∧ j₂ ≠ i ∧ j₃ ≠ i ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧
      j₂ ≠ j₃ ∧ ((s j₁ : ℕ) + (s j₂ : ℕ) + (s j₃ : ℕ)) % 6 = (s i : ℕ)) ↔
      ∃ a < 6, ∃ b < 6, availN (cnt s) (s i) a b = true := by
    intro i
    simp only [avail_sem]
    constructor
    · rintro ⟨j₁, j₂, j₃, h₁, h₂, h₃, h12, h13, h23, he⟩
      have := (s i).is_lt
      have := (s j₁).is_lt
      have := (s j₂).is_lt
      have := (s j₃).is_lt
      exact ⟨s j₁, (s j₁).is_lt, s j₂, (s j₂).is_lt, j₁, j₂, j₃, h₁, h₂, h₃, h12, h13, h23, rfl,
        rfl, by unfold thd; omega⟩
    · rintro ⟨a, ha, b, hb, j₁, j₂, j₃, h₁, h₂, h₃, h12, h13, h23, e₁, e₂, e₃⟩
      have := (s i).is_lt
      refine ⟨j₁, j₂, j₃, h₁, h₂, h₃, h12, h13, h23, ?_⟩
      rw [e₁, e₂, e₃]
      unfold thd
      omega
  constructor
  · intro H v hv
    by_cases h0 : cnt s v = 0
    · exact Or.inl h0
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      right
      rw [← hi]
      exact (hP i).mp (H i)
  · intro H i
    rw [hP]
    rcases H (s i) (s i).is_lt with h0 | h
    · exfalso
      have : 0 < cnt s (s i) := Finset.card_pos.mpr ⟨i, by simp⟩
      omega
    · exact h

/-! ### Arrangements and multiplicity vectors -/

/-- The multiplicities of the numbers of s, as a finitely supported function. -/
noncomputable def mult {N : ℕ} (s : Fin N → Fin 6) : Fin 6 →₀ ℕ :=
  Multiset.toFinsupp (Multiset.map s Finset.univ.val)

/-- A multiplicity vector read on ℕ (zero from 6 on). -/
def fz (f : Fin 6 →₀ ℕ) (v : ℕ) : ℕ := if h : v < 6 then f ⟨v, h⟩ else 0

lemma mult_apply {N : ℕ} (s : Fin N → Fin 6) (v : Fin 6) : mult s v = cnt s v := by
  rw [mult, Multiset.toFinsupp_apply, Multiset.count_map, cnt, ← Finset.filter_val,
    Finset.card_val]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  exact eq_comm

lemma QBn_mult {N : ℕ} (s : Fin N → Fin 6) : QBn (fz (mult s)) = QBn (cnt s) := by
  apply QBn_congr
  intro v hv
  rw [fz, dif_pos hv, mult_apply]

lemma sum_mult {N : ℕ} (s : Fin N → Fin 6) : ∑ v, mult s v = N := by
  have := Multiset.toFinsupp_sum_eq (Multiset.map s Finset.univ.val)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  simp only [id] at this
  rw [mult, this, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]

lemma mult_inj {N : ℕ} (s s' : Fin N → Fin 6) (hs : Monotone s) (hs' : Monotone s')
    (h : mult s = mult s') : s = s' := by
  have h1 : Multiset.map s Finset.univ.val = Multiset.map s' Finset.univ.val :=
    Multiset.toFinsupp.injective h
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h1
  exact List.ofFn_injective (h1.eq_of_sortedLE hs.sortedLE_ofFn hs'.sortedLE_ofFn)

/-- The count for arrangements of N numbers. -/
noncomputable def G (N : ℕ) : ℕ := Nat.card {x : Fin N → Fin 6 // OMA.S_oeis_a183900.Good x}

lemma card_good (N : ℕ) : G N =
      (((Finset.univ : Finset (Fin 6)).finsuppAntidiag N).filter
        fun f => QBn (fz f) = true).card := by
  classical
  rw [G, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Finset.card_bij (fun s _ => mult s)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag, QBn_mult, ← good_iff]
    exact ⟨⟨sum_mult s, Finset.subset_univ _⟩, hs.2⟩
  · intro s hs s' hs' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
    exact mult_inj s s' hs.1 hs'.1 h
  · intro f hf
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hf
    obtain ⟨⟨hsum, -⟩, hq⟩ := hf
    have hM : (Finsupp.toMultiset f).card = N := by
      rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact hsum
    set L := (Finsupp.toMultiset f).sort (· ≤ ·) with hLdef
    have hL : L.length = N := by rw [hLdef, Multiset.length_sort, hM]
    set s : Fin N → Fin 6 := fun i => L.get (Fin.cast hL.symm i) with hsdef
    have hofn : List.ofFn s = L := by
      rw [List.ofFn_congr hL.symm s]
      exact List.ofFn_get L
    have hmono : Monotone s := by
      rw [← List.sortedLE_ofFn_iff, hofn, List.sortedLE_iff_pairwise]
      exact Multiset.pairwise_sort _ _
    have hmult : mult s = f := by
      rw [mult, Fin.univ_val_map, hofn, hLdef, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
    refine ⟨s, ?_, hmult⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hmono, ?_⟩
    rw [good_iff, ← QBn_mult, hmult]
    exact hq

/-! ### Generating functions of capped multiplicities -/

/-- Number of values a capped multiplicity of v can take. -/
def nn (i : Fin 6) : ℕ := capv i + 1

/-- A capped multiplicity vector read on ℕ. -/
def τz (τ : (i : Fin 6) → Fin (nn i)) (v : ℕ) : ℕ := if h : v < 6 then τ ⟨v, h⟩ else 0

/-- The series of the multiplicities r of v whose cap is j. -/
noncomputable def hs (v j : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun r => if min r (capv v) = j then 1 else 0

/-- The capped multiplicity vector of f. -/
def capτ (f : Fin 6 →₀ ℕ) : (i : Fin 6) → Fin (nn i) :=
  fun i => ⟨min (f i) (capv i), by simp only [nn]; omega⟩

/-- The series of the numbers of admissible multiplicity vectors, by their capped vector. -/
noncomputable def GS : PowerSeries ℤ :=
  ∑ τ : (i : Fin 6) → Fin (nn i), if QBn (τz τ) = true then ∏ i : Fin 6, hs i (τ i) else 0

lemma coeff_GS (N : ℕ) : PowerSeries.coeff N GS =
    ((((Finset.univ : Finset (Fin 6)).finsuppAntidiag N).filter
        fun f => QBn (fz f) = true).card : ℤ) := by
  rw [GS, map_sum]
  have h1 : ∀ τ : (i : Fin 6) → Fin (nn i), PowerSeries.coeff N
      (if QBn (τz τ) = true then ∏ i : Fin 6, hs i (τ i) else 0) =
      ∑ f ∈ (Finset.univ : Finset (Fin 6)).finsuppAntidiag N,
        if QBn (τz τ) = true ∧ capτ f = τ then (1 : ℤ) else 0 := by
    intro τ
    split_ifs with hq
    · rw [PowerSeries.coeff_prod]
      apply Finset.sum_congr rfl
      intro f _
      simp only [hs, PowerSeries.coeff_mk]
      rw [Finset.prod_boole]
      congr 1
      apply propext
      simp only [Finset.mem_univ, true_implies, hq, true_and]
      constructor
      · intro h
        funext i
        exact Fin.ext (h i)
      · intro h i
        rw [← h]
        rfl
    · simp [hq]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro f _
  have h2 : ∀ τ : (i : Fin 6) → Fin (nn i),
      (QBn (τz τ) = true ∧ capτ f = τ) ↔ (τ = capτ f ∧ QBn (fz f) = true) := by
    intro τ
    constructor
    · rintro ⟨hq, rfl⟩
      refine ⟨rfl, ?_⟩
      rw [← QBn_cap, ← hq]
      apply QBn_congr
      intro v hv
      simp [τz, fz, dif_pos hv, capτ]
    · rintro ⟨rfl, hq⟩
      refine ⟨?_, rfl⟩
      rw [← hq, ← QBn_cap (fz f)]
      apply QBn_congr
      intro v hv
      simp [τz, fz, dif_pos hv, capτ]
  simp_rw [h2, ite_and]
  rw [Finset.sum_ite_eq']
  simp

/-! ### Clearing the denominator -/

/-- (1 - x) times the series `hs v j`, a polynomial. -/
noncomputable def hp (v j : ℕ) : Polynomial ℤ :=
  if j < capv v then Polynomial.X ^ j - Polynomial.X ^ (j + 1) else Polynomial.X ^ j

lemma one_sub_X_mul_hs (v j : ℕ) (hj : j ≤ capv v) :
    (1 - PowerSeries.X) * hs v j = (hp v j : PowerSeries ℤ) := by
  ext r
  rw [sub_mul, one_mul, map_sub, Polynomial.coeff_coe]
  cases r with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, sub_zero, hs, PowerSeries.coeff_mk, hp]
    have := capv v
    split_ifs <;> simp [Polynomial.coeff_X_pow] <;> omega
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul, hs, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hp]
    split_ifs <;> simp [Polynomial.coeff_X_pow] <;> omega

/-- The numerator: the sum over admissible capped vectors of the cleared products. -/
noncomputable def Ptot : Polynomial ℤ :=
  ∑ τ : (i : Fin 6) → Fin (nn i), if QBn (τz τ) = true then ∏ i : Fin 6, hp i (τ i) else 0

lemma GS_mul : GS * (1 - PowerSeries.X) ^ 6 = (Ptot : PowerSeries ℤ) := by
  have h9 : (1 - PowerSeries.X : PowerSeries ℤ) ^ 6 = ∏ _i : Fin 6, (1 - PowerSeries.X) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h9, GS, Finset.sum_mul, Ptot, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  apply Finset.sum_congr rfl
  intro τ _
  split_ifs
  · rw [map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_comm, Polynomial.coeToPowerSeries.ringHom_apply,
      one_sub_X_mul_hs i (τ i) (by have := (τ i).is_lt; simp only [nn] at this; omega)]
  · simp

/-! ### A polynomial with small coefficients is fixed by one value -/

lemma kron (B : ℤ) (hB : 0 < B) : ∀ (d : ℕ) (p : Polynomial ℤ), p.natDegree < d →
    (∀ k, |p.coeff k| < B) → p.eval B = 0 → p = 0 := by
  intro d
  induction d with
  | zero => intro p hd; omega
  | succ d ih =>
    intro p hd hc he
    have hdec := Polynomial.divX_mul_X_add p
    have e2 : p.divX.eval B * B + p.coeff 0 = 0 := by
      rw [← he]
      conv_rhs => rw [← hdec]
      simp
    have h0 : p.coeff 0 = 0 :=
      Int.eq_zero_of_abs_lt_dvd ⟨-p.divX.eval B, by linarith⟩ (hc 0)
    by_cases hp0 : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, h0, map_zero]
    · have h1 : p.divX.eval B = 0 := by
        rw [h0, add_zero] at e2
        exact (mul_eq_zero.mp e2).resolve_right hB.ne'
      have hq : p.divX = 0 := ih _ (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega)
        (fun k => by rw [Polynomial.coeff_divX]; exact hc _) h1
      rw [← hdec, hq, h0]
      simp

lemma natDegree_hp (v j : ℕ) (hj : j ≤ 4) : (hp v j).natDegree ≤ 5 := by
  unfold hp
  split_ifs
  · refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow]
    omega
  · rw [Polynomial.natDegree_X_pow]
    omega

lemma coeff_hp_mul (v j : ℕ) (p : Polynomial ℤ) (M : ℤ) (hp' : ∀ k, |p.coeff k| ≤ M) (k : ℕ) :
    |(hp v j * p).coeff k| ≤ 2 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hp' 0)
  unfold hp
  split_ifs
  · rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    refine (abs_sub _ _).trans ?_
    have e : ∀ (c : Prop) [Decidable c] (k' : ℕ), |(if c then p.coeff k' else 0)| ≤ M := by
      intro c _ k'
      split_ifs
      · exact hp' _
      · simpa using hM
    linarith [e (j ≤ k) (k - j), e (j + 1 ≤ k) (k - (j + 1))]
  · rw [Polynomial.coeff_X_pow_mul']
    split_ifs
    · linarith [hp' (k - j)]
    · simp; linarith

lemma coeff_prod_hp (τ : (i : Fin 6) → Fin (nn i)) (s : Finset (Fin 6)) (k : ℕ) :
    |(∏ i ∈ s, hp i (τ i)).coeff k| ≤ 2 ^ s.card := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm _ 2]
    exact coeff_hp_mul _ _ _ _ ih k

lemma card_τ : Fintype.card ((i : Fin 6) → Fin (nn i)) = 6400 := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rfl

lemma coeff_Ptot (k : ℕ) : |Ptot.coeff k| ≤ 6400 * 64 := by
  rw [Ptot, Polynomial.finset_sum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ τ : (i : Fin 6) → Fin (nn i),
      |(if QBn (τz τ) = true then ∏ i : Fin 6, hp i (τ i) else 0).coeff k| ≤ 64 := by
    intro τ
    split_ifs
    · have := coeff_prod_hp τ Finset.univ k
      rw [Finset.card_univ, Fintype.card_fin] at this
      norm_num at this ⊢
      exact this
    · simp
  refine (Finset.sum_le_sum fun τ _ => this τ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, card_τ]
  norm_num

lemma natDegree_Ptot : Ptot.natDegree ≤ 30 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro τ _
  split_ifs
  · refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun (i : Fin 6) _ => natDegree_hp i (τ i) (by
      have := (τ i).is_lt
      simp only [nn, capv] at this
      split_ifs at this <;> omega)).trans ?_
    simp
  · simp

/-- The numerator of the entry, times x^4, plus (1 - x)^6. -/
def pc (k : ℕ) : ℤ :=
  [1, -6, 15, -20, 18, 0, 32, -116, 102, -38, 59, -78, 38, -6].getD k 0

/-- The polynomial with coefficients `pc`. -/
noncomputable def Pp : Polynomial ℤ :=
  ∑ k ∈ Finset.range 14, Polynomial.C (pc k) * Polynomial.X ^ k

lemma coeff_Pp (k : ℕ) : |Pp.coeff k| ≤ 400 := by
  rw [Pp, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · simp only [Finset.mem_range] at h
    interval_cases k <;> simp [pc] <;> norm_num
  · simp

lemma natDegree_Pp : Pp.natDegree ≤ 30 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  simp only [Finset.mem_range] at hk
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  omega

/-- The evaluation point. -/
def BB : ℤ := 2 ^ 30

lemma Ptot_eq (he : Ptot.eval BB = Pp.eval BB) : Ptot = Pp := by
  have := kron BB (by norm_num [BB]) 31 (Ptot - Pp)
    ((Polynomial.natDegree_sub_le _ _).trans_lt (by
      have := natDegree_Ptot
      have := natDegree_Pp
      omega))
    (fun k => by
      rw [Polynomial.coeff_sub]
      refine (abs_sub _ _).trans_lt ?_
      have := coeff_Ptot k
      have := coeff_Pp k
      norm_num [BB]
      linarith)
    (by rw [Polynomial.eval_sub, he, sub_self])
  exact sub_eq_zero.mp this

/-! ### The value at 2^30, computed -/

/-- (hp v j)(2^30) for v = 0, 3. -/
def ev4 (j : ℕ) : ℤ :=
  if j = 0 then -1073741823 else if j = 1 then -1152921503533105152 else
    if j = 2 then -1237940038132458770292277248 else if j = 3 then -1329227994546975833618426785381220352 else 1329227995784915872903807060280344576

/-- (hp v j)(2^30) for the other v. -/
def ev3 (j : ℕ) : ℤ :=
  if j = 0 then -1073741823 else if j = 1 then -1152921503533105152 else
    if j = 2 then -1237940038132458770292277248 else 1237940039285380274899124224

/-- The summand at a capped vector with entries d0, ..., d5. -/
def G6 (d0 d1 d2 d3 d4 d5 : ℕ) : ℤ :=
  if QBn (fun v => if v = 0 then d0 else if v = 1 then d1 else if v = 2 then d2 else
      if v = 3 then d3 else if v = 4 then d4 else d5) then
    ev4 d0 * ev3 d1 * ev3 d2 * ev4 d3 * ev3 d4 * ev3 d5
  else 0

/-- The summand at the capped vector with mixed-radix code t (radices 5, 4, 4, 5, 4, 4). -/
def F (t : ℕ) : ℤ :=
  G6 (t % 5) (t / 5 % 4) (t / 20 % 4) (t / 80 % 5) (t / 400 % 4) (t / 1600 % 4)

/-- F a + F (a + 1) + ... + F (a + n - 1). -/
def loopSum (a : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => F a + loopSum (a + 1) n

lemma loopSum_eq (n : ℕ) : ∀ a, loopSum a n = ∑ l ∈ Finset.range n, F (a + l) := by
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    rw [loopSum, ih, Finset.sum_range_succ', add_zero, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [show a + 1 + l = a + (l + 1) by omega]

lemma range_split (f : ℕ → ℤ) (n m : ℕ) : ∑ t ∈ Finset.range (n * m), f t =
    ∑ h ∈ Finset.range m, ∑ l ∈ Finset.range n, f (n * h + l) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The place values of the mixed-radix code. -/
def Wv : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 20
  | 3 => 80
  | 4 => 400
  | _ => 1600

/-- The capped vector with code t. -/
def dτ (t : ℕ) : (i : Fin 6) → Fin (nn i) :=
  fun i => ⟨t / Wv i % nn i, Nat.mod_lt _ (by simp [nn])⟩

lemma dτ_inj : Function.Injective (fun t : Fin 6400 => dτ t) := by
  intro t t' h
  have hd : ∀ i : Fin 6, (t : ℕ) / Wv i % nn i = (t' : ℕ) / Wv i % nn i :=
    fun i => congrArg Fin.val (congrFun h i)
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  have h4 := hd 4
  have h5 := hd 5
  simp only [nn, capv, Wv, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 h3 h4 h5
  norm_num at h0 h1 h2 h3 h4 h5
  apply Fin.ext
  have := t.is_lt
  have := t'.is_lt
  omega

lemma dτ_bij : Function.Bijective (fun t : Fin 6400 => dτ t) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨dτ_inj, by rw [Fintype.card_fin, card_τ]⟩

lemma eval_hp4 (v j : ℕ) (hv : v = 0 ∨ v = 3) (hj : j < 5) : (hp v j).eval BB = ev4 j := by
  have hc : capv v = 4 := by unfold capv; rw [if_pos hv]
  interval_cases j <;> simp [hp, hc, ev4, BB]

lemma eval_hp3 (v j : ℕ) (hv : ¬(v = 0 ∨ v = 3)) (hj : j < 4) : (hp v j).eval BB = ev3 j := by
  have hc : capv v = 3 := by unfold capv; rw [if_neg hv]
  interval_cases j <;> simp [hp, hc, ev3, BB]

lemma eval_Ptot : Ptot.eval BB = ∑ t ∈ Finset.range 6400, F t := by
  rw [Ptot, Polynomial.eval_finset_sum, ← Fin.sum_univ_eq_sum_range F 6400]
  symm
  apply Fintype.sum_bijective _ dτ_bij
  intro t
  rw [apply_ite (Polynomial.eval BB), Polynomial.eval_prod, Polynomial.eval_zero]
  have hq : QBn (τz (dτ t)) = QBn (fun v => if v = 0 then (t : ℕ) % 5 else
      if v = 1 then (t : ℕ) / 5 % 4 else if v = 2 then (t : ℕ) / 20 % 4 else
      if v = 3 then (t : ℕ) / 80 % 5 else if v = 4 then (t : ℕ) / 400 % 4 else
      (t : ℕ) / 1600 % 4) := by
    apply QBn_congr
    intro v hv
    interval_cases v <;> simp [τz, dτ, Wv, nn, capv]
  have hf : ∀ i : Fin 6, Polynomial.eval BB (hp i (dτ t i)) =
      if (i : ℕ) = 0 ∨ (i : ℕ) = 3 then ev4 ((t : ℕ) / Wv i % 5)
      else ev3 ((t : ℕ) / Wv i % 4) := by
    intro i
    split_ifs with hi
    · have e : ((dτ t i : ℕ)) = (t : ℕ) / Wv i % 5 := by
        have hc : capv i = 4 := by unfold capv; rw [if_pos hi]
        simp [dτ, nn, hc]
      rw [e]
      exact eval_hp4 _ _ hi (Nat.mod_lt _ (by norm_num))
    · have e : ((dτ t i : ℕ)) = (t : ℕ) / Wv i % 4 := by
        have hc : capv i = 3 := by unfold capv; rw [if_neg hi]
        simp [dτ, nn, hc]
      rw [e]
      exact eval_hp3 _ _ hi (Nat.mod_lt _ (by norm_num))
  have hpr : ∏ i : Fin 6, Polynomial.eval BB (hp i (dτ t i)) =
      ev4 ((t : ℕ) % 5) * ev3 ((t : ℕ) / 5 % 4) * ev3 ((t : ℕ) / 20 % 4) *
        ev4 ((t : ℕ) / 80 % 5) * ev3 ((t : ℕ) / 400 % 4) * ev3 ((t : ℕ) / 1600 % 4) := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, hf]
    simp [Wv]
    ring
  unfold F G6
  rw [hq, hpr]

set_option maxRecDepth 100000 in
lemma chunk0 : loopSum (800 * 0) 800 = -2521728375432363477115376847048036899289007999165023620487351735159898219865995695495742776589714556862834452136460287 := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk1 : loopSum (800 * 1) 800 = -2521728380129448629539538970425214330748631162863915907172096485681765400251085664904976088705176794680906684601204736 := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk2 : loopSum (800 * 2) 800 = -2521728389523618912515356032497565174574896885492449230772653774266862697995001852736184135760368799666451820031508480 := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk3 : loopSum (800 * 3) 800 = -2521728384826533773214698219114775767452115301662186433124185144712776330900031619109504856094534206633151743861456896 := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk4 : loopSum (800 * 4) 800 = -5043456772001610124828728196182648589797793071947755299679115886830505209724308340305223642057056580854657885763796992 := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk5 : loopSum (800 * 5) 800 = -2521728384826533768840196789919111642212082359400923594452885401505704620601001133060278802122661975983087943327678464 := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk6 : loopSum (800 * 6) 800 = 7045627722074491006642658491597046607421652959382834256435963478573191056290742697257345579540599457301135360 := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk7 : loopSum (800 * 7) 800 = 2521728389523618921264358897000001319909944465970871258300326802481593511140019452642580413215472334203107730599706624 := by decide +kernel

lemma sum_F : ∑ t ∈ Finset.range 6400, F t = Pp.eval BB := by
  rw [show (6400 : ℕ) = 800 * 8 from rfl, range_split]
  simp only [← loopSum_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7,
    Pp, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, pc, BB]
  norm_num

/-! ### Assembly -/

lemma Ptot_Pp : Ptot = Pp := Ptot_eq (by rw [eval_Ptot, sum_F])

lemma mk_G : PowerSeries.mk (fun N => (G N : ℤ)) = GS := by
  ext N
  rw [PowerSeries.coeff_mk, coeff_GS, card_good]

lemma G0 : G 0 = 1 := by
  rw [G, Nat.card_eq_one_iff_exists]
  exact ⟨⟨Fin.elim0, fun a _ _ => a.elim0, fun i => i.elim0⟩,
    fun y => Subtype.ext (funext fun i => i.elim0)⟩

lemma G_small (N : ℕ) (h1 : 1 ≤ N) (h3 : N ≤ 3) : G N = 0 := by
  rw [G, Nat.card_eq_zero]
  left
  constructor
  rintro ⟨x, -, hx⟩
  obtain ⟨j₁, j₂, j₃, e₁, e₂, e₃, e12, e13, e23, -⟩ := hx ⟨0, by omega⟩
  rw [Ne, Fin.ext_iff] at e₁ e₂ e₃ e12 e13 e23
  have := j₁.is_lt
  have := j₂.is_lt
  have := j₃.is_lt
  simp only at e₁ e₂ e₃
  omega

lemma mk_G_eq : PowerSeries.mk (fun N => (G N : ℤ)) =
    1 + PowerSeries.X ^ 3 *
      PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a183900.a n : ℤ)) := by
  ext N
  rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  rcases N with _ | _ | _ | _ | n
  · simp [G0]
  · simp [G_small 1 (by norm_num) (by norm_num)]
  · simp [G_small 2 (by norm_num) (by norm_num)]
  · simp [G_small 3 (by norm_num) (by norm_num)]
  · rw [if_neg (by omega), if_pos (by omega), PowerSeries.coeff_mk, zero_add,
      show n + 1 + 1 + 1 + 1 - 3 = n + 1 by omega, if_neg (by omega)]
    rfl

lemma Pp_poly : Pp = (1 - Polynomial.X) ^ 6 + Polynomial.X ^ 4 *
    (3 + 6 * Polynomial.X + 31 * Polynomial.X ^ 2 - 116 * Polynomial.X ^ 3 + 102 * Polynomial.X ^ 4 - 38 * Polynomial.X ^ 5 + 59 * Polynomial.X ^ 6 - 78 * Polynomial.X ^ 7 + 38 * Polynomial.X ^ 8 - 6 * Polynomial.X ^ 9) := by
  simp only [Pp, Finset.sum_range_succ, Finset.sum_range_zero, pc, List.getD_cons_zero,
    List.getD_cons_succ]
  simp only [map_neg, map_one, map_ofNat, map_zero]
  ring

lemma Pp_coe : (Pp : PowerSeries ℤ) = (1 - PowerSeries.X) ^ 6 + PowerSeries.X ^ 4 *
    (3 + 6 * PowerSeries.X + 31 * PowerSeries.X ^ 2 - 116 * PowerSeries.X ^ 3 + 102 * PowerSeries.X ^ 4 - 38 * PowerSeries.X ^ 5 + 59 * PowerSeries.X ^ 6 - 78 * PowerSeries.X ^ 7 + 38 * PowerSeries.X ^ 8 - 6 * PowerSeries.X ^ 9) := by
  rw [Pp_poly, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

lemma gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a183900.a n : ℤ)) *
    ((1 - PowerSeries.X) ^ 6 : PowerSeries ℤ) =
      PowerSeries.X * (3 + 6 * PowerSeries.X + 31 * PowerSeries.X ^ 2 - 116 * PowerSeries.X ^ 3 + 102 * PowerSeries.X ^ 4 - 38 * PowerSeries.X ^ 5 + 59 * PowerSeries.X ^ 6 - 78 * PowerSeries.X ^ 7 + 38 * PowerSeries.X ^ 8 - 6 * PowerSeries.X ^ 9) := by
  have h := GS_mul
  rw [← mk_G, mk_G_eq, Ptot_Pp, Pp_coe] at h
  apply mul_left_cancel₀ (pow_ne_zero 3 PowerSeries.X_ne_zero)
  linear_combination h

lemma recur (n : ℕ) (hn : 10 < n) :
    (OMA.S_oeis_a183900.a n : ℤ) = 6 * (OMA.S_oeis_a183900.a (n - 1) : ℤ) -
      15 * (OMA.S_oeis_a183900.a (n - 2) : ℤ) + 20 * (OMA.S_oeis_a183900.a (n - 3) : ℤ) -
      15 * (OMA.S_oeis_a183900.a (n - 4) : ℤ) + 6 * (OMA.S_oeis_a183900.a (n - 5) : ℤ) -
      (OMA.S_oeis_a183900.a (n - 6) : ℤ) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a183900.a n : ℤ))
    with hA
  have h := congrArg (PowerSeries.coeff n) gf
  have e1 : A * (1 - PowerSeries.X) ^ 6 = A - PowerSeries.C 6 * (A * PowerSeries.X ^ 1) +
      PowerSeries.C 15 * (A * PowerSeries.X ^ 2) - PowerSeries.C 20 * (A * PowerSeries.X ^ 3) +
      PowerSeries.C 15 * (A * PowerSeries.X ^ 4) - PowerSeries.C 6 * (A * PowerSeries.X ^ 5) +
      A * PowerSeries.X ^ 6 := by
    simp only [map_ofNat]
    ring
  have e2 : (PowerSeries.X * (3 + 6 * PowerSeries.X + 31 * PowerSeries.X ^ 2 - 116 * PowerSeries.X ^ 3 + 102 * PowerSeries.X ^ 4 - 38 * PowerSeries.X ^ 5 + 59 * PowerSeries.X ^ 6 - 78 * PowerSeries.X ^ 7 + 38 * PowerSeries.X ^ 8 - 6 * PowerSeries.X ^ 9) : PowerSeries ℤ) =
      PowerSeries.C 3 * PowerSeries.X ^ 1 + PowerSeries.C 6 * PowerSeries.X ^ 2 +
      PowerSeries.C 31 * PowerSeries.X ^ 3 - PowerSeries.C 116 * PowerSeries.X ^ 4 +
      PowerSeries.C 102 * PowerSeries.X ^ 5 - PowerSeries.C 38 * PowerSeries.X ^ 6 +
      PowerSeries.C 59 * PowerSeries.X ^ 7 - PowerSeries.C 78 * PowerSeries.X ^ 8 +
      PowerSeries.C 38 * PowerSeries.X ^ 9 - PowerSeries.C 6 * PowerSeries.X ^ 10 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2] at h
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, hA, PowerSeries.coeff_mk] at h
  simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
    show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega, if_true,
    show n ≠ 0 by omega, show n ≠ 1 by omega,
    show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega,
    show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega,
    show n ≠ 10 by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega,
    show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 5 ≠ 0 by omega,
    show n - 6 ≠ 0 by omega, if_false] at h
  simp only [PowerSeries.coeff_C, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega,
    show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 5 ≠ 0 by omega,
    show n - 6 ≠ 0 by omega, show n - 7 ≠ 0 by omega, show n - 8 ≠ 0 by omega,
    show n - 9 ≠ 0 by omega, show n - 10 ≠ 0 by omega, show 7 ≤ n by omega,
    show 8 ≤ n by omega, show 9 ≤ n by omega, show 10 ≤ n by omega, if_true, if_false] at h
  linear_combination h

theorem sol : type_of% @OMA.S_oeis_a183900.main := ⟨gf, recur⟩

end OMA.P183900

theorem OMA.solution : type_of% @OMA.S_oeis_a183900.main := OMA.P183900.sol
