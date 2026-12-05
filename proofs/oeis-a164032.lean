import OMAStatements.S_oeis_a164032
import Mathlib

/-!
Proof of both conjectures on OEIS A164032, following the argument N. J. A. Sloane sketches in
the entry.

* The 3 X 3 count at `(x, y)` of a product set `A ×ˢ A'` is the product of the 1-dimensional
  counts, and a product of naturals is 1 iff both factors are. So the automaton maps
  `A ×ˢ A` to `step1 A ×ˢ step1 A`, and generation `g` is `B g ×ˢ B g` for the 1-dimensional
  automaton `B` with the same rule. Hence `a n = (card (B (n-1)))^2`.
* `B (2^k) = {2^k, -2^k}` for `k >= 1`. Two translated copies at distance at least 4 evolve
  independently, so `B (2^k + i)` is two disjoint translates of `B i` while `i < 2^k`.
* For `k >= 2`, `B (2^k - 1)` is the box `[-(2^k-1), 2^k-1]` minus the multiples of 4, and one
  more step leaves only the two corner cells `±2^k` (the induction on `k`).
* Therefore `card (B (2^k + i)) = 2 * card (B i)`, which gives `a (2^k + j) = 4 * a j`, and the
  concatenation property follows by induction on the stage.
-/

namespace A164032Proof

open OMA.S_oeis_a164032

theorem mem_win (x y : ℤ) : y ∈ win x ↔ x - 1 ≤ y ∧ y ≤ x + 1 := by
  simp only [win, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Number of ON cells among `x - 1, x, x + 1`. -/
def cnt (A : Finset ℤ) (x : ℤ) : ℕ :=
  (if x - 1 ∈ A then 1 else 0) + (if x ∈ A then 1 else 0) + (if x + 1 ∈ A then 1 else 0)

theorem card_filt (A : Finset ℤ) (x : ℤ) :
    (A.filter (fun p => p ∈ win x)).card = cnt A x := by
  have : A.filter (fun p => p ∈ win x) = (win x).filter (fun p => p ∈ A) := by
    ext p
    simp only [Finset.mem_filter]
    tauto
  rw [this, Finset.card_filter, win,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton, cnt]
  ring

/-- The one-dimensional automaton with the same rule. -/
def step1 (A : Finset ℤ) : Finset ℤ :=
  (A.biUnion win).filter (fun x => (A.filter (fun p => p ∈ win x)).card = 1)

def B : ℕ → Finset ℤ
  | 0 => {0}
  | g + 1 => step1 (B g)

theorem B_succ (g : ℕ) : B (g + 1) = step1 (B g) := rfl

theorem mem_step1 (A : Finset ℤ) (x : ℤ) : x ∈ step1 A ↔ cnt A x = 1 := by
  rw [step1, Finset.mem_filter, card_filt]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [Finset.mem_biUnion]
    unfold cnt at h
    by_cases h1 : x - 1 ∈ A
    · exact ⟨x - 1, h1, (mem_win _ _).2 (by omega)⟩
    by_cases h2 : x ∈ A
    · exact ⟨x, h2, (mem_win _ _).2 (by omega)⟩
    by_cases h3 : x + 1 ∈ A
    · exact ⟨x + 1, h3, (mem_win _ _).2 (by omega)⟩
    simp [h1, h2, h3] at h

theorem mem_step (C : Finset (ℤ × ℤ)) (q : ℤ × ℤ) :
    q ∈ step C ↔ (C.filter (fun p => p ∈ box q)).card = 1 := by
  rw [step, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h
    have hpm : p ∈ C.filter (fun p => p ∈ box q) := by
      rw [hp]; exact Finset.mem_singleton_self p
    rw [Finset.mem_filter] at hpm
    rw [Finset.mem_biUnion]
    refine ⟨p, hpm.1, ?_⟩
    have h2 := hpm.2
    simp only [box, Finset.mem_product, mem_win] at h2 ⊢
    omega

/-- The two-dimensional rule acts coordinatewise on products. -/
theorem prod_step (A A' : Finset ℤ) : step (A ×ˢ A') = step1 A ×ˢ step1 A' := by
  ext ⟨x, y⟩
  rw [mem_step, Finset.mem_product, mem_step1, mem_step1, ← card_filt, ← card_filt]
  have : (A ×ˢ A').filter (fun p => p ∈ box (x, y)) =
      (A.filter (fun p => p ∈ win x)) ×ˢ (A'.filter (fun p => p ∈ win y)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, box]
    tauto
  rw [this, Finset.card_product]
  exact mul_eq_one

theorem gen_eq (g : ℕ) : gen g = B g ×ˢ B g := by
  induction g with
  | zero => rfl
  | succ g ih => rw [gen, ih, prod_step]; rfl

theorem a_eq (n : ℕ) : a n = (B (n - 1)).card * (B (n - 1)).card := by
  rw [a, gen_eq, Finset.card_product]

theorem bound : ∀ i : ℕ, ∀ x ∈ B i, -(i : ℤ) ≤ x ∧ x ≤ i := by
  intro i
  induction i with
  | zero =>
    intro x hx
    simp only [B, Finset.mem_singleton] at hx
    subst hx; simp
  | succ i ih =>
    intro x hx
    rw [B_succ, mem_step1] at hx
    unfold cnt at hx
    push_cast
    by_cases h1 : x - 1 ∈ B i
    · have := ih _ h1; omega
    by_cases h2 : x ∈ B i
    · have := ih _ h2; omega
    by_cases h3 : x + 1 ∈ B i
    · have := ih _ h3; omega
    simp [h1, h2, h3] at hx

/-- Translate by `c`. -/
def tr (c : ℤ) (A : Finset ℤ) : Finset ℤ := A.image (fun x => x + c)

theorem mem_tr (c y : ℤ) (A : Finset ℤ) : y ∈ tr c A ↔ y - c ∈ A := by
  simp only [tr, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨y - c, h, by ring⟩

/-- Until the two copies meet, generation `2^k + i` is two translated copies of generation `i`. -/
theorem selfsim (k : ℕ) (hB : B (2 ^ k) = {(2 : ℤ) ^ k, -(2 : ℤ) ^ k}) :
    ∀ i : ℕ, i + 1 ≤ 2 ^ k → B (2 ^ k + i) = tr ((2 : ℤ) ^ k) (B i) ∪ tr (-(2 : ℤ) ^ k) (B i) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [add_zero, hB]
    ext x
    simp only [Finset.mem_union, mem_tr, Finset.mem_insert, Finset.mem_singleton, B]
    omega
  | succ i ih =>
    intro hi
    have hci : ((i : ℤ) + 2) ≤ (2 : ℤ) ^ k := by exact_mod_cast (show i + 2 ≤ 2 ^ k by omega)
    rw [show 2 ^ k + (i + 1) = (2 ^ k + i) + 1 by ring, B_succ, ih (by omega), B_succ]
    have hb := bound i
    set c : ℤ := (2 : ℤ) ^ k with hc
    ext x
    rw [Finset.mem_union, mem_tr, mem_tr, mem_step1, mem_step1, mem_step1]
    unfold cnt
    simp only [Finset.mem_union, mem_tr]
    have e1 : x - 1 - c = x - c - 1 := by ring
    have e2 : x + 1 - c = x - c + 1 := by ring
    have e3 : x - 1 - -c = x - -c - 1 := by ring
    have e4 : x + 1 - -c = x - -c + 1 := by ring
    rw [e1, e2, e3, e4]
    have nb : ∀ y : ℤ, (y < -(i : ℤ) ∨ (i : ℤ) < y) → y ∉ B i := by
      intro y hy hyB
      have := hb y hyB
      omega
    rcases le_or_gt 0 x with hx | hx
    · have f1 := nb (x - -c - 1) (by omega)
      have f2 := nb (x - -c) (by omega)
      have f3 := nb (x - -c + 1) (by omega)
      simp only [f1, f2, f3, or_false, if_false]
      simp
    · have f1 := nb (x - c - 1) (by omega)
      have f2 := nb (x - c) (by omega)
      have f3 := nb (x - c + 1) (by omega)
      simp only [f1, f2, f3, false_or, if_false]
      simp

theorem card_tr (k i : ℕ) (hi : i + 1 ≤ 2 ^ k) :
    (tr ((2 : ℤ) ^ k) (B i) ∪ tr (-(2 : ℤ) ^ k) (B i)).card = 2 * (B i).card := by
  have hci : ((i : ℤ) + 1) ≤ (2 : ℤ) ^ k := by exact_mod_cast hi
  have hb := bound i
  rw [Finset.card_union_of_disjoint]
  · rw [tr, tr, Finset.card_image_of_injective _ (add_left_injective _),
      Finset.card_image_of_injective _ (add_left_injective _)]
    ring
  · rw [Finset.disjoint_left]
    intro x h1 h2
    rw [mem_tr] at h1 h2
    have := hb _ h1
    have := hb _ h2
    omega

theorem B3 : B 3 = {-3, -2, -1, 1, 2, 3} := by decide +kernel
theorem B4 : B 4 = {4, -4} := by decide +kernel
theorem B2 : B 2 = {2, -2} := by decide +kernel

/-- Generation `2^k - 1` fills its box except at multiples of 4; generation `2^k` is two cells. -/
theorem big (k : ℕ) (hk : 2 ≤ k) :
    (∀ y : ℤ, y ∈ B (2 ^ k - 1) ↔
      (-((2 : ℤ) ^ k - 1) ≤ y ∧ y ≤ (2 : ℤ) ^ k - 1 ∧ ¬ (4 : ℤ) ∣ y)) ∧
    B (2 ^ k) = {(2 : ℤ) ^ k, -(2 : ℤ) ^ k} := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨fun y => ?_, ?_⟩
    · rw [show 2 ^ 2 - 1 = 3 by norm_num, B3]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      norm_num
      omega
    · rw [show 2 ^ 2 = 4 by norm_num, B4]
      norm_num
  | succ k hk ih =>
    obtain ⟨hJ, hB⟩ := ih
    have h4 : (4 : ℤ) ∣ (2 : ℤ) ^ k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact ⟨2 ^ m, by rw [pow_add]; norm_num⟩
    obtain ⟨d, hd⟩ := h4
    have hpos : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
    have hp1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    have hn : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hS := selfsim k hB (2 ^ k - 1) (by omega)
    rw [show 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 by rw [pow_succ]; omega] at hS
    have hJ' : ∀ y : ℤ, y ∈ B (2 ^ (k + 1) - 1) ↔
        (-((2 : ℤ) ^ (k + 1) - 1) ≤ y ∧ y ≤ (2 : ℤ) ^ (k + 1) - 1 ∧ ¬ (4 : ℤ) ∣ y) := by
      intro y
      rw [hS, Finset.mem_union, mem_tr, mem_tr, hJ, hJ, hp1, hd]
      omega
    refine ⟨hJ', ?_⟩
    rw [show 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 by have := Nat.one_le_two_pow (n := k + 1); omega,
      B_succ]
    ext x
    rw [mem_step1]
    unfold cnt
    simp only [hJ', hp1, hd, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega

theorem B_pow (k : ℕ) (hk : 1 ≤ k) : B (2 ^ k) = {(2 : ℤ) ^ k, -(2 : ℤ) ^ k} := by
  rcases Nat.eq_or_lt_of_le hk with rfl | h
  · rw [pow_one, B2]; norm_num
  · exact (big k h).2

theorem card_double (k i : ℕ) (hk : 1 ≤ k) (hi : i + 1 ≤ 2 ^ k) :
    (B (2 ^ k + i)).card = 2 * (B i).card := by
  rw [selfsim k (B_pow k hk) i hi, card_tr k i hi]

theorem conj2 (k j : ℕ) (h : 2 < 2 ^ k + j) (hj : 1 ≤ j) (hjk : j ≤ 2 ^ k) :
    a (2 ^ k + j) = 4 * a j := by
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h'
    · simp at hjk h; omega
    · exact h'
  rw [a_eq, a_eq, show 2 ^ k + j - 1 = 2 ^ k + (j - 1) by omega,
    card_double k (j - 1) hk (by omega)]
  ring

end A164032Proof

open OMA.S_oeis_a164032 A164032Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a164032.main := by
  refine ⟨?_, conj2⟩
  intro k
  induction k with
  | zero =>
    show [a 1, a 2] = [1, 9]
    rw [a_eq, a_eq]
    decide +kernel
  | succ k ih =>
    rw [s, ← ih, show 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) by ring, List.range_add,
      List.map_append, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp]
    rw [show 2 ^ (k + 1) + i + 1 = 2 ^ (k + 1) + (i + 1) by ring]
    exact conj2 (k + 1) (i + 1) (by have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega)
      (by omega) (by omega)
