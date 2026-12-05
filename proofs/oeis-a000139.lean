import OMAStatements.S_oeis_a000139

-- Problem: A000139
-- Statement: statements/oeis-a000139.lean
-- Shorter version of the merged proof (the first solve keeps its credit).

/-!
The factorial quotient has the same parity as `Nat.choose (3 * n) (n + 1)`.
Lucas's theorem reduces oddness to the absence of a binary carry.
The parity characterization is recorded at https://oeis.org/A324964.
-/

namespace OMA.S_oeis_a000139

/-- An integer identity for the factorial quotient. -/
private lemma quotient_identity (n : ℕ) :
    a n + 8 * (3 * n + 1).choose n =
      9 * (3 * n).choose n + (3 * n + 1).choose (n + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n + 1 by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 3 * n + 1 by omega)
  rw [show 3 * n - n = 2 * n by omega] at h1
  rw [show 3 * n + 1 - n = 2 * n + 1 by omega] at h2
  rw [show 3 * n + 1 - (n + 1) = 2 * n by omega] at h3
  unfold a
  generalize hD : (2 * n + 1).factorial * (n + 1).factorial = D
  have key : 2 * (3 * n).factorial + D * (8 * (3 * n + 1).choose n) =
      D * (9 * (3 * n).choose n + (3 * n + 1).choose (n + 1)) := by
    subst hD
    simp only [Nat.factorial_succ] at h2 h3 ⊢
    zify at h1 h2 h3 ⊢
    linear_combination 8 * ((n : ℤ) + 1) * h2 - 9 * (2 * (n : ℤ) + 1) * ((n : ℤ) + 1) * h1 -
      (2 * (n : ℤ) + 1) * h3
  have hd : D ∣ 2 * (3 * n).factorial :=
    (Nat.dvd_add_left (dvd_mul_right _ _)).mp (key ▸ dvd_mul_right _ _)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < D by rw [← hD]; positivity)
  rw [mul_add, Nat.mul_div_cancel' hd, key]

private lemma factorial_parity (n : ℕ) : Odd (a n) ↔ Odd ((3 * n).choose (n + 1)) := by
  have h := quotient_identity n
  rw [Nat.choose_succ_succ] at h
  simp only [Nat.succ_eq_add_one] at h
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

private lemma choose_low_bits (x y : ℕ) : ((x + y) % 2).choose (x % 2) =
    if x % 2 = 1 ∧ y % 2 = 1 then 0 else 1 := by
  rw [Nat.add_mod]
  have hx := Nat.mod_lt x (by decide : 0 < 2)
  have hy := Nat.mod_lt y (by decide : 0 < 2)
  generalize x % 2 = u at hx ⊢
  generalize y % 2 = v at hy ⊢
  interval_cases u <;> interval_cases v <;> decide

/-- A binary form of Lucas's theorem in terms of disjoint bit positions. -/
private theorem odd_choose_add_iff (x y : ℕ) :
    Odd ((x + y).choose x) ↔ ∀ i : ℕ, ¬ (x.testBit i ∧ y.testBit i) := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      simp
    have hlt : x / 2 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)
    have hlucas := @Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (x + y) x 2 ⟨Nat.prime_two⟩
    simp only [Nat.ModEq] at hlucas
    rw [Nat.odd_iff, hlucas, choose_low_bits]
    by_cases hcollision : x % 2 = 1 ∧ y % 2 = 1
    · have hbits : ¬ ∀ i : ℕ, ¬ (x.testBit i ∧ y.testBit i) := by
        intro h
        exact h 0 ⟨Nat.mod_two_eq_one_iff_testBit_zero.mp hcollision.1,
          Nat.mod_two_eq_one_iff_testBit_zero.mp hcollision.2⟩
      rw [if_pos hcollision, zero_mul]
      exact iff_of_false (by decide) hbits
    · have hadd : (x + y) / 2 = x / 2 + y / 2 := by omega
      rw [if_neg hcollision, one_mul, hadd, ← Nat.odd_iff, ih (x / 2) hlt (y / 2)]
      constructor
      · intro h i
        cases i with
        | zero => simpa only [← Nat.mod_two_eq_one_iff_testBit_zero] using hcollision
        | succ i => simpa only [Nat.testBit_succ] using h i
      · intro h i
        simpa only [Nat.testBit_div_two] using h (i + 1)

private theorem add_one_overlap_double_add_one (q : ℕ) :
    ∃ i : ℕ, (q + 1).testBit i ∧ (2 * q + 1).testBit i := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : q % 2 = 0
    · exact ⟨0, Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega),
        Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)⟩
    · obtain ⟨i, left_bit, right_bit⟩ := ih (q / 2) (by omega)
      refine ⟨i + 1, ?_, ?_⟩
      · rwa [← Nat.testBit_div_two, show (q + 1) / 2 = q / 2 + 1 by omega]
      · rwa [← Nat.testBit_div_two, show (2 * q + 1) / 2 = 2 * (q / 2) + 1 by omega]

private def DisjointBits (x y : ℕ) : Prop :=
  ∀ i : ℕ, ¬ (x.testBit i ∧ y.testBit i)

private def NoAdjacent (x : ℕ) : Prop :=
  ∀ i : ℕ, ¬ (x.testBit i ∧ x.testBit (i + 1))

private theorem forall_head {p : ℕ → Prop} :
    (∀ i, p i) ↔ p 0 ∧ ∀ i, p (i + 1) := by
  constructor
  · intro h
    exact ⟨h 0, fun i => h (i + 1)⟩
  · rintro ⟨h0, hs⟩ (_ | i)
    · exact h0
    · exact hs i

private theorem disjoint_bit (a b : Bool) (x y : ℕ) :
    DisjointBits (Nat.bit a x) (Nat.bit b y) ↔
      ¬ (a ∧ b) ∧ DisjointBits x y := by
  unfold DisjointBits
  rw [forall_head]
  simp only [Nat.testBit_bit_zero, Nat.testBit_bit_succ]

private theorem noAdjacent_bit (a : Bool) (x : ℕ) :
    NoAdjacent (Nat.bit a x) ↔ ¬ (a ∧ x.testBit 0) ∧ NoAdjacent x := by
  unfold NoAdjacent
  rw [forall_head]
  simp only [Nat.testBit_bit_zero, Nat.testBit_bit_succ]

private theorem disjoint_shift (x : ℕ) :
    DisjointBits x (Nat.bit false x) ↔ NoAdjacent x := by
  unfold DisjointBits NoAdjacent
  rw [forall_head]
  simp only [Nat.testBit_bit_zero, Nat.testBit_bit_succ]
  simp [and_comm]

private theorem no_carry_iff (n : ℕ) (hn : 0 < n) :
    DisjointBits (n + 1) (2 * n - 1) ↔ IsA022341 n := by
  change _ ↔ n % 2 = 1 ∧ NoAdjacent n
  by_cases heven : n % 2 = 0
  · refine iff_of_false (fun h => h 0 ⟨?_, ?_⟩) (fun h => by have := h.1; omega)
    · exact Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)
    · exact Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)
  have hodd : n % 2 = 1 := by omega
  simp only [hodd, true_and]
  let q := n / 4
  by_cases hfour : n % 4 = 1
  · have rep : n = Nat.bit true (Nat.bit false q) := by
      simp only [Nat.bit_true_apply, Nat.bit_false_apply, q]
      omega
    have left : n + 1 = Nat.bit false (Nat.bit true q) := by
      simp only [Nat.bit_true_apply, Nat.bit_false_apply, q]
      omega
    have right : 2 * n - 1 = Nat.bit true (Nat.bit false (Nat.bit false q)) := by
      simp only [Nat.bit_true_apply, Nat.bit_false_apply, q]
      omega
    rw [left, right, rep]
    simp only [disjoint_bit, noAdjacent_bit, Nat.testBit_bit_zero, disjoint_shift]
    simp
  · have hthree : n % 4 = 3 := by omega
    have rep : n = Nat.bit true (Nat.bit true q) := by
      simp only [Nat.bit_true_apply, q]
      omega
    have left : n + 1 = Nat.bit false (Nat.bit false (q + 1)) := by
      simp only [Nat.bit_false_apply, q]
      omega
    have right : 2 * n - 1 = Nat.bit true (Nat.bit false (Nat.bit true q)) := by
      simp only [Nat.bit_true_apply, Nat.bit_false_apply, q]
      omega
    have collide : ¬ DisjointBits (q + 1) (Nat.bit true q) := by
      intro h
      obtain ⟨i, hi, hj⟩ := add_one_overlap_double_add_one q
      exact h i ⟨hi, by simpa only [Nat.bit_true_apply] using hj⟩
    rw [left, right, rep]
    simp only [disjoint_bit, noAdjacent_bit, Nat.testBit_bit_zero, collide]
    simp

/-- A000139 is odd precisely at indices belonging to A022341. -/
theorem solution_lemma : ∀ n : ℕ, Odd (a n) ↔ IsA022341 n := by
  intro n
  rw [factorial_parity]
  by_cases hn : n = 0
  · subst n
    simp [IsA022341]
  · rw [← show n + 1 + (2 * n - 1) = 3 * n by omega,
      odd_choose_add_iff]
    exact no_carry_iff n (Nat.pos_of_ne_zero hn)

end OMA.S_oeis_a000139

theorem OMA.solution : type_of% @OMA.S_oeis_a000139.main :=
  OMA.S_oeis_a000139.solution_lemma
