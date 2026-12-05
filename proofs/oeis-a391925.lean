import OMAStatements.S_oeis_a391925

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a391925

private lemma product_zero (n : ℕ) : product n 0 = 0 := by
  simp [product]

private lemma product_bit (n : ℕ) (b : Bool) (q : ℕ) :
    product n (Nat.bit b q) = (if b then n else 0) ^^^ (2 * product n q) := by
  unfold product
  rw [Nat.binaryRec_eq]
  simp

private lemma xor_two_mul_div_two (u v : ℕ) : (u ^^^ (2 * v)) / 2 = (u / 2) ^^^ v := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor,
      ← Nat.testBit_div_two, ← Nat.testBit_div_two]
  simp

private lemma xor_two_mul_mod_two (u v : ℕ) : (u ^^^ (2 * v)) % 2 = u % 2 := by
  have h := Nat.testBit_xor u (2 * v) 0
  have h0 : (2 * v).testBit 0 = false := by simp [Nat.testBit_zero]
  rw [h0, Bool.xor_false] at h
  have h' : (u ^^^ 2 * v) % 2 = 1 ↔ u % 2 = 1 := by
    simpa [Nat.testBit_zero] using congrArg (· = true) h
  by_cases hu : u % 2 = 1
  · have := h'.mpr hu; omega
  · have : (u ^^^ 2 * v) % 2 ≠ 1 := fun h1 => hu (h'.mp h1)
    omega

private lemma xor_two_mul_eq_iff (u v c d : ℕ) :
    u ^^^ (2 * v) = 2 * c + d ↔ u % 2 = d % 2 ∧ (u / 2) ^^^ v = c + d / 2 := by
  constructor
  · intro h
    constructor
    · have hm := congrArg (· % 2) h
      rw [xor_two_mul_mod_two] at hm
      omega
    · have hd := congrArg (· / 2) h
      rw [xor_two_mul_div_two] at hd
      omega
  · rintro ⟨hm, hd⟩
    have h1 := xor_two_mul_mod_two u v
    have h2 := xor_two_mul_div_two u v
    omega

private abbrev State := Option (ℕ × ℕ)

private def step (n a : ℕ) (b : Bool) : State → State
  | none => none
  | some (mask, carry) =>
    let m' := (if b then n else 0) ^^^ mask
    let c' := (if b then a else 0) + carry
    if m' % 2 = c' % 2 then some (m' / 2, c' / 2) else none

private def accept : State → Bool
  | none => false
  | some (mask, carry) => decide (mask = carry)

private def eval (n a : ℕ) : State → ℕ → Prop
  | none, _ => False
  | some (mask, carry), i => product n i ^^^ mask = a * i + carry

private lemma eval_zero (n a : ℕ) (s : State) :
    eval n a s 0 ↔ accept s = true := by
  cases s with
  | none => simp [eval, accept]
  | some mc =>
    rcases mc with ⟨m, c⟩
    simp [eval, accept, product_zero]

private lemma eval_bit (n a : ℕ) (s : State) (b : Bool) (q : ℕ) :
    eval n a s (Nat.bit b q) ↔ eval n a (step n a b s) q := by
  cases s with
  | none => simp [eval, step]
  | some mc =>
    rcases mc with ⟨m, c⟩
    simp only [eval, step, product_bit]
    have hlhs : ((if b then n else 0) ^^^ (2 * product n q)) ^^^ m =
        ((if b then n else 0) ^^^ m) ^^^ (2 * product n q) := by
      rw [Nat.xor_assoc, Nat.xor_comm (2 * product n q) m, ← Nat.xor_assoc]
    have hrhs : a * Nat.bit b q + c = 2 * (a * q) + ((if b then a else 0) + c) := by
      cases b
      · simp [Nat.mul_left_comm]
      · simp [Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc]
    rw [hlhs, hrhs, xor_two_mul_eq_iff]
    set m' := (if b then n else 0) ^^^ m
    set c' := (if b then a else 0) + c
    by_cases h : m' % 2 = c' % 2
    · simp [h, Nat.xor_comm]
    · simp [h]

private lemma equiv_of_bisim (n₁ a₁ n₂ a₂ : ℕ) (R : List (State × State))
    (h0 : (some (0, 0), some (0, 0)) ∈ R)
    (hall : ∀ p ∈ R, accept p.1 = accept p.2 ∧
      (step n₁ a₁ false p.1, step n₂ a₂ false p.2) ∈ R ∧
      (step n₁ a₁ true p.1, step n₂ a₂ true p.2) ∈ R)
    (i : ℕ) :
    product n₁ i = a₁ * i ↔ product n₂ i = a₂ * i := by
  have hmain : ∀ k : ℕ, ∀ p ∈ R, eval n₁ a₁ p.1 k ↔ eval n₂ a₂ p.2 k := by
    intro k
    refine Nat.binaryRec (motive := fun k => ∀ p ∈ R, eval n₁ a₁ p.1 k ↔ eval n₂ a₂ p.2 k) ?_ ?_ k
    · intro p hp
      rw [eval_zero, eval_zero, (hall p hp).1]
    · intro b q ih p hp
      rw [eval_bit, eval_bit]
      cases b
      · exact ih _ (hall p hp).2.1
      · exact ih _ (hall p hp).2.2
  have hi := hmain i _ h0
  simpa [eval] using hi

private def R1 : List (State × State) :=
  [(some (0, 0), some (0, 0)), (some (5, 3), some (6, 2)), (some (2, 1), some (3, 1)),
   (some (7, 5), some (5, 3)), (none, some (1, 0)), (none, some (7, 3)),
   (some (3, 2), some (2, 1)), (some (6, 6), some (4, 4)), (none, none),
   (none, some (3, 1)), (none, some (5, 4)), (some (3, 3), some (2, 2)),
   (some (1, 1), some (1, 1)), (some (4, 5), some (7, 3)), (some (5, 4), some (6, 3))]

private def R2 : List (State × State) :=
  [(some (0, 0), some (0, 0)), (some (12, 4), some (9, 7)), (some (6, 2), some (4, 3)),
   (some (10, 6), some (13, 11)), (some (3, 1), none), (some (15, 5), none),
   (some (5, 3), some (6, 5)), (some (9, 7), some (15, 13)), (some (1, 0), none),
   (some (13, 5), none), (some (7, 2), none), (some (11, 7), none),
   (some (2, 1), none), (some (14, 6), none), (some (4, 3), some (7, 6)),
   (some (8, 8), some (14, 14)), (none, none), (some (6, 2), none),
   (some (10, 7), none), (some (5, 3), none), (some (9, 8), none),
   (some (7, 3), none), (some (4, 4), some (7, 7)), (some (15, 6), none),
   (some (2, 2), some (3, 3)), (some (14, 6), some (10, 11)), (some (1, 1), some (1, 1)),
   (some (13, 5), some (8, 9)), (some (12, 5), some (9, 8))]

private def R3 : List (State × State) :=
  [(some (0, 0), some (0, 0)), (some (14, 6), some (11, 9)), (some (7, 3), some (5, 4)),
   (some (9, 9), some (14, 14)), (some (3, 1), none), (some (13, 8), none),
   (some (4, 4), some (7, 7)), (some (10, 11), some (12, 16)), (some (1, 0), none),
   (some (15, 7), none), (none, none), (some (2, 2), some (3, 3)),
   (some (12, 8), some (8, 13)), (none, some (6, 8)), (none, some (13, 17)),
   (some (7, 3), none), (some (9, 10), none), (some (1, 1), some (1, 1)),
   (some (15, 7), some (10, 11)), (some (6, 4), none), (some (8, 10), none),
   (none, some (3, 4)), (none, some (8, 13)), (none, some (13, 18)),
   (some (14, 7), some (11, 10)), (some (3, 2), none), (some (4, 5), none),
   (some (10, 11), none)]

private def R4 : List (State × State) :=
  [(some (0, 0), some (0, 0)), (some (11, 7), some (14, 10)), (some (5, 3), some (7, 5)),
   (some (14, 11), some (9, 15)), (some (2, 1), some (3, 2)), (some (9, 9), some (13, 13)),
   (none, some (4, 7)), (none, some (10, 18)), (none, none),
   (some (4, 4), some (6, 6)), (some (15, 12), some (8, 17)), (none, some (5, 9)),
   (none, some (11, 19)), (some (2, 2), some (3, 3)), (none, some (2, 4)),
   (none, some (12, 15)), (none, some (11, 20)), (some (1, 1), some (1, 1)),
   (some (10, 8), some (15, 12)), (none, some (1, 2)), (none, some (15, 12)),
   (some (11, 8), some (14, 11)), (some (5, 4), none), (some (14, 11), none)]

private def R5 : List (State × State) :=
  [(some (0, 0), some (0, 0)), (some (24, 8), some (30, 10)), (some (12, 4), some (15, 5)),
   (some (20, 12), some (17, 15)), (some (6, 2), some (7, 2)), (some (30, 10), some (25, 13)),
   (some (10, 6), some (8, 7)), (some (18, 14), some (22, 18)), (some (3, 1), none),
   (some (27, 9), none), (some (15, 5), some (12, 6)), (some (23, 13), some (18, 17)),
   (some (5, 3), none), (some (29, 11), none), (some (9, 7), some (11, 9)),
   (some (17, 15), some (21, 19)), (some (1, 0), none), (some (25, 9), none),
   (some (13, 4), none), (some (21, 13), none), (some (7, 2), some (6, 3)),
   (some (31, 11), some (24, 13)), (some (11, 6), none), (some (19, 15), none),
   (some (2, 1), none), (some (26, 10), none), (some (14, 5), none),
   (some (22, 14), none), (some (4, 3), some (5, 4)), (some (28, 12), some (27, 15)),
   (some (8, 7), some (10, 9)), (some (16, 16), some (20, 20)), (none, none),
   (some (12, 4), none), (some (20, 13), none), (some (10, 6), none),
   (some (18, 15), none), (some (15, 5), none), (some (23, 14), none),
   (some (9, 7), none), (some (17, 16), none), (some (13, 5), none),
   (some (11, 7), none), (some (14, 6), some (13, 7)), (some (22, 14), some (19, 18)),
   (some (8, 8), some (10, 10)), (some (6, 2), none), (some (30, 10), none),
   (some (7, 2), none), (some (31, 11), none), (some (4, 3), none),
   (some (28, 12), none), (some (30, 11), none), (some (29, 12), none),
   (some (7, 3), some (6, 3)), (some (31, 11), some (24, 14)), (some (4, 4), some (5, 5)),
   (some (23, 13), none), (some (14, 6), none), (some (27, 10), none),
   (some (15, 5), some (12, 7)), (some (23, 14), some (18, 17)), (some (2, 2), some (2, 2)),
   (some (26, 10), some (28, 13)), (some (7, 3), none), (some (1, 1), some (1, 1)),
   (some (25, 9), some (31, 11)), (some (24, 9), some (30, 11)), (some (20, 13), some (17, 16))]

end OMA.S_oeis_a391925

theorem OMA.solution : type_of% @OMA.S_oeis_a391925.main := by
  intro i
  exact ⟨OMA.S_oeis_a391925.equiv_of_bisim 11 7 13 5 OMA.S_oeis_a391925.R1 (by decide) (by decide) i,
         OMA.S_oeis_a391925.equiv_of_bisim 25 9 19 15 OMA.S_oeis_a391925.R2 (by decide) (by decide) i,
         OMA.S_oeis_a391925.equiv_of_bisim 29 13 23 19 OMA.S_oeis_a391925.R3 (by decide) (by decide) i,
         OMA.S_oeis_a391925.equiv_of_bisim 23 15 29 21 OMA.S_oeis_a391925.R4 (by decide) (by decide) i,
         OMA.S_oeis_a391925.equiv_of_bisim 49 17 61 21 OMA.S_oeis_a391925.R5 (by decide) (by decide) i⟩
