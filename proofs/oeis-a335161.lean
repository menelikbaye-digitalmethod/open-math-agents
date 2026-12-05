import OMAStatements.S_oeis_a335161

-- Problem: A335161, a(n) = nim-product of 2^4 and 2^n (generating function and recurrence)
-- Upstream: formal-conjectures statements/oeis-a335161.lean (declaration OMA.S_oeis_a335161.main)
-- Credit: @laurenceday (shorter proof; the problem was first solved in pull request 38053)
--
-- Idea. Nim-multiplication by a fixed number acts digit by digit: by a < 16 on base 16 digits
-- (the field with 16 elements), and by 16 on base 256 digits (its quadratic extension, with
-- 16 * 16 = 16 + 8). One digit induction (OMA.mex_digits) reduces Conway's least-excluded-number
-- definition to three finite facts about digits, which are checked by evaluating Boolean functions.
-- Hence a(n) = 256 * a(n - 8), and a(0..7) = 16, 32, 64, 128, 24, 44, 75, 141.

/-! ## Arithmetic of xor on base `2 ^ w` digits -/

/-- xor acts separately on the high part and on the low `w` bits. -/
theorem OMA.xor_digit (w x y r s : ℕ) (hr : r < 2 ^ w) (hs : s < 2 ^ w) :
    (2 ^ w * x + r) ^^^ (2 ^ w * y + s) = 2 ^ w * (x ^^^ y) + (r ^^^ s) := by
  have hrs : r ^^^ s < 2 ^ w := Nat.xor_lt_two_pow hr hs
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hs,
    Nat.testBit_two_pow_mul_add _ hrs]
  by_cases hi : i < w
  · simp [hi, Nat.testBit_xor]
  · simp [hi, Nat.testBit_xor]

/-- A number determines its high part and its low digit. -/
theorem OMA.digit_inj {B x y x' y' : ℕ} (hy : y < B) (hy' : y' < B)
    (h : B * x + y = B * x' + y') : x = x' ∧ y = y' := by
  have hB : 0 < B := by omega
  have h1 : (B * x + y) / B = x := by
    rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hy, Nat.add_zero]
  have h2 : (B * x' + y') / B = x' := by
    rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hy', Nat.add_zero]
  have hx : x = x' := by rw [← h1, ← h2, h]
  subst hx
  exact ⟨rfl, by omega⟩

theorem OMA.xor_move {a b c d : ℕ} (h : a = b ^^^ c ^^^ d) : a ^^^ b = c ^^^ d := by
  subst h
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl

theorem OMA.xor_solve {s g x y : ℕ} (h : x ^^^ y = s ^^^ g) : s = g ^^^ x ^^^ y := by
  have h' : g ^^^ x ^^^ y = g ^^^ (s ^^^ g) := by rw [Nat.xor_assoc, h]
  rw [h']
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases s.testBit i <;> cases g.testBit i <;> rfl

theorem OMA.xor_mid (x y : ℕ) : x = y ^^^ x ^^^ y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> rfl

/-! ## The digit induction

`F` and `G a'` act digit by digit in base `B = 2 ^ w`, through `f` and `g a'`. If the three
digit-level facts `avoid`, `mind`, `surj` hold, then `F b` is the least number that is not of the
form `G a' b ^^^ F b' ^^^ G a' b'` with `a' < A` and `b' < b`. -/
theorem OMA.mex_digits (w B A : ℕ) (hB : B = 2 ^ w) (hB2 : 2 ≤ B)
    (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (F : ℕ → ℕ) (G : ℕ → ℕ → ℕ)
    (hF0 : F 0 = 0)
    (hf : ∀ r < B, f r < B) (hg : ∀ a' < A, ∀ r < B, g a' r < B)
    (hF : ∀ q r, r < B → F (B * q + r) = B * F q + f r)
    (hG : ∀ a' < A, ∀ q r, r < B → G a' (B * q + r) = B * G a' q + g a' r)
    (avoid : ∀ a' < A, ∀ r < B, ∀ r' < B, r ≠ r' → f r ≠ g a' r ^^^ f r' ^^^ g a' r')
    (mind : ∀ r < B, ∀ s < f r, ∃ a' < A, ∃ r' < r, s = g a' r ^^^ f r' ^^^ g a' r')
    (surj : ∀ a' < A, ∀ t < B, ∃ r' < B, f r' ^^^ g a' r' = t) :
    ∀ b : ℕ, (∀ a' < A, ∀ b' < b, F b ≠ G a' b ^^^ F b' ^^^ G a' b') ∧
      (∀ m < F b, ∃ a' < A, ∃ b' < b, m = G a' b ^^^ F b' ^^^ G a' b') := by
  subst hB
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ^ w ∧ b = 2 ^ w * q + r :=
      ⟨b / 2 ^ w, b % 2 ^ w, Nat.mod_lt _ (by positivity), (Nat.div_add_mod b (2 ^ w)).symm⟩
    constructor
    · intro a' ha' b' hb' heq
      obtain ⟨q', r', hr', rfl⟩ : ∃ q' r', r' < 2 ^ w ∧ b' = 2 ^ w * q' + r' :=
        ⟨b' / 2 ^ w, b' % 2 ^ w, Nat.mod_lt _ (by positivity), (Nat.div_add_mod b' (2 ^ w)).symm⟩
      have h1 := hg a' ha' r hr
      have h2 := hf r' hr'
      have h3 := hg a' ha' r' hr'
      rw [hF q r hr, hG a' ha' q r hr, hF q' r' hr', hG a' ha' q' r' hr',
        OMA.xor_digit w _ _ _ _ h1 h2,
        OMA.xor_digit w _ _ _ _ (Nat.xor_lt_two_pow h1 h2) h3] at heq
      obtain ⟨hq, hrr⟩ := OMA.digit_inj (hf r hr)
        (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h1 h2) h3) heq
      by_cases hqq : q' = q
      · subst hqq
        have hne : r ≠ r' := by
          rintro rfl
          exact absurd hb' (lt_irrefl _)
        exact avoid a' ha' r hr r' hr' hne hrr
      · have hlt : q' < q := by
          by_contra hcon
          have hge : q + 1 ≤ q' := by omega
          have hmul := Nat.mul_le_mul_left (2 ^ w) hge
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        have hqb : q < 2 ^ w * q + r := by
          have hmul : 2 * q ≤ 2 ^ w * q := Nat.mul_le_mul_right _ hB2
          omega
        exact (ih q hqb).1 a' ha' q' hlt hq
    · intro m hm
      rw [hF q r hr] at hm
      obtain ⟨m', s, hs, rfl⟩ : ∃ m' s, s < 2 ^ w ∧ m = 2 ^ w * m' + s :=
        ⟨m / 2 ^ w, m % 2 ^ w, Nat.mod_lt _ (by positivity), (Nat.div_add_mod m (2 ^ w)).symm⟩
      have hfr := hf r hr
      have hm'le : m' ≤ F q := by
        by_contra hcon
        have hge : F q + 1 ≤ m' := by omega
        have hmul := Nat.mul_le_mul_left (2 ^ w) hge
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      rcases Nat.lt_or_eq_of_le hm'le with hlt | heq
      · have hq0 : q ≠ 0 := by
          rintro rfl
          rw [hF0] at hlt
          omega
        have hqb : q < 2 ^ w * q + r := by
          have hmul : 2 * q ≤ 2 ^ w * q := Nat.mul_le_mul_right _ hB2
          omega
        obtain ⟨a', ha', q', hq', hm'⟩ := (ih q hqb).2 m' hlt
        have h1 := hg a' ha' r hr
        obtain ⟨r', hr', hrr⟩ := surj a' ha' (s ^^^ g a' r) (Nat.xor_lt_two_pow hs h1)
        have h2 := hf r' hr'
        have h3 := hg a' ha' r' hr'
        refine ⟨a', ha', 2 ^ w * q' + r', ?_, ?_⟩
        · have hge : q' + 1 ≤ q := hq'
          have hmul := Nat.mul_le_mul_left (2 ^ w) hge
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        · rw [hG a' ha' q r hr, hF q' r' hr', hG a' ha' q' r' hr',
            OMA.xor_digit w _ _ _ _ h1 h2,
            OMA.xor_digit w _ _ _ _ (Nat.xor_lt_two_pow h1 h2) h3, ← hm',
            ← OMA.xor_solve hrr]
      · subst heq
        have hs' : s < f r := by omega
        obtain ⟨a', ha', r', hr', hsr⟩ := mind r hr s hs'
        have hr'B : r' < 2 ^ w := lt_trans hr' hr
        have h1 := hg a' ha' r hr
        have h2 := hf r' hr'B
        have h3 := hg a' ha' r' hr'B
        refine ⟨a', ha', 2 ^ w * q + r', by omega, ?_⟩
        rw [hG a' ha' q r hr, hF q r' hr'B, hG a' ha' q r' hr'B,
          OMA.xor_digit w _ _ _ _ h1 h2,
          OMA.xor_digit w _ _ _ _ (Nat.xor_lt_two_pow h1 h2) h3, ← hsr,
          ← OMA.xor_mid (F q) (G a' q)]

/-! ## Digitwise lifts -/

/-- Apply `f` to every base `B` digit of `b`. -/
def OMA.lift (B : ℕ) (f : ℕ → ℕ) (b : ℕ) : ℕ := Nat.ofDigits B ((Nat.digits B b).map f)

theorem OMA.lift_zero (B : ℕ) (f : ℕ → ℕ) : OMA.lift B f 0 = 0 := by
  simp [OMA.lift]

theorem OMA.lift_step (B : ℕ) (hB : 2 ≤ B) (f : ℕ → ℕ) (f0 : f 0 = 0) (q r : ℕ) (hr : r < B) :
    OMA.lift B f (B * q + r) = B * OMA.lift B f q + f r := by
  by_cases h : B * q + r = 0
  · have hq : q = 0 := by
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · exact h0
      · have hmul : B * 1 ≤ B * q := Nat.mul_le_mul_left B hpos
        omega
    subst hq
    have hr0 : r = 0 := by omega
    subst hr0
    simp [OMA.lift, f0]
  · have h1 : (B * q + r) % B = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have h2 : (B * q + r) / B = q := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
    unfold OMA.lift
    rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero h), h1, h2, List.map_cons,
      Nat.ofDigits_cons]
    omega

/-! ## The field with 16 elements

`OMA.mul16` is nim-multiplication on `0, ..., 15`, given by its table. All facts about it are
finite and are checked by evaluating Boolean functions. -/

def OMA.tab16 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
   [0, 2, 3, 1, 8, 10, 11, 9, 12, 14, 15, 13, 4, 6, 7, 5],
   [0, 3, 1, 2, 12, 15, 13, 14, 4, 7, 5, 6, 8, 11, 9, 10],
   [0, 4, 8, 12, 6, 2, 14, 10, 11, 15, 3, 7, 13, 9, 5, 1],
   [0, 5, 10, 15, 2, 7, 8, 13, 3, 6, 9, 12, 1, 4, 11, 14],
   [0, 6, 11, 13, 14, 8, 5, 3, 7, 1, 12, 10, 9, 15, 2, 4],
   [0, 7, 9, 14, 10, 13, 3, 4, 15, 8, 6, 1, 5, 2, 12, 11],
   [0, 8, 12, 4, 11, 3, 7, 15, 13, 5, 1, 9, 6, 14, 10, 2],
   [0, 9, 14, 7, 15, 6, 1, 8, 5, 12, 11, 2, 10, 3, 4, 13],
   [0, 10, 15, 5, 3, 9, 12, 6, 1, 11, 14, 4, 2, 8, 13, 7],
   [0, 11, 13, 6, 7, 12, 10, 1, 9, 2, 4, 15, 14, 5, 3, 8],
   [0, 12, 4, 8, 13, 1, 9, 5, 6, 10, 2, 14, 11, 7, 15, 3],
   [0, 13, 6, 11, 9, 4, 15, 2, 14, 3, 8, 5, 7, 10, 1, 12],
   [0, 14, 7, 9, 5, 11, 2, 12, 10, 4, 13, 3, 15, 1, 8, 6],
   [0, 15, 5, 10, 1, 14, 4, 11, 2, 13, 7, 8, 3, 12, 6, 9]]

def OMA.mul16 (a r : ℕ) : ℕ := (OMA.tab16.getD a []).getD r 0

/-- Inverses for `OMA.mul16`. -/
def OMA.inv16 (a : ℕ) : ℕ :=
  ([0, 1, 3, 2, 15, 12, 9, 11, 10, 6, 8, 7, 5, 14, 13, 4] : List ℕ).getD a 0

theorem OMA.all_range {n : ℕ} {p : ℕ → Bool} (h : (List.range n).all p = true) (i : ℕ)
    (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

def OMA.chk16Lt : Bool :=
  (List.range 16).all fun a => (List.range 16).all fun r =>
    decide (OMA.mul16 a r < 16) && (OMA.mul16 a 0 == 0)

theorem OMA.chk16Lt_true : OMA.chk16Lt = true := by decide

theorem OMA.mul16_lt (a : ℕ) (ha : a < 16) (r : ℕ) (hr : r < 16) : OMA.mul16 a r < 16 := by
  have h := OMA.all_range (OMA.all_range OMA.chk16Lt_true a ha) r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1

theorem OMA.mul16_zero (a : ℕ) (ha : a < 16) : OMA.mul16 a 0 = 0 := by
  have h := OMA.all_range (OMA.all_range OMA.chk16Lt_true a ha) 0 (by norm_num)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.2

def OMA.chk16Avoid : Bool :=
  (List.range 16).all fun a => (List.range a).all fun a' => (List.range 16).all fun r =>
    (List.range 16).all fun r' =>
      r == r' || (OMA.mul16 a r != (OMA.mul16 a' r ^^^ OMA.mul16 a r' ^^^ OMA.mul16 a' r'))

theorem OMA.chk16Avoid_true : OMA.chk16Avoid = true := by decide

theorem OMA.avoid16 (a : ℕ) (ha : a < 16) (a' : ℕ) (ha' : a' < a) (r : ℕ) (hr : r < 16)
    (r' : ℕ) (hr' : r' < 16) (hne : r ≠ r') :
    OMA.mul16 a r ≠ OMA.mul16 a' r ^^^ OMA.mul16 a r' ^^^ OMA.mul16 a' r' := by
  have h := OMA.all_range (OMA.all_range (OMA.all_range (OMA.all_range OMA.chk16Avoid_true
    a ha) a' ha') r hr) r' hr'
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with h | h
  · exact absurd h hne
  · exact h

def OMA.chk16Min : Bool :=
  (List.range 16).all fun a => (List.range 16).all fun r =>
    (List.range (OMA.mul16 a r)).all fun s =>
      (List.range a).any fun a' => (List.range r).any fun r' =>
        s == (OMA.mul16 a' r ^^^ OMA.mul16 a r' ^^^ OMA.mul16 a' r')

theorem OMA.chk16Min_true : OMA.chk16Min = true := by decide

theorem OMA.min16 (a : ℕ) (ha : a < 16) (r : ℕ) (hr : r < 16) (s : ℕ) (hs : s < OMA.mul16 a r) :
    ∃ a' < a, ∃ r' < r, s = OMA.mul16 a' r ^^^ OMA.mul16 a r' ^^^ OMA.mul16 a' r' := by
  have h := OMA.all_range (OMA.all_range (OMA.all_range OMA.chk16Min_true a ha) r hr) s hs
  obtain ⟨a', ha', h1⟩ := List.any_eq_true.mp h
  obtain ⟨r', hr', h2⟩ := List.any_eq_true.mp h1
  exact ⟨a', List.mem_range.mp ha', r', List.mem_range.mp hr', beq_iff_eq.mp h2⟩

def OMA.chk16Surj : Bool :=
  (List.range 16).all fun a => (List.range a).all fun a' => (List.range 16).all fun t =>
    (List.range 16).any fun r' => (OMA.mul16 a r' ^^^ OMA.mul16 a' r') == t

theorem OMA.chk16Surj_true : OMA.chk16Surj = true := by decide

theorem OMA.surj16 (a : ℕ) (ha : a < 16) (a' : ℕ) (ha' : a' < a) (t : ℕ) (ht : t < 16) :
    ∃ r' < 16, OMA.mul16 a r' ^^^ OMA.mul16 a' r' = t := by
  have h := OMA.all_range (OMA.all_range (OMA.all_range OMA.chk16Surj_true a ha) a' ha') t ht
  obtain ⟨r', hr', h1⟩ := List.any_eq_true.mp h
  exact ⟨r', List.mem_range.mp hr', beq_iff_eq.mp h1⟩

/-- Nim-multiplication by `a < 16` acts on base 16 digits through `OMA.mul16 a`. -/
theorem OMA.nimMul_lt16 : ∀ a : ℕ, a < 16 → ∀ b : ℕ,
    OMA.S_oeis_a335161.nimMul a b = OMA.lift 16 (OMA.mul16 a) b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
    intro ha b
    induction b using Nat.strong_induction_on with
    | _ b ihb =>
      have key := OMA.mex_digits 4 16 a (by norm_num) (by norm_num) (OMA.mul16 a) OMA.mul16
        (OMA.lift 16 (OMA.mul16 a)) (fun a' => OMA.lift 16 (OMA.mul16 a'))
        (OMA.lift_zero _ _)
        (fun r hr => OMA.mul16_lt a ha r hr)
        (fun a' ha' r hr => OMA.mul16_lt a' (lt_trans ha' ha) r hr)
        (fun q r hr => OMA.lift_step 16 (by norm_num) _ (OMA.mul16_zero a ha) q r hr)
        (fun a' ha' q r hr =>
          OMA.lift_step 16 (by norm_num) _ (OMA.mul16_zero a' (lt_trans ha' ha)) q r hr)
        (fun a' ha' r hr r' hr' hne => OMA.avoid16 a ha a' ha' r hr r' hr' hne)
        (fun r hr s hs => OMA.min16 a ha r hr s hs)
        (fun a' ha' t ht => OMA.surj16 a ha a' ha' t ht) b
      rw [OMA.S_oeis_a335161.nimMul]
      apply IsLeast.csInf_eq
      constructor
      · intro a' ha' b' hb'
        rw [iha a' ha' (lt_trans ha' ha) b, ihb b' hb', iha a' ha' (lt_trans ha' ha) b']
        exact key.1 a' ha' b' hb'
      · intro m hm
        by_contra hlt
        obtain ⟨a', ha', b', hb', heq⟩ := key.2 m (lt_of_not_ge hlt)
        apply hm a' ha' b' hb'
        rw [iha a' ha' (lt_trans ha' ha) b, ihb b' hb', iha a' ha' (lt_trans ha' ha) b']
        exact heq

/-! ## Multiplication by 16

The field with 256 elements is the quadratic extension of the field with 16 elements by
`y = 16`, with `y * y = y + 8`. Write a base 256 digit as `r = 16 * r1 + r0`. Then
`16 * r = 16 * (r1 + r0) + 8 * r1` (`OMA.dig`), and for `a < 16`, `a * r = 16 * (a * r1) + a * r0`
(`OMA.low a`), where `+` is xor and `*` is `OMA.mul16`. -/

def OMA.dig (r : ℕ) : ℕ := 16 * ((r / 16) ^^^ (r % 16)) + OMA.mul16 8 (r / 16)

def OMA.low (a r : ℕ) : ℕ := 16 * OMA.mul16 a (r / 16) + OMA.mul16 a (r % 16)

def OMA.solveHi (a t : ℕ) : ℕ :=
  OMA.mul16 (OMA.inv16 (8 ^^^ a ^^^ OMA.mul16 a a)) ((t % 16) ^^^ OMA.mul16 a (t / 16))

/-- The digit `e` with `OMA.dig e ^^^ OMA.low a e = t`, that is `(16 + a) * e = t`. -/
def OMA.solve (a t : ℕ) : ℕ :=
  16 * OMA.solveHi a t + ((t / 16) ^^^ OMA.solveHi a t ^^^ OMA.mul16 a (OMA.solveHi a t))

def OMA.chkDig : Bool := (List.range 256).all fun r => decide (OMA.dig r < 256)

theorem OMA.chkDig_true : OMA.chkDig = true := by decide +kernel

theorem OMA.dig_lt (r : ℕ) (hr : r < 256) : OMA.dig r < 256 :=
  decide_eq_true_eq.mp (OMA.all_range OMA.chkDig_true r hr)

theorem OMA.dig_zero : OMA.dig 0 = 0 := by decide

def OMA.chkLow : Bool :=
  (List.range 16).all fun a => (List.range 256).all fun r => decide (OMA.low a r < 256)

theorem OMA.chkLow_true : OMA.chkLow = true := by decide +kernel

theorem OMA.low_lt (a : ℕ) (ha : a < 16) (r : ℕ) (hr : r < 256) : OMA.low a r < 256 :=
  decide_eq_true_eq.mp (OMA.all_range (OMA.all_range OMA.chkLow_true a ha) r hr)

def OMA.chkLeft : Bool :=
  (List.range 16).all fun a => (List.range 256).all fun r =>
    OMA.solve a (OMA.dig r ^^^ OMA.low a r) == r

theorem OMA.chkLeft_true : OMA.chkLeft = true := by decide +kernel

theorem OMA.avoid256 (a' : ℕ) (ha' : a' < 16) (r : ℕ) (hr : r < 256) (r' : ℕ) (hr' : r' < 256)
    (hne : r ≠ r') : OMA.dig r ≠ OMA.low a' r ^^^ OMA.dig r' ^^^ OMA.low a' r' := by
  intro h
  have h1 := OMA.xor_move h
  have e1 := beq_iff_eq.mp (OMA.all_range (OMA.all_range OMA.chkLeft_true a' ha') r hr)
  have e2 := beq_iff_eq.mp (OMA.all_range (OMA.all_range OMA.chkLeft_true a' ha') r' hr')
  rw [h1, e2] at e1
  exact hne e1.symm

def OMA.chkRight : Bool :=
  (List.range 16).all fun a => (List.range 256).all fun t =>
    decide (OMA.solve a t < 256) &&
      ((OMA.dig (OMA.solve a t) ^^^ OMA.low a (OMA.solve a t)) == t)

theorem OMA.chkRight_true : OMA.chkRight = true := by decide +kernel

theorem OMA.surj256 (a' : ℕ) (ha' : a' < 16) (t : ℕ) (ht : t < 256) :
    ∃ r' < 256, OMA.dig r' ^^^ OMA.low a' r' = t := by
  have h := OMA.all_range (OMA.all_range OMA.chkRight_true a' ha') t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨OMA.solve a' t, h.1, h.2⟩

def OMA.chkMin : Bool :=
  (List.range 256).all fun r => (List.range (OMA.dig r)).all fun s =>
    (List.range 16).any fun a =>
      decide (r ^^^ OMA.solve a (s ^^^ OMA.dig r) < r) &&
        (s == (OMA.low a r ^^^ OMA.dig (r ^^^ OMA.solve a (s ^^^ OMA.dig r)) ^^^
          OMA.low a (r ^^^ OMA.solve a (s ^^^ OMA.dig r))))

theorem OMA.chkMin_true : OMA.chkMin = true := by decide +kernel

theorem OMA.min256 (r : ℕ) (hr : r < 256) (s : ℕ) (hs : s < OMA.dig r) :
    ∃ a' < 16, ∃ r' < r, s = OMA.low a' r ^^^ OMA.dig r' ^^^ OMA.low a' r' := by
  have h := OMA.all_range (OMA.all_range OMA.chkMin_true r hr) s hs
  obtain ⟨a', ha', h'⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  exact ⟨a', List.mem_range.mp ha', _, h'.1, h'.2⟩

theorem OMA.lift16_step256 (a' : ℕ) (ha' : a' < 16) (q r : ℕ) (hr : r < 256) :
    OMA.lift 16 (OMA.mul16 a') (256 * q + r) =
      256 * OMA.lift 16 (OMA.mul16 a') q + OMA.low a' r := by
  have h0 : OMA.mul16 a' 0 = 0 := OMA.mul16_zero a' ha'
  have e1 : 256 * q + r = 16 * (16 * q + r / 16) + r % 16 := by omega
  rw [e1, OMA.lift_step 16 (by norm_num) _ h0 _ _ (Nat.mod_lt _ (by norm_num)),
    OMA.lift_step 16 (by norm_num) _ h0 _ _ (by omega)]
  unfold OMA.low
  omega

/-- Nim-multiplication by 16 acts on base 256 digits through `OMA.dig`. -/
theorem OMA.nimMul_16 (b : ℕ) :
    OMA.S_oeis_a335161.nimMul 16 b = OMA.lift 256 OMA.dig b := by
  induction b using Nat.strong_induction_on with
  | _ b ihb =>
    have key := OMA.mex_digits 8 256 16 (by norm_num) (by norm_num) OMA.dig OMA.low
      (OMA.lift 256 OMA.dig) (fun a' => OMA.lift 16 (OMA.mul16 a'))
      (OMA.lift_zero _ _)
      OMA.dig_lt
      OMA.low_lt
      (fun q r hr => OMA.lift_step 256 (by norm_num) _ OMA.dig_zero q r hr)
      OMA.lift16_step256
      OMA.avoid256 OMA.min256 OMA.surj256 b
    rw [OMA.S_oeis_a335161.nimMul]
    apply IsLeast.csInf_eq
    constructor
    · intro a' ha' b' hb'
      rw [OMA.nimMul_lt16 a' ha' b, ihb b' hb', OMA.nimMul_lt16 a' ha' b']
      exact key.1 a' ha' b' hb'
    · intro m hm
      by_contra hlt
      obtain ⟨a', ha', b', hb', heq⟩ := key.2 m (lt_of_not_ge hlt)
      apply hm a' ha' b' hb'
      rw [OMA.nimMul_lt16 a' ha' b, ihb b' hb', OMA.nimMul_lt16 a' ha' b']
      exact heq

theorem OMA.a_eq (n : ℕ) : OMA.S_oeis_a335161.a n = OMA.lift 256 OMA.dig (2 ^ n) := by
  unfold OMA.S_oeis_a335161.a
  rw [show (2 : ℕ) ^ 4 = 16 from rfl]
  exact OMA.nimMul_16 _

theorem OMA.a_rec (n : ℕ) (hn : 7 < n) :
    OMA.S_oeis_a335161.a n = 256 * OMA.S_oeis_a335161.a (n - 8) := by
  rw [OMA.a_eq, OMA.a_eq]
  have hpow : 2 ^ n = 256 * 2 ^ (n - 8) + 0 := by
    have h1 : 256 * 2 ^ (n - 8) = 2 ^ 8 * 2 ^ (n - 8) := by norm_num
    rw [Nat.add_zero, h1, ← pow_add, show 8 + (n - 8) = n by omega]
  rw [hpow, OMA.lift_step 256 (by norm_num) _ OMA.dig_zero _ _ (by norm_num), OMA.dig_zero,
    Nat.add_zero]

theorem OMA.a_small (n : ℕ) (hn : n < 8) : OMA.S_oeis_a335161.a n = OMA.dig (2 ^ n) := by
  rw [OMA.a_eq]
  have hlt : 2 ^ n < 256 := by
    calc 2 ^ n < 2 ^ 8 := Nat.pow_lt_pow_right (by norm_num) hn
      _ = 256 := by norm_num
  have h := OMA.lift_step 256 (by norm_num) OMA.dig OMA.dig_zero 0 (2 ^ n) hlt
  rw [Nat.mul_zero, Nat.zero_add, OMA.lift_zero, Nat.mul_zero, Nat.zero_add] at h
  exact h

theorem OMA.a_val0 : OMA.S_oeis_a335161.a 0 = 16 := by
  rw [OMA.a_small 0 (by norm_num)]; decide

theorem OMA.a_val1 : OMA.S_oeis_a335161.a 1 = 32 := by
  rw [OMA.a_small 1 (by norm_num)]; decide

theorem OMA.a_val2 : OMA.S_oeis_a335161.a 2 = 64 := by
  rw [OMA.a_small 2 (by norm_num)]; decide

theorem OMA.a_val3 : OMA.S_oeis_a335161.a 3 = 128 := by
  rw [OMA.a_small 3 (by norm_num)]; decide

theorem OMA.a_val4 : OMA.S_oeis_a335161.a 4 = 24 := by
  rw [OMA.a_small 4 (by norm_num)]; decide

theorem OMA.a_val5 : OMA.S_oeis_a335161.a 5 = 44 := by
  rw [OMA.a_small 5 (by norm_num)]; decide

theorem OMA.a_val6 : OMA.S_oeis_a335161.a 6 = 75 := by
  rw [OMA.a_small 6 (by norm_num)]; decide

theorem OMA.a_val7 : OMA.S_oeis_a335161.a 7 = 141 := by
  rw [OMA.a_small 7 (by norm_num)]; decide

theorem OMA.solution : type_of% @OMA.S_oeis_a335161.main := by
  refine ⟨OMA.a_rec, ?_⟩
  have hpoly : ((1 - 2 * PowerSeries.X) * (1 + 2 * PowerSeries.X) * (1 + 4 * PowerSeries.X ^ 2) *
      (1 + 16 * PowerSeries.X ^ 4) : PowerSeries ℤ) =
      1 - PowerSeries.C 256 * PowerSeries.X ^ 8 := by
    have h256 : (PowerSeries.C 256 : PowerSeries ℤ) = 256 := by simp
    rw [h256]
    ring
  have hrhs : (16 + 32 * PowerSeries.X + 64 * PowerSeries.X ^ 2 + 128 * PowerSeries.X ^ 3 +
      24 * PowerSeries.X ^ 4 + 44 * PowerSeries.X ^ 5 + 75 * PowerSeries.X ^ 6 +
      141 * PowerSeries.X ^ 7 : PowerSeries ℤ) =
      PowerSeries.C 16 * PowerSeries.X ^ 0 + PowerSeries.C 32 * PowerSeries.X ^ 1 +
      PowerSeries.C 64 * PowerSeries.X ^ 2 + PowerSeries.C 128 * PowerSeries.X ^ 3 +
      PowerSeries.C 24 * PowerSeries.X ^ 4 + PowerSeries.C 44 * PowerSeries.X ^ 5 +
      PowerSeries.C 75 * PowerSeries.X ^ 6 + PowerSeries.C 141 * PowerSeries.X ^ 7 := by
    simp
  rw [hpoly, hrhs]
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  simp only [map_add, PowerSeries.coeff_C_mul_X_pow]
  rcases lt_or_ge n 8 with hn | hn
  · interval_cases n <;>
      simp [OMA.a_val0, OMA.a_val1, OMA.a_val2, OMA.a_val3, OMA.a_val4, OMA.a_val5, OMA.a_val6,
        OMA.a_val7]
  · rw [if_pos hn, OMA.a_rec n (by omega)]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    have h6 : n ≠ 6 := by omega
    have h7 : n ≠ 7 := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
