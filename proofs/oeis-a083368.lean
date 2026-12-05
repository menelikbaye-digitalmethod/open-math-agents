import OMAStatements.S_oeis_a083368

namespace OMA.S_oeis_a083368

private theorem digitsOdd (n : ℕ) : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
  simpa [Nat.add_comm] using Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))

private theorem digitsEven {n : ℕ} (hn : n ≠ 0) :
    Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
  simpa using Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr hn)

private theorem goodOdd (n : ℕ) : IsA003754 (2 * n + 1) ↔ IsA003754 n := by
  unfold IsA003754
  rw [digitsOdd]
  cases Nat.digits 2 n <;> rfl

private theorem goodZero : IsA003754 0 := rfl

private theorem digitsOddTwo (n : ℕ) :
    hasNoAdjZerosList (0 :: 1 :: Nat.digits 2 n) =
      hasNoAdjZerosList (Nat.digits 2 n) := by
  cases Nat.digits 2 n <;> rfl

private theorem goodEvenOdd (n : ℕ) :
    IsA003754 (2 * (2 * n + 1)) ↔ IsA003754 n := by
  unfold IsA003754
  rw [digitsEven (by omega), digitsOdd, digitsOddTwo]

private theorem goodEvenEven {n : ℕ} (h : n ≠ 0) :
    ¬ IsA003754 (2 * (2 * n)) := by
  unfold IsA003754
  rw [digitsEven (by omega), digitsEven h]
  simp [hasNoAdjZerosList]

private def row := a245563Row

private def bump (c : ℕ) : List ℕ → List ℕ
  | [] => [c]
  | a :: t => (a + c) :: t

private theorem rowEven (n : ℕ) : row (2 * n) = row n := by
  by_cases h : n = 0
  · subst n
    rfl
  · unfold row a245563Row
    simp [digitsEven h, runLengthsAux]

private theorem rowCons (n c : ℕ) :
    runLengthsAux (Nat.digits 2 n) c =
      if n % 2 = 0 then (if c = 0 then row n else c :: row n)
      else bump c (row n) := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      cases c <;> rfl
    · obtain ⟨q, hq⟩ : ∃ q, n = 2 * q + n % 2 := ⟨n / 2, by omega⟩
      by_cases he : n % 2 = 0
      · have hnq : n = 2 * q := by omega
        subst n
        rw [digitsEven (by omega)]
        have hr : row (2 * q) = runLengthsAux (Nat.digits 2 q) 0 := rowEven q
        rw [hr]
        cases c <;> simp [runLengthsAux]
      · have hnq : n = 2 * q + 1 := by omega
        have hlt : q < n := by omega
        have hr : row n = runLengthsAux (Nat.digits 2 q) 1 := by
          unfold row a245563Row
          rw [hnq, digitsOdd, runLengthsAux]
        rw [hr, if_neg he, hnq, digitsOdd, runLengthsAux]
        rw [ih q hlt (c + 1), ih q hlt 1]
        by_cases e : q % 2 = 0
        · simp [e, bump, Nat.add_comm]
        · simp only [e, if_false]
          cases row q <;> simp [bump, Nat.add_comm, Nat.add_left_comm]

private theorem rowOdd (q : ℕ) : row (2 * q + 1) =
    if q % 2 = 0 then 1 :: row q else bump 1 (row q) := by
  change runLengthsAux (Nat.digits 2 (2 * q + 1)) 0 = _
  rw [digitsOdd, runLengthsAux, rowCons]
  simp

private theorem rowNil (n : ℕ) : row n = [] ↔ n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      decide
    · have e : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
      rcases e with e|e
      · conv_lhs => rw [e, rowEven]
        exact (ih _ (by omega)).trans (by omega)
      · conv_lhs => rw [e, rowOdd]
        split
        · simp [hz]
        · cases row (n / 2) <;> simp [bump, hz]

private theorem rowHeadPos {n : ℕ} (hn : n ≠ 0) : 0 < (row n).headD 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
    rcases e with e|e
    · rw [show row n = row (n / 2) by conv_lhs => rw [e, rowEven]]
      exact ih _ (by omega) (by omega)
    · rw [congrArg row e, rowOdd]
      split
      · exact Nat.zero_lt_succ 0
      · cases row (n / 2) <;> simp [bump]

-- The least representative of a row starts with a one and uses single zero separators.
private def canonical (n : ℕ) := ∃ q, n = 2 * q + 1 ∧ IsA003754 q

private theorem canonMin (x y : ℕ) (hx : canonical x) (h : row x = row y) : x ≤ y := by
  induction s : x + y using Nat.strong_induction_on generalizing x y with
  | h s ih =>
    obtain ⟨p, rfl, hp⟩ := hx
    by_cases zy : y = 0
    · have := (rowNil _).mp (h.trans ((rowNil _).mpr zy))
      omega
    · have ey : y = 2 * (y / 2) ∨ y = 2 * (y / 2) + 1 := by omega
      rcases ey with ey | ey
      · have hr : row (2 * p + 1) = row (y / 2) := by
          convert h using 1
          conv_rhs => rw [ey, rowEven]
        have := ih (2 * p + 1 + y / 2) (by omega) (2 * p + 1) (y / 2) ⟨p,rfl,hp⟩ hr rfl
        omega
      · let q := y / 2
        have e : y = 2 * q + 1 := ey
        have hr := h.trans (congrArg row e)
        rw [rowOdd, rowOdd] at hr
        by_cases ep : p % 2 = 0 <;> by_cases eq : q % 2 = 0
        · simp only [ep, eq, if_true, List.cons.injEq, true_and] at hr
          by_cases zp : p = 0
          · omega
          · have pp : p = 2 * (p / 2) := by omega
            have qq : q = 2 * (q / 2) := by omega
            have hcan : canonical (p / 2) := by
              have e' : p / 2 = 2 * (p / 2 / 2) ∨ p / 2 = 2 * (p / 2 / 2) + 1 := by omega
              rcases e' with ev | od
              · have he : p = 2 * (2 * (p / 2 / 2)) := by omega
                exact False.elim (goodEvenEven (by omega) (he ▸ hp))
              · exact ⟨_, od, (goodEvenOdd _).mp ((show p = 2 * (2 * (p / 2 / 2) + 1) by omega) ▸ hp)⟩
            have hr' : row (p / 2) = row (q / 2) := by
              convert hr using 1
              · conv_rhs => rw [pp, rowEven]
              · conv_rhs => rw [qq, rowEven]
            have := ih (p / 2 + q / 2) (by dsimp [q] at *; omega) _ _ hcan hr' rfl
            omega
        · simp only [ep, eq, if_true, if_false] at hr
          have hh := congrArg (fun r : List ℕ => r.headD 0) hr
          have hpos := rowHeadPos (n := q) (by omega)
          cases hrq : row q <;> simp [hrq, bump] at hh hpos; omega
        · simp only [ep, eq, if_true, if_false] at hr
          have hh := congrArg (fun r : List ℕ => r.headD 0) hr
          have hpos := rowHeadPos (n := p) (by omega)
          cases hrp : row p <;> simp [hrp, bump] at hh hpos; omega
        · simp only [ep, eq, if_false] at hr
          have hp' : canonical p := ⟨p / 2, by omega, (goodOdd _).mp ((show p = 2 * (p / 2) + 1 by omega) ▸ hp)⟩
          have hr' : row p = row q := by
            have hnp : row p ≠ [] := (rowNil p).not.mpr (by omega)
            have hnq : row q ≠ [] := (rowNil q).not.mpr (by omega)
            cases hrp : row p <;> cases hrq : row q <;> simp [hrp, hrq, bump] at hr hnp hnq ⊢; exact hr
          have := ih (p + q) (by omega) _ _ hp' hr' rfl
          omega

private theorem canonGood {n : ℕ} (h : canonical n) : IsA003754 n := by
  obtain ⟨q, rfl, hq⟩ := h
  exact (goodOdd q).mpr hq

private theorem canonOdd {n : ℕ} (h : canonical n) : n % 2 = 1 := by
  obtain ⟨q, rfl, _⟩ := h
  omega

private theorem existsCanon (n : ℕ) (hn : n ≠ 0) :
    ∃ m, canonical m ∧ row m = row n ∧ m ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let q := n / 2
    have e : n = 2 * q ∨ n = 2 * q + 1 := by dsimp [q]; omega
    rcases e with e | e
    · obtain ⟨m, hm, hr, hle⟩ := ih q (by omega) (by omega)
      exact ⟨m, hm, hr.trans (by rw [e, rowEven]), by omega⟩
    · by_cases z : q = 0
      · have : n = 1 := by omega
        exact ⟨1, ⟨0, rfl, goodZero⟩, congrArg row (by omega), by omega⟩
      · by_cases eq : q % 2 = 0
        · obtain ⟨m, hm, hr, hle⟩ := ih (q / 2) (by omega) (by omega)
          have qm : q = 2 * (q / 2) := by omega
          have hgood : IsA003754 (2 * m) := by
            obtain ⟨k, rfl, hk⟩ := hm
            exact (goodEvenOdd k).mpr hk
          refine ⟨2 * (2 * m) + 1, ⟨2 * m, rfl, hgood⟩, ?_, by omega⟩
          have ev : 2 * m % 2 = 0 := by omega
          rw [e, rowOdd, rowOdd, if_pos ev, if_pos eq, rowEven, hr]
          exact congrArg (List.cons 1) (by rw [show row q = row (q / 2) by conv_lhs => rw [qm, rowEven]])
        · obtain ⟨m, hm, hr, hle⟩ := ih q (by omega) z
          refine ⟨2 * m + 1, ⟨m, rfl, canonGood hm⟩, ?_, by omega⟩
          rw [e, rowOdd, rowOdd, if_neg eq, if_neg (by have := canonOdd hm; omega), hr]

private theorem firstIff (n : ℕ) : IsFirstNonEmptyRow n ↔ canonical n := by
  constructor
  · intro ⟨hn, hmin⟩
    have hn' : n ≠ 0 := fun hz => hn ((rowNil n).mpr hz)
    obtain ⟨m, hm, hr, hle⟩ := existsCanon n hn'
    have : m = n := by
      by_contra hne
      exact hmin m (by omega) hr
    simpa [← this] using hm
  · intro h
    refine ⟨?_, fun k hk he => ?_⟩
    · exact fun hz => by have := (rowNil n).mp hz; have := canonOdd h; omega
    · exact (not_lt_of_ge (canonMin n k h he.symm)) hk

private theorem dropZero (l : List ℕ) (h : hasNoAdjZerosList (0 :: l) = true) :
    hasNoAdjZerosList l = true := by
  cases l with
  | nil => rfl
  | cons d t =>
    cases d with
    | zero => simp [hasNoAdjZerosList] at h
    | succ d => exact h

private theorem goodHalf {n : ℕ} (h : IsA003754 n) : IsA003754 (n / 2) := by
  rcases (show n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 by omega) with e | e
  · by_cases hz : n / 2 = 0
    · rw [hz]
      exact goodZero
    · have hq : IsA003754 (2 * (n / 2)) := e ▸ h
      unfold IsA003754 at hq ⊢
      rw [digitsEven hz] at hq
      exact dropZero _ hq
  · exact (goodOdd _).mp (e ▸ h)

private theorem logBit {n : ℕ} (hn : n ≠ 0) (b : Bool) :
    Nat.log2 (Nat.bit b n) = Nat.log2 n + 1 := by
  rw [Nat.bit_val, Nat.log2_def]
  have hb : b.toNat < 2 := by cases b <;> decide
  rw [if_pos (by omega), show (2 * n + b.toNat) / 2 = n by omega]

-- Consecutive terms either differ only in the low bit or project to
-- consecutive terms after deleting the low bit.
private theorem consecutive (x y : ℕ) (hx : IsA003754 x) (hy : IsA003754 y)
    (hxy : x < y) (hgap : ∀ z, x < z → z < y → ¬ IsA003754 z) :
    Nat.log2 (x ^^^ y) + 1 = (row (2 * x + 1)).headD 0 := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    let u := x / 2
    have e : x = 2 * u ∨ x = 2 * u + 1 := by dsimp [u]; omega
    rcases e with e | e
    · have hg : IsA003754 (2 * u + 1) := (goodOdd _).mpr (goodHalf hx)
      have ey : y = 2 * u + 1 := by
        by_contra hn
        exact hgap _ (by omega) (by omega) hg
      have xe : x = Nat.bit false u := by simpa [Nat.bit_val] using e
      have ye : y = Nat.bit true u := by simpa [Nat.bit_val] using ey
      have hmod : x % 2 = 0 := by omega
      rw [rowOdd, if_pos hmod]
      rw [xe, ye, Nat.xor_bit, Nat.xor_self]
      rfl
    · let v := y / 2
      have huv : u < v := by dsimp [v]; omega
      have gap : ∀ z, u < z → z < v → ¬ IsA003754 z := by
        intro z huz hzv hz
        apply hgap (2 * z + 1) (by omega) (by dsimp [v] at hzv; omega)
        exact (goodOdd _).mpr hz
      have ih' := ih u (by omega) v (goodHalf hx) (goodHalf hy) huv gap
      have xe : x = Nat.bit true u := by simpa [Nat.bit_val] using e
      have ye : ∃ b : Bool, y = Nat.bit b v := by
        by_cases h : y % 2 = 0
        · exact ⟨false, by simp [Nat.bit_val]; dsimp [v]; omega⟩
        · exact ⟨true, by simp [Nat.bit_val]; dsimp [v]; omega⟩
      obtain ⟨b, ye⟩ := ye
      have hn : u ^^^ v ≠ 0 := by
        intro hz
        have := congrArg (fun w : ℕ => u ^^^ w) hz
        simp at this
        omega
      have hmod : x % 2 ≠ 0 := by omega
      have hr : row x = row (2 * u + 1) := congrArg row e
      have hp : (bump 1 (row x)).headD 0 = (row x).headD 0 + 1 := by
        cases row x <;> rfl
      rw [rowOdd, if_neg hmod, hp, hr, xe, ye, Nat.xor_bit, logBit hn, ← ih']


private theorem infiniteGood : (Set.ofPred IsA003754).Infinite := by
  let f : ℕ → ℕ := fun k => 2 ^ k - 1
  have hf : StrictMono f := by
    intro i j hij
    have h := Nat.pow_lt_pow_right (a := 2) (by decide) hij
    have hp : 0 < (2:ℕ)^i := by positivity
    dsimp [f]
    omega
  apply Set.infinite_of_injective_forall_mem hf.injective
  intro k
  change IsA003754 (2 ^ k - 1)
  induction k with
  | zero => exact goodZero
  | succ k ih =>
    have hp : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ, show (2:ℕ)^k * 2 - 1 = 2 * (2 ^ k - 1) + 1 by omega]
    exact (goodOdd _).mpr ih

private theorem infiniteFirst : (Set.ofPred IsFirstNonEmptyRow).Infinite := by
  apply Set.infinite_of_injective_forall_mem
    (f := fun k => 2 * Nat.nth IsA003754 k + 1)
  · intro i j h
    apply Nat.nth_injective infiniteGood
    change 2 * Nat.nth IsA003754 i + 1 = 2 * Nat.nth IsA003754 j + 1 at h
    omega
  · intro k
    exact (firstIff _).mpr ⟨_, rfl, Nat.nth_mem_of_infinite infiniteGood k⟩

private theorem nthFirst (k : ℕ) :
    Nat.nth IsFirstNonEmptyRow k = 2 * Nat.nth IsA003754 k + 1 := by
  have h := Nat.nth_comp_of_strictMono (p := IsFirstNonEmptyRow)
    (n := k) (f := fun q => 2 * q + 1) (by intro i j hij; dsimp; omega)
    (by
      intro n hn
      obtain ⟨q, hq, _⟩ := (firstIff _).mp hn
      exact ⟨q, hq.symm⟩)
    (fun hf => (infiniteFirst hf).elim)
  have he : (fun q => IsFirstNonEmptyRow (2 * q + 1)) = IsA003754 := by
    funext q
    apply propext
    rw [firstIff]
    constructor
    · rintro ⟨p, hp, hg⟩
      have : p = q := by omega
      simpa [this] using hg
    · exact fun hg => ⟨q, rfl, hg⟩
  rw [he] at h
  exact h.symm

private theorem result : ∀ n : ℕ, 1 ≤ n → a n = a385817First n := by
  intro n hn
  have hn' : n - 1 + 1 = n := by omega
  let k := n - 1
  have hgap : ∀ z, Nat.nth IsA003754 k < z → z < Nat.nth IsA003754 (k + 1) →
      ¬ IsA003754 z := by
    intro z hx hy hz
    exact (not_lt_of_ge (Nat.le_nth_of_lt_nth_succ hy hz)) hx
  have h := consecutive _ _ (Nat.nth_mem_of_infinite infiniteGood k)
    (Nat.nth_mem_of_infinite infiniteGood (k + 1))
    (Nat.nth_strictMono infiniteGood (Nat.lt_succ_self k)) hgap
  rw [Nat.log2_eq_log_two] at h
  unfold a a003754 a385817First
  rw [nthFirst]
  exact hn' ▸ h

end OMA.S_oeis_a083368

theorem OMA.solution : type_of% @OMA.S_oeis_a083368.main :=
  OMA.S_oeis_a083368.result
