import OMAStatements.S_oeis_a306516

open OMA.S_oeis_a306516

namespace OMA_oeis_a306516_Proof

/-! ### Part 1: Binary digit-list arithmetic helpers -/

private def valLSB (l : List ℕ) : ℕ := Nat.ofDigits 2 l
private def valMSB (l : List ℕ) : ℕ := Nat.ofDigits 2 l.reverse

private lemma valLSB_nil : valLSB [] = 0 := rfl

private lemma valLSB_cons (d : ℕ) (l : List ℕ) : valLSB (d :: l) = d + 2 * valLSB l := by
  simp [valLSB, Nat.ofDigits]

private lemma valLSB_append (l₁ l₂ : List ℕ) :
    valLSB (l₁ ++ l₂) = valLSB l₁ + 2 ^ l₁.length * valLSB l₂ := by
  induction l₁ with
  | nil => simp [valLSB_nil]
  | cons d t ih =>
    simp only [List.cons_append, valLSB_cons, ih, List.length_cons, pow_succ]
    ring

private lemma valMSB_nil : valMSB [] = 0 := rfl

private lemma valMSB_append (l₁ l₂ : List ℕ) :
    valMSB (l₁ ++ l₂) = valMSB l₁ * 2 ^ l₂.length + valMSB l₂ := by
  simp only [valMSB, List.reverse_append]
  have := valLSB_append l₂.reverse l₁.reverse
  simp only [valLSB, List.length_reverse] at this
  rw [this]
  ring

private lemma valLSB_replicate_zero (n : ℕ) : valLSB (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, valLSB_cons, ih]

private lemma valLSB_replicate_one (n : ℕ) : valLSB (List.replicate n 1) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, valLSB_cons, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private lemma valMSB_replicate_zero (n : ℕ) : valMSB (List.replicate n 0) = 0 := by
  simpa [valMSB, valLSB] using valLSB_replicate_zero n

private lemma valMSB_replicate_one (n : ℕ) : valMSB (List.replicate n 1) = 2 ^ n - 1 := by
  simpa [valMSB, valLSB] using valLSB_replicate_one n

private lemma digits_valMSB {l : List ℕ} (hhead : l.head? = some 1) (hbits : ∀ d ∈ l, d < 2) :
    Nat.digits 2 (valMSB l) = l.reverse := by
  rw [valMSB]
  apply Nat.digits_ofDigits 2 (by omega) l.reverse
  · intro d hd
    exact hbits d (List.mem_reverse.1 hd)
  · intro hne
    cases l with
    | nil => simp at hhead
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp

private lemma binDigits_valMSB {l : List ℕ} (hhead : l.head? = some 1) (hbits : ∀ d ∈ l, d < 2) :
    binDigits (valMSB l) = l := by
  simp [binDigits, digits_valMSB hhead hbits]

private lemma rev2_valMSB {l : List ℕ} (hhead : l.head? = some 1) (hbits : ∀ d ∈ l, d < 2) :
    rev2 (valMSB l) = valLSB l := by
  simp [rev2, valLSB, digits_valMSB hhead hbits]

private lemma radd_valMSB {l : List ℕ} (hhead : l.head? = some 1) (hbits : ∀ d ∈ l, d < 2) :
    radd (valMSB l) = valMSB l + valLSB l := by
  simp [radd, rev2_valMSB hhead hbits]

private lemma not_pal_of_10_00 {n : ℕ} {s : List ℕ}
    (h : binDigits n = [1, 0] ++ s ++ [0, 0]) : ¬ IsBinPalindrome n := by
  intro hpal
  have heq : binDigits n = (binDigits n).reverse := by
    simp [binDigits, IsBinPalindrome] at hpal ⊢
    exact hpal
  rw [h] at heq
  have hhd := congrArg List.head? heq
  simp at hhd

private lemma not_pal_of_11_01 {n : ℕ} {s : List ℕ}
    (h : binDigits n = [1, 1] ++ s ++ [0, 1]) : ¬ IsBinPalindrome n := by
  intro hpal
  have heq : binDigits n = (binDigits n).reverse := by
    simp [binDigits, IsBinPalindrome] at hpal ⊢
    exact hpal
  rw [h] at heq
  have h1 := congrArg (fun l => (l.drop 1).head?) heq
  simp at h1

private lemma not_pal_of_10_11 {n : ℕ} {s : List ℕ}
    (h : binDigits n = [1, 0] ++ s ++ [1, 1]) : ¬ IsBinPalindrome n := by
  intro hpal
  have heq : binDigits n = (binDigits n).reverse := by
    simp [binDigits, IsBinPalindrome] at hpal ⊢
    exact hpal
  rw [h] at heq
  have h1 := congrArg (fun l => (l.drop 1).head?) heq
  simp at h1

private lemma even_of_hasStructure10s00 {n : ℕ} (h : HasStructure10s00 n) : n % 2 = 0 := by
  obtain ⟨s, hs⟩ := h
  have hdig : Nat.digits 2 n = 0 :: 0 :: (s.reverse ++ [0, 1]) := by
    have := congrArg List.reverse hs
    simpa [binDigits] using this
  have hval : n = Nat.ofDigits 2 (Nat.digits 2 n) := (Nat.ofDigits_digits 2 n).symm
  rw [hdig] at hval
  simp only [Nat.ofDigits] at hval
  omega

/-! ### Part 2: Explicit period-4 cycles for even and odd `k ≥ 11` -/

private def evenS (a : ℕ) : List ℕ :=
  [1, 0, 0, 0, 1] ++ List.replicate a 0 ++ [0, 0, 1, 0] ++ List.replicate (a + 1) 1 ++
    [1, 0, 0, 0, 1]

private def evenX0 (a m : ℕ) : List ℕ :=
  [1, 0] ++ List.replicate m 1 ++ evenS a ++ List.replicate m 0 ++ [0, 0]

private def evenX1 (a m : ℕ) : List ℕ :=
  [1, 1] ++ List.replicate m 0 ++ [0, 0, 0, 1, 0, 1] ++ List.replicate (a + 1) 1 ++
    [0, 1, 0, 0] ++ List.replicate a 0 ++ [0, 0, 1, 0] ++ List.replicate m 1 ++ [0, 1]

private def evenX2 (a m : ℕ) : List ℕ :=
  [1, 0] ++ List.replicate m 1 ++ [1, 0, 1, 0, 1, 1] ++ List.replicate a 0 ++
    [0, 0, 1, 0, 1] ++ List.replicate a 1 ++ [0, 1, 0, 1, 1] ++ List.replicate m 0 ++ [0, 0]

private def evenX3 (a m : ℕ) : List ℕ :=
  [1, 1] ++ List.replicate m 0 ++ [1, 0, 0, 0, 0, 0] ++ List.replicate a 1 ++
    [0, 1, 1, 1] ++ List.replicate a 0 ++ [1, 0, 0, 0, 0, 0] ++ List.replicate m 1 ++ [0, 1]

private def oddS (a : ℕ) : List ℕ :=
  [1, 0, 0, 0, 1] ++ List.replicate a 0 ++ [0, 0, 1, 0] ++ List.replicate a 1 ++
    [1, 0, 0, 0, 1]

private def oddX0 (a m : ℕ) : List ℕ :=
  [1, 0] ++ List.replicate m 1 ++ oddS a ++ List.replicate m 0 ++ [0, 0]

private def oddX1 (a m : ℕ) : List ℕ :=
  [1, 1] ++ List.replicate m 0 ++ [0, 0, 0, 1, 0] ++ List.replicate a 1 ++
    [0, 1, 1, 1] ++ List.replicate a 0 ++ [0, 0, 0, 1, 0] ++ List.replicate m 1 ++ [0, 1]

private def oddX2 (a m : ℕ) : List ℕ :=
  [1, 0] ++ List.replicate m 1 ++ [1, 0, 1, 0, 1, 1] ++ List.replicate a 0 ++
    [0, 1, 0, 1] ++ List.replicate a 1 ++ [0, 1, 0, 1, 1] ++ List.replicate m 0 ++ [0, 0]

private def oddX3 (a m : ℕ) : List ℕ :=
  [1, 1] ++ List.replicate m 0 ++ [1, 0, 0, 0, 0, 0, 1] ++ List.replicate a 1 ++
    [0, 1] ++ List.replicate a 0 ++ [1, 0, 0, 0, 0, 0] ++ List.replicate m 1 ++ [0, 1]

private def evenSeed (a : ℕ) : List ℕ :=
  [1, 0, 0, 0, 0, 0] ++ List.replicate (a + 2) 0 ++ List.replicate (a + 4) 1 ++
    [0, 0, 0, 0, 1, 1]

private lemma bits_lt_two_evenX0 (a m : ℕ) : ∀ d ∈ evenX0 a m, d < 2 := by
  intro d hd
  simp only [evenX0, evenS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hd
  rcases hd with (((((h | h) | (((((h | h) | h) | h) | h))) | h) | h)) <;> omega

private lemma bits_lt_two_evenX1 (a m : ℕ) : ∀ d ∈ evenX1 a m, d < 2 := by
  intro d hd
  simp only [evenX1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hd
  rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> omega

private lemma bits_lt_two_evenX2 (a m : ℕ) : ∀ d ∈ evenX2 a m, d < 2 := by
  intro d hd
  simp only [evenX2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hd
  rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> omega

private lemma bits_lt_two_evenX3 (a m : ℕ) : ∀ d ∈ evenX3 a m, d < 2 := by
  intro d hd
  simp only [evenX3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hd
  rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> omega

private lemma bits_lt_two_oddX0 (a m : ℕ) : ∀ d ∈ oddX0 a m, d < 2 := by
  intro d hd
  simp only [oddX0, oddS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hd
  rcases hd with (((((h | h) | (((((h | h) | h) | h) | h))) | h) | h)) <;> omega

private lemma bits_lt_two_oddX1 (a m : ℕ) : ∀ d ∈ oddX1 a m, d < 2 := by
  intro d hd
  simp only [oddX1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hd
  rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> omega

private lemma bits_lt_two_oddX2 (a m : ℕ) : ∀ d ∈ oddX2 a m, d < 2 := by
  intro d hd
  simp only [oddX2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hd
  rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> omega

private lemma bits_lt_two_oddX3 (a m : ℕ) : ∀ d ∈ oddX3 a m, d < 2 := by
  intro d hd
  simp only [oddX3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hd
  rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> omega

private lemma bits_lt_two_evenSeed (a : ℕ) : ∀ d ∈ evenSeed a, d < 2 := by
  intro d hd
  simp only [evenSeed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hd
  rcases hd with (((h | h) | h) | h) <;> omega

private lemma valMSB_evenX0_zero (a : ℕ) : valMSB (evenX0 a 0) = lower (2 * a + 12) := by
  have h1 : (2 * a + 12 + 6) / 2 = a + 9 := by omega
  have h2 : (2 * a + 12 - 8) / 2 = a + 2 := by omega
  simp only [evenX0, evenS, lower, h1, h2, valMSB_append, valMSB_replicate_zero,
    valMSB_replicate_one, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  simp only [valMSB, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Nat.ofDigits]
  have hpow1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have hpow2 : 1 ≤ 2 ^ (a + 2) := Nat.one_le_two_pow
  zify [hpow1, hpow2]
  ring

private lemma valMSB_oddX0_zero (a : ℕ) : valMSB (oddX0 a 0) = lower (2 * a + 11) := by
  have h1 : (2 * a + 11 + 6) / 2 = a + 8 := by omega
  have h2 : (2 * a + 11 - 8) / 2 = a + 1 := by omega
  simp only [oddX0, oddS, lower, h1, h2, valMSB_append, valMSB_replicate_zero,
    valMSB_replicate_one, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  simp only [valMSB, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Nat.ofDigits]
  have hpow1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hpow2 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  zify [hpow1, hpow2]
  ring

private lemma radd_evenX0 (a m : ℕ) : radd (valMSB (evenX0 a m)) = valMSB (evenX1 a m) := by
  rw [radd_valMSB (by simp [evenX0]) (bits_lt_two_evenX0 a m)]
  simp only [evenX0, evenS, evenX1, valMSB_append, valLSB_append, valMSB_replicate_zero,
    valMSB_replicate_one, valLSB_replicate_zero, valLSB_replicate_one, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  simp only [valMSB, valLSB, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.ofDigits]
  have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  zify [hp1, hp2]
  ring

private lemma radd_evenX1 (a m : ℕ) : radd (valMSB (evenX1 a m)) = valMSB (evenX2 a m) := by
  rw [radd_valMSB (by simp [evenX1]) (bits_lt_two_evenX1 a m)]
  simp only [evenX1, evenX2, valMSB_append, valLSB_append, valMSB_replicate_zero,
    valMSB_replicate_one, valLSB_replicate_zero, valLSB_replicate_one, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  simp only [valMSB, valLSB, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.ofDigits]
  have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hp3 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  zify [hp1, hp2, hp3]
  ring

private lemma radd_evenX2 (a m : ℕ) : radd (valMSB (evenX2 a m)) = valMSB (evenX3 a m) := by
  rw [radd_valMSB (by simp [evenX2]) (bits_lt_two_evenX2 a m)]
  simp only [evenX2, evenX3, valMSB_append, valLSB_append, valMSB_replicate_zero,
    valMSB_replicate_one, valLSB_replicate_zero, valLSB_replicate_one, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  simp only [valMSB, valLSB, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.ofDigits]
  have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  zify [hp1, hp2]
  ring

private lemma radd_evenX3 (a m : ℕ) : radd (valMSB (evenX3 a m)) = valMSB (evenX0 a (m + 1)) := by
  rw [radd_valMSB (by simp [evenX3]) (bits_lt_two_evenX3 a m)]
  simp only [evenX3, evenX0, evenS, valMSB_append, valLSB_append, valMSB_replicate_zero,
    valMSB_replicate_one, valLSB_replicate_zero, valLSB_replicate_one, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  simp only [valMSB, valLSB, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.ofDigits]
  have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hp3 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hp4 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  zify [hp1, hp2, hp3, hp4]
  ring

private lemma radd_oddX0 (a m : ℕ) : radd (valMSB (oddX0 a m)) = valMSB (oddX1 a m) := by
  rw [radd_valMSB (by simp [oddX0]) (bits_lt_two_oddX0 a m)]
  simp only [oddX0, oddS, oddX1, valMSB_append, valLSB_append, valMSB_replicate_zero,
    valMSB_replicate_one, valLSB_replicate_zero, valLSB_replicate_one, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  simp only [valMSB, valLSB, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.ofDigits]
  have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  zify [hp1, hp2]
  ring

private lemma radd_oddX1 (a m : ℕ) : radd (valMSB (oddX1 a m)) = valMSB (oddX2 a m) := by
  rw [radd_valMSB (by simp [oddX1]) (bits_lt_two_oddX1 a m)]
  simp only [oddX1, oddX2, valMSB_append, valLSB_append, valMSB_replicate_zero,
    valMSB_replicate_one, valLSB_replicate_zero, valLSB_replicate_one, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  simp only [valMSB, valLSB, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.ofDigits]
  have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  zify [hp1, hp2]
  ring

private lemma radd_oddX2 (a m : ℕ) : radd (valMSB (oddX2 a m)) = valMSB (oddX3 a m) := by
  rw [radd_valMSB (by simp [oddX2]) (bits_lt_two_oddX2 a m)]
  simp only [oddX2, oddX3, valMSB_append, valLSB_append, valMSB_replicate_zero,
    valMSB_replicate_one, valLSB_replicate_zero, valLSB_replicate_one, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  simp only [valMSB, valLSB, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.ofDigits]
  have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  zify [hp1, hp2]
  ring

private lemma radd_oddX3 (a m : ℕ) : radd (valMSB (oddX3 a m)) = valMSB (oddX0 a (m + 1)) := by
  rw [radd_valMSB (by simp [oddX3]) (bits_lt_two_oddX3 a m)]
  simp only [oddX3, oddX0, oddS, valMSB_append, valLSB_append, valMSB_replicate_zero,
    valMSB_replicate_one, valLSB_replicate_zero, valLSB_replicate_one, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  simp only [valMSB, valLSB, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.ofDigits]
  have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hp3 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  zify [hp1, hp2, hp3]
  ring

private lemma radd_evenSeed (a : ℕ) : radd (valMSB (evenSeed a)) = lower (2 * a + 12) := by
  rw [← valMSB_evenX0_zero, radd_valMSB (by simp [evenSeed]) (bits_lt_two_evenSeed a)]
  simp only [evenSeed, evenX0, evenS, valMSB_append, valLSB_append, valMSB_replicate_zero,
    valMSB_replicate_one, valLSB_replicate_zero, valLSB_replicate_one, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  simp only [valMSB, valLSB, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.ofDigits]
  have hp1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ (a + 4) := Nat.one_le_two_pow
  zify [hp1, hp2]
  ring

private lemma radd_iter_even (a m : ℕ) :
    radd^[4 * m] (lower (2 * a + 12)) = valMSB (evenX0 a m) := by
  induction m with
  | zero => simp [valMSB_evenX0_zero]
  | succ m ih =>
    have hmul : 4 * (m + 1) = 4 + 4 * m := by omega
    rw [hmul, Function.iterate_add_apply, ih]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [radd_evenX0, radd_evenX1, radd_evenX2, radd_evenX3]

private lemma radd_iter_odd (a m : ℕ) :
    radd^[4 * m] (lower (2 * a + 11)) = valMSB (oddX0 a m) := by
  induction m with
  | zero => simp [valMSB_oddX0_zero]
  | succ m ih =>
    have hmul : 4 * (m + 1) = 4 + 4 * m := by omega
    rw [hmul, Function.iterate_add_apply, ih]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [radd_oddX0, radd_oddX1, radd_oddX2, radd_oddX3]

private lemma even_traj_cases (a t : ℕ) :
    radd^[t] (lower (2 * a + 12)) = valMSB (evenX0 a (t / 4)) ∨
    radd^[t] (lower (2 * a + 12)) = valMSB (evenX1 a (t / 4)) ∨
    radd^[t] (lower (2 * a + 12)) = valMSB (evenX2 a (t / 4)) ∨
    radd^[t] (lower (2 * a + 12)) = valMSB (evenX3 a (t / 4)) := by
  set m := t / 4
  have ht : t = t % 4 + 4 * m := by omega
  have hr : t % 4 < 4 := Nat.mod_lt t (by omega)
  rw [ht, Function.iterate_add_apply, radd_iter_even]
  interval_cases (t % 4)
  · left; rfl
  · right; left; exact radd_evenX0 a m
  · right; right; left; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [radd_evenX0, radd_evenX1]
  · right; right; right; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [radd_evenX0, radd_evenX1, radd_evenX2]

private lemma odd_traj_cases (a t : ℕ) :
    radd^[t] (lower (2 * a + 11)) = valMSB (oddX0 a (t / 4)) ∨
    radd^[t] (lower (2 * a + 11)) = valMSB (oddX1 a (t / 4)) ∨
    radd^[t] (lower (2 * a + 11)) = valMSB (oddX2 a (t / 4)) ∨
    radd^[t] (lower (2 * a + 11)) = valMSB (oddX3 a (t / 4)) := by
  set m := t / 4
  have ht : t = t % 4 + 4 * m := by omega
  have hr : t % 4 < 4 := Nat.mod_lt t (by omega)
  rw [ht, Function.iterate_add_apply, radd_iter_odd]
  interval_cases (t % 4)
  · left; rfl
  · right; left; exact radd_oddX0 a m
  · right; right; left; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [radd_oddX0, radd_oddX1]
  · right; right; right; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [radd_oddX0, radd_oddX1, radd_oddX2]

private lemma hasStructure_and_cycle_lower {k : ℕ} (hk : 11 ≤ k) :
    HasStructure10s00 (lower k) ∧ HasPeriod4Cycle (lower k) := by
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hja : 6 ≤ j := by omega
    set a := j - 6
    have hk_eq : k = 2 * a + 12 := by omega
    rw [hk_eq]
    refine ⟨⟨evenS a, ?_⟩, ⟨fun t => ?_, evenS a, fun m => ?_⟩⟩
    · rw [← valMSB_evenX0_zero, binDigits_valMSB (by simp [evenX0]) (bits_lt_two_evenX0 a 0)]
      simp [evenX0]
    · rcases even_traj_cases a t with h | h | h | h
      · rw [h]
        apply not_pal_of_10_00 (s := List.replicate (t / 4) 1 ++ evenS a ++ List.replicate (t / 4) 0)
        rw [binDigits_valMSB (by simp [evenX0]) (bits_lt_two_evenX0 a (t / 4))]
        simp [evenX0, List.append_assoc]
      · rw [h]
        apply not_pal_of_11_01 (s := List.replicate (t / 4) 0 ++ [0, 0, 0, 1, 0, 1] ++
          List.replicate (a + 1) 1 ++ [0, 1, 0, 0] ++ List.replicate a 0 ++ [0, 0, 1, 0] ++
          List.replicate (t / 4) 1)
        rw [binDigits_valMSB (by simp [evenX1]) (bits_lt_two_evenX1 a (t / 4))]
        simp [evenX1, List.append_assoc]
      · rw [h]
        apply not_pal_of_10_00 (s := List.replicate (t / 4) 1 ++ [1, 0, 1, 0, 1, 1] ++
          List.replicate a 0 ++ [0, 0, 1, 0, 1] ++ List.replicate a 1 ++ [0, 1, 0, 1, 1] ++
          List.replicate (t / 4) 0)
        rw [binDigits_valMSB (by simp [evenX2]) (bits_lt_two_evenX2 a (t / 4))]
        simp [evenX2, List.append_assoc]
      · rw [h]
        apply not_pal_of_11_01 (s := List.replicate (t / 4) 0 ++ [1, 0, 0, 0, 0, 0] ++
          List.replicate a 1 ++ [0, 1, 1, 1] ++ List.replicate a 0 ++ [1, 0, 0, 0, 0, 0] ++
          List.replicate (t / 4) 1)
        rw [binDigits_valMSB (by simp [evenX3]) (bits_lt_two_evenX3 a (t / 4))]
        simp [evenX3, List.append_assoc]
    · rw [radd_iter_even, binDigits_valMSB (by simp [evenX0]) (bits_lt_two_evenX0 a m)]
      rfl
  · have hja : 5 ≤ j := by omega
    set a := j - 5
    have hk_eq : k = 2 * a + 11 := by omega
    rw [hk_eq]
    refine ⟨⟨oddS a, ?_⟩, ⟨fun t => ?_, oddS a, fun m => ?_⟩⟩
    · rw [← valMSB_oddX0_zero, binDigits_valMSB (by simp [oddX0]) (bits_lt_two_oddX0 a 0)]
      simp [oddX0]
    · rcases odd_traj_cases a t with h | h | h | h
      · rw [h]
        apply not_pal_of_10_00 (s := List.replicate (t / 4) 1 ++ oddS a ++ List.replicate (t / 4) 0)
        rw [binDigits_valMSB (by simp [oddX0]) (bits_lt_two_oddX0 a (t / 4))]
        simp [oddX0, List.append_assoc]
      · rw [h]
        apply not_pal_of_11_01 (s := List.replicate (t / 4) 0 ++ [0, 0, 0, 1, 0] ++
          List.replicate a 1 ++ [0, 1, 1, 1] ++ List.replicate a 0 ++ [0, 0, 0, 1, 0] ++
          List.replicate (t / 4) 1)
        rw [binDigits_valMSB (by simp [oddX1]) (bits_lt_two_oddX1 a (t / 4))]
        simp [oddX1, List.append_assoc]
      · rw [h]
        apply not_pal_of_10_00 (s := List.replicate (t / 4) 1 ++ [1, 0, 1, 0, 1, 1] ++
          List.replicate a 0 ++ [0, 1, 0, 1] ++ List.replicate a 1 ++ [0, 1, 0, 1, 1] ++
          List.replicate (t / 4) 0)
        rw [binDigits_valMSB (by simp [oddX2]) (bits_lt_two_oddX2 a (t / 4))]
        simp [oddX2, List.append_assoc]
      · rw [h]
        apply not_pal_of_11_01 (s := List.replicate (t / 4) 0 ++ [1, 0, 0, 0, 0, 0, 1] ++
          List.replicate a 1 ++ [0, 1] ++ List.replicate a 0 ++ [1, 0, 0, 0, 0, 0] ++
          List.replicate (t / 4) 1)
        rw [binDigits_valMSB (by simp [oddX3]) (bits_lt_two_oddX3 a (t / 4))]
        simp [oddX3, List.append_assoc]
    · rw [radd_iter_odd, binDigits_valMSB (by simp [oddX0]) (bits_lt_two_oddX0 a m)]
      rfl

/-! ### Part 3: 6-bit boundary analysis ruling out even 1-step and all 2-step preimages -/

private def revBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, n => (n % 2) * 2 ^ d + revBits d (n / 2)

private lemma ofDigits_take {l : List ℕ} (hbits : ∀ b ∈ l, b < 2) (d : ℕ) :
    Nat.ofDigits 2 (l.take d) = (Nat.ofDigits 2 l) % 2 ^ d := by
  induction d generalizing l with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    cases l with
    | nil => simp
    | cons b t =>
      have hb : b < 2 := hbits b (by simp)
      have ht : ∀ x ∈ t, x < 2 := fun x hx => hbits x (by simp [hx])
      simp only [List.take_succ_cons, Nat.ofDigits, Nat.cast_id, pow_succ']
      rw [ih ht]
      have hdiv : (b + 2 * Nat.ofDigits 2 t) % (2 * 2 ^ d) =
          b + 2 * (Nat.ofDigits 2 t % 2 ^ d) := by
        have hlt : b + 2 * (Nat.ofDigits 2 t % 2 ^ d) < 2 * 2 ^ d := by
          have := Nat.mod_lt (Nat.ofDigits 2 t) (Nat.two_pow_pos d)
          omega
        have hmod : (b + 2 * Nat.ofDigits 2 t) % (2 * 2 ^ d) =
            (b + 2 * (Nat.ofDigits 2 t % 2 ^ d)) % (2 * 2 ^ d) := by
          have h1 : 2 * Nat.ofDigits 2 t =
              2 * (2 ^ d * (Nat.ofDigits 2 t / 2 ^ d) + Nat.ofDigits 2 t % 2 ^ d) := by
            rw [Nat.div_add_mod]
          rw [h1]
          have h2 : b + 2 * (2 ^ d * (Nat.ofDigits 2 t / 2 ^ d) + Nat.ofDigits 2 t % 2 ^ d) =
              (b + 2 * (Nat.ofDigits 2 t % 2 ^ d)) + (2 * 2 ^ d) * (Nat.ofDigits 2 t / 2 ^ d) := by
            ring
          rw [h2, Nat.add_mul_mod_self_left]
        rw [hmod, Nat.mod_eq_of_lt hlt]
      exact hdiv.symm

private lemma ofDigits_drop {l : List ℕ} (hbits : ∀ b ∈ l, b < 2) (k : ℕ) :
    Nat.ofDigits 2 (l.drop k) = (Nat.ofDigits 2 l) / 2 ^ k := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons b t =>
      have hb : b < 2 := hbits b (by simp)
      have ht : ∀ x ∈ t, x < 2 := fun x hx => hbits x (by simp [hx])
      simp only [List.drop_succ_cons, Nat.ofDigits, Nat.cast_id, pow_succ']
      rw [ih ht, ← Nat.div_div_eq_div_mul]
      congr 1
      omega

private lemma ofDigits_reverse_eq_revBits {l : List ℕ} (hbits : ∀ b ∈ l, b < 2) :
    Nat.ofDigits 2 l.reverse = revBits l.length (Nat.ofDigits 2 l) := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have hb : b < 2 := hbits b (by simp)
    have ht : ∀ x ∈ t, x < 2 := fun x hx => hbits x (by simp [hx])
    simp only [List.reverse_cons, List.length_cons, revBits, Nat.ofDigits, Nat.cast_id]
    have h1 : (b + 2 * Nat.ofDigits 2 t) % 2 = b := by omega
    have h2 : (b + 2 * Nat.ofDigits 2 t) / 2 = Nat.ofDigits 2 t := by omega
    rw [h1, h2, ← ih ht]
    have hlen : t.reverse.length = t.length := List.length_reverse
    have happ := valLSB_append t.reverse [b]
    simp only [valLSB, hlen, Nat.ofDigits, Nat.cast_id, mul_zero, add_zero] at happ
    rw [happ]
    ring

private lemma rev2_mod_two_pow {n d : ℕ} (hd : d ≤ (Nat.digits 2 n).length) :
    rev2 n % 2 ^ d = revBits d (n / 2 ^ ((Nat.digits 2 n).length - d)) := by
  set l := Nat.digits 2 n
  have hl_bits : ∀ b ∈ l, b < 2 := fun b hb => Nat.digits_lt_base (by omega) hb
  have hlrev_bits : ∀ b ∈ l.reverse, b < 2 := fun b hb => hl_bits b (List.mem_reverse.1 hb)
  have h1 : rev2 n % 2 ^ d = Nat.ofDigits 2 (l.reverse.take d) := by
    rw [rev2, ofDigits_take hlrev_bits d]
  have h2 : l.reverse.take d = (l.drop (l.length - d)).reverse := by
    rw [List.reverse_drop, Nat.sub_sub_self hd]
  have h3 : (l.drop (l.length - d)).length = d := by
    simp [Nat.sub_sub_self hd]
  have hdrop_bits : ∀ b ∈ l.drop (l.length - d), b < 2 :=
    fun b hb => hl_bits b (List.mem_of_mem_drop hb)
  rw [h1, h2, ofDigits_reverse_eq_revBits hdrop_bits, h3, ofDigits_drop hl_bits,
    Nat.ofDigits_digits]

private lemma rev2_div_two_pow {n d : ℕ} (hd : d ≤ (Nat.digits 2 n).length) :
    rev2 n / 2 ^ ((Nat.digits 2 n).length - d) = revBits d (n % 2 ^ d) := by
  set l := Nat.digits 2 n
  have hl_bits : ∀ b ∈ l, b < 2 := fun b hb => Nat.digits_lt_base (by omega) hb
  have hlrev_bits : ∀ b ∈ l.reverse, b < 2 := fun b hb => hl_bits b (List.mem_reverse.1 hb)
  have h1 : rev2 n / 2 ^ (l.length - d) = Nat.ofDigits 2 (l.reverse.drop (l.length - d)) := by
    rw [rev2, ofDigits_drop hlrev_bits (l.length - d)]
  have h2 : l.reverse.drop (l.length - d) = (l.take d).reverse := by
    rw [List.reverse_take]
  have h3 : (l.take d).length = d := by
    simp [Nat.min_eq_left hd]
  have htake_bits : ∀ b ∈ l.take d, b < 2 :=
    fun b hb => hl_bits b (List.mem_of_mem_take hb)
  rw [h1, h2, ofDigits_reverse_eq_revBits htake_bits, h3, ofDigits_take hl_bits,
    Nat.ofDigits_digits]

private lemma ofDigits_lt_two_pow {l : List ℕ} (hbits : ∀ b ∈ l, b < 2) :
    Nat.ofDigits 2 l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    have hb : b < 2 := hbits b (by simp)
    have ht : ∀ x ∈ t, x < 2 := fun x hx => hbits x (by simp [hx])
    simp only [Nat.ofDigits, Nat.cast_id, List.length_cons, pow_succ']
    have := ih ht
    omega

private lemma rev2_lt_two_pow (n : ℕ) : rev2 n < 2 ^ (Nat.digits 2 n).length := by
  have hlrev_bits : ∀ b ∈ (Nat.digits 2 n).reverse, b < 2 :=
    fun b hb => Nat.digits_lt_base (by omega) (List.mem_reverse.1 hb)
  simpa [rev2, List.length_reverse] using ofDigits_lt_two_pow hlrev_bits

private lemma digits_bounds {n : ℕ} (hn : 0 < n) :
    2 ^ ((Nat.digits 2 n).length - 1) ≤ n ∧ n < 2 ^ (Nat.digits 2 n).length := by
  have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 hn.ne'
  have hlen : 1 ≤ (Nat.digits 2 n).length := Nat.pos_of_ne_zero (List.length_pos_iff.2 hne).ne'
  constructor
  · have hle := Nat.base_pow_length_digits_le 2 n (by omega) hn.ne'
    have h2 : 2 ^ (Nat.digits 2 n).length = 2 * 2 ^ ((Nat.digits 2 n).length - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hlen]
    omega
  · exact Nat.lt_base_pow_length_digits (by omega)

private lemma div_add_bounds (a b m : ℕ) :
    a / m + b / m ≤ (a + b) / m ∧ (a + b) / m ≤ a / m + b / m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 := Nat.div_add_mod a m
    have h2 := Nat.div_add_mod b m
    have hm1 := Nat.mod_lt a hm
    have hm2 := Nat.mod_lt b hm
    constructor
    · refine (Nat.le_div_iff_mul_le hm).2 ?_
      rw [add_mul, mul_comm (a / m), mul_comm (b / m)]
      omega
    · have hlt : a + b < m * (a / m + b / m + 2) := by
        rw [mul_add, mul_add]
        omega
      have hdiv : (a + b) / m < a / m + b / m + 2 := Nat.div_lt_of_lt_mul hlt
      omega

private lemma lower_bounds {k : ℕ} (hk : 11 ≤ k) :
    81 * 2 ^ k ≤ lower k ∧ lower k < 82 * 2 ^ k ∧ lower k % 64 = 4 := by
  have hk2 : 5 ≤ k / 2 := by omega
  have hhalf1 : (k + 6) / 2 = k / 2 + 3 := by omega
  have hhalf2 : (k - 8) / 2 = k / 2 - 4 := by omega
  have hsub : 1 ≤ 2 ^ (k / 2 - 4) := Nat.one_le_two_pow
  have h64 : 2 ^ 6 * 2 ^ (k / 2 - 4) = 4 * 2 ^ (k / 2) := by
    have : 6 + (k / 2 - 4) = k / 2 + 2 := by omega
    calc 2 ^ 6 * 2 ^ (k / 2 - 4) = 2 ^ (6 + (k / 2 - 4)) := (pow_add 2 _ _).symm
      _ = 2 ^ (k / 2 + 2) := by rw [this]
      _ = 4 * 2 ^ (k / 2) := by rw [pow_add]; ring
  have h8 : 2 ^ (k / 2 + 3) = 8 * 2 ^ (k / 2) := by rw [pow_add]; ring
  have hlower_eq : lower k + 60 = 81 * 2 ^ k + 12 * 2 ^ (k / 2) := by
    simp only [lower, hhalf1, hhalf2]
    rw [h8, Nat.mul_sub, h64]
    have hle : 2 ^ 6 * 1 ≤ 4 * 2 ^ (k / 2) := by
      have : 2 ^ 5 ≤ 2 ^ (k / 2) := Nat.pow_le_pow_right (by omega) hk2
      omega
    omega
  have h32 : 32 ≤ 2 ^ (k / 2) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk2
  have hpow_le : 12 * 2 ^ (k / 2) < 2 ^ k := by
    have h2 : 2 ^ (k / 2) * 2 ^ (k / 2) ≤ 2 ^ k := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  refine ⟨by omega, by omega, ?_⟩
  have hd1 : 64 ∣ 2 ^ k := by
    have : k = 6 + (k - 6) := by omega
    rw [this, pow_add]
    exact dvd_mul_right _ _
  have hd2 : 64 ∣ 2 ^ ((k + 6) / 2) := by
    have : (k + 6) / 2 = 6 + ((k + 6) / 2 - 6) := by omega
    rw [this, pow_add]
    exact dvd_mul_right _ _
  obtain ⟨q1, hq1⟩ := hd1
  obtain ⟨q2, hq2⟩ := hd2
  simp only [lower, hq1, hq2]
  omega

private lemma decide_step1 :
    ∀ hi : Fin 64, ∀ lo : Fin 64,
      32 ≤ hi.1 →
      (lo.1 + revBits 6 hi.1) % 64 = 4 →
      (hi.1 + revBits 6 lo.1 = 80 ∨ hi.1 + revBits 6 lo.1 = 81) →
      (hi.1 = 32 ∧ lo.1 = 3) ∨ (hi.1 = 48 ∧ lo.1 = 1) := by
  decide

private lemma decide_step2_same :
    ∀ hi : Fin 64, ∀ lo : Fin 64,
      32 ≤ hi.1 →
      ((lo.1 + revBits 6 hi.1) % 64 = 3 → hi.1 + revBits 6 lo.1 ≠ 31 ∧ hi.1 + revBits 6 lo.1 ≠ 32) ∧
      ((lo.1 + revBits 6 hi.1) % 64 = 1 → hi.1 + revBits 6 lo.1 ≠ 47 ∧ hi.1 + revBits 6 lo.1 ≠ 48) := by
  decide

private lemma decide_step2_short :
    ∀ hi : Fin 32, ∀ lo : Fin 32,
      16 ≤ hi.1 →
      ((lo.1 + revBits 5 hi.1) % 32 = 3 → hi.1 + revBits 5 lo.1 ≠ 31 ∧ hi.1 + revBits 5 lo.1 ≠ 32) ∧
      ((lo.1 + revBits 5 hi.1) % 32 = 1 → hi.1 + revBits 5 lo.1 ≠ 47 ∧ hi.1 + revBits 5 lo.1 ≠ 48) := by
  decide

private lemma preimage_of_lower_ends {k y : ℕ} (hk : 11 ≤ k) (hy : radd y = lower k) :
    (Nat.digits 2 y).length = k + 6 ∧
    ((y / 2 ^ k = 32 ∧ y % 64 = 3) ∨ (y / 2 ^ k = 48 ∧ y % 64 = 1)) := by
  obtain ⟨hlo, hhi, hmod64⟩ := lower_bounds hk
  have hx_pos : 0 < lower k := by have := Nat.two_pow_pos k; omega
  have hy_pos : 0 < y := by
    by_contra h0
    have : y = 0 := by omega
    subst this
    simp [radd, rev2] at hy
    omega
  set M := (Nat.digits 2 y).length
  obtain ⟨hM_lo, hM_hi⟩ := digits_bounds hy_pos
  change 2 ^ (M - 1) ≤ y at hM_lo
  change y < 2 ^ M at hM_hi
  have hrev_hi : rev2 y < 2 ^ M := rev2_lt_two_pow y
  have hM_ge : k + 6 ≤ M := by
    by_contra hlt
    have hle : M ≤ k + 5 := by omega
    have hpow : 2 ^ M ≤ 2 ^ (k + 5) := Nat.pow_le_pow_right (by omega) hle
    have h2 : 2 ^ (k + 5) = 32 * 2 ^ k := by rw [pow_add]; ring
    have : y + rev2 y < 64 * 2 ^ k := by omega
    rw [← radd, hy] at this
    omega
  have hM_le : M ≤ k + 7 := by
    by_contra hgt
    have hge : k + 7 ≤ M - 1 := by omega
    have hpow : 2 ^ (k + 7) ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by omega) hge
    have h2 : 2 ^ (k + 7) = 128 * 2 ^ k := by rw [pow_add]; ring
    have : 128 * 2 ^ k ≤ y + rev2 y := by omega
    rw [← radd, hy] at this
    omega
  have hM_ne : M ≠ k + 7 := by
    intro hMeq
    have hM1 : 1 ≤ M := by omega
    have hrev_mod2 : rev2 y % 2 = 1 := by
      have h := rev2_mod_two_pow (n := y) (d := 1) hM1
      change rev2 y % 2 ^ 1 = revBits 1 (y / 2 ^ (M - 1)) at h
      have h2M : 2 ^ M = 2 * 2 ^ (M - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hM1]
      have hdiv1 : 1 ≤ y / 2 ^ (M - 1) :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
      have hdiv2 : y / 2 ^ (M - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hdiv : y / 2 ^ (M - 1) = 1 := by omega
      rw [hdiv, pow_one] at h
      simpa [revBits] using h
    have hy_odd : y % 2 = 1 := by
      have : (y + rev2 y) % 2 = 0 := by rw [← radd, hy]; omega
      omega
    have hrev_ge : 2 ^ (M - 1) ≤ rev2 y := by
      have h := rev2_div_two_pow (n := y) (d := 1) hM1
      change rev2 y / 2 ^ (M - 1) = revBits 1 (y % 2 ^ 1) at h
      rw [pow_one, hy_odd] at h
      have h1 : rev2 y / 2 ^ (M - 1) = 1 := by simpa [revBits] using h
      have hdm := Nat.div_add_mod (rev2 y) (2 ^ (M - 1))
      rw [h1, mul_one] at hdm
      omega
    have hsum : 2 ^ M ≤ y + rev2 y := by
      have h2M : 2 ^ M = 2 * 2 ^ (M - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hM1]
      omega
    have h2 : 2 ^ (k + 7) = 128 * 2 ^ k := by rw [pow_add]; ring
    rw [hMeq, h2, ← radd, hy] at hsum
    omega
  have hM_eq : M = k + 6 := by omega
  refine ⟨hM_eq, ?_⟩
  have h6le : 6 ≤ M := by omega
  have hsub6 : M - 6 = k := by omega
  have hhi_lt : y / 2 ^ k < 64 := by
    have hpow : 2 ^ M = 64 * 2 ^ k := by rw [hM_eq, pow_add]; ring
    exact Nat.div_lt_of_lt_mul (by omega)
  have hhi_ge : 32 ≤ y / 2 ^ k := by
    have hpow : 2 ^ (M - 1) = 32 * 2 ^ k := by
      have : M - 1 = k + 5 := by omega
      rw [this, pow_add]; ring
    exact Nat.le_div_iff_mul_le (Nat.two_pow_pos k) |>.2 (by omega)
  have hlo_lt : y % 64 < 64 := Nat.mod_lt y (by omega)
  have hrev_mod : rev2 y % 64 = revBits 6 (y / 2 ^ k) := by
    have h := rev2_mod_two_pow (n := y) (d := 6) h6le
    change rev2 y % 64 = revBits 6 (y / 2 ^ (M - 6)) at h
    rwa [hsub6] at h
  have hrev_div : rev2 y / 2 ^ k = revBits 6 (y % 64) := by
    have h := rev2_div_two_pow (n := y) (d := 6) h6le
    change rev2 y / 2 ^ (M - 6) = revBits 6 (y % 64) at h
    rwa [hsub6] at h
  have hmod_eq : (y % 64 + revBits 6 (y / 2 ^ k)) % 64 = 4 := by
    rw [← hrev_mod, ← Nat.add_mod, ← radd, hy, hmod64]
  have hx_div : lower k / 2 ^ k = 81 := by
    have h1 : 81 ≤ lower k / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).2 (by omega)
    have h2 : lower k / 2 ^ k < 82 := Nat.div_lt_of_lt_mul (by omega)
    omega
  obtain ⟨hd1, hd2⟩ := div_add_bounds y (rev2 y) (2 ^ k)
  rw [← radd, hy, hx_div, hrev_div] at hd1 hd2
  have hdiv_or : y / 2 ^ k + revBits 6 (y % 64) = 80 ∨
      y / 2 ^ k + revBits 6 (y % 64) = 81 := by omega
  exact decide_step1 ⟨y / 2 ^ k, hhi_lt⟩ ⟨y % 64, hlo_lt⟩ hhi_ge hmod_eq hdiv_or

private lemma no_two_step_preimage_lower {k z : ℕ} (hk : 11 ≤ k) :
    radd (radd z) ≠ lower k := by
  intro hz
  set y := radd z
  obtain ⟨hMy, hy_ends⟩ := preimage_of_lower_ends hk hz
  have hy_pos : 0 < y := by
    have h1 : 1 ≤ (Nat.digits 2 y).length := by omega
    by_contra h0
    have hy0 : y = 0 := by omega
    rw [hy0] at h1
    simp at h1
  have hz_pos : 0 < z := by
    by_contra h0
    have : z = 0 := by omega
    subst this; simp [y, radd, rev2] at hy_pos
  set Lz := (Nat.digits 2 z).length
  obtain ⟨hLz_lo, hLz_hi⟩ := digits_bounds hz_pos
  change 2 ^ (Lz - 1) ≤ z at hLz_lo
  change z < 2 ^ Lz at hLz_hi
  have hrevz_hi : rev2 z < 2 ^ Lz := rev2_lt_two_pow z
  obtain ⟨hMy_lo, hMy_hi⟩ := digits_bounds hy_pos
  have hLz_ge : k + 5 ≤ Lz := by
    by_contra hlt
    have hle : Lz ≤ k + 4 := by omega
    have hpow : 2 ^ Lz ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by omega) hle
    have hpow2 : 2 ^ (k + 5) = 2 * 2 ^ (k + 4) := by rw [pow_succ']
    have hy_ge : 2 ^ (k + 5) ≤ y := by
      have : (Nat.digits 2 y).length - 1 = k + 5 := by omega
      rwa [this] at hMy_lo
    have : z + rev2 z < 2 ^ (k + 5) := by omega
    change y < 2 ^ (k + 5) at this
    omega
  have hLz_le : Lz ≤ k + 6 := by
    by_contra hgt
    have hge : k + 6 ≤ Lz - 1 := by omega
    have hpow : 2 ^ (k + 6) ≤ 2 ^ (Lz - 1) := Nat.pow_le_pow_right (by omega) hge
    have hy_lt : y < 2 ^ (k + 6) := by rwa [hMy] at hMy_hi
    have : 2 ^ (k + 6) ≤ z + rev2 z := by omega
    change 2 ^ (k + 6) ≤ y at this
    omega
  have hLz_cases : Lz = k + 6 ∨ Lz = k + 5 := by omega
  rcases hLz_cases with hLz_eq | hLz_eq
  · -- Same bit-length: Lz = k + 6
    have h6le : 6 ≤ Lz := by omega
    have hsub6 : Lz - 6 = k := by omega
    have hhi_lt : z / 2 ^ k < 64 := by
      have hpow : 2 ^ Lz = 64 * 2 ^ k := by rw [hLz_eq, pow_add]; ring
      exact Nat.div_lt_of_lt_mul (by omega)
    have hhi_ge : 32 ≤ z / 2 ^ k := by
      have hpow : 2 ^ (Lz - 1) = 32 * 2 ^ k := by
        have : Lz - 1 = k + 5 := by omega
        rw [this, pow_add]; ring
      exact Nat.le_div_iff_mul_le (Nat.two_pow_pos k) |>.2 (by omega)
    have hlo_lt : z % 64 < 64 := Nat.mod_lt z (by omega)
    have hrev_mod : rev2 z % 64 = revBits 6 (z / 2 ^ k) := by
      have h := rev2_mod_two_pow (n := z) (d := 6) h6le
      change rev2 z % 64 = revBits 6 (z / 2 ^ (Lz - 6)) at h
      rwa [hsub6] at h
    have hrev_div : rev2 z / 2 ^ k = revBits 6 (z % 64) := by
      have h := rev2_div_two_pow (n := z) (d := 6) h6le
      change rev2 z / 2 ^ (Lz - 6) = revBits 6 (z % 64) at h
      rwa [hsub6] at h
    have hmod_eq : (z % 64 + revBits 6 (z / 2 ^ k)) % 64 = y % 64 := by
      rw [← hrev_mod, ← Nat.add_mod]; rfl
    obtain ⟨hd1, hd2⟩ := div_add_bounds z (rev2 z) (2 ^ k)
    rw [hrev_div] at hd1 hd2
    have hdec := decide_step2_same ⟨z / 2 ^ k, hhi_lt⟩ ⟨z % 64, hlo_lt⟩ hhi_ge
    dsimp only at hdec
    rcases hy_ends with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · rw [hy2] at hmod_eq
      have ⟨hne1, hne2⟩ := hdec.1 hmod_eq
      change _ ≤ y / 2 ^ k at hd1
      change y / 2 ^ k ≤ _ at hd2
      omega
    · rw [hy2] at hmod_eq
      have ⟨hne1, hne2⟩ := hdec.2 hmod_eq
      change _ ≤ y / 2 ^ k at hd1
      change y / 2 ^ k ≤ _ at hd2
      omega
  · -- Shorter bit-length: Lz = k + 5
    have h5le : 5 ≤ Lz := by omega
    have hsub5 : Lz - 5 = k := by omega
    have hhi_lt : z / 2 ^ k < 32 := by
      have hpow : 2 ^ Lz = 32 * 2 ^ k := by rw [hLz_eq, pow_add]; ring
      exact Nat.div_lt_of_lt_mul (by omega)
    have hhi_ge : 16 ≤ z / 2 ^ k := by
      have hpow : 2 ^ (Lz - 1) = 16 * 2 ^ k := by
        have : Lz - 1 = k + 4 := by omega
        rw [this, pow_add]; ring
      exact Nat.le_div_iff_mul_le (Nat.two_pow_pos k) |>.2 (by omega)
    have hlo_lt : z % 32 < 32 := Nat.mod_lt z (by omega)
    have hrev_mod : rev2 z % 32 = revBits 5 (z / 2 ^ k) := by
      have h := rev2_mod_two_pow (n := z) (d := 5) h5le
      change rev2 z % 32 = revBits 5 (z / 2 ^ (Lz - 5)) at h
      rwa [hsub5] at h
    have hrev_div : rev2 z / 2 ^ k = revBits 5 (z % 32) := by
      have h := rev2_div_two_pow (n := z) (d := 5) h5le
      change rev2 z / 2 ^ (Lz - 5) = revBits 5 (z % 32) at h
      rwa [hsub5] at h
    have hmod_eq : (z % 32 + revBits 5 (z / 2 ^ k)) % 32 = y % 32 := by
      rw [← hrev_mod, ← Nat.add_mod]; rfl
    obtain ⟨hd1, hd2⟩ := div_add_bounds z (rev2 z) (2 ^ k)
    rw [hrev_div] at hd1 hd2
    have hdec := decide_step2_short ⟨z / 2 ^ k, hhi_lt⟩ ⟨z % 32, hlo_lt⟩ hhi_ge
    dsimp only at hdec
    rcases hy_ends with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · have hy32 : y % 32 = 3 := by omega
      rw [hy32] at hmod_eq
      have ⟨hne1, hne2⟩ := hdec.1 hmod_eq
      change _ ≤ y / 2 ^ k at hd1
      change y / 2 ^ k ≤ _ at hd2
      omega
    · have hy32 : y % 32 = 1 := by omega
      rw [hy32] at hmod_eq
      have ⟨hne1, hne2⟩ := hdec.2 hmod_eq
      change _ ≤ y / 2 ^ k at hd1
      change y / 2 ^ k ≤ _ at hd2
      omega

private lemma not_in_smaller_10s00_traj {k m t : ℕ} (hk : 11 ≤ k)
    (hm : HasStructure10s00 m) (hlt : m < lower k) : radd^[t] m ≠ lower k := by
  match t with
  | 0 => simp [hlt.ne]
  | 1 =>
    intro h
    simp only [Function.iterate_one] at h
    have hodd : m % 2 = 1 := by
      obtain ⟨_, h1 | h2⟩ := preimage_of_lower_ends hk h <;> omega
    have heven := even_of_hasStructure10s00 hm
    omega
  | t' + 2 =>
    intro h
    simp only [Function.iterate_succ_apply'] at h
    exact no_two_step_preimage_lower hk h

/-! ### Part 4: Infinitely many pairwise disjoint base-2 Reverse and Add! seeds -/

private def leadCount (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x = d then 1 + leadCount d xs else 0

private lemma leadCount_replicate_append (d n : ℕ) {x : ℕ} (hx : x ≠ d) (l : List ℕ) :
    leadCount d (List.replicate n d ++ x :: l) = n := by
  induction n with
  | zero => simp [leadCount, hx]
  | succ n ih => simp [List.replicate_succ, leadCount, ih]; omega

private lemma evenX0_len (a m : ℕ) : (evenX0 a m).length = 2 * m + 2 * a + 19 := by
  simp [evenX0, evenS]; omega

private lemma evenX1_len (a m : ℕ) : (evenX1 a m).length = 2 * m + 2 * a + 19 := by
  simp [evenX1]; omega

private lemma evenX2_len (a m : ℕ) : (evenX2 a m).length = 2 * m + 2 * a + 20 := by
  simp [evenX2]; omega

private lemma evenX3_len (a m : ℕ) : (evenX3 a m).length = 2 * m + 2 * a + 20 := by
  simp [evenX3]; omega

private lemma evenX0_trail0 (a m : ℕ) : leadCount 0 (evenX0 a m).reverse = m + 2 := by
  simp only [evenX0, evenS, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.reverse_replicate, List.nil_append, List.cons_append, List.append_assoc,
    leadCount, ↓reduceIte]
  rw [leadCount_replicate_append 0 m (by decide : (1 : ℕ) ≠ 0)]
  omega

private lemma evenX2_trail0 (a m : ℕ) : leadCount 0 (evenX2 a m).reverse = m + 2 := by
  simp only [evenX2, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.reverse_replicate, List.nil_append, List.cons_append, List.append_assoc,
    leadCount, ↓reduceIte]
  rw [leadCount_replicate_append 0 m (by decide : (1 : ℕ) ≠ 0)]
  omega

private lemma evenX1_trail1 (a m : ℕ) : leadCount 1 ((evenX1 a m).reverse.drop 2) = m := by
  have heq : (evenX1 a m).reverse.drop 2 = List.replicate m 1 ++ 0 ::
      ([1, 0, 0] ++ List.replicate a 0 ++ [0, 0, 1, 0] ++ List.replicate (a + 1) 1 ++
        [1, 0, 1, 0, 0, 0] ++ List.replicate m 0 ++ [1, 1]) := by
    simp [evenX1, List.append_assoc]
  rw [heq]
  exact leadCount_replicate_append 1 m (by omega) _

private lemma evenX3_trail1 (a m : ℕ) : leadCount 1 ((evenX3 a m).reverse.drop 2) = m := by
  have heq : (evenX3 a m).reverse.drop 2 = List.replicate m 1 ++ 0 ::
      ([0, 0, 0, 0, 1] ++ List.replicate a 0 ++ [1, 1, 1, 0] ++ List.replicate a 1 ++
        [0, 0, 0, 0, 0, 1] ++ List.replicate m 0 ++ [1, 1]) := by
    simp [evenX3, List.append_assoc]
  rw [heq]
  exact leadCount_replicate_append 1 m (by omega) _

private lemma even_traj_disjoint {a₁ a₂ t₁ t₂ : ℕ}
    (heq : radd^[t₁] (lower (2 * a₁ + 12)) = radd^[t₂] (lower (2 * a₂ + 12))) :
    a₁ = a₂ := by
  have h1 := even_traj_cases a₁ t₁
  have h2 := even_traj_cases a₂ t₂
  set m₁ := t₁ / 4
  set m₂ := t₂ / 4
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at heq <;>
    have hbin := congrArg binDigits heq
  · rw [binDigits_valMSB (by simp [evenX0]) (bits_lt_two_evenX0 _ _),
        binDigits_valMSB (by simp [evenX0]) (bits_lt_two_evenX0 _ _)] at hbin
    have hm := congrArg (fun l => leadCount 0 l.reverse) hbin
    have hlen := congrArg List.length hbin
    rw [evenX0_trail0, evenX0_trail0] at hm
    rw [evenX0_len, evenX0_len] at hlen
    omega
  · rw [binDigits_valMSB (by simp [evenX0]) (bits_lt_two_evenX0 _ _),
        binDigits_valMSB (by simp [evenX1]) (bits_lt_two_evenX1 _ _)] at hbin
    have hlast := congrArg (fun l => l.reverse.head?) hbin
    simp [evenX0, evenX1] at hlast
  · rw [binDigits_valMSB (by simp [evenX0]) (bits_lt_two_evenX0 _ _),
        binDigits_valMSB (by simp [evenX2]) (bits_lt_two_evenX2 _ _)] at hbin
    have hlen := congrArg List.length hbin
    rw [evenX0_len, evenX2_len] at hlen
    omega
  · rw [binDigits_valMSB (by simp [evenX0]) (bits_lt_two_evenX0 _ _),
        binDigits_valMSB (by simp [evenX3]) (bits_lt_two_evenX3 _ _)] at hbin
    have hlast := congrArg (fun l => l.reverse.head?) hbin
    simp [evenX0, evenX3] at hlast
  · rw [binDigits_valMSB (by simp [evenX1]) (bits_lt_two_evenX1 _ _),
        binDigits_valMSB (by simp [evenX0]) (bits_lt_two_evenX0 _ _)] at hbin
    have hlast := congrArg (fun l => l.reverse.head?) hbin
    simp [evenX1, evenX0] at hlast
  · rw [binDigits_valMSB (by simp [evenX1]) (bits_lt_two_evenX1 _ _),
        binDigits_valMSB (by simp [evenX1]) (bits_lt_two_evenX1 _ _)] at hbin
    have hm := congrArg (fun l => leadCount 1 (l.reverse.drop 2)) hbin
    have hlen := congrArg List.length hbin
    rw [evenX1_trail1, evenX1_trail1] at hm
    rw [evenX1_len, evenX1_len] at hlen
    omega
  · rw [binDigits_valMSB (by simp [evenX1]) (bits_lt_two_evenX1 _ _),
        binDigits_valMSB (by simp [evenX2]) (bits_lt_two_evenX2 _ _)] at hbin
    have hlast := congrArg (fun l => l.reverse.head?) hbin
    simp [evenX1, evenX2] at hlast
  · rw [binDigits_valMSB (by simp [evenX1]) (bits_lt_two_evenX1 _ _),
        binDigits_valMSB (by simp [evenX3]) (bits_lt_two_evenX3 _ _)] at hbin
    have hlen := congrArg List.length hbin
    rw [evenX1_len, evenX3_len] at hlen
    omega
  · rw [binDigits_valMSB (by simp [evenX2]) (bits_lt_two_evenX2 _ _),
        binDigits_valMSB (by simp [evenX0]) (bits_lt_two_evenX0 _ _)] at hbin
    have hlen := congrArg List.length hbin
    rw [evenX2_len, evenX0_len] at hlen
    omega
  · rw [binDigits_valMSB (by simp [evenX2]) (bits_lt_two_evenX2 _ _),
        binDigits_valMSB (by simp [evenX1]) (bits_lt_two_evenX1 _ _)] at hbin
    have hlast := congrArg (fun l => l.reverse.head?) hbin
    simp [evenX2, evenX1] at hlast
  · rw [binDigits_valMSB (by simp [evenX2]) (bits_lt_two_evenX2 _ _),
        binDigits_valMSB (by simp [evenX2]) (bits_lt_two_evenX2 _ _)] at hbin
    have hm := congrArg (fun l => leadCount 0 l.reverse) hbin
    have hlen := congrArg List.length hbin
    rw [evenX2_trail0, evenX2_trail0] at hm
    rw [evenX2_len, evenX2_len] at hlen
    omega
  · rw [binDigits_valMSB (by simp [evenX2]) (bits_lt_two_evenX2 _ _),
        binDigits_valMSB (by simp [evenX3]) (bits_lt_two_evenX3 _ _)] at hbin
    have hlast := congrArg (fun l => l.reverse.head?) hbin
    simp [evenX2, evenX3] at hlast
  · rw [binDigits_valMSB (by simp [evenX3]) (bits_lt_two_evenX3 _ _),
        binDigits_valMSB (by simp [evenX0]) (bits_lt_two_evenX0 _ _)] at hbin
    have hlast := congrArg (fun l => l.reverse.head?) hbin
    simp [evenX3, evenX0] at hlast
  · rw [binDigits_valMSB (by simp [evenX3]) (bits_lt_two_evenX3 _ _),
        binDigits_valMSB (by simp [evenX1]) (bits_lt_two_evenX1 _ _)] at hbin
    have hlen := congrArg List.length hbin
    rw [evenX3_len, evenX1_len] at hlen
    omega
  · rw [binDigits_valMSB (by simp [evenX3]) (bits_lt_two_evenX3 _ _),
        binDigits_valMSB (by simp [evenX2]) (bits_lt_two_evenX2 _ _)] at hbin
    have hlast := congrArg (fun l => l.reverse.head?) hbin
    simp [evenX3, evenX2] at hlast
  · rw [binDigits_valMSB (by simp [evenX3]) (bits_lt_two_evenX3 _ _),
        binDigits_valMSB (by simp [evenX3]) (bits_lt_two_evenX3 _ _)] at hbin
    have hm := congrArg (fun l => leadCount 1 (l.reverse.drop 2)) hbin
    have hlen := congrArg List.length hbin
    rw [evenX3_trail1, evenX3_trail1] at hm
    rw [evenX3_len, evenX3_len] at hlen
    omega

private lemma evenSeed_injective : Function.Injective (fun a => valMSB (evenSeed a)) := by
  intro a₁ a₂ h
  have hbin := congrArg binDigits h
  rw [binDigits_valMSB (by simp [evenSeed]) (bits_lt_two_evenSeed _),
      binDigits_valMSB (by simp [evenSeed]) (bits_lt_two_evenSeed _)] at hbin
  have hlen := congrArg List.length hbin
  simp [evenSeed] at hlen
  omega

end OMA_oeis_a306516_Proof

open OMA_oeis_a306516_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a306516.main := by
  constructor
  · intro k hk
    obtain ⟨hstruct, hcyc⟩ := hasStructure_and_cycle_lower hk
    exact ⟨hstruct, hcyc, fun m hm hlt t => not_in_smaller_10s00_traj hk hm hlt⟩
  · refine ⟨Set.range (fun a => valMSB (evenSeed a)),
      Set.infinite_range_of_injective evenSeed_injective, ?_, ?_⟩
    · rintro y ⟨a, rfl⟩
      dsimp only
      refine ⟨fun z hz => ?_, fun t => ?_⟩
      · have h2 : radd (radd z) = lower (2 * a + 12) := by rw [hz, radd_evenSeed]
        exact no_two_step_preimage_lower (by omega) h2
      · cases t with
        | zero =>
          simp only [Function.iterate_zero_apply]
          apply not_pal_of_10_11
            (s := [0, 0, 0, 0] ++ List.replicate (a + 2) 0 ++ List.replicate (a + 4) 1 ++
              [0, 0, 0, 0])
          rw [binDigits_valMSB (by simp [evenSeed]) (bits_lt_two_evenSeed a)]
          simp [evenSeed, List.append_assoc]
        | succ t' =>
          rw [Function.iterate_succ_apply, radd_evenSeed]
          exact (hasStructure_and_cycle_lower (k := 2 * a + 12) (by omega)).2.1 t'
    · rintro y₁ ⟨a₁, rfl⟩ y₂ ⟨a₂, rfl⟩ hne t₁ t₂ heq
      dsimp only at hne heq
      have ha_ne : a₁ ≠ a₂ := fun h => hne (by rw [h])
      cases t₁ with
      | zero =>
        simp only [Function.iterate_zero_apply] at heq
        cases t₂ with
        | zero => exact ha_ne (evenSeed_injective heq)
        | succ t₂' =>
          have h2 : radd (radd (radd^[t₂'] (valMSB (evenSeed a₂)))) = lower (2 * a₁ + 12) := by
            rw [← Function.iterate_succ_apply' radd t₂', ← heq, radd_evenSeed]
          exact no_two_step_preimage_lower (by omega) h2
      | succ t₁' =>
        cases t₂ with
        | zero =>
          simp only [Function.iterate_zero_apply] at heq
          have h2 : radd (radd (radd^[t₁'] (valMSB (evenSeed a₁)))) = lower (2 * a₂ + 12) := by
            rw [← Function.iterate_succ_apply' radd t₁', heq, radd_evenSeed]
          exact no_two_step_preimage_lower (by omega) h2
        | succ t₂' =>
          rw [Function.iterate_succ_apply, radd_evenSeed,
              Function.iterate_succ_apply, radd_evenSeed] at heq
          exact ha_ne (even_traj_disjoint heq)
