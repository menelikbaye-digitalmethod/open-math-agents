import OMAStatements.S_oeis_a391251

-- Credit: @samyycX

/-!
At 2 the Stern polynomial evaluates to its index, so the only possible
witness for the square of B k is the index k². We verify the whole Mersenne
family and 27 directly. The remaining sufficient classifications concern
polynomial squares on one side and palindromic powers on the other. A
palindromic proper odd power of 2^n-1 must have exponent greater than
2^(n-1), as its first and last n binary digits must all be ones.
The Mersenne identity is Theorem 4.1 of Dilcher and Tomkins,
Square Classes and Divisibility Properties of Stern Polynomials (2018).
-/

namespace OMA.R_oeis_a391251_R1

open OMA.S_oeis_a391251 Polynomial

/-- Classify odd indices giving equality of the two specified polynomials. -/
def H1 : Prop := ∀ k : ℕ, Odd k → B (k ^ 2) = B k ^ 2 →
  k = 27 ∨ ∃ d : ℕ, k = 2 ^ (d + 1) - 1

/-- Classify palindromic odd powers in the range above the leading-digit obstruction. -/
def H2 : Prop := ∀ n e : ℕ, 2 ≤ n → 2 ≤ e →
  2 ^ n < 2 * (2 * e - 1) →
  IsBinPal ((2 ^ n - 1) ^ (2 * e - 1)) →
  (2 ^ n - 1) ^ (2 * e - 1) = 27 ∨
    ∃ d : ℕ, (2 ^ n - 1) ^ (2 * e - 1) = 2 ^ (d + 1) - 1

section

private theorem bEven (n : ℕ) : B (2 * n) = X * B n := by
  cases n with
  | zero => simp [B]
  | succ n =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, B]
    simp only [show (2 * n + 2) % 2 = 0 by omega, if_true,
      show (2 * n + 2) / 2 = n + 1 by omega]

private theorem bOdd (n : ℕ) : B (2 * n + 1) = B n + B (n + 1) := by
  cases n with
  | zero => simp [B]
  | succ n =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, B]
    simp only [show ¬ ((2 * n + 1 + 2) % 2 = 0) by omega, if_false,
      show (2 * n + 1 + 2) / 2 = n + 1 by omega]

private theorem evalTwo (k : ℕ) : (B k).eval 2 = (k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | j
    · simp [B]
    · simp [B]
    · let a := (j + 2) / 2
      have hlt : a < j + 2 := by dsimp [a]; omega
      by_cases h : (j + 2) % 2 = 0
      · have he : j + 2 = 2 * a := by dsimp [a]; omega
        rw [he, bEven, eval_mul, eval_X, ih a hlt]
        push_cast
        ring
      · have ho : j + 2 = 2 * a + 1 := by dsimp [a]; omega
        have hb : a + 1 < j + 2 := by dsimp [a]; omega
        rw [ho, bOdd, eval_add, ih a hlt, ih (a + 1) hb]
        push_cast
        ring

private theorem scaled (d m : ℕ) : B (2 ^ d * m) = X ^ d * B m := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ', mul_assoc, bEven, ih, pow_succ', mul_assoc]

private theorem nextMersenne (d : ℕ) :
    B (2 ^ (d + 1) - 1) = B (2 ^ d - 1) + X ^ d := by
  have hp : 0 < 2 ^ d := by positivity
  rw [pow_succ', show 2 * 2 ^ d - 1 = 2 * (2 ^ d - 1) + 1 by omega,
    bOdd, Nat.sub_add_cancel hp]
  have := scaled d 1
  simpa [show B 1 = 1 by rw [B]] using congrArg (B (2 ^ d - 1) + ·) this

private theorem mersenneStep (d : ℕ) :
    B (2 ^ (d + 1) - 1) = X * B (2 ^ d - 1) + 1 := by
  induction d with
  | zero => norm_num [B]
  | succ d ih =>
    calc
      _ = B (2 ^ (d+1) - 1) + X^(d+1) := nextMersenne (d+1)
      _ = (X * B (2^d-1) + 1) + X^d * X := by rw [ih, pow_succ X d]
      _ = X * (B (2^d-1) + X^d) + 1 := by ring
      _ = _ := by rw [nextMersenne d]

private theorem scaledSucc (d m : ℕ) :
    B (2 ^ d * m + 1) = B (2 ^ d - 1) * B m + B (m + 1) := by
  induction d with
  | zero => simp [B]
  | succ d ih =>
    rw [pow_succ', mul_assoc, bOdd, scaled, ih, ← pow_succ', nextMersenne]
    ring

private theorem mersenneSquare (d : ℕ) :
    B ((2 ^ (d + 1) - 1) ^ 2) = B (2 ^ (d + 1) - 1) ^ 2 := by
  let p := 2 ^ d
  have hp : 0 < p := by dsimp [p]; positivity
  have hpow : 2 ^ (d+1) = 2*p := pow_succ' 2 d
  have hsub : 2*p-1 = 2*(p-1)+1 := by omega
  have heq : (2 ^ (d+1)-1)^2 = 2 ^ (d+1) * (2*(p-1)) + 1 := by
    rw [hpow, hsub, show 2*p = 2*(p-1)+2 by omega]
    ring
  rw [heq, scaledSucc, bEven, ← hsub, ← hpow]
  have h := mersenneStep d
  change B (2 ^ (d+1)-1) = X * B (p-1) + 1 at h
  rw [h]
  ring

private theorem digitsMersenne (n : ℕ) :
    Nat.digits 2 (2 ^ n - 1) = List.replicate n 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < 2^n := by positivity
    rw [pow_succ', show 2*2^n-1 = 1+2*(2^n-1) by omega,
      Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide)),
      ih, List.replicate_succ]

private theorem powerLoss (a j : ℕ) :
    (a+1)^(j+1) ≤ a^(j+1) + (j+1)*(a+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      (a+1)^(j+1+1) = (a+1)^(j+1)*(a+1) := pow_succ _ _
      _ ≤ (a^(j+1)+(j+1)*(a+1)^j)*(a+1) := Nat.mul_le_mul_right _ ih
      _ = a^(j+1+1) + (j+1)*(a+1)^(j+1) + a^(j+1) := by ring
      _ ≤ a^(j+1+1) + (j+1)*(a+1)^(j+1) + (a+1)^(j+1) := by
        gcongr
        omega
      _ = _ := by ring

private theorem oddResidue (v t : ℕ) :
    ∃ q : ℕ, (v+1)^(2*t+1) = v+1 + (v+2)*q := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q*(v+1)^2 + v*(v+1), ?_⟩
    rw [show 2*(t+1)+1 = (2*t+1)+2 by omega, pow_add, hq]
    ring

/-- An odd Mersenne power ending in n ones cannot also begin in n ones
when the exponent is at least two and at most half of 2^n. -/
private theorem palindromeBound (n j : ℕ) (hn : 2 ≤ n) (hj : 0 < j)
    (ho : Odd (j+1)) (hp : IsBinPal ((2^n-1)^(j+1))) :
    2^n < 2*(j+1) := by
  by_contra! hsmall
  let a := 2^n-1
  have hb : 2 ≤ 2^n := le_trans (by decide : 2 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) hn)
  have ha : a+1 = 2^n := by dsimp [a]; omega
  have ha' : 0 < a := by dsimp [a]; omega
  have hbase : a < 2^n := by omega
  obtain ⟨t, ht⟩ := ho
  obtain ⟨q, hq⟩ := oddResidue (a-1) t
  rw [show a-1+1 = a by omega, show a-1+2 = 2^n by omega,
    show 2*t+1 = j+1 by omega] at hq
  have dlen : (Nat.digits 2 a).length = n := by simp only [a, digitsMersenne, List.length_replicate]
  have digitSplit : (Nat.digits 2 a) ++ Nat.digits 2 q = Nat.digits 2 (a^(j+1)) := by
    rw [Nat.digits_append_digits (by decide), dlen, ← hq]
  have hlow : 2^(n*(j+1)) ≤ 2*a^(j+1) := by
    have h₁ := powerLoss a j
    rw [ha] at h₁
    have h₂ := Nat.mul_le_mul_right ((2^n)^j) hsmall
    rw [pow_succ] at h₁
    rw [pow_mul, pow_succ]
    nlinarith only [h₁,h₂]
  have fullLength : n*(j+1) ≤ (Nat.digits 2 (a^(j+1))).length := by
    by_contra! hlen
    have h₁ := Nat.lt_base_pow_length_digits (m := a^(j+1)) (by decide : 1 < 2)
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hlen)
    rw [pow_succ] at h₂
    omega
  rw [← digitSplit, List.length_append, dlen, Nat.mul_add, Nat.mul_one] at fullLength
  have tailLength : n*j ≤ (Nat.digits 2 q).length := by omega
  change Nat.digits 2 (a^(j+1)) = (Nat.digits 2 (a^(j+1))).reverse at hp
  rw [← digitSplit, List.reverse_append] at hp
  have hd : (Nat.digits 2 a).reverse = Nat.digits 2 a := by
    simp only [a, digitsMersenne, List.reverse_replicate]
  rw [hd, digitSplit] at hp
  have highBlock := congrArg (Nat.ofDigits 2) hp
  rw [Nat.ofDigits_digits, Nat.ofDigits_append, List.length_reverse,
    Nat.ofDigits_digits] at highBlock
  have floor : (2^n)^j * a ≤ a^(j+1) := by
    rw [← pow_mul]
    have bound := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0 < 2) tailLength)
    omega
  have strict := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hbase (by omega : j ≠ 0)) ha'
  rw [pow_succ] at floor
  omega

end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391251.main := by
  intro squares powers
  have mOdd (d : ℕ) : Odd (2^(d+1)-1) := by
    refine ⟨2^d-1, ?_⟩
    have hp : 0 < 2^d := by positivity
    rw [pow_succ']
    omega
  have mPal (d : ℕ) : IsBinPal (2^(d+1)-1) := by
    unfold IsBinPal
    rw [digitsMersenne, List.reverse_replicate]
  have s27 : B (27^2) = B 27 ^ 2 := by
    change B 729 = B 27 ^ 2
    simp only [show B 729 = B 364 + B 365 from bOdd 364,
      show B 365 = B 182 + B 183 from bOdd 182,
      show B 364 = X * B 182 from bEven 182,
      show B 183 = B 91 + B 92 from bOdd 91,
      show B 182 = X * B 91 from bEven 91,
      show B 92 = X * B 46 from bEven 46,
      show B 91 = B 45 + B 46 from bOdd 45,
      show B 46 = X * B 23 from bEven 23,
      show B 45 = B 22 + B 23 from bOdd 22,
      show B 27 = B 13 + B 14 from bOdd 13,
      show B 23 = B 11 + B 12 from bOdd 11,
      show B 22 = X * B 11 from bEven 11,
      show B 14 = X * B 7 from bEven 7,
      show B 13 = B 6 + B 7 from bOdd 6,
      show B 12 = X * B 6 from bEven 6,
      show B 11 = B 5 + B 6 from bOdd 5,
      show B 7 = B 3 + B 4 from bOdd 3,
      show B 6 = X * B 3 from bEven 3,
      show B 5 = B 2 + B 3 from bOdd 2,
      show B 4 = X * B 2 from bEven 2,
      show B 3 = B 1 + B 2 from bOdd 1,
      show B 2 = X * B 1 from bEven 1,
      show B 1 = 1 by rw [B]]
    ring
  have p27 : IsBinPal 27 := by unfold IsBinPal; decide
  ext k
  change (InSeq k ∧ Odd k) ↔ IsBinPal k ∧ ∃ n e : ℕ, 1 ≤ n ∧ 1 ≤ e ∧
    k = (2 ^ n - 1) ^ (2 * e - 1)
  constructor
  · rintro ⟨⟨_, m, hm⟩, ho⟩
    have hv := congrArg (Polynomial.eval (2 : ℤ)) hm
    rw [evalTwo, eval_pow, evalTwo] at hv
    have idx : m = k ^ 2 := by exact_mod_cast hv
    subst m
    rcases squares k ho hm with rfl | ⟨d, rfl⟩
    · exact ⟨p27, 2, 2, by decide, by decide, by decide⟩
    · exact ⟨mPal d, d+1, 1, by omega, by decide, by simp⟩
  · rintro ⟨hp, n, e, hn, he, rfl⟩
    have known : (2^n-1)^(2*e-1) = 27 ∨ ∃ d : ℕ,
        (2^n-1)^(2*e-1) = 2^(d+1)-1 := by
      by_cases h : n = 1
      · subst n; exact Or.inr ⟨0, by norm_num⟩
      by_cases j : e = 1
      · subst e; exact Or.inr ⟨n-1, by simp [Nat.sub_add_cancel hn]⟩
      have heq : 2*e-1 = (2*e-2)+1 := by omega
      have hb := palindromeBound n (2*e-2) (by omega) (by omega)
        (show Odd (2*e-2+1) from ⟨e-1, by omega⟩) (heq ▸ hp)
      exact powers n e (by omega) (by omega) (by omega) hp
    rcases known with hs | ⟨d, hs⟩
    · rw [hs]; exact ⟨⟨by decide, 27^2, s27⟩, by decide⟩
    · rw [hs]
      have hp' : 0 < 2^d := by positivity
      exact ⟨⟨by rw [pow_succ']; omega, _, mersenneSquare d⟩, mOdd d⟩

end OMA.R_oeis_a391251_R1
