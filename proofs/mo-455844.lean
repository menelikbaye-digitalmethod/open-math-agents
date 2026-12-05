import OMAStatements.S_mo_455844

/-! Source: https://mathoverflow.net/questions/455844.
The earlier formal proof is credited to @Solfanbtc (PR #34829). -/

open Nat OMA.S_mo_455844

namespace OMA.BlueCode

@[simp] lemma Q8 : blue 0 = 0 := rfl

lemma Q2 (b : Bool) (n : ℕ) :
    blue (bit b n) = blue n ^^^ bit b (blue n) := by
  unfold blue
  rw [binaryRec_eq b n (Or.inl rfl)]
  simp only [bit_val, Nat.add_comm]

lemma Q6 (a b c d : ℕ) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  ac_rfl

lemma Q4 (m n : ℕ) : blue (m ^^^ n) = blue m ^^^ blue n := by
  induction m using Nat.binaryRec generalizing n with
  | zero => simp
  | bit mb m ih =>
    cases n using Nat.bitCasesOn with
    | bit nb n =>
      simp only [Nat.xor_bit, Q2, ih]
      rw [Q6, Nat.xor_bit]

lemma Q5 (n : ℕ) : blue (blue n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    rw [Q2, Q4, Q2, ih, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma Q3 (k n : ℕ) (hn : n < 2 ^ k) : blue n < 2 ^ k := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    simp [hn0]
  | succ k ih =>
    cases n using Nat.bitCasesOn with
    | bit b n =>
      have hsmall : n < 2 ^ k := by
        rw [pow_succ, Nat.bit_val] at hn
        omega
      have hs := ih n hsmall
      rw [Q2]
      apply Nat.xor_lt_two_pow
      · rw [pow_succ]; omega
      · rw [pow_succ, Nat.bit_val]
        cases b <;> simp <;> omega

lemma Q1 (k n : ℕ) : blue n < 2 ^ k ↔ n < 2 ^ k := by
  constructor
  · intro h
    simpa [Q5] using Q3 k (blue n) h
  · exact Q3 k n

lemma Q7 (k : ℕ) : blue (2 ^ k) = bit true (blue (2 ^ k - 1)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have heq : 2 ^ (k + 1) = bit false (2 ^ k) := by
      simp [pow_succ, Nat.bit_val, Nat.mul_comm]
    have hm : 2 ^ (k + 1) - 1 = bit true (2 ^ k - 1) := by
      rw [pow_succ, Nat.bit_val]
      have hp : 0 < 2 ^ k := Nat.two_pow_pos k
      simp
      omega
    conv_lhs => rw [heq, Q2]
    rw [hm, Q2, ih, Nat.xor_bit]
    rfl


lemma Q0 (k x : ℕ) (hlo : 2 ^ k ≤ x) (hhi : x < 2 ^ (k + 1)) :
    2 ^ k ^^^ x = x - 2 ^ k := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have q : x / 2 ^ k = 1 := Nat.div_eq_of_lt_le (by simpa using hlo)
    (by simpa [pow_succ, Nat.mul_comm] using hhi)
  have zq : (2 ^ k ^^^ x) / 2 ^ k = 0 := by
    rw [Nat.xor_div_two_pow, q, Nat.div_self hp, Nat.xor_self]
  have zr : (2 ^ k ^^^ x) % 2 ^ k = x % 2 ^ k := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.zero_xor]
  have hz := Nat.mod_add_div (2 ^ k ^^^ x) (2 ^ k)
  have hx := Nat.mod_add_div x (2 ^ k)
  rw [zq, zr, Nat.mul_zero, Nat.add_zero] at hz
  rw [q, Nat.mul_one] at hx
  omega

lemma gXor (n a : ℕ) :
    bit true a ^^^ n = 2 * (a ^^^ (n / 2)) + 1 - n % 2 := by
  cases n using Nat.bitCasesOn with
  | bit b n =>
    rw [Nat.xor_bit, Nat.bit_div_two, Nat.bit_val, Nat.mod_two_of_bodd, Nat.bodd_bit]
    cases b <;> simp

lemma blueMain (n : ℕ) (hn : 1 < n) :
    blue n = blue (g n - leadingPower n) + leadingPower n ∧
      blue n = g (blue (n - leadingPower n) + leadingPower n) := by
  let f := leadingPower n
  have nLo : f ≤ n := Nat.log2_self_le (by omega)
  have nHi : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have blueLo : f ≤ blue n := by
    by_contra! h
    exact (Nat.not_lt_of_ge nLo) ((Q1 n.log2 n).mp h)
  have blueHi : blue n < 2 ^ (n.log2 + 1) :=
    (Q1 (n.log2 + 1) n).mpr nHi
  have toggleBlue : f ^^^ blue n = blue n - f :=
    Q0 n.log2 (blue n) blueLo blueHi
  have toggleN : f ^^^ n = n - f := Q0 n.log2 n nLo nHi
  have gFormula (x : ℕ) (hx : leadingPower x = f) : g x = f + (blue f ^^^ x) := by
    simp only [g, hx]
    rw [show blue f = bit true (blue (f - 1)) from Q7 n.log2, gXor]
    exact Nat.add_comm _ _
  change blue n = blue (g n - f) + f ∧ blue n = g (blue (n - f) + f)
  constructor
  · rw [gFormula n rfl, Nat.add_sub_cancel_left, Q4, Q5, toggleBlue]
    omega
  · let y := blue (n - f) + f
    have hsmall : n - f < 2 ^ n.log2 := by
      rw [pow_succ] at nHi
      change n < f * 2 at nHi
      change n - f < f
      omega
    have hblueSmall : blue (n - f) < f := (Q1 n.log2 (n - f)).mpr hsmall
    have yLo : f ≤ y := by dsimp [y]; omega
    have yHi : y < 2 ^ (n.log2 + 1) := by
      rw [pow_succ]
      change y < f * 2
      dsimp [y]
      omega
    have yLog : y.log2 = n.log2 :=
      (Nat.log2_eq_iff (by have h := Nat.two_pow_pos n.log2; change 0 < f at h; omega)).mpr
        ⟨yLo, yHi⟩
    have yF : leadingPower y = f := by simp [leadingPower, yLog, f]
    have hy : f ^^^ y = blue (n - f) := by
      have h : f ^^^ y = y - f := Q0 n.log2 y yLo yHi
      exact h.trans (Nat.add_sub_cancel _ _)
    have he : f ^^^ (blue f ^^^ y) = blue n := by
      calc
        _ = blue f ^^^ (f ^^^ y) := by ac_rfl
        _ = _ := by rw [hy, ← Q4, ← toggleN, Nat.xor_xor_cancel_left]
    have hb : blue f ^^^ y = f ^^^ blue n := by
      rw [← he, Nat.xor_xor_cancel_left]
    change blue n = g y
    rw [gFormula y yF, hb, toggleBlue]
    omega

end OMA.BlueCode

theorem OMA.solution : type_of% @OMA.S_mo_455844.main := by
  intro n hn
  exact OMA.BlueCode.blueMain n hn
