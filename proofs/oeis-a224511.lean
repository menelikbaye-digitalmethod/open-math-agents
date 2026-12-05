import OMAStatements.S_oeis_a224511
import Mathlib

/-!
# OEIS A224511: the roots of the squares among i^2 XOR (i+1)^2 are exactly the odd numbers, each once

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Stronger fact: F(i) = i^2 XOR (i+1)^2 is a bijection from the nonnegative integers onto the positive
integers congruent to 1 modulo 4. Tools: u XOR v = u + v - 2(u AND v), XOR cancellation, (4u) XOR
(4v+1) = 4(u XOR v) + 1, and u = v mod 2^j implies (u AND t) = (v AND t) mod 2^j. (1) For t >= 0 and
integer x put D_t(x) = t - 2(x^2 AND t), so |D_t(x)| <= t, and 2^j | x - y implies 2^(j+1) | D_t(x)
- D_t(y). Iterating from 0 gives a fixed point (differences become divisible by a power of 2 larger
than 2t), and two fixed points differ by a multiple of arbitrarily large powers of 2 while both lie
in [-t, t], so the fixed point is unique. (2) D_t(x) = x iff x^2 XOR (x^2 + x) = t, so G(x) = x^2
XOR (x^2 + x) is a bijection from the integers onto the nonnegative integers. (3) With i = 2x for x
>= 0 and i = -2x - 1 for x < 0, F(i) = 4 G(x) + 1. (4) An odd square m^2 = 4r(r+1) + 1 is 1 mod 4,
so it is F(i) for exactly one i; and F(i) = 1 mod 4 is odd, so any square value has an odd root.
-/

open OMA.S_oeis_a224511

namespace OMA.A224511Proof

lemma xor_add_and (a b : ℕ) : (a ^^^ b) + 2 * (a &&& b) = a + b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit u a ih =>
    obtain ⟨v, b, rfl⟩ : ∃ v c, b = Nat.bit v c :=
      ⟨b.bodd, b.div2, (Nat.bit_bodd_div2 b).symm⟩
    rw [Nat.xor_bit, Nat.land_bit]
    have h := ih b
    cases u <;> cases v <;> simp [Nat.bit] <;> omega

lemma xor_four (a b : ℕ) : (4 * a) ^^^ (4 * b + 1) = 4 * (a ^^^ b) + 1 := by
  have ha : 4 * a = Nat.bit false (Nat.bit false a) := by simp [Nat.bit]; omega
  have hb : 4 * b + 1 = Nat.bit true (Nat.bit false b) := by simp [Nat.bit]; omega
  rw [ha, hb, Nat.xor_bit, Nat.xor_bit]
  simp [Nat.bit]
  omega

def D (t : ℕ) (x : ℤ) : ℤ := (t : ℤ) - 2 * (↑((x ^ 2).toNat &&& t) : ℤ)

lemma D_bounds (t : ℕ) (x : ℤ) : -(t : ℤ) ≤ D t x ∧ D t x ≤ t := by
  have h : ((x ^ 2).toNat &&& t) ≤ t := Nat.and_le_right
  have hc : (0 : ℤ) ≤ ↑((x ^ 2).toNat &&& t) := Int.natCast_nonneg _
  have hd : (↑((x ^ 2).toNat &&& t) : ℤ) ≤ t := by exact_mod_cast h
  unfold D
  omega

lemma D_contract (t j : ℕ) (x y : ℤ) (h : x ≡ y [ZMOD (2 : ℤ) ^ j]) :
    D t x ≡ D t y [ZMOD (2 : ℤ) ^ (j + 1)] := by
  have hs := h.pow 2
  have hs' : ((x ^ 2).toNat : ℤ) ≡ ((y ^ 2).toNat : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
    simpa only [Int.toNat_of_nonneg (sq_nonneg x), Int.toNat_of_nonneg (sq_nonneg y),
      Nat.cast_pow, Nat.cast_ofNat] using hs
  have hn : (x ^ 2).toNat % 2 ^ j = (y ^ 2).toNat % 2 ^ j :=
    Int.natCast_modEq_iff.mp hs'
  have ha : ((x ^ 2).toNat &&& t) % 2 ^ j = ((y ^ 2).toNat &&& t) % 2 ^ j := by
    rw [Nat.and_mod_two_pow, Nat.and_mod_two_pow, hn]
  have hz : (↑((x ^ 2).toNat &&& t) : ℤ) ≡ ↑((y ^ 2).toNat &&& t)
      [ZMOD ((2 ^ j : ℕ) : ℤ)] := Int.natCast_modEq_iff.mpr ha
  have hm := hz.mul_left' (c := (2 : ℤ))
  have hd := hm.sub_left (t : ℤ)
  simpa only [D, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm] using hd

lemma eq_of_bounded_congr (t : ℕ) (x y : ℤ)
    (hx : -(t : ℤ) ≤ x ∧ x ≤ t) (hy : -(t : ℤ) ≤ y ∧ y ≤ t)
    (h : x ≡ y [ZMOD (2 : ℤ) ^ (2 * t + 1)]) : x = y := by
  have hn : 2 * t < 2 ^ (2 * t + 1) :=
    lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  have hz : 2 * (t : ℤ) < (2 : ℤ) ^ (2 * t + 1) := by exact_mod_cast hn
  have he : y - x = 0 := Int.eq_zero_of_abs_lt_dvd h.dvd (by rw [abs_lt]; omega)
  omega

def iter (t : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => D t (iter t n)

lemma iter_bounds (t n : ℕ) : -(t : ℤ) ≤ iter t n ∧ iter t n ≤ t := by
  cases n with
  | zero => simp [iter]
  | succ n => exact D_bounds t (iter t n)

lemma iter_congr (t n : ℕ) : iter t (n + 1) ≡ iter t n [ZMOD (2 : ℤ) ^ n] := by
  induction n with
  | zero => simp [Int.ModEq]
  | succ n ih => exact D_contract t n (iter t (n + 1)) (iter t n) ih

lemma fixed_unique (t : ℕ) : ∃! x : ℤ, D t x = x := by
  let n := 2 * t + 1
  have he : iter t (n + 1) = iter t n :=
    eq_of_bounded_congr t _ _ (iter_bounds t (n + 1)) (iter_bounds t n) (iter_congr t n)
  have hf : D t (iter t n) = iter t n := he
  refine ⟨iter t n, hf, ?_⟩
  intro y hy
  have hc : ∀ j : ℕ, y ≡ iter t n [ZMOD (2 : ℤ) ^ j] := by
    intro j
    induction j with
    | zero => simp [Int.ModEq]
    | succ j ih =>
      have h := D_contract t j y (iter t n) ih
      simpa only [hy, hf] using h
  have hb : -(t : ℤ) ≤ y ∧ y ≤ t := by simpa only [hy] using D_bounds t y
  exact eq_of_bounded_congr t y (iter t n) hb (iter_bounds t n) (hc n)

lemma quadratic_nonneg (x : ℤ) : 0 ≤ x ^ 2 + x := by
  by_cases h : 0 ≤ x
  · nlinarith [sq_nonneg x]
  · have hx : x ≤ -1 := by omega
    nlinarith

def G (x : ℤ) : ℕ := (x ^ 2).toNat ^^^ (x ^ 2 + x).toNat

lemma G_fixed (t : ℕ) (x : ℤ) : G x = t ↔ D t x = x := by
  have ha : ((x ^ 2).toNat : ℤ) = x ^ 2 := Int.toNat_of_nonneg (sq_nonneg x)
  have hb : ((x ^ 2 + x).toNat : ℤ) = x ^ 2 + x :=
    Int.toNat_of_nonneg (quadratic_nonneg x)
  have hs := xor_add_and (x ^ 2).toNat t
  have hs' : (↑((x ^ 2).toNat ^^^ t) : ℤ) + 2 * ↑((x ^ 2).toNat &&& t) =
      ↑(x ^ 2).toNat + (t : ℤ) := by exact_mod_cast hs
  constructor
  · intro h
    have he : (x ^ 2).toNat ^^^ t = (x ^ 2 + x).toNat := by
      rw [← h]
      exact Nat.xor_xor_cancel_left _ _
    rw [he, ha, hb] at hs'
    unfold D
    linarith
  · intro h
    have he : (x ^ 2).toNat ^^^ t = (x ^ 2 + x).toNat := by
      apply Int.ofNat_inj.mp
      unfold D at h
      rw [ha] at hs'
      linarith
    unfold G
    rw [← he, Nat.xor_xor_cancel_left]

lemma G_unique (t : ℕ) : ∃! x : ℤ, G x = t := by
  obtain ⟨x, hx, hu⟩ := fixed_unique t
  exact ⟨x, (G_fixed t x).mpr hx, fun y hy => hu y ((G_fixed t y).mp hy)⟩

def encode : ℤ → ℕ
  | Int.ofNat h => 2 * h
  | Int.negSucc h => 2 * h + 1

lemma encode_injective : Function.Injective encode := by
  intro x y h
  cases x <;> cases y <;> simp_all [encode] <;> omega

lemma encode_surjective : Function.Surjective encode := by
  intro i
  have hd := Nat.mod_add_div i 2
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · refine ⟨(i / 2 : ℕ), ?_⟩
    change 2 * (i / 2) = i
    omega
  · refine ⟨Int.negSucc (i / 2), ?_⟩
    change 2 * (i / 2) + 1 = i
    omega

lemma F_encode (x : ℤ) :
    (encode x) ^ 2 ^^^ (encode x + 1) ^ 2 = 4 * G x + 1 := by
  cases x with
  | ofNat h =>
    change (2 * h) ^ 2 ^^^ (2 * h + 1) ^ 2 = 4 * G (h : ℤ) + 1
    have hg : G (h : ℤ) = h ^ 2 ^^^ (h ^ 2 + h) := by
      simp only [G, ← Nat.cast_pow, ← Nat.cast_add, Int.toNat_natCast]
    rw [hg]
    rw [show (2 * h) ^ 2 = 4 * h ^ 2 by ring,
      show (2 * h + 1) ^ 2 = 4 * (h ^ 2 + h) + 1 by ring]
    exact xor_four _ _
  | negSucc h =>
    have ha : (Int.negSucc h) ^ 2 = (((h + 1) ^ 2 : ℕ) : ℤ) := by
      simp only [Int.negSucc_eq, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      ring
    have hb : (Int.negSucc h) ^ 2 + Int.negSucc h = ((h ^ 2 + h : ℕ) : ℤ) := by
      simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_pow]
      ring
    have hg : G (Int.negSucc h) = (h + 1) ^ 2 ^^^ (h ^ 2 + h) := by
      unfold G
      rw [hb, ha]
      simp only [Int.toNat_natCast]
    rw [hg]
    change (2 * h + 1) ^ 2 ^^^ (2 * h + 1 + 1) ^ 2 = _
    rw [show (2 * h + 1) ^ 2 = 4 * (h ^ 2 + h) + 1 by ring,
      show (2 * h + 1 + 1) ^ 2 = 4 * (h + 1) ^ 2 by ring, Nat.xor_comm]
    exact xor_four _ _

lemma F_unique (t : ℕ) : ∃! i : ℕ, i ^ 2 ^^^ (i + 1) ^ 2 = 4 * t + 1 := by
  obtain ⟨x, hx, hu⟩ := G_unique t
  refine ⟨encode x, ?_, ?_⟩
  · change (encode x) ^ 2 ^^^ (encode x + 1) ^ 2 = 4 * t + 1
    rw [F_encode, hx]
  · intro i hi
    obtain ⟨y, rfl⟩ := encode_surjective i
    rw [F_encode] at hi
    have hy : G y = t := by omega
    rw [hu y hy]

lemma square_root_odd (i r : ℕ) (h : i ^ 2 ^^^ (i + 1) ^ 2 = r ^ 2) : Odd r := by
  obtain ⟨x, rfl⟩ := encode_surjective i
  rw [F_encode] at h
  apply Nat.odd_iff.mpr
  have hr := Nat.mod_two_eq_zero_or_one r
  have hm := congrArg (fun n : ℕ => n % 2) h
  rcases hr with hr | hr
  · simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hr] at hm
  · exact hr

end OMA.A224511Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a224511.main := by
  constructor
  · exact OMA.A224511Proof.square_root_odd
  · intro m hm
    obtain ⟨k, rfl⟩ := hm
    have hsq : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [hsq]
    exact OMA.A224511Proof.F_unique (k ^ 2 + k)
