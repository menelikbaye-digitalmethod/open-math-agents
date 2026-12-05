import OMAStatements.S_oeis_a309027

-- Reduction oeis-a309027.R1 of A309027: Prime powers of the form 12*c^2 + 4*c + 3, where c is an arbitrary integer.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write `v = 12 c ^ 2 + 4 c + 3 = p ^ k` with `p` prime and `k ≥ 1`. Note `v ≡ 3 (mod 8)` and
`3 v = (6 c + 1) ^ 2 + 8`.

* `k = 1`: `v = p` is prime.
* `k` even: `v` is a square, but squares are `0, 1 (mod 4)` and `v ≡ 3 (mod 4)`. Impossible.
* `p = 3`, `k` odd `≥ 3`: `3 ^ (k + 1) - (6 c + 1) ^ 2 = 8` is a difference of two squares with
  the larger one at least `81`. Impossible.
* `k` odd `≥ 3`, `p ≠ 3`: then `p` is odd, `p ^ k ≡ p (mod 8)`, so `p ≡ 3 (mod 8)`.
  * `k = 3`: cubes modulo `7`, `9`, `13` leave only `c ≡ 4, 5 (mod 7)`, `c ≡ 1, 5 (mod 9)`,
    `c ≡ 7, 10 (mod 13)` (8 classes out of 819). This is H1.
  * `k ≥ 5` odd: this is H2.
-/

namespace OMA.R_oeis_a309027_R1

/-- The cube case, in the residue classes left by cubes modulo `7`, `9`, `13`. -/
def H1 : Prop := ∀ (c : ℤ) (p : ℕ), p.Prime → p % 8 = 3 → (c % 7 = 4 ∨ c % 7 = 5) →
    (c % 9 = 1 ∨ c % 9 = 5) → (c % 13 = 7 ∨ c % 13 = 10) → (p : ℤ) ^ 3 ≠ 12 * c ^ 2 + 4 * c + 3

/-- Odd exponents at least `5`, with a prime `p ≡ 3 (mod 8)` other than `3`. -/
def H2 : Prop := ∀ (c : ℤ) (p k : ℕ), p.Prime → p ≠ 3 → p % 8 = 3 → Odd k → 5 ≤ k →
    (p : ℤ) ^ k ≠ 12 * c ^ 2 + 4 * c + 3

/-- `12 c ^ 2 + 4 c + 3` is never a square (it is `3 (mod 4)`). -/
lemma not_sq (x c : ℤ) (h : x ^ 2 = 12 * c ^ 2 + 4 * c + 3) : False := by
  have h4 := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at h4
  generalize (x : ZMod 4) = a at h4
  generalize (c : ZMod 4) = b at h4
  revert a b
  decide

/-- The case `p = 3`, `k ≥ 2`. -/
lemma not_three_pow (c : ℤ) (k : ℕ) (hk : Odd k) (hk3 : 3 ≤ k)
    (h : (3 : ℤ) ^ k = 12 * c ^ 2 + 4 * c + 3) : False := by
  obtain ⟨m, rfl⟩ := hk
  set y : ℤ := 3 ^ (m + 1) with hy
  have hy9 : 9 ≤ y := by
    have : (3 : ℤ) ^ 2 ≤ 3 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa [hy] using this
  have hsq : y ^ 2 - (6 * c + 1) ^ 2 = 8 := by
    have : y ^ 2 = 3 * 3 ^ (2 * m + 1) := by
      rw [hy, ← pow_mul, ← pow_succ']
      ring_nf
    rw [this, h]
    ring
  set x := 6 * c + 1
  rcases le_or_gt y |x| with hxy | hxy
  · have : y ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (by omega) hxy 2
    omega
  · have h1 : |x| ≤ y - 1 := by omega
    have h2 : |x| ^ 2 ≤ (y - 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h1 2
    rw [sq_abs] at h2
    nlinarith

lemma zmod8_val (c : ℤ) : ((12 * c ^ 2 + 4 * c + 3 : ℤ) : ZMod 8) = 3 := by
  push_cast
  generalize (c : ZMod 8) = b
  revert b
  decide

/-- In `ZMod 8`, an odd power equal to `3` has base `3`. -/
lemma zmod8_pow (a : ZMod 8) (m : ℕ) (h : a ^ (2 * m + 1) = 3) : a = 3 := by
  have key : ∀ a : ZMod 8, a ^ 2 = 1 ∨ a ^ 3 = 0 := by decide
  rcases key a with h2 | h3
  · rwa [pow_succ, pow_mul, h2, one_pow, one_mul] at h
  · rcases m with _ | m
    · simpa using h
    · rw [show 2 * (m + 1) + 1 = 3 + 2 * m by ring, pow_add, h3, zero_mul] at h
      exact absurd h (by decide)

/-- A power `p ^ k` with odd exponent equal to `12 c ^ 2 + 4 c + 3` has `p ≡ 3 (mod 8)`. -/
lemma mod_eight (c : ℤ) (p k : ℕ) (hk : Odd k)
    (h : (p : ℤ) ^ k = 12 * c ^ 2 + 4 * c + 3) : p % 8 = 3 := by
  have h8 := congrArg (Int.cast : ℤ → ZMod 8) h
  rw [zmod8_val] at h8
  push_cast at h8
  obtain ⟨m, rfl⟩ := hk
  have h3 := zmod8_pow _ m h8
  rw [← ZMod.natCast_mod p 8] at h3
  have key : ∀ r : ℕ, r < 8 → (r : ZMod 8) = 3 → r = 3 := by decide
  exact key _ (Nat.mod_lt _ (by norm_num)) h3

lemma cube_mod7 (c : ℤ) (a : ℤ) (h : a ^ 3 = 12 * c ^ 2 + 4 * c + 3) :
    c % 7 = 4 ∨ c % 7 = 5 := by
  have h7 := congrArg (Int.cast : ℤ → ZMod 7) h
  push_cast at h7
  have key : ∀ a b : ZMod 7, a ^ 3 = 12 * b ^ 2 + 4 * b + 3 → b = 4 ∨ b = 5 := by decide
  rcases key _ _ h7 with h' | h'
  · left
    have := (ZMod.intCast_eq_intCast_iff' c 4 7).1 (by simpa using h')
    simpa using this
  · right
    have := (ZMod.intCast_eq_intCast_iff' c 5 7).1 (by simpa using h')
    simpa using this

lemma cube_mod13 (c : ℤ) (a : ℤ) (h : a ^ 3 = 12 * c ^ 2 + 4 * c + 3) :
    c % 13 = 7 ∨ c % 13 = 10 := by
  have h13 := congrArg (Int.cast : ℤ → ZMod 13) h
  push_cast at h13
  have key : ∀ a b : ZMod 13, a ^ 3 = 12 * b ^ 2 + 4 * b + 3 → b = 7 ∨ b = 10 := by decide
  rcases key _ _ h13 with h' | h'
  · left
    have := (ZMod.intCast_eq_intCast_iff' c 7 13).1 (by simpa using h')
    simpa using this
  · right
    have := (ZMod.intCast_eq_intCast_iff' c 10 13).1 (by simpa using h')
    simpa using this

lemma cube_mod9 (c : ℤ) (p : ℕ) (hp3 : p % 3 ≠ 0) (h : (p : ℤ) ^ 3 = 12 * c ^ 2 + 4 * c + 3) :
    c % 9 = 1 ∨ c % 9 = 5 := by
  have h9 := congrArg (Int.cast : ℤ → ZMod 9) h
  push_cast at h9
  rw [← ZMod.natCast_mod p 9] at h9
  have hr : p % 9 < 9 := Nat.mod_lt _ (by norm_num)
  have hr3 : p % 9 % 3 ≠ 0 := by omega
  generalize p % 9 = r at h9 hr hr3
  have key : ∀ r : ℕ, r < 9 → r % 3 ≠ 0 → ∀ b : ZMod 9,
      ((r : ZMod 9)) ^ 3 = 12 * b ^ 2 + 4 * b + 3 → b = 1 ∨ b = 5 := by decide
  rcases key r hr hr3 _ h9 with h' | h'
  · left
    have := (ZMod.intCast_eq_intCast_iff' c 1 9).1 (by simpa using h')
    simpa using this
  · right
    have := (ZMod.intCast_eq_intCast_iff' c 5 9).1 (by simpa using h')
    simpa using this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309027.main := by
  intro h1 h2 c v hv hpp
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
  have hv' : (p : ℤ) ^ k = 12 * c ^ 2 + 4 * c + 3 := by exact_mod_cast hv
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
  · exfalso
    apply not_sq ((p : ℤ) ^ m) c
    rw [← pow_mul, mul_two, ← hm, hv']
  · by_cases hk1 : k = 1
    · subst hk1
      simpa using hp
    exfalso
    have hk3 : 3 ≤ k := by
      obtain ⟨m, rfl⟩ := hodd
      omega
    by_cases hp3 : p = 3
    · subst hp3
      exact not_three_pow c k hodd hk3 (by exact_mod_cast hv')
    have h8 := mod_eight c p k hodd hv'
    by_cases hk3' : k = 3
    · subst hk3'
      have hp3' : p % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 this).symm
      exact h1 c p hp h8 (cube_mod7 c p hv') (cube_mod9 c p hp3' hv') (cube_mod13 c p hv') hv'
    · have hk5 : 5 ≤ k := by
        obtain ⟨m, rfl⟩ := hodd
        omega
      exact h2 c p k hp hp3 h8 hodd hk5 hv'

end OMA.R_oeis_a309027_R1
