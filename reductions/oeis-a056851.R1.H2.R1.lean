import OMAReductions.R_oeis_a056851_R1

/-!
Reduction oeis-a056851.R1.H2.R1 of step oeis-a056851.H2 (odd n: n^3 - n is never k! for k >= 8).

Credit: @loopstudioapp

For k >= 8, k! is divisible by 8! = 2^7 * 3^2 * 5 * 7, so n^3 - n = (n - 1) n (n + 1) must vanish
modulo 9, 5, 7 and 128. A finite computation in ZMod m gives n = 0, 1, 8 (mod 9), n = 0, 1, 4
(mod 5) and n = 0, 1, 6 (mod 7). Since n is odd, 2^7 | (n - 1) n (n + 1) forces n = 1, 63, 65 or 127 (mod 128). This leaves
108 of the 40320 classes mod 40320, split by n mod 9 into H1 to H3.
-/

namespace OMA.R_oeis_a056851_R1_H2_R1

/-- The surviving odd classes with `n ≡ 0 (mod 9)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 8 ≤ k → Odd n → (n % 128 = 1 ∨ n % 128 = 63 ∨ n % 128 = 65 ∨ n % 128 = 127) → n % 9 = 0 →
    (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →
    n ^ 3 - n ≠ k.factorial

/-- The surviving odd classes with `n ≡ 1 (mod 9)`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 8 ≤ k → Odd n → (n % 128 = 1 ∨ n % 128 = 63 ∨ n % 128 = 65 ∨ n % 128 = 127) → n % 9 = 1 →
    (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →
    n ^ 3 - n ≠ k.factorial

/-- The surviving odd classes with `n ≡ 8 (mod 9)`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 8 ≤ k → Odd n → (n % 128 = 1 ∨ n % 128 = 63 ∨ n % 128 = 65 ∨ n % 128 = 127) → n % 9 = 8 →
    (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →
    n ^ 3 - n ≠ k.factorial

lemma cast_zero (m n k : ℕ) (hm : m ∣ Nat.factorial 8) (hk : 8 ≤ k)
    (h : n ^ 3 - n = k.factorial) : (n : ZMod m) ^ 3 - (n : ZMod m) = 0 := by
  have hle : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  obtain ⟨c, hc⟩ := hm.trans (Nat.factorial_dvd_factorial hk)
  have e : ((n ^ 3 - n : ℕ) : ZMod m) = 0 := by
    rw [h, hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [Nat.cast_sub hle, Nat.cast_pow] at e
  exact e

lemma c9 (n k : ℕ) (hk : 8 ≤ k) (h : n ^ 3 - n = k.factorial) :
    n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 8 := by
  have e := cast_zero 9 n k (by decide) hk h
  have key : ∀ a : ZMod 9, a ^ 3 - a = 0 → a.val = 0 ∨ a.val = 1 ∨ a.val = 8 := by decide
  simpa only [ZMod.val_natCast] using key _ e

lemma c5 (n k : ℕ) (hk : 8 ≤ k) (h : n ^ 3 - n = k.factorial) :
    n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4 := by
  have e := cast_zero 5 n k (by decide) hk h
  have key : ∀ a : ZMod 5, a ^ 3 - a = 0 → a.val = 0 ∨ a.val = 1 ∨ a.val = 4 := by decide
  simpa only [ZMod.val_natCast] using key _ e

lemma c7 (n k : ℕ) (hk : 8 ≤ k) (h : n ^ 3 - n = k.factorial) :
    n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6 := by
  have e := cast_zero 7 n k (by decide) hk h
  have key : ∀ a : ZMod 7, a ^ 3 - a = 0 → a.val = 0 ∨ a.val = 1 ∨ a.val = 6 := by decide
  simpa only [ZMod.val_natCast] using key _ e

lemma c128 (n k : ℕ) (hk : 8 ≤ k) (hp : Odd n) (h : n ^ 3 - n = k.factorial) :
    n % 128 = 1 ∨ n % 128 = 63 ∨ n % 128 = 65 ∨ n % 128 = 127 := by
  have e := cast_zero 128 n k (by decide) hk h
  have key : ∀ a : ZMod 128, a.val % 2 = 1 → a ^ 3 - a = 0 →
      a.val = 1 ∨ a.val = 63 ∨ a.val = 65 ∨ a.val = 127 := by decide +kernel
  have hpar : (n : ZMod 128).val % 2 = 1 := by
    rw [ZMod.val_natCast]
    obtain ⟨t, ht⟩ := hp
    omega
  simpa only [ZMod.val_natCast] using key _ hpar e

theorem main : H1 → H2 → H3 → OMA.R_oeis_a056851_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a056851_R1.H2
  intro n k hk hp h
  have a128 := c128 n k hk hp h
  have a5 := c5 n k hk h
  have a7 := c7 n k hk h
  rcases c9 n k hk h with a9 | a9 | a9
  · exact h1 n k hk hp a128 a9 a5 a7 h
  · exact h2 n k hk hp a128 a9 a5 a7 h
  · exact h3 n k hk hp a128 a9 a5 a7 h

end OMA.R_oeis_a056851_R1_H2_R1
