import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3_H3_R3

/-!
# The three-adic divisibility law for `1 + p ^ e`

Modulo `3`, a base `p` with `p % 3 = 2` acts like `-1`, so `p ^ e ≡ -1 (mod 3)` exactly
when `e` is odd, giving `3 ∣ 1 + p ^ e`; when `p % 3 = 1` or `e` is even, `p ^ e ≡ 1 (mod 3)`
and `1 + p ^ e ≡ 2 ≢ 0 (mod 3)`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3_H3_R3.H1 := by
  intro p e
  have castmod : ∀ (n k : ℕ), n % 3 = k → (n : ZMod 3) = k := by
    intro n k h
    have hn : n = k + 3 * (n / 3) := by omega
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [hn]
    push_cast
    rw [h3, zero_mul, add_zero]
  have castsum : ((1 + p ^ e : ℕ) : ZMod 3) = 1 + (p : ZMod 3) ^ e := by
    push_cast
    ring
  have two_ne : (2 : ZMod 3) ≠ 0 := by decide
  have four_eq : (2 : ZMod 3) ^ 2 = 1 := by decide
  have powodd : p % 3 = 2 → Odd e → (p : ZMod 3) ^ e = 2 := by
    intro hp he
    obtain ⟨k, hk⟩ := he
    have hsq2 : (p : ZMod 3) ^ 2 = 1 := by
      rw [castmod p 2 hp]; exact four_eq
    have h2 : ∀ m : ℕ, (p : ZMod 3) ^ (m + m) = 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ n ih =>
        have hshift : (n + 1) + (n + 1) = (n + n) + 2 := by omega
        rw [hshift, pow_add, ih, hsq2, one_mul]
    rw [hk, pow_succ]
    have hpk : (p : ZMod 3) ^ (2 * k) = 1 := by
      rw [pow_mul, hsq2, one_pow]
    rw [hpk, one_mul, castmod p 2 hp]
    rfl
  have poweven : p % 3 = 2 → Even e → (p : ZMod 3) ^ e = 1 := by
    intro hp he
    obtain ⟨k, hk⟩ := he
    have hsq2 : (p : ZMod 3) ^ 2 = 1 := by
      rw [castmod p 2 hp]; exact four_eq
    have h2 : ∀ m : ℕ, (p : ZMod 3) ^ (m + m) = 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ n ih =>
        have hshift : (n + 1) + (n + 1) = (n + n) + 2 := by omega
        rw [hshift, pow_add, ih, hsq2, one_mul]
    rw [hk, h2 k]
  have powone : p % 3 = 1 → (p : ZMod 3) ^ e = 1 := by
    intro hp
    rw [castmod p 1 hp]
    exact one_pow e
  constructor
  · rintro ⟨hp, he⟩
    have hz : ((1 + p ^ e : ℕ) : ZMod 3) = 0 := by
      rw [castsum, powodd hp he]
      have : (1 : ZMod 3) + 2 = 0 := by decide
      rw [this]
    exact (ZMod.natCast_eq_zero_iff (1 + p ^ e) 3).mp hz
  · rintro (h1 | ⟨hp, he⟩)
    · intro hd
      have hz : ((1 + p ^ e : ℕ) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff (1 + p ^ e) 3).mpr hd
      rw [castsum, powone h1] at hz
      exact two_ne hz
    · intro hd
      have hz : ((1 + p ^ e : ℕ) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff (1 + p ^ e) 3).mpr hd
      rw [castsum, poweven hp he] at hz
      exact two_ne hz
