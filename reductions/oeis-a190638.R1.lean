import OMAStatements.S_oeis_a190638
import Mathlib

/-!
Reduction oeis-a190638.R1 of A190638: every term n has the form 12k + 5.

Proved here: every term satisfies n ≡ 1 (mod 4). Put m = 2n - 1 and b = n m. Reducing
y = x + n modulo m (where (2n-1)^(b-1) ≡ 0 and 2n ≡ 1) gives 2^b ≡ -1 (mod m).
If n is even then b is even, so -1 is a square mod m, so the Jacobi symbol (-1 | m) = χ₄(m) ≠ -1,
contradicting m ≡ 3 (mod 4). If n is odd then b is odd, so -2 = (2·2^((b-1)/2))² is a square
mod m, so (-2 | m) = χ₈'(m) ≠ -1, which rules out m ≡ 5 (mod 8), i.e. n ≡ 3 (mod 4).

Left open: the residue mod 3. H1 says no term is divisible by 3, H2 says no term is ≡ 1 (mod 3).
-/

namespace OMA.R_oeis_a190638_R1

open OMA.S_oeis_a190638

/-- No term is divisible by 3. -/
def H1 : Prop := ∀ n : ℕ, OMA.S_oeis_a190638.isTerm n → n % 3 ≠ 0

/-- No term is congruent to 1 modulo 3. -/
def H2 : Prop := ∀ n : ℕ, OMA.S_oeis_a190638.isTerm n → n % 3 ≠ 1

lemma cast_mod_dvd {m b : ℕ} (hmb : m ∣ b) (A : ℕ) :
    ((A % b : ℕ) : ZMod m) = (A : ZMod m) := by
  obtain ⟨c, rfl⟩ := hmb
  conv_rhs => rw [← Nat.mod_add_div A (m * c)]
  push_cast
  simp

lemma key (n : ℕ) (h : isTerm n) : n % 4 = 1 := by
  obtain ⟨hn1, h2⟩ := h
  simp only at h2
  obtain ⟨_, _, hyx⟩ := h2
  rcases Nat.eq_or_lt_of_le hn1 with h1 | hn2
  · subst h1; norm_num at hyx
  set m := 2 * n - 1 with hm
  set b := n * m with hb
  have hm3 : 3 ≤ m := by omega
  have hmodd : Odd m := ⟨n - 1, by omega⟩
  have hb2 : 2 ≤ b := by rw [hb]; nlinarith
  have hyx' : ((m) ^ (b - 1) - 1) % b = (2 ^ (b - 1) - 1) % b + n := by omega
  have hc := congrArg (Nat.cast : ℕ → ZMod m) hyx'
  have hmb : m ∣ b := Dvd.intro_left n rfl
  push_cast [cast_mod_dvd hmb] at hc
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_sub Nat.one_le_two_pow] at hc
  push_cast at hc
  rw [ZMod.natCast_self, zero_pow (by omega)] at hc
  have hn2' : (2 * n : ZMod m) = 1 := by
    have : 2 * n = m + 1 := by omega
    have h' := congrArg (Nat.cast : ℕ → ZMod m) this
    push_cast at h'
    rw [h', ZMod.natCast_self, zero_add]
  have hpow : (2 : ZMod m) ^ b = -1 := by
    have : b = (b - 1) + 1 := by omega
    rw [this, pow_succ]
    linear_combination (-2) * hc - hn2'
  rcases Nat.even_or_odd b with ⟨c, hcb⟩ | ⟨c, hcb⟩
  · have hsq : IsSquare (((-1 : ℤ)) : ZMod m) := ⟨2 ^ c, by
      push_cast; rw [← pow_add, ← hcb, hpow]⟩
    have hJ : jacobiSym (-1) m ≠ -1 := fun hj => ZMod.nonsquare_of_jacobiSym_eq_neg_one hj hsq
    rw [jacobiSym.at_neg_one hmodd] at hJ
    have hne : Even n := by
      have : Even b := ⟨c, hcb⟩
      rw [hb, Nat.even_mul] at this
      rcases this with h | h
      · exact h
      · exact absurd h (Nat.not_even_iff_odd.mpr hmodd)
    have h3 : m % 4 = 3 := by obtain ⟨k, hk⟩ := hne; omega
    exact absurd (ZMod.χ₄_nat_three_mod_four h3) hJ
  · have hsq : IsSquare (((-2 : ℤ)) : ZMod m) := ⟨2 * 2 ^ c, by
      have : (2 * 2 ^ c) * (2 * 2 ^ c) = (2 : ZMod m) * 2 ^ (2 * c + 1) := by ring
      rw [this, ← hcb, hpow]; push_cast; ring⟩
    have hJ : jacobiSym (-2) m ≠ -1 := fun hj => ZMod.nonsquare_of_jacobiSym_eq_neg_one hj hsq
    rw [jacobiSym.at_neg_two hmodd, ZMod.χ₈'_nat_eq_if_mod_eight] at hJ
    have hno : Odd n := by
      have : Odd b := ⟨c, hcb⟩
      rw [hb, Nat.odd_mul] at this
      exact this.1
    obtain ⟨k, hk⟩ := hno
    by_contra hcon
    have h5 : m % 8 = 5 := by omega
    have h2 : m % 2 = 1 := by omega
    simp [h5, h2] at hJ


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a190638.main := by
  intro h1 h2 n hn
  have k4 := key n hn
  have k1 := h1 n hn
  have k2 := h2 n hn
  exact ⟨n / 12, by omega⟩

end OMA.R_oeis_a190638_R1
