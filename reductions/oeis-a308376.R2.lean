import OMAStatements.S_oeis_a308376
import Mathlib

/-!
# Square and triangular sums of modular inverses

For an odd prime p and complementary positive residues a + b = p, the traces
a and b together can be tested exactly without finding the roots. One of them is
attainable precisely when a² − 4 is a square modulo p. This file proves
the direction from the discriminant to a witness. The reason is that representatives of two roots with sum a modulo p
sum to either a or p + a in the integers. In the second case, negating both
representatives produces a pair with sum b. The same involution gives a
test for the two larger targets p + a and p + b.
-/

-- uses note #532386 (the trace discriminant for modular inverses)
namespace OMA.R_oeis_a308376_R2

/-- Negating both representatives preserves their product modulo p. -/
theorem reflect_product {p k m : ℕ} (hkp : k < p) (hmp : m < p)
    (hprod : k * m ≡ 1 [MOD p]) : (p - k) * (p - m) ≡ 1 [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff] at hprod ⊢
  push_cast [Nat.cast_sub hkp.le, Nat.cast_sub hmp.le] at *
  simpa using hprod

/-- An odd-prime discriminant test gives the two possible integer lifts. -/
theorem lifts {p t : ℕ} (hp : p.Prime) (hodd : 2 < p) (ht : t < p)
    (h : IsSquare ((t : ZMod p) ^ 2 - 4)) : ∃ k m : ℕ, 1 ≤ k ∧ k < p ∧ 1 ≤ m ∧ m < p ∧ k * m ≡ 1 [MOD p] ∧
      (k + m = t ∨ k + m = p + t) := by
  have : Fact p.Prime := ⟨hp⟩
  have ht2 : (2 : ZMod p) ≠ 0 := by
    have e : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hodd
    exact_mod_cast e
  obtain ⟨d, hd⟩ := h
  let x := ((t : ZMod p) + d) / 2
  let y := ((t : ZMod p) - d) / 2
  have hx : x * y = 1 := by
    dsimp [x, y]
    field_simp
    linear_combination hd
  have hsum : x + y = t := by
    dsimp [x, y]
    field_simp
    ring
  have hxpos := ZMod.val_pos.mpr (left_ne_zero_of_mul_eq_one hx)
  have hypos := ZMod.val_pos.mpr (right_ne_zero_of_mul_eq_one hx)
  have hxlt := x.val_lt
  have hylt := y.val_lt
  have hm : x.val * y.val ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using hx
  have hs : x.val + y.val ≡ t [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using hsum
  refine ⟨x.val, y.val, hxpos, hxlt, hypos, hylt, hm, ?_⟩
  by_cases hl : x.val + y.val < p
  · exact Or.inl (hs.eq_of_lt_of_lt hl ht)
  · have he : x.val + y.val - p ≡ t [MOD p] := (Nat.sub_modulus_modEq_iff (by omega)).mpr hs
    have he' := he.eq_of_lt_of_lt (by omega) ht
    exact Or.inr (by omega)

/-- A square discriminant gives a witness for a target family containing both
complementary lower targets, or both complementary upper targets. -/
theorem complementary_targets {p a b : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hb : 0 < b) (hab : a + b = p) (hd : IsSquare ((a : ZMod p) ^ 2 - 4))
    (F : ℕ → Prop) (hf : (F a ∧ F b) ∨ (F (p + a) ∧ F (p + b))) :
    ∃ k m : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ 1 ≤ m ∧ m ≤ p - 1 ∧
      k * m ≡ 1 [MOD p] ∧ F (k + m) := by
  obtain ⟨k, m, hk, hkp, hm, hmp, hprod, hs⟩ := lifts hp hodd (by omega : a < p) hd
  have choose : F (k + m) ∨ F ((p - k) + (p - m)) := by
    rcases hf with lower | upper <;> rcases hs with hs | hs
    · exact Or.inl (hs ▸ lower.1)
    · exact Or.inr ((show p - k + (p - m) = b by omega) ▸ lower.2)
    · exact Or.inr ((show p - k + (p - m) = p + b by omega) ▸ upper.2)
    · exact Or.inl (hs ▸ upper.1)
  rcases choose with h | h
  · exact ⟨k, m, hk, by omega, hm, by omega, hprod, h⟩
  · exact ⟨p - k, p - m, by omega, by omega, by omega, by omega, reflect_product hkp hmp hprod, h⟩

/-- Square targets at the eligible primes left by the complementary-square test. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ ({2, 5, 7, 11, 43, 79} : Finset ℕ) →
    (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = p ∧ IsSquare ((a : ZMod p) ^ 2 - 4) ∧
      IsSquare a ∧ IsSquare b) →
    ∃ k m : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ 1 ≤ m ∧ m ≤ p - 1 ∧
      k * m ≡ 1 [MOD p] ∧ IsSquare (k + m)

/-- Triangular targets at eligible primes left by both complementary-triangle tests. -/
def H2 : Prop :=
  let T := fun s : ℕ => ∃ t : ℕ, s = t * (t + 1) / 2
  ∀ p : ℕ, p.Prime → 18 < p →
    (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = p ∧ IsSquare ((a : ZMod p) ^ 2 - 4) ∧
      ((T a ∧ T b) ∨ (T (p + a) ∧ T (p + b)))) →
    ∃ k m : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ 1 ≤ m ∧ m ≤ p - 1 ∧
      k * m ≡ 1 [MOD p] ∧ T (k + m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308376.main := by
  classical
  intro h1 h2
  constructor
  · intro p hp he
    have hne : p ≠ 2 := by
      intro e
      apply he
      simp [e]
    by_contra hnone
    apply hnone
    apply h1 p hp he
    rintro ⟨a, b, _, hb, hab, hd, hsa, hsb⟩
    apply hnone
    exact complementary_targets hp (lt_of_le_of_ne hp.two_le hne.symm) hb hab hd IsSquare
      (Or.inl ⟨hsa, hsb⟩)
  · intro p hp hl
    by_contra hnone
    apply hnone
    apply h2 p hp hl
    rintro ⟨a, b, _, hb, hab, hd, h⟩
    apply hnone
    exact complementary_targets hp (by omega) hb hab hd (fun s => ∃ t : ℕ, s = t * (t + 1) / 2) h

end OMA.R_oeis_a308376_R2
