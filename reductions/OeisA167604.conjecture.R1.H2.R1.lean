import OMAReductions.R_OeisA167604_conjecture_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

-- Reduction OeisA167604.conjecture.R1.H2.R1 of step OeisA167604.conjecture.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA167604_conjecture_R1_H2_R1

open OeisA167604

/-- If a prime divides no prefix and `-1` is a nonsquare modulo that prime,
some term is a nonsquare modulo it. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (∀ n : ℕ, ¬ p ∣ product n) →
    ¬ IsSquare (-1 : ZMod p) → ∃ i : ℕ, ¬ IsSquare (a (i + 1) : ZMod p)

/-- For a prime dividing no prefix, the nonsquare terms have no last occurrence. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (∀ n : ℕ, ¬ p ∣ product n) →
    ∀ i : ℕ, ¬ IsSquare (a (i + 1) : ZMod p) →
      ∃ j > i, ¬ IsSquare (a (j + 1) : ZMod p)

private theorem product_succ (n : ℕ) :
    product (n + 1) = product n * a (n + 1) := rfl

private theorem product_dvd_product {i j : ℕ} (h : i ≤ j) :
    product i ∣ product j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih =>
      apply ih.trans
      rw [product_succ]
      exact dvd_mul_right _ _

theorem main : H1 → H2 → OMA.R_OeisA167604_conjecture_R1.H2 := by
  classical
  intro first later p hp b
  by_cases hit : ∃ n, p ∣ product n
  · obtain ⟨n, hn⟩ := hit
    refine ⟨max b n, le_max_left _ _, 0, ?_⟩
    simpa using hn.trans (product_dvd_product (le_max_right b n))
  have absent : ∀ n, ¬ p ∣ product n := fun n hn => hit ⟨n, hn⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have cast_succ (n : ℕ) :
      (product (n + 1) : ZMod p) = (product n : ZMod p) * (a (n + 1) : ZMod p) := by
    rw [product_succ, Nat.cast_mul]
  have witness {n : ℕ} (hs : IsSquare (-(product n : ZMod p))) :
      ∃ x : ℕ, p ∣ x ^ 2 + product n := by
    obtain ⟨r, hr⟩ := hs
    refine ⟨r.val, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    rw [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val, pow_two, ← hr]
    exact neg_add_cancel _
  by_contra lack
  have negativePrefix (n : ℕ) (hn : b ≤ n) :
      quadraticChar (ZMod p) (-(product n : ZMod p)) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (fun hs => lack ⟨n, hn, witness hs⟩)
  have tailSquare (n : ℕ) (hn : b ≤ n) : IsSquare (a (n + 1) : ZMod p) := by
    by_contra hnonsquare
    have hnext := negativePrefix (n + 1) (by omega)
    rw [cast_succ, ← neg_mul, map_mul, negativePrefix n hn,
      quadraticChar_neg_one_iff_not_isSquare.mpr hnonsquare] at hnext
    norm_num at hnext
  have allSquare (i : ℕ) : IsSquare (a (i + 1) : ZMod p) := by
    by_contra hi
    have arbitrarilyLate (k : ℕ) : ∃ j ≥ k, ¬ IsSquare (a (j + 1) : ZMod p) := by
      induction k with
      | zero => exact ⟨i, Nat.zero_le _, hi⟩
      | succ k ih =>
          obtain ⟨j, hj, hbad⟩ := ih
          obtain ⟨l, hl, hbad'⟩ := later p hp absent j hbad
          exact ⟨l, by omega, hbad'⟩
    obtain ⟨j, hj, hbad⟩ := arbitrarilyLate b
    exact hbad (tailSquare j hj)
  have squareNegOne : IsSquare (-1 : ZMod p) := by
    by_contra h
    obtain ⟨i, hi⟩ := first p hp absent h
    exact hi (allSquare i)
  have allNegativePrefixes (n : ℕ) : IsSquare (-(product n : ZMod p)) := by
    induction n with
    | zero => simpa [product] using squareNegOne
    | succ n ih =>
        rw [cast_succ, ← neg_mul]
        exact ih.mul (allSquare n)
  exact lack ⟨b, le_rfl, witness (allNegativePrefixes b)⟩

end OMA.R_OeisA167604_conjecture_R1_H2_R1
