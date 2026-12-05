import FormalConjectures.OEIS.«253187»
import Mathlib

/-!
# Local congruences and sign restrictions in Sun's polygonal sums

Multiplying a polygonal number by two removes division from its integer
polynomial. Completing squares in the resulting equation gives a diagonal
ternary form on a lattice coset. The hypotheses separate congruence
solubility, representation by that coset over the integers, and the choice
of an integral point with the prescribed signs.
-/

namespace OMA.R_OeisA253187_conjecture_2_R2

open OeisA253187

private lemma pair_bounds {k m : ℕ} (h : (k, m) ∈ cPairs) : 3 ≤ k ∧ 3 ≤ m := by
  simp [cPairs] at h
  rcases h with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> decide

private lemma twice_generalized (m : ℕ) (hm : 3 ≤ m) (x : ℤ) :
    2 * (Nat.generalizedPolygonalNumber m x : ℤ) =
      ((m : ℤ) - 2) * x^2 - ((m : ℤ) - 4) * x := by
  let value := ((m : ℤ) - 2) * x^2 - ((m : ℤ) - 4) * x
  have hm2 : (0 : ℤ) ≤ (m : ℤ) - 2 := by omega
  have hm3 : (0 : ℤ) ≤ (m : ℤ) - 3 := by omega
  have nonnegative : 0 ≤ value := by
    by_cases hx : 0 ≤ x
    · rcases eq_or_lt_of_le hx with hzero | hpos
      · simp [value, ← hzero]
      · have hprod := mul_nonneg hm2 (mul_nonneg hx (show 0 ≤ x - 1 by omega))
        dsimp [value]
        nlinarith
    · have hprod := mul_nonneg hm2 (mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -(x + 1) by omega))
      have hlinear := mul_nonneg hm3 (show 0 ≤ -x by omega)
      dsimp [value]
      nlinarith
  have even_value : 2 ∣ value := by
    have hfactor : value = ((m : ℤ) - 2) * (x * (x - 1)) + 2 * x := by
      dsimp [value]
      ring
    rw [hfactor]
    exact dvd_add (dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Int.even_mul_pred_self x)) _)
      (dvd_mul_right 2 x)
  change 2 * (Nat.generalizedPolygonalNumber m x : ℤ) = value
  rw [Nat.generalizedPolygonalNumber, if_pos hm]
  change 2 * ((value / 2).toNat : ℤ) = value
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg nonnegative (by decide))]
  exact Int.mul_ediv_cancel' even_value

private lemma twice_polygonal (m : ℕ) (hm : 3 ≤ m) (x : ℕ) :
    2 * (Nat.polygonalNumber m x : ℤ) =
      ((m : ℤ) - 2) * (x : ℤ)^2 - ((m : ℤ) - 4) * (x : ℤ) := by
  cases x with
  | zero => simp
  | succ x =>
    have hdvd : 2 ∣ (m - 2) * (x + 1) * x := by
      rw [mul_assoc, mul_comm (x + 1) x]
      exact dvd_mul_of_dvd_right (Nat.two_dvd_mul_add_one x) _
    have hcancel := Nat.div_mul_cancel hdvd
    have hcast := congrArg (fun v : ℕ => (v : ℤ)) hcancel
    push_cast [Nat.cast_sub (show 2 ≤ m by omega)] at hcast
    simp only [Nat.polygonalNumber, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    push_cast [Nat.cast_sub (show 2 ≤ m by omega)]
    nlinarith only [hcast]

/-- The doubled polynomial equation is soluble modulo every positive modulus. -/
def H1 : Prop :=
  ∀ k m : ℕ, (k, m) ∈ cPairs → ∀ n : ℕ,
    let F (r : ℕ) (x : ℤ) := ((r : ℤ) - 2) * x^2 - ((r : ℤ) - 4) * x
    ∀ q : ℕ, 0 < q → ∃ x y z : ℤ,
      Int.ModEq (q : ℤ) (F k x + F k y + F m z) (2 * (n : ℤ))

/-- Local solubility implies an integral representation with unrestricted signs. -/
def H2 : Prop :=
  ∀ k m : ℕ, (k, m) ∈ cPairs → ∀ n : ℕ,
    let F (r : ℕ) (x : ℤ) := ((r : ℤ) - 2) * x^2 - ((r : ℤ) - 4) * x
    (∀ q : ℕ, 0 < q → ∃ x y z : ℤ,
      Int.ModEq (q : ℤ) (F k x + F k y + F m z) (2 * (n : ℤ))) →
    ∃ x y z : ℤ, F k x + F k y + F m z = 2 * (n : ℤ)

/-- Each occupied shell contains a point with its first two indices of opposite signs
or with one of those indices zero. -/
def H3 : Prop :=
  ∀ k m : ℕ, (k, m) ∈ cPairs → ∀ n : ℕ,
    let F (r : ℕ) (x : ℤ) := ((r : ℤ) - 2) * x^2 - ((r : ℤ) - 4) * x
    (∃ x y z : ℤ, F k x + F k y + F m z = 2 * (n : ℤ)) →
    ∃ x y z : ℤ, 0 ≤ x ∧ y ≤ 0 ∧ F k x + F k y + F m z = 2 * (n : ℤ)

theorem main : H1 → H2 → H3 → type_of% @OeisA253187.conjecture_2 := by
  intro localRepresentable liftToIntegers chooseSigns k m hkm n
  obtain ⟨hk, hm⟩ := pair_bounds hkm
  obtain ⟨x, y, z, hx, hy, hsum⟩ :=
    chooseSigns k m hkm n (liftToIntegers k m hkm n (localRepresentable k m hkm n))
  refine ⟨x.toNat, (-y).toNat, z, ?_⟩
  have hxcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
  have hycast : -(((-y).toNat : ℕ) : ℤ) = y := by
    rw [Int.toNat_of_nonneg (neg_nonneg.mpr hy), neg_neg]
  have hfirst := twice_polygonal k hk x.toNat
  have hsecond := twice_generalized k hk (-(((-y).toNat : ℕ) : ℤ))
  have hthird := twice_generalized m hm z
  rw [hxcast] at hfirst
  rw [hycast] at hsecond
  apply Int.ofNat_inj.mp
  push_cast
  rw [hycast]
  dsimp at hsum
  linarith only [hsum, hfirst, hsecond, hthird]

end OMA.R_OeisA253187_conjecture_2_R2
