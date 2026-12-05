import FormalConjectures.OEIS.«228624»
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Logic.Equiv.Fin.Basic

-- Zhi-Wei Sun, cube-sum determinant conjecture at https://oeis.org/A228624.
-- The binary hypothesis asks only for a nearby odd leading minor. The
-- 2-adic hypothesis tests a Schur complement of logarithmic dimension
-- using logarithmic precision, with the unit denominator cleared.
-- For an odd leading pivot A of order k < n, the cleared Schur block
-- satisfies det S_scaled = (det A)^(n-k-1) * det H_n. The factor is odd,
-- so the H2 test is pivot-independent. With H1, H2 is equivalent to
-- v2(det H_n) < 2 * floor(log2 n) for every n > 176. If H1 chooses k = n,
-- the full determinant is already odd.
-- Both H1 and H2 remain open. Exact computations tested H1 through 2000000
-- and audited all 5788408 eligible pairs through order 350000. No pair
-- failed. The maximum valuation was 22 at order 248502 (precision 34).
-- The tightest margin was 4 bits at order 398 (valuation 12, precision 16).
-- H1 looks closer to a proof because it only asks for a gap bound over F2
-- in the Hankel discrepancy recurrence. H2 must also control higher-order
-- cancellation, which already occurs in Schur blocks of size one.
-- Reproduction: https://github.com/wispiANt/open-math-agents/tree/oma/OeisA228624.conjecture_2-research/research/OeisA228624.conjecture_2

open Matrix

namespace OMA.R_OeisA228624_conjecture_2_R1

/-- Every order has a nearby leading minor invertible over the binary field. -/
def H1 : Prop :=
  ∀ n : ℕ, 176 < n → ∃ k ≤ n, n - k ≤ 2 * n.log2 ∧
    Matrix.det (fun i j : Fin k => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0

/-- A logarithmic-size trailing block survives at a prescribed 2-adic precision. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (hkn : k < n), 176 < n → n - k ≤ 2 * n.log2 →
    let R := ZMod (2 ^ (2 * n.log2))
    let M : Matrix (Fin n) (Fin n) R := fun i j =>
      if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2 then 1 else 0
    let left : Fin k → Fin n := Fin.castLE hkn.le
    let right : Fin (n - k) → Fin n := fun i => ⟨k + i.val, by omega⟩
    let A := M.submatrix left left
    let B := M.submatrix left right
    let C := M.submatrix right left
    let D := M.submatrix right right
    IsUnit A.det → (A.det • D - C * A.adjugate * B).det ≠ 0

lemma det_fromBlocks_ne_zero_scaled {R α β : Type*} [CommRing R]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α R) (B : Matrix α β R) (C : Matrix β α R) (D : Matrix β β R)
    (hA : IsUnit A.det) (hS : (A.det • D - C * A.adjugate * B).det ≠ 0) :
    (fromBlocks A B C D).det ≠ 0 := by
  have hmul : fromBlocks A B C D * fromBlocks 1 (-(A.adjugate * B)) 0
        (A.det • (1 : Matrix β β R)) =
      fromBlocks A 0 C (A.det • D - C * A.adjugate * B) := by
    have hAE := Matrix.mul_adjugate A
    simp [fromBlocks_multiply, Matrix.mul_neg, ← Matrix.mul_assoc, hAE, sub_eq_add_neg, add_comm]
  intro hz
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_fromBlocks_zero₁₂] at hdet
  exact hS (hA.mul_right_eq_zero.mp hdet.symm)

lemma det_split_ne_zero_scaled {R : Type*} [CommRing R] {n k : ℕ} (h : k ≤ n)
    (M : Matrix (Fin n) (Fin n) R) :
    let left : Fin k → Fin n := Fin.castLE h
    let right : Fin (n - k) → Fin n := fun i => ⟨k + i.val, by omega⟩
    let A := M.submatrix left left
    let B := M.submatrix left right
    let C := M.submatrix right left
    let D := M.submatrix right right
    IsUnit A.det → (A.det • D - C * A.adjugate * B).det ≠ 0 → M.det ≠ 0 := by
  dsimp only
  let left : Fin k → Fin n := Fin.castLE h
  let right : Fin (n - k) → Fin n := fun i => ⟨k + i.val, by omega⟩
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  have he_left (i : Fin k) : e (.inl i) = left i := by
    apply Fin.ext
    rfl
  have he_right (i : Fin (n - k)) : e (.inr i) = right i := by
    apply Fin.ext
    rfl
  have hblock : M.submatrix e e = fromBlocks (M.submatrix left left)
      (M.submatrix left right) (M.submatrix right left) (M.submatrix right right) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [submatrix_apply, he_left, he_right]
  intro hA hS
  rw [← det_submatrix_equiv_self e M, hblock]
  exact det_fromBlocks_ne_zero_scaled _ _ _ _ hA hS

lemma cube_det_intCast {R : Type*} [CommRing R] (n : ℕ) :
    Matrix.det (fun i j : Fin n => if ∃ a ≤ i.val + j.val + 2, a ^ 3 = i.val + j.val + 2
      then (1 : R) else 0) = (OeisA228624.b n : R) := by
  let Z : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    if ∃ a ≤ i.val + j.val + 2, a ^ 3 = i.val + j.val + 2 then 1 else 0
  let T : Matrix (Fin n) (Fin n) R := fun i j =>
    if ∃ a ≤ i.val + j.val + 2, a ^ 3 = i.val + j.val + 2 then 1 else 0
  have hZ : Z.det = OeisA228624.b n := rfl
  have hT : Z.map (Int.castRingHom R) = T := by
    ext i j
    change Int.castRingHom R (if ∃ a ≤ i.val + j.val + 2, a ^ 3 = i.val + j.val + 2
      then 1 else 0) = if ∃ a ≤ i.val + j.val + 2, a ^ 3 = i.val + j.val + 2 then 1 else 0
    split <;> simp_all
  change T.det = _
  calc
    T.det = (Z.map (Int.castRingHom R)).det := congrArg Matrix.det hT.symm
    _ = Int.castRingHom R Z.det := ((Int.castRingHom R).map_det Z).symm
    _ = (OeisA228624.b n : R) := congrArg (Int.castRingHom R) hZ

lemma cube_leading_det_intCast {R : Type*} [CommRing R] {n k : ℕ} (h : k ≤ n) :
    Matrix.det (Matrix.submatrix
      (fun i j : Fin n => if ∃ a ≤ i.val + j.val + 2, a ^ 3 = i.val + j.val + 2
        then (1 : R) else 0) (Fin.castLE h) (Fin.castLE h)) = (OeisA228624.b k : R) := by
  exact cube_det_intCast k


lemma isUnit_intCast_pow_two {z : ℤ} (h : (z : ZMod 2) ≠ 0) (e : ℕ) :
    IsUnit (z : ZMod (2 ^ e)) := by
  have hodd : Odd z := Int.not_even_iff_odd.mp (fun hz =>
    h ((ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mpr hz.two_dvd))
  obtain ⟨a, ha⟩ := hodd
  have hcop : IsCoprime (2 : ℤ) z := ⟨-a, 1, by omega⟩
  apply (ZMod.coe_int_isUnit_iff_isCoprime z (2 ^ e)).mpr
  have htwo : ((2 : ℕ) : ℤ) = 2 := rfl
  rw [Int.natCast_pow, htwo]
  exact hcop.pow_left

theorem main : H1 → H2 → type_of% @OeisA228624.conjecture_2 := by
  intro h1 h2 n hn
  obtain ⟨k, hkn, hgap, hk⟩ := h1 n hn
  rw [cube_det_intCast] at hk
  rcases eq_or_lt_of_le hkn with heq | hlt
  · subst k
    intro hz
    exact hk (by simp [hz])
  · let e := 2 * n.log2
    let R := ZMod (2 ^ e)
    let M : Matrix (Fin n) (Fin n) R := fun i j =>
      if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2 then 1 else 0
    let left : Fin k → Fin n := Fin.castLE hlt.le
    have hA : IsUnit (M.submatrix left left).det := by
      rw [show (M.submatrix left left).det = (OeisA228624.b k : R) from
        cube_leading_det_intCast hlt.le]
      exact isUnit_intCast_pow_two hk e
    have hdet : M.det ≠ 0 :=
      det_split_ne_zero_scaled hlt.le M hA (h2 n k hlt hn hgap hA)
    change Matrix.det (fun i j : Fin n => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : R) else 0) ≠ 0 at hdet
    rw [cube_det_intCast] at hdet
    intro hz
    exact hdet (by simp [hz])

end OMA.R_OeisA228624_conjecture_2_R1
