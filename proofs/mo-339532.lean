import OMAStatements.S_mo_339532
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
Rob Pratt conjectured the bound in Math StackExchange answer3337648.
Alex Ravsky's answer to MathOverflow339532 gives the smaller bound
(n-1)n(n+1)/6. The present target is Pratt's stronger lower bound.
We use cyclic weights: w(i,j) is the residue of j-i between 0 and n-1.
Equal row and column sums make the weighted entry sum n times the lower
triangular sum. Off the diagonal, every nonzero weight occurs n times and
every Latin-square value occurs n-1 times. Summing the elementary integer
inequality (w+L-n)(w+L-n-1) >= 0 then gives the asserted bound.

Only the main diagonal permutation is needed in this argument. The
statement retains both diagonals from the original restricted-Latin
convention. The argument supplies a lower bound, not an attainment claim.

Related Lean work on critical sets in Latin squares appears in
LeanPool/LatinQuarter/Cyclic.lean at
https://github.com/LeanPool/lean-pool/tree/4316be600afc00f0bcc25b51a28f7b46c707f3d2
That result concerns a different property of Latin squares. No mathematical
or first-ever formalization priority is asserted here.
-/

open scoped BigOperators

namespace OMA.S_mo_339532

private theorem first_moment (n : ℕ) :
    2 * (∑ i : Fin n, (i.val : ℤ)) = (n : ℤ) * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem second_moment (n : ℕ) :
    6 * (∑ i : Fin n, (i.val : ℤ) ^ 2) = (n : ℤ) * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem first_moment_shift (n : ℕ) :
    2 * (∑ i : Fin n, ((i.val : ℤ) + 1)) = (n : ℤ) * (n + 1) := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  nlinarith [first_moment n]

private theorem second_moment_shift (n : ℕ) :
    6 * (∑ i : Fin n, ((i.val : ℤ) + 1) ^ 2) =
      (n : ℤ) * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    nlinarith

private def entry {n : ℕ} (L : Fin n → Fin n → Fin n) (i j : Fin n) : ℤ :=
  (L i j).val + 1

private def weight {n : ℕ} (i j : Fin n) : ℤ := (j - i).val

private def offSum {n : ℕ} (f : Fin n → Fin n → ℤ) : ℤ :=
  (∑ i, ∑ j, f i j) - ∑ i, f i i

private theorem offSum_eq {n : ℕ} (f : Fin n → Fin n → ℤ) :
    offSum f = ∑ i, ∑ j ∈ Finset.univ.erase i, f i j := by
  unfold offSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact (Finset.sum_erase_eq_sub (f := f i) (Finset.mem_univ i)).symm

private theorem offSum_nonneg {n : ℕ} (f : Fin n → Fin n → ℤ)
    (h : ∀ i j, 0 ≤ f i j) : 0 ≤ offSum f := by
  rw [offSum_eq]
  exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => h i j

private theorem weight_diag {n : ℕ} [NeZero n] (i : Fin n) : weight i i = 0 := by
  simp [weight]

private theorem weighted_sum {n : ℕ} [NeZero n] (L : Fin n → Fin n → Fin n)
    (hrow : ∀ i, Function.Bijective (L i))
    (hcol : ∀ j, Function.Bijective (fun i => L i j)) :
    (∑ i, ∑ j, weight i j * entry L i j) =
      (n : ℤ) * (lowerTriangleSum L : ℤ) := by
  have hw (i j : Fin n) :
      weight i j * entry L i j =
        (j.val : ℤ) * entry L i j - (i.val : ℤ) * entry L i j +
          (n : ℤ) * (if j < i then entry L i j else 0) := by
    unfold weight
    rw [Fin.intCast_val_sub_eq_sub_add_ite]
    by_cases h : j < i
    · simp [not_le.mpr h, h]
      ring
    · simp [le_of_not_gt h, h]
      ring
  simp_rw [hw]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hleft : (∑ i : Fin n, ∑ j : Fin n, (j.val : ℤ) * entry L i j) =
      (∑ j : Fin n, (j.val : ℤ)) * (∑ k : Fin n, ((k.val : ℤ) + 1)) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, entry, (hcol _).sum_comp (fun k : Fin n => (k.val : ℤ) + 1)]
    rw [Finset.sum_mul]
  have hright : (∑ i : Fin n, (i.val : ℤ) * ∑ j : Fin n, entry L i j) =
      (∑ i : Fin n, (i.val : ℤ)) * (∑ k : Fin n, ((k.val : ℤ) + 1)) := by
    simp_rw [entry, (hrow _).sum_comp (fun k : Fin n => (k.val : ℤ) + 1)]
    rw [Finset.sum_mul]
  rw [hleft, hright, sub_self, zero_add]
  congr 1
  simp [lowerTriangleSum, entry, Nat.cast_sum]

private theorem quadratic_nonneg (n : ℕ) (a b : ℤ) :
    0 ≤ a ^ 2 + 2 * a * b + b ^ 2 - (2 * (n : ℤ) + 1) * (a + b) +
      (n : ℤ) * (n + 1) := by
  have h : a + b ≤ n ∨ (n : ℤ) + 1 ≤ a + b := by omega
  rcases h with h | h
  · have hp := mul_nonneg_of_nonpos_of_nonpos
      (show a + b - (n : ℤ) ≤ 0 by omega)
      (show a + b - (n : ℤ) - 1 ≤ 0 by omega)
    nlinarith
  · have hp := mul_nonneg
      (show 0 ≤ a + b - (n : ℤ) by omega)
      (show 0 ≤ a + b - (n : ℤ) - 1 by omega)
    nlinarith

private theorem moment_estimate {n : ℕ} [NeZero n] (L : Fin n → Fin n → Fin n)
    (hrow : ∀ i, Function.Bijective (L i))
    (hcol : ∀ j, Function.Bijective (fun i => L i j))
    (hdiag : Function.Bijective (fun i => L i i)) :
    0 ≤ (n : ℤ) * (∑ k : Fin n, (k.val : ℤ) ^ 2) +
      ((n : ℤ) - 1) * (∑ k : Fin n, ((k.val : ℤ) + 1) ^ 2) +
      2 * n * (lowerTriangleSum L : ℤ) -
      (2 * n + 1) * ((n : ℤ) * (∑ k : Fin n, (k.val : ℤ)) +
        ((n : ℤ) - 1) * (∑ k : Fin n, ((k.val : ℤ) + 1))) +
      (n : ℤ) ^ 2 * (n - 1) * (n + 1) := by
  let A : ℤ := ∑ k : Fin n, (k.val : ℤ)
  let B : ℤ := ∑ k : Fin n, (k.val : ℤ) ^ 2
  let C : ℤ := ∑ k : Fin n, ((k.val : ℤ) + 1)
  let D : ℤ := ∑ k : Fin n, ((k.val : ℤ) + 1) ^ 2
  have hwrow (i : Fin n) : (∑ j, weight i j) = A :=
    (Equiv.subRight i).sum_comp (fun k : Fin n => (k.val : ℤ))
  have hwrow2 (i : Fin n) : (∑ j, (weight i j) ^ 2) = B :=
    (Equiv.subRight i).sum_comp (fun k : Fin n => (k.val : ℤ) ^ 2)
  have hvrow (i : Fin n) : (∑ j, entry L i j) = C :=
    (hrow i).sum_comp (fun k : Fin n => (k.val : ℤ) + 1)
  have hvrow2 (i : Fin n) : (∑ j, (entry L i j) ^ 2) = D :=
    (hrow i).sum_comp (fun k : Fin n => ((k.val : ℤ) + 1) ^ 2)
  have hvdiag : (∑ i, entry L i i) = C :=
    hdiag.sum_comp (fun k : Fin n => (k.val : ℤ) + 1)
  have hvdiag2 : (∑ i, (entry L i i) ^ 2) = D :=
    hdiag.sum_comp (fun k : Fin n => ((k.val : ℤ) + 1) ^ 2)
  have hw1 : offSum (fun i j : Fin n => weight i j) = (n : ℤ) * A := by
    simp [offSum, hwrow, weight_diag]
  have hw2 : offSum (fun i j : Fin n => (weight i j) ^ 2) = (n : ℤ) * B := by
    simp [offSum, hwrow2, weight_diag]
  have hv1 : offSum (entry L) = ((n : ℤ) - 1) * C := by
    simp [offSum, hvrow, hvdiag]
    ring
  have hv2 : offSum (fun i j => (entry L i j) ^ 2) = ((n : ℤ) - 1) * D := by
    simp [offSum, hvrow2, hvdiag2]
    ring
  have hwv : offSum (fun i j => weight i j * entry L i j) =
      (n : ℤ) * (lowerTriangleSum L : ℤ) := by
    simp [offSum, weighted_sum L hrow hcol, weight_diag]
  have hc : offSum (fun _ _ : Fin n => (1 : ℤ)) = (n : ℤ) * (n - 1) := by
    simp [offSum]
    ring
  have hnonneg := offSum_nonneg
    (fun i j => (weight i j) ^ 2 + 2 * weight i j * entry L i j +
      (entry L i j) ^ 2 - (2 * (n : ℤ) + 1) * (weight i j + entry L i j) +
      (n : ℤ) * (n + 1))
    (fun i j => quadratic_nonneg n (weight i j) (entry L i j))
  have hcombine :
      offSum (fun i j => (weight i j) ^ 2 + 2 * weight i j * entry L i j +
        (entry L i j) ^ 2 - (2 * (n : ℤ) + 1) * (weight i j + entry L i j) +
        (n : ℤ) * (n + 1)) =
      offSum (fun i j : Fin n => (weight i j) ^ 2) +
        2 * offSum (fun i j => weight i j * entry L i j) +
        offSum (fun i j => (entry L i j) ^ 2) -
        (2 * (n : ℤ) + 1) * (offSum (fun i j : Fin n => weight i j) +
          offSum (entry L)) +
        (n : ℤ) * (n + 1) * offSum (fun _ _ : Fin n => (1 : ℤ)) := by
    unfold offSum
    simp only [mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  rw [hcombine, hw2, hwv, hv2, hw1, hv1, hc] at hnonneg
  change 0 ≤ (n : ℤ) * B + (n - 1) * D + 2 * n * (lowerTriangleSum L : ℤ) -
    (2 * n + 1) * (n * A + (n - 1) * C) + n ^ 2 * (n - 1) * (n + 1)
  convert hnonneg using 1
  ring

private theorem finish_bound (n S A B C D : ℤ) (hn : 0 < n)
    (hA : 2 * A = n * (n - 1))
    (hB : 6 * B = n * (n - 1) * (2 * n - 1))
    (hC : 2 * C = n * (n + 1))
    (hD : 6 * D = n * (n + 1) * (2 * n + 1))
    (h : 0 ≤ n * B + (n - 1) * D + 2 * n * S -
      (2 * n + 1) * (n * A + (n - 1) * C) + n ^ 2 * (n - 1) * (n + 1)) :
    (n - 1) * (n + 1) ^ 2 ≤ 6 * S := by
  have heq : 6 * (n * B + (n - 1) * D + 2 * n * S -
      (2 * n + 1) * (n * A + (n - 1) * C) + n ^ 2 * (n - 1) * (n + 1)) =
      2 * n * (6 * S - (n - 1) * (n + 1) ^ 2) := by
    linear_combination n * hB + (n - 1) * hD -
      3 * n * (2 * n + 1) * hA - 3 * (n - 1) * (2 * n + 1) * hC
  have hmul : 0 ≤ 2 * n * (6 * S - (n - 1) * (n + 1) ^ 2) := by
    rw [← heq]
    exact mul_nonneg (by decide) h
  have hn2 : 0 < 2 * n := by omega
  have hd : 0 ≤ 6 * S - (n - 1) * (n + 1) ^ 2 :=
    (mul_nonneg_iff_of_pos_left hn2).mp hmul
  omega

end OMA.S_mo_339532

theorem OMA.solution : type_of% @OMA.S_mo_339532.main := by
  intro n hn L hL
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have h := OMA.S_mo_339532.finish_bound (n : ℤ)
    (OMA.S_mo_339532.lowerTriangleSum L : ℤ)
    (∑ k : Fin n, (k.val : ℤ))
    (∑ k : Fin n, (k.val : ℤ) ^ 2)
    (∑ k : Fin n, ((k.val : ℤ) + 1))
    (∑ k : Fin n, ((k.val : ℤ) + 1) ^ 2)
    (by exact_mod_cast hn)
    (OMA.S_mo_339532.first_moment n)
    (OMA.S_mo_339532.second_moment n)
    (OMA.S_mo_339532.first_moment_shift n)
    (OMA.S_mo_339532.second_moment_shift n)
    (OMA.S_mo_339532.moment_estimate L hL.1 hL.2.1 hL.2.2.1)
  have hn1 : 1 ≤ n := hn
  have hcast : (((n - 1) * (n + 1) ^ 2 : ℕ) : ℤ) ≤
      ((6 * OMA.S_mo_339532.lowerTriangleSum L : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, Nat.cast_sub hn1] using h
  exact_mod_cast hcast
