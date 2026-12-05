import OMAStatements.S_oeis_a358619
import Mathlib

/-!
# A358619: two midpoint sign tests for the binomial transform of prime gaps

Positive differences occur infinitely often, without a conjectural hypothesis: once an
entire tail at the origin is negative, the forward-difference recurrence propagates it
to every column, then down to the primes themselves. Parity precludes zero in that tail.
H1 and H2 exclude the two opposite midpoint excursions depending on the parity of the
center. They refer only to prime gaps, not to the enumeration of positive indices.
-/

namespace OMA.R_oeis_a358619_R1

open OMA.S_oeis_a358619

private lemma originRow (order : ℕ) : D (order + 1) =
    (fwdDiff (1 : ℕ))^[order] (fun index => (↑(Nat.nth Nat.Prime index) : ℤ)) 0 := by
  simp [D, fwdDiff_iter_eq_sum_shift]

private lemma oddPrimeColumn (index : ℕ) : (↑(Nat.nth Nat.Prime (index + 1)) : ℤ) % 2 = 1 := by
  have prime : Nat.Prime (Nat.nth Nat.Prime (index + 1)) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (index + 1)
  have greater := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.zero_lt_succ index)
  rw [Nat.nth_prime_zero_eq_two] at greater
  have odd := prime.eq_two_or_odd.resolve_left greater.ne'
  exact_mod_cast odd

section Table

variable {row : ℕ → ℕ → ℤ}
variable (nextRow : ∀ order index, row (order + 1) index = row order (index + 1) - row order index)
include nextRow

private lemma rowParity (first : row 0 0 = 2) (oddTail : ∀ index, row 0 (index + 1) % 2 = 1)
    (order : ℕ) : row (order + 1) 0 % 2 = 1 ∧
    ∀ index, row (order + 1) (index + 1) % 2 = 0 := by
  induction order with
  | zero =>
    constructor
    · rw [nextRow]; have := oddTail 0; omega
    · intro index; rw [nextRow]
      have := oddTail index; have := oddTail (index + 1); omega
  | succ order prior =>
    constructor
    · rw [nextRow]; have := prior.1; have := prior.2 0; omega
    · intro index; rw [nextRow]
      have := prior.2 index; have := prior.2 (index + 1); omega

private lemma descend (order : ℕ)
    (upper : ∃ start, ∀ index ≥ start, row (order + 1) index < 0) :
    ∃ start, ∀ index ≥ start, row order index < 0 := by
  obtain ⟨start, negative⟩ := upper
  have decrease (offset : ℕ) : row order (start + offset) ≤ row order start - (offset : ℤ) := by
    induction offset with
    | zero => simp
    | succ offset prior =>
      have step := negative (start + offset) (by omega)
      rw [nextRow] at step
      change row order (start + offset + 1) ≤ row order start - ((offset : ℤ) + 1)
      omega
  refine ⟨start + (row order start).toNat + 1, ?_⟩
  intro index large
  have bound := decrease (index - start)
  rw [show start + (index - start) = index by omega] at bound
  omega

private lemma unboundedIndices (atOrigin : ∀ order, D (order + 1) = row order 0)
    (parity : ∀ order, row (order + 1) 0 % 2 = 1)
    (nonnegative : ∀ index, 0 ≤ row 0 index) : (Set.ofPred P).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨bound, upper⟩
  have origin (order : ℕ) (large : bound + 1 ≤ order) : row order 0 < 0 := by
    have nonpos : ¬ 0 < row order 0 := by
      intro positive
      have member : P (order + 1) := ⟨by omega, (atOrigin order).symm ▸ positive⟩
      have := upper (show order + 1 ∈ Set.ofPred P from member)
      omega
    obtain _ | order := order
    · omega
    · have := parity order; omega
  have propagated (index : ℕ) : ∀ order ≥ bound + 1, row order index < 0 := by
    induction index with
    | zero => exact origin
    | succ index prior =>
      intro order large
      have lower := prior order large
      have higher := prior (order + 1) (by omega)
      rw [nextRow] at higher
      change row order (index + 1) < 0
      omega
  have downToPrimes (order : ℕ) (negative : ∃ start, ∀ index ≥ start, row order index < 0) :
      ∃ start, ∀ index ≥ start, row 0 index < 0 := by
    induction order with
    | zero => exact negative
    | succ order prior => exact prior (descend nextRow order negative)
  obtain ⟨start, impossible⟩ := downToPrimes (bound + 1)
    ⟨0, fun index _ => propagated index (bound + 1) le_rfl⟩
  have contra := impossible start le_rfl
  exact (not_lt_of_ge (nonnegative start)) contra

end Table

theorem positiveIndicesAndParity : (Set.ofPred P).Infinite ∧ ∀ order, D (order + 2) % 2 = 1 := by
  let row (order index : ℕ) : ℤ :=
    (fwdDiff (1 : ℕ))^[order] (fun place => (↑(Nat.nth Nat.Prime place) : ℤ)) index
  have nextRow (order index : ℕ) : row (order + 1) index = row order (index + 1) - row order index := by
    simp only [row, Function.iterate_succ_apply', fwdDiff]
  have first : row 0 0 = 2 := by simp [row, Nat.nth_prime_zero_eq_two]
  have parity (order : ℕ) := (rowParity nextRow first oddPrimeColumn order).1
  refine ⟨unboundedIndices nextRow originRow parity (fun index => ?_), fun order => ?_⟩
  · change 0 ≤ (↑(Nat.nth Nat.Prime index) : ℤ); exact_mod_cast (Nat.zero_le _)
  · rw [originRow (order + 1)]; exact parity order

private lemma signFactor {index order : ℕ} (within : index ≤ order) :
    (-1 : ℤ) ^ (order - index) = (-1 : ℤ) ^ order * (-1 : ℤ) ^ index := by
  have square : (-1 : ℤ) ^ index * (-1 : ℤ) ^ index = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = (-1 : ℤ) ^ (order - index) * ((-1 : ℤ) ^ index * (-1 : ℤ) ^ index) := by rw [square, mul_one]
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel within]

private lemma valueOfGaps (order : ℕ) : D (order + 2) = (-1 : ℤ) ^ order *
    ∑ index ∈ Finset.range (order + 1), (-1 : ℤ) ^ index * order.choose index *
      ((↑(Nat.nth Nat.Prime (index + 1)) : ℤ) - ↑(Nat.nth Nat.Prime index)) := by
  rw [originRow (order + 1), Function.iterate_succ_apply]
  simp only [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul,
    nsmul_eq_mul, mul_one, zero_add, fwdDiff, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro index within
  rw [signFactor (Nat.le_of_lt_succ (Finset.mem_range.mp within))]
  simp only [Int.cast_id, Nat.cast_id]
  ring

/-- A negative pair of even-order transforms has a negative odd midpoint. -/
def H1 : Prop :=
  let transform (order : ℕ) : ℤ := ∑ index ∈ Finset.range (order + 1),
    (-1 : ℤ) ^ index * order.choose index * ((↑(Nat.nth Nat.Prime (index + 1)) : ℤ) - ↑(Nat.nth Nat.Prime index))
  ∀ half : ℕ, transform (2 * half) < 0 → transform (2 * (half + 1)) < 0 → transform (2 * half + 1) < 0

/-- A positive pair of odd-order transforms has a positive even midpoint. -/
def H2 : Prop :=
  let transform (order : ℕ) : ℤ := ∑ index ∈ Finset.range (order + 1),
    (-1 : ℤ) ^ index * order.choose index * ((↑(Nat.nth Nat.Prime (index + 1)) : ℤ) - ↑(Nat.nth Nat.Prime index))
  ∀ half : ℕ, 0 < transform (2 * half + 1) → 0 < transform (2 * (half + 1) + 1) → 0 < transform (2 * (half + 1))

lemma cover (evenEdges : H1) (oddEdges : H2) (order : ℕ) :
    0 < D (order + 2) ∨ 0 < D (order + 3) ∨ 0 < D (order + 4) := by
  let transform (degree : ℕ) : ℤ := ∑ index ∈ Finset.range (degree + 1),
    (-1 : ℤ) ^ index * degree.choose index * ((↑(Nat.nth Nat.Prime (index + 1)) : ℤ) - ↑(Nat.nth Nat.Prime index))
  change ∀ half : ℕ, transform (2 * half) < 0 → transform (2 * (half + 1)) < 0 → transform (2 * half + 1) < 0 at evenEdges
  change ∀ half : ℕ, 0 < transform (2 * half + 1) → 0 < transform (2 * (half + 1) + 1) → 0 < transform (2 * (half + 1)) at oddEdges
  have value (degree : ℕ) : D (degree + 2) = (-1 : ℤ) ^ degree * transform degree := valueOfGaps degree
  have evenRow (middle : ℕ) : D (2 * middle + 2) = transform (2 * middle) := by rw [value]; simp [pow_mul]
  have oddRow (middle : ℕ) : D (2 * middle + 3) = -transform (2 * middle + 1) := by
    rw [show 2 * middle + 3 = (2 * middle + 1) + 2 by omega, value]; simp [pow_succ, pow_mul]
  have gapNonzero (degree : ℕ) : transform degree ≠ 0 := by
    intro vanishes
    have parity := positiveIndicesAndParity.2 degree
    rw [value, vanishes, mul_zero] at parity
    omega
  let half := order / 2
  rcases Nat.mod_two_eq_zero_or_one order with even | odd
  · have form : order = 2 * half := by dsimp [half]; omega
    rw [form, show 2 * half + 4 = 2 * (half + 1) + 2 by omega, evenRow, oddRow, evenRow]
    by_contra! signs
    have left := gapNonzero (2 * half)
    have right := gapNonzero (2 * (half + 1))
    have middle := evenEdges half (by omega) (by omega)
    omega
  · have form : order = 2 * half + 1 := by dsimp [half]; omega
    rw [form, show 2 * half + 1 + 2 = 2 * half + 3 by omega,
      show 2 * half + 1 + 3 = 2 * (half + 1) + 2 by omega,
      show 2 * half + 1 + 4 = 2 * (half + 1) + 3 by omega, oddRow, evenRow, oddRow]
    by_contra! signs
    have left := gapNonzero (2 * half + 1)
    have right := gapNonzero (2 * (half + 1) + 1)
    have middle := oddEdges half (by omega) (by omega)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358619.main := by
  intro evenEdges oddEdges entry positiveEntry
  obtain _ | index := entry
  · omega
  let previous := Nat.nth P index
  have positiveIndicesInfinite := positiveIndicesAndParity.1
  have member : P previous := Nat.nth_mem_of_infinite positiveIndicesInfinite index
  have starts : 1 ≤ previous := member.1
  let order := previous - 1
  have origin : previous = order + 1 := by dsimp [order]; omega
  have nearby : ∃ candidate, P candidate ∧ previous < candidate ∧ candidate ≤ previous + 3 := by
    rcases cover evenEdges oddEdges order with first | second | third
    · exact ⟨order + 2, ⟨by omega, first⟩, by omega, by omega⟩
    · exact ⟨order + 3, ⟨by omega, second⟩, by omega, by omega⟩
    · exact ⟨order + 4, ⟨by omega, third⟩, by omega, by omega⟩
  obtain ⟨candidate, hit, later, near⟩ := nearby
  have following := (Nat.isLeast_nth_of_infinite positiveIndicesInfinite (index + 1)).2
    (show candidate ∈ {value | P value ∧ ∀ earlier < index + 1, Nat.nth P earlier < value} from
      ⟨hit, fun earlier before => (Nat.nth_monotone positiveIndicesInfinite (by omega : earlier ≤ index)).trans_lt later⟩)
  have strict : Nat.nth P index < Nat.nth P (index + 1) :=
    Nat.nth_strictMono positiveIndicesInfinite (Nat.lt_succ_self index)
  change (↑(Nat.nth P (index + 1)) : ℤ) - ↑(Nat.nth P index) ∈ ({1, 2, 3} : Set ℤ)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  dsimp [previous] at later near
  omega

end OMA.R_oeis_a358619_R1
