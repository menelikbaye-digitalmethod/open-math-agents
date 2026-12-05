import OMAStatements.S_oeis_a183911
import Mathlib

/-!
# A183911: nondecreasing arrangements of n+2 numbers in 0..8, each the sum mod 9 of two others

Write N = n + 2. A nondecreasing arrangement s of N numbers in 0..8 is fixed by the numbers
c0, c1, c2, c3, c4, c5, c6, c7 of its entries 0, ..., 7 (the remaining N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) entries are 8): s is the step
arrangement of these counts. Each number is the sum mod 9 of two others exactly when the
counts satisfy the condition `mc` below (for each present value v, one of the pairs u + w = v
mod 9 is available among the other entries). So a(n) is the number F(N) of count vectors of
sum N satisfying `mc`.

`mc` only looks at min(c0, 3) and min(cv, 2) for v ≥ 1. For a condition R that does not
change when a coordinate at or above its threshold K grows by one, moving that coordinate by
one gives F_R(N+1) - F_R(N) = F_{R, c ≤ K}(N+1) - F_{R, c < K}(N). Doing this for the 9
coordinates in turn, the difference of order 9 of F at N is a signed sum of counts of vectors
bounded in every coordinate, which all vanish once N ≥ 11. This is the recurrence for
n ≥ 18; a(0), ..., a(17) are computed by the kernel from the count vectors, which settles
the remaining n > 12 and the g.f.
-/

namespace OMA.P183911

open OMA.S_oeis_a183911 PowerSeries

/-- The value at position p of the step arrangement with the given counts. -/
def sv (c0 c1 c2 c3 c4 c5 c6 c7 p : ℕ) : ℕ :=
  if p < c0 then 0 else if p < c0 + c1 then 1 else if p < c0 + c1 + c2 then 2 else if p < c0 + c1 + c2 + c3 then 3 else if p < c0 + c1 + c2 + c3 + c4 then 4 else if p < c0 + c1 + c2 + c3 + c4 + c5 then 5 else if p < c0 + c1 + c2 + c3 + c4 + c5 + c6 then 6 else if p < c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 then 7 else 8

lemma sv_spec (c0 c1 c2 c3 c4 c5 c6 c7 p : ℕ) :
    (p < c0 ∧ sv c0 c1 c2 c3 c4 c5 c6 c7 p = 0) ∨
    (c0 ≤ p ∧ p < c0 + c1 ∧ sv c0 c1 c2 c3 c4 c5 c6 c7 p = 1) ∨
    (c0 + c1 ≤ p ∧ p < c0 + c1 + c2 ∧ sv c0 c1 c2 c3 c4 c5 c6 c7 p = 2) ∨
    (c0 + c1 + c2 ≤ p ∧ p < c0 + c1 + c2 + c3 ∧ sv c0 c1 c2 c3 c4 c5 c6 c7 p = 3) ∨
    (c0 + c1 + c2 + c3 ≤ p ∧ p < c0 + c1 + c2 + c3 + c4 ∧ sv c0 c1 c2 c3 c4 c5 c6 c7 p = 4) ∨
    (c0 + c1 + c2 + c3 + c4 ≤ p ∧ p < c0 + c1 + c2 + c3 + c4 + c5 ∧ sv c0 c1 c2 c3 c4 c5 c6 c7 p = 5) ∨
    (c0 + c1 + c2 + c3 + c4 + c5 ≤ p ∧ p < c0 + c1 + c2 + c3 + c4 + c5 + c6 ∧ sv c0 c1 c2 c3 c4 c5 c6 c7 p = 6) ∨
    (c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ p ∧ p < c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ∧ sv c0 c1 c2 c3 c4 c5 c6 c7 p = 7) ∨
    (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ p ∧ sv c0 c1 c2 c3 c4 c5 c6 c7 p = 8) := by
  unfold sv
  split_ifs <;> omega

lemma sv0 (c0 c1 c2 c3 c4 c5 c6 c7 p : ℕ) (h : p < c0) :
    sv c0 c1 c2 c3 c4 c5 c6 c7 p = 0 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 p
  omega

lemma sv1 (c0 c1 c2 c3 c4 c5 c6 c7 p : ℕ) (h1 : c0 ≤ p) (h2 : p < c0 + c1) :
    sv c0 c1 c2 c3 c4 c5 c6 c7 p = 1 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 p
  omega

lemma sv2 (c0 c1 c2 c3 c4 c5 c6 c7 p : ℕ) (h1 : c0 + c1 ≤ p) (h2 : p < c0 + c1 + c2) :
    sv c0 c1 c2 c3 c4 c5 c6 c7 p = 2 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 p
  omega

lemma sv3 (c0 c1 c2 c3 c4 c5 c6 c7 p : ℕ) (h1 : c0 + c1 + c2 ≤ p) (h2 : p < c0 + c1 + c2 + c3) :
    sv c0 c1 c2 c3 c4 c5 c6 c7 p = 3 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 p
  omega

lemma sv4 (c0 c1 c2 c3 c4 c5 c6 c7 p : ℕ) (h1 : c0 + c1 + c2 + c3 ≤ p) (h2 : p < c0 + c1 + c2 + c3 + c4) :
    sv c0 c1 c2 c3 c4 c5 c6 c7 p = 4 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 p
  omega

lemma sv5 (c0 c1 c2 c3 c4 c5 c6 c7 p : ℕ) (h1 : c0 + c1 + c2 + c3 + c4 ≤ p) (h2 : p < c0 + c1 + c2 + c3 + c4 + c5) :
    sv c0 c1 c2 c3 c4 c5 c6 c7 p = 5 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 p
  omega

lemma sv6 (c0 c1 c2 c3 c4 c5 c6 c7 p : ℕ) (h1 : c0 + c1 + c2 + c3 + c4 + c5 ≤ p) (h2 : p < c0 + c1 + c2 + c3 + c4 + c5 + c6) :
    sv c0 c1 c2 c3 c4 c5 c6 c7 p = 6 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 p
  omega

lemma sv7 (c0 c1 c2 c3 c4 c5 c6 c7 p : ℕ) (h1 : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ p) (h2 : p < c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) :
    sv c0 c1 c2 c3 c4 c5 c6 c7 p = 7 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 p
  omega

lemma sv8 (c0 c1 c2 c3 c4 c5 c6 c7 p : ℕ) (h1 : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ p) :
    sv c0 c1 c2 c3 c4 c5 c6 c7 p = 8 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 p
  omega

/-- The step arrangement with the given counts. -/
def st (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Fin N → Fin 9 := fun i =>
  ⟨sv c0 c1 c2 c3 c4 c5 c6 c7 i.val, by
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 i.val
    omega⟩

lemma st_val (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (i : Fin N) :
    (st N c0 c1 c2 c3 c4 c5 c6 c7 i).val = sv c0 c1 c2 c3 c4 c5 c6 c7 i.val := rfl

/-- A present 0 is the sum mod 9 of two other entries. -/
def k0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Prop :=
  0 < c0 → (3 ≤ c0 ∨ (0 < c1 ∧ 0 < c8) ∨ (0 < c2 ∧ 0 < c7) ∨ (0 < c3 ∧ 0 < c6) ∨ (0 < c4 ∧ 0 < c5))

instance k0Dec (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Decidable (k0 c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  unfold k0
  infer_instance

/-- A present 1 is the sum mod 9 of two other entries. -/
def k1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Prop :=
  0 < c1 → ((2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < c8) ∨ (0 < c3 ∧ 0 < c7) ∨ (0 < c4 ∧ 0 < c6) ∨ 2 ≤ c5)

instance k1Dec (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Decidable (k1 c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  unfold k1
  infer_instance

/-- A present 2 is the sum mod 9 of two other entries. -/
def k2 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Prop :=
  0 < c2 → ((2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < c8) ∨ (0 < c4 ∧ 0 < c7) ∨ (0 < c5 ∧ 0 < c6))

instance k2Dec (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Decidable (k2 c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  unfold k2
  infer_instance

/-- A present 3 is the sum mod 9 of two other entries. -/
def k3 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Prop :=
  0 < c3 → ((2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ (0 < c4 ∧ 0 < c8) ∨ (0 < c5 ∧ 0 < c7) ∨ 2 ≤ c6)

instance k3Dec (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Decidable (k3 c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  unfold k3
  infer_instance

/-- A present 4 is the sum mod 9 of two other entries. -/
def k4 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Prop :=
  0 < c4 → ((2 ≤ c4 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2 ∨ (0 < c5 ∧ 0 < c8) ∨ (0 < c6 ∧ 0 < c7))

instance k4Dec (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Decidable (k4 c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  unfold k4
  infer_instance

/-- A present 5 is the sum mod 9 of two other entries. -/
def k5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Prop :=
  0 < c5 → ((2 ≤ c5 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c4) ∨ (0 < c2 ∧ 0 < c3) ∨ (0 < c6 ∧ 0 < c8) ∨ 2 ≤ c7)

instance k5Dec (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Decidable (k5 c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  unfold k5
  infer_instance

/-- A present 6 is the sum mod 9 of two other entries. -/
def k6 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Prop :=
  0 < c6 → ((2 ≤ c6 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c5) ∨ (0 < c2 ∧ 0 < c4) ∨ 2 ≤ c3 ∨ (0 < c7 ∧ 0 < c8))

instance k6Dec (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Decidable (k6 c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  unfold k6
  infer_instance

/-- A present 7 is the sum mod 9 of two other entries. -/
def k7 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Prop :=
  0 < c7 → ((2 ≤ c7 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c6) ∨ (0 < c2 ∧ 0 < c5) ∨ (0 < c3 ∧ 0 < c4) ∨ 2 ≤ c8)

instance k7Dec (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Decidable (k7 c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  unfold k7
  infer_instance

/-- A present 8 is the sum mod 9 of two other entries. -/
def k8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Prop :=
  0 < c8 → ((2 ≤ c8 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c7) ∨ (0 < c2 ∧ 0 < c6) ∨ (0 < c3 ∧ 0 < c5) ∨ 2 ≤ c4)

instance k8Dec (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Decidable (k8 c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  unfold k8
  infer_instance

/-- The condition on the counts of 0, ..., 8. -/
def mc (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Prop :=
  k0 c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ k1 c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ k2 c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ k3 c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ k4 c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ k5 c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ k6 c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ k7 c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ k8 c0 c1 c2 c3 c4 c5 c6 c7 c8

instance mcDec (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Decidable (mc c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  unfold mc
  infer_instance

/-- `k0` as a Boolean, for the kernel. -/
def kb0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Bool :=
  Nat.ble c0 0 || (Nat.ble 3 c0 || (Nat.ble 1 c1 && Nat.ble 1 c8) || (Nat.ble 1 c2 && Nat.ble 1 c7) || (Nat.ble 1 c3 && Nat.ble 1 c6) || (Nat.ble 1 c4 && Nat.ble 1 c5))

lemma kb0_iff (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : kb0 c0 c1 c2 c3 c4 c5 c6 c7 c8 = true ↔ k0 c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  unfold kb0 k0
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k1` as a Boolean, for the kernel. -/
def kb1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Bool :=
  Nat.ble c1 0 || ((Nat.ble 2 c1 && Nat.ble 1 c0) || (Nat.ble 1 c2 && Nat.ble 1 c8) || (Nat.ble 1 c3 && Nat.ble 1 c7) || (Nat.ble 1 c4 && Nat.ble 1 c6) || Nat.ble 2 c5)

lemma kb1_iff (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : kb1 c0 c1 c2 c3 c4 c5 c6 c7 c8 = true ↔ k1 c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  unfold kb1 k1
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k2` as a Boolean, for the kernel. -/
def kb2 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Bool :=
  Nat.ble c2 0 || ((Nat.ble 2 c2 && Nat.ble 1 c0) || Nat.ble 2 c1 || (Nat.ble 1 c3 && Nat.ble 1 c8) || (Nat.ble 1 c4 && Nat.ble 1 c7) || (Nat.ble 1 c5 && Nat.ble 1 c6))

lemma kb2_iff (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : kb2 c0 c1 c2 c3 c4 c5 c6 c7 c8 = true ↔ k2 c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  unfold kb2 k2
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k3` as a Boolean, for the kernel. -/
def kb3 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Bool :=
  Nat.ble c3 0 || ((Nat.ble 2 c3 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c2) || (Nat.ble 1 c4 && Nat.ble 1 c8) || (Nat.ble 1 c5 && Nat.ble 1 c7) || Nat.ble 2 c6)

lemma kb3_iff (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : kb3 c0 c1 c2 c3 c4 c5 c6 c7 c8 = true ↔ k3 c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  unfold kb3 k3
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k4` as a Boolean, for the kernel. -/
def kb4 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Bool :=
  Nat.ble c4 0 || ((Nat.ble 2 c4 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c3) || Nat.ble 2 c2 || (Nat.ble 1 c5 && Nat.ble 1 c8) || (Nat.ble 1 c6 && Nat.ble 1 c7))

lemma kb4_iff (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : kb4 c0 c1 c2 c3 c4 c5 c6 c7 c8 = true ↔ k4 c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  unfold kb4 k4
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k5` as a Boolean, for the kernel. -/
def kb5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Bool :=
  Nat.ble c5 0 || ((Nat.ble 2 c5 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c4) || (Nat.ble 1 c2 && Nat.ble 1 c3) || (Nat.ble 1 c6 && Nat.ble 1 c8) || Nat.ble 2 c7)

lemma kb5_iff (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : kb5 c0 c1 c2 c3 c4 c5 c6 c7 c8 = true ↔ k5 c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  unfold kb5 k5
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k6` as a Boolean, for the kernel. -/
def kb6 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Bool :=
  Nat.ble c6 0 || ((Nat.ble 2 c6 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c5) || (Nat.ble 1 c2 && Nat.ble 1 c4) || Nat.ble 2 c3 || (Nat.ble 1 c7 && Nat.ble 1 c8))

lemma kb6_iff (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : kb6 c0 c1 c2 c3 c4 c5 c6 c7 c8 = true ↔ k6 c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  unfold kb6 k6
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k7` as a Boolean, for the kernel. -/
def kb7 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Bool :=
  Nat.ble c7 0 || ((Nat.ble 2 c7 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c6) || (Nat.ble 1 c2 && Nat.ble 1 c5) || (Nat.ble 1 c3 && Nat.ble 1 c4) || Nat.ble 2 c8)

lemma kb7_iff (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : kb7 c0 c1 c2 c3 c4 c5 c6 c7 c8 = true ↔ k7 c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  unfold kb7 k7
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k8` as a Boolean, for the kernel. -/
def kb8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Bool :=
  Nat.ble c8 0 || ((Nat.ble 2 c8 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c7) || (Nat.ble 1 c2 && Nat.ble 1 c6) || (Nat.ble 1 c3 && Nat.ble 1 c5) || Nat.ble 2 c4)

lemma kb8_iff (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : kb8 c0 c1 c2 c3 c4 c5 c6 c7 c8 = true ↔ k8 c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  unfold kb8 k8
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `mc` as a Boolean, for the kernel. -/
def mcb (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Bool :=
  kb0 c0 c1 c2 c3 c4 c5 c6 c7 c8 && (kb1 c0 c1 c2 c3 c4 c5 c6 c7 c8 && (kb2 c0 c1 c2 c3 c4 c5 c6 c7 c8 && (kb3 c0 c1 c2 c3 c4 c5 c6 c7 c8 && (kb4 c0 c1 c2 c3 c4 c5 c6 c7 c8 && (kb5 c0 c1 c2 c3 c4 c5 c6 c7 c8 && (kb6 c0 c1 c2 c3 c4 c5 c6 c7 c8 && (kb7 c0 c1 c2 c3 c4 c5 c6 c7 c8 && (kb8 c0 c1 c2 c3 c4 c5 c6 c7 c8))))))))

lemma mcb_iff (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : mcb c0 c1 c2 c3 c4 c5 c6 c7 c8 = true ↔ mc c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  unfold mcb mc
  simp only [Bool.and_eq_true, kb0_iff, kb1_iff, kb2_iff, kb3_iff, kb4_iff, kb5_iff, kb6_iff, kb7_iff, kb8_iff]

lemma mcb_ite (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) :
    (bif mcb c0 c1 c2 c3 c4 c5 c6 c7 c8 then 1 else 0 : ℕ) = if mc c0 c1 c2 c3 c4 c5 c6 c7 c8 then 1 else 0 := by
  by_cases h : mc c0 c1 c2 c3 c4 c5 c6 c7 c8
  · simp only [if_pos h, (mcb_iff c0 c1 c2 c3 c4 c5 c6 c7 c8).2 h, cond_true]
  · have hb : mcb c0 c1 c2 c3 c4 c5 c6 c7 c8 = false := by
      cases hm : mcb c0 c1 c2 c3 c4 c5 c6 c7 c8
      · rfl
      · exact absurd ((mcb_iff c0 c1 c2 c3 c4 c5 c6 c7 c8).1 hm) h
    simp only [if_neg h, hb, cond_false]

/-- The sum of f over 0, ..., k - 1, by plain recursion, for the kernel. -/
noncomputable def sumTo (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun i acc => acc + f i) k

lemma sumTo_eq (f : ℕ → ℕ) (k : ℕ) : sumTo f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero =>
    show (0 : ℕ) = _
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

lemma cap_pos2 (c : ℕ) : 0 < c - (c - 2) ↔ 0 < c := by omega

lemma cap_two2 (c : ℕ) : 2 ≤ c - (c - 2) ↔ 2 ≤ c := by omega

lemma cap_pos3 (c : ℕ) : 0 < c - (c - 3) ↔ 0 < c := by omega

lemma cap_three3 (c : ℕ) : 3 ≤ c - (c - 3) ↔ 3 ≤ c := by omega

/-- `mc` only looks at the counts capped at 3 (for 0) and at 2 (for the others);
c - (c - K) is min c K. -/
lemma mc_cap (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) :
    mc (c0 - (c0 - 3)) (c1 - (c1 - 2)) (c2 - (c2 - 2)) (c3 - (c3 - 2)) (c4 - (c4 - 2)) (c5 - (c5 - 2)) (c6 - (c6 - 2)) (c7 - (c7 - 2)) (c8 - (c8 - 2)) ↔ mc c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, k8, cap_pos2, cap_two2, cap_pos3, cap_three3]

/-- The condition on capped counts as a bit table: bit number
t0 + 4*(t1 + 3*(t2 + ...)) is set exactly when `mc` holds at (t0, t1, ...), t0 ≤ 3 and
the others ≤ 2. The kernel checks it against `mcb` below (`boxOK`). -/
def tbl : ℕ := 17029668949609795732343381130454671158885269974500055094363494408940706181125277088143480834530432466179160610384633981401980339679296692708184661393211600310856941277747459075954915604238132204878808100578358114604369001326840218774440150214067399618973522336186689389402161611310226409821837105983382337603913061818364883057090466831557123810286645336407085779113422418744710970120699737847352996850182187939010072992497879149827549814511639606086156138640003587063785056684819793629246053927690535355530056821376337557423025797297061577489790224174352431693837702784995383069652124576021322842002000351731987086644504825304172120936728149363254717424039390748526965191792240250414605646284760173636345685542674717477643215176768994202606783992806307482651276579326214735311002879575118098088094580909921253603799106144550329811950280318876476040495246595416724729865037344630940885472801117211918665823017520291361426060694894423812628902961078166947619917646653765301581061614914282632599063310205842490450053430320875270705224587997928880014282798162810360017015763817259507568674844198892427407007966806931915866837164137764819440253640467867068090474746401828643989156858194288796452803416739401880360342836966971140393359635711744280923689935115974314183050411727166363849057285837080207153605035242580143398766892628115135568975997687154618967530629089012582101747809940290161782859870109159434336175548715581901978274134527792392165806845683264059575424179816695653402039981748326747763994855360347898890688072926064834718504322991701990930889145708324294814772738335803893210567432689101319259910491276556416763603282077621457037685163196382513239902347253146817761266053913374736690127301840468791960010099781753853921884139380772561333562676838525214042597923243877896060230585257770409825666311624774251285359182009842686336313297027366800373251885442505735725604790131432970203783505577776366193650891645838919748135349101413836048236367321570064548885111111033994408092871954288390796397808113341001860402687954714617225595464202687450465113398212551240576056879609314132515965199727480762032363916356719576134009026815170089561476960212132386337515206343980786146563523035025289963551748093988970538374986490299848193446376797959201456390721204524768543109554250029928000392788132587473906606158109708214885458493598190443506432364297673241995071454758989078124584147617920761162668624408327053327826256214221259420413445180721570188930927712526778896224363793131965971351472838134888606497851615101980102850122740827478702325261198103209079404845763247635054271275373649892631832008999957689930605871828859657627395877984115451641775692599571456934280478901458912010125929510102473957373124811923800738001188363572926881295321753028278877601536869235322469459140770490239390033586276734890359755926710876587947703093468220651132531799321182666946176926786639690151990160980345551432110546146587810947514232981358397431892154616294749168259658126073532101639271131526790360216475493341841471937435145953477077940711613740103050301650951738132807972150416748483245224342323979405831496521481723005699794741423407622628772192424248682355610798320676070610709207887948763626168395144886797748104591075617926543594601494564418708698280445816337906436518101579129343723367177837190789871182553940533719960239343176618896171111721194300528178085209297170218926414028722386356524788711852898878640136398866925006650999611710941956328034313717538862475258026511114094265212872246238318968139916798794279661278613891871701479815304457443487634270360116191984975786181316266643327942053594236040072135914888927659176725530154348550751115887924725366080494993735637997982994177883708809954105482455554309709045187718660432850202760570141509979108154636484978391414796331348405594515040934090070015620007360298998677657030604550178667518036887223291692309630486066006488382294771915316935646253951067210540698922965113164932670769714293074309182542742658584821411260078209461979310490689955522555846085961376786186804903382720980108739232170879760249654066245100856207029245432438794675205210999117216721874924274443684774762885293004571839492747432350299057281300796917711710979510188782859144319778305613681676259342057427916658284049009447607328665738320390432629776206973073409284773758182498496317248109434797208148558829891154145134387649153455135780526400429833503020354572324822403373985614717207542886216267024080388819938504565220339733899963287926449188397680997226785666235440116411647575660145716811500589822151150561046930826012022403929418768089420010560851874076482159025803077707095135981082855168177740764363469391157803576002681754234582391015849332012075945124359076791935701289053614857171717160904273404318553146459802004879356705685280748123030907683299255232904341996280048741624850117439374437838803788613491481612199244896462156268759645508123681771671916081905984524298955819267417886494853329459386789988450703943940845185718242413992647378749834473661655177505040747690453880690178702789205556081150010526860423099589065686587264794716129871259859938549752608397331125942732772730559775191858999796277490304049482652231265305818638196639294645674136652024035704339657595000792998367482636752237778249250050492944712668637420884137362309737537129055133431185224222995450971115565758128263531670078089809130039140653332281606422435011956544754004535355304356234190407955021785190704987315687137068139075796164680555727215680166980960920246784823771965199174903316635621229507785474288232926460359417903123328967781172458315831095172677792074123334889473445465455464236967532548755229077037953299339457434274688668264236041754913206243118324991299837955861115969032673590678064559422218833146792229186641759079906079285346273131320775912441173849032723392115183840671334610557903006634030271925416354595986282928067450487978249599200006958847186921975024557876020513159489047137027512211286428679489540412466259825240913060758728759738110275144776277709810491760087040769387583947295922565842739029338335056396195457157267552786628633554968456886255517575198779215061285047082743648873913629378987244682492318284863836917025249734056495759720179860381067361153122294806373362033073567185438323906842889377167671048002864205696153571436208981508093959918933548574283844901092499745391798859313697748929096178410960789386442187001560924520899958916032597500781266701659087937851069173093596791777153505056521756583622081801906892598723225814480117805592474733789768100060485099976659698398219577129478263418973723185357007257491238972486941315128262832495422814503290901584692703119409300780358036645856480453544515517839647861105486445049910142664668050570928343962021335806036625386320696662591214594271341112468772518953652013505722623394115486324553849627403157134364630715403755178697505268606868686196508517852641494974862099748514489571736220101498331948518854819809837672774385332855469906677808391132281571104588421083639884226805353329532049762406404769791407090151444040831872179888233745044009150081863180767542899245680728566469635446049638188854943264511401080465096244222054261864236828432863398495065818649667794775167553370656313421140973199884759134341655536017865846691305301917328524234165280708708990026433814371170327525098133397171865195850975311405782034774288580689378394163388216593585838162796063788396988977054283294667707907203903403558279218126751824705532915285599460952919393529682003189698312015718812526215118008075565528646878285653868078544529598344924001944077105916854934767465357307345867948721134571053315283343029203304997135914817388559894510044541554494942211616884944139977483276272169761878960418927466132223308469776496914457433942345080230658099718507357383641401476165759194696123522819066677753376033274726466460099299647913460222789355559115097357506479383730931632703374830239463175488050877174471431579751007709879601161

/-- The table at capped counts. -/
def lk (t0 t1 t2 t3 t4 t5 t6 t7 t8 : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight tbl (Nat.add t0 (Nat.mul 4 (Nat.add t1 (Nat.mul 3 (Nat.add t2 (Nat.mul 3 (Nat.add t3 (Nat.mul 3 (Nat.add t4 (Nat.mul 3 (Nat.add t5 (Nat.mul 3 (Nat.add t6 (Nat.mul 3 (Nat.add t7 (Nat.mul 3 (t8)))))))))))))))))) 1) 1

/-- `mc` as a table lookup at the capped counts, for the kernel. -/
def mcf (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : Bool :=
  lk (c0 - (c0 - 3)) (c1 - (c1 - 2)) (c2 - (c2 - 2)) (c3 - (c3 - 2)) (c4 - (c4 - 2)) (c5 - (c5 - 2)) (c6 - (c6 - 2)) (c7 - (c7 - 2)) (c8 - (c8 - 2))

/-- f holds at 0, ..., k - 1, by plain recursion, for the kernel. -/
noncomputable def allTo (f : ℕ → Bool) (k : ℕ) : Bool :=
  Nat.rec true (fun i acc => acc && f i) k

lemma allTo_spec (f : ℕ → Bool) (k : ℕ) (h : allTo f k = true) :
    ∀ i, i < k → f i = true := by
  induction k with
  | zero =>
    intro i hi
    omega
  | succ k ih =>
    have h' : (allTo f k && f k) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · exact ih h'.1 i h1
    · rw [h1]
      exact h'.2

-- A definition, not a lemma: definitions are checked one after the other (see the values).
/-- The table agrees with `mcb` at every capped count vector (kernel check). -/
noncomputable def boxOK : PLift (allTo (fun t0 =>
    allTo (fun t1 =>
    allTo (fun t2 =>
    allTo (fun t3 =>
    allTo (fun t4 =>
    allTo (fun t5 =>
    allTo (fun t6 =>
    allTo (fun t7 =>
    allTo (fun t8 =>
    (lk t0 t1 t2 t3 t4 t5 t6 t7 t8 == mcb t0 t1 t2 t3 t4 t5 t6 t7 t8)) 3) 3) 3) 3) 3) 3) 3) 3) 4 = true) :=
  ⟨by decide +kernel⟩

lemma lk_eq (t0 t1 t2 t3 t4 t5 t6 t7 t8 : ℕ)
    (h0 : t0 < 4) (h1 : t1 < 3) (h2 : t2 < 3) (h3 : t3 < 3) (h4 : t4 < 3) (h5 : t5 < 3) (h6 : t6 < 3) (h7 : t7 < 3) (h8 : t8 < 3) :
    lk t0 t1 t2 t3 t4 t5 t6 t7 t8 = mcb t0 t1 t2 t3 t4 t5 t6 t7 t8 := by
  have g0 := allTo_spec _ _ boxOK.down t0 h0
  have g1 := allTo_spec _ _ g0 t1 h1
  have g2 := allTo_spec _ _ g1 t2 h2
  have g3 := allTo_spec _ _ g2 t3 h3
  have g4 := allTo_spec _ _ g3 t4 h4
  have g5 := allTo_spec _ _ g4 t5 h5
  have g6 := allTo_spec _ _ g5 t6 h6
  have g7 := allTo_spec _ _ g6 t7 h7
  have g8 := allTo_spec _ _ g7 t8 h8
  exact beq_iff_eq.1 g8

lemma mcf_iff (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) : mcf c0 c1 c2 c3 c4 c5 c6 c7 c8 = true ↔ mc c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
  unfold mcf
  rw [lk_eq (c0 - (c0 - 3)) (c1 - (c1 - 2)) (c2 - (c2 - 2)) (c3 - (c3 - 2)) (c4 - (c4 - 2)) (c5 - (c5 - 2)) (c6 - (c6 - 2)) (c7 - (c7 - 2)) (c8 - (c8 - 2))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    mcb_iff, mc_cap]

lemma mcf_ite (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ) :
    (bif mcf c0 c1 c2 c3 c4 c5 c6 c7 c8 then 1 else 0 : ℕ) = if mc c0 c1 c2 c3 c4 c5 c6 c7 c8 then 1 else 0 := by
  by_cases h : mc c0 c1 c2 c3 c4 c5 c6 c7 c8
  · simp only [if_pos h, (mcf_iff c0 c1 c2 c3 c4 c5 c6 c7 c8).2 h, cond_true]
  · have hb : mcf c0 c1 c2 c3 c4 c5 c6 c7 c8 = false := by
      cases hm : mcf c0 c1 c2 c3 c4 c5 c6 c7 c8
      · rfl
      · exact absurd ((mcf_iff c0 c1 c2 c3 c4 c5 c6 c7 c8).1 hm) h
    simp only [if_neg h, hb, cond_false]

lemma card_lt (N m : ℕ) (hm : m ≤ N) :
    (Finset.univ.filter (fun j : Fin N => j.val < m)).card = m := by
  rw [← Finset.card_range m]
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simpa using hj
  · intro j1 _ j2 _ h
    exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_range] at hb
    exact ⟨⟨b, by omega⟩, by simp [hb], rfl⟩

/-- The number of entries of s below v. -/
def cnt {N : ℕ} (s : Fin N → Fin 9) (v : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => (s j).val < v)).card

lemma mono_iff {N : ℕ} (s : Fin N → Fin 9) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) (v : ℕ)
    (i : Fin N) : (s i).val < v ↔ i.val < cnt s v := by
  unfold cnt
  have hi := i.is_lt
  constructor
  · intro h
    have hsub : Finset.univ.filter (fun j : Fin N => j.val < i.val + 1) ⊆
        Finset.univ.filter (fun j : Fin N => (s j).val < v) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have := hs j i (by rw [Fin.le_iff_val_le_val]; omega)
      rw [Fin.le_iff_val_le_val] at this
      omega
    have := Finset.card_le_card hsub
    rw [card_lt N (i.val + 1) (by omega)] at this
    omega
  · intro h
    by_contra hc
    have hsub : Finset.univ.filter (fun j : Fin N => (s j).val < v) ⊆
        Finset.univ.filter (fun j : Fin N => j.val < i.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hji
      have := hs i j (by rw [Fin.le_iff_val_le_val]; omega)
      rw [Fin.le_iff_val_le_val] at this
      omega
    have := Finset.card_le_card hsub
    rw [card_lt N i.val (by omega)] at this
    omega

lemma cnt_mono {N : ℕ} (s : Fin N → Fin 9) (v w : ℕ) (h : v ≤ w) : cnt s v ≤ cnt s w := by
  unfold cnt
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

lemma cnt_le {N : ℕ} (s : Fin N → Fin 9) (v : ℕ) : cnt s v ≤ N := by
  unfold cnt
  have h := Finset.card_filter_le Finset.univ (fun j : Fin N => (s j).val < v)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- A nondecreasing arrangement is the step arrangement of its counts. -/
lemma st_eq {N : ℕ} (s : Fin N → Fin 9) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) :
    st N (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) (cnt s 7 - cnt s 6) (cnt s 8 - cnt s 7) = s := by
  funext i
  have h1 := mono_iff s hs 1 i
  have h2 := mono_iff s hs 2 i
  have h3 := mono_iff s hs 3 i
  have h4 := mono_iff s hs 4 i
  have h5 := mono_iff s hs 5 i
  have h6 := mono_iff s hs 6 i
  have h7 := mono_iff s hs 7 i
  have h8 := mono_iff s hs 8 i
  have m1 := cnt_mono s 1 2 (by norm_num)
  have m2 := cnt_mono s 2 3 (by norm_num)
  have m3 := cnt_mono s 3 4 (by norm_num)
  have m4 := cnt_mono s 4 5 (by norm_num)
  have m5 := cnt_mono s 5 6 (by norm_num)
  have m6 := cnt_mono s 6 7 (by norm_num)
  have m7 := cnt_mono s 7 8 (by norm_num)
  have hlt := (s i).is_lt
  apply Fin.ext
  rw [st_val]
  have := sv_spec (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) (cnt s 7 - cnt s 6) (cnt s 8 - cnt s 7) i.val
  omega

lemma st_mono (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) :
    ∀ i j : Fin N, i ≤ j → st N c0 c1 c2 c3 c4 c5 c6 c7 i ≤ st N c0 c1 c2 c3 c4 c5 c6 c7 j := by
  intro i j hij
  rw [Fin.le_iff_val_le_val] at hij ⊢
  rw [st_val, st_val]
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 i.val with si | si | si | si | si | si | si | si | si <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 j.val with sj | sj | sj | sj | sj | sj | sj | sj | sj <;>
  omega

lemma cnt_st_aux (N c0 c1 c2 c3 c4 c5 c6 c7 v t : ℕ) (ht : t ≤ N)
    (h : ∀ j : Fin N, (st N c0 c1 c2 c3 c4 c5 c6 c7 j).val < v ↔ j.val < t) :
    cnt (st N c0 c1 c2 c3 c4 c5 c6 c7) v = t := by
  unfold cnt
  rw [Finset.filter_congr (fun j _ => h j)]
  exact card_lt N t ht

lemma card_st (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N) :
    cnt (st N c0 c1 c2 c3 c4 c5 c6 c7) 1 = c0 ∧
    cnt (st N c0 c1 c2 c3 c4 c5 c6 c7) 2 = c0 + c1 ∧
    cnt (st N c0 c1 c2 c3 c4 c5 c6 c7) 3 = c0 + c1 + c2 ∧
    cnt (st N c0 c1 c2 c3 c4 c5 c6 c7) 4 = c0 + c1 + c2 + c3 ∧
    cnt (st N c0 c1 c2 c3 c4 c5 c6 c7) 5 = c0 + c1 + c2 + c3 + c4 ∧
    cnt (st N c0 c1 c2 c3 c4 c5 c6 c7) 6 = c0 + c1 + c2 + c3 + c4 + c5 ∧
    cnt (st N c0 c1 c2 c3 c4 c5 c6 c7) 7 = c0 + c1 + c2 + c3 + c4 + c5 + c6 ∧
    cnt (st N c0 c1 c2 c3 c4 c5 c6 c7) 8 = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
  refine ⟨cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 c7 1 (c0) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 c7 2 (c0 + c1) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 c7 3 (c0 + c1 + c2) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 c7 4 (c0 + c1 + c2 + c3) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 c7 5 (c0 + c1 + c2 + c3 + c4) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 c7 6 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 c7 7 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 c7 8 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega) ?_⟩
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 c7 j.val
    omega

/-- Position i of the step arrangement is the sum mod 9 of two others. -/
abbrev Wit (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (i : Fin N) : Prop :=
  ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
    ((st N c0 c1 c2 c3 c4 c5 c6 c7 i) : ℕ) =
      (((st N c0 c1 c2 c3 c4 c5 c6 c7 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 c7 k) : ℕ)) % 9

lemma P_at (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 c7 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 c7 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 c7 k) : ℕ)) % 9)
    (p : ℕ) (hp : p < N) :
    ∃ x y : ℕ, x < N ∧ y < N ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y ∧
      sv c0 c1 c2 c3 c4 c5 c6 c7 p = (sv c0 c1 c2 c3 c4 c5 c6 c7 x + sv c0 c1 c2 c3 c4 c5 c6 c7 y) % 9 := by
  obtain ⟨j, k, hj, hk, hjk, he⟩ := h ⟨p, hp⟩
  exact ⟨j.val, k.val, j.is_lt, k.is_lt, fun e => hj (Fin.ext e), fun e => hk (Fin.ext e),
    fun e => hjk (Fin.ext e), he⟩

set_option maxHeartbeats 1000000 in
lemma pm0 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 c7 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 c7 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 c7 k) : ℕ)) % 9)
    (hp : 0 < c0) :
    3 ≤ c0 ∨ (0 < c1 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) ∨ (0 < c2 ∧ 0 < c7) ∨ (0 < c3 ∧ 0 < c6) ∨ (0 < c4 ∧ 0 < c5) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 c7 h (0) (by omega)
  have e1 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 x with sx | sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 y with sy | sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm1 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 c7 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 c7 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 c7 k) : ℕ)) % 9)
    (hp : 0 < c1) :
    (2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) ∨ (0 < c3 ∧ 0 < c7) ∨ (0 < c4 ∧ 0 < c6) ∨ 2 ≤ c5 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 c7 h (c0) (by omega)
  have e1 := sv1 c0 c1 c2 c3 c4 c5 c6 c7 (c0) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 x with sx | sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 y with sy | sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm2 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 c7 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 c7 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 c7 k) : ℕ)) % 9)
    (hp : 0 < c2) :
    (2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) ∨ (0 < c4 ∧ 0 < c7) ∨ (0 < c5 ∧ 0 < c6) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 c7 h (c0 + c1) (by omega)
  have e1 := sv2 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 x with sx | sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 y with sy | sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm3 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 c7 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 c7 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 c7 k) : ℕ)) % 9)
    (hp : 0 < c3) :
    (2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ (0 < c4 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) ∨ (0 < c5 ∧ 0 < c7) ∨ 2 ≤ c6 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 c7 h (c0 + c1 + c2) (by omega)
  have e1 := sv3 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 x with sx | sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 y with sy | sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm4 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 c7 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 c7 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 c7 k) : ℕ)) % 9)
    (hp : 0 < c4) :
    (2 ≤ c4 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2 ∨ (0 < c5 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) ∨ (0 < c6 ∧ 0 < c7) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 c7 h (c0 + c1 + c2 + c3) (by omega)
  have e1 := sv4 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 x with sx | sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 y with sy | sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm5 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 c7 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 c7 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 c7 k) : ℕ)) % 9)
    (hp : 0 < c5) :
    (2 ≤ c5 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c4) ∨ (0 < c2 ∧ 0 < c3) ∨ (0 < c6 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) ∨ 2 ≤ c7 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 c7 h (c0 + c1 + c2 + c3 + c4) (by omega)
  have e1 := sv5 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 x with sx | sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 y with sy | sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm6 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 c7 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 c7 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 c7 k) : ℕ)) % 9)
    (hp : 0 < c6) :
    (2 ≤ c6 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c5) ∨ (0 < c2 ∧ 0 < c4) ∨ 2 ≤ c3 ∨ (0 < c7 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 c7 h (c0 + c1 + c2 + c3 + c4 + c5) (by omega)
  have e1 := sv6 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 x with sx | sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 y with sy | sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm7 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 c7 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 c7 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 c7 k) : ℕ)) % 9)
    (hp : 0 < c7) :
    (2 ≤ c7 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c6) ∨ (0 < c2 ∧ 0 < c5) ∨ (0 < c3 ∧ 0 < c4) ∨ 2 ≤ N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 c7 h (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega)
  have e1 := sv7 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 x with sx | sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 y with sy | sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm8 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 c7 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 c7 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 c7 k) : ℕ)) % 9)
    (hp : 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) :
    (2 ≤ N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c7) ∨ (0 < c2 ∧ 0 < c6) ∨ (0 < c3 ∧ 0 < c5) ∨ 2 ≤ c4 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 c7 h (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega)
  have e1 := sv8 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 x with sx | sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 c7 y with sy | sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

lemma P_imp_mc (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 c7 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 c7 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 c7 k) : ℕ)) % 9) :
    mc c0 c1 c2 c3 c4 c5 c6 c7 (N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) := by
  unfold mc k0 k1 k2 k3 k4 k5 k6 k7 k8
  exact ⟨fun hp => pm0 N c0 c1 c2 c3 c4 c5 c6 c7 hle h hp,
    fun hp => pm1 N c0 c1 c2 c3 c4 c5 c6 c7 hle h hp,
    fun hp => pm2 N c0 c1 c2 c3 c4 c5 c6 c7 hle h hp,
    fun hp => pm3 N c0 c1 c2 c3 c4 c5 c6 c7 hle h hp,
    fun hp => pm4 N c0 c1 c2 c3 c4 c5 c6 c7 hle h hp,
    fun hp => pm5 N c0 c1 c2 c3 c4 c5 c6 c7 hle h hp,
    fun hp => pm6 N c0 c1 c2 c3 c4 c5 c6 c7 hle h hp,
    fun hp => pm7 N c0 c1 c2 c3 c4 c5 c6 c7 hle h hp,
    fun hp => pm8 N c0 c1 c2 c3 c4 c5 c6 c7 hle h hp⟩

lemma wit (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (i : Fin N) (p q : ℕ) (hp : p < N) (hq : q < N)
    (hpi : p ≠ i.val) (hqi : q ≠ i.val) (hpq : p ≠ q)
    (hv : sv c0 c1 c2 c3 c4 c5 c6 c7 i.val = (sv c0 c1 c2 c3 c4 c5 c6 c7 p + sv c0 c1 c2 c3 c4 c5 c6 c7 q) % 9) :
    Wit N c0 c1 c2 c3 c4 c5 c6 c7 i :=
  ⟨⟨p, hp⟩, ⟨q, hq⟩, fun e => hpi (congrArg Fin.val e), fun e => hqi (congrArg Fin.val e),
    fun e => hpq (congrArg Fin.val e), hv⟩

lemma blk0 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N) (i : Fin N)
    (b1 : i.val < c0)
    (hk : 3 ≤ c0 ∨ (0 < c1 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) ∨ (0 < c2 ∧ 0 < c7) ∨ (0 < c3 ∧ 0 < c6) ∨ (0 < c4 ∧ 0 < c5)) :
    Wit N c0 c1 c2 c3 c4 c5 c6 c7 i := by
  have hi := i.is_lt
  have e1 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (i.val) (by omega)
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val) with h0 | h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (1) (2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (1) (by omega)
          have e3 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (2) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (2) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (1) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 c7 (c0) (by omega) (by omega)
        have e3 := sv8 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1) (by omega) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        omega)

lemma blk1 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N) (i : Fin N)
    (b0 : c0 ≤ i.val) (b1 : i.val < c0 + c1)
    (hk : (2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) ∨ (0 < c3 ∧ 0 < c7) ∨ (0 < c4 ∧ 0 < c6) ∨ 2 ≤ c5) :
    Wit N c0 c1 c2 c3 c4 c5 c6 c7 i := by
  have hi := i.is_lt
  have e1 := sv1 c0 c1 c2 c3 c4 c5 c6 c7 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = c0 ∨ c0 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv1 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv1 c0 c1 c2 c3 c4 c5 c6 c7 (c0) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1) (by omega) (by omega)
        have e3 := sv8 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv5 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega)
        omega)

lemma blk2 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N) (i : Fin N)
    (b0 : c0 + c1 ≤ i.val) (b1 : i.val < c0 + c1 + c2)
    (hk : (2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) ∨ (0 < c4 ∧ 0 < c7) ∨ (0 < c5 ∧ 0 < c6)) :
    Wit N c0 c1 c2 c3 c4 c5 c6 c7 i := by
  have hi := i.is_lt
  have e1 := sv2 c0 c1 c2 c3 c4 c5 c6 c7 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = c0 + c1 ∨ c0 + c1 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv2 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv2 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0) (c0 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 c7 (c0) (by omega) (by omega)
        have e3 := sv1 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + 1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv8 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv5 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        omega)

lemma blk3 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3)
    (hk : (2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ (0 < c4 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) ∨ (0 < c5 ∧ 0 < c7) ∨ 2 ≤ c6) :
    Wit N c0 c1 c2 c3 c4 c5 c6 c7 i := by
  have hi := i.is_lt
  have e1 := sv3 c0 c1 c2 c3 c4 c5 c6 c7 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 ∨ c0 + c1 + c2 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1 + c2 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv3 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv3 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0) (c0 + c1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 c7 (c0) (by omega) (by omega)
        have e3 := sv2 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv8 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv5 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3 + c4 + c5) (c0 + c1 + c2 + c3 + c4 + c5 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv6 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + 1) (by omega) (by omega)
        omega)

lemma blk4 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3 + c4)
    (hk : (2 ≤ c4 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2 ∨ (0 < c5 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) ∨ (0 < c6 ∧ 0 < c7)) :
    Wit N c0 c1 c2 c3 c4 c5 c6 c7 i := by
  have hi := i.is_lt
  have e1 := sv4 c0 c1 c2 c3 c4 c5 c6 c7 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 ∨ c0 + c1 + c2 + c3 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1 + c2 + c3 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv4 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv4 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 c7 (c0) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1) (c0 + c1 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1) (by omega) (by omega)
        have e3 := sv2 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + 1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv5 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        have e3 := sv8 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3 + c4 + c5) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv6 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega)
        omega)

lemma blk5 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 + c4 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3 + c4 + c5)
    (hk : (2 ≤ c5 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c4) ∨ (0 < c2 ∧ 0 < c3) ∨ (0 < c6 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) ∨ 2 ≤ c7) :
    Wit N c0 c1 c2 c3 c4 c5 c6 c7 i := by
  have hi := i.is_lt
  have e1 := sv5 c0 c1 c2 c3 c4 c5 c6 c7 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 + c4 ∨ c0 + c1 + c2 + c3 + c4 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 c7 (c0) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3 + c4 + c5) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv6 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        have e3 := sv8 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3 + c4 + c5 + c6) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv7 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + 1) (by omega) (by omega)
        omega)

lemma blk6 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 + c4 + c5 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3 + c4 + c5 + c6)
    (hk : (2 ≤ c6 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c5) ∨ (0 < c2 ∧ 0 < c4) ∨ 2 ≤ c3 ∨ (0 < c7 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7))) :
    Wit N c0 c1 c2 c3 c4 c5 c6 c7 i := by
  have hi := i.is_lt
  have e1 := sv6 c0 c1 c2 c3 c4 c5 c6 c7 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 + c4 + c5 ∨ c0 + c1 + c2 + c3 + c4 + c5 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1 + c2 + c3 + c4 + c5 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 c7 (c0) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2) (c0 + c1 + c2 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + 1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3 + c4 + c5 + c6) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv7 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega)
        have e3 := sv8 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega)
        omega)

lemma blk7 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)
    (hk : (2 ≤ c7 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c6) ∨ (0 < c2 ∧ 0 < c5) ∨ (0 < c3 ∧ 0 < c4) ∨ 2 ≤ N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) :
    Wit N c0 c1 c2 c3 c4 c5 c6 c7 i := by
  have hi := i.is_lt
  have e1 := sv7 c0 c1 c2 c3 c4 c5 c6 c7 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 + c4 + c5 + c6 ∨ c0 + c1 + c2 + c3 + c4 + c5 + c6 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 c7 (c0) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv8 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega)
        have e3 := sv8 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + 1) (by omega)
        omega)

lemma blk8 (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ i.val)
    (hk : (2 ≤ N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c7) ∨ (0 < c2 ∧ 0 < c6) ∨ (0 < c3 ∧ 0 < c5) ∨ 2 ≤ c4) :
    Wit N c0 c1 c2 c3 c4 c5 c6 c7 i := by
  have hi := i.is_lt
  have e1 := sv8 c0 c1 c2 c3 c4 c5 c6 c7 (i.val) (by omega)
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ∨ c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv8 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + 1) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (0) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 c7 (0) (by omega)
          have e3 := sv8 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 c7 (c0) (by omega) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 c7 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 c5 c6 c7 (c0 + c1 + c2 + c3 + 1) (by omega) (by omega)
        omega)

lemma mc_imp_P (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N)
    (hc : mc c0 c1 c2 c3 c4 c5 c6 c7 (N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7))) : ∀ i : Fin N, Wit N c0 c1 c2 c3 c4 c5 c6 c7 i := by
  intro i
  have hi := i.is_lt
  unfold mc k0 k1 k2 k3 k4 k5 k6 k7 k8 at hc
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  by_cases h1 : i.val < c0
  · exact blk0 N c0 c1 c2 c3 c4 c5 c6 c7 hle i h1 (q0 (by omega))
  · by_cases h2 : i.val < c0 + c1
    · exact blk1 N c0 c1 c2 c3 c4 c5 c6 c7 hle i (by omega) h2 (q1 (by omega))
    · by_cases h3 : i.val < c0 + c1 + c2
      · exact blk2 N c0 c1 c2 c3 c4 c5 c6 c7 hle i (by omega) h3 (q2 (by omega))
      · by_cases h4 : i.val < c0 + c1 + c2 + c3
        · exact blk3 N c0 c1 c2 c3 c4 c5 c6 c7 hle i (by omega) h4 (q3 (by omega))
        · by_cases h5 : i.val < c0 + c1 + c2 + c3 + c4
          · exact blk4 N c0 c1 c2 c3 c4 c5 c6 c7 hle i (by omega) h5 (q4 (by omega))
          · by_cases h6 : i.val < c0 + c1 + c2 + c3 + c4 + c5
            · exact blk5 N c0 c1 c2 c3 c4 c5 c6 c7 hle i (by omega) h6 (q5 (by omega))
            · by_cases h7 : i.val < c0 + c1 + c2 + c3 + c4 + c5 + c6
              · exact blk6 N c0 c1 c2 c3 c4 c5 c6 c7 hle i (by omega) h7 (q6 (by omega))
              · by_cases h8 : i.val < c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7
                · exact blk7 N c0 c1 c2 c3 c4 c5 c6 c7 hle i (by omega) h8 (q7 (by omega))
                · exact blk8 N c0 c1 c2 c3 c4 c5 c6 c7 hle i (by omega) (q8 (by omega))

section counting

variable (R : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
  [∀ x0 x1 x2 x3 x4 x5 x6 x7 x8, Decidable (R x0 x1 x2 x3 x4 x5 x6 x7 x8)]

/-- The count vectors of sum N satisfying R (the last count is N minus the others). -/
def V (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1)).filter
    (fun c => c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2.1 + c.2.2.2.2.2.2.2 ≤ N ∧
      R c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2.1 + c.2.2.2.2.2.2.2)))

lemma mem_V (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) :
    (c0, c1, c2, c3, c4, c5, c6, c7) ∈ V R N ↔
      c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N ∧ R c0 c1 c2 c3 c4 c5 c6 c7 (N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) := by
  simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h1, h2⟩

lemma V_split (Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ x0 x1 x2 x3 x4 x5 x6 x7 x8, Decidable (Q x0 x1 x2 x3 x4 x5 x6 x7 x8)] (N : ℕ) :
    (V R N).card = (V (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => R x0 x1 x2 x3 x4 x5 x6 x7 x8 ∧ Q x0 x1 x2 x3 x4 x5 x6 x7 x8) N).card +
      (V (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => R x0 x1 x2 x3 x4 x5 x6 x7 x8 ∧ ¬ Q x0 x1 x2 x3 x4 x5 x6 x7 x8) N).card := by
  have h := Finset.card_filter_add_card_filter_not (s := V R N)
    (fun c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2.1 + c.2.2.2.2.2.2.2)))
  have e1 : (V R N).filter (fun c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2.1 + c.2.2.2.2.2.2.2))) =
      V (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => R x0 x1 x2 x3 x4 x5 x6 x7 x8 ∧ Q x0 x1 x2 x3 x4 x5 x6 x7 x8) N := by
    ext ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    simp only [Finset.mem_filter, mem_V]
    tauto
  have e2 : (V R N).filter (fun c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      ¬ Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2.1 + c.2.2.2.2.2.2.2))) =
      V (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => R x0 x1 x2 x3 x4 x5 x6 x7 x8 ∧ ¬ Q x0 x1 x2 x3 x4 x5 x6 x7 x8) N := by
    ext ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    simp only [Finset.mem_filter, mem_V]
    tauto
  rw [e1, e2] at h
  omega

lemma shift0 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, K ≤ c0 → (R (c0 + 1) c1 c2 c3 c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c0 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c0 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c0 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c0 ≤ K) (N + 1)).card :=
    V_split R (fun c0 _ _ _ _ _ _ _ _ => c0 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c0 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c0 < K) N).card :=
    V_split R (fun c0 _ _ _ _ _ _ _ _ => c0 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c0 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c0 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1 - 1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2))
      (fun c => (c.1 + 1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c0 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N - ((c0 - 1) + c1 + c2 + c3 + c4 + c5 + c6 + c7) := by omega
      rw [e] at hr
      have hr2 : R (c0 - 1 + 1) c1 c2 c3 c4 c5 c6 c7 (N - ((c0 - 1) + c1 + c2 + c3 + c4 + c5 + c6 + c7)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N (c0 - 1) c1 c2 c3 c4 c5 c6 c7).2
        ⟨by omega, (hR (c0 - 1) c1 c2 c3 c4 c5 c6 c7 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N + 1 - ((c0 + 1) + c1 + c2 + c3 + c4 + c5 + c6 + c7) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) (c0 + 1) c1 c2 c3 c4 c5 c6 c7).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 c7 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0 - 1 + 1, c1, c2, c3, c4, c5, c6, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.sub_add_cancel (show 1 ≤ c0 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      show (c0 + 1 - 1, c1, c2, c3, c4, c5, c6, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.add_sub_cancel]
  omega

lemma shift1 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, K ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c1 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c1 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c1 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c1 ≤ K) (N + 1)).card :=
    V_split R (fun _ c1 _ _ _ _ _ _ _ => c1 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c1 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c1 < K) N).card :=
    V_split R (fun _ c1 _ _ _ _ _ _ _ => c1 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c1 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c1 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1 - 1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1 + 1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c1 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N - (c0 + (c1 - 1) + c2 + c3 + c4 + c5 + c6 + c7) := by omega
      rw [e] at hr
      have hr2 : R c0 (c1 - 1 + 1) c2 c3 c4 c5 c6 c7 (N - (c0 + (c1 - 1) + c2 + c3 + c4 + c5 + c6 + c7)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 (c1 - 1) c2 c3 c4 c5 c6 c7).2
        ⟨by omega, (hR c0 (c1 - 1) c2 c3 c4 c5 c6 c7 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N + 1 - (c0 + (c1 + 1) + c2 + c3 + c4 + c5 + c6 + c7) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 (c1 + 1) c2 c3 c4 c5 c6 c7).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 c7 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1 - 1 + 1, c2, c3, c4, c5, c6, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.sub_add_cancel (show 1 ≤ c1 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      show (c0, c1 + 1 - 1, c2, c3, c4, c5, c6, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.add_sub_cancel]
  omega

lemma shift2 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, K ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c2 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c2 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c2 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c2 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ c2 _ _ _ _ _ _ => c2 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c2 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c2 < K) N).card :=
    V_split R (fun _ _ c2 _ _ _ _ _ _ => c2 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c2 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c2 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1 - 1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1 + 1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c2 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N - (c0 + c1 + (c2 - 1) + c3 + c4 + c5 + c6 + c7) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 (c2 - 1 + 1) c3 c4 c5 c6 c7 (N - (c0 + c1 + (c2 - 1) + c3 + c4 + c5 + c6 + c7)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 (c2 - 1) c3 c4 c5 c6 c7).2
        ⟨by omega, (hR c0 c1 (c2 - 1) c3 c4 c5 c6 c7 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N + 1 - (c0 + c1 + (c2 + 1) + c3 + c4 + c5 + c6 + c7) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 (c2 + 1) c3 c4 c5 c6 c7).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 c7 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2 - 1 + 1, c3, c4, c5, c6, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.sub_add_cancel (show 1 ≤ c2 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      show (c0, c1, c2 + 1 - 1, c3, c4, c5, c6, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.add_sub_cancel]
  omega

lemma shift3 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, K ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c3 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c3 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c3 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c3 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ c3 _ _ _ _ _ => c3 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c3 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c3 < K) N).card :=
    V_split R (fun _ _ _ c3 _ _ _ _ _ => c3 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c3 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c3 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1 - 1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1 + 1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c3 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N - (c0 + c1 + c2 + (c3 - 1) + c4 + c5 + c6 + c7) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 (c3 - 1 + 1) c4 c5 c6 c7 (N - (c0 + c1 + c2 + (c3 - 1) + c4 + c5 + c6 + c7)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 (c3 - 1) c4 c5 c6 c7).2
        ⟨by omega, (hR c0 c1 c2 (c3 - 1) c4 c5 c6 c7 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N + 1 - (c0 + c1 + c2 + (c3 + 1) + c4 + c5 + c6 + c7) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 (c3 + 1) c4 c5 c6 c7).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 c7 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3 - 1 + 1, c4, c5, c6, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.sub_add_cancel (show 1 ≤ c3 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      show (c0, c1, c2, c3 + 1 - 1, c4, c5, c6, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.add_sub_cancel]
  omega

lemma shift4 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, K ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c4 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c4 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c4 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c4 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ c4 _ _ _ _ => c4 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c4 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c4 < K) N).card :=
    V_split R (fun _ _ _ _ c4 _ _ _ _ => c4 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c4 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c4 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1 - 1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1 + 1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c4 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N - (c0 + c1 + c2 + c3 + (c4 - 1) + c5 + c6 + c7) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 c3 (c4 - 1 + 1) c5 c6 c7 (N - (c0 + c1 + c2 + c3 + (c4 - 1) + c5 + c6 + c7)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 c3 (c4 - 1) c5 c6 c7).2
        ⟨by omega, (hR c0 c1 c2 c3 (c4 - 1) c5 c6 c7 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N + 1 - (c0 + c1 + c2 + c3 + (c4 + 1) + c5 + c6 + c7) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 c3 (c4 + 1) c5 c6 c7).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 c7 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3, c4 - 1 + 1, c5, c6, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.sub_add_cancel (show 1 ≤ c4 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      show (c0, c1, c2, c3, c4 + 1 - 1, c5, c6, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.add_sub_cancel]
  omega

lemma shift5 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, K ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c5 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c5 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c5 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c5 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ _ c5 _ _ _ => c5 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c5 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c5 < K) N).card :=
    V_split R (fun _ _ _ _ _ c5 _ _ _ => c5 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c5 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c5 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1 - 1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1 + 1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c5 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N - (c0 + c1 + c2 + c3 + c4 + (c5 - 1) + c6 + c7) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 c3 c4 (c5 - 1 + 1) c6 c7 (N - (c0 + c1 + c2 + c3 + c4 + (c5 - 1) + c6 + c7)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 c3 c4 (c5 - 1) c6 c7).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 (c5 - 1) c6 c7 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N + 1 - (c0 + c1 + c2 + c3 + c4 + (c5 + 1) + c6 + c7) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 c3 c4 (c5 + 1) c6 c7).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 c7 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3, c4, c5 - 1 + 1, c6, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.sub_add_cancel (show 1 ≤ c5 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      show (c0, c1, c2, c3, c4, c5 + 1 - 1, c6, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.add_sub_cancel]
  omega

lemma shift6 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, K ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c6 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c6 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c6 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c6 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ _ _ c6 _ _ => c6 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c6 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c6 < K) N).card :=
    V_split R (fun _ _ _ _ _ _ c6 _ _ => c6 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c6 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c6 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1 - 1, c.2.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1 + 1, c.2.2.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c6 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N - (c0 + c1 + c2 + c3 + c4 + c5 + (c6 - 1) + c7) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 c3 c4 c5 (c6 - 1 + 1) c7 (N - (c0 + c1 + c2 + c3 + c4 + c5 + (c6 - 1) + c7)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 c3 c4 c5 (c6 - 1) c7).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 (c6 - 1) c7 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + (c6 + 1) + c7) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 c3 c4 c5 (c6 + 1) c7).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 c7 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3, c4, c5, c6 - 1 + 1, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.sub_add_cancel (show 1 ≤ c6 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      show (c0, c1, c2, c3, c4, c5, c6 + 1 - 1, c7) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.add_sub_cancel]
  omega

lemma shift7 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, K ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c7 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c7 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c7 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c7 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ _ _ _ c7 _ => c7 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c7 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c7 < K) N).card :=
    V_split R (fun _ _ _ _ _ _ _ c7 _ => c7 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c7 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c7 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2 - 1))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2 + 1))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c7 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + (c7 - 1)) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 c3 c4 c5 c6 (c7 - 1 + 1) (N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + (c7 - 1))) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 c3 c4 c5 c6 (c7 - 1)).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 (c7 - 1) _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + (c7 + 1)) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 c3 c4 c5 c6 (c7 + 1)).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 c7 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3, c4, c5, c6, c7 - 1 + 1) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.sub_add_cancel (show 1 ≤ c7 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
      show (c0, c1, c2, c3, c4, c5, c6, c7 + 1 - 1) = (c0, c1, c2, c3, c4, c5, c6, c7)
      rw [Nat.add_sub_cancel]
  omega

lemma shift8 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, K ≤ c8 → (R c0 c1 c2 c3 c4 c5 c6 c7 (c8 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c8 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c8 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c8 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c8 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ _ _ _ _ c8 => c8 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c8 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c8 < K) N).card :=
    V_split R (fun _ _ _ _ _ _ _ _ c8 => c8 < K) N
  have C : V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c8 ≤ K) (N + 1) =
      V (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ ¬ c8 < K) N := by
    ext ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    rw [mem_V, mem_V]
    constructor
    · rintro ⟨hle, hr, hk⟩
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) + 1 := by omega
      rw [e] at hr
      exact ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 c7 _ (by omega)).1 hr, by omega⟩
    · rintro ⟨hle, hr, hk⟩
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) = N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) + 1 := by omega
      rw [e]
      exact ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 c7 _ (by omega)).2 hr, by omega⟩
  rw [C] at A
  omega

/-- No vector of large sum when every coordinate is bounded. -/
lemma bdd (b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, R c0 c1 c2 c3 c4 c5 c6 c7 c8 →
      c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4 ∧ c5 ≤ b5 ∧ c6 ≤ b6 ∧ c7 ≤ b7 ∧ c8 ≤ b8)
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 < N) : (V R N).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
  rw [mem_V] at h
  have := hb _ _ _ _ _ _ _ _ _ h.2
  omega

lemma lev8 (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, R c0 c1 c2 c3 c4 c5 c6 c7 c8 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4 ∧ c5 ≤ b5 ∧ c6 ≤ b6 ∧ c7 ≤ b7)
    (h8 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c8 → (R c0 c1 c2 c3 c4 c5 c6 c7 (c8 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + 2 ≤ N) :
    (V R (N + 1)).card =
      (V R N).card := by
  have s0 := shift8 R 2 h8 N
  have z1 := bdd (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c8 ≤ 2) b0 b1 b2 b3 b4 b5 b6 b7 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (N + 1) (by omega)
  have z2 := bdd (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c8 < 2) b0 b1 b2 b3 b4 b5 b6 b7 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    N (by omega)
  omega

lemma lev7 (b0 b1 b2 b3 b4 b5 b6 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, R c0 c1 c2 c3 c4 c5 c6 c7 c8 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4 ∧ c5 ≤ b5 ∧ c6 ≤ b6)
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h8 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c8 → (R c0 c1 c2 c3 c4 c5 c6 c7 (c8 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + b5 + b6 + 3 ≤ N) :
    (V R (N + 2)).card + (V R N).card =
      2 * (V R (N + 1)).card := by
  have s0 := shift7 R 2 h7 N
  have s1 := shift7 R 2 h7 (N + 1)
  have z1 := lev8 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c7 ≤ 2) b0 b1 b2 b3 b4 b5 b6 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (N + 1) (by omega)
  have z2 := lev8 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c7 < 2) b0 b1 b2 b3 b4 b5 b6 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 z1
  omega

lemma lev6 (b0 b1 b2 b3 b4 b5 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, R c0 c1 c2 c3 c4 c5 c6 c7 c8 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4 ∧ c5 ≤ b5)
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h8 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c8 → (R c0 c1 c2 c3 c4 c5 c6 c7 (c8 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + b5 + 4 ≤ N) :
    (V R (N + 3)).card + 3 * (V R (N + 1)).card =
      3 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift6 R 2 h6 N
  have s1 := shift6 R 2 h6 (N + 1)
  have s2 := shift6 R 2 h6 (N + 2)
  have z1 := lev7 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c6 ≤ 2) b0 b1 b2 b3 b4 b5 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (N + 1) (by omega)
  have z2 := lev7 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c6 < 2) b0 b1 b2 b3 b4 b5 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 z1
  omega

lemma lev5 (b0 b1 b2 b3 b4 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, R c0 c1 c2 c3 c4 c5 c6 c7 c8 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4)
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h8 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c8 → (R c0 c1 c2 c3 c4 c5 c6 c7 (c8 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + 5 ≤ N) :
    (V R (N + 4)).card + 6 * (V R (N + 2)).card + (V R N).card =
      4 * (V R (N + 3)).card + 4 * (V R (N + 1)).card := by
  have s0 := shift5 R 2 h5 N
  have s1 := shift5 R 2 h5 (N + 1)
  have s2 := shift5 R 2 h5 (N + 2)
  have s3 := shift5 R 2 h5 (N + 3)
  have z1 := lev6 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c5 ≤ 2) b0 b1 b2 b3 b4 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (N + 1) (by omega)
  have z2 := lev6 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c5 < 2) b0 b1 b2 b3 b4 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 z1
  omega

lemma lev4 (b0 b1 b2 b3 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, R c0 c1 c2 c3 c4 c5 c6 c7 c8 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3)
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h8 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c8 → (R c0 c1 c2 c3 c4 c5 c6 c7 (c8 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + 6 ≤ N) :
    (V R (N + 5)).card + 10 * (V R (N + 3)).card + 5 * (V R (N + 1)).card =
      5 * (V R (N + 4)).card + 10 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift4 R 2 h4 N
  have s1 := shift4 R 2 h4 (N + 1)
  have s2 := shift4 R 2 h4 (N + 2)
  have s3 := shift4 R 2 h4 (N + 3)
  have s4 := shift4 R 2 h4 (N + 4)
  have z1 := lev5 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c4 ≤ 2) b0 b1 b2 b3 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (N + 1) (by omega)
  have z2 := lev5 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c4 < 2) b0 b1 b2 b3 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 z1
  omega

lemma lev3 (b0 b1 b2 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, R c0 c1 c2 c3 c4 c5 c6 c7 c8 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2)
    (h3 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h8 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c8 → (R c0 c1 c2 c3 c4 c5 c6 c7 (c8 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (N : ℕ) (hN : b0 + b1 + b2 + 7 ≤ N) :
    (V R (N + 6)).card + 15 * (V R (N + 4)).card + 15 * (V R (N + 2)).card + (V R N).card =
      6 * (V R (N + 5)).card + 20 * (V R (N + 3)).card + 6 * (V R (N + 1)).card := by
  have s0 := shift3 R 2 h3 N
  have s1 := shift3 R 2 h3 (N + 1)
  have s2 := shift3 R 2 h3 (N + 2)
  have s3 := shift3 R 2 h3 (N + 3)
  have s4 := shift3 R 2 h3 (N + 4)
  have s5 := shift3 R 2 h3 (N + 5)
  have z1 := lev4 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c3 ≤ 2) b0 b1 b2 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (N + 1) (by omega)
  have z2 := lev4 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c3 < 2) b0 b1 b2 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 z1
  omega

lemma lev2 (b0 b1 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, R c0 c1 c2 c3 c4 c5 c6 c7 c8 → c0 ≤ b0 ∧ c1 ≤ b1)
    (h2 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h3 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h8 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c8 → (R c0 c1 c2 c3 c4 c5 c6 c7 (c8 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (N : ℕ) (hN : b0 + b1 + 8 ≤ N) :
    (V R (N + 7)).card + 21 * (V R (N + 5)).card + 35 * (V R (N + 3)).card + 7 * (V R (N + 1)).card =
      7 * (V R (N + 6)).card + 35 * (V R (N + 4)).card + 21 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift2 R 2 h2 N
  have s1 := shift2 R 2 h2 (N + 1)
  have s2 := shift2 R 2 h2 (N + 2)
  have s3 := shift2 R 2 h2 (N + 3)
  have s4 := shift2 R 2 h2 (N + 4)
  have s5 := shift2 R 2 h2 (N + 5)
  have s6 := shift2 R 2 h2 (N + 6)
  have z1 := lev3 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c2 ≤ 2) b0 b1 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (N + 1) (by omega)
  have z2 := lev3 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c2 < 2) b0 b1 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 z1
  omega

lemma lev1 (b0 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, R c0 c1 c2 c3 c4 c5 c6 c7 c8 → c0 ≤ b0)
    (h1 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h2 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h3 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h8 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c8 → (R c0 c1 c2 c3 c4 c5 c6 c7 (c8 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (N : ℕ) (hN : b0 + 9 ≤ N) :
    (V R (N + 8)).card + 28 * (V R (N + 6)).card + 70 * (V R (N + 4)).card + 28 * (V R (N + 2)).card + (V R N).card =
      8 * (V R (N + 7)).card + 56 * (V R (N + 5)).card + 56 * (V R (N + 3)).card + 8 * (V R (N + 1)).card := by
  have s0 := shift1 R 2 h1 N
  have s1 := shift1 R 2 h1 (N + 1)
  have s2 := shift1 R 2 h1 (N + 2)
  have s3 := shift1 R 2 h1 (N + 3)
  have s4 := shift1 R 2 h1 (N + 4)
  have s5 := shift1 R 2 h1 (N + 5)
  have s6 := shift1 R 2 h1 (N + 6)
  have s7 := shift1 R 2 h1 (N + 7)
  have z1 := lev2 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c1 ≤ 2) b0 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (N + 1) (by omega)
  have z2 := lev2 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c1 < 2) b0 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := hb _ _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 z1
  omega

lemma lev0
    (h0 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 3 ≤ c0 → (R (c0 + 1) c1 c2 c3 c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h1 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h2 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h3 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) c8 ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (h8 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c8 → (R c0 c1 c2 c3 c4 c5 c6 c7 (c8 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7 c8))
    (N : ℕ) (hN : 11 ≤ N) :
    (V R (N + 9)).card + 36 * (V R (N + 7)).card + 126 * (V R (N + 5)).card + 84 * (V R (N + 3)).card + 9 * (V R (N + 1)).card =
      9 * (V R (N + 8)).card + 84 * (V R (N + 6)).card + 126 * (V R (N + 4)).card + 36 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift0 R 3 h0 N
  have s1 := shift0 R 3 h0 (N + 1)
  have s2 := shift0 R 3 h0 (N + 2)
  have s3 := shift0 R 3 h0 (N + 3)
  have s4 := shift0 R 3 h0 (N + 4)
  have s5 := shift0 R 3 h0 (N + 5)
  have s6 := shift0 R 3 h0 (N + 6)
  have s7 := shift0 R 3 h0 (N + 7)
  have s8 := shift0 R 3 h0 (N + 8)
  have z1 := lev1 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c0 ≤ 3) 3
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h1 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (N + 1) (by omega)
  have z2 := lev1 (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 => R c0 c1 c2 c3 c4 c5 c6 c7 c8 ∧ c0 < 3) 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => by
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h1 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 h => and_congr_left' (h8 c0 c1 c2 c3 c4 c5 c6 c7 c8 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 s8 z1
  omega

/-- The same count vectors, listed without waste: each count runs only up to what is left. -/
def W (N : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  Finset.filter
    (fun x : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      R x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2
        (N - (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2.1 + x.2.2.2.2.2.2.1 + x.2.2.2.2.2.2.2)))
    (Finset.sigma (Finset.range (N + 1)) fun c0 =>
      Finset.sigma (Finset.range (N + 1 - (c0))) fun c1 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1))) fun c2 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1 + c2))) fun c3 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1 + c2 + c3))) fun c4 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1 + c2 + c3 + c4))) fun c5 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1 + c2 + c3 + c4 + c5))) fun c6 =>
      Finset.range (N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) :
      Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ))

lemma mem_W (N c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) :
    (⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ W R N ↔
      c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 ≤ N ∧ R c0 c1 c2 c3 c4 c5 c6 c7 (N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) := by
  simp only [W, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨by omega, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

lemma card_V_W (N : ℕ) : (V R N).card = (W R N).card := by
  refine Finset.card_nbij' (s := V R N) (t := W R N)
    (fun c : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ))
    (fun x : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
    rw [Finset.mem_coe, mem_V] at h
    exact (mem_W R N c0 c1 c2 c3 c4 c5 c6 c7).2 h
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ h
    rw [Finset.mem_coe, mem_W] at h
    exact (mem_V R N c0 c1 c2 c3 c4 c5 c6 c7).2 h
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ _
    rfl
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ _
    rfl

/-- The number of those count vectors, as nested sums: nothing is listed, and the sums are
cut into named inner blocks so that the kernel can evaluate one block at a time. -/
def cS2 (N c0 c1 : ℕ) : ℕ :=
  ∑ c2 ∈ Finset.range (N + 1 - (c0 + c1)),
    ∑ c3 ∈ Finset.range (N + 1 - (c0 + c1 + c2)),
    ∑ c4 ∈ Finset.range (N + 1 - (c0 + c1 + c2 + c3)),
    ∑ c5 ∈ Finset.range (N + 1 - (c0 + c1 + c2 + c3 + c4)),
    ∑ c6 ∈ Finset.range (N + 1 - (c0 + c1 + c2 + c3 + c4 + c5)),
    ∑ c7 ∈ Finset.range (N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6)),
    if R c0 c1 c2 c3 c4 c5 c6 c7 (N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) then 1 else 0

def cS1 (N c0 : ℕ) : ℕ :=
  ∑ c1 ∈ Finset.range (N + 1 - (c0)), cS2 R N c0 c1

def cF (N : ℕ) : ℕ :=
  ∑ c0 ∈ Finset.range (N + 1), cS1 R N c0

lemma card_W (N : ℕ) : (W R N).card = cF R N := by
  unfold W cF cS1 cS2
  rw [Finset.card_filter]
  simp only [Finset.sum_sigma]

end counting

lemma inv0 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 3 ≤ c0 →
    (mc (c0 + 1) c1 c2 c3 c4 c5 c6 c7 c8 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 c8 h
  have e1 : 0 < c0 + 1 ↔ 0 < c0 := by omega
  have e2 : 3 ≤ c0 + 1 ↔ 3 ≤ c0 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, k8, e1, e2]

lemma inv1 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c1 →
    (mc c0 (c1 + 1) c2 c3 c4 c5 c6 c7 c8 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 c8 h
  have e1 : 0 < c1 + 1 ↔ 0 < c1 := by omega
  have e2 : 2 ≤ c1 + 1 ↔ 2 ≤ c1 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, k8, e1, e2]

lemma inv2 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c2 →
    (mc c0 c1 (c2 + 1) c3 c4 c5 c6 c7 c8 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 c8 h
  have e1 : 0 < c2 + 1 ↔ 0 < c2 := by omega
  have e2 : 2 ≤ c2 + 1 ↔ 2 ≤ c2 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, k8, e1, e2]

lemma inv3 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c3 →
    (mc c0 c1 c2 (c3 + 1) c4 c5 c6 c7 c8 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 c8 h
  have e1 : 0 < c3 + 1 ↔ 0 < c3 := by omega
  have e2 : 2 ≤ c3 + 1 ↔ 2 ≤ c3 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, k8, e1, e2]

lemma inv4 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c4 →
    (mc c0 c1 c2 c3 (c4 + 1) c5 c6 c7 c8 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 c8 h
  have e1 : 0 < c4 + 1 ↔ 0 < c4 := by omega
  have e2 : 2 ≤ c4 + 1 ↔ 2 ≤ c4 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, k8, e1, e2]

lemma inv5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c5 →
    (mc c0 c1 c2 c3 c4 (c5 + 1) c6 c7 c8 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 c8 h
  have e1 : 0 < c5 + 1 ↔ 0 < c5 := by omega
  have e2 : 2 ≤ c5 + 1 ↔ 2 ≤ c5 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, k8, e1, e2]

lemma inv6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c6 →
    (mc c0 c1 c2 c3 c4 c5 (c6 + 1) c7 c8 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 c8 h
  have e1 : 0 < c6 + 1 ↔ 0 < c6 := by omega
  have e2 : 2 ≤ c6 + 1 ↔ 2 ≤ c6 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, k8, e1, e2]

lemma inv7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c7 →
    (mc c0 c1 c2 c3 c4 c5 c6 (c7 + 1) c8 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 c8 h
  have e1 : 0 < c7 + 1 ↔ 0 < c7 := by omega
  have e2 : 2 ≤ c7 + 1 ↔ 2 ≤ c7 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, k8, e1, e2]

lemma inv8 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, 2 ≤ c8 →
    (mc c0 c1 c2 c3 c4 c5 c6 c7 (c8 + 1) ↔ mc c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 c8 h
  have e1 : 0 < c8 + 1 ↔ 0 < c8 := by omega
  have e2 : 2 ≤ c8 + 1 ↔ 2 ≤ c8 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, k8, e1, e2]

/-- `cS2 mc`, with plain recursion and the Boolean condition. -/
noncomputable def cBS2 (N c0 c1 : ℕ) : ℕ :=
  sumTo (fun c2 =>
    sumTo (fun c3 =>
    sumTo (fun c4 =>
    sumTo (fun c5 =>
    sumTo (fun c6 =>
    sumTo (fun c7 =>
    bif mcf c0 c1 c2 c3 c4 c5 c6 c7 (N - (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) then 1 else 0) (N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6))) (N + 1 - (c0 + c1 + c2 + c3 + c4 + c5))) (N + 1 - (c0 + c1 + c2 + c3 + c4))) (N + 1 - (c0 + c1 + c2 + c3))) (N + 1 - (c0 + c1 + c2))) (N + 1 - (c0 + c1))

lemma cBS2_eq (N c0 c1 : ℕ) : cBS2 N c0 c1 = cS2 mc N c0 c1 := by
  unfold cBS2 cS2
  simp only [sumTo_eq, mcf_ite]

/-- `cS1 mc`, with plain recursion and the Boolean condition. -/
noncomputable def cBS1 (N c0 : ℕ) : ℕ :=
  sumTo (fun c1 => cBS2 N c0 c1) (N + 1 - (c0))

lemma cBS1_eq (N c0 : ℕ) : cBS1 N c0 = cS1 mc N c0 := by
  unfold cBS1 cS1
  simp only [sumTo_eq, cBS2_eq]

/-- `cF mc`, with plain recursion and the Boolean condition. -/
noncomputable def cB (N : ℕ) : ℕ :=
  sumTo (fun c0 => cBS1 N c0) (N + 1)

lemma cB_eq (N : ℕ) : cB N = cF mc N := by
  unfold cB cF
  simp only [sumTo_eq, cBS1_eq]

/-- The arrangements correspond to the count vectors satisfying `mc`. -/
lemma a_eq (n : ℕ) : a n = (V mc (n + 2)).card := by
  unfold a
  apply Finset.card_nbij'
    (fun s => (cnt s 1, cnt s 2 - cnt s 1, cnt s 3 - cnt s 2, cnt s 4 - cnt s 3, cnt s 5 - cnt s 4, cnt s 6 - cnt s 5, cnt s 7 - cnt s 6, cnt s 8 - cnt s 7))
    (fun c => st (n + 2) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2)
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨hm, hP⟩ := hs
    have he := st_eq s hm
    have m1 := cnt_mono s 1 2 (by norm_num)
    have m2 := cnt_mono s 2 3 (by norm_num)
    have m3 := cnt_mono s 3 4 (by norm_num)
    have m4 := cnt_mono s 4 5 (by norm_num)
    have m5 := cnt_mono s 5 6 (by norm_num)
    have m6 := cnt_mono s 6 7 (by norm_num)
    have m7 := cnt_mono s 7 8 (by norm_num)
    have mtop := cnt_le s 8
    have hle : cnt s 1 + (cnt s 2 - cnt s 1) + (cnt s 3 - cnt s 2) + (cnt s 4 - cnt s 3) + (cnt s 5 - cnt s 4) + (cnt s 6 - cnt s 5) + (cnt s 7 - cnt s 6) + (cnt s 8 - cnt s 7) ≤
        n + 2 := by omega
    refine (mem_V mc (n + 2) (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) (cnt s 7 - cnt s 6) (cnt s 8 - cnt s 7)).2 ⟨hle, ?_⟩
    apply P_imp_mc (n + 2) _ _ _ _ _ _ _ _ hle
    rw [he]
    exact hP
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ hc
    rw [Finset.mem_coe, mem_V] at hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨st_mono _ _ _ _ _ _ _ _ _, mc_imp_P _ _ _ _ _ _ _ _ _ hc.1 hc.2⟩
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact st_eq s hs.1
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ hc
    rw [Finset.mem_coe, mem_V] at hc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := card_st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7 hc.1
    show (cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 1,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 2 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 1,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 3 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 2,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 4 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 3,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 5 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 4,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 6 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 5,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 7 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 6,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 8 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6 c7) 7) =
      (c0, c1, c2, c3, c4, c5, c6, c7)
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    have e1 : c0 + c1 - (c0) = c1 := by omega
    have e2 : c0 + c1 + c2 - (c0 + c1) = c2 := by omega
    have e3 : c0 + c1 + c2 + c3 - (c0 + c1 + c2) = c3 := by omega
    have e4 : c0 + c1 + c2 + c3 + c4 - (c0 + c1 + c2 + c3) = c4 := by omega
    have e5 : c0 + c1 + c2 + c3 + c4 + c5 - (c0 + c1 + c2 + c3 + c4) = c5 := by omega
    have e6 : c0 + c1 + c2 + c3 + c4 + c5 + c6 - (c0 + c1 + c2 + c3 + c4 + c5) = c6 := by omega
    have e7 : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = c7 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7]

-- The values are stated as definitions on purpose: definitions are checked one after the
-- other, so the kernel holds one of these computations in memory at a time.
noncomputable def wb2 : PLift (cB 2 = 0) := ⟨by decide +kernel⟩
lemma w2 : cF mc 2 = 0 := (cB_eq 2).symm.trans wb2.down
noncomputable def wb3 : PLift (cB 3 = 1) := ⟨by decide +kernel⟩
lemma w3 : cF mc 3 = 1 := (cB_eq 3).symm.trans wb3.down
noncomputable def wb4 : PLift (cB 4 = 4) := ⟨by decide +kernel⟩
lemma w4 : cF mc 4 = 4 := (cB_eq 4).symm.trans wb4.down
noncomputable def wb5 : PLift (cB 5 = 31) := ⟨by decide +kernel⟩
lemma w5 : cF mc 5 = 31 := (cB_eq 5).symm.trans wb5.down
noncomputable def wb6 : PLift (cB 6 = 231) := ⟨by decide +kernel⟩
lemma w6 : cF mc 6 = 231 := (cB_eq 6).symm.trans wb6.down
noncomputable def wb7 : PLift (cB 7 = 1093) := ⟨by decide +kernel⟩
lemma w7 : cF mc 7 = 1093 := (cB_eq 7).symm.trans wb7.down
noncomputable def wb8 : PLift (cB 8 = 3631) := ⟨by decide +kernel⟩
lemma w8 : cF mc 8 = 3631 := (cB_eq 8).symm.trans wb8.down
noncomputable def wb9 : PLift (cB 9 = 9576) := ⟨by decide +kernel⟩
lemma w9 : cF mc 9 = 9576 := (cB_eq 9).symm.trans wb9.down
noncomputable def wb10 : PLift (cB 10 = 21660) := ⟨by decide +kernel⟩
lemma w10 : cF mc 10 = 21660 := (cB_eq 10).symm.trans wb10.down
noncomputable def wb11 : PLift (cB 11 = 43980) := ⟨by decide +kernel⟩
lemma w11 : cF mc 11 = 43980 := (cB_eq 11).symm.trans wb11.down
noncomputable def wb12 : PLift (cB 12 = 82453) := ⟨by decide +kernel⟩
lemma w12 : cF mc 12 = 82453 := (cB_eq 12).symm.trans wb12.down
noncomputable def wb13_0 : PLift (cBS1 13 0 = 50734) := ⟨by decide +kernel⟩
lemma w13_0 : cS1 mc 13 0 = 50734 := (cBS1_eq 13 0).symm.trans wb13_0.down
noncomputable def wb13_1 : PLift (cBS1 13 1 = 40370) := ⟨by decide +kernel⟩
lemma w13_1 : cS1 mc 13 1 = 40370 := (cBS1_eq 13 1).symm.trans wb13_1.down
noncomputable def wb13_2 : PLift (cBS1 13 2 = 23930) := ⟨by decide +kernel⟩
lemma w13_2 : cS1 mc 13 2 = 23930 := (cBS1_eq 13 2).symm.trans wb13_2.down
noncomputable def wb13_3 : PLift (cBS1 13 3 = 15292) := ⟨by decide +kernel⟩
lemma w13_3 : cS1 mc 13 3 = 15292 := (cBS1_eq 13 3).symm.trans wb13_3.down
noncomputable def wb13_4 : PLift (cBS1 13 4 = 8248) := ⟨by decide +kernel⟩
lemma w13_4 : cS1 mc 13 4 = 8248 := (cBS1_eq 13 4).symm.trans wb13_4.down
noncomputable def wb13_5 : PLift (cBS1 13 5 = 4081) := ⟨by decide +kernel⟩
lemma w13_5 : cS1 mc 13 5 = 4081 := (cBS1_eq 13 5).symm.trans wb13_5.down
noncomputable def wb13_6 : PLift (cBS1 13 6 = 1790) := ⟨by decide +kernel⟩
lemma w13_6 : cS1 mc 13 6 = 1790 := (cBS1_eq 13 6).symm.trans wb13_6.down
noncomputable def wb13_7 : PLift (cBS1 13 7 = 660) := ⟨by decide +kernel⟩
lemma w13_7 : cS1 mc 13 7 = 660 := (cBS1_eq 13 7).symm.trans wb13_7.down
noncomputable def wb13_8 : PLift (cBS1 13 8 = 196) := ⟨by decide +kernel⟩
lemma w13_8 : cS1 mc 13 8 = 196 := (cBS1_eq 13 8).symm.trans wb13_8.down
noncomputable def wb13_9 : PLift (cBS1 13 9 = 50) := ⟨by decide +kernel⟩
lemma w13_9 : cS1 mc 13 9 = 50 := (cBS1_eq 13 9).symm.trans wb13_9.down
noncomputable def wb13_10 : PLift (cBS1 13 10 = 16) := ⟨by decide +kernel⟩
lemma w13_10 : cS1 mc 13 10 = 16 := (cBS1_eq 13 10).symm.trans wb13_10.down
noncomputable def wb13_11 : PLift (cBS1 13 11 = 8) := ⟨by decide +kernel⟩
lemma w13_11 : cS1 mc 13 11 = 8 := (cBS1_eq 13 11).symm.trans wb13_11.down
noncomputable def wb13_12 : PLift (cBS1 13 12 = 0) := ⟨by decide +kernel⟩
lemma w13_12 : cS1 mc 13 12 = 0 := (cBS1_eq 13 12).symm.trans wb13_12.down
noncomputable def wb13_13 : PLift (cBS1 13 13 = 1) := ⟨by decide +kernel⟩
lemma w13_13 : cS1 mc 13 13 = 1 := (cBS1_eq 13 13).symm.trans wb13_13.down
lemma w13 : cF mc 13 = 145376 := by
  simp [cF, Finset.sum_range_succ, w13_0, w13_1, w13_2, w13_3, w13_4, w13_5, w13_6, w13_7, w13_8,
    w13_9, w13_10, w13_11, w13_12, w13_13]
noncomputable def wb14_0 : PLift (cBS1 14 0 = 81746) := ⟨by decide +kernel⟩
lemma w14_0 : cS1 mc 14 0 = 81746 := (cBS1_eq 14 0).symm.trans wb14_0.down
noncomputable def wb14_1 : PLift (cBS1 14 1 = 65070) := ⟨by decide +kernel⟩
lemma w14_1 : cS1 mc 14 1 = 65070 := (cBS1_eq 14 1).symm.trans wb14_1.down
noncomputable def wb14_2 : PLift (cBS1 14 2 = 40370) := ⟨by decide +kernel⟩
lemma w14_2 : cS1 mc 14 2 = 40370 := (cBS1_eq 14 2).symm.trans wb14_2.down
noncomputable def wb14_3 : PLift (cBS1 14 3 = 26578) := ⟨by decide +kernel⟩
lemma w14_3 : cS1 mc 14 3 = 26578 := (cBS1_eq 14 3).symm.trans wb14_3.down
noncomputable def wb14_4 : PLift (cBS1 14 4 = 15292) := ⟨by decide +kernel⟩
lemma w14_4 : cS1 mc 14 4 = 15292 := (cBS1_eq 14 4).symm.trans wb14_4.down
noncomputable def wb14_5 : PLift (cBS1 14 5 = 8248) := ⟨by decide +kernel⟩
lemma w14_5 : cS1 mc 14 5 = 8248 := (cBS1_eq 14 5).symm.trans wb14_5.down
noncomputable def wb14_6 : PLift (cBS1 14 6 = 4081) := ⟨by decide +kernel⟩
lemma w14_6 : cS1 mc 14 6 = 4081 := (cBS1_eq 14 6).symm.trans wb14_6.down
noncomputable def wb14_7 : PLift (cBS1 14 7 = 1790) := ⟨by decide +kernel⟩
lemma w14_7 : cS1 mc 14 7 = 1790 := (cBS1_eq 14 7).symm.trans wb14_7.down
noncomputable def wb14_8 : PLift (cBS1 14 8 = 660) := ⟨by decide +kernel⟩
lemma w14_8 : cS1 mc 14 8 = 660 := (cBS1_eq 14 8).symm.trans wb14_8.down
noncomputable def wb14_9 : PLift (cBS1 14 9 = 196) := ⟨by decide +kernel⟩
lemma w14_9 : cS1 mc 14 9 = 196 := (cBS1_eq 14 9).symm.trans wb14_9.down
noncomputable def wb14_10 : PLift (cBS1 14 10 = 50) := ⟨by decide +kernel⟩
lemma w14_10 : cS1 mc 14 10 = 50 := (cBS1_eq 14 10).symm.trans wb14_10.down
noncomputable def wb14_11 : PLift (cBS1 14 11 = 16) := ⟨by decide +kernel⟩
lemma w14_11 : cS1 mc 14 11 = 16 := (cBS1_eq 14 11).symm.trans wb14_11.down
noncomputable def wb14_12 : PLift (cBS1 14 12 = 8) := ⟨by decide +kernel⟩
lemma w14_12 : cS1 mc 14 12 = 8 := (cBS1_eq 14 12).symm.trans wb14_12.down
noncomputable def wb14_13 : PLift (cBS1 14 13 = 0) := ⟨by decide +kernel⟩
lemma w14_13 : cS1 mc 14 13 = 0 := (cBS1_eq 14 13).symm.trans wb14_13.down
noncomputable def wb14_14 : PLift (cBS1 14 14 = 1) := ⟨by decide +kernel⟩
lemma w14_14 : cS1 mc 14 14 = 1 := (cBS1_eq 14 14).symm.trans wb14_14.down
lemma w14 : cF mc 14 = 244106 := by
  simp [cF, Finset.sum_range_succ, w14_0, w14_1, w14_2, w14_3, w14_4, w14_5, w14_6, w14_7, w14_8,
    w14_9, w14_10, w14_11, w14_12, w14_13, w14_14]
noncomputable def wb15_0 : PLift (cBS1 15 0 = 126886) := ⟨by decide +kernel⟩
lemma w15_0 : cS1 mc 15 0 = 126886 := (cBS1_eq 15 0).symm.trans wb15_0.down
noncomputable def wb15_1 : PLift (cBS1 15 1 = 101074) := ⟨by decide +kernel⟩
lemma w15_1 : cS1 mc 15 1 = 101074 := (cBS1_eq 15 1).symm.trans wb15_1.down
noncomputable def wb15_2 : PLift (cBS1 15 2 = 65070) := ⟨by decide +kernel⟩
lemma w15_2 : cS1 mc 15 2 = 65070 := (cBS1_eq 15 2).symm.trans wb15_2.down
noncomputable def wb15_3 : PLift (cBS1 15 3 = 43926) := ⟨by decide +kernel⟩
lemma w15_3 : cS1 mc 15 3 = 43926 := (cBS1_eq 15 3).symm.trans wb15_3.down
noncomputable def wb15_4 : PLift (cBS1 15 4 = 26578) := ⟨by decide +kernel⟩
lemma w15_4 : cS1 mc 15 4 = 26578 := (cBS1_eq 15 4).symm.trans wb15_4.down
noncomputable def wb15_5 : PLift (cBS1 15 5 = 15292) := ⟨by decide +kernel⟩
lemma w15_5 : cS1 mc 15 5 = 15292 := (cBS1_eq 15 5).symm.trans wb15_5.down
noncomputable def wb15_6 : PLift (cBS1 15 6 = 8248) := ⟨by decide +kernel⟩
lemma w15_6 : cS1 mc 15 6 = 8248 := (cBS1_eq 15 6).symm.trans wb15_6.down
noncomputable def wb15_7 : PLift (cBS1 15 7 = 4081) := ⟨by decide +kernel⟩
lemma w15_7 : cS1 mc 15 7 = 4081 := (cBS1_eq 15 7).symm.trans wb15_7.down
noncomputable def wb15_8 : PLift (cBS1 15 8 = 1790) := ⟨by decide +kernel⟩
lemma w15_8 : cS1 mc 15 8 = 1790 := (cBS1_eq 15 8).symm.trans wb15_8.down
noncomputable def wb15_9 : PLift (cBS1 15 9 = 660) := ⟨by decide +kernel⟩
lemma w15_9 : cS1 mc 15 9 = 660 := (cBS1_eq 15 9).symm.trans wb15_9.down
noncomputable def wb15_10 : PLift (cBS1 15 10 = 196) := ⟨by decide +kernel⟩
lemma w15_10 : cS1 mc 15 10 = 196 := (cBS1_eq 15 10).symm.trans wb15_10.down
noncomputable def wb15_11 : PLift (cBS1 15 11 = 50) := ⟨by decide +kernel⟩
lemma w15_11 : cS1 mc 15 11 = 50 := (cBS1_eq 15 11).symm.trans wb15_11.down
noncomputable def wb15_12 : PLift (cBS1 15 12 = 16) := ⟨by decide +kernel⟩
lemma w15_12 : cS1 mc 15 12 = 16 := (cBS1_eq 15 12).symm.trans wb15_12.down
noncomputable def wb15_13 : PLift (cBS1 15 13 = 8) := ⟨by decide +kernel⟩
lemma w15_13 : cS1 mc 15 13 = 8 := (cBS1_eq 15 13).symm.trans wb15_13.down
noncomputable def wb15_14 : PLift (cBS1 15 14 = 0) := ⟨by decide +kernel⟩
lemma w15_14 : cS1 mc 15 14 = 0 := (cBS1_eq 15 14).symm.trans wb15_14.down
noncomputable def wb15_15 : PLift (cBS1 15 15 = 1) := ⟨by decide +kernel⟩
lemma w15_15 : cS1 mc 15 15 = 1 := (cBS1_eq 15 15).symm.trans wb15_15.down
lemma w15 : cF mc 15 = 393876 := by
  simp [cF, Finset.sum_range_succ, w15_0, w15_1, w15_2, w15_3, w15_4, w15_5, w15_6, w15_7, w15_8,
    w15_9, w15_10, w15_11, w15_12, w15_13, w15_14, w15_15]
noncomputable def wb16_0_0 : PLift (cBS2 16 0 0 = 49242) := ⟨by decide +kernel⟩
lemma w16_0_0 : cS2 mc 16 0 0 = 49242 := (cBS2_eq 16 0 0).symm.trans wb16_0_0.down
noncomputable def wb16_0_1 : PLift (cBS2 16 0 1 = 46175) := ⟨by decide +kernel⟩
lemma w16_0_1 : cS2 mc 16 0 1 = 46175 := (cBS2_eq 16 0 1).symm.trans wb16_0_1.down
noncomputable def wb16_0_2 : PLift (cBS2 16 0 2 = 34354) := ⟨by decide +kernel⟩
lemma w16_0_2 : cS2 mc 16 0 2 = 34354 := (cBS2_eq 16 0 2).symm.trans wb16_0_2.down
noncomputable def wb16_0_3 : PLift (cBS2 16 0 3 = 23399) := ⟨by decide +kernel⟩
lemma w16_0_3 : cS2 mc 16 0 3 = 23399 := (cBS2_eq 16 0 3).symm.trans wb16_0_3.down
noncomputable def wb16_0_4 : PLift (cBS2 16 0 4 = 15448) := ⟨by decide +kernel⟩
lemma w16_0_4 : cS2 mc 16 0 4 = 15448 := (cBS2_eq 16 0 4).symm.trans wb16_0_4.down
noncomputable def wb16_0_5 : PLift (cBS2 16 0 5 = 9821) := ⟨by decide +kernel⟩
lemma w16_0_5 : cS2 mc 16 0 5 = 9821 := (cBS2_eq 16 0 5).symm.trans wb16_0_5.down
noncomputable def wb16_0_6 : PLift (cBS2 16 0 6 = 5958) := ⟨by decide +kernel⟩
lemma w16_0_6 : cS2 mc 16 0 6 = 5958 := (cBS2_eq 16 0 6).symm.trans wb16_0_6.down
noncomputable def wb16_0_7 : PLift (cBS2 16 0 7 = 3404) := ⟨by decide +kernel⟩
lemma w16_0_7 : cS2 mc 16 0 7 = 3404 := (cBS2_eq 16 0 7).symm.trans wb16_0_7.down
noncomputable def wb16_0_8 : PLift (cBS2 16 0 8 = 1795) := ⟨by decide +kernel⟩
lemma w16_0_8 : cS2 mc 16 0 8 = 1795 := (cBS2_eq 16 0 8).symm.trans wb16_0_8.down
noncomputable def wb16_0_9 : PLift (cBS2 16 0 9 = 845) := ⟨by decide +kernel⟩
lemma w16_0_9 : cS2 mc 16 0 9 = 845 := (cBS2_eq 16 0 9).symm.trans wb16_0_9.down
noncomputable def wb16_0_10 : PLift (cBS2 16 0 10 = 334) := ⟨by decide +kernel⟩
lemma w16_0_10 : cS2 mc 16 0 10 = 334 := (cBS2_eq 16 0 10).symm.trans wb16_0_10.down
noncomputable def wb16_0_11 : PLift (cBS2 16 0 11 = 97) := ⟨by decide +kernel⟩
lemma w16_0_11 : cS2 mc 16 0 11 = 97 := (cBS2_eq 16 0 11).symm.trans wb16_0_11.down
noncomputable def wb16_0_12 : PLift (cBS2 16 0 12 = 14) := ⟨by decide +kernel⟩
lemma w16_0_12 : cS2 mc 16 0 12 = 14 := (cBS2_eq 16 0 12).symm.trans wb16_0_12.down
noncomputable def wb16_0_13 : PLift (cBS2 16 0 13 = 0) := ⟨by decide +kernel⟩
lemma w16_0_13 : cS2 mc 16 0 13 = 0 := (cBS2_eq 16 0 13).symm.trans wb16_0_13.down
noncomputable def wb16_0_14 : PLift (cBS2 16 0 14 = 0) := ⟨by decide +kernel⟩
lemma w16_0_14 : cS2 mc 16 0 14 = 0 := (cBS2_eq 16 0 14).symm.trans wb16_0_14.down
noncomputable def wb16_0_15 : PLift (cBS2 16 0 15 = 0) := ⟨by decide +kernel⟩
lemma w16_0_15 : cS2 mc 16 0 15 = 0 := (cBS2_eq 16 0 15).symm.trans wb16_0_15.down
noncomputable def wb16_0_16 : PLift (cBS2 16 0 16 = 0) := ⟨by decide +kernel⟩
lemma w16_0_16 : cS2 mc 16 0 16 = 0 := (cBS2_eq 16 0 16).symm.trans wb16_0_16.down
noncomputable def wb16_1_0 : PLift (cBS2 16 1 0 = 45134) := ⟨by decide +kernel⟩
lemma w16_1_0 : cS2 mc 16 1 0 = 45134 := (cBS2_eq 16 1 0).symm.trans wb16_1_0.down
noncomputable def wb16_1_1 : PLift (cBS2 16 1 1 = 35720) := ⟨by decide +kernel⟩
lemma w16_1_1 : cS2 mc 16 1 1 = 35720 := (cBS2_eq 16 1 1).symm.trans wb16_1_1.down
noncomputable def wb16_1_2 : PLift (cBS2 16 1 2 = 25982) := ⟨by decide +kernel⟩
lemma w16_1_2 : cS2 mc 16 1 2 = 25982 := (cBS2_eq 16 1 2).symm.trans wb16_1_2.down
noncomputable def wb16_1_3 : PLift (cBS2 16 1 3 = 17557) := ⟨by decide +kernel⟩
lemma w16_1_3 : cS2 mc 16 1 3 = 17557 := (cBS2_eq 16 1 3).symm.trans wb16_1_3.down
noncomputable def wb16_1_4 : PLift (cBS2 16 1 4 = 11504) := ⟨by decide +kernel⟩
lemma w16_1_4 : cS2 mc 16 1 4 = 11504 := (cBS2_eq 16 1 4).symm.trans wb16_1_4.down
noncomputable def wb16_1_5 : PLift (cBS2 16 1 5 = 7263) := ⟨by decide +kernel⟩
lemma w16_1_5 : cS2 mc 16 1 5 = 7263 := (cBS2_eq 16 1 5).symm.trans wb16_1_5.down
noncomputable def wb16_1_6 : PLift (cBS2 16 1 6 = 4379) := ⟨by decide +kernel⟩
lemma w16_1_6 : cS2 mc 16 1 6 = 4379 := (cBS2_eq 16 1 6).symm.trans wb16_1_6.down
noncomputable def wb16_1_7 : PLift (cBS2 16 1 7 = 2488) := ⟨by decide +kernel⟩
lemma w16_1_7 : cS2 mc 16 1 7 = 2488 := (cBS2_eq 16 1 7).symm.trans wb16_1_7.down
noncomputable def wb16_1_8 : PLift (cBS2 16 1 8 = 1304) := ⟨by decide +kernel⟩
lemma w16_1_8 : cS2 mc 16 1 8 = 1304 := (cBS2_eq 16 1 8).symm.trans wb16_1_8.down
noncomputable def wb16_1_9 : PLift (cBS2 16 1 9 = 607) := ⟨by decide +kernel⟩
lemma w16_1_9 : cS2 mc 16 1 9 = 607 := (cBS2_eq 16 1 9).symm.trans wb16_1_9.down
noncomputable def wb16_1_10 : PLift (cBS2 16 1 10 = 232) := ⟨by decide +kernel⟩
lemma w16_1_10 : cS2 mc 16 1 10 = 232 := (cBS2_eq 16 1 10).symm.trans wb16_1_10.down
noncomputable def wb16_1_11 : PLift (cBS2 16 1 11 = 61) := ⟨by decide +kernel⟩
lemma w16_1_11 : cS2 mc 16 1 11 = 61 := (cBS2_eq 16 1 11).symm.trans wb16_1_11.down
noncomputable def wb16_1_12 : PLift (cBS2 16 1 12 = 10) := ⟨by decide +kernel⟩
lemma w16_1_12 : cS2 mc 16 1 12 = 10 := (cBS2_eq 16 1 12).symm.trans wb16_1_12.down
noncomputable def wb16_1_13 : PLift (cBS2 16 1 13 = 1) := ⟨by decide +kernel⟩
lemma w16_1_13 : cS2 mc 16 1 13 = 1 := (cBS2_eq 16 1 13).symm.trans wb16_1_13.down
noncomputable def wb16_1_14 : PLift (cBS2 16 1 14 = 0) := ⟨by decide +kernel⟩
lemma w16_1_14 : cS2 mc 16 1 14 = 0 := (cBS2_eq 16 1 14).symm.trans wb16_1_14.down
noncomputable def wb16_1_15 : PLift (cBS2 16 1 15 = 0) := ⟨by decide +kernel⟩
lemma w16_1_15 : cS2 mc 16 1 15 = 0 := (cBS2_eq 16 1 15).symm.trans wb16_1_15.down
noncomputable def wb16_2_0 : PLift (cBS2 16 2 0 = 31152) := ⟨by decide +kernel⟩
lemma w16_2_0 : cS2 mc 16 2 0 = 31152 := (cBS2_eq 16 2 0).symm.trans wb16_2_0.down
noncomputable def wb16_2_1 : PLift (cBS2 16 2 1 = 24516) := ⟨by decide +kernel⟩
lemma w16_2_1 : cS2 mc 16 2 1 = 24516 := (cBS2_eq 16 2 1).symm.trans wb16_2_1.down
noncomputable def wb16_2_2 : PLift (cBS2 16 2 2 = 17557) := ⟨by decide +kernel⟩
lemma w16_2_2 : cS2 mc 16 2 2 = 17557 := (cBS2_eq 16 2 2).symm.trans wb16_2_2.down
noncomputable def wb16_2_3 : PLift (cBS2 16 2 3 = 11504) := ⟨by decide +kernel⟩
lemma w16_2_3 : cS2 mc 16 2 3 = 11504 := (cBS2_eq 16 2 3).symm.trans wb16_2_3.down
noncomputable def wb16_2_4 : PLift (cBS2 16 2 4 = 7263) := ⟨by decide +kernel⟩
lemma w16_2_4 : cS2 mc 16 2 4 = 7263 := (cBS2_eq 16 2 4).symm.trans wb16_2_4.down
noncomputable def wb16_2_5 : PLift (cBS2 16 2 5 = 4379) := ⟨by decide +kernel⟩
lemma w16_2_5 : cS2 mc 16 2 5 = 4379 := (cBS2_eq 16 2 5).symm.trans wb16_2_5.down
noncomputable def wb16_2_6 : PLift (cBS2 16 2 6 = 2488) := ⟨by decide +kernel⟩
lemma w16_2_6 : cS2 mc 16 2 6 = 2488 := (cBS2_eq 16 2 6).symm.trans wb16_2_6.down
noncomputable def wb16_2_7 : PLift (cBS2 16 2 7 = 1304) := ⟨by decide +kernel⟩
lemma w16_2_7 : cS2 mc 16 2 7 = 1304 := (cBS2_eq 16 2 7).symm.trans wb16_2_7.down
noncomputable def wb16_2_8 : PLift (cBS2 16 2 8 = 607) := ⟨by decide +kernel⟩
lemma w16_2_8 : cS2 mc 16 2 8 = 607 := (cBS2_eq 16 2 8).symm.trans wb16_2_8.down
noncomputable def wb16_2_9 : PLift (cBS2 16 2 9 = 232) := ⟨by decide +kernel⟩
lemma w16_2_9 : cS2 mc 16 2 9 = 232 := (cBS2_eq 16 2 9).symm.trans wb16_2_9.down
noncomputable def wb16_2_10 : PLift (cBS2 16 2 10 = 61) := ⟨by decide +kernel⟩
lemma w16_2_10 : cS2 mc 16 2 10 = 61 := (cBS2_eq 16 2 10).symm.trans wb16_2_10.down
noncomputable def wb16_2_11 : PLift (cBS2 16 2 11 = 10) := ⟨by decide +kernel⟩
lemma w16_2_11 : cS2 mc 16 2 11 = 10 := (cBS2_eq 16 2 11).symm.trans wb16_2_11.down
noncomputable def wb16_2_12 : PLift (cBS2 16 2 12 = 1) := ⟨by decide +kernel⟩
lemma w16_2_12 : cS2 mc 16 2 12 = 1 := (cBS2_eq 16 2 12).symm.trans wb16_2_12.down
noncomputable def wb16_2_13 : PLift (cBS2 16 2 13 = 0) := ⟨by decide +kernel⟩
lemma w16_2_13 : cS2 mc 16 2 13 = 0 := (cBS2_eq 16 2 13).symm.trans wb16_2_13.down
noncomputable def wb16_2_14 : PLift (cBS2 16 2 14 = 0) := ⟨by decide +kernel⟩
lemma w16_2_14 : cS2 mc 16 2 14 = 0 := (cBS2_eq 16 2 14).symm.trans wb16_2_14.down
noncomputable def wb16_3_0 : PLift (cBS2 16 3 0 = 23457) := ⟨by decide +kernel⟩
lemma w16_3_0 : cS2 mc 16 3 0 = 23457 := (cBS2_eq 16 3 0).symm.trans wb16_3_0.down
noncomputable def wb16_3_1 : PLift (cBS2 16 3 1 = 16703) := ⟨by decide +kernel⟩
lemma w16_3_1 : cS2 mc 16 3 1 = 16703 := (cBS2_eq 16 3 1).symm.trans wb16_3_1.down
noncomputable def wb16_3_2 : PLift (cBS2 16 3 2 = 11938) := ⟨by decide +kernel⟩
lemma w16_3_2 : cS2 mc 16 3 2 = 11938 := (cBS2_eq 16 3 2).symm.trans wb16_3_2.down
noncomputable def wb16_3_3 : PLift (cBS2 16 3 3 = 7617) := ⟨by decide +kernel⟩
lemma w16_3_3 : cS2 mc 16 3 3 = 7617 := (cBS2_eq 16 3 3).symm.trans wb16_3_3.down
noncomputable def wb16_3_4 : PLift (cBS2 16 3 4 = 4661) := ⟨by decide +kernel⟩
lemma w16_3_4 : cS2 mc 16 3 4 = 4661 := (cBS2_eq 16 3 4).symm.trans wb16_3_4.down
noncomputable def wb16_3_5 : PLift (cBS2 16 3 5 = 2706) := ⟨by decide +kernel⟩
lemma w16_3_5 : cS2 mc 16 3 5 = 2706 := (cBS2_eq 16 3 5).symm.trans wb16_3_5.down
noncomputable def wb16_3_6 : PLift (cBS2 16 3 6 = 1466) := ⟨by decide +kernel⟩
lemma w16_3_6 : cS2 mc 16 3 6 = 1466 := (cBS2_eq 16 3 6).symm.trans wb16_3_6.down
noncomputable def wb16_3_7 : PLift (cBS2 16 3 7 = 721) := ⟨by decide +kernel⟩
lemma w16_3_7 : cS2 mc 16 3 7 = 721 := (cBS2_eq 16 3 7).symm.trans wb16_3_7.down
noncomputable def wb16_3_8 : PLift (cBS2 16 3 8 = 306) := ⟨by decide +kernel⟩
lemma w16_3_8 : cS2 mc 16 3 8 = 306 := (cBS2_eq 16 3 8).symm.trans wb16_3_8.down
noncomputable def wb16_3_9 : PLift (cBS2 16 3 9 = 103) := ⟨by decide +kernel⟩
lemma w16_3_9 : cS2 mc 16 3 9 = 103 := (cBS2_eq 16 3 9).symm.trans wb16_3_9.down
noncomputable def wb16_3_10 : PLift (cBS2 16 3 10 = 28) := ⟨by decide +kernel⟩
lemma w16_3_10 : cS2 mc 16 3 10 = 28 := (cBS2_eq 16 3 10).symm.trans wb16_3_10.down
noncomputable def wb16_3_11 : PLift (cBS2 16 3 11 = 8) := ⟨by decide +kernel⟩
lemma w16_3_11 : cS2 mc 16 3 11 = 8 := (cBS2_eq 16 3 11).symm.trans wb16_3_11.down
noncomputable def wb16_3_12 : PLift (cBS2 16 3 12 = 1) := ⟨by decide +kernel⟩
lemma w16_3_12 : cS2 mc 16 3 12 = 1 := (cBS2_eq 16 3 12).symm.trans wb16_3_12.down
noncomputable def wb16_3_13 : PLift (cBS2 16 3 13 = 1) := ⟨by decide +kernel⟩
lemma w16_3_13 : cS2 mc 16 3 13 = 1 := (cBS2_eq 16 3 13).symm.trans wb16_3_13.down
noncomputable def wb16_4_0 : PLift (cBS2 16 4 0 = 15499) := ⟨by decide +kernel⟩
lemma w16_4_0 : cS2 mc 16 4 0 = 15499 := (cBS2_eq 16 4 0).symm.trans wb16_4_0.down
noncomputable def wb16_4_1 : PLift (cBS2 16 4 1 = 10809) := ⟨by decide +kernel⟩
lemma w16_4_1 : cS2 mc 16 4 1 = 10809 := (cBS2_eq 16 4 1).symm.trans wb16_4_1.down
noncomputable def wb16_4_2 : PLift (cBS2 16 4 2 = 7617) := ⟨by decide +kernel⟩
lemma w16_4_2 : cS2 mc 16 4 2 = 7617 := (cBS2_eq 16 4 2).symm.trans wb16_4_2.down
noncomputable def wb16_4_3 : PLift (cBS2 16 4 3 = 4661) := ⟨by decide +kernel⟩
lemma w16_4_3 : cS2 mc 16 4 3 = 4661 := (cBS2_eq 16 4 3).symm.trans wb16_4_3.down
noncomputable def wb16_4_4 : PLift (cBS2 16 4 4 = 2706) := ⟨by decide +kernel⟩
lemma w16_4_4 : cS2 mc 16 4 4 = 2706 := (cBS2_eq 16 4 4).symm.trans wb16_4_4.down
noncomputable def wb16_4_5 : PLift (cBS2 16 4 5 = 1466) := ⟨by decide +kernel⟩
lemma w16_4_5 : cS2 mc 16 4 5 = 1466 := (cBS2_eq 16 4 5).symm.trans wb16_4_5.down
noncomputable def wb16_4_6 : PLift (cBS2 16 4 6 = 721) := ⟨by decide +kernel⟩
lemma w16_4_6 : cS2 mc 16 4 6 = 721 := (cBS2_eq 16 4 6).symm.trans wb16_4_6.down
noncomputable def wb16_4_7 : PLift (cBS2 16 4 7 = 306) := ⟨by decide +kernel⟩
lemma w16_4_7 : cS2 mc 16 4 7 = 306 := (cBS2_eq 16 4 7).symm.trans wb16_4_7.down
noncomputable def wb16_4_8 : PLift (cBS2 16 4 8 = 103) := ⟨by decide +kernel⟩
lemma w16_4_8 : cS2 mc 16 4 8 = 103 := (cBS2_eq 16 4 8).symm.trans wb16_4_8.down
noncomputable def wb16_4_9 : PLift (cBS2 16 4 9 = 28) := ⟨by decide +kernel⟩
lemma w16_4_9 : cS2 mc 16 4 9 = 28 := (cBS2_eq 16 4 9).symm.trans wb16_4_9.down
noncomputable def wb16_4_10 : PLift (cBS2 16 4 10 = 8) := ⟨by decide +kernel⟩
lemma w16_4_10 : cS2 mc 16 4 10 = 8 := (cBS2_eq 16 4 10).symm.trans wb16_4_10.down
noncomputable def wb16_4_11 : PLift (cBS2 16 4 11 = 1) := ⟨by decide +kernel⟩
lemma w16_4_11 : cS2 mc 16 4 11 = 1 := (cBS2_eq 16 4 11).symm.trans wb16_4_11.down
noncomputable def wb16_4_12 : PLift (cBS2 16 4 12 = 1) := ⟨by decide +kernel⟩
lemma w16_4_12 : cS2 mc 16 4 12 = 1 := (cBS2_eq 16 4 12).symm.trans wb16_4_12.down
noncomputable def wb16_5_0 : PLift (cBS2 16 5 0 = 9866) := ⟨by decide +kernel⟩
lemma w16_5_0 : cS2 mc 16 5 0 = 9866 := (cBS2_eq 16 5 0).symm.trans wb16_5_0.down
noncomputable def wb16_5_1 : PLift (cBS2 16 5 1 = 6711) := ⟨by decide +kernel⟩
lemma w16_5_1 : cS2 mc 16 5 1 = 6711 := (cBS2_eq 16 5 1).symm.trans wb16_5_1.down
noncomputable def wb16_5_2 : PLift (cBS2 16 5 2 = 4661) := ⟨by decide +kernel⟩
lemma w16_5_2 : cS2 mc 16 5 2 = 4661 := (cBS2_eq 16 5 2).symm.trans wb16_5_2.down
noncomputable def wb16_5_3 : PLift (cBS2 16 5 3 = 2706) := ⟨by decide +kernel⟩
lemma w16_5_3 : cS2 mc 16 5 3 = 2706 := (cBS2_eq 16 5 3).symm.trans wb16_5_3.down
noncomputable def wb16_5_4 : PLift (cBS2 16 5 4 = 1466) := ⟨by decide +kernel⟩
lemma w16_5_4 : cS2 mc 16 5 4 = 1466 := (cBS2_eq 16 5 4).symm.trans wb16_5_4.down
noncomputable def wb16_5_5 : PLift (cBS2 16 5 5 = 721) := ⟨by decide +kernel⟩
lemma w16_5_5 : cS2 mc 16 5 5 = 721 := (cBS2_eq 16 5 5).symm.trans wb16_5_5.down
noncomputable def wb16_5_6 : PLift (cBS2 16 5 6 = 306) := ⟨by decide +kernel⟩
lemma w16_5_6 : cS2 mc 16 5 6 = 306 := (cBS2_eq 16 5 6).symm.trans wb16_5_6.down
noncomputable def wb16_5_7 : PLift (cBS2 16 5 7 = 103) := ⟨by decide +kernel⟩
lemma w16_5_7 : cS2 mc 16 5 7 = 103 := (cBS2_eq 16 5 7).symm.trans wb16_5_7.down
noncomputable def wb16_5_8 : PLift (cBS2 16 5 8 = 28) := ⟨by decide +kernel⟩
lemma w16_5_8 : cS2 mc 16 5 8 = 28 := (cBS2_eq 16 5 8).symm.trans wb16_5_8.down
noncomputable def wb16_5_9 : PLift (cBS2 16 5 9 = 8) := ⟨by decide +kernel⟩
lemma w16_5_9 : cS2 mc 16 5 9 = 8 := (cBS2_eq 16 5 9).symm.trans wb16_5_9.down
noncomputable def wb16_5_10 : PLift (cBS2 16 5 10 = 1) := ⟨by decide +kernel⟩
lemma w16_5_10 : cS2 mc 16 5 10 = 1 := (cBS2_eq 16 5 10).symm.trans wb16_5_10.down
noncomputable def wb16_5_11 : PLift (cBS2 16 5 11 = 1) := ⟨by decide +kernel⟩
lemma w16_5_11 : cS2 mc 16 5 11 = 1 := (cBS2_eq 16 5 11).symm.trans wb16_5_11.down
noncomputable def wb16_6_0 : PLift (cBS2 16 6 0 = 5998) := ⟨by decide +kernel⟩
lemma w16_6_0 : cS2 mc 16 6 0 = 5998 := (cBS2_eq 16 6 0).symm.trans wb16_6_0.down
noncomputable def wb16_6_1 : PLift (cBS2 16 6 1 = 3954) := ⟨by decide +kernel⟩
lemma w16_6_1 : cS2 mc 16 6 1 = 3954 := (cBS2_eq 16 6 1).symm.trans wb16_6_1.down
noncomputable def wb16_6_2 : PLift (cBS2 16 6 2 = 2706) := ⟨by decide +kernel⟩
lemma w16_6_2 : cS2 mc 16 6 2 = 2706 := (cBS2_eq 16 6 2).symm.trans wb16_6_2.down
noncomputable def wb16_6_3 : PLift (cBS2 16 6 3 = 1466) := ⟨by decide +kernel⟩
lemma w16_6_3 : cS2 mc 16 6 3 = 1466 := (cBS2_eq 16 6 3).symm.trans wb16_6_3.down
noncomputable def wb16_6_4 : PLift (cBS2 16 6 4 = 721) := ⟨by decide +kernel⟩
lemma w16_6_4 : cS2 mc 16 6 4 = 721 := (cBS2_eq 16 6 4).symm.trans wb16_6_4.down
noncomputable def wb16_6_5 : PLift (cBS2 16 6 5 = 306) := ⟨by decide +kernel⟩
lemma w16_6_5 : cS2 mc 16 6 5 = 306 := (cBS2_eq 16 6 5).symm.trans wb16_6_5.down
noncomputable def wb16_6_6 : PLift (cBS2 16 6 6 = 103) := ⟨by decide +kernel⟩
lemma w16_6_6 : cS2 mc 16 6 6 = 103 := (cBS2_eq 16 6 6).symm.trans wb16_6_6.down
noncomputable def wb16_6_7 : PLift (cBS2 16 6 7 = 28) := ⟨by decide +kernel⟩
lemma w16_6_7 : cS2 mc 16 6 7 = 28 := (cBS2_eq 16 6 7).symm.trans wb16_6_7.down
noncomputable def wb16_6_8 : PLift (cBS2 16 6 8 = 8) := ⟨by decide +kernel⟩
lemma w16_6_8 : cS2 mc 16 6 8 = 8 := (cBS2_eq 16 6 8).symm.trans wb16_6_8.down
noncomputable def wb16_6_9 : PLift (cBS2 16 6 9 = 1) := ⟨by decide +kernel⟩
lemma w16_6_9 : cS2 mc 16 6 9 = 1 := (cBS2_eq 16 6 9).symm.trans wb16_6_9.down
noncomputable def wb16_6_10 : PLift (cBS2 16 6 10 = 1) := ⟨by decide +kernel⟩
lemma w16_6_10 : cS2 mc 16 6 10 = 1 := (cBS2_eq 16 6 10).symm.trans wb16_6_10.down
noncomputable def wb16_7_0 : PLift (cBS2 16 7 0 = 3440) := ⟨by decide +kernel⟩
lemma w16_7_0 : cS2 mc 16 7 0 = 3440 := (cBS2_eq 16 7 0).symm.trans wb16_7_0.down
noncomputable def wb16_7_1 : PLift (cBS2 16 7 1 = 2174) := ⟨by decide +kernel⟩
lemma w16_7_1 : cS2 mc 16 7 1 = 2174 := (cBS2_eq 16 7 1).symm.trans wb16_7_1.down
noncomputable def wb16_7_2 : PLift (cBS2 16 7 2 = 1466) := ⟨by decide +kernel⟩
lemma w16_7_2 : cS2 mc 16 7 2 = 1466 := (cBS2_eq 16 7 2).symm.trans wb16_7_2.down
noncomputable def wb16_7_3 : PLift (cBS2 16 7 3 = 721) := ⟨by decide +kernel⟩
lemma w16_7_3 : cS2 mc 16 7 3 = 721 := (cBS2_eq 16 7 3).symm.trans wb16_7_3.down
noncomputable def wb16_7_4 : PLift (cBS2 16 7 4 = 306) := ⟨by decide +kernel⟩
lemma w16_7_4 : cS2 mc 16 7 4 = 306 := (cBS2_eq 16 7 4).symm.trans wb16_7_4.down
noncomputable def wb16_7_5 : PLift (cBS2 16 7 5 = 103) := ⟨by decide +kernel⟩
lemma w16_7_5 : cS2 mc 16 7 5 = 103 := (cBS2_eq 16 7 5).symm.trans wb16_7_5.down
noncomputable def wb16_7_6 : PLift (cBS2 16 7 6 = 28) := ⟨by decide +kernel⟩
lemma w16_7_6 : cS2 mc 16 7 6 = 28 := (cBS2_eq 16 7 6).symm.trans wb16_7_6.down
noncomputable def wb16_7_7 : PLift (cBS2 16 7 7 = 8) := ⟨by decide +kernel⟩
lemma w16_7_7 : cS2 mc 16 7 7 = 8 := (cBS2_eq 16 7 7).symm.trans wb16_7_7.down
noncomputable def wb16_7_8 : PLift (cBS2 16 7 8 = 1) := ⟨by decide +kernel⟩
lemma w16_7_8 : cS2 mc 16 7 8 = 1 := (cBS2_eq 16 7 8).symm.trans wb16_7_8.down
noncomputable def wb16_7_9 : PLift (cBS2 16 7 9 = 1) := ⟨by decide +kernel⟩
lemma w16_7_9 : cS2 mc 16 7 9 = 1 := (cBS2_eq 16 7 9).symm.trans wb16_7_9.down
noncomputable def wb16_8_0 : PLift (cBS2 16 8 0 = 1828) := ⟨by decide +kernel⟩
lemma w16_8_0 : cS2 mc 16 8 0 = 1828 := (cBS2_eq 16 8 0).symm.trans wb16_8_0.down
noncomputable def wb16_8_1 : PLift (cBS2 16 8 1 = 1085) := ⟨by decide +kernel⟩
lemma w16_8_1 : cS2 mc 16 8 1 = 1085 := (cBS2_eq 16 8 1).symm.trans wb16_8_1.down
noncomputable def wb16_8_2 : PLift (cBS2 16 8 2 = 721) := ⟨by decide +kernel⟩
lemma w16_8_2 : cS2 mc 16 8 2 = 721 := (cBS2_eq 16 8 2).symm.trans wb16_8_2.down
noncomputable def wb16_8_3 : PLift (cBS2 16 8 3 = 306) := ⟨by decide +kernel⟩
lemma w16_8_3 : cS2 mc 16 8 3 = 306 := (cBS2_eq 16 8 3).symm.trans wb16_8_3.down
noncomputable def wb16_8_4 : PLift (cBS2 16 8 4 = 103) := ⟨by decide +kernel⟩
lemma w16_8_4 : cS2 mc 16 8 4 = 103 := (cBS2_eq 16 8 4).symm.trans wb16_8_4.down
noncomputable def wb16_8_5 : PLift (cBS2 16 8 5 = 28) := ⟨by decide +kernel⟩
lemma w16_8_5 : cS2 mc 16 8 5 = 28 := (cBS2_eq 16 8 5).symm.trans wb16_8_5.down
noncomputable def wb16_8_6 : PLift (cBS2 16 8 6 = 8) := ⟨by decide +kernel⟩
lemma w16_8_6 : cS2 mc 16 8 6 = 8 := (cBS2_eq 16 8 6).symm.trans wb16_8_6.down
noncomputable def wb16_8_7 : PLift (cBS2 16 8 7 = 1) := ⟨by decide +kernel⟩
lemma w16_8_7 : cS2 mc 16 8 7 = 1 := (cBS2_eq 16 8 7).symm.trans wb16_8_7.down
noncomputable def wb16_8_8 : PLift (cBS2 16 8 8 = 1) := ⟨by decide +kernel⟩
lemma w16_8_8 : cS2 mc 16 8 8 = 1 := (cBS2_eq 16 8 8).symm.trans wb16_8_8.down
noncomputable def wb16_9_0 : PLift (cBS2 16 9 0 = 876) := ⟨by decide +kernel⟩
lemma w16_9_0 : cS2 mc 16 9 0 = 876 := (cBS2_eq 16 9 0).symm.trans wb16_9_0.down
noncomputable def wb16_9_1 : PLift (cBS2 16 9 1 = 467) := ⟨by decide +kernel⟩
lemma w16_9_1 : cS2 mc 16 9 1 = 467 := (cBS2_eq 16 9 1).symm.trans wb16_9_1.down
noncomputable def wb16_9_2 : PLift (cBS2 16 9 2 = 306) := ⟨by decide +kernel⟩
lemma w16_9_2 : cS2 mc 16 9 2 = 306 := (cBS2_eq 16 9 2).symm.trans wb16_9_2.down
noncomputable def wb16_9_3 : PLift (cBS2 16 9 3 = 103) := ⟨by decide +kernel⟩
lemma w16_9_3 : cS2 mc 16 9 3 = 103 := (cBS2_eq 16 9 3).symm.trans wb16_9_3.down
noncomputable def wb16_9_4 : PLift (cBS2 16 9 4 = 28) := ⟨by decide +kernel⟩
lemma w16_9_4 : cS2 mc 16 9 4 = 28 := (cBS2_eq 16 9 4).symm.trans wb16_9_4.down
noncomputable def wb16_9_5 : PLift (cBS2 16 9 5 = 8) := ⟨by decide +kernel⟩
lemma w16_9_5 : cS2 mc 16 9 5 = 8 := (cBS2_eq 16 9 5).symm.trans wb16_9_5.down
noncomputable def wb16_9_6 : PLift (cBS2 16 9 6 = 1) := ⟨by decide +kernel⟩
lemma w16_9_6 : cS2 mc 16 9 6 = 1 := (cBS2_eq 16 9 6).symm.trans wb16_9_6.down
noncomputable def wb16_9_7 : PLift (cBS2 16 9 7 = 1) := ⟨by decide +kernel⟩
lemma w16_9_7 : cS2 mc 16 9 7 = 1 := (cBS2_eq 16 9 7).symm.trans wb16_9_7.down
noncomputable def wb16_10_0 : PLift (cBS2 16 10 0 = 364) := ⟨by decide +kernel⟩
lemma w16_10_0 : cS2 mc 16 10 0 = 364 := (cBS2_eq 16 10 0).symm.trans wb16_10_0.down
noncomputable def wb16_10_1 : PLift (cBS2 16 10 1 = 155) := ⟨by decide +kernel⟩
lemma w16_10_1 : cS2 mc 16 10 1 = 155 := (cBS2_eq 16 10 1).symm.trans wb16_10_1.down
noncomputable def wb16_10_2 : PLift (cBS2 16 10 2 = 103) := ⟨by decide +kernel⟩
lemma w16_10_2 : cS2 mc 16 10 2 = 103 := (cBS2_eq 16 10 2).symm.trans wb16_10_2.down
noncomputable def wb16_10_3 : PLift (cBS2 16 10 3 = 28) := ⟨by decide +kernel⟩
lemma w16_10_3 : cS2 mc 16 10 3 = 28 := (cBS2_eq 16 10 3).symm.trans wb16_10_3.down
noncomputable def wb16_10_4 : PLift (cBS2 16 10 4 = 8) := ⟨by decide +kernel⟩
lemma w16_10_4 : cS2 mc 16 10 4 = 8 := (cBS2_eq 16 10 4).symm.trans wb16_10_4.down
noncomputable def wb16_10_5 : PLift (cBS2 16 10 5 = 1) := ⟨by decide +kernel⟩
lemma w16_10_5 : cS2 mc 16 10 5 = 1 := (cBS2_eq 16 10 5).symm.trans wb16_10_5.down
noncomputable def wb16_10_6 : PLift (cBS2 16 10 6 = 1) := ⟨by decide +kernel⟩
lemma w16_10_6 : cS2 mc 16 10 6 = 1 := (cBS2_eq 16 10 6).symm.trans wb16_10_6.down
noncomputable def wb16_11_0 : PLift (cBS2 16 11 0 = 127) := ⟨by decide +kernel⟩
lemma w16_11_0 : cS2 mc 16 11 0 = 127 := (cBS2_eq 16 11 0).symm.trans wb16_11_0.down
noncomputable def wb16_11_1 : PLift (cBS2 16 11 1 = 31) := ⟨by decide +kernel⟩
lemma w16_11_1 : cS2 mc 16 11 1 = 31 := (cBS2_eq 16 11 1).symm.trans wb16_11_1.down
noncomputable def wb16_11_2 : PLift (cBS2 16 11 2 = 28) := ⟨by decide +kernel⟩
lemma w16_11_2 : cS2 mc 16 11 2 = 28 := (cBS2_eq 16 11 2).symm.trans wb16_11_2.down
noncomputable def wb16_11_3 : PLift (cBS2 16 11 3 = 8) := ⟨by decide +kernel⟩
lemma w16_11_3 : cS2 mc 16 11 3 = 8 := (cBS2_eq 16 11 3).symm.trans wb16_11_3.down
noncomputable def wb16_11_4 : PLift (cBS2 16 11 4 = 1) := ⟨by decide +kernel⟩
lemma w16_11_4 : cS2 mc 16 11 4 = 1 := (cBS2_eq 16 11 4).symm.trans wb16_11_4.down
noncomputable def wb16_11_5 : PLift (cBS2 16 11 5 = 1) := ⟨by decide +kernel⟩
lemma w16_11_5 : cS2 mc 16 11 5 = 1 := (cBS2_eq 16 11 5).symm.trans wb16_11_5.down
noncomputable def wb16_12_0 : PLift (cBS2 16 12 0 = 38) := ⟨by decide +kernel⟩
lemma w16_12_0 : cS2 mc 16 12 0 = 38 := (cBS2_eq 16 12 0).symm.trans wb16_12_0.down
noncomputable def wb16_12_1 : PLift (cBS2 16 12 1 = 2) := ⟨by decide +kernel⟩
lemma w16_12_1 : cS2 mc 16 12 1 = 2 := (cBS2_eq 16 12 1).symm.trans wb16_12_1.down
noncomputable def wb16_12_2 : PLift (cBS2 16 12 2 = 8) := ⟨by decide +kernel⟩
lemma w16_12_2 : cS2 mc 16 12 2 = 8 := (cBS2_eq 16 12 2).symm.trans wb16_12_2.down
noncomputable def wb16_12_3 : PLift (cBS2 16 12 3 = 1) := ⟨by decide +kernel⟩
lemma w16_12_3 : cS2 mc 16 12 3 = 1 := (cBS2_eq 16 12 3).symm.trans wb16_12_3.down
noncomputable def wb16_12_4 : PLift (cBS2 16 12 4 = 1) := ⟨by decide +kernel⟩
lemma w16_12_4 : cS2 mc 16 12 4 = 1 := (cBS2_eq 16 12 4).symm.trans wb16_12_4.down
noncomputable def wb16_13_0 : PLift (cBS2 16 13 0 = 13) := ⟨by decide +kernel⟩
lemma w16_13_0 : cS2 mc 16 13 0 = 13 := (cBS2_eq 16 13 0).symm.trans wb16_13_0.down
noncomputable def wb16_13_1 : PLift (cBS2 16 13 1 = 1) := ⟨by decide +kernel⟩
lemma w16_13_1 : cS2 mc 16 13 1 = 1 := (cBS2_eq 16 13 1).symm.trans wb16_13_1.down
noncomputable def wb16_13_2 : PLift (cBS2 16 13 2 = 1) := ⟨by decide +kernel⟩
lemma w16_13_2 : cS2 mc 16 13 2 = 1 := (cBS2_eq 16 13 2).symm.trans wb16_13_2.down
noncomputable def wb16_13_3 : PLift (cBS2 16 13 3 = 1) := ⟨by decide +kernel⟩
lemma w16_13_3 : cS2 mc 16 13 3 = 1 := (cBS2_eq 16 13 3).symm.trans wb16_13_3.down
noncomputable def wb16_14_0 : PLift (cBS2 16 14 0 = 7) := ⟨by decide +kernel⟩
lemma w16_14_0 : cS2 mc 16 14 0 = 7 := (cBS2_eq 16 14 0).symm.trans wb16_14_0.down
noncomputable def wb16_14_1 : PLift (cBS2 16 14 1 = 0) := ⟨by decide +kernel⟩
lemma w16_14_1 : cS2 mc 16 14 1 = 0 := (cBS2_eq 16 14 1).symm.trans wb16_14_1.down
noncomputable def wb16_14_2 : PLift (cBS2 16 14 2 = 1) := ⟨by decide +kernel⟩
lemma w16_14_2 : cS2 mc 16 14 2 = 1 := (cBS2_eq 16 14 2).symm.trans wb16_14_2.down
noncomputable def wb16_15_0 : PLift (cBS2 16 15 0 = 0) := ⟨by decide +kernel⟩
lemma w16_15_0 : cS2 mc 16 15 0 = 0 := (cBS2_eq 16 15 0).symm.trans wb16_15_0.down
noncomputable def wb16_15_1 : PLift (cBS2 16 15 1 = 0) := ⟨by decide +kernel⟩
lemma w16_15_1 : cS2 mc 16 15 1 = 0 := (cBS2_eq 16 15 1).symm.trans wb16_15_1.down
noncomputable def wb16_16_0 : PLift (cBS2 16 16 0 = 1) := ⟨by decide +kernel⟩
lemma w16_16_0 : cS2 mc 16 16 0 = 1 := (cBS2_eq 16 16 0).symm.trans wb16_16_0.down
lemma w16_0 : cS1 mc 16 0 = 190886 := by
  simp [cS1, Finset.sum_range_succ, w16_0_0, w16_0_1, w16_0_2, w16_0_3, w16_0_4, w16_0_5, w16_0_6,
    w16_0_7, w16_0_8, w16_0_9, w16_0_10, w16_0_11, w16_0_12, w16_0_13, w16_0_14, w16_0_15,
    w16_0_16]
lemma w16_1 : cS1 mc 16 1 = 152242 := by
  simp [cS1, Finset.sum_range_succ, w16_1_0, w16_1_1, w16_1_2, w16_1_3, w16_1_4, w16_1_5, w16_1_6,
    w16_1_7, w16_1_8, w16_1_9, w16_1_10, w16_1_11, w16_1_12, w16_1_13, w16_1_14, w16_1_15]
lemma w16_2 : cS1 mc 16 2 = 101074 := by
  simp [cS1, Finset.sum_range_succ, w16_2_0, w16_2_1, w16_2_2, w16_2_3, w16_2_4, w16_2_5, w16_2_6,
    w16_2_7, w16_2_8, w16_2_9, w16_2_10, w16_2_11, w16_2_12, w16_2_13, w16_2_14]
lemma w16_3 : cS1 mc 16 3 = 69716 := by
  simp [cS1, Finset.sum_range_succ, w16_3_0, w16_3_1, w16_3_2, w16_3_3, w16_3_4, w16_3_5, w16_3_6,
    w16_3_7, w16_3_8, w16_3_9, w16_3_10, w16_3_11, w16_3_12, w16_3_13]
lemma w16_4 : cS1 mc 16 4 = 43926 := by
  simp [cS1, Finset.sum_range_succ, w16_4_0, w16_4_1, w16_4_2, w16_4_3, w16_4_4, w16_4_5, w16_4_6,
    w16_4_7, w16_4_8, w16_4_9, w16_4_10, w16_4_11, w16_4_12]
lemma w16_5 : cS1 mc 16 5 = 26578 := by
  simp [cS1, Finset.sum_range_succ, w16_5_0, w16_5_1, w16_5_2, w16_5_3, w16_5_4, w16_5_5, w16_5_6,
    w16_5_7, w16_5_8, w16_5_9, w16_5_10, w16_5_11]
lemma w16_6 : cS1 mc 16 6 = 15292 := by
  simp [cS1, Finset.sum_range_succ, w16_6_0, w16_6_1, w16_6_2, w16_6_3, w16_6_4, w16_6_5, w16_6_6,
    w16_6_7, w16_6_8, w16_6_9, w16_6_10]
lemma w16_7 : cS1 mc 16 7 = 8248 := by
  simp [cS1, Finset.sum_range_succ, w16_7_0, w16_7_1, w16_7_2, w16_7_3, w16_7_4, w16_7_5, w16_7_6,
    w16_7_7, w16_7_8, w16_7_9]
lemma w16_8 : cS1 mc 16 8 = 4081 := by
  simp [cS1, Finset.sum_range_succ, w16_8_0, w16_8_1, w16_8_2, w16_8_3, w16_8_4, w16_8_5, w16_8_6,
    w16_8_7, w16_8_8]
lemma w16_9 : cS1 mc 16 9 = 1790 := by
  simp [cS1, Finset.sum_range_succ, w16_9_0, w16_9_1, w16_9_2, w16_9_3, w16_9_4, w16_9_5, w16_9_6,
    w16_9_7]
lemma w16_10 : cS1 mc 16 10 = 660 := by
  simp [cS1, Finset.sum_range_succ, w16_10_0, w16_10_1, w16_10_2, w16_10_3, w16_10_4, w16_10_5,
    w16_10_6]
lemma w16_11 : cS1 mc 16 11 = 196 := by
  simp [cS1, Finset.sum_range_succ, w16_11_0, w16_11_1, w16_11_2, w16_11_3, w16_11_4, w16_11_5]
lemma w16_12 : cS1 mc 16 12 = 50 := by
  simp [cS1, Finset.sum_range_succ, w16_12_0, w16_12_1, w16_12_2, w16_12_3, w16_12_4]
lemma w16_13 : cS1 mc 16 13 = 16 := by
  simp [cS1, Finset.sum_range_succ, w16_13_0, w16_13_1, w16_13_2, w16_13_3]
lemma w16_14 : cS1 mc 16 14 = 8 := by
  simp [cS1, Finset.sum_range_succ, w16_14_0, w16_14_1, w16_14_2]
lemma w16_15 : cS1 mc 16 15 = 0 := by
  simp [cS1, Finset.sum_range_succ, w16_15_0, w16_15_1]
lemma w16_16 : cS1 mc 16 16 = 1 := by
  simp [cS1, w16_16_0]
lemma w16 : cF mc 16 = 614764 := by
  simp [cF, Finset.sum_range_succ, w16_0, w16_1, w16_2, w16_3, w16_4, w16_5, w16_6, w16_7, w16_8,
    w16_9, w16_10, w16_11, w16_12, w16_13, w16_14, w16_15, w16_16]
noncomputable def wb17_0_0 : PLift (cBS2 17 0 0 = 70019) := ⟨by decide +kernel⟩
lemma w17_0_0 : cS2 mc 17 0 0 = 70019 := (cBS2_eq 17 0 0).symm.trans wb17_0_0.down
noncomputable def wb17_0_1 : PLift (cBS2 17 0 1 = 65001) := ⟨by decide +kernel⟩
lemma w17_0_1 : cS2 mc 17 0 1 = 65001 := (cBS2_eq 17 0 1).symm.trans wb17_0_1.down
noncomputable def wb17_0_2 : PLift (cBS2 17 0 2 = 49129) := ⟨by decide +kernel⟩
lemma w17_0_2 : cS2 mc 17 0 2 = 49129 := (cBS2_eq 17 0 2).symm.trans wb17_0_2.down
noncomputable def wb17_0_3 : PLift (cBS2 17 0 3 = 34354) := ⟨by decide +kernel⟩
lemma w17_0_3 : cS2 mc 17 0 3 = 34354 := (cBS2_eq 17 0 3).symm.trans wb17_0_3.down
noncomputable def wb17_0_4 : PLift (cBS2 17 0 4 = 23399) := ⟨by decide +kernel⟩
lemma w17_0_4 : cS2 mc 17 0 4 = 23399 := (cBS2_eq 17 0 4).symm.trans wb17_0_4.down
noncomputable def wb17_0_5 : PLift (cBS2 17 0 5 = 15448) := ⟨by decide +kernel⟩
lemma w17_0_5 : cS2 mc 17 0 5 = 15448 := (cBS2_eq 17 0 5).symm.trans wb17_0_5.down
noncomputable def wb17_0_6 : PLift (cBS2 17 0 6 = 9821) := ⟨by decide +kernel⟩
lemma w17_0_6 : cS2 mc 17 0 6 = 9821 := (cBS2_eq 17 0 6).symm.trans wb17_0_6.down
noncomputable def wb17_0_7 : PLift (cBS2 17 0 7 = 5958) := ⟨by decide +kernel⟩
lemma w17_0_7 : cS2 mc 17 0 7 = 5958 := (cBS2_eq 17 0 7).symm.trans wb17_0_7.down
noncomputable def wb17_0_8 : PLift (cBS2 17 0 8 = 3404) := ⟨by decide +kernel⟩
lemma w17_0_8 : cS2 mc 17 0 8 = 3404 := (cBS2_eq 17 0 8).symm.trans wb17_0_8.down
noncomputable def wb17_0_9 : PLift (cBS2 17 0 9 = 1795) := ⟨by decide +kernel⟩
lemma w17_0_9 : cS2 mc 17 0 9 = 1795 := (cBS2_eq 17 0 9).symm.trans wb17_0_9.down
noncomputable def wb17_0_10 : PLift (cBS2 17 0 10 = 845) := ⟨by decide +kernel⟩
lemma w17_0_10 : cS2 mc 17 0 10 = 845 := (cBS2_eq 17 0 10).symm.trans wb17_0_10.down
noncomputable def wb17_0_11 : PLift (cBS2 17 0 11 = 334) := ⟨by decide +kernel⟩
lemma w17_0_11 : cS2 mc 17 0 11 = 334 := (cBS2_eq 17 0 11).symm.trans wb17_0_11.down
noncomputable def wb17_0_12 : PLift (cBS2 17 0 12 = 97) := ⟨by decide +kernel⟩
lemma w17_0_12 : cS2 mc 17 0 12 = 97 := (cBS2_eq 17 0 12).symm.trans wb17_0_12.down
noncomputable def wb17_0_13 : PLift (cBS2 17 0 13 = 14) := ⟨by decide +kernel⟩
lemma w17_0_13 : cS2 mc 17 0 13 = 14 := (cBS2_eq 17 0 13).symm.trans wb17_0_13.down
noncomputable def wb17_0_14 : PLift (cBS2 17 0 14 = 0) := ⟨by decide +kernel⟩
lemma w17_0_14 : cS2 mc 17 0 14 = 0 := (cBS2_eq 17 0 14).symm.trans wb17_0_14.down
noncomputable def wb17_0_15 : PLift (cBS2 17 0 15 = 0) := ⟨by decide +kernel⟩
lemma w17_0_15 : cS2 mc 17 0 15 = 0 := (cBS2_eq 17 0 15).symm.trans wb17_0_15.down
noncomputable def wb17_0_16 : PLift (cBS2 17 0 16 = 0) := ⟨by decide +kernel⟩
lemma w17_0_16 : cS2 mc 17 0 16 = 0 := (cBS2_eq 17 0 16).symm.trans wb17_0_16.down
noncomputable def wb17_0_17 : PLift (cBS2 17 0 17 = 0) := ⟨by decide +kernel⟩
lemma w17_0_17 : cS2 mc 17 0 17 = 0 := (cBS2_eq 17 0 17).symm.trans wb17_0_17.down
noncomputable def wb17_1_0 : PLift (cBS2 17 1 0 = 63787) := ⟨by decide +kernel⟩
lemma w17_1_0 : cS2 mc 17 1 0 = 63787 := (cBS2_eq 17 1 0).symm.trans wb17_1_0.down
noncomputable def wb17_1_1 : PLift (cBS2 17 1 1 = 50769) := ⟨by decide +kernel⟩
lemma w17_1_1 : cS2 mc 17 1 1 = 50769 := (cBS2_eq 17 1 1).symm.trans wb17_1_1.down
noncomputable def wb17_1_2 : PLift (cBS2 17 1 2 = 37459) := ⟨by decide +kernel⟩
lemma w17_1_2 : cS2 mc 17 1 2 = 37459 := (cBS2_eq 17 1 2).symm.trans wb17_1_2.down
noncomputable def wb17_1_3 : PLift (cBS2 17 1 3 = 25982) := ⟨by decide +kernel⟩
lemma w17_1_3 : cS2 mc 17 1 3 = 25982 := (cBS2_eq 17 1 3).symm.trans wb17_1_3.down
noncomputable def wb17_1_4 : PLift (cBS2 17 1 4 = 17557) := ⟨by decide +kernel⟩
lemma w17_1_4 : cS2 mc 17 1 4 = 17557 := (cBS2_eq 17 1 4).symm.trans wb17_1_4.down
noncomputable def wb17_1_5 : PLift (cBS2 17 1 5 = 11504) := ⟨by decide +kernel⟩
lemma w17_1_5 : cS2 mc 17 1 5 = 11504 := (cBS2_eq 17 1 5).symm.trans wb17_1_5.down
noncomputable def wb17_1_6 : PLift (cBS2 17 1 6 = 7263) := ⟨by decide +kernel⟩
lemma w17_1_6 : cS2 mc 17 1 6 = 7263 := (cBS2_eq 17 1 6).symm.trans wb17_1_6.down
noncomputable def wb17_1_7 : PLift (cBS2 17 1 7 = 4379) := ⟨by decide +kernel⟩
lemma w17_1_7 : cS2 mc 17 1 7 = 4379 := (cBS2_eq 17 1 7).symm.trans wb17_1_7.down
noncomputable def wb17_1_8 : PLift (cBS2 17 1 8 = 2488) := ⟨by decide +kernel⟩
lemma w17_1_8 : cS2 mc 17 1 8 = 2488 := (cBS2_eq 17 1 8).symm.trans wb17_1_8.down
noncomputable def wb17_1_9 : PLift (cBS2 17 1 9 = 1304) := ⟨by decide +kernel⟩
lemma w17_1_9 : cS2 mc 17 1 9 = 1304 := (cBS2_eq 17 1 9).symm.trans wb17_1_9.down
noncomputable def wb17_1_10 : PLift (cBS2 17 1 10 = 607) := ⟨by decide +kernel⟩
lemma w17_1_10 : cS2 mc 17 1 10 = 607 := (cBS2_eq 17 1 10).symm.trans wb17_1_10.down
noncomputable def wb17_1_11 : PLift (cBS2 17 1 11 = 232) := ⟨by decide +kernel⟩
lemma w17_1_11 : cS2 mc 17 1 11 = 232 := (cBS2_eq 17 1 11).symm.trans wb17_1_11.down
noncomputable def wb17_1_12 : PLift (cBS2 17 1 12 = 61) := ⟨by decide +kernel⟩
lemma w17_1_12 : cS2 mc 17 1 12 = 61 := (cBS2_eq 17 1 12).symm.trans wb17_1_12.down
noncomputable def wb17_1_13 : PLift (cBS2 17 1 13 = 10) := ⟨by decide +kernel⟩
lemma w17_1_13 : cS2 mc 17 1 13 = 10 := (cBS2_eq 17 1 13).symm.trans wb17_1_13.down
noncomputable def wb17_1_14 : PLift (cBS2 17 1 14 = 1) := ⟨by decide +kernel⟩
lemma w17_1_14 : cS2 mc 17 1 14 = 1 := (cBS2_eq 17 1 14).symm.trans wb17_1_14.down
noncomputable def wb17_1_15 : PLift (cBS2 17 1 15 = 0) := ⟨by decide +kernel⟩
lemma w17_1_15 : cS2 mc 17 1 15 = 0 := (cBS2_eq 17 1 15).symm.trans wb17_1_15.down
noncomputable def wb17_1_16 : PLift (cBS2 17 1 16 = 0) := ⟨by decide +kernel⟩
lemma w17_1_16 : cS2 mc 17 1 16 = 0 := (cBS2_eq 17 1 16).symm.trans wb17_1_16.down
noncomputable def wb17_2_0 : PLift (cBS2 17 2 0 = 45134) := ⟨by decide +kernel⟩
lemma w17_2_0 : cS2 mc 17 2 0 = 45134 := (cBS2_eq 17 2 0).symm.trans wb17_2_0.down
noncomputable def wb17_2_1 : PLift (cBS2 17 2 1 = 35720) := ⟨by decide +kernel⟩
lemma w17_2_1 : cS2 mc 17 2 1 = 35720 := (cBS2_eq 17 2 1).symm.trans wb17_2_1.down
noncomputable def wb17_2_2 : PLift (cBS2 17 2 2 = 25982) := ⟨by decide +kernel⟩
lemma w17_2_2 : cS2 mc 17 2 2 = 25982 := (cBS2_eq 17 2 2).symm.trans wb17_2_2.down
noncomputable def wb17_2_3 : PLift (cBS2 17 2 3 = 17557) := ⟨by decide +kernel⟩
lemma w17_2_3 : cS2 mc 17 2 3 = 17557 := (cBS2_eq 17 2 3).symm.trans wb17_2_3.down
noncomputable def wb17_2_4 : PLift (cBS2 17 2 4 = 11504) := ⟨by decide +kernel⟩
lemma w17_2_4 : cS2 mc 17 2 4 = 11504 := (cBS2_eq 17 2 4).symm.trans wb17_2_4.down
noncomputable def wb17_2_5 : PLift (cBS2 17 2 5 = 7263) := ⟨by decide +kernel⟩
lemma w17_2_5 : cS2 mc 17 2 5 = 7263 := (cBS2_eq 17 2 5).symm.trans wb17_2_5.down
noncomputable def wb17_2_6 : PLift (cBS2 17 2 6 = 4379) := ⟨by decide +kernel⟩
lemma w17_2_6 : cS2 mc 17 2 6 = 4379 := (cBS2_eq 17 2 6).symm.trans wb17_2_6.down
noncomputable def wb17_2_7 : PLift (cBS2 17 2 7 = 2488) := ⟨by decide +kernel⟩
lemma w17_2_7 : cS2 mc 17 2 7 = 2488 := (cBS2_eq 17 2 7).symm.trans wb17_2_7.down
noncomputable def wb17_2_8 : PLift (cBS2 17 2 8 = 1304) := ⟨by decide +kernel⟩
lemma w17_2_8 : cS2 mc 17 2 8 = 1304 := (cBS2_eq 17 2 8).symm.trans wb17_2_8.down
noncomputable def wb17_2_9 : PLift (cBS2 17 2 9 = 607) := ⟨by decide +kernel⟩
lemma w17_2_9 : cS2 mc 17 2 9 = 607 := (cBS2_eq 17 2 9).symm.trans wb17_2_9.down
noncomputable def wb17_2_10 : PLift (cBS2 17 2 10 = 232) := ⟨by decide +kernel⟩
lemma w17_2_10 : cS2 mc 17 2 10 = 232 := (cBS2_eq 17 2 10).symm.trans wb17_2_10.down
noncomputable def wb17_2_11 : PLift (cBS2 17 2 11 = 61) := ⟨by decide +kernel⟩
lemma w17_2_11 : cS2 mc 17 2 11 = 61 := (cBS2_eq 17 2 11).symm.trans wb17_2_11.down
noncomputable def wb17_2_12 : PLift (cBS2 17 2 12 = 10) := ⟨by decide +kernel⟩
lemma w17_2_12 : cS2 mc 17 2 12 = 10 := (cBS2_eq 17 2 12).symm.trans wb17_2_12.down
noncomputable def wb17_2_13 : PLift (cBS2 17 2 13 = 1) := ⟨by decide +kernel⟩
lemma w17_2_13 : cS2 mc 17 2 13 = 1 := (cBS2_eq 17 2 13).symm.trans wb17_2_13.down
noncomputable def wb17_2_14 : PLift (cBS2 17 2 14 = 0) := ⟨by decide +kernel⟩
lemma w17_2_14 : cS2 mc 17 2 14 = 0 := (cBS2_eq 17 2 14).symm.trans wb17_2_14.down
noncomputable def wb17_2_15 : PLift (cBS2 17 2 15 = 0) := ⟨by decide +kernel⟩
lemma w17_2_15 : cS2 mc 17 2 15 = 0 := (cBS2_eq 17 2 15).symm.trans wb17_2_15.down
noncomputable def wb17_3_0 : PLift (cBS2 17 3 0 = 34420) := ⟨by decide +kernel⟩
lemma w17_3_0 : cS2 mc 17 3 0 = 34420 := (cBS2_eq 17 3 0).symm.trans wb17_3_0.down
noncomputable def wb17_3_1 : PLift (cBS2 17 3 1 = 24953) := ⟨by decide +kernel⟩
lemma w17_3_1 : cS2 mc 17 3 1 = 24953 := (cBS2_eq 17 3 1).symm.trans wb17_3_1.down
noncomputable def wb17_3_2 : PLift (cBS2 17 3 2 = 18079) := ⟨by decide +kernel⟩
lemma w17_3_2 : cS2 mc 17 3 2 = 18079 := (cBS2_eq 17 3 2).symm.trans wb17_3_2.down
noncomputable def wb17_3_3 : PLift (cBS2 17 3 3 = 11938) := ⟨by decide +kernel⟩
lemma w17_3_3 : cS2 mc 17 3 3 = 11938 := (cBS2_eq 17 3 3).symm.trans wb17_3_3.down
noncomputable def wb17_3_4 : PLift (cBS2 17 3 4 = 7617) := ⟨by decide +kernel⟩
lemma w17_3_4 : cS2 mc 17 3 4 = 7617 := (cBS2_eq 17 3 4).symm.trans wb17_3_4.down
noncomputable def wb17_3_5 : PLift (cBS2 17 3 5 = 4661) := ⟨by decide +kernel⟩
lemma w17_3_5 : cS2 mc 17 3 5 = 4661 := (cBS2_eq 17 3 5).symm.trans wb17_3_5.down
noncomputable def wb17_3_6 : PLift (cBS2 17 3 6 = 2706) := ⟨by decide +kernel⟩
lemma w17_3_6 : cS2 mc 17 3 6 = 2706 := (cBS2_eq 17 3 6).symm.trans wb17_3_6.down
noncomputable def wb17_3_7 : PLift (cBS2 17 3 7 = 1466) := ⟨by decide +kernel⟩
lemma w17_3_7 : cS2 mc 17 3 7 = 1466 := (cBS2_eq 17 3 7).symm.trans wb17_3_7.down
noncomputable def wb17_3_8 : PLift (cBS2 17 3 8 = 721) := ⟨by decide +kernel⟩
lemma w17_3_8 : cS2 mc 17 3 8 = 721 := (cBS2_eq 17 3 8).symm.trans wb17_3_8.down
noncomputable def wb17_3_9 : PLift (cBS2 17 3 9 = 306) := ⟨by decide +kernel⟩
lemma w17_3_9 : cS2 mc 17 3 9 = 306 := (cBS2_eq 17 3 9).symm.trans wb17_3_9.down
noncomputable def wb17_3_10 : PLift (cBS2 17 3 10 = 103) := ⟨by decide +kernel⟩
lemma w17_3_10 : cS2 mc 17 3 10 = 103 := (cBS2_eq 17 3 10).symm.trans wb17_3_10.down
noncomputable def wb17_3_11 : PLift (cBS2 17 3 11 = 28) := ⟨by decide +kernel⟩
lemma w17_3_11 : cS2 mc 17 3 11 = 28 := (cBS2_eq 17 3 11).symm.trans wb17_3_11.down
noncomputable def wb17_3_12 : PLift (cBS2 17 3 12 = 8) := ⟨by decide +kernel⟩
lemma w17_3_12 : cS2 mc 17 3 12 = 8 := (cBS2_eq 17 3 12).symm.trans wb17_3_12.down
noncomputable def wb17_3_13 : PLift (cBS2 17 3 13 = 1) := ⟨by decide +kernel⟩
lemma w17_3_13 : cS2 mc 17 3 13 = 1 := (cBS2_eq 17 3 13).symm.trans wb17_3_13.down
noncomputable def wb17_3_14 : PLift (cBS2 17 3 14 = 1) := ⟨by decide +kernel⟩
lemma w17_3_14 : cS2 mc 17 3 14 = 1 := (cBS2_eq 17 3 14).symm.trans wb17_3_14.down
noncomputable def wb17_4_0 : PLift (cBS2 17 4 0 = 23457) := ⟨by decide +kernel⟩
lemma w17_4_0 : cS2 mc 17 4 0 = 23457 := (cBS2_eq 17 4 0).symm.trans wb17_4_0.down
noncomputable def wb17_4_1 : PLift (cBS2 17 4 1 = 16703) := ⟨by decide +kernel⟩
lemma w17_4_1 : cS2 mc 17 4 1 = 16703 := (cBS2_eq 17 4 1).symm.trans wb17_4_1.down
noncomputable def wb17_4_2 : PLift (cBS2 17 4 2 = 11938) := ⟨by decide +kernel⟩
lemma w17_4_2 : cS2 mc 17 4 2 = 11938 := (cBS2_eq 17 4 2).symm.trans wb17_4_2.down
noncomputable def wb17_4_3 : PLift (cBS2 17 4 3 = 7617) := ⟨by decide +kernel⟩
lemma w17_4_3 : cS2 mc 17 4 3 = 7617 := (cBS2_eq 17 4 3).symm.trans wb17_4_3.down
noncomputable def wb17_4_4 : PLift (cBS2 17 4 4 = 4661) := ⟨by decide +kernel⟩
lemma w17_4_4 : cS2 mc 17 4 4 = 4661 := (cBS2_eq 17 4 4).symm.trans wb17_4_4.down
noncomputable def wb17_4_5 : PLift (cBS2 17 4 5 = 2706) := ⟨by decide +kernel⟩
lemma w17_4_5 : cS2 mc 17 4 5 = 2706 := (cBS2_eq 17 4 5).symm.trans wb17_4_5.down
noncomputable def wb17_4_6 : PLift (cBS2 17 4 6 = 1466) := ⟨by decide +kernel⟩
lemma w17_4_6 : cS2 mc 17 4 6 = 1466 := (cBS2_eq 17 4 6).symm.trans wb17_4_6.down
noncomputable def wb17_4_7 : PLift (cBS2 17 4 7 = 721) := ⟨by decide +kernel⟩
lemma w17_4_7 : cS2 mc 17 4 7 = 721 := (cBS2_eq 17 4 7).symm.trans wb17_4_7.down
noncomputable def wb17_4_8 : PLift (cBS2 17 4 8 = 306) := ⟨by decide +kernel⟩
lemma w17_4_8 : cS2 mc 17 4 8 = 306 := (cBS2_eq 17 4 8).symm.trans wb17_4_8.down
noncomputable def wb17_4_9 : PLift (cBS2 17 4 9 = 103) := ⟨by decide +kernel⟩
lemma w17_4_9 : cS2 mc 17 4 9 = 103 := (cBS2_eq 17 4 9).symm.trans wb17_4_9.down
noncomputable def wb17_4_10 : PLift (cBS2 17 4 10 = 28) := ⟨by decide +kernel⟩
lemma w17_4_10 : cS2 mc 17 4 10 = 28 := (cBS2_eq 17 4 10).symm.trans wb17_4_10.down
noncomputable def wb17_4_11 : PLift (cBS2 17 4 11 = 8) := ⟨by decide +kernel⟩
lemma w17_4_11 : cS2 mc 17 4 11 = 8 := (cBS2_eq 17 4 11).symm.trans wb17_4_11.down
noncomputable def wb17_4_12 : PLift (cBS2 17 4 12 = 1) := ⟨by decide +kernel⟩
lemma w17_4_12 : cS2 mc 17 4 12 = 1 := (cBS2_eq 17 4 12).symm.trans wb17_4_12.down
noncomputable def wb17_4_13 : PLift (cBS2 17 4 13 = 1) := ⟨by decide +kernel⟩
lemma w17_4_13 : cS2 mc 17 4 13 = 1 := (cBS2_eq 17 4 13).symm.trans wb17_4_13.down
noncomputable def wb17_5_0 : PLift (cBS2 17 5 0 = 15499) := ⟨by decide +kernel⟩
lemma w17_5_0 : cS2 mc 17 5 0 = 15499 := (cBS2_eq 17 5 0).symm.trans wb17_5_0.down
noncomputable def wb17_5_1 : PLift (cBS2 17 5 1 = 10809) := ⟨by decide +kernel⟩
lemma w17_5_1 : cS2 mc 17 5 1 = 10809 := (cBS2_eq 17 5 1).symm.trans wb17_5_1.down
noncomputable def wb17_5_2 : PLift (cBS2 17 5 2 = 7617) := ⟨by decide +kernel⟩
lemma w17_5_2 : cS2 mc 17 5 2 = 7617 := (cBS2_eq 17 5 2).symm.trans wb17_5_2.down
noncomputable def wb17_5_3 : PLift (cBS2 17 5 3 = 4661) := ⟨by decide +kernel⟩
lemma w17_5_3 : cS2 mc 17 5 3 = 4661 := (cBS2_eq 17 5 3).symm.trans wb17_5_3.down
noncomputable def wb17_5_4 : PLift (cBS2 17 5 4 = 2706) := ⟨by decide +kernel⟩
lemma w17_5_4 : cS2 mc 17 5 4 = 2706 := (cBS2_eq 17 5 4).symm.trans wb17_5_4.down
noncomputable def wb17_5_5 : PLift (cBS2 17 5 5 = 1466) := ⟨by decide +kernel⟩
lemma w17_5_5 : cS2 mc 17 5 5 = 1466 := (cBS2_eq 17 5 5).symm.trans wb17_5_5.down
noncomputable def wb17_5_6 : PLift (cBS2 17 5 6 = 721) := ⟨by decide +kernel⟩
lemma w17_5_6 : cS2 mc 17 5 6 = 721 := (cBS2_eq 17 5 6).symm.trans wb17_5_6.down
noncomputable def wb17_5_7 : PLift (cBS2 17 5 7 = 306) := ⟨by decide +kernel⟩
lemma w17_5_7 : cS2 mc 17 5 7 = 306 := (cBS2_eq 17 5 7).symm.trans wb17_5_7.down
noncomputable def wb17_5_8 : PLift (cBS2 17 5 8 = 103) := ⟨by decide +kernel⟩
lemma w17_5_8 : cS2 mc 17 5 8 = 103 := (cBS2_eq 17 5 8).symm.trans wb17_5_8.down
noncomputable def wb17_5_9 : PLift (cBS2 17 5 9 = 28) := ⟨by decide +kernel⟩
lemma w17_5_9 : cS2 mc 17 5 9 = 28 := (cBS2_eq 17 5 9).symm.trans wb17_5_9.down
noncomputable def wb17_5_10 : PLift (cBS2 17 5 10 = 8) := ⟨by decide +kernel⟩
lemma w17_5_10 : cS2 mc 17 5 10 = 8 := (cBS2_eq 17 5 10).symm.trans wb17_5_10.down
noncomputable def wb17_5_11 : PLift (cBS2 17 5 11 = 1) := ⟨by decide +kernel⟩
lemma w17_5_11 : cS2 mc 17 5 11 = 1 := (cBS2_eq 17 5 11).symm.trans wb17_5_11.down
noncomputable def wb17_5_12 : PLift (cBS2 17 5 12 = 1) := ⟨by decide +kernel⟩
lemma w17_5_12 : cS2 mc 17 5 12 = 1 := (cBS2_eq 17 5 12).symm.trans wb17_5_12.down
noncomputable def wb17_6_0 : PLift (cBS2 17 6 0 = 9866) := ⟨by decide +kernel⟩
lemma w17_6_0 : cS2 mc 17 6 0 = 9866 := (cBS2_eq 17 6 0).symm.trans wb17_6_0.down
noncomputable def wb17_6_1 : PLift (cBS2 17 6 1 = 6711) := ⟨by decide +kernel⟩
lemma w17_6_1 : cS2 mc 17 6 1 = 6711 := (cBS2_eq 17 6 1).symm.trans wb17_6_1.down
noncomputable def wb17_6_2 : PLift (cBS2 17 6 2 = 4661) := ⟨by decide +kernel⟩
lemma w17_6_2 : cS2 mc 17 6 2 = 4661 := (cBS2_eq 17 6 2).symm.trans wb17_6_2.down
noncomputable def wb17_6_3 : PLift (cBS2 17 6 3 = 2706) := ⟨by decide +kernel⟩
lemma w17_6_3 : cS2 mc 17 6 3 = 2706 := (cBS2_eq 17 6 3).symm.trans wb17_6_3.down
noncomputable def wb17_6_4 : PLift (cBS2 17 6 4 = 1466) := ⟨by decide +kernel⟩
lemma w17_6_4 : cS2 mc 17 6 4 = 1466 := (cBS2_eq 17 6 4).symm.trans wb17_6_4.down
noncomputable def wb17_6_5 : PLift (cBS2 17 6 5 = 721) := ⟨by decide +kernel⟩
lemma w17_6_5 : cS2 mc 17 6 5 = 721 := (cBS2_eq 17 6 5).symm.trans wb17_6_5.down
noncomputable def wb17_6_6 : PLift (cBS2 17 6 6 = 306) := ⟨by decide +kernel⟩
lemma w17_6_6 : cS2 mc 17 6 6 = 306 := (cBS2_eq 17 6 6).symm.trans wb17_6_6.down
noncomputable def wb17_6_7 : PLift (cBS2 17 6 7 = 103) := ⟨by decide +kernel⟩
lemma w17_6_7 : cS2 mc 17 6 7 = 103 := (cBS2_eq 17 6 7).symm.trans wb17_6_7.down
noncomputable def wb17_6_8 : PLift (cBS2 17 6 8 = 28) := ⟨by decide +kernel⟩
lemma w17_6_8 : cS2 mc 17 6 8 = 28 := (cBS2_eq 17 6 8).symm.trans wb17_6_8.down
noncomputable def wb17_6_9 : PLift (cBS2 17 6 9 = 8) := ⟨by decide +kernel⟩
lemma w17_6_9 : cS2 mc 17 6 9 = 8 := (cBS2_eq 17 6 9).symm.trans wb17_6_9.down
noncomputable def wb17_6_10 : PLift (cBS2 17 6 10 = 1) := ⟨by decide +kernel⟩
lemma w17_6_10 : cS2 mc 17 6 10 = 1 := (cBS2_eq 17 6 10).symm.trans wb17_6_10.down
noncomputable def wb17_6_11 : PLift (cBS2 17 6 11 = 1) := ⟨by decide +kernel⟩
lemma w17_6_11 : cS2 mc 17 6 11 = 1 := (cBS2_eq 17 6 11).symm.trans wb17_6_11.down
noncomputable def wb17_7_0 : PLift (cBS2 17 7 0 = 5998) := ⟨by decide +kernel⟩
lemma w17_7_0 : cS2 mc 17 7 0 = 5998 := (cBS2_eq 17 7 0).symm.trans wb17_7_0.down
noncomputable def wb17_7_1 : PLift (cBS2 17 7 1 = 3954) := ⟨by decide +kernel⟩
lemma w17_7_1 : cS2 mc 17 7 1 = 3954 := (cBS2_eq 17 7 1).symm.trans wb17_7_1.down
noncomputable def wb17_7_2 : PLift (cBS2 17 7 2 = 2706) := ⟨by decide +kernel⟩
lemma w17_7_2 : cS2 mc 17 7 2 = 2706 := (cBS2_eq 17 7 2).symm.trans wb17_7_2.down
noncomputable def wb17_7_3 : PLift (cBS2 17 7 3 = 1466) := ⟨by decide +kernel⟩
lemma w17_7_3 : cS2 mc 17 7 3 = 1466 := (cBS2_eq 17 7 3).symm.trans wb17_7_3.down
noncomputable def wb17_7_4 : PLift (cBS2 17 7 4 = 721) := ⟨by decide +kernel⟩
lemma w17_7_4 : cS2 mc 17 7 4 = 721 := (cBS2_eq 17 7 4).symm.trans wb17_7_4.down
noncomputable def wb17_7_5 : PLift (cBS2 17 7 5 = 306) := ⟨by decide +kernel⟩
lemma w17_7_5 : cS2 mc 17 7 5 = 306 := (cBS2_eq 17 7 5).symm.trans wb17_7_5.down
noncomputable def wb17_7_6 : PLift (cBS2 17 7 6 = 103) := ⟨by decide +kernel⟩
lemma w17_7_6 : cS2 mc 17 7 6 = 103 := (cBS2_eq 17 7 6).symm.trans wb17_7_6.down
noncomputable def wb17_7_7 : PLift (cBS2 17 7 7 = 28) := ⟨by decide +kernel⟩
lemma w17_7_7 : cS2 mc 17 7 7 = 28 := (cBS2_eq 17 7 7).symm.trans wb17_7_7.down
noncomputable def wb17_7_8 : PLift (cBS2 17 7 8 = 8) := ⟨by decide +kernel⟩
lemma w17_7_8 : cS2 mc 17 7 8 = 8 := (cBS2_eq 17 7 8).symm.trans wb17_7_8.down
noncomputable def wb17_7_9 : PLift (cBS2 17 7 9 = 1) := ⟨by decide +kernel⟩
lemma w17_7_9 : cS2 mc 17 7 9 = 1 := (cBS2_eq 17 7 9).symm.trans wb17_7_9.down
noncomputable def wb17_7_10 : PLift (cBS2 17 7 10 = 1) := ⟨by decide +kernel⟩
lemma w17_7_10 : cS2 mc 17 7 10 = 1 := (cBS2_eq 17 7 10).symm.trans wb17_7_10.down
noncomputable def wb17_8_0 : PLift (cBS2 17 8 0 = 3440) := ⟨by decide +kernel⟩
lemma w17_8_0 : cS2 mc 17 8 0 = 3440 := (cBS2_eq 17 8 0).symm.trans wb17_8_0.down
noncomputable def wb17_8_1 : PLift (cBS2 17 8 1 = 2174) := ⟨by decide +kernel⟩
lemma w17_8_1 : cS2 mc 17 8 1 = 2174 := (cBS2_eq 17 8 1).symm.trans wb17_8_1.down
noncomputable def wb17_8_2 : PLift (cBS2 17 8 2 = 1466) := ⟨by decide +kernel⟩
lemma w17_8_2 : cS2 mc 17 8 2 = 1466 := (cBS2_eq 17 8 2).symm.trans wb17_8_2.down
noncomputable def wb17_8_3 : PLift (cBS2 17 8 3 = 721) := ⟨by decide +kernel⟩
lemma w17_8_3 : cS2 mc 17 8 3 = 721 := (cBS2_eq 17 8 3).symm.trans wb17_8_3.down
noncomputable def wb17_8_4 : PLift (cBS2 17 8 4 = 306) := ⟨by decide +kernel⟩
lemma w17_8_4 : cS2 mc 17 8 4 = 306 := (cBS2_eq 17 8 4).symm.trans wb17_8_4.down
noncomputable def wb17_8_5 : PLift (cBS2 17 8 5 = 103) := ⟨by decide +kernel⟩
lemma w17_8_5 : cS2 mc 17 8 5 = 103 := (cBS2_eq 17 8 5).symm.trans wb17_8_5.down
noncomputable def wb17_8_6 : PLift (cBS2 17 8 6 = 28) := ⟨by decide +kernel⟩
lemma w17_8_6 : cS2 mc 17 8 6 = 28 := (cBS2_eq 17 8 6).symm.trans wb17_8_6.down
noncomputable def wb17_8_7 : PLift (cBS2 17 8 7 = 8) := ⟨by decide +kernel⟩
lemma w17_8_7 : cS2 mc 17 8 7 = 8 := (cBS2_eq 17 8 7).symm.trans wb17_8_7.down
noncomputable def wb17_8_8 : PLift (cBS2 17 8 8 = 1) := ⟨by decide +kernel⟩
lemma w17_8_8 : cS2 mc 17 8 8 = 1 := (cBS2_eq 17 8 8).symm.trans wb17_8_8.down
noncomputable def wb17_8_9 : PLift (cBS2 17 8 9 = 1) := ⟨by decide +kernel⟩
lemma w17_8_9 : cS2 mc 17 8 9 = 1 := (cBS2_eq 17 8 9).symm.trans wb17_8_9.down
noncomputable def wb17_9_0 : PLift (cBS2 17 9 0 = 1828) := ⟨by decide +kernel⟩
lemma w17_9_0 : cS2 mc 17 9 0 = 1828 := (cBS2_eq 17 9 0).symm.trans wb17_9_0.down
noncomputable def wb17_9_1 : PLift (cBS2 17 9 1 = 1085) := ⟨by decide +kernel⟩
lemma w17_9_1 : cS2 mc 17 9 1 = 1085 := (cBS2_eq 17 9 1).symm.trans wb17_9_1.down
noncomputable def wb17_9_2 : PLift (cBS2 17 9 2 = 721) := ⟨by decide +kernel⟩
lemma w17_9_2 : cS2 mc 17 9 2 = 721 := (cBS2_eq 17 9 2).symm.trans wb17_9_2.down
noncomputable def wb17_9_3 : PLift (cBS2 17 9 3 = 306) := ⟨by decide +kernel⟩
lemma w17_9_3 : cS2 mc 17 9 3 = 306 := (cBS2_eq 17 9 3).symm.trans wb17_9_3.down
noncomputable def wb17_9_4 : PLift (cBS2 17 9 4 = 103) := ⟨by decide +kernel⟩
lemma w17_9_4 : cS2 mc 17 9 4 = 103 := (cBS2_eq 17 9 4).symm.trans wb17_9_4.down
noncomputable def wb17_9_5 : PLift (cBS2 17 9 5 = 28) := ⟨by decide +kernel⟩
lemma w17_9_5 : cS2 mc 17 9 5 = 28 := (cBS2_eq 17 9 5).symm.trans wb17_9_5.down
noncomputable def wb17_9_6 : PLift (cBS2 17 9 6 = 8) := ⟨by decide +kernel⟩
lemma w17_9_6 : cS2 mc 17 9 6 = 8 := (cBS2_eq 17 9 6).symm.trans wb17_9_6.down
noncomputable def wb17_9_7 : PLift (cBS2 17 9 7 = 1) := ⟨by decide +kernel⟩
lemma w17_9_7 : cS2 mc 17 9 7 = 1 := (cBS2_eq 17 9 7).symm.trans wb17_9_7.down
noncomputable def wb17_9_8 : PLift (cBS2 17 9 8 = 1) := ⟨by decide +kernel⟩
lemma w17_9_8 : cS2 mc 17 9 8 = 1 := (cBS2_eq 17 9 8).symm.trans wb17_9_8.down
noncomputable def wb17_10_0 : PLift (cBS2 17 10 0 = 876) := ⟨by decide +kernel⟩
lemma w17_10_0 : cS2 mc 17 10 0 = 876 := (cBS2_eq 17 10 0).symm.trans wb17_10_0.down
noncomputable def wb17_10_1 : PLift (cBS2 17 10 1 = 467) := ⟨by decide +kernel⟩
lemma w17_10_1 : cS2 mc 17 10 1 = 467 := (cBS2_eq 17 10 1).symm.trans wb17_10_1.down
noncomputable def wb17_10_2 : PLift (cBS2 17 10 2 = 306) := ⟨by decide +kernel⟩
lemma w17_10_2 : cS2 mc 17 10 2 = 306 := (cBS2_eq 17 10 2).symm.trans wb17_10_2.down
noncomputable def wb17_10_3 : PLift (cBS2 17 10 3 = 103) := ⟨by decide +kernel⟩
lemma w17_10_3 : cS2 mc 17 10 3 = 103 := (cBS2_eq 17 10 3).symm.trans wb17_10_3.down
noncomputable def wb17_10_4 : PLift (cBS2 17 10 4 = 28) := ⟨by decide +kernel⟩
lemma w17_10_4 : cS2 mc 17 10 4 = 28 := (cBS2_eq 17 10 4).symm.trans wb17_10_4.down
noncomputable def wb17_10_5 : PLift (cBS2 17 10 5 = 8) := ⟨by decide +kernel⟩
lemma w17_10_5 : cS2 mc 17 10 5 = 8 := (cBS2_eq 17 10 5).symm.trans wb17_10_5.down
noncomputable def wb17_10_6 : PLift (cBS2 17 10 6 = 1) := ⟨by decide +kernel⟩
lemma w17_10_6 : cS2 mc 17 10 6 = 1 := (cBS2_eq 17 10 6).symm.trans wb17_10_6.down
noncomputable def wb17_10_7 : PLift (cBS2 17 10 7 = 1) := ⟨by decide +kernel⟩
lemma w17_10_7 : cS2 mc 17 10 7 = 1 := (cBS2_eq 17 10 7).symm.trans wb17_10_7.down
noncomputable def wb17_11_0 : PLift (cBS2 17 11 0 = 364) := ⟨by decide +kernel⟩
lemma w17_11_0 : cS2 mc 17 11 0 = 364 := (cBS2_eq 17 11 0).symm.trans wb17_11_0.down
noncomputable def wb17_11_1 : PLift (cBS2 17 11 1 = 155) := ⟨by decide +kernel⟩
lemma w17_11_1 : cS2 mc 17 11 1 = 155 := (cBS2_eq 17 11 1).symm.trans wb17_11_1.down
noncomputable def wb17_11_2 : PLift (cBS2 17 11 2 = 103) := ⟨by decide +kernel⟩
lemma w17_11_2 : cS2 mc 17 11 2 = 103 := (cBS2_eq 17 11 2).symm.trans wb17_11_2.down
noncomputable def wb17_11_3 : PLift (cBS2 17 11 3 = 28) := ⟨by decide +kernel⟩
lemma w17_11_3 : cS2 mc 17 11 3 = 28 := (cBS2_eq 17 11 3).symm.trans wb17_11_3.down
noncomputable def wb17_11_4 : PLift (cBS2 17 11 4 = 8) := ⟨by decide +kernel⟩
lemma w17_11_4 : cS2 mc 17 11 4 = 8 := (cBS2_eq 17 11 4).symm.trans wb17_11_4.down
noncomputable def wb17_11_5 : PLift (cBS2 17 11 5 = 1) := ⟨by decide +kernel⟩
lemma w17_11_5 : cS2 mc 17 11 5 = 1 := (cBS2_eq 17 11 5).symm.trans wb17_11_5.down
noncomputable def wb17_11_6 : PLift (cBS2 17 11 6 = 1) := ⟨by decide +kernel⟩
lemma w17_11_6 : cS2 mc 17 11 6 = 1 := (cBS2_eq 17 11 6).symm.trans wb17_11_6.down
noncomputable def wb17_12_0 : PLift (cBS2 17 12 0 = 127) := ⟨by decide +kernel⟩
lemma w17_12_0 : cS2 mc 17 12 0 = 127 := (cBS2_eq 17 12 0).symm.trans wb17_12_0.down
noncomputable def wb17_12_1 : PLift (cBS2 17 12 1 = 31) := ⟨by decide +kernel⟩
lemma w17_12_1 : cS2 mc 17 12 1 = 31 := (cBS2_eq 17 12 1).symm.trans wb17_12_1.down
noncomputable def wb17_12_2 : PLift (cBS2 17 12 2 = 28) := ⟨by decide +kernel⟩
lemma w17_12_2 : cS2 mc 17 12 2 = 28 := (cBS2_eq 17 12 2).symm.trans wb17_12_2.down
noncomputable def wb17_12_3 : PLift (cBS2 17 12 3 = 8) := ⟨by decide +kernel⟩
lemma w17_12_3 : cS2 mc 17 12 3 = 8 := (cBS2_eq 17 12 3).symm.trans wb17_12_3.down
noncomputable def wb17_12_4 : PLift (cBS2 17 12 4 = 1) := ⟨by decide +kernel⟩
lemma w17_12_4 : cS2 mc 17 12 4 = 1 := (cBS2_eq 17 12 4).symm.trans wb17_12_4.down
noncomputable def wb17_12_5 : PLift (cBS2 17 12 5 = 1) := ⟨by decide +kernel⟩
lemma w17_12_5 : cS2 mc 17 12 5 = 1 := (cBS2_eq 17 12 5).symm.trans wb17_12_5.down
noncomputable def wb17_13_0 : PLift (cBS2 17 13 0 = 38) := ⟨by decide +kernel⟩
lemma w17_13_0 : cS2 mc 17 13 0 = 38 := (cBS2_eq 17 13 0).symm.trans wb17_13_0.down
noncomputable def wb17_13_1 : PLift (cBS2 17 13 1 = 2) := ⟨by decide +kernel⟩
lemma w17_13_1 : cS2 mc 17 13 1 = 2 := (cBS2_eq 17 13 1).symm.trans wb17_13_1.down
noncomputable def wb17_13_2 : PLift (cBS2 17 13 2 = 8) := ⟨by decide +kernel⟩
lemma w17_13_2 : cS2 mc 17 13 2 = 8 := (cBS2_eq 17 13 2).symm.trans wb17_13_2.down
noncomputable def wb17_13_3 : PLift (cBS2 17 13 3 = 1) := ⟨by decide +kernel⟩
lemma w17_13_3 : cS2 mc 17 13 3 = 1 := (cBS2_eq 17 13 3).symm.trans wb17_13_3.down
noncomputable def wb17_13_4 : PLift (cBS2 17 13 4 = 1) := ⟨by decide +kernel⟩
lemma w17_13_4 : cS2 mc 17 13 4 = 1 := (cBS2_eq 17 13 4).symm.trans wb17_13_4.down
noncomputable def wb17_14_0 : PLift (cBS2 17 14 0 = 13) := ⟨by decide +kernel⟩
lemma w17_14_0 : cS2 mc 17 14 0 = 13 := (cBS2_eq 17 14 0).symm.trans wb17_14_0.down
noncomputable def wb17_14_1 : PLift (cBS2 17 14 1 = 1) := ⟨by decide +kernel⟩
lemma w17_14_1 : cS2 mc 17 14 1 = 1 := (cBS2_eq 17 14 1).symm.trans wb17_14_1.down
noncomputable def wb17_14_2 : PLift (cBS2 17 14 2 = 1) := ⟨by decide +kernel⟩
lemma w17_14_2 : cS2 mc 17 14 2 = 1 := (cBS2_eq 17 14 2).symm.trans wb17_14_2.down
noncomputable def wb17_14_3 : PLift (cBS2 17 14 3 = 1) := ⟨by decide +kernel⟩
lemma w17_14_3 : cS2 mc 17 14 3 = 1 := (cBS2_eq 17 14 3).symm.trans wb17_14_3.down
noncomputable def wb17_15_0 : PLift (cBS2 17 15 0 = 7) := ⟨by decide +kernel⟩
lemma w17_15_0 : cS2 mc 17 15 0 = 7 := (cBS2_eq 17 15 0).symm.trans wb17_15_0.down
noncomputable def wb17_15_1 : PLift (cBS2 17 15 1 = 0) := ⟨by decide +kernel⟩
lemma w17_15_1 : cS2 mc 17 15 1 = 0 := (cBS2_eq 17 15 1).symm.trans wb17_15_1.down
noncomputable def wb17_15_2 : PLift (cBS2 17 15 2 = 1) := ⟨by decide +kernel⟩
lemma w17_15_2 : cS2 mc 17 15 2 = 1 := (cBS2_eq 17 15 2).symm.trans wb17_15_2.down
noncomputable def wb17_16_0 : PLift (cBS2 17 16 0 = 0) := ⟨by decide +kernel⟩
lemma w17_16_0 : cS2 mc 17 16 0 = 0 := (cBS2_eq 17 16 0).symm.trans wb17_16_0.down
noncomputable def wb17_16_1 : PLift (cBS2 17 16 1 = 0) := ⟨by decide +kernel⟩
lemma w17_16_1 : cS2 mc 17 16 1 = 0 := (cBS2_eq 17 16 1).symm.trans wb17_16_1.down
noncomputable def wb17_17_0 : PLift (cBS2 17 17 0 = 1) := ⟨by decide +kernel⟩
lemma w17_17_0 : cS2 mc 17 17 0 = 1 := (cBS2_eq 17 17 0).symm.trans wb17_17_0.down
lemma w17_0 : cS1 mc 17 0 = 279618 := by
  simp [cS1, Finset.sum_range_succ, w17_0_0, w17_0_1, w17_0_2, w17_0_3, w17_0_4, w17_0_5, w17_0_6,
    w17_0_7, w17_0_8, w17_0_9, w17_0_10, w17_0_11, w17_0_12, w17_0_13, w17_0_14, w17_0_15,
    w17_0_16, w17_0_17]
lemma w17_1 : cS1 mc 17 1 = 223403 := by
  simp [cS1, Finset.sum_range_succ, w17_1_0, w17_1_1, w17_1_2, w17_1_3, w17_1_4, w17_1_5, w17_1_6,
    w17_1_7, w17_1_8, w17_1_9, w17_1_10, w17_1_11, w17_1_12, w17_1_13, w17_1_14, w17_1_15,
    w17_1_16]
lemma w17_2 : cS1 mc 17 2 = 152242 := by
  simp [cS1, Finset.sum_range_succ, w17_2_0, w17_2_1, w17_2_2, w17_2_3, w17_2_4, w17_2_5, w17_2_6,
    w17_2_7, w17_2_8, w17_2_9, w17_2_10, w17_2_11, w17_2_12, w17_2_13, w17_2_14, w17_2_15]
lemma w17_3 : cS1 mc 17 3 = 107008 := by
  simp [cS1, Finset.sum_range_succ, w17_3_0, w17_3_1, w17_3_2, w17_3_3, w17_3_4, w17_3_5, w17_3_6,
    w17_3_7, w17_3_8, w17_3_9, w17_3_10, w17_3_11, w17_3_12, w17_3_13, w17_3_14]
lemma w17_4 : cS1 mc 17 4 = 69716 := by
  simp [cS1, Finset.sum_range_succ, w17_4_0, w17_4_1, w17_4_2, w17_4_3, w17_4_4, w17_4_5, w17_4_6,
    w17_4_7, w17_4_8, w17_4_9, w17_4_10, w17_4_11, w17_4_12, w17_4_13]
lemma w17_5 : cS1 mc 17 5 = 43926 := by
  simp [cS1, Finset.sum_range_succ, w17_5_0, w17_5_1, w17_5_2, w17_5_3, w17_5_4, w17_5_5, w17_5_6,
    w17_5_7, w17_5_8, w17_5_9, w17_5_10, w17_5_11, w17_5_12]
lemma w17_6 : cS1 mc 17 6 = 26578 := by
  simp [cS1, Finset.sum_range_succ, w17_6_0, w17_6_1, w17_6_2, w17_6_3, w17_6_4, w17_6_5, w17_6_6,
    w17_6_7, w17_6_8, w17_6_9, w17_6_10, w17_6_11]
lemma w17_7 : cS1 mc 17 7 = 15292 := by
  simp [cS1, Finset.sum_range_succ, w17_7_0, w17_7_1, w17_7_2, w17_7_3, w17_7_4, w17_7_5, w17_7_6,
    w17_7_7, w17_7_8, w17_7_9, w17_7_10]
lemma w17_8 : cS1 mc 17 8 = 8248 := by
  simp [cS1, Finset.sum_range_succ, w17_8_0, w17_8_1, w17_8_2, w17_8_3, w17_8_4, w17_8_5, w17_8_6,
    w17_8_7, w17_8_8, w17_8_9]
lemma w17_9 : cS1 mc 17 9 = 4081 := by
  simp [cS1, Finset.sum_range_succ, w17_9_0, w17_9_1, w17_9_2, w17_9_3, w17_9_4, w17_9_5, w17_9_6,
    w17_9_7, w17_9_8]
lemma w17_10 : cS1 mc 17 10 = 1790 := by
  simp [cS1, Finset.sum_range_succ, w17_10_0, w17_10_1, w17_10_2, w17_10_3, w17_10_4, w17_10_5,
    w17_10_6, w17_10_7]
lemma w17_11 : cS1 mc 17 11 = 660 := by
  simp [cS1, Finset.sum_range_succ, w17_11_0, w17_11_1, w17_11_2, w17_11_3, w17_11_4, w17_11_5,
    w17_11_6]
lemma w17_12 : cS1 mc 17 12 = 196 := by
  simp [cS1, Finset.sum_range_succ, w17_12_0, w17_12_1, w17_12_2, w17_12_3, w17_12_4, w17_12_5]
lemma w17_13 : cS1 mc 17 13 = 50 := by
  simp [cS1, Finset.sum_range_succ, w17_13_0, w17_13_1, w17_13_2, w17_13_3, w17_13_4]
lemma w17_14 : cS1 mc 17 14 = 16 := by
  simp [cS1, Finset.sum_range_succ, w17_14_0, w17_14_1, w17_14_2, w17_14_3]
lemma w17_15 : cS1 mc 17 15 = 8 := by
  simp [cS1, Finset.sum_range_succ, w17_15_0, w17_15_1, w17_15_2]
lemma w17_16 : cS1 mc 17 16 = 0 := by
  simp [cS1, Finset.sum_range_succ, w17_16_0, w17_16_1]
lemma w17_17 : cS1 mc 17 17 = 1 := by
  simp [cS1, w17_17_0]
lemma w17 : cF mc 17 = 932833 := by
  simp [cF, Finset.sum_range_succ, w17_0, w17_1, w17_2, w17_3, w17_4, w17_5, w17_6, w17_7, w17_8,
    w17_9, w17_10, w17_11, w17_12, w17_13, w17_14, w17_15, w17_16, w17_17]
noncomputable def wb18_0_0 : PLift (cBS2 18 0 0 = 97350) := ⟨by decide +kernel⟩
lemma w18_0_0 : cS2 mc 18 0 0 = 97350 := (cBS2_eq 18 0 0).symm.trans wb18_0_0.down
noncomputable def wb18_0_1 : PLift (cBS2 18 0 1 = 89643) := ⟨by decide +kernel⟩
lemma w18_0_1 : cS2 mc 18 0 1 = 89643 := (cBS2_eq 18 0 1).symm.trans wb18_0_1.down
noncomputable def wb18_0_2 : PLift (cBS2 18 0 2 = 68693) := ⟨by decide +kernel⟩
lemma w18_0_2 : cS2 mc 18 0 2 = 68693 := (cBS2_eq 18 0 2).symm.trans wb18_0_2.down
noncomputable def wb18_0_3 : PLift (cBS2 18 0 3 = 49129) := ⟨by decide +kernel⟩
lemma w18_0_3 : cS2 mc 18 0 3 = 49129 := (cBS2_eq 18 0 3).symm.trans wb18_0_3.down
noncomputable def wb18_0_4 : PLift (cBS2 18 0 4 = 34354) := ⟨by decide +kernel⟩
lemma w18_0_4 : cS2 mc 18 0 4 = 34354 := (cBS2_eq 18 0 4).symm.trans wb18_0_4.down
noncomputable def wb18_0_5 : PLift (cBS2 18 0 5 = 23399) := ⟨by decide +kernel⟩
lemma w18_0_5 : cS2 mc 18 0 5 = 23399 := (cBS2_eq 18 0 5).symm.trans wb18_0_5.down
noncomputable def wb18_0_6 : PLift (cBS2 18 0 6 = 15448) := ⟨by decide +kernel⟩
lemma w18_0_6 : cS2 mc 18 0 6 = 15448 := (cBS2_eq 18 0 6).symm.trans wb18_0_6.down
noncomputable def wb18_0_7 : PLift (cBS2 18 0 7 = 9821) := ⟨by decide +kernel⟩
lemma w18_0_7 : cS2 mc 18 0 7 = 9821 := (cBS2_eq 18 0 7).symm.trans wb18_0_7.down
noncomputable def wb18_0_8 : PLift (cBS2 18 0 8 = 5958) := ⟨by decide +kernel⟩
lemma w18_0_8 : cS2 mc 18 0 8 = 5958 := (cBS2_eq 18 0 8).symm.trans wb18_0_8.down
noncomputable def wb18_0_9 : PLift (cBS2 18 0 9 = 3404) := ⟨by decide +kernel⟩
lemma w18_0_9 : cS2 mc 18 0 9 = 3404 := (cBS2_eq 18 0 9).symm.trans wb18_0_9.down
noncomputable def wb18_0_10 : PLift (cBS2 18 0 10 = 1795) := ⟨by decide +kernel⟩
lemma w18_0_10 : cS2 mc 18 0 10 = 1795 := (cBS2_eq 18 0 10).symm.trans wb18_0_10.down
noncomputable def wb18_0_11 : PLift (cBS2 18 0 11 = 845) := ⟨by decide +kernel⟩
lemma w18_0_11 : cS2 mc 18 0 11 = 845 := (cBS2_eq 18 0 11).symm.trans wb18_0_11.down
noncomputable def wb18_0_12 : PLift (cBS2 18 0 12 = 334) := ⟨by decide +kernel⟩
lemma w18_0_12 : cS2 mc 18 0 12 = 334 := (cBS2_eq 18 0 12).symm.trans wb18_0_12.down
noncomputable def wb18_0_13 : PLift (cBS2 18 0 13 = 97) := ⟨by decide +kernel⟩
lemma w18_0_13 : cS2 mc 18 0 13 = 97 := (cBS2_eq 18 0 13).symm.trans wb18_0_13.down
noncomputable def wb18_0_14 : PLift (cBS2 18 0 14 = 14) := ⟨by decide +kernel⟩
lemma w18_0_14 : cS2 mc 18 0 14 = 14 := (cBS2_eq 18 0 14).symm.trans wb18_0_14.down
noncomputable def wb18_0_15 : PLift (cBS2 18 0 15 = 0) := ⟨by decide +kernel⟩
lemma w18_0_15 : cS2 mc 18 0 15 = 0 := (cBS2_eq 18 0 15).symm.trans wb18_0_15.down
noncomputable def wb18_0_16 : PLift (cBS2 18 0 16 = 0) := ⟨by decide +kernel⟩
lemma w18_0_16 : cS2 mc 18 0 16 = 0 := (cBS2_eq 18 0 16).symm.trans wb18_0_16.down
noncomputable def wb18_0_17 : PLift (cBS2 18 0 17 = 0) := ⟨by decide +kernel⟩
lemma w18_0_17 : cS2 mc 18 0 17 = 0 := (cBS2_eq 18 0 17).symm.trans wb18_0_17.down
noncomputable def wb18_0_18 : PLift (cBS2 18 0 18 = 0) := ⟨by decide +kernel⟩
lemma w18_0_18 : cS2 mc 18 0 18 = 0 := (cBS2_eq 18 0 18).symm.trans wb18_0_18.down
noncomputable def wb18_1_0 : PLift (cBS2 18 1 0 = 88243) := ⟨by decide +kernel⟩
lemma w18_1_0 : cS2 mc 18 1 0 = 88243 := (cBS2_eq 18 1 0).symm.trans wb18_1_0.down
noncomputable def wb18_1_1 : PLift (cBS2 18 1 1 = 70632) := ⟨by decide +kernel⟩
lemma w18_1_1 : cS2 mc 18 1 1 = 70632 := (cBS2_eq 18 1 1).symm.trans wb18_1_1.down
noncomputable def wb18_1_2 : PLift (cBS2 18 1 2 = 52804) := ⟨by decide +kernel⟩
lemma w18_1_2 : cS2 mc 18 1 2 = 52804 := (cBS2_eq 18 1 2).symm.trans wb18_1_2.down
noncomputable def wb18_1_3 : PLift (cBS2 18 1 3 = 37459) := ⟨by decide +kernel⟩
lemma w18_1_3 : cS2 mc 18 1 3 = 37459 := (cBS2_eq 18 1 3).symm.trans wb18_1_3.down
noncomputable def wb18_1_4 : PLift (cBS2 18 1 4 = 25982) := ⟨by decide +kernel⟩
lemma w18_1_4 : cS2 mc 18 1 4 = 25982 := (cBS2_eq 18 1 4).symm.trans wb18_1_4.down
noncomputable def wb18_1_5 : PLift (cBS2 18 1 5 = 17557) := ⟨by decide +kernel⟩
lemma w18_1_5 : cS2 mc 18 1 5 = 17557 := (cBS2_eq 18 1 5).symm.trans wb18_1_5.down
noncomputable def wb18_1_6 : PLift (cBS2 18 1 6 = 11504) := ⟨by decide +kernel⟩
lemma w18_1_6 : cS2 mc 18 1 6 = 11504 := (cBS2_eq 18 1 6).symm.trans wb18_1_6.down
noncomputable def wb18_1_7 : PLift (cBS2 18 1 7 = 7263) := ⟨by decide +kernel⟩
lemma w18_1_7 : cS2 mc 18 1 7 = 7263 := (cBS2_eq 18 1 7).symm.trans wb18_1_7.down
noncomputable def wb18_1_8 : PLift (cBS2 18 1 8 = 4379) := ⟨by decide +kernel⟩
lemma w18_1_8 : cS2 mc 18 1 8 = 4379 := (cBS2_eq 18 1 8).symm.trans wb18_1_8.down
noncomputable def wb18_1_9 : PLift (cBS2 18 1 9 = 2488) := ⟨by decide +kernel⟩
lemma w18_1_9 : cS2 mc 18 1 9 = 2488 := (cBS2_eq 18 1 9).symm.trans wb18_1_9.down
noncomputable def wb18_1_10 : PLift (cBS2 18 1 10 = 1304) := ⟨by decide +kernel⟩
lemma w18_1_10 : cS2 mc 18 1 10 = 1304 := (cBS2_eq 18 1 10).symm.trans wb18_1_10.down
noncomputable def wb18_1_11 : PLift (cBS2 18 1 11 = 607) := ⟨by decide +kernel⟩
lemma w18_1_11 : cS2 mc 18 1 11 = 607 := (cBS2_eq 18 1 11).symm.trans wb18_1_11.down
noncomputable def wb18_1_12 : PLift (cBS2 18 1 12 = 232) := ⟨by decide +kernel⟩
lemma w18_1_12 : cS2 mc 18 1 12 = 232 := (cBS2_eq 18 1 12).symm.trans wb18_1_12.down
noncomputable def wb18_1_13 : PLift (cBS2 18 1 13 = 61) := ⟨by decide +kernel⟩
lemma w18_1_13 : cS2 mc 18 1 13 = 61 := (cBS2_eq 18 1 13).symm.trans wb18_1_13.down
noncomputable def wb18_1_14 : PLift (cBS2 18 1 14 = 10) := ⟨by decide +kernel⟩
lemma w18_1_14 : cS2 mc 18 1 14 = 10 := (cBS2_eq 18 1 14).symm.trans wb18_1_14.down
noncomputable def wb18_1_15 : PLift (cBS2 18 1 15 = 1) := ⟨by decide +kernel⟩
lemma w18_1_15 : cS2 mc 18 1 15 = 1 := (cBS2_eq 18 1 15).symm.trans wb18_1_15.down
noncomputable def wb18_1_16 : PLift (cBS2 18 1 16 = 0) := ⟨by decide +kernel⟩
lemma w18_1_16 : cS2 mc 18 1 16 = 0 := (cBS2_eq 18 1 16).symm.trans wb18_1_16.down
noncomputable def wb18_1_17 : PLift (cBS2 18 1 17 = 0) := ⟨by decide +kernel⟩
lemma w18_1_17 : cS2 mc 18 1 17 = 0 := (cBS2_eq 18 1 17).symm.trans wb18_1_17.down
noncomputable def wb18_2_0 : PLift (cBS2 18 2 0 = 63787) := ⟨by decide +kernel⟩
lemma w18_2_0 : cS2 mc 18 2 0 = 63787 := (cBS2_eq 18 2 0).symm.trans wb18_2_0.down
noncomputable def wb18_2_1 : PLift (cBS2 18 2 1 = 50769) := ⟨by decide +kernel⟩
lemma w18_2_1 : cS2 mc 18 2 1 = 50769 := (cBS2_eq 18 2 1).symm.trans wb18_2_1.down
noncomputable def wb18_2_2 : PLift (cBS2 18 2 2 = 37459) := ⟨by decide +kernel⟩
lemma w18_2_2 : cS2 mc 18 2 2 = 37459 := (cBS2_eq 18 2 2).symm.trans wb18_2_2.down
noncomputable def wb18_2_3 : PLift (cBS2 18 2 3 = 25982) := ⟨by decide +kernel⟩
lemma w18_2_3 : cS2 mc 18 2 3 = 25982 := (cBS2_eq 18 2 3).symm.trans wb18_2_3.down
noncomputable def wb18_2_4 : PLift (cBS2 18 2 4 = 17557) := ⟨by decide +kernel⟩
lemma w18_2_4 : cS2 mc 18 2 4 = 17557 := (cBS2_eq 18 2 4).symm.trans wb18_2_4.down
noncomputable def wb18_2_5 : PLift (cBS2 18 2 5 = 11504) := ⟨by decide +kernel⟩
lemma w18_2_5 : cS2 mc 18 2 5 = 11504 := (cBS2_eq 18 2 5).symm.trans wb18_2_5.down
noncomputable def wb18_2_6 : PLift (cBS2 18 2 6 = 7263) := ⟨by decide +kernel⟩
lemma w18_2_6 : cS2 mc 18 2 6 = 7263 := (cBS2_eq 18 2 6).symm.trans wb18_2_6.down
noncomputable def wb18_2_7 : PLift (cBS2 18 2 7 = 4379) := ⟨by decide +kernel⟩
lemma w18_2_7 : cS2 mc 18 2 7 = 4379 := (cBS2_eq 18 2 7).symm.trans wb18_2_7.down
noncomputable def wb18_2_8 : PLift (cBS2 18 2 8 = 2488) := ⟨by decide +kernel⟩
lemma w18_2_8 : cS2 mc 18 2 8 = 2488 := (cBS2_eq 18 2 8).symm.trans wb18_2_8.down
noncomputable def wb18_2_9 : PLift (cBS2 18 2 9 = 1304) := ⟨by decide +kernel⟩
lemma w18_2_9 : cS2 mc 18 2 9 = 1304 := (cBS2_eq 18 2 9).symm.trans wb18_2_9.down
noncomputable def wb18_2_10 : PLift (cBS2 18 2 10 = 607) := ⟨by decide +kernel⟩
lemma w18_2_10 : cS2 mc 18 2 10 = 607 := (cBS2_eq 18 2 10).symm.trans wb18_2_10.down
noncomputable def wb18_2_11 : PLift (cBS2 18 2 11 = 232) := ⟨by decide +kernel⟩
lemma w18_2_11 : cS2 mc 18 2 11 = 232 := (cBS2_eq 18 2 11).symm.trans wb18_2_11.down
noncomputable def wb18_2_12 : PLift (cBS2 18 2 12 = 61) := ⟨by decide +kernel⟩
lemma w18_2_12 : cS2 mc 18 2 12 = 61 := (cBS2_eq 18 2 12).symm.trans wb18_2_12.down
noncomputable def wb18_2_13 : PLift (cBS2 18 2 13 = 10) := ⟨by decide +kernel⟩
lemma w18_2_13 : cS2 mc 18 2 13 = 10 := (cBS2_eq 18 2 13).symm.trans wb18_2_13.down
noncomputable def wb18_2_14 : PLift (cBS2 18 2 14 = 1) := ⟨by decide +kernel⟩
lemma w18_2_14 : cS2 mc 18 2 14 = 1 := (cBS2_eq 18 2 14).symm.trans wb18_2_14.down
noncomputable def wb18_2_15 : PLift (cBS2 18 2 15 = 0) := ⟨by decide +kernel⟩
lemma w18_2_15 : cS2 mc 18 2 15 = 0 := (cBS2_eq 18 2 15).symm.trans wb18_2_15.down
noncomputable def wb18_2_16 : PLift (cBS2 18 2 16 = 0) := ⟨by decide +kernel⟩
lemma w18_2_16 : cS2 mc 18 2 16 = 0 := (cBS2_eq 18 2 16).symm.trans wb18_2_16.down
noncomputable def wb18_3_0 : PLift (cBS2 18 3 0 = 49204) := ⟨by decide +kernel⟩
lemma w18_3_0 : cS2 mc 18 3 0 = 49204 := (cBS2_eq 18 3 0).symm.trans wb18_3_0.down
noncomputable def wb18_3_1 : PLift (cBS2 18 3 1 = 36239) := ⟨by decide +kernel⟩
lemma w18_3_1 : cS2 mc 18 3 1 = 36239 := (cBS2_eq 18 3 1).symm.trans wb18_3_1.down
noncomputable def wb18_3_2 : PLift (cBS2 18 3 2 = 26600) := ⟨by decide +kernel⟩
lemma w18_3_2 : cS2 mc 18 3 2 = 26600 := (cBS2_eq 18 3 2).symm.trans wb18_3_2.down
noncomputable def wb18_3_3 : PLift (cBS2 18 3 3 = 18079) := ⟨by decide +kernel⟩
lemma w18_3_3 : cS2 mc 18 3 3 = 18079 := (cBS2_eq 18 3 3).symm.trans wb18_3_3.down
noncomputable def wb18_3_4 : PLift (cBS2 18 3 4 = 11938) := ⟨by decide +kernel⟩
lemma w18_3_4 : cS2 mc 18 3 4 = 11938 := (cBS2_eq 18 3 4).symm.trans wb18_3_4.down
noncomputable def wb18_3_5 : PLift (cBS2 18 3 5 = 7617) := ⟨by decide +kernel⟩
lemma w18_3_5 : cS2 mc 18 3 5 = 7617 := (cBS2_eq 18 3 5).symm.trans wb18_3_5.down
noncomputable def wb18_3_6 : PLift (cBS2 18 3 6 = 4661) := ⟨by decide +kernel⟩
lemma w18_3_6 : cS2 mc 18 3 6 = 4661 := (cBS2_eq 18 3 6).symm.trans wb18_3_6.down
noncomputable def wb18_3_7 : PLift (cBS2 18 3 7 = 2706) := ⟨by decide +kernel⟩
lemma w18_3_7 : cS2 mc 18 3 7 = 2706 := (cBS2_eq 18 3 7).symm.trans wb18_3_7.down
noncomputable def wb18_3_8 : PLift (cBS2 18 3 8 = 1466) := ⟨by decide +kernel⟩
lemma w18_3_8 : cS2 mc 18 3 8 = 1466 := (cBS2_eq 18 3 8).symm.trans wb18_3_8.down
noncomputable def wb18_3_9 : PLift (cBS2 18 3 9 = 721) := ⟨by decide +kernel⟩
lemma w18_3_9 : cS2 mc 18 3 9 = 721 := (cBS2_eq 18 3 9).symm.trans wb18_3_9.down
noncomputable def wb18_3_10 : PLift (cBS2 18 3 10 = 306) := ⟨by decide +kernel⟩
lemma w18_3_10 : cS2 mc 18 3 10 = 306 := (cBS2_eq 18 3 10).symm.trans wb18_3_10.down
noncomputable def wb18_3_11 : PLift (cBS2 18 3 11 = 103) := ⟨by decide +kernel⟩
lemma w18_3_11 : cS2 mc 18 3 11 = 103 := (cBS2_eq 18 3 11).symm.trans wb18_3_11.down
noncomputable def wb18_3_12 : PLift (cBS2 18 3 12 = 28) := ⟨by decide +kernel⟩
lemma w18_3_12 : cS2 mc 18 3 12 = 28 := (cBS2_eq 18 3 12).symm.trans wb18_3_12.down
noncomputable def wb18_3_13 : PLift (cBS2 18 3 13 = 8) := ⟨by decide +kernel⟩
lemma w18_3_13 : cS2 mc 18 3 13 = 8 := (cBS2_eq 18 3 13).symm.trans wb18_3_13.down
noncomputable def wb18_3_14 : PLift (cBS2 18 3 14 = 1) := ⟨by decide +kernel⟩
lemma w18_3_14 : cS2 mc 18 3 14 = 1 := (cBS2_eq 18 3 14).symm.trans wb18_3_14.down
noncomputable def wb18_3_15 : PLift (cBS2 18 3 15 = 1) := ⟨by decide +kernel⟩
lemma w18_3_15 : cS2 mc 18 3 15 = 1 := (cBS2_eq 18 3 15).symm.trans wb18_3_15.down
noncomputable def wb18_4_0 : PLift (cBS2 18 4 0 = 34420) := ⟨by decide +kernel⟩
lemma w18_4_0 : cS2 mc 18 4 0 = 34420 := (cBS2_eq 18 4 0).symm.trans wb18_4_0.down
noncomputable def wb18_4_1 : PLift (cBS2 18 4 1 = 24953) := ⟨by decide +kernel⟩
lemma w18_4_1 : cS2 mc 18 4 1 = 24953 := (cBS2_eq 18 4 1).symm.trans wb18_4_1.down
noncomputable def wb18_4_2 : PLift (cBS2 18 4 2 = 18079) := ⟨by decide +kernel⟩
lemma w18_4_2 : cS2 mc 18 4 2 = 18079 := (cBS2_eq 18 4 2).symm.trans wb18_4_2.down
noncomputable def wb18_4_3 : PLift (cBS2 18 4 3 = 11938) := ⟨by decide +kernel⟩
lemma w18_4_3 : cS2 mc 18 4 3 = 11938 := (cBS2_eq 18 4 3).symm.trans wb18_4_3.down
noncomputable def wb18_4_4 : PLift (cBS2 18 4 4 = 7617) := ⟨by decide +kernel⟩
lemma w18_4_4 : cS2 mc 18 4 4 = 7617 := (cBS2_eq 18 4 4).symm.trans wb18_4_4.down
noncomputable def wb18_4_5 : PLift (cBS2 18 4 5 = 4661) := ⟨by decide +kernel⟩
lemma w18_4_5 : cS2 mc 18 4 5 = 4661 := (cBS2_eq 18 4 5).symm.trans wb18_4_5.down
noncomputable def wb18_4_6 : PLift (cBS2 18 4 6 = 2706) := ⟨by decide +kernel⟩
lemma w18_4_6 : cS2 mc 18 4 6 = 2706 := (cBS2_eq 18 4 6).symm.trans wb18_4_6.down
noncomputable def wb18_4_7 : PLift (cBS2 18 4 7 = 1466) := ⟨by decide +kernel⟩
lemma w18_4_7 : cS2 mc 18 4 7 = 1466 := (cBS2_eq 18 4 7).symm.trans wb18_4_7.down
noncomputable def wb18_4_8 : PLift (cBS2 18 4 8 = 721) := ⟨by decide +kernel⟩
lemma w18_4_8 : cS2 mc 18 4 8 = 721 := (cBS2_eq 18 4 8).symm.trans wb18_4_8.down
noncomputable def wb18_4_9 : PLift (cBS2 18 4 9 = 306) := ⟨by decide +kernel⟩
lemma w18_4_9 : cS2 mc 18 4 9 = 306 := (cBS2_eq 18 4 9).symm.trans wb18_4_9.down
noncomputable def wb18_4_10 : PLift (cBS2 18 4 10 = 103) := ⟨by decide +kernel⟩
lemma w18_4_10 : cS2 mc 18 4 10 = 103 := (cBS2_eq 18 4 10).symm.trans wb18_4_10.down
noncomputable def wb18_4_11 : PLift (cBS2 18 4 11 = 28) := ⟨by decide +kernel⟩
lemma w18_4_11 : cS2 mc 18 4 11 = 28 := (cBS2_eq 18 4 11).symm.trans wb18_4_11.down
noncomputable def wb18_4_12 : PLift (cBS2 18 4 12 = 8) := ⟨by decide +kernel⟩
lemma w18_4_12 : cS2 mc 18 4 12 = 8 := (cBS2_eq 18 4 12).symm.trans wb18_4_12.down
noncomputable def wb18_4_13 : PLift (cBS2 18 4 13 = 1) := ⟨by decide +kernel⟩
lemma w18_4_13 : cS2 mc 18 4 13 = 1 := (cBS2_eq 18 4 13).symm.trans wb18_4_13.down
noncomputable def wb18_4_14 : PLift (cBS2 18 4 14 = 1) := ⟨by decide +kernel⟩
lemma w18_4_14 : cS2 mc 18 4 14 = 1 := (cBS2_eq 18 4 14).symm.trans wb18_4_14.down
noncomputable def wb18_5_0 : PLift (cBS2 18 5 0 = 23457) := ⟨by decide +kernel⟩
lemma w18_5_0 : cS2 mc 18 5 0 = 23457 := (cBS2_eq 18 5 0).symm.trans wb18_5_0.down
noncomputable def wb18_5_1 : PLift (cBS2 18 5 1 = 16703) := ⟨by decide +kernel⟩
lemma w18_5_1 : cS2 mc 18 5 1 = 16703 := (cBS2_eq 18 5 1).symm.trans wb18_5_1.down
noncomputable def wb18_5_2 : PLift (cBS2 18 5 2 = 11938) := ⟨by decide +kernel⟩
lemma w18_5_2 : cS2 mc 18 5 2 = 11938 := (cBS2_eq 18 5 2).symm.trans wb18_5_2.down
noncomputable def wb18_5_3 : PLift (cBS2 18 5 3 = 7617) := ⟨by decide +kernel⟩
lemma w18_5_3 : cS2 mc 18 5 3 = 7617 := (cBS2_eq 18 5 3).symm.trans wb18_5_3.down
noncomputable def wb18_5_4 : PLift (cBS2 18 5 4 = 4661) := ⟨by decide +kernel⟩
lemma w18_5_4 : cS2 mc 18 5 4 = 4661 := (cBS2_eq 18 5 4).symm.trans wb18_5_4.down
noncomputable def wb18_5_5 : PLift (cBS2 18 5 5 = 2706) := ⟨by decide +kernel⟩
lemma w18_5_5 : cS2 mc 18 5 5 = 2706 := (cBS2_eq 18 5 5).symm.trans wb18_5_5.down
noncomputable def wb18_5_6 : PLift (cBS2 18 5 6 = 1466) := ⟨by decide +kernel⟩
lemma w18_5_6 : cS2 mc 18 5 6 = 1466 := (cBS2_eq 18 5 6).symm.trans wb18_5_6.down
noncomputable def wb18_5_7 : PLift (cBS2 18 5 7 = 721) := ⟨by decide +kernel⟩
lemma w18_5_7 : cS2 mc 18 5 7 = 721 := (cBS2_eq 18 5 7).symm.trans wb18_5_7.down
noncomputable def wb18_5_8 : PLift (cBS2 18 5 8 = 306) := ⟨by decide +kernel⟩
lemma w18_5_8 : cS2 mc 18 5 8 = 306 := (cBS2_eq 18 5 8).symm.trans wb18_5_8.down
noncomputable def wb18_5_9 : PLift (cBS2 18 5 9 = 103) := ⟨by decide +kernel⟩
lemma w18_5_9 : cS2 mc 18 5 9 = 103 := (cBS2_eq 18 5 9).symm.trans wb18_5_9.down
noncomputable def wb18_5_10 : PLift (cBS2 18 5 10 = 28) := ⟨by decide +kernel⟩
lemma w18_5_10 : cS2 mc 18 5 10 = 28 := (cBS2_eq 18 5 10).symm.trans wb18_5_10.down
noncomputable def wb18_5_11 : PLift (cBS2 18 5 11 = 8) := ⟨by decide +kernel⟩
lemma w18_5_11 : cS2 mc 18 5 11 = 8 := (cBS2_eq 18 5 11).symm.trans wb18_5_11.down
noncomputable def wb18_5_12 : PLift (cBS2 18 5 12 = 1) := ⟨by decide +kernel⟩
lemma w18_5_12 : cS2 mc 18 5 12 = 1 := (cBS2_eq 18 5 12).symm.trans wb18_5_12.down
noncomputable def wb18_5_13 : PLift (cBS2 18 5 13 = 1) := ⟨by decide +kernel⟩
lemma w18_5_13 : cS2 mc 18 5 13 = 1 := (cBS2_eq 18 5 13).symm.trans wb18_5_13.down
noncomputable def wb18_6_0 : PLift (cBS2 18 6 0 = 15499) := ⟨by decide +kernel⟩
lemma w18_6_0 : cS2 mc 18 6 0 = 15499 := (cBS2_eq 18 6 0).symm.trans wb18_6_0.down
noncomputable def wb18_6_1 : PLift (cBS2 18 6 1 = 10809) := ⟨by decide +kernel⟩
lemma w18_6_1 : cS2 mc 18 6 1 = 10809 := (cBS2_eq 18 6 1).symm.trans wb18_6_1.down
noncomputable def wb18_6_2 : PLift (cBS2 18 6 2 = 7617) := ⟨by decide +kernel⟩
lemma w18_6_2 : cS2 mc 18 6 2 = 7617 := (cBS2_eq 18 6 2).symm.trans wb18_6_2.down
noncomputable def wb18_6_3 : PLift (cBS2 18 6 3 = 4661) := ⟨by decide +kernel⟩
lemma w18_6_3 : cS2 mc 18 6 3 = 4661 := (cBS2_eq 18 6 3).symm.trans wb18_6_3.down
noncomputable def wb18_6_4 : PLift (cBS2 18 6 4 = 2706) := ⟨by decide +kernel⟩
lemma w18_6_4 : cS2 mc 18 6 4 = 2706 := (cBS2_eq 18 6 4).symm.trans wb18_6_4.down
noncomputable def wb18_6_5 : PLift (cBS2 18 6 5 = 1466) := ⟨by decide +kernel⟩
lemma w18_6_5 : cS2 mc 18 6 5 = 1466 := (cBS2_eq 18 6 5).symm.trans wb18_6_5.down
noncomputable def wb18_6_6 : PLift (cBS2 18 6 6 = 721) := ⟨by decide +kernel⟩
lemma w18_6_6 : cS2 mc 18 6 6 = 721 := (cBS2_eq 18 6 6).symm.trans wb18_6_6.down
noncomputable def wb18_6_7 : PLift (cBS2 18 6 7 = 306) := ⟨by decide +kernel⟩
lemma w18_6_7 : cS2 mc 18 6 7 = 306 := (cBS2_eq 18 6 7).symm.trans wb18_6_7.down
noncomputable def wb18_6_8 : PLift (cBS2 18 6 8 = 103) := ⟨by decide +kernel⟩
lemma w18_6_8 : cS2 mc 18 6 8 = 103 := (cBS2_eq 18 6 8).symm.trans wb18_6_8.down
noncomputable def wb18_6_9 : PLift (cBS2 18 6 9 = 28) := ⟨by decide +kernel⟩
lemma w18_6_9 : cS2 mc 18 6 9 = 28 := (cBS2_eq 18 6 9).symm.trans wb18_6_9.down
noncomputable def wb18_6_10 : PLift (cBS2 18 6 10 = 8) := ⟨by decide +kernel⟩
lemma w18_6_10 : cS2 mc 18 6 10 = 8 := (cBS2_eq 18 6 10).symm.trans wb18_6_10.down
noncomputable def wb18_6_11 : PLift (cBS2 18 6 11 = 1) := ⟨by decide +kernel⟩
lemma w18_6_11 : cS2 mc 18 6 11 = 1 := (cBS2_eq 18 6 11).symm.trans wb18_6_11.down
noncomputable def wb18_6_12 : PLift (cBS2 18 6 12 = 1) := ⟨by decide +kernel⟩
lemma w18_6_12 : cS2 mc 18 6 12 = 1 := (cBS2_eq 18 6 12).symm.trans wb18_6_12.down
noncomputable def wb18_7_0 : PLift (cBS2 18 7 0 = 9866) := ⟨by decide +kernel⟩
lemma w18_7_0 : cS2 mc 18 7 0 = 9866 := (cBS2_eq 18 7 0).symm.trans wb18_7_0.down
noncomputable def wb18_7_1 : PLift (cBS2 18 7 1 = 6711) := ⟨by decide +kernel⟩
lemma w18_7_1 : cS2 mc 18 7 1 = 6711 := (cBS2_eq 18 7 1).symm.trans wb18_7_1.down
noncomputable def wb18_7_2 : PLift (cBS2 18 7 2 = 4661) := ⟨by decide +kernel⟩
lemma w18_7_2 : cS2 mc 18 7 2 = 4661 := (cBS2_eq 18 7 2).symm.trans wb18_7_2.down
noncomputable def wb18_7_3 : PLift (cBS2 18 7 3 = 2706) := ⟨by decide +kernel⟩
lemma w18_7_3 : cS2 mc 18 7 3 = 2706 := (cBS2_eq 18 7 3).symm.trans wb18_7_3.down
noncomputable def wb18_7_4 : PLift (cBS2 18 7 4 = 1466) := ⟨by decide +kernel⟩
lemma w18_7_4 : cS2 mc 18 7 4 = 1466 := (cBS2_eq 18 7 4).symm.trans wb18_7_4.down
noncomputable def wb18_7_5 : PLift (cBS2 18 7 5 = 721) := ⟨by decide +kernel⟩
lemma w18_7_5 : cS2 mc 18 7 5 = 721 := (cBS2_eq 18 7 5).symm.trans wb18_7_5.down
noncomputable def wb18_7_6 : PLift (cBS2 18 7 6 = 306) := ⟨by decide +kernel⟩
lemma w18_7_6 : cS2 mc 18 7 6 = 306 := (cBS2_eq 18 7 6).symm.trans wb18_7_6.down
noncomputable def wb18_7_7 : PLift (cBS2 18 7 7 = 103) := ⟨by decide +kernel⟩
lemma w18_7_7 : cS2 mc 18 7 7 = 103 := (cBS2_eq 18 7 7).symm.trans wb18_7_7.down
noncomputable def wb18_7_8 : PLift (cBS2 18 7 8 = 28) := ⟨by decide +kernel⟩
lemma w18_7_8 : cS2 mc 18 7 8 = 28 := (cBS2_eq 18 7 8).symm.trans wb18_7_8.down
noncomputable def wb18_7_9 : PLift (cBS2 18 7 9 = 8) := ⟨by decide +kernel⟩
lemma w18_7_9 : cS2 mc 18 7 9 = 8 := (cBS2_eq 18 7 9).symm.trans wb18_7_9.down
noncomputable def wb18_7_10 : PLift (cBS2 18 7 10 = 1) := ⟨by decide +kernel⟩
lemma w18_7_10 : cS2 mc 18 7 10 = 1 := (cBS2_eq 18 7 10).symm.trans wb18_7_10.down
noncomputable def wb18_7_11 : PLift (cBS2 18 7 11 = 1) := ⟨by decide +kernel⟩
lemma w18_7_11 : cS2 mc 18 7 11 = 1 := (cBS2_eq 18 7 11).symm.trans wb18_7_11.down
noncomputable def wb18_8_0 : PLift (cBS2 18 8 0 = 5998) := ⟨by decide +kernel⟩
lemma w18_8_0 : cS2 mc 18 8 0 = 5998 := (cBS2_eq 18 8 0).symm.trans wb18_8_0.down
noncomputable def wb18_8_1 : PLift (cBS2 18 8 1 = 3954) := ⟨by decide +kernel⟩
lemma w18_8_1 : cS2 mc 18 8 1 = 3954 := (cBS2_eq 18 8 1).symm.trans wb18_8_1.down
noncomputable def wb18_8_2 : PLift (cBS2 18 8 2 = 2706) := ⟨by decide +kernel⟩
lemma w18_8_2 : cS2 mc 18 8 2 = 2706 := (cBS2_eq 18 8 2).symm.trans wb18_8_2.down
noncomputable def wb18_8_3 : PLift (cBS2 18 8 3 = 1466) := ⟨by decide +kernel⟩
lemma w18_8_3 : cS2 mc 18 8 3 = 1466 := (cBS2_eq 18 8 3).symm.trans wb18_8_3.down
noncomputable def wb18_8_4 : PLift (cBS2 18 8 4 = 721) := ⟨by decide +kernel⟩
lemma w18_8_4 : cS2 mc 18 8 4 = 721 := (cBS2_eq 18 8 4).symm.trans wb18_8_4.down
noncomputable def wb18_8_5 : PLift (cBS2 18 8 5 = 306) := ⟨by decide +kernel⟩
lemma w18_8_5 : cS2 mc 18 8 5 = 306 := (cBS2_eq 18 8 5).symm.trans wb18_8_5.down
noncomputable def wb18_8_6 : PLift (cBS2 18 8 6 = 103) := ⟨by decide +kernel⟩
lemma w18_8_6 : cS2 mc 18 8 6 = 103 := (cBS2_eq 18 8 6).symm.trans wb18_8_6.down
noncomputable def wb18_8_7 : PLift (cBS2 18 8 7 = 28) := ⟨by decide +kernel⟩
lemma w18_8_7 : cS2 mc 18 8 7 = 28 := (cBS2_eq 18 8 7).symm.trans wb18_8_7.down
noncomputable def wb18_8_8 : PLift (cBS2 18 8 8 = 8) := ⟨by decide +kernel⟩
lemma w18_8_8 : cS2 mc 18 8 8 = 8 := (cBS2_eq 18 8 8).symm.trans wb18_8_8.down
noncomputable def wb18_8_9 : PLift (cBS2 18 8 9 = 1) := ⟨by decide +kernel⟩
lemma w18_8_9 : cS2 mc 18 8 9 = 1 := (cBS2_eq 18 8 9).symm.trans wb18_8_9.down
noncomputable def wb18_8_10 : PLift (cBS2 18 8 10 = 1) := ⟨by decide +kernel⟩
lemma w18_8_10 : cS2 mc 18 8 10 = 1 := (cBS2_eq 18 8 10).symm.trans wb18_8_10.down
noncomputable def wb18_9_0 : PLift (cBS2 18 9 0 = 3440) := ⟨by decide +kernel⟩
lemma w18_9_0 : cS2 mc 18 9 0 = 3440 := (cBS2_eq 18 9 0).symm.trans wb18_9_0.down
noncomputable def wb18_9_1 : PLift (cBS2 18 9 1 = 2174) := ⟨by decide +kernel⟩
lemma w18_9_1 : cS2 mc 18 9 1 = 2174 := (cBS2_eq 18 9 1).symm.trans wb18_9_1.down
noncomputable def wb18_9_2 : PLift (cBS2 18 9 2 = 1466) := ⟨by decide +kernel⟩
lemma w18_9_2 : cS2 mc 18 9 2 = 1466 := (cBS2_eq 18 9 2).symm.trans wb18_9_2.down
noncomputable def wb18_9_3 : PLift (cBS2 18 9 3 = 721) := ⟨by decide +kernel⟩
lemma w18_9_3 : cS2 mc 18 9 3 = 721 := (cBS2_eq 18 9 3).symm.trans wb18_9_3.down
noncomputable def wb18_9_4 : PLift (cBS2 18 9 4 = 306) := ⟨by decide +kernel⟩
lemma w18_9_4 : cS2 mc 18 9 4 = 306 := (cBS2_eq 18 9 4).symm.trans wb18_9_4.down
noncomputable def wb18_9_5 : PLift (cBS2 18 9 5 = 103) := ⟨by decide +kernel⟩
lemma w18_9_5 : cS2 mc 18 9 5 = 103 := (cBS2_eq 18 9 5).symm.trans wb18_9_5.down
noncomputable def wb18_9_6 : PLift (cBS2 18 9 6 = 28) := ⟨by decide +kernel⟩
lemma w18_9_6 : cS2 mc 18 9 6 = 28 := (cBS2_eq 18 9 6).symm.trans wb18_9_6.down
noncomputable def wb18_9_7 : PLift (cBS2 18 9 7 = 8) := ⟨by decide +kernel⟩
lemma w18_9_7 : cS2 mc 18 9 7 = 8 := (cBS2_eq 18 9 7).symm.trans wb18_9_7.down
noncomputable def wb18_9_8 : PLift (cBS2 18 9 8 = 1) := ⟨by decide +kernel⟩
lemma w18_9_8 : cS2 mc 18 9 8 = 1 := (cBS2_eq 18 9 8).symm.trans wb18_9_8.down
noncomputable def wb18_9_9 : PLift (cBS2 18 9 9 = 1) := ⟨by decide +kernel⟩
lemma w18_9_9 : cS2 mc 18 9 9 = 1 := (cBS2_eq 18 9 9).symm.trans wb18_9_9.down
noncomputable def wb18_10_0 : PLift (cBS2 18 10 0 = 1828) := ⟨by decide +kernel⟩
lemma w18_10_0 : cS2 mc 18 10 0 = 1828 := (cBS2_eq 18 10 0).symm.trans wb18_10_0.down
noncomputable def wb18_10_1 : PLift (cBS2 18 10 1 = 1085) := ⟨by decide +kernel⟩
lemma w18_10_1 : cS2 mc 18 10 1 = 1085 := (cBS2_eq 18 10 1).symm.trans wb18_10_1.down
noncomputable def wb18_10_2 : PLift (cBS2 18 10 2 = 721) := ⟨by decide +kernel⟩
lemma w18_10_2 : cS2 mc 18 10 2 = 721 := (cBS2_eq 18 10 2).symm.trans wb18_10_2.down
noncomputable def wb18_10_3 : PLift (cBS2 18 10 3 = 306) := ⟨by decide +kernel⟩
lemma w18_10_3 : cS2 mc 18 10 3 = 306 := (cBS2_eq 18 10 3).symm.trans wb18_10_3.down
noncomputable def wb18_10_4 : PLift (cBS2 18 10 4 = 103) := ⟨by decide +kernel⟩
lemma w18_10_4 : cS2 mc 18 10 4 = 103 := (cBS2_eq 18 10 4).symm.trans wb18_10_4.down
noncomputable def wb18_10_5 : PLift (cBS2 18 10 5 = 28) := ⟨by decide +kernel⟩
lemma w18_10_5 : cS2 mc 18 10 5 = 28 := (cBS2_eq 18 10 5).symm.trans wb18_10_5.down
noncomputable def wb18_10_6 : PLift (cBS2 18 10 6 = 8) := ⟨by decide +kernel⟩
lemma w18_10_6 : cS2 mc 18 10 6 = 8 := (cBS2_eq 18 10 6).symm.trans wb18_10_6.down
noncomputable def wb18_10_7 : PLift (cBS2 18 10 7 = 1) := ⟨by decide +kernel⟩
lemma w18_10_7 : cS2 mc 18 10 7 = 1 := (cBS2_eq 18 10 7).symm.trans wb18_10_7.down
noncomputable def wb18_10_8 : PLift (cBS2 18 10 8 = 1) := ⟨by decide +kernel⟩
lemma w18_10_8 : cS2 mc 18 10 8 = 1 := (cBS2_eq 18 10 8).symm.trans wb18_10_8.down
noncomputable def wb18_11_0 : PLift (cBS2 18 11 0 = 876) := ⟨by decide +kernel⟩
lemma w18_11_0 : cS2 mc 18 11 0 = 876 := (cBS2_eq 18 11 0).symm.trans wb18_11_0.down
noncomputable def wb18_11_1 : PLift (cBS2 18 11 1 = 467) := ⟨by decide +kernel⟩
lemma w18_11_1 : cS2 mc 18 11 1 = 467 := (cBS2_eq 18 11 1).symm.trans wb18_11_1.down
noncomputable def wb18_11_2 : PLift (cBS2 18 11 2 = 306) := ⟨by decide +kernel⟩
lemma w18_11_2 : cS2 mc 18 11 2 = 306 := (cBS2_eq 18 11 2).symm.trans wb18_11_2.down
noncomputable def wb18_11_3 : PLift (cBS2 18 11 3 = 103) := ⟨by decide +kernel⟩
lemma w18_11_3 : cS2 mc 18 11 3 = 103 := (cBS2_eq 18 11 3).symm.trans wb18_11_3.down
noncomputable def wb18_11_4 : PLift (cBS2 18 11 4 = 28) := ⟨by decide +kernel⟩
lemma w18_11_4 : cS2 mc 18 11 4 = 28 := (cBS2_eq 18 11 4).symm.trans wb18_11_4.down
noncomputable def wb18_11_5 : PLift (cBS2 18 11 5 = 8) := ⟨by decide +kernel⟩
lemma w18_11_5 : cS2 mc 18 11 5 = 8 := (cBS2_eq 18 11 5).symm.trans wb18_11_5.down
noncomputable def wb18_11_6 : PLift (cBS2 18 11 6 = 1) := ⟨by decide +kernel⟩
lemma w18_11_6 : cS2 mc 18 11 6 = 1 := (cBS2_eq 18 11 6).symm.trans wb18_11_6.down
noncomputable def wb18_11_7 : PLift (cBS2 18 11 7 = 1) := ⟨by decide +kernel⟩
lemma w18_11_7 : cS2 mc 18 11 7 = 1 := (cBS2_eq 18 11 7).symm.trans wb18_11_7.down
noncomputable def wb18_12_0 : PLift (cBS2 18 12 0 = 364) := ⟨by decide +kernel⟩
lemma w18_12_0 : cS2 mc 18 12 0 = 364 := (cBS2_eq 18 12 0).symm.trans wb18_12_0.down
noncomputable def wb18_12_1 : PLift (cBS2 18 12 1 = 155) := ⟨by decide +kernel⟩
lemma w18_12_1 : cS2 mc 18 12 1 = 155 := (cBS2_eq 18 12 1).symm.trans wb18_12_1.down
noncomputable def wb18_12_2 : PLift (cBS2 18 12 2 = 103) := ⟨by decide +kernel⟩
lemma w18_12_2 : cS2 mc 18 12 2 = 103 := (cBS2_eq 18 12 2).symm.trans wb18_12_2.down
noncomputable def wb18_12_3 : PLift (cBS2 18 12 3 = 28) := ⟨by decide +kernel⟩
lemma w18_12_3 : cS2 mc 18 12 3 = 28 := (cBS2_eq 18 12 3).symm.trans wb18_12_3.down
noncomputable def wb18_12_4 : PLift (cBS2 18 12 4 = 8) := ⟨by decide +kernel⟩
lemma w18_12_4 : cS2 mc 18 12 4 = 8 := (cBS2_eq 18 12 4).symm.trans wb18_12_4.down
noncomputable def wb18_12_5 : PLift (cBS2 18 12 5 = 1) := ⟨by decide +kernel⟩
lemma w18_12_5 : cS2 mc 18 12 5 = 1 := (cBS2_eq 18 12 5).symm.trans wb18_12_5.down
noncomputable def wb18_12_6 : PLift (cBS2 18 12 6 = 1) := ⟨by decide +kernel⟩
lemma w18_12_6 : cS2 mc 18 12 6 = 1 := (cBS2_eq 18 12 6).symm.trans wb18_12_6.down
noncomputable def wb18_13_0 : PLift (cBS2 18 13 0 = 127) := ⟨by decide +kernel⟩
lemma w18_13_0 : cS2 mc 18 13 0 = 127 := (cBS2_eq 18 13 0).symm.trans wb18_13_0.down
noncomputable def wb18_13_1 : PLift (cBS2 18 13 1 = 31) := ⟨by decide +kernel⟩
lemma w18_13_1 : cS2 mc 18 13 1 = 31 := (cBS2_eq 18 13 1).symm.trans wb18_13_1.down
noncomputable def wb18_13_2 : PLift (cBS2 18 13 2 = 28) := ⟨by decide +kernel⟩
lemma w18_13_2 : cS2 mc 18 13 2 = 28 := (cBS2_eq 18 13 2).symm.trans wb18_13_2.down
noncomputable def wb18_13_3 : PLift (cBS2 18 13 3 = 8) := ⟨by decide +kernel⟩
lemma w18_13_3 : cS2 mc 18 13 3 = 8 := (cBS2_eq 18 13 3).symm.trans wb18_13_3.down
noncomputable def wb18_13_4 : PLift (cBS2 18 13 4 = 1) := ⟨by decide +kernel⟩
lemma w18_13_4 : cS2 mc 18 13 4 = 1 := (cBS2_eq 18 13 4).symm.trans wb18_13_4.down
noncomputable def wb18_13_5 : PLift (cBS2 18 13 5 = 1) := ⟨by decide +kernel⟩
lemma w18_13_5 : cS2 mc 18 13 5 = 1 := (cBS2_eq 18 13 5).symm.trans wb18_13_5.down
noncomputable def wb18_14_0 : PLift (cBS2 18 14 0 = 38) := ⟨by decide +kernel⟩
lemma w18_14_0 : cS2 mc 18 14 0 = 38 := (cBS2_eq 18 14 0).symm.trans wb18_14_0.down
noncomputable def wb18_14_1 : PLift (cBS2 18 14 1 = 2) := ⟨by decide +kernel⟩
lemma w18_14_1 : cS2 mc 18 14 1 = 2 := (cBS2_eq 18 14 1).symm.trans wb18_14_1.down
noncomputable def wb18_14_2 : PLift (cBS2 18 14 2 = 8) := ⟨by decide +kernel⟩
lemma w18_14_2 : cS2 mc 18 14 2 = 8 := (cBS2_eq 18 14 2).symm.trans wb18_14_2.down
noncomputable def wb18_14_3 : PLift (cBS2 18 14 3 = 1) := ⟨by decide +kernel⟩
lemma w18_14_3 : cS2 mc 18 14 3 = 1 := (cBS2_eq 18 14 3).symm.trans wb18_14_3.down
noncomputable def wb18_14_4 : PLift (cBS2 18 14 4 = 1) := ⟨by decide +kernel⟩
lemma w18_14_4 : cS2 mc 18 14 4 = 1 := (cBS2_eq 18 14 4).symm.trans wb18_14_4.down
noncomputable def wb18_15_0 : PLift (cBS2 18 15 0 = 13) := ⟨by decide +kernel⟩
lemma w18_15_0 : cS2 mc 18 15 0 = 13 := (cBS2_eq 18 15 0).symm.trans wb18_15_0.down
noncomputable def wb18_15_1 : PLift (cBS2 18 15 1 = 1) := ⟨by decide +kernel⟩
lemma w18_15_1 : cS2 mc 18 15 1 = 1 := (cBS2_eq 18 15 1).symm.trans wb18_15_1.down
noncomputable def wb18_15_2 : PLift (cBS2 18 15 2 = 1) := ⟨by decide +kernel⟩
lemma w18_15_2 : cS2 mc 18 15 2 = 1 := (cBS2_eq 18 15 2).symm.trans wb18_15_2.down
noncomputable def wb18_15_3 : PLift (cBS2 18 15 3 = 1) := ⟨by decide +kernel⟩
lemma w18_15_3 : cS2 mc 18 15 3 = 1 := (cBS2_eq 18 15 3).symm.trans wb18_15_3.down
noncomputable def wb18_16_0 : PLift (cBS2 18 16 0 = 7) := ⟨by decide +kernel⟩
lemma w18_16_0 : cS2 mc 18 16 0 = 7 := (cBS2_eq 18 16 0).symm.trans wb18_16_0.down
noncomputable def wb18_16_1 : PLift (cBS2 18 16 1 = 0) := ⟨by decide +kernel⟩
lemma w18_16_1 : cS2 mc 18 16 1 = 0 := (cBS2_eq 18 16 1).symm.trans wb18_16_1.down
noncomputable def wb18_16_2 : PLift (cBS2 18 16 2 = 1) := ⟨by decide +kernel⟩
lemma w18_16_2 : cS2 mc 18 16 2 = 1 := (cBS2_eq 18 16 2).symm.trans wb18_16_2.down
noncomputable def wb18_17_0 : PLift (cBS2 18 17 0 = 0) := ⟨by decide +kernel⟩
lemma w18_17_0 : cS2 mc 18 17 0 = 0 := (cBS2_eq 18 17 0).symm.trans wb18_17_0.down
noncomputable def wb18_17_1 : PLift (cBS2 18 17 1 = 0) := ⟨by decide +kernel⟩
lemma w18_17_1 : cS2 mc 18 17 1 = 0 := (cBS2_eq 18 17 1).symm.trans wb18_17_1.down
noncomputable def wb18_18_0 : PLift (cBS2 18 18 0 = 1) := ⟨by decide +kernel⟩
lemma w18_18_0 : cS2 mc 18 18 0 = 1 := (cBS2_eq 18 18 0).symm.trans wb18_18_0.down
lemma w18_0 : cS1 mc 18 0 = 400284 := by
  simp [cS1, Finset.sum_range_succ, w18_0_0, w18_0_1, w18_0_2, w18_0_3, w18_0_4, w18_0_5, w18_0_6,
    w18_0_7, w18_0_8, w18_0_9, w18_0_10, w18_0_11, w18_0_12, w18_0_13, w18_0_14, w18_0_15,
    w18_0_16, w18_0_17, w18_0_18]
lemma w18_1 : cS1 mc 18 1 = 320526 := by
  simp [cS1, Finset.sum_range_succ, w18_1_0, w18_1_1, w18_1_2, w18_1_3, w18_1_4, w18_1_5, w18_1_6,
    w18_1_7, w18_1_8, w18_1_9, w18_1_10, w18_1_11, w18_1_12, w18_1_13, w18_1_14, w18_1_15,
    w18_1_16, w18_1_17]
lemma w18_2 : cS1 mc 18 2 = 223403 := by
  simp [cS1, Finset.sum_range_succ, w18_2_0, w18_2_1, w18_2_2, w18_2_3, w18_2_4, w18_2_5, w18_2_6,
    w18_2_7, w18_2_8, w18_2_9, w18_2_10, w18_2_11, w18_2_12, w18_2_13, w18_2_14, w18_2_15,
    w18_2_16]
lemma w18_3 : cS1 mc 18 3 = 159678 := by
  simp [cS1, Finset.sum_range_succ, w18_3_0, w18_3_1, w18_3_2, w18_3_3, w18_3_4, w18_3_5, w18_3_6,
    w18_3_7, w18_3_8, w18_3_9, w18_3_10, w18_3_11, w18_3_12, w18_3_13, w18_3_14, w18_3_15]
lemma w18_4 : cS1 mc 18 4 = 107008 := by
  simp [cS1, Finset.sum_range_succ, w18_4_0, w18_4_1, w18_4_2, w18_4_3, w18_4_4, w18_4_5, w18_4_6,
    w18_4_7, w18_4_8, w18_4_9, w18_4_10, w18_4_11, w18_4_12, w18_4_13, w18_4_14]
lemma w18_5 : cS1 mc 18 5 = 69716 := by
  simp [cS1, Finset.sum_range_succ, w18_5_0, w18_5_1, w18_5_2, w18_5_3, w18_5_4, w18_5_5, w18_5_6,
    w18_5_7, w18_5_8, w18_5_9, w18_5_10, w18_5_11, w18_5_12, w18_5_13]
lemma w18_6 : cS1 mc 18 6 = 43926 := by
  simp [cS1, Finset.sum_range_succ, w18_6_0, w18_6_1, w18_6_2, w18_6_3, w18_6_4, w18_6_5, w18_6_6,
    w18_6_7, w18_6_8, w18_6_9, w18_6_10, w18_6_11, w18_6_12]
lemma w18_7 : cS1 mc 18 7 = 26578 := by
  simp [cS1, Finset.sum_range_succ, w18_7_0, w18_7_1, w18_7_2, w18_7_3, w18_7_4, w18_7_5, w18_7_6,
    w18_7_7, w18_7_8, w18_7_9, w18_7_10, w18_7_11]
lemma w18_8 : cS1 mc 18 8 = 15292 := by
  simp [cS1, Finset.sum_range_succ, w18_8_0, w18_8_1, w18_8_2, w18_8_3, w18_8_4, w18_8_5, w18_8_6,
    w18_8_7, w18_8_8, w18_8_9, w18_8_10]
lemma w18_9 : cS1 mc 18 9 = 8248 := by
  simp [cS1, Finset.sum_range_succ, w18_9_0, w18_9_1, w18_9_2, w18_9_3, w18_9_4, w18_9_5, w18_9_6,
    w18_9_7, w18_9_8, w18_9_9]
lemma w18_10 : cS1 mc 18 10 = 4081 := by
  simp [cS1, Finset.sum_range_succ, w18_10_0, w18_10_1, w18_10_2, w18_10_3, w18_10_4, w18_10_5,
    w18_10_6, w18_10_7, w18_10_8]
lemma w18_11 : cS1 mc 18 11 = 1790 := by
  simp [cS1, Finset.sum_range_succ, w18_11_0, w18_11_1, w18_11_2, w18_11_3, w18_11_4, w18_11_5,
    w18_11_6, w18_11_7]
lemma w18_12 : cS1 mc 18 12 = 660 := by
  simp [cS1, Finset.sum_range_succ, w18_12_0, w18_12_1, w18_12_2, w18_12_3, w18_12_4, w18_12_5,
    w18_12_6]
lemma w18_13 : cS1 mc 18 13 = 196 := by
  simp [cS1, Finset.sum_range_succ, w18_13_0, w18_13_1, w18_13_2, w18_13_3, w18_13_4, w18_13_5]
lemma w18_14 : cS1 mc 18 14 = 50 := by
  simp [cS1, Finset.sum_range_succ, w18_14_0, w18_14_1, w18_14_2, w18_14_3, w18_14_4]
lemma w18_15 : cS1 mc 18 15 = 16 := by
  simp [cS1, Finset.sum_range_succ, w18_15_0, w18_15_1, w18_15_2, w18_15_3]
lemma w18_16 : cS1 mc 18 16 = 8 := by
  simp [cS1, Finset.sum_range_succ, w18_16_0, w18_16_1, w18_16_2]
lemma w18_17 : cS1 mc 18 17 = 0 := by
  simp [cS1, Finset.sum_range_succ, w18_17_0, w18_17_1]
lemma w18_18 : cS1 mc 18 18 = 1 := by
  simp [cS1, w18_18_0]
lemma w18 : cF mc 18 = 1381461 := by
  simp [cF, Finset.sum_range_succ, w18_0, w18_1, w18_2, w18_3, w18_4, w18_5, w18_6, w18_7, w18_8,
    w18_9, w18_10, w18_11, w18_12, w18_13, w18_14, w18_15, w18_16, w18_17, w18_18]
noncomputable def wb19_0_0 : PLift (cBS2 19 0 0 = 132726) := ⟨by decide +kernel⟩
lemma w19_0_0 : cS2 mc 19 0 0 = 132726 := (cBS2_eq 19 0 0).symm.trans wb19_0_0.down
noncomputable def wb19_0_1 : PLift (cBS2 19 0 1 = 121423) := ⟨by decide +kernel⟩
lemma w19_0_1 : cS2 mc 19 0 1 = 121423 := (cBS2_eq 19 0 1).symm.trans wb19_0_1.down
noncomputable def wb19_0_2 : PLift (cBS2 19 0 2 = 94186) := ⟨by decide +kernel⟩
lemma w19_0_2 : cS2 mc 19 0 2 = 94186 := (cBS2_eq 19 0 2).symm.trans wb19_0_2.down
noncomputable def wb19_0_3 : PLift (cBS2 19 0 3 = 68693) := ⟨by decide +kernel⟩
lemma w19_0_3 : cS2 mc 19 0 3 = 68693 := (cBS2_eq 19 0 3).symm.trans wb19_0_3.down
noncomputable def wb19_0_4 : PLift (cBS2 19 0 4 = 49129) := ⟨by decide +kernel⟩
lemma w19_0_4 : cS2 mc 19 0 4 = 49129 := (cBS2_eq 19 0 4).symm.trans wb19_0_4.down
noncomputable def wb19_0_5 : PLift (cBS2 19 0 5 = 34354) := ⟨by decide +kernel⟩
lemma w19_0_5 : cS2 mc 19 0 5 = 34354 := (cBS2_eq 19 0 5).symm.trans wb19_0_5.down
noncomputable def wb19_0_6 : PLift (cBS2 19 0 6 = 23399) := ⟨by decide +kernel⟩
lemma w19_0_6 : cS2 mc 19 0 6 = 23399 := (cBS2_eq 19 0 6).symm.trans wb19_0_6.down
noncomputable def wb19_0_7 : PLift (cBS2 19 0 7 = 15448) := ⟨by decide +kernel⟩
lemma w19_0_7 : cS2 mc 19 0 7 = 15448 := (cBS2_eq 19 0 7).symm.trans wb19_0_7.down
noncomputable def wb19_0_8 : PLift (cBS2 19 0 8 = 9821) := ⟨by decide +kernel⟩
lemma w19_0_8 : cS2 mc 19 0 8 = 9821 := (cBS2_eq 19 0 8).symm.trans wb19_0_8.down
noncomputable def wb19_0_9 : PLift (cBS2 19 0 9 = 5958) := ⟨by decide +kernel⟩
lemma w19_0_9 : cS2 mc 19 0 9 = 5958 := (cBS2_eq 19 0 9).symm.trans wb19_0_9.down
noncomputable def wb19_0_10 : PLift (cBS2 19 0 10 = 3404) := ⟨by decide +kernel⟩
lemma w19_0_10 : cS2 mc 19 0 10 = 3404 := (cBS2_eq 19 0 10).symm.trans wb19_0_10.down
noncomputable def wb19_0_11 : PLift (cBS2 19 0 11 = 1795) := ⟨by decide +kernel⟩
lemma w19_0_11 : cS2 mc 19 0 11 = 1795 := (cBS2_eq 19 0 11).symm.trans wb19_0_11.down
noncomputable def wb19_0_12 : PLift (cBS2 19 0 12 = 845) := ⟨by decide +kernel⟩
lemma w19_0_12 : cS2 mc 19 0 12 = 845 := (cBS2_eq 19 0 12).symm.trans wb19_0_12.down
noncomputable def wb19_0_13 : PLift (cBS2 19 0 13 = 334) := ⟨by decide +kernel⟩
lemma w19_0_13 : cS2 mc 19 0 13 = 334 := (cBS2_eq 19 0 13).symm.trans wb19_0_13.down
noncomputable def wb19_0_14 : PLift (cBS2 19 0 14 = 97) := ⟨by decide +kernel⟩
lemma w19_0_14 : cS2 mc 19 0 14 = 97 := (cBS2_eq 19 0 14).symm.trans wb19_0_14.down
noncomputable def wb19_0_15 : PLift (cBS2 19 0 15 = 14) := ⟨by decide +kernel⟩
lemma w19_0_15 : cS2 mc 19 0 15 = 14 := (cBS2_eq 19 0 15).symm.trans wb19_0_15.down
noncomputable def wb19_0_16 : PLift (cBS2 19 0 16 = 0) := ⟨by decide +kernel⟩
lemma w19_0_16 : cS2 mc 19 0 16 = 0 := (cBS2_eq 19 0 16).symm.trans wb19_0_16.down
noncomputable def wb19_0_17 : PLift (cBS2 19 0 17 = 0) := ⟨by decide +kernel⟩
lemma w19_0_17 : cS2 mc 19 0 17 = 0 := (cBS2_eq 19 0 17).symm.trans wb19_0_17.down
noncomputable def wb19_0_18 : PLift (cBS2 19 0 18 = 0) := ⟨by decide +kernel⟩
lemma w19_0_18 : cS2 mc 19 0 18 = 0 := (cBS2_eq 19 0 18).symm.trans wb19_0_18.down
noncomputable def wb19_0_19 : PLift (cBS2 19 0 19 = 0) := ⟨by decide +kernel⟩
lemma w19_0_19 : cS2 mc 19 0 19 = 0 := (cBS2_eq 19 0 19).symm.trans wb19_0_19.down
noncomputable def wb19_1_0 : PLift (cBS2 19 1 0 = 119824) := ⟨by decide +kernel⟩
lemma w19_1_0 : cS2 mc 19 1 0 = 119824 := (cBS2_eq 19 1 0).symm.trans wb19_1_0.down
noncomputable def wb19_1_1 : PLift (cBS2 19 1 1 = 96449) := ⟨by decide +kernel⟩
lemma w19_1_1 : cS2 mc 19 1 1 = 96449 := (cBS2_eq 19 1 1).symm.trans wb19_1_1.down
noncomputable def wb19_1_2 : PLift (cBS2 19 1 2 = 72986) := ⟨by decide +kernel⟩
lemma w19_1_2 : cS2 mc 19 1 2 = 72986 := (cBS2_eq 19 1 2).symm.trans wb19_1_2.down
noncomputable def wb19_1_3 : PLift (cBS2 19 1 3 = 52804) := ⟨by decide +kernel⟩
lemma w19_1_3 : cS2 mc 19 1 3 = 52804 := (cBS2_eq 19 1 3).symm.trans wb19_1_3.down
noncomputable def wb19_1_4 : PLift (cBS2 19 1 4 = 37459) := ⟨by decide +kernel⟩
lemma w19_1_4 : cS2 mc 19 1 4 = 37459 := (cBS2_eq 19 1 4).symm.trans wb19_1_4.down
noncomputable def wb19_1_5 : PLift (cBS2 19 1 5 = 25982) := ⟨by decide +kernel⟩
lemma w19_1_5 : cS2 mc 19 1 5 = 25982 := (cBS2_eq 19 1 5).symm.trans wb19_1_5.down
noncomputable def wb19_1_6 : PLift (cBS2 19 1 6 = 17557) := ⟨by decide +kernel⟩
lemma w19_1_6 : cS2 mc 19 1 6 = 17557 := (cBS2_eq 19 1 6).symm.trans wb19_1_6.down
noncomputable def wb19_1_7 : PLift (cBS2 19 1 7 = 11504) := ⟨by decide +kernel⟩
lemma w19_1_7 : cS2 mc 19 1 7 = 11504 := (cBS2_eq 19 1 7).symm.trans wb19_1_7.down
noncomputable def wb19_1_8 : PLift (cBS2 19 1 8 = 7263) := ⟨by decide +kernel⟩
lemma w19_1_8 : cS2 mc 19 1 8 = 7263 := (cBS2_eq 19 1 8).symm.trans wb19_1_8.down
noncomputable def wb19_1_9 : PLift (cBS2 19 1 9 = 4379) := ⟨by decide +kernel⟩
lemma w19_1_9 : cS2 mc 19 1 9 = 4379 := (cBS2_eq 19 1 9).symm.trans wb19_1_9.down
noncomputable def wb19_1_10 : PLift (cBS2 19 1 10 = 2488) := ⟨by decide +kernel⟩
lemma w19_1_10 : cS2 mc 19 1 10 = 2488 := (cBS2_eq 19 1 10).symm.trans wb19_1_10.down
noncomputable def wb19_1_11 : PLift (cBS2 19 1 11 = 1304) := ⟨by decide +kernel⟩
lemma w19_1_11 : cS2 mc 19 1 11 = 1304 := (cBS2_eq 19 1 11).symm.trans wb19_1_11.down
noncomputable def wb19_1_12 : PLift (cBS2 19 1 12 = 607) := ⟨by decide +kernel⟩
lemma w19_1_12 : cS2 mc 19 1 12 = 607 := (cBS2_eq 19 1 12).symm.trans wb19_1_12.down
noncomputable def wb19_1_13 : PLift (cBS2 19 1 13 = 232) := ⟨by decide +kernel⟩
lemma w19_1_13 : cS2 mc 19 1 13 = 232 := (cBS2_eq 19 1 13).symm.trans wb19_1_13.down
noncomputable def wb19_1_14 : PLift (cBS2 19 1 14 = 61) := ⟨by decide +kernel⟩
lemma w19_1_14 : cS2 mc 19 1 14 = 61 := (cBS2_eq 19 1 14).symm.trans wb19_1_14.down
noncomputable def wb19_1_15 : PLift (cBS2 19 1 15 = 10) := ⟨by decide +kernel⟩
lemma w19_1_15 : cS2 mc 19 1 15 = 10 := (cBS2_eq 19 1 15).symm.trans wb19_1_15.down
noncomputable def wb19_1_16 : PLift (cBS2 19 1 16 = 1) := ⟨by decide +kernel⟩
lemma w19_1_16 : cS2 mc 19 1 16 = 1 := (cBS2_eq 19 1 16).symm.trans wb19_1_16.down
noncomputable def wb19_1_17 : PLift (cBS2 19 1 17 = 0) := ⟨by decide +kernel⟩
lemma w19_1_17 : cS2 mc 19 1 17 = 0 := (cBS2_eq 19 1 17).symm.trans wb19_1_17.down
noncomputable def wb19_1_18 : PLift (cBS2 19 1 18 = 0) := ⟨by decide +kernel⟩
lemma w19_1_18 : cS2 mc 19 1 18 = 0 := (cBS2_eq 19 1 18).symm.trans wb19_1_18.down
noncomputable def wb19_2_0 : PLift (cBS2 19 2 0 = 88243) := ⟨by decide +kernel⟩
lemma w19_2_0 : cS2 mc 19 2 0 = 88243 := (cBS2_eq 19 2 0).symm.trans wb19_2_0.down
noncomputable def wb19_2_1 : PLift (cBS2 19 2 1 = 70632) := ⟨by decide +kernel⟩
lemma w19_2_1 : cS2 mc 19 2 1 = 70632 := (cBS2_eq 19 2 1).symm.trans wb19_2_1.down
noncomputable def wb19_2_2 : PLift (cBS2 19 2 2 = 52804) := ⟨by decide +kernel⟩
lemma w19_2_2 : cS2 mc 19 2 2 = 52804 := (cBS2_eq 19 2 2).symm.trans wb19_2_2.down
noncomputable def wb19_2_3 : PLift (cBS2 19 2 3 = 37459) := ⟨by decide +kernel⟩
lemma w19_2_3 : cS2 mc 19 2 3 = 37459 := (cBS2_eq 19 2 3).symm.trans wb19_2_3.down
noncomputable def wb19_2_4 : PLift (cBS2 19 2 4 = 25982) := ⟨by decide +kernel⟩
lemma w19_2_4 : cS2 mc 19 2 4 = 25982 := (cBS2_eq 19 2 4).symm.trans wb19_2_4.down
noncomputable def wb19_2_5 : PLift (cBS2 19 2 5 = 17557) := ⟨by decide +kernel⟩
lemma w19_2_5 : cS2 mc 19 2 5 = 17557 := (cBS2_eq 19 2 5).symm.trans wb19_2_5.down
noncomputable def wb19_2_6 : PLift (cBS2 19 2 6 = 11504) := ⟨by decide +kernel⟩
lemma w19_2_6 : cS2 mc 19 2 6 = 11504 := (cBS2_eq 19 2 6).symm.trans wb19_2_6.down
noncomputable def wb19_2_7 : PLift (cBS2 19 2 7 = 7263) := ⟨by decide +kernel⟩
lemma w19_2_7 : cS2 mc 19 2 7 = 7263 := (cBS2_eq 19 2 7).symm.trans wb19_2_7.down
noncomputable def wb19_2_8 : PLift (cBS2 19 2 8 = 4379) := ⟨by decide +kernel⟩
lemma w19_2_8 : cS2 mc 19 2 8 = 4379 := (cBS2_eq 19 2 8).symm.trans wb19_2_8.down
noncomputable def wb19_2_9 : PLift (cBS2 19 2 9 = 2488) := ⟨by decide +kernel⟩
lemma w19_2_9 : cS2 mc 19 2 9 = 2488 := (cBS2_eq 19 2 9).symm.trans wb19_2_9.down
noncomputable def wb19_2_10 : PLift (cBS2 19 2 10 = 1304) := ⟨by decide +kernel⟩
lemma w19_2_10 : cS2 mc 19 2 10 = 1304 := (cBS2_eq 19 2 10).symm.trans wb19_2_10.down
noncomputable def wb19_2_11 : PLift (cBS2 19 2 11 = 607) := ⟨by decide +kernel⟩
lemma w19_2_11 : cS2 mc 19 2 11 = 607 := (cBS2_eq 19 2 11).symm.trans wb19_2_11.down
noncomputable def wb19_2_12 : PLift (cBS2 19 2 12 = 232) := ⟨by decide +kernel⟩
lemma w19_2_12 : cS2 mc 19 2 12 = 232 := (cBS2_eq 19 2 12).symm.trans wb19_2_12.down
noncomputable def wb19_2_13 : PLift (cBS2 19 2 13 = 61) := ⟨by decide +kernel⟩
lemma w19_2_13 : cS2 mc 19 2 13 = 61 := (cBS2_eq 19 2 13).symm.trans wb19_2_13.down
noncomputable def wb19_2_14 : PLift (cBS2 19 2 14 = 10) := ⟨by decide +kernel⟩
lemma w19_2_14 : cS2 mc 19 2 14 = 10 := (cBS2_eq 19 2 14).symm.trans wb19_2_14.down
noncomputable def wb19_2_15 : PLift (cBS2 19 2 15 = 1) := ⟨by decide +kernel⟩
lemma w19_2_15 : cS2 mc 19 2 15 = 1 := (cBS2_eq 19 2 15).symm.trans wb19_2_15.down
noncomputable def wb19_2_16 : PLift (cBS2 19 2 16 = 0) := ⟨by decide +kernel⟩
lemma w19_2_16 : cS2 mc 19 2 16 = 0 := (cBS2_eq 19 2 16).symm.trans wb19_2_16.down
noncomputable def wb19_2_17 : PLift (cBS2 19 2 17 = 0) := ⟨by decide +kernel⟩
lemma w19_2_17 : cS2 mc 19 2 17 = 0 := (cBS2_eq 19 2 17).symm.trans wb19_2_17.down
noncomputable def wb19_3_0 : PLift (cBS2 19 3 0 = 68778) := ⟨by decide +kernel⟩
lemma w19_3_0 : cS2 mc 19 3 0 = 68778 := (cBS2_eq 19 3 0).symm.trans wb19_3_0.down
noncomputable def wb19_3_1 : PLift (cBS2 19 3 1 = 51377) := ⟨by decide +kernel⟩
lemma w19_3_1 : cS2 mc 19 3 1 = 51377 := (cBS2_eq 19 3 1).symm.trans wb19_3_1.down
noncomputable def wb19_3_2 : PLift (cBS2 19 3 2 = 38181) := ⟨by decide +kernel⟩
lemma w19_3_2 : cS2 mc 19 3 2 = 38181 := (cBS2_eq 19 3 2).symm.trans wb19_3_2.down
noncomputable def wb19_3_3 : PLift (cBS2 19 3 3 = 26600) := ⟨by decide +kernel⟩
lemma w19_3_3 : cS2 mc 19 3 3 = 26600 := (cBS2_eq 19 3 3).symm.trans wb19_3_3.down
noncomputable def wb19_3_4 : PLift (cBS2 19 3 4 = 18079) := ⟨by decide +kernel⟩
lemma w19_3_4 : cS2 mc 19 3 4 = 18079 := (cBS2_eq 19 3 4).symm.trans wb19_3_4.down
noncomputable def wb19_3_5 : PLift (cBS2 19 3 5 = 11938) := ⟨by decide +kernel⟩
lemma w19_3_5 : cS2 mc 19 3 5 = 11938 := (cBS2_eq 19 3 5).symm.trans wb19_3_5.down
noncomputable def wb19_3_6 : PLift (cBS2 19 3 6 = 7617) := ⟨by decide +kernel⟩
lemma w19_3_6 : cS2 mc 19 3 6 = 7617 := (cBS2_eq 19 3 6).symm.trans wb19_3_6.down
noncomputable def wb19_3_7 : PLift (cBS2 19 3 7 = 4661) := ⟨by decide +kernel⟩
lemma w19_3_7 : cS2 mc 19 3 7 = 4661 := (cBS2_eq 19 3 7).symm.trans wb19_3_7.down
noncomputable def wb19_3_8 : PLift (cBS2 19 3 8 = 2706) := ⟨by decide +kernel⟩
lemma w19_3_8 : cS2 mc 19 3 8 = 2706 := (cBS2_eq 19 3 8).symm.trans wb19_3_8.down
noncomputable def wb19_3_9 : PLift (cBS2 19 3 9 = 1466) := ⟨by decide +kernel⟩
lemma w19_3_9 : cS2 mc 19 3 9 = 1466 := (cBS2_eq 19 3 9).symm.trans wb19_3_9.down
noncomputable def wb19_3_10 : PLift (cBS2 19 3 10 = 721) := ⟨by decide +kernel⟩
lemma w19_3_10 : cS2 mc 19 3 10 = 721 := (cBS2_eq 19 3 10).symm.trans wb19_3_10.down
noncomputable def wb19_3_11 : PLift (cBS2 19 3 11 = 306) := ⟨by decide +kernel⟩
lemma w19_3_11 : cS2 mc 19 3 11 = 306 := (cBS2_eq 19 3 11).symm.trans wb19_3_11.down
noncomputable def wb19_3_12 : PLift (cBS2 19 3 12 = 103) := ⟨by decide +kernel⟩
lemma w19_3_12 : cS2 mc 19 3 12 = 103 := (cBS2_eq 19 3 12).symm.trans wb19_3_12.down
noncomputable def wb19_3_13 : PLift (cBS2 19 3 13 = 28) := ⟨by decide +kernel⟩
lemma w19_3_13 : cS2 mc 19 3 13 = 28 := (cBS2_eq 19 3 13).symm.trans wb19_3_13.down
noncomputable def wb19_3_14 : PLift (cBS2 19 3 14 = 8) := ⟨by decide +kernel⟩
lemma w19_3_14 : cS2 mc 19 3 14 = 8 := (cBS2_eq 19 3 14).symm.trans wb19_3_14.down
noncomputable def wb19_3_15 : PLift (cBS2 19 3 15 = 1) := ⟨by decide +kernel⟩
lemma w19_3_15 : cS2 mc 19 3 15 = 1 := (cBS2_eq 19 3 15).symm.trans wb19_3_15.down
noncomputable def wb19_3_16 : PLift (cBS2 19 3 16 = 1) := ⟨by decide +kernel⟩
lemma w19_3_16 : cS2 mc 19 3 16 = 1 := (cBS2_eq 19 3 16).symm.trans wb19_3_16.down
noncomputable def wb19_4_0 : PLift (cBS2 19 4 0 = 49204) := ⟨by decide +kernel⟩
lemma w19_4_0 : cS2 mc 19 4 0 = 49204 := (cBS2_eq 19 4 0).symm.trans wb19_4_0.down
noncomputable def wb19_4_1 : PLift (cBS2 19 4 1 = 36239) := ⟨by decide +kernel⟩
lemma w19_4_1 : cS2 mc 19 4 1 = 36239 := (cBS2_eq 19 4 1).symm.trans wb19_4_1.down
noncomputable def wb19_4_2 : PLift (cBS2 19 4 2 = 26600) := ⟨by decide +kernel⟩
lemma w19_4_2 : cS2 mc 19 4 2 = 26600 := (cBS2_eq 19 4 2).symm.trans wb19_4_2.down
noncomputable def wb19_4_3 : PLift (cBS2 19 4 3 = 18079) := ⟨by decide +kernel⟩
lemma w19_4_3 : cS2 mc 19 4 3 = 18079 := (cBS2_eq 19 4 3).symm.trans wb19_4_3.down
noncomputable def wb19_4_4 : PLift (cBS2 19 4 4 = 11938) := ⟨by decide +kernel⟩
lemma w19_4_4 : cS2 mc 19 4 4 = 11938 := (cBS2_eq 19 4 4).symm.trans wb19_4_4.down
noncomputable def wb19_4_5 : PLift (cBS2 19 4 5 = 7617) := ⟨by decide +kernel⟩
lemma w19_4_5 : cS2 mc 19 4 5 = 7617 := (cBS2_eq 19 4 5).symm.trans wb19_4_5.down
noncomputable def wb19_4_6 : PLift (cBS2 19 4 6 = 4661) := ⟨by decide +kernel⟩
lemma w19_4_6 : cS2 mc 19 4 6 = 4661 := (cBS2_eq 19 4 6).symm.trans wb19_4_6.down
noncomputable def wb19_4_7 : PLift (cBS2 19 4 7 = 2706) := ⟨by decide +kernel⟩
lemma w19_4_7 : cS2 mc 19 4 7 = 2706 := (cBS2_eq 19 4 7).symm.trans wb19_4_7.down
noncomputable def wb19_4_8 : PLift (cBS2 19 4 8 = 1466) := ⟨by decide +kernel⟩
lemma w19_4_8 : cS2 mc 19 4 8 = 1466 := (cBS2_eq 19 4 8).symm.trans wb19_4_8.down
noncomputable def wb19_4_9 : PLift (cBS2 19 4 9 = 721) := ⟨by decide +kernel⟩
lemma w19_4_9 : cS2 mc 19 4 9 = 721 := (cBS2_eq 19 4 9).symm.trans wb19_4_9.down
noncomputable def wb19_4_10 : PLift (cBS2 19 4 10 = 306) := ⟨by decide +kernel⟩
lemma w19_4_10 : cS2 mc 19 4 10 = 306 := (cBS2_eq 19 4 10).symm.trans wb19_4_10.down
noncomputable def wb19_4_11 : PLift (cBS2 19 4 11 = 103) := ⟨by decide +kernel⟩
lemma w19_4_11 : cS2 mc 19 4 11 = 103 := (cBS2_eq 19 4 11).symm.trans wb19_4_11.down
noncomputable def wb19_4_12 : PLift (cBS2 19 4 12 = 28) := ⟨by decide +kernel⟩
lemma w19_4_12 : cS2 mc 19 4 12 = 28 := (cBS2_eq 19 4 12).symm.trans wb19_4_12.down
noncomputable def wb19_4_13 : PLift (cBS2 19 4 13 = 8) := ⟨by decide +kernel⟩
lemma w19_4_13 : cS2 mc 19 4 13 = 8 := (cBS2_eq 19 4 13).symm.trans wb19_4_13.down
noncomputable def wb19_4_14 : PLift (cBS2 19 4 14 = 1) := ⟨by decide +kernel⟩
lemma w19_4_14 : cS2 mc 19 4 14 = 1 := (cBS2_eq 19 4 14).symm.trans wb19_4_14.down
noncomputable def wb19_4_15 : PLift (cBS2 19 4 15 = 1) := ⟨by decide +kernel⟩
lemma w19_4_15 : cS2 mc 19 4 15 = 1 := (cBS2_eq 19 4 15).symm.trans wb19_4_15.down
noncomputable def wb19_5_0 : PLift (cBS2 19 5 0 = 34420) := ⟨by decide +kernel⟩
lemma w19_5_0 : cS2 mc 19 5 0 = 34420 := (cBS2_eq 19 5 0).symm.trans wb19_5_0.down
noncomputable def wb19_5_1 : PLift (cBS2 19 5 1 = 24953) := ⟨by decide +kernel⟩
lemma w19_5_1 : cS2 mc 19 5 1 = 24953 := (cBS2_eq 19 5 1).symm.trans wb19_5_1.down
noncomputable def wb19_5_2 : PLift (cBS2 19 5 2 = 18079) := ⟨by decide +kernel⟩
lemma w19_5_2 : cS2 mc 19 5 2 = 18079 := (cBS2_eq 19 5 2).symm.trans wb19_5_2.down
noncomputable def wb19_5_3 : PLift (cBS2 19 5 3 = 11938) := ⟨by decide +kernel⟩
lemma w19_5_3 : cS2 mc 19 5 3 = 11938 := (cBS2_eq 19 5 3).symm.trans wb19_5_3.down
noncomputable def wb19_5_4 : PLift (cBS2 19 5 4 = 7617) := ⟨by decide +kernel⟩
lemma w19_5_4 : cS2 mc 19 5 4 = 7617 := (cBS2_eq 19 5 4).symm.trans wb19_5_4.down
noncomputable def wb19_5_5 : PLift (cBS2 19 5 5 = 4661) := ⟨by decide +kernel⟩
lemma w19_5_5 : cS2 mc 19 5 5 = 4661 := (cBS2_eq 19 5 5).symm.trans wb19_5_5.down
noncomputable def wb19_5_6 : PLift (cBS2 19 5 6 = 2706) := ⟨by decide +kernel⟩
lemma w19_5_6 : cS2 mc 19 5 6 = 2706 := (cBS2_eq 19 5 6).symm.trans wb19_5_6.down
noncomputable def wb19_5_7 : PLift (cBS2 19 5 7 = 1466) := ⟨by decide +kernel⟩
lemma w19_5_7 : cS2 mc 19 5 7 = 1466 := (cBS2_eq 19 5 7).symm.trans wb19_5_7.down
noncomputable def wb19_5_8 : PLift (cBS2 19 5 8 = 721) := ⟨by decide +kernel⟩
lemma w19_5_8 : cS2 mc 19 5 8 = 721 := (cBS2_eq 19 5 8).symm.trans wb19_5_8.down
noncomputable def wb19_5_9 : PLift (cBS2 19 5 9 = 306) := ⟨by decide +kernel⟩
lemma w19_5_9 : cS2 mc 19 5 9 = 306 := (cBS2_eq 19 5 9).symm.trans wb19_5_9.down
noncomputable def wb19_5_10 : PLift (cBS2 19 5 10 = 103) := ⟨by decide +kernel⟩
lemma w19_5_10 : cS2 mc 19 5 10 = 103 := (cBS2_eq 19 5 10).symm.trans wb19_5_10.down
noncomputable def wb19_5_11 : PLift (cBS2 19 5 11 = 28) := ⟨by decide +kernel⟩
lemma w19_5_11 : cS2 mc 19 5 11 = 28 := (cBS2_eq 19 5 11).symm.trans wb19_5_11.down
noncomputable def wb19_5_12 : PLift (cBS2 19 5 12 = 8) := ⟨by decide +kernel⟩
lemma w19_5_12 : cS2 mc 19 5 12 = 8 := (cBS2_eq 19 5 12).symm.trans wb19_5_12.down
noncomputable def wb19_5_13 : PLift (cBS2 19 5 13 = 1) := ⟨by decide +kernel⟩
lemma w19_5_13 : cS2 mc 19 5 13 = 1 := (cBS2_eq 19 5 13).symm.trans wb19_5_13.down
noncomputable def wb19_5_14 : PLift (cBS2 19 5 14 = 1) := ⟨by decide +kernel⟩
lemma w19_5_14 : cS2 mc 19 5 14 = 1 := (cBS2_eq 19 5 14).symm.trans wb19_5_14.down
noncomputable def wb19_6_0 : PLift (cBS2 19 6 0 = 23457) := ⟨by decide +kernel⟩
lemma w19_6_0 : cS2 mc 19 6 0 = 23457 := (cBS2_eq 19 6 0).symm.trans wb19_6_0.down
noncomputable def wb19_6_1 : PLift (cBS2 19 6 1 = 16703) := ⟨by decide +kernel⟩
lemma w19_6_1 : cS2 mc 19 6 1 = 16703 := (cBS2_eq 19 6 1).symm.trans wb19_6_1.down
noncomputable def wb19_6_2 : PLift (cBS2 19 6 2 = 11938) := ⟨by decide +kernel⟩
lemma w19_6_2 : cS2 mc 19 6 2 = 11938 := (cBS2_eq 19 6 2).symm.trans wb19_6_2.down
noncomputable def wb19_6_3 : PLift (cBS2 19 6 3 = 7617) := ⟨by decide +kernel⟩
lemma w19_6_3 : cS2 mc 19 6 3 = 7617 := (cBS2_eq 19 6 3).symm.trans wb19_6_3.down
noncomputable def wb19_6_4 : PLift (cBS2 19 6 4 = 4661) := ⟨by decide +kernel⟩
lemma w19_6_4 : cS2 mc 19 6 4 = 4661 := (cBS2_eq 19 6 4).symm.trans wb19_6_4.down
noncomputable def wb19_6_5 : PLift (cBS2 19 6 5 = 2706) := ⟨by decide +kernel⟩
lemma w19_6_5 : cS2 mc 19 6 5 = 2706 := (cBS2_eq 19 6 5).symm.trans wb19_6_5.down
noncomputable def wb19_6_6 : PLift (cBS2 19 6 6 = 1466) := ⟨by decide +kernel⟩
lemma w19_6_6 : cS2 mc 19 6 6 = 1466 := (cBS2_eq 19 6 6).symm.trans wb19_6_6.down
noncomputable def wb19_6_7 : PLift (cBS2 19 6 7 = 721) := ⟨by decide +kernel⟩
lemma w19_6_7 : cS2 mc 19 6 7 = 721 := (cBS2_eq 19 6 7).symm.trans wb19_6_7.down
noncomputable def wb19_6_8 : PLift (cBS2 19 6 8 = 306) := ⟨by decide +kernel⟩
lemma w19_6_8 : cS2 mc 19 6 8 = 306 := (cBS2_eq 19 6 8).symm.trans wb19_6_8.down
noncomputable def wb19_6_9 : PLift (cBS2 19 6 9 = 103) := ⟨by decide +kernel⟩
lemma w19_6_9 : cS2 mc 19 6 9 = 103 := (cBS2_eq 19 6 9).symm.trans wb19_6_9.down
noncomputable def wb19_6_10 : PLift (cBS2 19 6 10 = 28) := ⟨by decide +kernel⟩
lemma w19_6_10 : cS2 mc 19 6 10 = 28 := (cBS2_eq 19 6 10).symm.trans wb19_6_10.down
noncomputable def wb19_6_11 : PLift (cBS2 19 6 11 = 8) := ⟨by decide +kernel⟩
lemma w19_6_11 : cS2 mc 19 6 11 = 8 := (cBS2_eq 19 6 11).symm.trans wb19_6_11.down
noncomputable def wb19_6_12 : PLift (cBS2 19 6 12 = 1) := ⟨by decide +kernel⟩
lemma w19_6_12 : cS2 mc 19 6 12 = 1 := (cBS2_eq 19 6 12).symm.trans wb19_6_12.down
noncomputable def wb19_6_13 : PLift (cBS2 19 6 13 = 1) := ⟨by decide +kernel⟩
lemma w19_6_13 : cS2 mc 19 6 13 = 1 := (cBS2_eq 19 6 13).symm.trans wb19_6_13.down
noncomputable def wb19_7_0 : PLift (cBS2 19 7 0 = 15499) := ⟨by decide +kernel⟩
lemma w19_7_0 : cS2 mc 19 7 0 = 15499 := (cBS2_eq 19 7 0).symm.trans wb19_7_0.down
noncomputable def wb19_7_1 : PLift (cBS2 19 7 1 = 10809) := ⟨by decide +kernel⟩
lemma w19_7_1 : cS2 mc 19 7 1 = 10809 := (cBS2_eq 19 7 1).symm.trans wb19_7_1.down
noncomputable def wb19_7_2 : PLift (cBS2 19 7 2 = 7617) := ⟨by decide +kernel⟩
lemma w19_7_2 : cS2 mc 19 7 2 = 7617 := (cBS2_eq 19 7 2).symm.trans wb19_7_2.down
noncomputable def wb19_7_3 : PLift (cBS2 19 7 3 = 4661) := ⟨by decide +kernel⟩
lemma w19_7_3 : cS2 mc 19 7 3 = 4661 := (cBS2_eq 19 7 3).symm.trans wb19_7_3.down
noncomputable def wb19_7_4 : PLift (cBS2 19 7 4 = 2706) := ⟨by decide +kernel⟩
lemma w19_7_4 : cS2 mc 19 7 4 = 2706 := (cBS2_eq 19 7 4).symm.trans wb19_7_4.down
noncomputable def wb19_7_5 : PLift (cBS2 19 7 5 = 1466) := ⟨by decide +kernel⟩
lemma w19_7_5 : cS2 mc 19 7 5 = 1466 := (cBS2_eq 19 7 5).symm.trans wb19_7_5.down
noncomputable def wb19_7_6 : PLift (cBS2 19 7 6 = 721) := ⟨by decide +kernel⟩
lemma w19_7_6 : cS2 mc 19 7 6 = 721 := (cBS2_eq 19 7 6).symm.trans wb19_7_6.down
noncomputable def wb19_7_7 : PLift (cBS2 19 7 7 = 306) := ⟨by decide +kernel⟩
lemma w19_7_7 : cS2 mc 19 7 7 = 306 := (cBS2_eq 19 7 7).symm.trans wb19_7_7.down
noncomputable def wb19_7_8 : PLift (cBS2 19 7 8 = 103) := ⟨by decide +kernel⟩
lemma w19_7_8 : cS2 mc 19 7 8 = 103 := (cBS2_eq 19 7 8).symm.trans wb19_7_8.down
noncomputable def wb19_7_9 : PLift (cBS2 19 7 9 = 28) := ⟨by decide +kernel⟩
lemma w19_7_9 : cS2 mc 19 7 9 = 28 := (cBS2_eq 19 7 9).symm.trans wb19_7_9.down
noncomputable def wb19_7_10 : PLift (cBS2 19 7 10 = 8) := ⟨by decide +kernel⟩
lemma w19_7_10 : cS2 mc 19 7 10 = 8 := (cBS2_eq 19 7 10).symm.trans wb19_7_10.down
noncomputable def wb19_7_11 : PLift (cBS2 19 7 11 = 1) := ⟨by decide +kernel⟩
lemma w19_7_11 : cS2 mc 19 7 11 = 1 := (cBS2_eq 19 7 11).symm.trans wb19_7_11.down
noncomputable def wb19_7_12 : PLift (cBS2 19 7 12 = 1) := ⟨by decide +kernel⟩
lemma w19_7_12 : cS2 mc 19 7 12 = 1 := (cBS2_eq 19 7 12).symm.trans wb19_7_12.down
noncomputable def wb19_8_0 : PLift (cBS2 19 8 0 = 9866) := ⟨by decide +kernel⟩
lemma w19_8_0 : cS2 mc 19 8 0 = 9866 := (cBS2_eq 19 8 0).symm.trans wb19_8_0.down
noncomputable def wb19_8_1 : PLift (cBS2 19 8 1 = 6711) := ⟨by decide +kernel⟩
lemma w19_8_1 : cS2 mc 19 8 1 = 6711 := (cBS2_eq 19 8 1).symm.trans wb19_8_1.down
noncomputable def wb19_8_2 : PLift (cBS2 19 8 2 = 4661) := ⟨by decide +kernel⟩
lemma w19_8_2 : cS2 mc 19 8 2 = 4661 := (cBS2_eq 19 8 2).symm.trans wb19_8_2.down
noncomputable def wb19_8_3 : PLift (cBS2 19 8 3 = 2706) := ⟨by decide +kernel⟩
lemma w19_8_3 : cS2 mc 19 8 3 = 2706 := (cBS2_eq 19 8 3).symm.trans wb19_8_3.down
noncomputable def wb19_8_4 : PLift (cBS2 19 8 4 = 1466) := ⟨by decide +kernel⟩
lemma w19_8_4 : cS2 mc 19 8 4 = 1466 := (cBS2_eq 19 8 4).symm.trans wb19_8_4.down
noncomputable def wb19_8_5 : PLift (cBS2 19 8 5 = 721) := ⟨by decide +kernel⟩
lemma w19_8_5 : cS2 mc 19 8 5 = 721 := (cBS2_eq 19 8 5).symm.trans wb19_8_5.down
noncomputable def wb19_8_6 : PLift (cBS2 19 8 6 = 306) := ⟨by decide +kernel⟩
lemma w19_8_6 : cS2 mc 19 8 6 = 306 := (cBS2_eq 19 8 6).symm.trans wb19_8_6.down
noncomputable def wb19_8_7 : PLift (cBS2 19 8 7 = 103) := ⟨by decide +kernel⟩
lemma w19_8_7 : cS2 mc 19 8 7 = 103 := (cBS2_eq 19 8 7).symm.trans wb19_8_7.down
noncomputable def wb19_8_8 : PLift (cBS2 19 8 8 = 28) := ⟨by decide +kernel⟩
lemma w19_8_8 : cS2 mc 19 8 8 = 28 := (cBS2_eq 19 8 8).symm.trans wb19_8_8.down
noncomputable def wb19_8_9 : PLift (cBS2 19 8 9 = 8) := ⟨by decide +kernel⟩
lemma w19_8_9 : cS2 mc 19 8 9 = 8 := (cBS2_eq 19 8 9).symm.trans wb19_8_9.down
noncomputable def wb19_8_10 : PLift (cBS2 19 8 10 = 1) := ⟨by decide +kernel⟩
lemma w19_8_10 : cS2 mc 19 8 10 = 1 := (cBS2_eq 19 8 10).symm.trans wb19_8_10.down
noncomputable def wb19_8_11 : PLift (cBS2 19 8 11 = 1) := ⟨by decide +kernel⟩
lemma w19_8_11 : cS2 mc 19 8 11 = 1 := (cBS2_eq 19 8 11).symm.trans wb19_8_11.down
noncomputable def wb19_9_0 : PLift (cBS2 19 9 0 = 5998) := ⟨by decide +kernel⟩
lemma w19_9_0 : cS2 mc 19 9 0 = 5998 := (cBS2_eq 19 9 0).symm.trans wb19_9_0.down
noncomputable def wb19_9_1 : PLift (cBS2 19 9 1 = 3954) := ⟨by decide +kernel⟩
lemma w19_9_1 : cS2 mc 19 9 1 = 3954 := (cBS2_eq 19 9 1).symm.trans wb19_9_1.down
noncomputable def wb19_9_2 : PLift (cBS2 19 9 2 = 2706) := ⟨by decide +kernel⟩
lemma w19_9_2 : cS2 mc 19 9 2 = 2706 := (cBS2_eq 19 9 2).symm.trans wb19_9_2.down
noncomputable def wb19_9_3 : PLift (cBS2 19 9 3 = 1466) := ⟨by decide +kernel⟩
lemma w19_9_3 : cS2 mc 19 9 3 = 1466 := (cBS2_eq 19 9 3).symm.trans wb19_9_3.down
noncomputable def wb19_9_4 : PLift (cBS2 19 9 4 = 721) := ⟨by decide +kernel⟩
lemma w19_9_4 : cS2 mc 19 9 4 = 721 := (cBS2_eq 19 9 4).symm.trans wb19_9_4.down
noncomputable def wb19_9_5 : PLift (cBS2 19 9 5 = 306) := ⟨by decide +kernel⟩
lemma w19_9_5 : cS2 mc 19 9 5 = 306 := (cBS2_eq 19 9 5).symm.trans wb19_9_5.down
noncomputable def wb19_9_6 : PLift (cBS2 19 9 6 = 103) := ⟨by decide +kernel⟩
lemma w19_9_6 : cS2 mc 19 9 6 = 103 := (cBS2_eq 19 9 6).symm.trans wb19_9_6.down
noncomputable def wb19_9_7 : PLift (cBS2 19 9 7 = 28) := ⟨by decide +kernel⟩
lemma w19_9_7 : cS2 mc 19 9 7 = 28 := (cBS2_eq 19 9 7).symm.trans wb19_9_7.down
noncomputable def wb19_9_8 : PLift (cBS2 19 9 8 = 8) := ⟨by decide +kernel⟩
lemma w19_9_8 : cS2 mc 19 9 8 = 8 := (cBS2_eq 19 9 8).symm.trans wb19_9_8.down
noncomputable def wb19_9_9 : PLift (cBS2 19 9 9 = 1) := ⟨by decide +kernel⟩
lemma w19_9_9 : cS2 mc 19 9 9 = 1 := (cBS2_eq 19 9 9).symm.trans wb19_9_9.down
noncomputable def wb19_9_10 : PLift (cBS2 19 9 10 = 1) := ⟨by decide +kernel⟩
lemma w19_9_10 : cS2 mc 19 9 10 = 1 := (cBS2_eq 19 9 10).symm.trans wb19_9_10.down
noncomputable def wb19_10_0 : PLift (cBS2 19 10 0 = 3440) := ⟨by decide +kernel⟩
lemma w19_10_0 : cS2 mc 19 10 0 = 3440 := (cBS2_eq 19 10 0).symm.trans wb19_10_0.down
noncomputable def wb19_10_1 : PLift (cBS2 19 10 1 = 2174) := ⟨by decide +kernel⟩
lemma w19_10_1 : cS2 mc 19 10 1 = 2174 := (cBS2_eq 19 10 1).symm.trans wb19_10_1.down
noncomputable def wb19_10_2 : PLift (cBS2 19 10 2 = 1466) := ⟨by decide +kernel⟩
lemma w19_10_2 : cS2 mc 19 10 2 = 1466 := (cBS2_eq 19 10 2).symm.trans wb19_10_2.down
noncomputable def wb19_10_3 : PLift (cBS2 19 10 3 = 721) := ⟨by decide +kernel⟩
lemma w19_10_3 : cS2 mc 19 10 3 = 721 := (cBS2_eq 19 10 3).symm.trans wb19_10_3.down
noncomputable def wb19_10_4 : PLift (cBS2 19 10 4 = 306) := ⟨by decide +kernel⟩
lemma w19_10_4 : cS2 mc 19 10 4 = 306 := (cBS2_eq 19 10 4).symm.trans wb19_10_4.down
noncomputable def wb19_10_5 : PLift (cBS2 19 10 5 = 103) := ⟨by decide +kernel⟩
lemma w19_10_5 : cS2 mc 19 10 5 = 103 := (cBS2_eq 19 10 5).symm.trans wb19_10_5.down
noncomputable def wb19_10_6 : PLift (cBS2 19 10 6 = 28) := ⟨by decide +kernel⟩
lemma w19_10_6 : cS2 mc 19 10 6 = 28 := (cBS2_eq 19 10 6).symm.trans wb19_10_6.down
noncomputable def wb19_10_7 : PLift (cBS2 19 10 7 = 8) := ⟨by decide +kernel⟩
lemma w19_10_7 : cS2 mc 19 10 7 = 8 := (cBS2_eq 19 10 7).symm.trans wb19_10_7.down
noncomputable def wb19_10_8 : PLift (cBS2 19 10 8 = 1) := ⟨by decide +kernel⟩
lemma w19_10_8 : cS2 mc 19 10 8 = 1 := (cBS2_eq 19 10 8).symm.trans wb19_10_8.down
noncomputable def wb19_10_9 : PLift (cBS2 19 10 9 = 1) := ⟨by decide +kernel⟩
lemma w19_10_9 : cS2 mc 19 10 9 = 1 := (cBS2_eq 19 10 9).symm.trans wb19_10_9.down
noncomputable def wb19_11_0 : PLift (cBS2 19 11 0 = 1828) := ⟨by decide +kernel⟩
lemma w19_11_0 : cS2 mc 19 11 0 = 1828 := (cBS2_eq 19 11 0).symm.trans wb19_11_0.down
noncomputable def wb19_11_1 : PLift (cBS2 19 11 1 = 1085) := ⟨by decide +kernel⟩
lemma w19_11_1 : cS2 mc 19 11 1 = 1085 := (cBS2_eq 19 11 1).symm.trans wb19_11_1.down
noncomputable def wb19_11_2 : PLift (cBS2 19 11 2 = 721) := ⟨by decide +kernel⟩
lemma w19_11_2 : cS2 mc 19 11 2 = 721 := (cBS2_eq 19 11 2).symm.trans wb19_11_2.down
noncomputable def wb19_11_3 : PLift (cBS2 19 11 3 = 306) := ⟨by decide +kernel⟩
lemma w19_11_3 : cS2 mc 19 11 3 = 306 := (cBS2_eq 19 11 3).symm.trans wb19_11_3.down
noncomputable def wb19_11_4 : PLift (cBS2 19 11 4 = 103) := ⟨by decide +kernel⟩
lemma w19_11_4 : cS2 mc 19 11 4 = 103 := (cBS2_eq 19 11 4).symm.trans wb19_11_4.down
noncomputable def wb19_11_5 : PLift (cBS2 19 11 5 = 28) := ⟨by decide +kernel⟩
lemma w19_11_5 : cS2 mc 19 11 5 = 28 := (cBS2_eq 19 11 5).symm.trans wb19_11_5.down
noncomputable def wb19_11_6 : PLift (cBS2 19 11 6 = 8) := ⟨by decide +kernel⟩
lemma w19_11_6 : cS2 mc 19 11 6 = 8 := (cBS2_eq 19 11 6).symm.trans wb19_11_6.down
noncomputable def wb19_11_7 : PLift (cBS2 19 11 7 = 1) := ⟨by decide +kernel⟩
lemma w19_11_7 : cS2 mc 19 11 7 = 1 := (cBS2_eq 19 11 7).symm.trans wb19_11_7.down
noncomputable def wb19_11_8 : PLift (cBS2 19 11 8 = 1) := ⟨by decide +kernel⟩
lemma w19_11_8 : cS2 mc 19 11 8 = 1 := (cBS2_eq 19 11 8).symm.trans wb19_11_8.down
noncomputable def wb19_12_0 : PLift (cBS2 19 12 0 = 876) := ⟨by decide +kernel⟩
lemma w19_12_0 : cS2 mc 19 12 0 = 876 := (cBS2_eq 19 12 0).symm.trans wb19_12_0.down
noncomputable def wb19_12_1 : PLift (cBS2 19 12 1 = 467) := ⟨by decide +kernel⟩
lemma w19_12_1 : cS2 mc 19 12 1 = 467 := (cBS2_eq 19 12 1).symm.trans wb19_12_1.down
noncomputable def wb19_12_2 : PLift (cBS2 19 12 2 = 306) := ⟨by decide +kernel⟩
lemma w19_12_2 : cS2 mc 19 12 2 = 306 := (cBS2_eq 19 12 2).symm.trans wb19_12_2.down
noncomputable def wb19_12_3 : PLift (cBS2 19 12 3 = 103) := ⟨by decide +kernel⟩
lemma w19_12_3 : cS2 mc 19 12 3 = 103 := (cBS2_eq 19 12 3).symm.trans wb19_12_3.down
noncomputable def wb19_12_4 : PLift (cBS2 19 12 4 = 28) := ⟨by decide +kernel⟩
lemma w19_12_4 : cS2 mc 19 12 4 = 28 := (cBS2_eq 19 12 4).symm.trans wb19_12_4.down
noncomputable def wb19_12_5 : PLift (cBS2 19 12 5 = 8) := ⟨by decide +kernel⟩
lemma w19_12_5 : cS2 mc 19 12 5 = 8 := (cBS2_eq 19 12 5).symm.trans wb19_12_5.down
noncomputable def wb19_12_6 : PLift (cBS2 19 12 6 = 1) := ⟨by decide +kernel⟩
lemma w19_12_6 : cS2 mc 19 12 6 = 1 := (cBS2_eq 19 12 6).symm.trans wb19_12_6.down
noncomputable def wb19_12_7 : PLift (cBS2 19 12 7 = 1) := ⟨by decide +kernel⟩
lemma w19_12_7 : cS2 mc 19 12 7 = 1 := (cBS2_eq 19 12 7).symm.trans wb19_12_7.down
noncomputable def wb19_13_0 : PLift (cBS2 19 13 0 = 364) := ⟨by decide +kernel⟩
lemma w19_13_0 : cS2 mc 19 13 0 = 364 := (cBS2_eq 19 13 0).symm.trans wb19_13_0.down
noncomputable def wb19_13_1 : PLift (cBS2 19 13 1 = 155) := ⟨by decide +kernel⟩
lemma w19_13_1 : cS2 mc 19 13 1 = 155 := (cBS2_eq 19 13 1).symm.trans wb19_13_1.down
noncomputable def wb19_13_2 : PLift (cBS2 19 13 2 = 103) := ⟨by decide +kernel⟩
lemma w19_13_2 : cS2 mc 19 13 2 = 103 := (cBS2_eq 19 13 2).symm.trans wb19_13_2.down
noncomputable def wb19_13_3 : PLift (cBS2 19 13 3 = 28) := ⟨by decide +kernel⟩
lemma w19_13_3 : cS2 mc 19 13 3 = 28 := (cBS2_eq 19 13 3).symm.trans wb19_13_3.down
noncomputable def wb19_13_4 : PLift (cBS2 19 13 4 = 8) := ⟨by decide +kernel⟩
lemma w19_13_4 : cS2 mc 19 13 4 = 8 := (cBS2_eq 19 13 4).symm.trans wb19_13_4.down
noncomputable def wb19_13_5 : PLift (cBS2 19 13 5 = 1) := ⟨by decide +kernel⟩
lemma w19_13_5 : cS2 mc 19 13 5 = 1 := (cBS2_eq 19 13 5).symm.trans wb19_13_5.down
noncomputable def wb19_13_6 : PLift (cBS2 19 13 6 = 1) := ⟨by decide +kernel⟩
lemma w19_13_6 : cS2 mc 19 13 6 = 1 := (cBS2_eq 19 13 6).symm.trans wb19_13_6.down
noncomputable def wb19_14_0 : PLift (cBS2 19 14 0 = 127) := ⟨by decide +kernel⟩
lemma w19_14_0 : cS2 mc 19 14 0 = 127 := (cBS2_eq 19 14 0).symm.trans wb19_14_0.down
noncomputable def wb19_14_1 : PLift (cBS2 19 14 1 = 31) := ⟨by decide +kernel⟩
lemma w19_14_1 : cS2 mc 19 14 1 = 31 := (cBS2_eq 19 14 1).symm.trans wb19_14_1.down
noncomputable def wb19_14_2 : PLift (cBS2 19 14 2 = 28) := ⟨by decide +kernel⟩
lemma w19_14_2 : cS2 mc 19 14 2 = 28 := (cBS2_eq 19 14 2).symm.trans wb19_14_2.down
noncomputable def wb19_14_3 : PLift (cBS2 19 14 3 = 8) := ⟨by decide +kernel⟩
lemma w19_14_3 : cS2 mc 19 14 3 = 8 := (cBS2_eq 19 14 3).symm.trans wb19_14_3.down
noncomputable def wb19_14_4 : PLift (cBS2 19 14 4 = 1) := ⟨by decide +kernel⟩
lemma w19_14_4 : cS2 mc 19 14 4 = 1 := (cBS2_eq 19 14 4).symm.trans wb19_14_4.down
noncomputable def wb19_14_5 : PLift (cBS2 19 14 5 = 1) := ⟨by decide +kernel⟩
lemma w19_14_5 : cS2 mc 19 14 5 = 1 := (cBS2_eq 19 14 5).symm.trans wb19_14_5.down
noncomputable def wb19_15_0 : PLift (cBS2 19 15 0 = 38) := ⟨by decide +kernel⟩
lemma w19_15_0 : cS2 mc 19 15 0 = 38 := (cBS2_eq 19 15 0).symm.trans wb19_15_0.down
noncomputable def wb19_15_1 : PLift (cBS2 19 15 1 = 2) := ⟨by decide +kernel⟩
lemma w19_15_1 : cS2 mc 19 15 1 = 2 := (cBS2_eq 19 15 1).symm.trans wb19_15_1.down
noncomputable def wb19_15_2 : PLift (cBS2 19 15 2 = 8) := ⟨by decide +kernel⟩
lemma w19_15_2 : cS2 mc 19 15 2 = 8 := (cBS2_eq 19 15 2).symm.trans wb19_15_2.down
noncomputable def wb19_15_3 : PLift (cBS2 19 15 3 = 1) := ⟨by decide +kernel⟩
lemma w19_15_3 : cS2 mc 19 15 3 = 1 := (cBS2_eq 19 15 3).symm.trans wb19_15_3.down
noncomputable def wb19_15_4 : PLift (cBS2 19 15 4 = 1) := ⟨by decide +kernel⟩
lemma w19_15_4 : cS2 mc 19 15 4 = 1 := (cBS2_eq 19 15 4).symm.trans wb19_15_4.down
noncomputable def wb19_16_0 : PLift (cBS2 19 16 0 = 13) := ⟨by decide +kernel⟩
lemma w19_16_0 : cS2 mc 19 16 0 = 13 := (cBS2_eq 19 16 0).symm.trans wb19_16_0.down
noncomputable def wb19_16_1 : PLift (cBS2 19 16 1 = 1) := ⟨by decide +kernel⟩
lemma w19_16_1 : cS2 mc 19 16 1 = 1 := (cBS2_eq 19 16 1).symm.trans wb19_16_1.down
noncomputable def wb19_16_2 : PLift (cBS2 19 16 2 = 1) := ⟨by decide +kernel⟩
lemma w19_16_2 : cS2 mc 19 16 2 = 1 := (cBS2_eq 19 16 2).symm.trans wb19_16_2.down
noncomputable def wb19_16_3 : PLift (cBS2 19 16 3 = 1) := ⟨by decide +kernel⟩
lemma w19_16_3 : cS2 mc 19 16 3 = 1 := (cBS2_eq 19 16 3).symm.trans wb19_16_3.down
noncomputable def wb19_17_0 : PLift (cBS2 19 17 0 = 7) := ⟨by decide +kernel⟩
lemma w19_17_0 : cS2 mc 19 17 0 = 7 := (cBS2_eq 19 17 0).symm.trans wb19_17_0.down
noncomputable def wb19_17_1 : PLift (cBS2 19 17 1 = 0) := ⟨by decide +kernel⟩
lemma w19_17_1 : cS2 mc 19 17 1 = 0 := (cBS2_eq 19 17 1).symm.trans wb19_17_1.down
noncomputable def wb19_17_2 : PLift (cBS2 19 17 2 = 1) := ⟨by decide +kernel⟩
lemma w19_17_2 : cS2 mc 19 17 2 = 1 := (cBS2_eq 19 17 2).symm.trans wb19_17_2.down
noncomputable def wb19_18_0 : PLift (cBS2 19 18 0 = 0) := ⟨by decide +kernel⟩
lemma w19_18_0 : cS2 mc 19 18 0 = 0 := (cBS2_eq 19 18 0).symm.trans wb19_18_0.down
noncomputable def wb19_18_1 : PLift (cBS2 19 18 1 = 0) := ⟨by decide +kernel⟩
lemma w19_18_1 : cS2 mc 19 18 1 = 0 := (cBS2_eq 19 18 1).symm.trans wb19_18_1.down
noncomputable def wb19_19_0 : PLift (cBS2 19 19 0 = 1) := ⟨by decide +kernel⟩
lemma w19_19_0 : cS2 mc 19 19 0 = 1 := (cBS2_eq 19 19 0).symm.trans wb19_19_0.down
lemma w19_0 : cS1 mc 19 0 = 561626 := by
  simp [cS1, Finset.sum_range_succ, w19_0_0, w19_0_1, w19_0_2, w19_0_3, w19_0_4, w19_0_5, w19_0_6,
    w19_0_7, w19_0_8, w19_0_9, w19_0_10, w19_0_11, w19_0_12, w19_0_13, w19_0_14, w19_0_15,
    w19_0_16, w19_0_17, w19_0_18, w19_0_19]
lemma w19_1 : cS1 mc 19 1 = 450910 := by
  simp [cS1, Finset.sum_range_succ, w19_1_0, w19_1_1, w19_1_2, w19_1_3, w19_1_4, w19_1_5, w19_1_6,
    w19_1_7, w19_1_8, w19_1_9, w19_1_10, w19_1_11, w19_1_12, w19_1_13, w19_1_14, w19_1_15,
    w19_1_16, w19_1_17, w19_1_18]
lemma w19_2 : cS1 mc 19 2 = 320526 := by
  simp [cS1, Finset.sum_range_succ, w19_2_0, w19_2_1, w19_2_2, w19_2_3, w19_2_4, w19_2_5, w19_2_6,
    w19_2_7, w19_2_8, w19_2_9, w19_2_10, w19_2_11, w19_2_12, w19_2_13, w19_2_14, w19_2_15,
    w19_2_16, w19_2_17]
lemma w19_3 : cS1 mc 19 3 = 232571 := by
  simp [cS1, Finset.sum_range_succ, w19_3_0, w19_3_1, w19_3_2, w19_3_3, w19_3_4, w19_3_5, w19_3_6,
    w19_3_7, w19_3_8, w19_3_9, w19_3_10, w19_3_11, w19_3_12, w19_3_13, w19_3_14, w19_3_15,
    w19_3_16]
lemma w19_4 : cS1 mc 19 4 = 159678 := by
  simp [cS1, Finset.sum_range_succ, w19_4_0, w19_4_1, w19_4_2, w19_4_3, w19_4_4, w19_4_5, w19_4_6,
    w19_4_7, w19_4_8, w19_4_9, w19_4_10, w19_4_11, w19_4_12, w19_4_13, w19_4_14, w19_4_15]
lemma w19_5 : cS1 mc 19 5 = 107008 := by
  simp [cS1, Finset.sum_range_succ, w19_5_0, w19_5_1, w19_5_2, w19_5_3, w19_5_4, w19_5_5, w19_5_6,
    w19_5_7, w19_5_8, w19_5_9, w19_5_10, w19_5_11, w19_5_12, w19_5_13, w19_5_14]
lemma w19_6 : cS1 mc 19 6 = 69716 := by
  simp [cS1, Finset.sum_range_succ, w19_6_0, w19_6_1, w19_6_2, w19_6_3, w19_6_4, w19_6_5, w19_6_6,
    w19_6_7, w19_6_8, w19_6_9, w19_6_10, w19_6_11, w19_6_12, w19_6_13]
lemma w19_7 : cS1 mc 19 7 = 43926 := by
  simp [cS1, Finset.sum_range_succ, w19_7_0, w19_7_1, w19_7_2, w19_7_3, w19_7_4, w19_7_5, w19_7_6,
    w19_7_7, w19_7_8, w19_7_9, w19_7_10, w19_7_11, w19_7_12]
lemma w19_8 : cS1 mc 19 8 = 26578 := by
  simp [cS1, Finset.sum_range_succ, w19_8_0, w19_8_1, w19_8_2, w19_8_3, w19_8_4, w19_8_5, w19_8_6,
    w19_8_7, w19_8_8, w19_8_9, w19_8_10, w19_8_11]
lemma w19_9 : cS1 mc 19 9 = 15292 := by
  simp [cS1, Finset.sum_range_succ, w19_9_0, w19_9_1, w19_9_2, w19_9_3, w19_9_4, w19_9_5, w19_9_6,
    w19_9_7, w19_9_8, w19_9_9, w19_9_10]
lemma w19_10 : cS1 mc 19 10 = 8248 := by
  simp [cS1, Finset.sum_range_succ, w19_10_0, w19_10_1, w19_10_2, w19_10_3, w19_10_4, w19_10_5,
    w19_10_6, w19_10_7, w19_10_8, w19_10_9]
lemma w19_11 : cS1 mc 19 11 = 4081 := by
  simp [cS1, Finset.sum_range_succ, w19_11_0, w19_11_1, w19_11_2, w19_11_3, w19_11_4, w19_11_5,
    w19_11_6, w19_11_7, w19_11_8]
lemma w19_12 : cS1 mc 19 12 = 1790 := by
  simp [cS1, Finset.sum_range_succ, w19_12_0, w19_12_1, w19_12_2, w19_12_3, w19_12_4, w19_12_5,
    w19_12_6, w19_12_7]
lemma w19_13 : cS1 mc 19 13 = 660 := by
  simp [cS1, Finset.sum_range_succ, w19_13_0, w19_13_1, w19_13_2, w19_13_3, w19_13_4, w19_13_5,
    w19_13_6]
lemma w19_14 : cS1 mc 19 14 = 196 := by
  simp [cS1, Finset.sum_range_succ, w19_14_0, w19_14_1, w19_14_2, w19_14_3, w19_14_4, w19_14_5]
lemma w19_15 : cS1 mc 19 15 = 50 := by
  simp [cS1, Finset.sum_range_succ, w19_15_0, w19_15_1, w19_15_2, w19_15_3, w19_15_4]
lemma w19_16 : cS1 mc 19 16 = 16 := by
  simp [cS1, Finset.sum_range_succ, w19_16_0, w19_16_1, w19_16_2, w19_16_3]
lemma w19_17 : cS1 mc 19 17 = 8 := by
  simp [cS1, Finset.sum_range_succ, w19_17_0, w19_17_1, w19_17_2]
lemma w19_18 : cS1 mc 19 18 = 0 := by
  simp [cS1, Finset.sum_range_succ, w19_18_0, w19_18_1]
lemma w19_19 : cS1 mc 19 19 = 1 := by
  simp [cS1, w19_19_0]
lemma w19 : cF mc 19 = 2002881 := by
  simp [cF, Finset.sum_range_succ, w19_0, w19_1, w19_2, w19_3, w19_4, w19_5, w19_6, w19_7, w19_8,
    w19_9, w19_10, w19_11, w19_12, w19_13, w19_14, w19_15, w19_16, w19_17, w19_18, w19_19]

lemma a0 : a 0 = 0 :=
  (((a_eq 0).trans (card_V_W mc (0 + 2))).trans (card_W mc (0 + 2))).trans w2
/-- Controls: the entry's first terms a(1), ..., a(17). -/
lemma a1 : a 1 = 1 :=
  (((a_eq 1).trans (card_V_W mc (1 + 2))).trans (card_W mc (1 + 2))).trans w3
lemma a2 : a 2 = 4 :=
  (((a_eq 2).trans (card_V_W mc (2 + 2))).trans (card_W mc (2 + 2))).trans w4
lemma a3 : a 3 = 31 :=
  (((a_eq 3).trans (card_V_W mc (3 + 2))).trans (card_W mc (3 + 2))).trans w5
lemma a4 : a 4 = 231 :=
  (((a_eq 4).trans (card_V_W mc (4 + 2))).trans (card_W mc (4 + 2))).trans w6
lemma a5 : a 5 = 1093 :=
  (((a_eq 5).trans (card_V_W mc (5 + 2))).trans (card_W mc (5 + 2))).trans w7
lemma a6 : a 6 = 3631 :=
  (((a_eq 6).trans (card_V_W mc (6 + 2))).trans (card_W mc (6 + 2))).trans w8
lemma a7 : a 7 = 9576 :=
  (((a_eq 7).trans (card_V_W mc (7 + 2))).trans (card_W mc (7 + 2))).trans w9
lemma a8 : a 8 = 21660 :=
  (((a_eq 8).trans (card_V_W mc (8 + 2))).trans (card_W mc (8 + 2))).trans w10
lemma a9 : a 9 = 43980 :=
  (((a_eq 9).trans (card_V_W mc (9 + 2))).trans (card_W mc (9 + 2))).trans w11
lemma a10 : a 10 = 82453 :=
  (((a_eq 10).trans (card_V_W mc (10 + 2))).trans (card_W mc (10 + 2))).trans w12
lemma a11 : a 11 = 145376 :=
  (((a_eq 11).trans (card_V_W mc (11 + 2))).trans (card_W mc (11 + 2))).trans w13
lemma a12 : a 12 = 244106 :=
  (((a_eq 12).trans (card_V_W mc (12 + 2))).trans (card_W mc (12 + 2))).trans w14
lemma a13 : a 13 = 393876 :=
  (((a_eq 13).trans (card_V_W mc (13 + 2))).trans (card_W mc (13 + 2))).trans w15
lemma a14 : a 14 = 614764 :=
  (((a_eq 14).trans (card_V_W mc (14 + 2))).trans (card_W mc (14 + 2))).trans w16
lemma a15 : a 15 = 932833 :=
  (((a_eq 15).trans (card_V_W mc (15 + 2))).trans (card_W mc (15 + 2))).trans w17
lemma a16 : a 16 = 1381461 :=
  (((a_eq 16).trans (card_V_W mc (16 + 2))).trans (card_W mc (16 + 2))).trans w18
lemma a17 : a 17 = 2002881 :=
  (((a_eq 17).trans (card_V_W mc (17 + 2))).trans (card_W mc (17 + 2))).trans w19

lemma rec_big (k : ℕ) :
    a (k + 18) + 36 * a (k + 16) + 126 * a (k + 14) + 84 * a (k + 12) + 9 * a (k + 10) =
      9 * a (k + 17) + 84 * a (k + 15) + 126 * a (k + 13) + 36 * a (k + 11) + a (k + 9) := by
  have h := lev0 mc inv0 inv1 inv2 inv3 inv4 inv5 inv6 inv7 inv8 (k + 11) (by omega)
  have e0 := a_eq (k + 9)
  have e1 := a_eq (k + 10)
  have e2 := a_eq (k + 11)
  have e3 := a_eq (k + 12)
  have e4 := a_eq (k + 13)
  have e5 := a_eq (k + 14)
  have e6 := a_eq (k + 15)
  have e7 := a_eq (k + 16)
  have e8 := a_eq (k + 17)
  have e9 := a_eq (k + 18)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  omega

lemma recur (n : ℕ) (hn : 12 < n) :
    (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  rcases Nat.lt_or_ge n 18 with h | h
  · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 18 := ⟨n - 18, by omega⟩
    rw [show k + 18 - 1 = k + 17 by omega, show k + 18 - 2 = k + 16 by omega, show k + 18 - 3 = k + 15 by omega, show k + 18 - 4 = k + 14 by omega, show k + 18 - 5 = k + 13 by omega, show k + 18 - 6 = k + 12 by omega, show k + 18 - 7 = k + 11 by omega, show k + 18 - 8 = k + 10 by omega, show k + 18 - 9 = k + 9 by omega]
    have := rec_big k
    omega

lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 9 : PowerSeries ℤ) =
    X * (1 - 5 * X + 31 * X ^ 2 + 12 * X ^ 3 - 80 * X ^ 4 - 116 * X ^ 5 + 327 * X ^ 6 - 120 * X ^ 7 - 147 * X ^ 8 + 120 * X ^ 9 - 20 * X ^ 10 - 2 * X ^ 11) := by
  have e : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 9 : PowerSeries ℤ) =
      PowerSeries.mk (fun n => (a n : ℤ))
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 9 * X ^ 1
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 36 * X ^ 2
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 84 * X ^ 3
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 126 * X ^ 4
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 126 * X ^ 5
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 84 * X ^ 6
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 36 * X ^ 7
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 9 * X ^ 8
      - PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 9 := by
    simp only [map_ofNat]
    ring
  have hN : (X * (1 - 5 * X + 31 * X ^ 2 + 12 * X ^ 3 - 80 * X ^ 4 - 116 * X ^ 5 + 327 * X ^ 6 - 120 * X ^ 7 - 147 * X ^ 8 + 120 * X ^ 9 - 20 * X ^ 10 - 2 * X ^ 11) :
      PowerSeries ℤ) =
      C 1 * X ^ 1 - C 5 * X ^ 2 + C 31 * X ^ 3 + C 12 * X ^ 4 - C 80 * X ^ 5 - C 116 * X ^ 6 + C 327 * X ^ 7 - C 120 * X ^ 8 - C 147 * X ^ 9 + C 120 * X ^ 10 - C 20 * X ^ 11 - C 2 * X ^ 12 := by
    simp only [map_one, map_ofNat]
    ring
  rw [e, hN]
  ext m
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_mul_C]
  rcases Nat.lt_or_ge m 13 with hm | hm
  · interval_cases m <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 13 := ⟨m - 13, by omega⟩
    have r := recur (j + 13) (by omega)
    simp only [show 1 ≤ j + 13 by omega,
      show 2 ≤ j + 13 by omega,
      show 3 ≤ j + 13 by omega,
      show 4 ≤ j + 13 by omega,
      show 5 ≤ j + 13 by omega,
      show 6 ≤ j + 13 by omega,
      show 7 ≤ j + 13 by omega,
      show 8 ≤ j + 13 by omega,
      show 9 ≤ j + 13 by omega,
      show 10 ≤ j + 13 by omega,
      show 11 ≤ j + 13 by omega,
      show 12 ≤ j + 13 by omega,
      if_true,
      show j + 13 - 1 = j + 12 by omega,
      show j + 13 - 2 = j + 11 by omega,
      show j + 13 - 3 = j + 10 by omega,
      show j + 13 - 4 = j + 9 by omega,
      show j + 13 - 5 = j + 8 by omega,
      show j + 13 - 6 = j + 7 by omega,
      show j + 13 - 7 = j + 6 by omega,
      show j + 13 - 8 = j + 5 by omega,
      show j + 13 - 9 = j + 4 by omega,
      show j + 13 - 10 = j + 3 by omega,
      show j + 13 - 11 = j + 2 by omega,
      show j + 13 - 12 = j + 1 by omega] at r ⊢
    simp
    linear_combination r

theorem sol : type_of% @OMA.S_oeis_a183911.main := ⟨gf, recur⟩

end OMA.P183911

theorem OMA.solution : type_of% @OMA.S_oeis_a183911.main := OMA.P183911.sol
