import OMAStatements.S_oeis_a183910
import Mathlib

/-!
# A183910: nondecreasing arrangements of n+2 numbers in 0..7, each the sum mod 8 of two others

Write N = n + 2. A nondecreasing arrangement s of N numbers in 0..7 is fixed by the numbers
c0, c1, c2, c3, c4, c5, c6 of its entries 0, ..., 6 (the remaining N - (c0 + c1 + c2 + c3 + c4 + c5 + c6) entries are 7): s is the step
arrangement of these counts. Each number is the sum mod 8 of two others exactly when the
counts satisfy the condition `mc` below (for each present value v, one of the pairs u + w = v
mod 8 is available among the other entries). So a(n) is the number F(N) of count vectors of
sum N satisfying `mc`.

`mc` only looks at min(c0, 3) and min(cv, 2) for v ≥ 1. For a condition R that does not
change when a coordinate at or above its threshold K grows by one, moving that coordinate by
one gives F_R(N+1) - F_R(N) = F_{R, c ≤ K}(N+1) - F_{R, c < K}(N). Doing this for the 8
coordinates in turn, the difference of order 8 of F at N is a signed sum of counts of vectors
bounded in every coordinate, which all vanish once N ≥ 10. This is the recurrence for
n ≥ 16; a(0), ..., a(15) are computed by the kernel from the count vectors, which settles
the remaining n > 11 and the g.f.
-/

namespace OMA.P183910

open OMA.S_oeis_a183910 PowerSeries

/-- The value at position p of the step arrangement with the given counts. -/
def sv (c0 c1 c2 c3 c4 c5 c6 p : ℕ) : ℕ :=
  if p < c0 then 0 else if p < c0 + c1 then 1 else if p < c0 + c1 + c2 then 2 else if p < c0 + c1 + c2 + c3 then 3 else if p < c0 + c1 + c2 + c3 + c4 then 4 else if p < c0 + c1 + c2 + c3 + c4 + c5 then 5 else if p < c0 + c1 + c2 + c3 + c4 + c5 + c6 then 6 else 7

lemma sv_spec (c0 c1 c2 c3 c4 c5 c6 p : ℕ) :
    (p < c0 ∧ sv c0 c1 c2 c3 c4 c5 c6 p = 0) ∨
    (c0 ≤ p ∧ p < c0 + c1 ∧ sv c0 c1 c2 c3 c4 c5 c6 p = 1) ∨
    (c0 + c1 ≤ p ∧ p < c0 + c1 + c2 ∧ sv c0 c1 c2 c3 c4 c5 c6 p = 2) ∨
    (c0 + c1 + c2 ≤ p ∧ p < c0 + c1 + c2 + c3 ∧ sv c0 c1 c2 c3 c4 c5 c6 p = 3) ∨
    (c0 + c1 + c2 + c3 ≤ p ∧ p < c0 + c1 + c2 + c3 + c4 ∧ sv c0 c1 c2 c3 c4 c5 c6 p = 4) ∨
    (c0 + c1 + c2 + c3 + c4 ≤ p ∧ p < c0 + c1 + c2 + c3 + c4 + c5 ∧ sv c0 c1 c2 c3 c4 c5 c6 p = 5) ∨
    (c0 + c1 + c2 + c3 + c4 + c5 ≤ p ∧ p < c0 + c1 + c2 + c3 + c4 + c5 + c6 ∧ sv c0 c1 c2 c3 c4 c5 c6 p = 6) ∨
    (c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ p ∧ sv c0 c1 c2 c3 c4 c5 c6 p = 7) := by
  unfold sv
  split_ifs <;> omega

lemma sv0 (c0 c1 c2 c3 c4 c5 c6 p : ℕ) (h : p < c0) :
    sv c0 c1 c2 c3 c4 c5 c6 p = 0 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 p
  omega

lemma sv1 (c0 c1 c2 c3 c4 c5 c6 p : ℕ) (h1 : c0 ≤ p) (h2 : p < c0 + c1) :
    sv c0 c1 c2 c3 c4 c5 c6 p = 1 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 p
  omega

lemma sv2 (c0 c1 c2 c3 c4 c5 c6 p : ℕ) (h1 : c0 + c1 ≤ p) (h2 : p < c0 + c1 + c2) :
    sv c0 c1 c2 c3 c4 c5 c6 p = 2 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 p
  omega

lemma sv3 (c0 c1 c2 c3 c4 c5 c6 p : ℕ) (h1 : c0 + c1 + c2 ≤ p) (h2 : p < c0 + c1 + c2 + c3) :
    sv c0 c1 c2 c3 c4 c5 c6 p = 3 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 p
  omega

lemma sv4 (c0 c1 c2 c3 c4 c5 c6 p : ℕ) (h1 : c0 + c1 + c2 + c3 ≤ p) (h2 : p < c0 + c1 + c2 + c3 + c4) :
    sv c0 c1 c2 c3 c4 c5 c6 p = 4 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 p
  omega

lemma sv5 (c0 c1 c2 c3 c4 c5 c6 p : ℕ) (h1 : c0 + c1 + c2 + c3 + c4 ≤ p) (h2 : p < c0 + c1 + c2 + c3 + c4 + c5) :
    sv c0 c1 c2 c3 c4 c5 c6 p = 5 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 p
  omega

lemma sv6 (c0 c1 c2 c3 c4 c5 c6 p : ℕ) (h1 : c0 + c1 + c2 + c3 + c4 + c5 ≤ p) (h2 : p < c0 + c1 + c2 + c3 + c4 + c5 + c6) :
    sv c0 c1 c2 c3 c4 c5 c6 p = 6 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 p
  omega

lemma sv7 (c0 c1 c2 c3 c4 c5 c6 p : ℕ) (h1 : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ p) :
    sv c0 c1 c2 c3 c4 c5 c6 p = 7 := by
  have := sv_spec c0 c1 c2 c3 c4 c5 c6 p
  omega

/-- The step arrangement with the given counts. -/
def st (N c0 c1 c2 c3 c4 c5 c6 : ℕ) : Fin N → Fin 8 := fun i =>
  ⟨sv c0 c1 c2 c3 c4 c5 c6 i.val, by
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 i.val
    omega⟩

lemma st_val (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (i : Fin N) :
    (st N c0 c1 c2 c3 c4 c5 c6 i).val = sv c0 c1 c2 c3 c4 c5 c6 i.val := rfl

/-- A present 0 is the sum mod 8 of two other entries. -/
def k0 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Prop :=
  0 < c0 → (3 ≤ c0 ∨ (0 < c1 ∧ 0 < c7) ∨ (0 < c2 ∧ 0 < c6) ∨ (0 < c3 ∧ 0 < c5) ∨ 2 ≤ c4)

instance k0Dec (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Decidable (k0 c0 c1 c2 c3 c4 c5 c6 c7) := by
  unfold k0
  infer_instance

/-- A present 1 is the sum mod 8 of two other entries. -/
def k1 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Prop :=
  0 < c1 → ((2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < c7) ∨ (0 < c3 ∧ 0 < c6) ∨ (0 < c4 ∧ 0 < c5))

instance k1Dec (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Decidable (k1 c0 c1 c2 c3 c4 c5 c6 c7) := by
  unfold k1
  infer_instance

/-- A present 2 is the sum mod 8 of two other entries. -/
def k2 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Prop :=
  0 < c2 → ((2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < c7) ∨ (0 < c4 ∧ 0 < c6) ∨ 2 ≤ c5)

instance k2Dec (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Decidable (k2 c0 c1 c2 c3 c4 c5 c6 c7) := by
  unfold k2
  infer_instance

/-- A present 3 is the sum mod 8 of two other entries. -/
def k3 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Prop :=
  0 < c3 → ((2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ (0 < c4 ∧ 0 < c7) ∨ (0 < c5 ∧ 0 < c6))

instance k3Dec (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Decidable (k3 c0 c1 c2 c3 c4 c5 c6 c7) := by
  unfold k3
  infer_instance

/-- A present 4 is the sum mod 8 of two other entries. -/
def k4 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Prop :=
  0 < c4 → ((2 ≤ c4 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2 ∨ (0 < c5 ∧ 0 < c7) ∨ 2 ≤ c6)

instance k4Dec (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Decidable (k4 c0 c1 c2 c3 c4 c5 c6 c7) := by
  unfold k4
  infer_instance

/-- A present 5 is the sum mod 8 of two other entries. -/
def k5 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Prop :=
  0 < c5 → ((2 ≤ c5 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c4) ∨ (0 < c2 ∧ 0 < c3) ∨ (0 < c6 ∧ 0 < c7))

instance k5Dec (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Decidable (k5 c0 c1 c2 c3 c4 c5 c6 c7) := by
  unfold k5
  infer_instance

/-- A present 6 is the sum mod 8 of two other entries. -/
def k6 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Prop :=
  0 < c6 → ((2 ≤ c6 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c5) ∨ (0 < c2 ∧ 0 < c4) ∨ 2 ≤ c3 ∨ 2 ≤ c7)

instance k6Dec (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Decidable (k6 c0 c1 c2 c3 c4 c5 c6 c7) := by
  unfold k6
  infer_instance

/-- A present 7 is the sum mod 8 of two other entries. -/
def k7 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Prop :=
  0 < c7 → ((2 ≤ c7 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c6) ∨ (0 < c2 ∧ 0 < c5) ∨ (0 < c3 ∧ 0 < c4))

instance k7Dec (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Decidable (k7 c0 c1 c2 c3 c4 c5 c6 c7) := by
  unfold k7
  infer_instance

/-- The condition on the counts of 0, ..., 7. -/
def mc (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Prop :=
  k0 c0 c1 c2 c3 c4 c5 c6 c7 ∧ k1 c0 c1 c2 c3 c4 c5 c6 c7 ∧ k2 c0 c1 c2 c3 c4 c5 c6 c7 ∧ k3 c0 c1 c2 c3 c4 c5 c6 c7 ∧ k4 c0 c1 c2 c3 c4 c5 c6 c7 ∧ k5 c0 c1 c2 c3 c4 c5 c6 c7 ∧ k6 c0 c1 c2 c3 c4 c5 c6 c7 ∧ k7 c0 c1 c2 c3 c4 c5 c6 c7

instance mcDec (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Decidable (mc c0 c1 c2 c3 c4 c5 c6 c7) := by
  unfold mc
  infer_instance

/-- `k0` as a Boolean, for the kernel. -/
def kb0 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Bool :=
  Nat.ble c0 0 || (Nat.ble 3 c0 || (Nat.ble 1 c1 && Nat.ble 1 c7) || (Nat.ble 1 c2 && Nat.ble 1 c6) || (Nat.ble 1 c3 && Nat.ble 1 c5) || Nat.ble 2 c4)

lemma kb0_iff (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : kb0 c0 c1 c2 c3 c4 c5 c6 c7 = true ↔ k0 c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold kb0 k0
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k1` as a Boolean, for the kernel. -/
def kb1 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Bool :=
  Nat.ble c1 0 || ((Nat.ble 2 c1 && Nat.ble 1 c0) || (Nat.ble 1 c2 && Nat.ble 1 c7) || (Nat.ble 1 c3 && Nat.ble 1 c6) || (Nat.ble 1 c4 && Nat.ble 1 c5))

lemma kb1_iff (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : kb1 c0 c1 c2 c3 c4 c5 c6 c7 = true ↔ k1 c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold kb1 k1
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k2` as a Boolean, for the kernel. -/
def kb2 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Bool :=
  Nat.ble c2 0 || ((Nat.ble 2 c2 && Nat.ble 1 c0) || Nat.ble 2 c1 || (Nat.ble 1 c3 && Nat.ble 1 c7) || (Nat.ble 1 c4 && Nat.ble 1 c6) || Nat.ble 2 c5)

lemma kb2_iff (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : kb2 c0 c1 c2 c3 c4 c5 c6 c7 = true ↔ k2 c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold kb2 k2
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k3` as a Boolean, for the kernel. -/
def kb3 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Bool :=
  Nat.ble c3 0 || ((Nat.ble 2 c3 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c2) || (Nat.ble 1 c4 && Nat.ble 1 c7) || (Nat.ble 1 c5 && Nat.ble 1 c6))

lemma kb3_iff (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : kb3 c0 c1 c2 c3 c4 c5 c6 c7 = true ↔ k3 c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold kb3 k3
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k4` as a Boolean, for the kernel. -/
def kb4 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Bool :=
  Nat.ble c4 0 || ((Nat.ble 2 c4 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c3) || Nat.ble 2 c2 || (Nat.ble 1 c5 && Nat.ble 1 c7) || Nat.ble 2 c6)

lemma kb4_iff (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : kb4 c0 c1 c2 c3 c4 c5 c6 c7 = true ↔ k4 c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold kb4 k4
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k5` as a Boolean, for the kernel. -/
def kb5 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Bool :=
  Nat.ble c5 0 || ((Nat.ble 2 c5 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c4) || (Nat.ble 1 c2 && Nat.ble 1 c3) || (Nat.ble 1 c6 && Nat.ble 1 c7))

lemma kb5_iff (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : kb5 c0 c1 c2 c3 c4 c5 c6 c7 = true ↔ k5 c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold kb5 k5
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k6` as a Boolean, for the kernel. -/
def kb6 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Bool :=
  Nat.ble c6 0 || ((Nat.ble 2 c6 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c5) || (Nat.ble 1 c2 && Nat.ble 1 c4) || Nat.ble 2 c3 || Nat.ble 2 c7)

lemma kb6_iff (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : kb6 c0 c1 c2 c3 c4 c5 c6 c7 = true ↔ k6 c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold kb6 k6
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k7` as a Boolean, for the kernel. -/
def kb7 (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Bool :=
  Nat.ble c7 0 || ((Nat.ble 2 c7 && Nat.ble 1 c0) || (Nat.ble 1 c1 && Nat.ble 1 c6) || (Nat.ble 1 c2 && Nat.ble 1 c5) || (Nat.ble 1 c3 && Nat.ble 1 c4))

lemma kb7_iff (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : kb7 c0 c1 c2 c3 c4 c5 c6 c7 = true ↔ k7 c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold kb7 k7
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `mc` as a Boolean, for the kernel. -/
def mcb (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : Bool :=
  kb0 c0 c1 c2 c3 c4 c5 c6 c7 && (kb1 c0 c1 c2 c3 c4 c5 c6 c7 && (kb2 c0 c1 c2 c3 c4 c5 c6 c7 && (kb3 c0 c1 c2 c3 c4 c5 c6 c7 && (kb4 c0 c1 c2 c3 c4 c5 c6 c7 && (kb5 c0 c1 c2 c3 c4 c5 c6 c7 && (kb6 c0 c1 c2 c3 c4 c5 c6 c7 && (kb7 c0 c1 c2 c3 c4 c5 c6 c7)))))))

lemma mcb_iff (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) : mcb c0 c1 c2 c3 c4 c5 c6 c7 = true ↔ mc c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold mcb mc
  simp only [Bool.and_eq_true, kb0_iff, kb1_iff, kb2_iff, kb3_iff, kb4_iff, kb5_iff, kb6_iff, kb7_iff]

lemma mcb_ite (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) :
    (bif mcb c0 c1 c2 c3 c4 c5 c6 c7 then 1 else 0 : ℕ) = if mc c0 c1 c2 c3 c4 c5 c6 c7 then 1 else 0 := by
  by_cases h : mc c0 c1 c2 c3 c4 c5 c6 c7
  · simp only [if_pos h, (mcb_iff c0 c1 c2 c3 c4 c5 c6 c7).2 h, cond_true]
  · have hb : mcb c0 c1 c2 c3 c4 c5 c6 c7 = false := by
      cases hm : mcb c0 c1 c2 c3 c4 c5 c6 c7
      · rfl
      · exact absurd ((mcb_iff c0 c1 c2 c3 c4 c5 c6 c7).1 hm) h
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
def cnt {N : ℕ} (s : Fin N → Fin 8) (v : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => (s j).val < v)).card

lemma mono_iff {N : ℕ} (s : Fin N → Fin 8) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) (v : ℕ)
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

lemma cnt_mono {N : ℕ} (s : Fin N → Fin 8) (v w : ℕ) (h : v ≤ w) : cnt s v ≤ cnt s w := by
  unfold cnt
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

lemma cnt_le {N : ℕ} (s : Fin N → Fin 8) (v : ℕ) : cnt s v ≤ N := by
  unfold cnt
  have h := Finset.card_filter_le Finset.univ (fun j : Fin N => (s j).val < v)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- A nondecreasing arrangement is the step arrangement of its counts. -/
lemma st_eq {N : ℕ} (s : Fin N → Fin 8) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) :
    st N (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) (cnt s 7 - cnt s 6) = s := by
  funext i
  have h1 := mono_iff s hs 1 i
  have h2 := mono_iff s hs 2 i
  have h3 := mono_iff s hs 3 i
  have h4 := mono_iff s hs 4 i
  have h5 := mono_iff s hs 5 i
  have h6 := mono_iff s hs 6 i
  have h7 := mono_iff s hs 7 i
  have m1 := cnt_mono s 1 2 (by norm_num)
  have m2 := cnt_mono s 2 3 (by norm_num)
  have m3 := cnt_mono s 3 4 (by norm_num)
  have m4 := cnt_mono s 4 5 (by norm_num)
  have m5 := cnt_mono s 5 6 (by norm_num)
  have m6 := cnt_mono s 6 7 (by norm_num)
  have hlt := (s i).is_lt
  apply Fin.ext
  rw [st_val]
  have := sv_spec (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) (cnt s 7 - cnt s 6) i.val
  omega

lemma st_mono (N c0 c1 c2 c3 c4 c5 c6 : ℕ) :
    ∀ i j : Fin N, i ≤ j → st N c0 c1 c2 c3 c4 c5 c6 i ≤ st N c0 c1 c2 c3 c4 c5 c6 j := by
  intro i j hij
  rw [Fin.le_iff_val_le_val] at hij ⊢
  rw [st_val, st_val]
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 i.val with si | si | si | si | si | si | si | si <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 j.val with sj | sj | sj | sj | sj | sj | sj | sj <;>
  omega

lemma cnt_st_aux (N c0 c1 c2 c3 c4 c5 c6 v t : ℕ) (ht : t ≤ N)
    (h : ∀ j : Fin N, (st N c0 c1 c2 c3 c4 c5 c6 j).val < v ↔ j.val < t) :
    cnt (st N c0 c1 c2 c3 c4 c5 c6) v = t := by
  unfold cnt
  rw [Finset.filter_congr (fun j _ => h j)]
  exact card_lt N t ht

lemma card_st (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N) :
    cnt (st N c0 c1 c2 c3 c4 c5 c6) 1 = c0 ∧
    cnt (st N c0 c1 c2 c3 c4 c5 c6) 2 = c0 + c1 ∧
    cnt (st N c0 c1 c2 c3 c4 c5 c6) 3 = c0 + c1 + c2 ∧
    cnt (st N c0 c1 c2 c3 c4 c5 c6) 4 = c0 + c1 + c2 + c3 ∧
    cnt (st N c0 c1 c2 c3 c4 c5 c6) 5 = c0 + c1 + c2 + c3 + c4 ∧
    cnt (st N c0 c1 c2 c3 c4 c5 c6) 6 = c0 + c1 + c2 + c3 + c4 + c5 ∧
    cnt (st N c0 c1 c2 c3 c4 c5 c6) 7 = c0 + c1 + c2 + c3 + c4 + c5 + c6 := by
  refine ⟨cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 1 (c0) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 2 (c0 + c1) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 3 (c0 + c1 + c2) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 4 (c0 + c1 + c2 + c3) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 5 (c0 + c1 + c2 + c3 + c4) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 6 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) ?_,
    cnt_st_aux N c0 c1 c2 c3 c4 c5 c6 7 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) ?_⟩
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec c0 c1 c2 c3 c4 c5 c6 j.val
    omega

/-- Position i of the step arrangement is the sum mod 8 of two others. -/
abbrev Wit (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (i : Fin N) : Prop :=
  ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
    ((st N c0 c1 c2 c3 c4 c5 c6 i) : ℕ) =
      (((st N c0 c1 c2 c3 c4 c5 c6 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 k) : ℕ)) % 8

lemma P_at (N c0 c1 c2 c3 c4 c5 c6 : ℕ)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 k) : ℕ)) % 8)
    (p : ℕ) (hp : p < N) :
    ∃ x y : ℕ, x < N ∧ y < N ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y ∧
      sv c0 c1 c2 c3 c4 c5 c6 p = (sv c0 c1 c2 c3 c4 c5 c6 x + sv c0 c1 c2 c3 c4 c5 c6 y) % 8 := by
  obtain ⟨j, k, hj, hk, hjk, he⟩ := h ⟨p, hp⟩
  exact ⟨j.val, k.val, j.is_lt, k.is_lt, fun e => hj (Fin.ext e), fun e => hk (Fin.ext e),
    fun e => hjk (Fin.ext e), he⟩

set_option maxHeartbeats 1000000 in
lemma pm0 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 k) : ℕ)) % 8)
    (hp : 0 < c0) :
    3 ≤ c0 ∨ (0 < c1 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) ∨ (0 < c2 ∧ 0 < c6) ∨ (0 < c3 ∧ 0 < c5) ∨ 2 ≤ c4 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 h (0) (by omega)
  have e1 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm1 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 k) : ℕ)) % 8)
    (hp : 0 < c1) :
    (2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) ∨ (0 < c3 ∧ 0 < c6) ∨ (0 < c4 ∧ 0 < c5) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 h (c0) (by omega)
  have e1 := sv1 c0 c1 c2 c3 c4 c5 c6 (c0) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm2 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 k) : ℕ)) % 8)
    (hp : 0 < c2) :
    (2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) ∨ (0 < c4 ∧ 0 < c6) ∨ 2 ≤ c5 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 h (c0 + c1) (by omega)
  have e1 := sv2 c0 c1 c2 c3 c4 c5 c6 (c0 + c1) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm3 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 k) : ℕ)) % 8)
    (hp : 0 < c3) :
    (2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ (0 < c4 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) ∨ (0 < c5 ∧ 0 < c6) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 h (c0 + c1 + c2) (by omega)
  have e1 := sv3 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm4 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 k) : ℕ)) % 8)
    (hp : 0 < c4) :
    (2 ≤ c4 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2 ∨ (0 < c5 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) ∨ 2 ≤ c6 := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 h (c0 + c1 + c2 + c3) (by omega)
  have e1 := sv4 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm5 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 k) : ℕ)) % 8)
    (hp : 0 < c5) :
    (2 ≤ c5 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c4) ∨ (0 < c2 ∧ 0 < c3) ∨ (0 < c6 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 h (c0 + c1 + c2 + c3 + c4) (by omega)
  have e1 := sv5 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm6 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 k) : ℕ)) % 8)
    (hp : 0 < c6) :
    (2 ≤ c6 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c5) ∨ (0 < c2 ∧ 0 < c4) ∨ 2 ≤ c3 ∨ 2 ≤ N - (c0 + c1 + c2 + c3 + c4 + c5 + c6) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 h (c0 + c1 + c2 + c3 + c4 + c5) (by omega)
  have e1 := sv6 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm7 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 k) : ℕ)) % 8)
    (hp : 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) :
    (2 ≤ N - (c0 + c1 + c2 + c3 + c4 + c5 + c6) ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c6) ∨ (0 < c2 ∧ 0 < c5) ∨ (0 < c3 ∧ 0 < c4) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N c0 c1 c2 c3 c4 c5 c6 h (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega)
  have e1 := sv7 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega)
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec c0 c1 c2 c3 c4 c5 c6 y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

lemma P_imp_mc (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N)
    (h : ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ((st N c0 c1 c2 c3 c4 c5 c6 i) : ℕ) =
        (((st N c0 c1 c2 c3 c4 c5 c6 j) : ℕ) + ((st N c0 c1 c2 c3 c4 c5 c6 k) : ℕ)) % 8) :
    mc c0 c1 c2 c3 c4 c5 c6 (N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) := by
  unfold mc k0 k1 k2 k3 k4 k5 k6 k7
  exact ⟨fun hp => pm0 N c0 c1 c2 c3 c4 c5 c6 hle h hp,
    fun hp => pm1 N c0 c1 c2 c3 c4 c5 c6 hle h hp,
    fun hp => pm2 N c0 c1 c2 c3 c4 c5 c6 hle h hp,
    fun hp => pm3 N c0 c1 c2 c3 c4 c5 c6 hle h hp,
    fun hp => pm4 N c0 c1 c2 c3 c4 c5 c6 hle h hp,
    fun hp => pm5 N c0 c1 c2 c3 c4 c5 c6 hle h hp,
    fun hp => pm6 N c0 c1 c2 c3 c4 c5 c6 hle h hp,
    fun hp => pm7 N c0 c1 c2 c3 c4 c5 c6 hle h hp⟩

lemma wit (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (i : Fin N) (p q : ℕ) (hp : p < N) (hq : q < N)
    (hpi : p ≠ i.val) (hqi : q ≠ i.val) (hpq : p ≠ q)
    (hv : sv c0 c1 c2 c3 c4 c5 c6 i.val = (sv c0 c1 c2 c3 c4 c5 c6 p + sv c0 c1 c2 c3 c4 c5 c6 q) % 8) :
    Wit N c0 c1 c2 c3 c4 c5 c6 i :=
  ⟨⟨p, hp⟩, ⟨q, hq⟩, fun e => hpi (congrArg Fin.val e), fun e => hqi (congrArg Fin.val e),
    fun e => hpq (congrArg Fin.val e), hv⟩

lemma blk0 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N) (i : Fin N)
    (b1 : i.val < c0)
    (hk : 3 ≤ c0 ∨ (0 < c1 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) ∨ (0 < c2 ∧ 0 < c6) ∨ (0 < c3 ∧ 0 < c5) ∨ 2 ≤ c4) :
    Wit N c0 c1 c2 c3 c4 c5 c6 i := by
  have hi := i.is_lt
  have e1 := sv0 c0 c1 c2 c3 c4 c5 c6 (i.val) (by omega)
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val) with h0 | h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (1) (2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (1) (by omega)
          have e3 := sv0 c0 c1 c2 c3 c4 c5 c6 (2) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv0 c0 c1 c2 c3 c4 c5 c6 (2) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv0 c0 c1 c2 c3 c4 c5 c6 (1) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 (c0) (by omega) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 c6 (c0 + c1) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + 1) (by omega) (by omega)
        omega)

lemma blk1 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N) (i : Fin N)
    (b0 : c0 ≤ i.val) (b1 : i.val < c0 + c1)
    (hk : (2 ≤ c1 ∧ 0 < c0) ∨ (0 < c2 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) ∨ (0 < c3 ∧ 0 < c6) ∨ (0 < c4 ∧ 0 < c5)) :
    Wit N c0 c1 c2 c3 c4 c5 c6 i := by
  have hi := i.is_lt
  have e1 := sv1 c0 c1 c2 c3 c4 c5 c6 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = c0 ∨ c0 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv1 c0 c1 c2 c3 c4 c5 c6 (c0 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv1 c0 c1 c2 c3 c4 c5 c6 (c0) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 c6 (c0 + c1) (by omega) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        omega)

lemma blk2 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N) (i : Fin N)
    (b0 : c0 + c1 ≤ i.val) (b1 : i.val < c0 + c1 + c2)
    (hk : (2 ≤ c2 ∧ 0 < c0) ∨ 2 ≤ c1 ∨ (0 < c3 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) ∨ (0 < c4 ∧ 0 < c6) ∨ 2 ≤ c5) :
    Wit N c0 c1 c2 c3 c4 c5 c6 i := by
  have hi := i.is_lt
  have e1 := sv2 c0 c1 c2 c3 c4 c5 c6 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = c0 + c1 ∨ c0 + c1 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0 + c1 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv2 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0 + c1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv2 c0 c1 c2 c3 c4 c5 c6 (c0 + c1) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0) (c0 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 (c0) (by omega) (by omega)
        have e3 := sv1 c0 c1 c2 c3 c4 c5 c6 (c0 + 1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv5 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega)
        omega)

lemma blk3 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3)
    (hk : (2 ≤ c3 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c2) ∨ (0 < c4 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) ∨ (0 < c5 ∧ 0 < c6)) :
    Wit N c0 c1 c2 c3 c4 c5 c6 i := by
  have hi := i.is_lt
  have e1 := sv3 c0 c1 c2 c3 c4 c5 c6 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 ∨ c0 + c1 + c2 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0 + c1 + c2 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv3 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv3 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0) (c0 + c1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 (c0) (by omega) (by omega)
        have e3 := sv2 c0 c1 c2 c3 c4 c5 c6 (c0 + c1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv4 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3) (by omega) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv5 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        omega)

lemma blk4 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3 + c4)
    (hk : (2 ≤ c4 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c3) ∨ 2 ≤ c2 ∨ (0 < c5 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) ∨ 2 ≤ c6) :
    Wit N c0 c1 c2 c3 c4 c5 c6 i := by
  have hi := i.is_lt
  have e1 := sv4 c0 c1 c2 c3 c4 c5 c6 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 ∨ c0 + c1 + c2 + c3 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0 + c1 + c2 + c3 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv4 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv4 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 (c0) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1) (c0 + c1 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 c6 (c0 + c1) (by omega) (by omega)
        have e3 := sv2 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + 1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv5 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2 + c3 + c4 + c5) (c0 + c1 + c2 + c3 + c4 + c5 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv6 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5 + 1) (by omega) (by omega)
        omega)

lemma blk5 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 + c4 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3 + c4 + c5)
    (hk : (2 ≤ c5 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c4) ∨ (0 < c2 ∧ 0 < c3) ∨ (0 < c6 ∧ 0 < N - (c0 + c1 + c2 + c3 + c4 + c5 + c6))) :
    Wit N c0 c1 c2 c3 c4 c5 c6 i := by
  have hi := i.is_lt
  have e1 := sv5 c0 c1 c2 c3 c4 c5 c6 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 + c4 ∨ c0 + c1 + c2 + c3 + c4 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 (c0) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1) (c0 + c1 + c2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 c6 (c0 + c1) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2 + c3 + c4 + c5) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv6 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega)
        omega)

lemma blk6 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 + c4 + c5 ≤ i.val) (b1 : i.val < c0 + c1 + c2 + c3 + c4 + c5 + c6)
    (hk : (2 ≤ c6 ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c5) ∨ (0 < c2 ∧ 0 < c4) ∨ 2 ≤ c3 ∨ 2 ≤ N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) :
    Wit N c0 c1 c2 c3 c4 c5 c6 i := by
  have hi := i.is_lt
  have e1 := sv6 c0 c1 c2 c3 c4 c5 c6 (i.val) (by omega) (by omega)
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 + c4 + c5 ∨ c0 + c1 + c2 + c3 + c4 + c5 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0 + c1 + c2 + c3 + c4 + c5 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5 + 1) (by omega) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 (c0) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 c6 (c0 + c1) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2) (c0 + c1 + c2 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv3 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + 1) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2 + c3 + c4 + c5 + c6) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv7 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega)
        have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + 1) (by omega)
        omega)

lemma blk7 (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N) (i : Fin N)
    (b0 : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ i.val)
    (hk : (2 ≤ N - (c0 + c1 + c2 + c3 + c4 + c5 + c6) ∧ 0 < c0) ∨ (0 < c1 ∧ 0 < c6) ∨ (0 < c2 ∧ 0 < c5) ∨ (0 < c3 ∧ 0 < c4)) :
    Wit N c0 c1 c2 c3 c4 c5 c6 i := by
  have hi := i.is_lt
  have e1 := sv7 c0 c1 c2 c3 c4 c5 c6 (i.val) (by omega)
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = c0 + c1 + c2 + c3 + c4 + c5 + c6 ∨ c0 + c1 + c2 + c3 + c4 + c5 + c6 < i.val) with h0 | h0
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5 + c6 + 1) (by omega)
          omega)
    · exact wit N c0 c1 c2 c3 c4 c5 c6 i (0) (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          have e2 := sv0 c0 c1 c2 c3 c4 c5 c6 (0) (by omega)
          have e3 := sv7 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5 + c6) (by omega)
          omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0) (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv1 c0 c1 c2 c3 c4 c5 c6 (c0) (by omega) (by omega)
        have e3 := sv6 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4 + c5) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1) (c0 + c1 + c2 + c3 + c4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv2 c0 c1 c2 c3 c4 c5 c6 (c0 + c1) (by omega) (by omega)
        have e3 := sv5 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3 + c4) (by omega) (by omega)
        omega)
  · exact wit N c0 c1 c2 c3 c4 c5 c6 i (c0 + c1 + c2) (c0 + c1 + c2 + c3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by
        have e2 := sv3 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2) (by omega) (by omega)
        have e3 := sv4 c0 c1 c2 c3 c4 c5 c6 (c0 + c1 + c2 + c3) (by omega) (by omega)
        omega)

lemma mc_imp_P (N c0 c1 c2 c3 c4 c5 c6 : ℕ) (hle : c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N)
    (hc : mc c0 c1 c2 c3 c4 c5 c6 (N - (c0 + c1 + c2 + c3 + c4 + c5 + c6))) : ∀ i : Fin N, Wit N c0 c1 c2 c3 c4 c5 c6 i := by
  intro i
  have hi := i.is_lt
  unfold mc k0 k1 k2 k3 k4 k5 k6 k7 at hc
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := hc
  by_cases h1 : i.val < c0
  · exact blk0 N c0 c1 c2 c3 c4 c5 c6 hle i h1 (q0 (by omega))
  · by_cases h2 : i.val < c0 + c1
    · exact blk1 N c0 c1 c2 c3 c4 c5 c6 hle i (by omega) h2 (q1 (by omega))
    · by_cases h3 : i.val < c0 + c1 + c2
      · exact blk2 N c0 c1 c2 c3 c4 c5 c6 hle i (by omega) h3 (q2 (by omega))
      · by_cases h4 : i.val < c0 + c1 + c2 + c3
        · exact blk3 N c0 c1 c2 c3 c4 c5 c6 hle i (by omega) h4 (q3 (by omega))
        · by_cases h5 : i.val < c0 + c1 + c2 + c3 + c4
          · exact blk4 N c0 c1 c2 c3 c4 c5 c6 hle i (by omega) h5 (q4 (by omega))
          · by_cases h6 : i.val < c0 + c1 + c2 + c3 + c4 + c5
            · exact blk5 N c0 c1 c2 c3 c4 c5 c6 hle i (by omega) h6 (q5 (by omega))
            · by_cases h7 : i.val < c0 + c1 + c2 + c3 + c4 + c5 + c6
              · exact blk6 N c0 c1 c2 c3 c4 c5 c6 hle i (by omega) h7 (q6 (by omega))
              · exact blk7 N c0 c1 c2 c3 c4 c5 c6 hle i (by omega) (q7 (by omega))

section counting

variable (R : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
  [∀ x0 x1 x2 x3 x4 x5 x6 x7, Decidable (R x0 x1 x2 x3 x4 x5 x6 x7)]

/-- The count vectors of sum N satisfying R (the last count is N minus the others). -/
def V (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1)).filter
    (fun c => c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2 ≤ N ∧
      R c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2)))

lemma mem_V (N c0 c1 c2 c3 c4 c5 c6 : ℕ) :
    (c0, c1, c2, c3, c4, c5, c6) ∈ V R N ↔
      c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N ∧ R c0 c1 c2 c3 c4 c5 c6 (N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) := by
  simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h1, h2⟩

lemma V_split (Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ x0 x1 x2 x3 x4 x5 x6 x7, Decidable (Q x0 x1 x2 x3 x4 x5 x6 x7)] (N : ℕ) :
    (V R N).card = (V (fun x0 x1 x2 x3 x4 x5 x6 x7 => R x0 x1 x2 x3 x4 x5 x6 x7 ∧ Q x0 x1 x2 x3 x4 x5 x6 x7) N).card +
      (V (fun x0 x1 x2 x3 x4 x5 x6 x7 => R x0 x1 x2 x3 x4 x5 x6 x7 ∧ ¬ Q x0 x1 x2 x3 x4 x5 x6 x7) N).card := by
  have h := Finset.card_filter_add_card_filter_not (s := V R N)
    (fun c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2)))
  have e1 : (V R N).filter (fun c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2))) =
      V (fun x0 x1 x2 x3 x4 x5 x6 x7 => R x0 x1 x2 x3 x4 x5 x6 x7 ∧ Q x0 x1 x2 x3 x4 x5 x6 x7) N := by
    ext ⟨c0, c1, c2, c3, c4, c5, c6⟩
    simp only [Finset.mem_filter, mem_V]
    tauto
  have e2 : (V R N).filter (fun c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      ¬ Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2))) =
      V (fun x0 x1 x2 x3 x4 x5 x6 x7 => R x0 x1 x2 x3 x4 x5 x6 x7 ∧ ¬ Q x0 x1 x2 x3 x4 x5 x6 x7) N := by
    ext ⟨c0, c1, c2, c3, c4, c5, c6⟩
    simp only [Finset.mem_filter, mem_V]
    tauto
  rw [e1, e2] at h
  omega

lemma shift0 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7, K ≤ c0 → (R (c0 + 1) c1 c2 c3 c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c0 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c0 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c0 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c0 ≤ K) (N + 1)).card :=
    V_split R (fun c0 _ _ _ _ _ _ _ => c0 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c0 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c0 < K) N).card :=
    V_split R (fun c0 _ _ _ _ _ _ _ => c0 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c0 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c0 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1 - 1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
      (fun c => (c.1 + 1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c0 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N - ((c0 - 1) + c1 + c2 + c3 + c4 + c5 + c6) := by omega
      rw [e] at hr
      have hr2 : R (c0 - 1 + 1) c1 c2 c3 c4 c5 c6 (N - ((c0 - 1) + c1 + c2 + c3 + c4 + c5 + c6)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N (c0 - 1) c1 c2 c3 c4 c5 c6).2
        ⟨by omega, (hR (c0 - 1) c1 c2 c3 c4 c5 c6 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N + 1 - ((c0 + 1) + c1 + c2 + c3 + c4 + c5 + c6) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) (c0 + 1) c1 c2 c3 c4 c5 c6).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0 - 1 + 1, c1, c2, c3, c4, c5, c6) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.sub_add_cancel (show 1 ≤ c0 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      show (c0 + 1 - 1, c1, c2, c3, c4, c5, c6) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.add_sub_cancel]
  omega

lemma shift1 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7, K ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c1 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c1 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c1 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c1 ≤ K) (N + 1)).card :=
    V_split R (fun _ c1 _ _ _ _ _ _ => c1 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c1 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c1 < K) N).card :=
    V_split R (fun _ c1 _ _ _ _ _ _ => c1 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c1 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c1 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1 - 1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1 + 1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c1 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N - (c0 + (c1 - 1) + c2 + c3 + c4 + c5 + c6) := by omega
      rw [e] at hr
      have hr2 : R c0 (c1 - 1 + 1) c2 c3 c4 c5 c6 (N - (c0 + (c1 - 1) + c2 + c3 + c4 + c5 + c6)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 (c1 - 1) c2 c3 c4 c5 c6).2
        ⟨by omega, (hR c0 (c1 - 1) c2 c3 c4 c5 c6 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N + 1 - (c0 + (c1 + 1) + c2 + c3 + c4 + c5 + c6) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 (c1 + 1) c2 c3 c4 c5 c6).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1 - 1 + 1, c2, c3, c4, c5, c6) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.sub_add_cancel (show 1 ≤ c1 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      show (c0, c1 + 1 - 1, c2, c3, c4, c5, c6) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.add_sub_cancel]
  omega

lemma shift2 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7, K ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c2 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c2 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c2 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c2 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ c2 _ _ _ _ _ => c2 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c2 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c2 < K) N).card :=
    V_split R (fun _ _ c2 _ _ _ _ _ => c2 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c2 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c2 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1 - 1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1 + 1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c2 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N - (c0 + c1 + (c2 - 1) + c3 + c4 + c5 + c6) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 (c2 - 1 + 1) c3 c4 c5 c6 (N - (c0 + c1 + (c2 - 1) + c3 + c4 + c5 + c6)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 (c2 - 1) c3 c4 c5 c6).2
        ⟨by omega, (hR c0 c1 (c2 - 1) c3 c4 c5 c6 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N + 1 - (c0 + c1 + (c2 + 1) + c3 + c4 + c5 + c6) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 (c2 + 1) c3 c4 c5 c6).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2 - 1 + 1, c3, c4, c5, c6) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.sub_add_cancel (show 1 ≤ c2 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      show (c0, c1, c2 + 1 - 1, c3, c4, c5, c6) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.add_sub_cancel]
  omega

lemma shift3 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7, K ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c3 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c3 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c3 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c3 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ c3 _ _ _ _ => c3 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c3 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c3 < K) N).card :=
    V_split R (fun _ _ _ c3 _ _ _ _ => c3 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c3 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c3 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1 - 1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1 + 1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c3 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N - (c0 + c1 + c2 + (c3 - 1) + c4 + c5 + c6) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 (c3 - 1 + 1) c4 c5 c6 (N - (c0 + c1 + c2 + (c3 - 1) + c4 + c5 + c6)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 (c3 - 1) c4 c5 c6).2
        ⟨by omega, (hR c0 c1 c2 (c3 - 1) c4 c5 c6 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N + 1 - (c0 + c1 + c2 + (c3 + 1) + c4 + c5 + c6) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 (c3 + 1) c4 c5 c6).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3 - 1 + 1, c4, c5, c6) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.sub_add_cancel (show 1 ≤ c3 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      show (c0, c1, c2, c3 + 1 - 1, c4, c5, c6) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.add_sub_cancel]
  omega

lemma shift4 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7, K ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c4 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c4 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c4 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c4 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ c4 _ _ _ => c4 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c4 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c4 < K) N).card :=
    V_split R (fun _ _ _ _ c4 _ _ _ => c4 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c4 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c4 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1 - 1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1 + 1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c4 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N - (c0 + c1 + c2 + c3 + (c4 - 1) + c5 + c6) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 c3 (c4 - 1 + 1) c5 c6 (N - (c0 + c1 + c2 + c3 + (c4 - 1) + c5 + c6)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 c3 (c4 - 1) c5 c6).2
        ⟨by omega, (hR c0 c1 c2 c3 (c4 - 1) c5 c6 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N + 1 - (c0 + c1 + c2 + c3 + (c4 + 1) + c5 + c6) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 c3 (c4 + 1) c5 c6).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3, c4 - 1 + 1, c5, c6) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.sub_add_cancel (show 1 ≤ c4 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      show (c0, c1, c2, c3, c4 + 1 - 1, c5, c6) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.add_sub_cancel]
  omega

lemma shift5 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7, K ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c5 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c5 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c5 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c5 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ _ c5 _ _ => c5 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c5 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c5 < K) N).card :=
    V_split R (fun _ _ _ _ _ c5 _ _ => c5 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c5 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c5 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1 - 1, c.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1 + 1, c.2.2.2.2.2.2))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c5 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N - (c0 + c1 + c2 + c3 + c4 + (c5 - 1) + c6) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 c3 c4 (c5 - 1 + 1) c6 (N - (c0 + c1 + c2 + c3 + c4 + (c5 - 1) + c6)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 c3 c4 (c5 - 1) c6).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 (c5 - 1) c6 _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N + 1 - (c0 + c1 + c2 + c3 + c4 + (c5 + 1) + c6) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 c3 c4 (c5 + 1) c6).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3, c4, c5 - 1 + 1, c6) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.sub_add_cancel (show 1 ≤ c5 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      show (c0, c1, c2, c3, c4, c5 + 1 - 1, c6) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.add_sub_cancel]
  omega

lemma shift6 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7, K ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c6 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c6 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c6 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c6 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ _ _ c6 _ => c6 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c6 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c6 < K) N).card :=
    V_split R (fun _ _ _ _ _ _ c6 _ => c6 < K) N
  have C : (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c6 ≤ K) (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c6 < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2 - 1))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2 + 1))
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ c6 := by omega
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N - (c0 + c1 + c2 + c3 + c4 + c5 + (c6 - 1)) := by omega
      rw [e] at hr
      have hr2 : R c0 c1 c2 c3 c4 c5 (c6 - 1 + 1) (N - (c0 + c1 + c2 + c3 + c4 + c5 + (c6 - 1))) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N c0 c1 c2 c3 c4 c5 (c6 - 1)).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 (c6 - 1) _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + (c6 + 1)) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) c0 c1 c2 c3 c4 c5 (c6 + 1)).2
        ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 _ (by omega)).2 hr, by omega⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (c0, c1, c2, c3, c4, c5, c6 - 1 + 1) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.sub_add_cancel (show 1 ≤ c6 by omega)]
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
      show (c0, c1, c2, c3, c4, c5, c6 + 1 - 1) = (c0, c1, c2, c3, c4, c5, c6)
      rw [Nat.add_sub_cancel]
  omega

lemma shift7 (K : ℕ)
    (hR : ∀ c0 c1 c2 c3 c4 c5 c6 c7, K ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7)) (N : ℕ) :
    (V R (N + 1)).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c7 < K) N).card =
      (V R N).card + (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c7 ≤ K) (N + 1)).card := by
  have A : (V R (N + 1)).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c7 ≤ K) (N + 1)).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c7 ≤ K) (N + 1)).card :=
    V_split R (fun _ _ _ _ _ _ _ c7 => c7 ≤ K) (N + 1)
  have B : (V R N).card =
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c7 < K) N).card +
      (V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c7 < K) N).card :=
    V_split R (fun _ _ _ _ _ _ _ c7 => c7 < K) N
  have C : V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c7 ≤ K) (N + 1) =
      V (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ ¬ c7 < K) N := by
    ext ⟨c0, c1, c2, c3, c4, c5, c6⟩
    rw [mem_V, mem_V]
    constructor
    · rintro ⟨hle, hr, hk⟩
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N - (c0 + c1 + c2 + c3 + c4 + c5 + c6) + 1 := by omega
      rw [e] at hr
      exact ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 _ (by omega)).1 hr, by omega⟩
    · rintro ⟨hle, hr, hk⟩
      have e : N + 1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6) = N - (c0 + c1 + c2 + c3 + c4 + c5 + c6) + 1 := by omega
      rw [e]
      exact ⟨by omega, (hR c0 c1 c2 c3 c4 c5 c6 _ (by omega)).2 hr, by omega⟩
  rw [C] at A
  omega

/-- No vector of large sum when every coordinate is bounded. -/
lemma bdd (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7, R c0 c1 c2 c3 c4 c5 c6 c7 →
      c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4 ∧ c5 ≤ b5 ∧ c6 ≤ b6 ∧ c7 ≤ b7)
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 < N) : (V R N).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
  rw [mem_V] at h
  have := hb _ _ _ _ _ _ _ _ h.2
  omega

lemma lev7 (b0 b1 b2 b3 b4 b5 b6 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7, R c0 c1 c2 c3 c4 c5 c6 c7 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4 ∧ c5 ≤ b5 ∧ c6 ≤ b6)
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + b5 + b6 + 2 ≤ N) :
    (V R (N + 1)).card =
      (V R N).card := by
  have s0 := shift7 R 2 h7 N
  have z1 := bdd (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c7 ≤ 2) b0 b1 b2 b3 b4 b5 b6 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (N + 1) (by omega)
  have z2 := bdd (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c7 < 2) b0 b1 b2 b3 b4 b5 b6 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    N (by omega)
  omega

lemma lev6 (b0 b1 b2 b3 b4 b5 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7, R c0 c1 c2 c3 c4 c5 c6 c7 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4 ∧ c5 ≤ b5)
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + b5 + 3 ≤ N) :
    (V R (N + 2)).card + (V R N).card =
      2 * (V R (N + 1)).card := by
  have s0 := shift6 R 2 h6 N
  have s1 := shift6 R 2 h6 (N + 1)
  have z1 := lev7 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c6 ≤ 2) b0 b1 b2 b3 b4 b5 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (N + 1) (by omega)
  have z2 := lev7 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c6 < 2) b0 b1 b2 b3 b4 b5 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 z1
  omega

lemma lev5 (b0 b1 b2 b3 b4 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7, R c0 c1 c2 c3 c4 c5 c6 c7 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3 ∧ c4 ≤ b4)
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + 4 ≤ N) :
    (V R (N + 3)).card + 3 * (V R (N + 1)).card =
      3 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift5 R 2 h5 N
  have s1 := shift5 R 2 h5 (N + 1)
  have s2 := shift5 R 2 h5 (N + 2)
  have z1 := lev6 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c5 ≤ 2) b0 b1 b2 b3 b4 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (N + 1) (by omega)
  have z2 := lev6 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c5 < 2) b0 b1 b2 b3 b4 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 z1
  omega

lemma lev4 (b0 b1 b2 b3 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7, R c0 c1 c2 c3 c4 c5 c6 c7 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2 ∧ c3 ≤ b3)
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + 5 ≤ N) :
    (V R (N + 4)).card + 6 * (V R (N + 2)).card + (V R N).card =
      4 * (V R (N + 3)).card + 4 * (V R (N + 1)).card := by
  have s0 := shift4 R 2 h4 N
  have s1 := shift4 R 2 h4 (N + 1)
  have s2 := shift4 R 2 h4 (N + 2)
  have s3 := shift4 R 2 h4 (N + 3)
  have z1 := lev5 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c4 ≤ 2) b0 b1 b2 b3 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (N + 1) (by omega)
  have z2 := lev5 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c4 < 2) b0 b1 b2 b3 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 z1
  omega

lemma lev3 (b0 b1 b2 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7, R c0 c1 c2 c3 c4 c5 c6 c7 → c0 ≤ b0 ∧ c1 ≤ b1 ∧ c2 ≤ b2)
    (h3 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (N : ℕ) (hN : b0 + b1 + b2 + 6 ≤ N) :
    (V R (N + 5)).card + 10 * (V R (N + 3)).card + 5 * (V R (N + 1)).card =
      5 * (V R (N + 4)).card + 10 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift3 R 2 h3 N
  have s1 := shift3 R 2 h3 (N + 1)
  have s2 := shift3 R 2 h3 (N + 2)
  have s3 := shift3 R 2 h3 (N + 3)
  have s4 := shift3 R 2 h3 (N + 4)
  have z1 := lev4 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c3 ≤ 2) b0 b1 b2 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (N + 1) (by omega)
  have z2 := lev4 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c3 < 2) b0 b1 b2 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 z1
  omega

lemma lev2 (b0 b1 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7, R c0 c1 c2 c3 c4 c5 c6 c7 → c0 ≤ b0 ∧ c1 ≤ b1)
    (h2 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h3 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (N : ℕ) (hN : b0 + b1 + 7 ≤ N) :
    (V R (N + 6)).card + 15 * (V R (N + 4)).card + 15 * (V R (N + 2)).card + (V R N).card =
      6 * (V R (N + 5)).card + 20 * (V R (N + 3)).card + 6 * (V R (N + 1)).card := by
  have s0 := shift2 R 2 h2 N
  have s1 := shift2 R 2 h2 (N + 1)
  have s2 := shift2 R 2 h2 (N + 2)
  have s3 := shift2 R 2 h2 (N + 3)
  have s4 := shift2 R 2 h2 (N + 4)
  have s5 := shift2 R 2 h2 (N + 5)
  have z1 := lev3 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c2 ≤ 2) b0 b1 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (N + 1) (by omega)
  have z2 := lev3 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c2 < 2) b0 b1 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 z1
  omega

lemma lev1 (b0 : ℕ)
    (hb : ∀ c0 c1 c2 c3 c4 c5 c6 c7, R c0 c1 c2 c3 c4 c5 c6 c7 → c0 ≤ b0)
    (h1 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h2 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h3 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (N : ℕ) (hN : b0 + 8 ≤ N) :
    (V R (N + 7)).card + 21 * (V R (N + 5)).card + 35 * (V R (N + 3)).card + 7 * (V R (N + 1)).card =
      7 * (V R (N + 6)).card + 35 * (V R (N + 4)).card + 21 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift1 R 2 h1 N
  have s1 := shift1 R 2 h1 (N + 1)
  have s2 := shift1 R 2 h1 (N + 2)
  have s3 := shift1 R 2 h1 (N + 3)
  have s4 := shift1 R 2 h1 (N + 4)
  have s5 := shift1 R 2 h1 (N + 5)
  have s6 := shift1 R 2 h1 (N + 6)
  have z1 := lev2 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c1 ≤ 2) b0 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (N + 1) (by omega)
  have z2 := lev2 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c1 < 2) b0 1
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 z1
  omega

lemma lev0
    (h0 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 3 ≤ c0 → (R (c0 + 1) c1 c2 c3 c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h1 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c1 → (R c0 (c1 + 1) c2 c3 c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h2 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c2 → (R c0 c1 (c2 + 1) c3 c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h3 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c3 → (R c0 c1 c2 (c3 + 1) c4 c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h4 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c4 → (R c0 c1 c2 c3 (c4 + 1) c5 c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c5 → (R c0 c1 c2 c3 c4 (c5 + 1) c6 c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c6 → (R c0 c1 c2 c3 c4 c5 (c6 + 1) c7 ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (h7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c7 → (R c0 c1 c2 c3 c4 c5 c6 (c7 + 1) ↔ R c0 c1 c2 c3 c4 c5 c6 c7))
    (N : ℕ) (hN : 10 ≤ N) :
    (V R (N + 8)).card + 28 * (V R (N + 6)).card + 70 * (V R (N + 4)).card + 28 * (V R (N + 2)).card + (V R N).card =
      8 * (V R (N + 7)).card + 56 * (V R (N + 5)).card + 56 * (V R (N + 3)).card + 8 * (V R (N + 1)).card := by
  have s0 := shift0 R 3 h0 N
  have s1 := shift0 R 3 h0 (N + 1)
  have s2 := shift0 R 3 h0 (N + 2)
  have s3 := shift0 R 3 h0 (N + 3)
  have s4 := shift0 R 3 h0 (N + 4)
  have s5 := shift0 R 3 h0 (N + 5)
  have s6 := shift0 R 3 h0 (N + 6)
  have s7 := shift0 R 3 h0 (N + 7)
  have z1 := lev1 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c0 ≤ 3) 3
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h1 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (N + 1) (by omega)
  have z2 := lev1 (fun c0 c1 c2 c3 c4 c5 c6 c7 => R c0 c1 c2 c3 c4 c5 c6 c7 ∧ c0 < 3) 2
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => by
      have := h.2
      omega)
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h1 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h2 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h3 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h4 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h5 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h6 c0 c1 c2 c3 c4 c5 c6 c7 h))
    (fun c0 c1 c2 c3 c4 c5 c6 c7 h => and_congr_left' (h7 c0 c1 c2 c3 c4 c5 c6 c7 h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 z1
  omega

/-- The same count vectors, listed without waste: each count runs only up to what is left. -/
def W (N : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  Finset.filter
    (fun x : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      R x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2
        (N - (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2.1 + x.2.2.2.2.2.2)))
    (Finset.sigma (Finset.range (N + 1)) fun c0 =>
      Finset.sigma (Finset.range (N + 1 - (c0))) fun c1 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1))) fun c2 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1 + c2))) fun c3 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1 + c2 + c3))) fun c4 =>
      Finset.sigma (Finset.range (N + 1 - (c0 + c1 + c2 + c3 + c4))) fun c5 =>
      Finset.range (N + 1 - (c0 + c1 + c2 + c3 + c4 + c5)) :
      Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ))

lemma mem_W (N c0 c1 c2 c3 c4 c5 c6 : ℕ) :
    (⟨c0, c1, c2, c3, c4, c5, c6⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ W R N ↔
      c0 + c1 + c2 + c3 + c4 + c5 + c6 ≤ N ∧ R c0 c1 c2 c3 c4 c5 c6 (N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) := by
  simp only [W, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨by omega, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

lemma card_V_W (N : ℕ) : (V R N).card = (W R N).card := by
  refine Finset.card_nbij' (s := V R N) (t := W R N)
    (fun c : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ))
    (fun x : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
    rw [Finset.mem_coe, mem_V] at h
    exact (mem_W R N c0 c1 c2 c3 c4 c5 c6).2 h
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ h
    rw [Finset.mem_coe, mem_W] at h
    exact (mem_V R N c0 c1 c2 c3 c4 c5 c6).2 h
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ _
    rfl
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ _
    rfl

/-- The number of those count vectors, as nested sums: nothing is listed, and the sums are
cut into named inner blocks so that the kernel can evaluate one block at a time. -/
def cS2 (N c0 c1 : ℕ) : ℕ :=
  ∑ c2 ∈ Finset.range (N + 1 - (c0 + c1)),
    ∑ c3 ∈ Finset.range (N + 1 - (c0 + c1 + c2)),
    ∑ c4 ∈ Finset.range (N + 1 - (c0 + c1 + c2 + c3)),
    ∑ c5 ∈ Finset.range (N + 1 - (c0 + c1 + c2 + c3 + c4)),
    ∑ c6 ∈ Finset.range (N + 1 - (c0 + c1 + c2 + c3 + c4 + c5)),
    if R c0 c1 c2 c3 c4 c5 c6 (N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) then 1 else 0

def cS1 (N c0 : ℕ) : ℕ :=
  ∑ c1 ∈ Finset.range (N + 1 - (c0)), cS2 R N c0 c1

def cF (N : ℕ) : ℕ :=
  ∑ c0 ∈ Finset.range (N + 1), cS1 R N c0

lemma card_W (N : ℕ) : (W R N).card = cF R N := by
  unfold W cF cS1 cS2
  rw [Finset.card_filter]
  simp only [Finset.sum_sigma]

end counting

lemma inv0 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 3 ≤ c0 →
    (mc (c0 + 1) c1 c2 c3 c4 c5 c6 c7 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 h
  have e1 : 0 < c0 + 1 ↔ 0 < c0 := by omega
  have e2 : 3 ≤ c0 + 1 ↔ 3 ≤ c0 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv1 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c1 →
    (mc c0 (c1 + 1) c2 c3 c4 c5 c6 c7 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 h
  have e1 : 0 < c1 + 1 ↔ 0 < c1 := by omega
  have e2 : 2 ≤ c1 + 1 ↔ 2 ≤ c1 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv2 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c2 →
    (mc c0 c1 (c2 + 1) c3 c4 c5 c6 c7 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 h
  have e1 : 0 < c2 + 1 ↔ 0 < c2 := by omega
  have e2 : 2 ≤ c2 + 1 ↔ 2 ≤ c2 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv3 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c3 →
    (mc c0 c1 c2 (c3 + 1) c4 c5 c6 c7 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 h
  have e1 : 0 < c3 + 1 ↔ 0 < c3 := by omega
  have e2 : 2 ≤ c3 + 1 ↔ 2 ≤ c3 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv4 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c4 →
    (mc c0 c1 c2 c3 (c4 + 1) c5 c6 c7 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 h
  have e1 : 0 < c4 + 1 ↔ 0 < c4 := by omega
  have e2 : 2 ≤ c4 + 1 ↔ 2 ≤ c4 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv5 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c5 →
    (mc c0 c1 c2 c3 c4 (c5 + 1) c6 c7 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 h
  have e1 : 0 < c5 + 1 ↔ 0 < c5 := by omega
  have e2 : 2 ≤ c5 + 1 ↔ 2 ≤ c5 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv6 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c6 →
    (mc c0 c1 c2 c3 c4 c5 (c6 + 1) c7 ↔ mc c0 c1 c2 c3 c4 c5 c6 c7) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 h
  have e1 : 0 < c6 + 1 ↔ 0 < c6 := by omega
  have e2 : 2 ≤ c6 + 1 ↔ 2 ≤ c6 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv7 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, 2 ≤ c7 →
    (mc c0 c1 c2 c3 c4 c5 c6 (c7 + 1) ↔ mc c0 c1 c2 c3 c4 c5 c6 c7) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 h
  have e1 : 0 < c7 + 1 ↔ 0 < c7 := by omega
  have e2 : 2 ≤ c7 + 1 ↔ 2 ≤ c7 := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

/-- `cS2 mc`, with plain recursion and the Boolean condition. -/
noncomputable def cBS2 (N c0 c1 : ℕ) : ℕ :=
  sumTo (fun c2 =>
    sumTo (fun c3 =>
    sumTo (fun c4 =>
    sumTo (fun c5 =>
    sumTo (fun c6 =>
    bif mcb c0 c1 c2 c3 c4 c5 c6 (N - (c0 + c1 + c2 + c3 + c4 + c5 + c6)) then 1 else 0) (N + 1 - (c0 + c1 + c2 + c3 + c4 + c5))) (N + 1 - (c0 + c1 + c2 + c3 + c4))) (N + 1 - (c0 + c1 + c2 + c3))) (N + 1 - (c0 + c1 + c2))) (N + 1 - (c0 + c1))

lemma cBS2_eq (N c0 c1 : ℕ) : cBS2 N c0 c1 = cS2 mc N c0 c1 := by
  unfold cBS2 cS2
  simp only [sumTo_eq, mcb_ite]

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
    (fun s => (cnt s 1, cnt s 2 - cnt s 1, cnt s 3 - cnt s 2, cnt s 4 - cnt s 3, cnt s 5 - cnt s 4, cnt s 6 - cnt s 5, cnt s 7 - cnt s 6))
    (fun c => st (n + 2) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2)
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
    have mtop := cnt_le s 7
    have hle : cnt s 1 + (cnt s 2 - cnt s 1) + (cnt s 3 - cnt s 2) + (cnt s 4 - cnt s 3) + (cnt s 5 - cnt s 4) + (cnt s 6 - cnt s 5) + (cnt s 7 - cnt s 6) ≤
        n + 2 := by omega
    refine (mem_V mc (n + 2) (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) (cnt s 7 - cnt s 6)).2 ⟨hle, ?_⟩
    apply P_imp_mc (n + 2) _ _ _ _ _ _ _ hle
    rw [he]
    exact hP
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ hc
    rw [Finset.mem_coe, mem_V] at hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨st_mono _ _ _ _ _ _ _ _, mc_imp_P _ _ _ _ _ _ _ _ hc.1 hc.2⟩
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact st_eq s hs.1
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6⟩ hc
    rw [Finset.mem_coe, mem_V] at hc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := card_st (n + 2) c0 c1 c2 c3 c4 c5 c6 hc.1
    show (cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6) 1,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6) 2 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6) 1,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6) 3 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6) 2,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6) 4 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6) 3,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6) 5 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6) 4,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6) 6 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6) 5,
      cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6) 7 - cnt (st (n + 2) c0 c1 c2 c3 c4 c5 c6) 6) =
      (c0, c1, c2, c3, c4, c5, c6)
    rw [h1, h2, h3, h4, h5, h6, h7]
    have e1 : c0 + c1 - (c0) = c1 := by omega
    have e2 : c0 + c1 + c2 - (c0 + c1) = c2 := by omega
    have e3 : c0 + c1 + c2 + c3 - (c0 + c1 + c2) = c3 := by omega
    have e4 : c0 + c1 + c2 + c3 + c4 - (c0 + c1 + c2 + c3) = c4 := by omega
    have e5 : c0 + c1 + c2 + c3 + c4 + c5 - (c0 + c1 + c2 + c3 + c4) = c5 := by omega
    have e6 : c0 + c1 + c2 + c3 + c4 + c5 + c6 - (c0 + c1 + c2 + c3 + c4 + c5) = c6 := by omega
    rw [e1, e2, e3, e4, e5, e6]

-- The values are stated as definitions on purpose: definitions are checked one after the
-- other, so the kernel holds one of these computations in memory at a time.
noncomputable def wb2 : PLift (cB 2 = 0) := ⟨by decide +kernel⟩
lemma w2 : cF mc 2 = 0 := (cB_eq 2).symm.trans wb2.down
noncomputable def wb3 : PLift (cB 3 = 2) := ⟨by decide +kernel⟩
lemma w3 : cF mc 3 = 2 := (cB_eq 3).symm.trans wb3.down
noncomputable def wb4 : PLift (cB 4 = 5) := ⟨by decide +kernel⟩
lemma w4 : cF mc 4 = 5 := (cB_eq 4).symm.trans wb4.down
noncomputable def wb5 : PLift (cB 5 = 40) := ⟨by decide +kernel⟩
lemma w5 : cF mc 5 = 40 := (cB_eq 5).symm.trans wb5.down
noncomputable def wb6 : PLift (cB 6 = 207) := ⟨by decide +kernel⟩
lemma w6 : cF mc 6 = 207 := (cB_eq 6).symm.trans wb6.down
noncomputable def wb7 : PLift (cB 7 = 778) := ⟨by decide +kernel⟩
lemma w7 : cF mc 7 = 778 := (cB_eq 7).symm.trans wb7.down
noncomputable def wb8 : PLift (cB 8 = 2199) := ⟨by decide +kernel⟩
lemma w8 : cF mc 8 = 2199 := (cB_eq 8).symm.trans wb8.down
noncomputable def wb9 : PLift (cB 9 = 5126) := ⟨by decide +kernel⟩
lemma w9 : cF mc 9 = 5126 := (cB_eq 9).symm.trans wb9.down
noncomputable def wb10 : PLift (cB 10 = 10501) := ⟨by decide +kernel⟩
lemma w10 : cF mc 10 = 10501 := (cB_eq 10).symm.trans wb10.down
noncomputable def wb11_0 : PLift (cBS1 11 0 = 6638) := ⟨by decide +kernel⟩
lemma w11_0 : cS1 mc 11 0 = 6638 := (cBS1_eq 11 0).symm.trans wb11_0.down
noncomputable def wb11_1 : PLift (cBS1 11 1 = 5946) := ⟨by decide +kernel⟩
lemma w11_1 : cS1 mc 11 1 = 5946 := (cBS1_eq 11 1).symm.trans wb11_1.down
noncomputable def wb11_2 : PLift (cBS1 11 2 = 3373) := ⟨by decide +kernel⟩
lemma w11_2 : cS1 mc 11 2 = 3373 := (cBS1_eq 11 2).symm.trans wb11_2.down
noncomputable def wb11_3 : PLift (cBS1 11 3 = 2045) := ⟨by decide +kernel⟩
lemma w11_3 : cS1 mc 11 3 = 2045 := (cBS1_eq 11 3).symm.trans wb11_3.down
noncomputable def wb11_4 : PLift (cBS1 11 4 = 1002) := ⟨by decide +kernel⟩
lemma w11_4 : cS1 mc 11 4 = 1002 := (cBS1_eq 11 4).symm.trans wb11_4.down
noncomputable def wb11_5 : PLift (cBS1 11 5 = 422) := ⟨by decide +kernel⟩
lemma w11_5 : cS1 mc 11 5 = 422 := (cBS1_eq 11 5).symm.trans wb11_5.down
noncomputable def wb11_6 : PLift (cBS1 11 6 = 140) := ⟨by decide +kernel⟩
lemma w11_6 : cS1 mc 11 6 = 140 := (cBS1_eq 11 6).symm.trans wb11_6.down
noncomputable def wb11_7 : PLift (cBS1 11 7 = 43) := ⟨by decide +kernel⟩
lemma w11_7 : cS1 mc 11 7 = 43 := (cBS1_eq 11 7).symm.trans wb11_7.down
noncomputable def wb11_8 : PLift (cBS1 11 8 = 13) := ⟨by decide +kernel⟩
lemma w11_8 : cS1 mc 11 8 = 13 := (cBS1_eq 11 8).symm.trans wb11_8.down
noncomputable def wb11_9 : PLift (cBS1 11 9 = 7) := ⟨by decide +kernel⟩
lemma w11_9 : cS1 mc 11 9 = 7 := (cBS1_eq 11 9).symm.trans wb11_9.down
noncomputable def wb11_10 : PLift (cBS1 11 10 = 0) := ⟨by decide +kernel⟩
lemma w11_10 : cS1 mc 11 10 = 0 := (cBS1_eq 11 10).symm.trans wb11_10.down
noncomputable def wb11_11 : PLift (cBS1 11 11 = 1) := ⟨by decide +kernel⟩
lemma w11_11 : cS1 mc 11 11 = 1 := (cBS1_eq 11 11).symm.trans wb11_11.down
lemma w11 : cF mc 11 = 19630 := by
  simp [cF, Finset.sum_range_succ, w11_0, w11_1, w11_2, w11_3, w11_4, w11_5, w11_6, w11_7, w11_8,
    w11_9, w11_10, w11_11]
noncomputable def wb12_0 : PLift (cBS1 12 0 = 11048) := ⟨by decide +kernel⟩
lemma w12_0 : cS1 mc 12 0 = 11048 := (cBS1_eq 12 0).symm.trans wb12_0.down
noncomputable def wb12_1 : PLift (cBS1 12 1 = 9836) := ⟨by decide +kernel⟩
lemma w12_1 : cS1 mc 12 1 = 9836 := (cBS1_eq 12 1).symm.trans wb12_1.down
noncomputable def wb12_2 : PLift (cBS1 12 2 = 5946) := ⟨by decide +kernel⟩
lemma w12_2 : cS1 mc 12 2 = 5946 := (cBS1_eq 12 2).symm.trans wb12_2.down
noncomputable def wb12_3 : PLift (cBS1 12 3 = 3771) := ⟨by decide +kernel⟩
lemma w12_3 : cS1 mc 12 3 = 3771 := (cBS1_eq 12 3).symm.trans wb12_3.down
noncomputable def wb12_4 : PLift (cBS1 12 4 = 2045) := ⟨by decide +kernel⟩
lemma w12_4 : cS1 mc 12 4 = 2045 := (cBS1_eq 12 4).symm.trans wb12_4.down
noncomputable def wb12_5 : PLift (cBS1 12 5 = 1002) := ⟨by decide +kernel⟩
lemma w12_5 : cS1 mc 12 5 = 1002 := (cBS1_eq 12 5).symm.trans wb12_5.down
noncomputable def wb12_6 : PLift (cBS1 12 6 = 422) := ⟨by decide +kernel⟩
lemma w12_6 : cS1 mc 12 6 = 422 := (cBS1_eq 12 6).symm.trans wb12_6.down
noncomputable def wb12_7 : PLift (cBS1 12 7 = 140) := ⟨by decide +kernel⟩
lemma w12_7 : cS1 mc 12 7 = 140 := (cBS1_eq 12 7).symm.trans wb12_7.down
noncomputable def wb12_8 : PLift (cBS1 12 8 = 43) := ⟨by decide +kernel⟩
lemma w12_8 : cS1 mc 12 8 = 43 := (cBS1_eq 12 8).symm.trans wb12_8.down
noncomputable def wb12_9 : PLift (cBS1 12 9 = 13) := ⟨by decide +kernel⟩
lemma w12_9 : cS1 mc 12 9 = 13 := (cBS1_eq 12 9).symm.trans wb12_9.down
noncomputable def wb12_10 : PLift (cBS1 12 10 = 7) := ⟨by decide +kernel⟩
lemma w12_10 : cS1 mc 12 10 = 7 := (cBS1_eq 12 10).symm.trans wb12_10.down
noncomputable def wb12_11 : PLift (cBS1 12 11 = 0) := ⟨by decide +kernel⟩
lemma w12_11 : cS1 mc 12 11 = 0 := (cBS1_eq 12 11).symm.trans wb12_11.down
noncomputable def wb12_12 : PLift (cBS1 12 12 = 1) := ⟨by decide +kernel⟩
lemma w12_12 : cS1 mc 12 12 = 1 := (cBS1_eq 12 12).symm.trans wb12_12.down
lemma w12 : cF mc 12 = 34274 := by
  simp [cF, Finset.sum_range_succ, w12_0, w12_1, w12_2, w12_3, w12_4, w12_5, w12_6, w12_7, w12_8,
    w12_9, w12_10, w12_11, w12_12]
noncomputable def wb13_0 : PLift (cBS1 13 0 = 17510) := ⟨by decide +kernel⟩
lemma w13_0 : cS1 mc 13 0 = 17510 := (cBS1_eq 13 0).symm.trans wb13_0.down
noncomputable def wb13_1 : PLift (cBS1 13 1 = 15498) := ⟨by decide +kernel⟩
lemma w13_1 : cS1 mc 13 1 = 15498 := (cBS1_eq 13 1).symm.trans wb13_1.down
noncomputable def wb13_2 : PLift (cBS1 13 2 = 9836) := ⟨by decide +kernel⟩
lemma w13_2 : cS1 mc 13 2 = 9836 := (cBS1_eq 13 2).symm.trans wb13_2.down
noncomputable def wb13_3 : PLift (cBS1 13 3 = 6466) := ⟨by decide +kernel⟩
lemma w13_3 : cS1 mc 13 3 = 6466 := (cBS1_eq 13 3).symm.trans wb13_3.down
noncomputable def wb13_4 : PLift (cBS1 13 4 = 3771) := ⟨by decide +kernel⟩
lemma w13_4 : cS1 mc 13 4 = 3771 := (cBS1_eq 13 4).symm.trans wb13_4.down
noncomputable def wb13_5 : PLift (cBS1 13 5 = 2045) := ⟨by decide +kernel⟩
lemma w13_5 : cS1 mc 13 5 = 2045 := (cBS1_eq 13 5).symm.trans wb13_5.down
noncomputable def wb13_6 : PLift (cBS1 13 6 = 1002) := ⟨by decide +kernel⟩
lemma w13_6 : cS1 mc 13 6 = 1002 := (cBS1_eq 13 6).symm.trans wb13_6.down
noncomputable def wb13_7 : PLift (cBS1 13 7 = 422) := ⟨by decide +kernel⟩
lemma w13_7 : cS1 mc 13 7 = 422 := (cBS1_eq 13 7).symm.trans wb13_7.down
noncomputable def wb13_8 : PLift (cBS1 13 8 = 140) := ⟨by decide +kernel⟩
lemma w13_8 : cS1 mc 13 8 = 140 := (cBS1_eq 13 8).symm.trans wb13_8.down
noncomputable def wb13_9 : PLift (cBS1 13 9 = 43) := ⟨by decide +kernel⟩
lemma w13_9 : cS1 mc 13 9 = 43 := (cBS1_eq 13 9).symm.trans wb13_9.down
noncomputable def wb13_10 : PLift (cBS1 13 10 = 13) := ⟨by decide +kernel⟩
lemma w13_10 : cS1 mc 13 10 = 13 := (cBS1_eq 13 10).symm.trans wb13_10.down
noncomputable def wb13_11 : PLift (cBS1 13 11 = 7) := ⟨by decide +kernel⟩
lemma w13_11 : cS1 mc 13 11 = 7 := (cBS1_eq 13 11).symm.trans wb13_11.down
noncomputable def wb13_12 : PLift (cBS1 13 12 = 0) := ⟨by decide +kernel⟩
lemma w13_12 : cS1 mc 13 12 = 0 := (cBS1_eq 13 12).symm.trans wb13_12.down
noncomputable def wb13_13 : PLift (cBS1 13 13 = 1) := ⟨by decide +kernel⟩
lemma w13_13 : cS1 mc 13 13 = 1 := (cBS1_eq 13 13).symm.trans wb13_13.down
lemma w13 : cF mc 13 = 56754 := by
  simp [cF, Finset.sum_range_succ, w13_0, w13_1, w13_2, w13_3, w13_4, w13_5, w13_6, w13_7, w13_8,
    w13_9, w13_10, w13_11, w13_12, w13_13]
noncomputable def wb14_0_0 : PLift (cBS2 14 0 0 = 6194) := ⟨by decide +kernel⟩
lemma w14_0_0 : cS2 mc 14 0 0 = 6194 := (cBS2_eq 14 0 0).symm.trans wb14_0_0.down
noncomputable def wb14_0_1 : PLift (cBS2 14 0 1 = 6902) := ⟨by decide +kernel⟩
lemma w14_0_1 : cS2 mc 14 0 1 = 6902 := (cBS2_eq 14 0 1).symm.trans wb14_0_1.down
noncomputable def wb14_0_2 : PLift (cBS2 14 0 2 = 5061) := ⟨by decide +kernel⟩
lemma w14_0_2 : cS2 mc 14 0 2 = 5061 := (cBS2_eq 14 0 2).symm.trans wb14_0_2.down
noncomputable def wb14_0_3 : PLift (cBS2 14 0 3 = 3424) := ⟨by decide +kernel⟩
lemma w14_0_3 : cS2 mc 14 0 3 = 3424 := (cBS2_eq 14 0 3).symm.trans wb14_0_3.down
noncomputable def wb14_0_4 : PLift (cBS2 14 0 4 = 2226) := ⟨by decide +kernel⟩
lemma w14_0_4 : cS2 mc 14 0 4 = 2226 := (cBS2_eq 14 0 4).symm.trans wb14_0_4.down
noncomputable def wb14_0_5 : PLift (cBS2 14 0 5 = 1376) := ⟨by decide +kernel⟩
lemma w14_0_5 : cS2 mc 14 0 5 = 1376 := (cBS2_eq 14 0 5).symm.trans wb14_0_5.down
noncomputable def wb14_0_6 : PLift (cBS2 14 0 6 = 796) := ⟨by decide +kernel⟩
lemma w14_0_6 : cS2 mc 14 0 6 = 796 := (cBS2_eq 14 0 6).symm.trans wb14_0_6.down
noncomputable def wb14_0_7 : PLift (cBS2 14 0 7 = 420) := ⟨by decide +kernel⟩
lemma w14_0_7 : cS2 mc 14 0 7 = 420 := (cBS2_eq 14 0 7).symm.trans wb14_0_7.down
noncomputable def wb14_0_8 : PLift (cBS2 14 0 8 = 193) := ⟨by decide +kernel⟩
lemma w14_0_8 : cS2 mc 14 0 8 = 193 := (cBS2_eq 14 0 8).symm.trans wb14_0_8.down
noncomputable def wb14_0_9 : PLift (cBS2 14 0 9 = 70) := ⟨by decide +kernel⟩
lemma w14_0_9 : cS2 mc 14 0 9 = 70 := (cBS2_eq 14 0 9).symm.trans wb14_0_9.down
noncomputable def wb14_0_10 : PLift (cBS2 14 0 10 = 15) := ⟨by decide +kernel⟩
lemma w14_0_10 : cS2 mc 14 0 10 = 15 := (cBS2_eq 14 0 10).symm.trans wb14_0_10.down
noncomputable def wb14_0_11 : PLift (cBS2 14 0 11 = 0) := ⟨by decide +kernel⟩
lemma w14_0_11 : cS2 mc 14 0 11 = 0 := (cBS2_eq 14 0 11).symm.trans wb14_0_11.down
noncomputable def wb14_0_12 : PLift (cBS2 14 0 12 = 0) := ⟨by decide +kernel⟩
lemma w14_0_12 : cS2 mc 14 0 12 = 0 := (cBS2_eq 14 0 12).symm.trans wb14_0_12.down
noncomputable def wb14_0_13 : PLift (cBS2 14 0 13 = 0) := ⟨by decide +kernel⟩
lemma w14_0_13 : cS2 mc 14 0 13 = 0 := (cBS2_eq 14 0 13).symm.trans wb14_0_13.down
noncomputable def wb14_0_14 : PLift (cBS2 14 0 14 = 0) := ⟨by decide +kernel⟩
lemma w14_0_14 : cS2 mc 14 0 14 = 0 := (cBS2_eq 14 0 14).symm.trans wb14_0_14.down
noncomputable def wb14_1_0 : PLift (cBS2 14 1 0 = 6884) := ⟨by decide +kernel⟩
lemma w14_1_0 : cS2 mc 14 1 0 = 6884 := (cBS2_eq 14 1 0).symm.trans wb14_1_0.down
noncomputable def wb14_1_1 : PLift (cBS2 14 1 1 = 5415) := ⟨by decide +kernel⟩
lemma w14_1_1 : cS2 mc 14 1 1 = 5415 := (cBS2_eq 14 1 1).symm.trans wb14_1_1.down
noncomputable def wb14_1_2 : PLift (cBS2 14 1 2 = 4159) := ⟨by decide +kernel⟩
lemma w14_1_2 : cS2 mc 14 1 2 = 4159 := (cBS2_eq 14 1 2).symm.trans wb14_1_2.down
noncomputable def wb14_1_3 : PLift (cBS2 14 1 3 = 2814) := ⟨by decide +kernel⟩
lemma w14_1_3 : cS2 mc 14 1 3 = 2814 := (cBS2_eq 14 1 3).symm.trans wb14_1_3.down
noncomputable def wb14_1_4 : PLift (cBS2 14 1 4 = 1833) := ⟨by decide +kernel⟩
lemma w14_1_4 : cS2 mc 14 1 4 = 1833 := (cBS2_eq 14 1 4).symm.trans wb14_1_4.down
noncomputable def wb14_1_5 : PLift (cBS2 14 1 5 = 1138) := ⟨by decide +kernel⟩
lemma w14_1_5 : cS2 mc 14 1 5 = 1138 := (cBS2_eq 14 1 5).symm.trans wb14_1_5.down
noncomputable def wb14_1_6 : PLift (cBS2 14 1 6 = 663) := ⟨by decide +kernel⟩
lemma w14_1_6 : cS2 mc 14 1 6 = 663 := (cBS2_eq 14 1 6).symm.trans wb14_1_6.down
noncomputable def wb14_1_7 : PLift (cBS2 14 1 7 = 353) := ⟨by decide +kernel⟩
lemma w14_1_7 : cS2 mc 14 1 7 = 353 := (cBS2_eq 14 1 7).symm.trans wb14_1_7.down
noncomputable def wb14_1_8 : PLift (cBS2 14 1 8 = 163) := ⟨by decide +kernel⟩
lemma w14_1_8 : cS2 mc 14 1 8 = 163 := (cBS2_eq 14 1 8).symm.trans wb14_1_8.down
noncomputable def wb14_1_9 : PLift (cBS2 14 1 9 = 57) := ⟨by decide +kernel⟩
lemma w14_1_9 : cS2 mc 14 1 9 = 57 := (cBS2_eq 14 1 9).symm.trans wb14_1_9.down
noncomputable def wb14_1_10 : PLift (cBS2 14 1 10 = 11) := ⟨by decide +kernel⟩
lemma w14_1_10 : cS2 mc 14 1 10 = 11 := (cBS2_eq 14 1 10).symm.trans wb14_1_10.down
noncomputable def wb14_1_11 : PLift (cBS2 14 1 11 = 2) := ⟨by decide +kernel⟩
lemma w14_1_11 : cS2 mc 14 1 11 = 2 := (cBS2_eq 14 1 11).symm.trans wb14_1_11.down
noncomputable def wb14_1_12 : PLift (cBS2 14 1 12 = 0) := ⟨by decide +kernel⟩
lemma w14_1_12 : cS2 mc 14 1 12 = 0 := (cBS2_eq 14 1 12).symm.trans wb14_1_12.down
noncomputable def wb14_1_13 : PLift (cBS2 14 1 13 = 0) := ⟨by decide +kernel⟩
lemma w14_1_13 : cS2 mc 14 1 13 = 0 := (cBS2_eq 14 1 13).symm.trans wb14_1_13.down
noncomputable def wb14_2_0 : PLift (cBS2 14 2 0 = 4758) := ⟨by decide +kernel⟩
lemma w14_2_0 : cS2 mc 14 2 0 = 4758 := (cBS2_eq 14 2 0).symm.trans wb14_2_0.down
noncomputable def wb14_2_1 : PLift (cBS2 14 2 1 = 3706) := ⟨by decide +kernel⟩
lemma w14_2_1 : cS2 mc 14 2 1 = 3706 := (cBS2_eq 14 2 1).symm.trans wb14_2_1.down
noncomputable def wb14_2_2 : PLift (cBS2 14 2 2 = 2814) := ⟨by decide +kernel⟩
lemma w14_2_2 : cS2 mc 14 2 2 = 2814 := (cBS2_eq 14 2 2).symm.trans wb14_2_2.down
noncomputable def wb14_2_3 : PLift (cBS2 14 2 3 = 1833) := ⟨by decide +kernel⟩
lemma w14_2_3 : cS2 mc 14 2 3 = 1833 := (cBS2_eq 14 2 3).symm.trans wb14_2_3.down
noncomputable def wb14_2_4 : PLift (cBS2 14 2 4 = 1138) := ⟨by decide +kernel⟩
lemma w14_2_4 : cS2 mc 14 2 4 = 1138 := (cBS2_eq 14 2 4).symm.trans wb14_2_4.down
noncomputable def wb14_2_5 : PLift (cBS2 14 2 5 = 663) := ⟨by decide +kernel⟩
lemma w14_2_5 : cS2 mc 14 2 5 = 663 := (cBS2_eq 14 2 5).symm.trans wb14_2_5.down
noncomputable def wb14_2_6 : PLift (cBS2 14 2 6 = 353) := ⟨by decide +kernel⟩
lemma w14_2_6 : cS2 mc 14 2 6 = 353 := (cBS2_eq 14 2 6).symm.trans wb14_2_6.down
noncomputable def wb14_2_7 : PLift (cBS2 14 2 7 = 163) := ⟨by decide +kernel⟩
lemma w14_2_7 : cS2 mc 14 2 7 = 163 := (cBS2_eq 14 2 7).symm.trans wb14_2_7.down
noncomputable def wb14_2_8 : PLift (cBS2 14 2 8 = 57) := ⟨by decide +kernel⟩
lemma w14_2_8 : cS2 mc 14 2 8 = 57 := (cBS2_eq 14 2 8).symm.trans wb14_2_8.down
noncomputable def wb14_2_9 : PLift (cBS2 14 2 9 = 11) := ⟨by decide +kernel⟩
lemma w14_2_9 : cS2 mc 14 2 9 = 11 := (cBS2_eq 14 2 9).symm.trans wb14_2_9.down
noncomputable def wb14_2_10 : PLift (cBS2 14 2 10 = 2) := ⟨by decide +kernel⟩
lemma w14_2_10 : cS2 mc 14 2 10 = 2 := (cBS2_eq 14 2 10).symm.trans wb14_2_10.down
noncomputable def wb14_2_11 : PLift (cBS2 14 2 11 = 0) := ⟨by decide +kernel⟩
lemma w14_2_11 : cS2 mc 14 2 11 = 0 := (cBS2_eq 14 2 11).symm.trans wb14_2_11.down
noncomputable def wb14_2_12 : PLift (cBS2 14 2 12 = 0) := ⟨by decide +kernel⟩
lemma w14_2_12 : cS2 mc 14 2 12 = 0 := (cBS2_eq 14 2 12).symm.trans wb14_2_12.down
noncomputable def wb14_3_0 : PLift (cBS2 14 3 0 = 3535) := ⟨by decide +kernel⟩
lemma w14_3_0 : cS2 mc 14 3 0 = 3535 := (cBS2_eq 14 3 0).symm.trans wb14_3_0.down
noncomputable def wb14_3_1 : PLift (cBS2 14 3 1 = 2473) := ⟨by decide +kernel⟩
lemma w14_3_1 : cS2 mc 14 3 1 = 2473 := (cBS2_eq 14 3 1).symm.trans wb14_3_1.down
noncomputable def wb14_3_2 : PLift (cBS2 14 3 2 = 1894) := ⟨by decide +kernel⟩
lemma w14_3_2 : cS2 mc 14 3 2 = 1894 := (cBS2_eq 14 3 2).symm.trans wb14_3_2.down
noncomputable def wb14_3_3 : PLift (cBS2 14 3 3 = 1191) := ⟨by decide +kernel⟩
lemma w14_3_3 : cS2 mc 14 3 3 = 1191 := (cBS2_eq 14 3 3).symm.trans wb14_3_3.down
noncomputable def wb14_3_4 : PLift (cBS2 14 3 4 = 708) := ⟨by decide +kernel⟩
lemma w14_3_4 : cS2 mc 14 3 4 = 708 := (cBS2_eq 14 3 4).symm.trans wb14_3_4.down
noncomputable def wb14_3_5 : PLift (cBS2 14 3 5 = 390) := ⟨by decide +kernel⟩
lemma w14_3_5 : cS2 mc 14 3 5 = 390 := (cBS2_eq 14 3 5).symm.trans wb14_3_5.down
noncomputable def wb14_3_6 : PLift (cBS2 14 3 6 = 192) := ⟨by decide +kernel⟩
lemma w14_3_6 : cS2 mc 14 3 6 = 192 := (cBS2_eq 14 3 6).symm.trans wb14_3_6.down
noncomputable def wb14_3_7 : PLift (cBS2 14 3 7 = 78) := ⟨by decide +kernel⟩
lemma w14_3_7 : cS2 mc 14 3 7 = 78 := (cBS2_eq 14 3 7).symm.trans wb14_3_7.down
noncomputable def wb14_3_8 : PLift (cBS2 14 3 8 = 24) := ⟨by decide +kernel⟩
lemma w14_3_8 : cS2 mc 14 3 8 = 24 := (cBS2_eq 14 3 8).symm.trans wb14_3_8.down
noncomputable def wb14_3_9 : PLift (cBS2 14 3 9 = 7) := ⟨by decide +kernel⟩
lemma w14_3_9 : cS2 mc 14 3 9 = 7 := (cBS2_eq 14 3 9).symm.trans wb14_3_9.down
noncomputable def wb14_3_10 : PLift (cBS2 14 3 10 = 1) := ⟨by decide +kernel⟩
lemma w14_3_10 : cS2 mc 14 3 10 = 1 := (cBS2_eq 14 3 10).symm.trans wb14_3_10.down
noncomputable def wb14_3_11 : PLift (cBS2 14 3 11 = 1) := ⟨by decide +kernel⟩
lemma w14_3_11 : cS2 mc 14 3 11 = 1 := (cBS2_eq 14 3 11).symm.trans wb14_3_11.down
noncomputable def wb14_4_0 : PLift (cBS2 14 4 0 = 2311) := ⟨by decide +kernel⟩
lemma w14_4_0 : cS2 mc 14 4 0 = 2311 := (cBS2_eq 14 4 0).symm.trans wb14_4_0.down
noncomputable def wb14_4_1 : PLift (cBS2 14 4 1 = 1563) := ⟨by decide +kernel⟩
lemma w14_4_1 : cS2 mc 14 4 1 = 1563 := (cBS2_eq 14 4 1).symm.trans wb14_4_1.down
noncomputable def wb14_4_2 : PLift (cBS2 14 4 2 = 1191) := ⟨by decide +kernel⟩
lemma w14_4_2 : cS2 mc 14 4 2 = 1191 := (cBS2_eq 14 4 2).symm.trans wb14_4_2.down
noncomputable def wb14_4_3 : PLift (cBS2 14 4 3 = 708) := ⟨by decide +kernel⟩
lemma w14_4_3 : cS2 mc 14 4 3 = 708 := (cBS2_eq 14 4 3).symm.trans wb14_4_3.down
noncomputable def wb14_4_4 : PLift (cBS2 14 4 4 = 390) := ⟨by decide +kernel⟩
lemma w14_4_4 : cS2 mc 14 4 4 = 390 := (cBS2_eq 14 4 4).symm.trans wb14_4_4.down
noncomputable def wb14_4_5 : PLift (cBS2 14 4 5 = 192) := ⟨by decide +kernel⟩
lemma w14_4_5 : cS2 mc 14 4 5 = 192 := (cBS2_eq 14 4 5).symm.trans wb14_4_5.down
noncomputable def wb14_4_6 : PLift (cBS2 14 4 6 = 78) := ⟨by decide +kernel⟩
lemma w14_4_6 : cS2 mc 14 4 6 = 78 := (cBS2_eq 14 4 6).symm.trans wb14_4_6.down
noncomputable def wb14_4_7 : PLift (cBS2 14 4 7 = 24) := ⟨by decide +kernel⟩
lemma w14_4_7 : cS2 mc 14 4 7 = 24 := (cBS2_eq 14 4 7).symm.trans wb14_4_7.down
noncomputable def wb14_4_8 : PLift (cBS2 14 4 8 = 7) := ⟨by decide +kernel⟩
lemma w14_4_8 : cS2 mc 14 4 8 = 7 := (cBS2_eq 14 4 8).symm.trans wb14_4_8.down
noncomputable def wb14_4_9 : PLift (cBS2 14 4 9 = 1) := ⟨by decide +kernel⟩
lemma w14_4_9 : cS2 mc 14 4 9 = 1 := (cBS2_eq 14 4 9).symm.trans wb14_4_9.down
noncomputable def wb14_4_10 : PLift (cBS2 14 4 10 = 1) := ⟨by decide +kernel⟩
lemma w14_4_10 : cS2 mc 14 4 10 = 1 := (cBS2_eq 14 4 10).symm.trans wb14_4_10.down
noncomputable def wb14_5_0 : PLift (cBS2 14 5 0 = 1439) := ⟨by decide +kernel⟩
lemma w14_5_0 : cS2 mc 14 5 0 = 1439 := (cBS2_eq 14 5 0).symm.trans wb14_5_0.down
noncomputable def wb14_5_1 : PLift (cBS2 14 5 1 = 931) := ⟨by decide +kernel⟩
lemma w14_5_1 : cS2 mc 14 5 1 = 931 := (cBS2_eq 14 5 1).symm.trans wb14_5_1.down
noncomputable def wb14_5_2 : PLift (cBS2 14 5 2 = 708) := ⟨by decide +kernel⟩
lemma w14_5_2 : cS2 mc 14 5 2 = 708 := (cBS2_eq 14 5 2).symm.trans wb14_5_2.down
noncomputable def wb14_5_3 : PLift (cBS2 14 5 3 = 390) := ⟨by decide +kernel⟩
lemma w14_5_3 : cS2 mc 14 5 3 = 390 := (cBS2_eq 14 5 3).symm.trans wb14_5_3.down
noncomputable def wb14_5_4 : PLift (cBS2 14 5 4 = 192) := ⟨by decide +kernel⟩
lemma w14_5_4 : cS2 mc 14 5 4 = 192 := (cBS2_eq 14 5 4).symm.trans wb14_5_4.down
noncomputable def wb14_5_5 : PLift (cBS2 14 5 5 = 78) := ⟨by decide +kernel⟩
lemma w14_5_5 : cS2 mc 14 5 5 = 78 := (cBS2_eq 14 5 5).symm.trans wb14_5_5.down
noncomputable def wb14_5_6 : PLift (cBS2 14 5 6 = 24) := ⟨by decide +kernel⟩
lemma w14_5_6 : cS2 mc 14 5 6 = 24 := (cBS2_eq 14 5 6).symm.trans wb14_5_6.down
noncomputable def wb14_5_7 : PLift (cBS2 14 5 7 = 7) := ⟨by decide +kernel⟩
lemma w14_5_7 : cS2 mc 14 5 7 = 7 := (cBS2_eq 14 5 7).symm.trans wb14_5_7.down
noncomputable def wb14_5_8 : PLift (cBS2 14 5 8 = 1) := ⟨by decide +kernel⟩
lemma w14_5_8 : cS2 mc 14 5 8 = 1 := (cBS2_eq 14 5 8).symm.trans wb14_5_8.down
noncomputable def wb14_5_9 : PLift (cBS2 14 5 9 = 1) := ⟨by decide +kernel⟩
lemma w14_5_9 : cS2 mc 14 5 9 = 1 := (cBS2_eq 14 5 9).symm.trans wb14_5_9.down
noncomputable def wb14_6_0 : PLift (cBS2 14 6 0 = 841) := ⟨by decide +kernel⟩
lemma w14_6_0 : cS2 mc 14 6 0 = 841 := (cBS2_eq 14 6 0).symm.trans wb14_6_0.down
noncomputable def wb14_6_1 : PLift (cBS2 14 6 1 = 511) := ⟨by decide +kernel⟩
lemma w14_6_1 : cS2 mc 14 6 1 = 511 := (cBS2_eq 14 6 1).symm.trans wb14_6_1.down
noncomputable def wb14_6_2 : PLift (cBS2 14 6 2 = 390) := ⟨by decide +kernel⟩
lemma w14_6_2 : cS2 mc 14 6 2 = 390 := (cBS2_eq 14 6 2).symm.trans wb14_6_2.down
noncomputable def wb14_6_3 : PLift (cBS2 14 6 3 = 192) := ⟨by decide +kernel⟩
lemma w14_6_3 : cS2 mc 14 6 3 = 192 := (cBS2_eq 14 6 3).symm.trans wb14_6_3.down
noncomputable def wb14_6_4 : PLift (cBS2 14 6 4 = 78) := ⟨by decide +kernel⟩
lemma w14_6_4 : cS2 mc 14 6 4 = 78 := (cBS2_eq 14 6 4).symm.trans wb14_6_4.down
noncomputable def wb14_6_5 : PLift (cBS2 14 6 5 = 24) := ⟨by decide +kernel⟩
lemma w14_6_5 : cS2 mc 14 6 5 = 24 := (cBS2_eq 14 6 5).symm.trans wb14_6_5.down
noncomputable def wb14_6_6 : PLift (cBS2 14 6 6 = 7) := ⟨by decide +kernel⟩
lemma w14_6_6 : cS2 mc 14 6 6 = 7 := (cBS2_eq 14 6 6).symm.trans wb14_6_6.down
noncomputable def wb14_6_7 : PLift (cBS2 14 6 7 = 1) := ⟨by decide +kernel⟩
lemma w14_6_7 : cS2 mc 14 6 7 = 1 := (cBS2_eq 14 6 7).symm.trans wb14_6_7.down
noncomputable def wb14_6_8 : PLift (cBS2 14 6 8 = 1) := ⟨by decide +kernel⟩
lemma w14_6_8 : cS2 mc 14 6 8 = 1 := (cBS2_eq 14 6 8).symm.trans wb14_6_8.down
noncomputable def wb14_7_0 : PLift (cBS2 14 7 0 = 451) := ⟨by decide +kernel⟩
lemma w14_7_0 : cS2 mc 14 7 0 = 451 := (cBS2_eq 14 7 0).symm.trans wb14_7_0.down
noncomputable def wb14_7_1 : PLift (cBS2 14 7 1 = 248) := ⟨by decide +kernel⟩
lemma w14_7_1 : cS2 mc 14 7 1 = 248 := (cBS2_eq 14 7 1).symm.trans wb14_7_1.down
noncomputable def wb14_7_2 : PLift (cBS2 14 7 2 = 192) := ⟨by decide +kernel⟩
lemma w14_7_2 : cS2 mc 14 7 2 = 192 := (cBS2_eq 14 7 2).symm.trans wb14_7_2.down
noncomputable def wb14_7_3 : PLift (cBS2 14 7 3 = 78) := ⟨by decide +kernel⟩
lemma w14_7_3 : cS2 mc 14 7 3 = 78 := (cBS2_eq 14 7 3).symm.trans wb14_7_3.down
noncomputable def wb14_7_4 : PLift (cBS2 14 7 4 = 24) := ⟨by decide +kernel⟩
lemma w14_7_4 : cS2 mc 14 7 4 = 24 := (cBS2_eq 14 7 4).symm.trans wb14_7_4.down
noncomputable def wb14_7_5 : PLift (cBS2 14 7 5 = 7) := ⟨by decide +kernel⟩
lemma w14_7_5 : cS2 mc 14 7 5 = 7 := (cBS2_eq 14 7 5).symm.trans wb14_7_5.down
noncomputable def wb14_7_6 : PLift (cBS2 14 7 6 = 1) := ⟨by decide +kernel⟩
lemma w14_7_6 : cS2 mc 14 7 6 = 1 := (cBS2_eq 14 7 6).symm.trans wb14_7_6.down
noncomputable def wb14_7_7 : PLift (cBS2 14 7 7 = 1) := ⟨by decide +kernel⟩
lemma w14_7_7 : cS2 mc 14 7 7 = 1 := (cBS2_eq 14 7 7).symm.trans wb14_7_7.down
noncomputable def wb14_8_0 : PLift (cBS2 14 8 0 = 214) := ⟨by decide +kernel⟩
lemma w14_8_0 : cS2 mc 14 8 0 = 214 := (cBS2_eq 14 8 0).symm.trans wb14_8_0.down
noncomputable def wb14_8_1 : PLift (cBS2 14 8 1 = 97) := ⟨by decide +kernel⟩
lemma w14_8_1 : cS2 mc 14 8 1 = 97 := (cBS2_eq 14 8 1).symm.trans wb14_8_1.down
noncomputable def wb14_8_2 : PLift (cBS2 14 8 2 = 78) := ⟨by decide +kernel⟩
lemma w14_8_2 : cS2 mc 14 8 2 = 78 := (cBS2_eq 14 8 2).symm.trans wb14_8_2.down
noncomputable def wb14_8_3 : PLift (cBS2 14 8 3 = 24) := ⟨by decide +kernel⟩
lemma w14_8_3 : cS2 mc 14 8 3 = 24 := (cBS2_eq 14 8 3).symm.trans wb14_8_3.down
noncomputable def wb14_8_4 : PLift (cBS2 14 8 4 = 7) := ⟨by decide +kernel⟩
lemma w14_8_4 : cS2 mc 14 8 4 = 7 := (cBS2_eq 14 8 4).symm.trans wb14_8_4.down
noncomputable def wb14_8_5 : PLift (cBS2 14 8 5 = 1) := ⟨by decide +kernel⟩
lemma w14_8_5 : cS2 mc 14 8 5 = 1 := (cBS2_eq 14 8 5).symm.trans wb14_8_5.down
noncomputable def wb14_8_6 : PLift (cBS2 14 8 6 = 1) := ⟨by decide +kernel⟩
lemma w14_8_6 : cS2 mc 14 8 6 = 1 := (cBS2_eq 14 8 6).symm.trans wb14_8_6.down
noncomputable def wb14_9_0 : PLift (cBS2 14 9 0 = 85) := ⟨by decide +kernel⟩
lemma w14_9_0 : cS2 mc 14 9 0 = 85 := (cBS2_eq 14 9 0).symm.trans wb14_9_0.down
noncomputable def wb14_9_1 : PLift (cBS2 14 9 1 = 22) := ⟨by decide +kernel⟩
lemma w14_9_1 : cS2 mc 14 9 1 = 22 := (cBS2_eq 14 9 1).symm.trans wb14_9_1.down
noncomputable def wb14_9_2 : PLift (cBS2 14 9 2 = 24) := ⟨by decide +kernel⟩
lemma w14_9_2 : cS2 mc 14 9 2 = 24 := (cBS2_eq 14 9 2).symm.trans wb14_9_2.down
noncomputable def wb14_9_3 : PLift (cBS2 14 9 3 = 7) := ⟨by decide +kernel⟩
lemma w14_9_3 : cS2 mc 14 9 3 = 7 := (cBS2_eq 14 9 3).symm.trans wb14_9_3.down
noncomputable def wb14_9_4 : PLift (cBS2 14 9 4 = 1) := ⟨by decide +kernel⟩
lemma w14_9_4 : cS2 mc 14 9 4 = 1 := (cBS2_eq 14 9 4).symm.trans wb14_9_4.down
noncomputable def wb14_9_5 : PLift (cBS2 14 9 5 = 1) := ⟨by decide +kernel⟩
lemma w14_9_5 : cS2 mc 14 9 5 = 1 := (cBS2_eq 14 9 5).symm.trans wb14_9_5.down
noncomputable def wb14_10_0 : PLift (cBS2 14 10 0 = 32) := ⟨by decide +kernel⟩
lemma w14_10_0 : cS2 mc 14 10 0 = 32 := (cBS2_eq 14 10 0).symm.trans wb14_10_0.down
noncomputable def wb14_10_1 : PLift (cBS2 14 10 1 = 2) := ⟨by decide +kernel⟩
lemma w14_10_1 : cS2 mc 14 10 1 = 2 := (cBS2_eq 14 10 1).symm.trans wb14_10_1.down
noncomputable def wb14_10_2 : PLift (cBS2 14 10 2 = 7) := ⟨by decide +kernel⟩
lemma w14_10_2 : cS2 mc 14 10 2 = 7 := (cBS2_eq 14 10 2).symm.trans wb14_10_2.down
noncomputable def wb14_10_3 : PLift (cBS2 14 10 3 = 1) := ⟨by decide +kernel⟩
lemma w14_10_3 : cS2 mc 14 10 3 = 1 := (cBS2_eq 14 10 3).symm.trans wb14_10_3.down
noncomputable def wb14_10_4 : PLift (cBS2 14 10 4 = 1) := ⟨by decide +kernel⟩
lemma w14_10_4 : cS2 mc 14 10 4 = 1 := (cBS2_eq 14 10 4).symm.trans wb14_10_4.down
noncomputable def wb14_11_0 : PLift (cBS2 14 11 0 = 11) := ⟨by decide +kernel⟩
lemma w14_11_0 : cS2 mc 14 11 0 = 11 := (cBS2_eq 14 11 0).symm.trans wb14_11_0.down
noncomputable def wb14_11_1 : PLift (cBS2 14 11 1 = 0) := ⟨by decide +kernel⟩
lemma w14_11_1 : cS2 mc 14 11 1 = 0 := (cBS2_eq 14 11 1).symm.trans wb14_11_1.down
noncomputable def wb14_11_2 : PLift (cBS2 14 11 2 = 1) := ⟨by decide +kernel⟩
lemma w14_11_2 : cS2 mc 14 11 2 = 1 := (cBS2_eq 14 11 2).symm.trans wb14_11_2.down
noncomputable def wb14_11_3 : PLift (cBS2 14 11 3 = 1) := ⟨by decide +kernel⟩
lemma w14_11_3 : cS2 mc 14 11 3 = 1 := (cBS2_eq 14 11 3).symm.trans wb14_11_3.down
noncomputable def wb14_12_0 : PLift (cBS2 14 12 0 = 6) := ⟨by decide +kernel⟩
lemma w14_12_0 : cS2 mc 14 12 0 = 6 := (cBS2_eq 14 12 0).symm.trans wb14_12_0.down
noncomputable def wb14_12_1 : PLift (cBS2 14 12 1 = 0) := ⟨by decide +kernel⟩
lemma w14_12_1 : cS2 mc 14 12 1 = 0 := (cBS2_eq 14 12 1).symm.trans wb14_12_1.down
noncomputable def wb14_12_2 : PLift (cBS2 14 12 2 = 1) := ⟨by decide +kernel⟩
lemma w14_12_2 : cS2 mc 14 12 2 = 1 := (cBS2_eq 14 12 2).symm.trans wb14_12_2.down
noncomputable def wb14_13_0 : PLift (cBS2 14 13 0 = 0) := ⟨by decide +kernel⟩
lemma w14_13_0 : cS2 mc 14 13 0 = 0 := (cBS2_eq 14 13 0).symm.trans wb14_13_0.down
noncomputable def wb14_13_1 : PLift (cBS2 14 13 1 = 0) := ⟨by decide +kernel⟩
lemma w14_13_1 : cS2 mc 14 13 1 = 0 := (cBS2_eq 14 13 1).symm.trans wb14_13_1.down
noncomputable def wb14_14_0 : PLift (cBS2 14 14 0 = 1) := ⟨by decide +kernel⟩
lemma w14_14_0 : cS2 mc 14 14 0 = 1 := (cBS2_eq 14 14 0).symm.trans wb14_14_0.down
lemma w14_0 : cS1 mc 14 0 = 26677 := by
  simp [cS1, Finset.sum_range_succ, w14_0_0, w14_0_1, w14_0_2, w14_0_3, w14_0_4, w14_0_5, w14_0_6,
    w14_0_7, w14_0_8, w14_0_9, w14_0_10, w14_0_11, w14_0_12, w14_0_13, w14_0_14]
lemma w14_1 : cS1 mc 14 1 = 23492 := by
  simp [cS1, Finset.sum_range_succ, w14_1_0, w14_1_1, w14_1_2, w14_1_3, w14_1_4, w14_1_5, w14_1_6,
    w14_1_7, w14_1_8, w14_1_9, w14_1_10, w14_1_11, w14_1_12, w14_1_13]
lemma w14_2 : cS1 mc 14 2 = 15498 := by
  simp [cS1, Finset.sum_range_succ, w14_2_0, w14_2_1, w14_2_2, w14_2_3, w14_2_4, w14_2_5, w14_2_6,
    w14_2_7, w14_2_8, w14_2_9, w14_2_10, w14_2_11, w14_2_12]
lemma w14_3 : cS1 mc 14 3 = 10494 := by
  simp [cS1, Finset.sum_range_succ, w14_3_0, w14_3_1, w14_3_2, w14_3_3, w14_3_4, w14_3_5, w14_3_6,
    w14_3_7, w14_3_8, w14_3_9, w14_3_10, w14_3_11]
lemma w14_4 : cS1 mc 14 4 = 6466 := by
  simp [cS1, Finset.sum_range_succ, w14_4_0, w14_4_1, w14_4_2, w14_4_3, w14_4_4, w14_4_5, w14_4_6,
    w14_4_7, w14_4_8, w14_4_9, w14_4_10]
lemma w14_5 : cS1 mc 14 5 = 3771 := by
  simp [cS1, Finset.sum_range_succ, w14_5_0, w14_5_1, w14_5_2, w14_5_3, w14_5_4, w14_5_5, w14_5_6,
    w14_5_7, w14_5_8, w14_5_9]
lemma w14_6 : cS1 mc 14 6 = 2045 := by
  simp [cS1, Finset.sum_range_succ, w14_6_0, w14_6_1, w14_6_2, w14_6_3, w14_6_4, w14_6_5, w14_6_6,
    w14_6_7, w14_6_8]
lemma w14_7 : cS1 mc 14 7 = 1002 := by
  simp [cS1, Finset.sum_range_succ, w14_7_0, w14_7_1, w14_7_2, w14_7_3, w14_7_4, w14_7_5, w14_7_6,
    w14_7_7]
lemma w14_8 : cS1 mc 14 8 = 422 := by
  simp [cS1, Finset.sum_range_succ, w14_8_0, w14_8_1, w14_8_2, w14_8_3, w14_8_4, w14_8_5, w14_8_6]
lemma w14_9 : cS1 mc 14 9 = 140 := by
  simp [cS1, Finset.sum_range_succ, w14_9_0, w14_9_1, w14_9_2, w14_9_3, w14_9_4, w14_9_5]
lemma w14_10 : cS1 mc 14 10 = 43 := by
  simp [cS1, Finset.sum_range_succ, w14_10_0, w14_10_1, w14_10_2, w14_10_3, w14_10_4]
lemma w14_11 : cS1 mc 14 11 = 13 := by
  simp [cS1, Finset.sum_range_succ, w14_11_0, w14_11_1, w14_11_2, w14_11_3]
lemma w14_12 : cS1 mc 14 12 = 7 := by
  simp [cS1, Finset.sum_range_succ, w14_12_0, w14_12_1, w14_12_2]
lemma w14_13 : cS1 mc 14 13 = 0 := by
  simp [cS1, Finset.sum_range_succ, w14_13_0, w14_13_1]
lemma w14_14 : cS1 mc 14 14 = 1 := by
  simp [cS1, w14_14_0]
lemma w14 : cF mc 14 = 90071 := by
  simp [cF, Finset.sum_range_succ, w14_0, w14_1, w14_2, w14_3, w14_4, w14_5, w14_6, w14_7, w14_8,
    w14_9, w14_10, w14_11, w14_12, w14_13, w14_14]
noncomputable def wb15_0_0 : PLift (cBS2 15 0 0 = 8835) := ⟨by decide +kernel⟩
lemma w15_0_0 : cS2 mc 15 0 0 = 8835 := (cBS2_eq 15 0 0).symm.trans wb15_0_0.down
noncomputable def wb15_0_1 : PLift (cBS2 15 0 1 = 9680) := ⟨by decide +kernel⟩
lemma w15_0_1 : cS2 mc 15 0 1 = 9680 := (cBS2_eq 15 0 1).symm.trans wb15_0_1.down
noncomputable def wb15_0_2 : PLift (cBS2 15 0 2 = 7242) := ⟨by decide +kernel⟩
lemma w15_0_2 : cS2 mc 15 0 2 = 7242 := (cBS2_eq 15 0 2).symm.trans wb15_0_2.down
noncomputable def wb15_0_3 : PLift (cBS2 15 0 3 = 5061) := ⟨by decide +kernel⟩
lemma w15_0_3 : cS2 mc 15 0 3 = 5061 := (cBS2_eq 15 0 3).symm.trans wb15_0_3.down
noncomputable def wb15_0_4 : PLift (cBS2 15 0 4 = 3424) := ⟨by decide +kernel⟩
lemma w15_0_4 : cS2 mc 15 0 4 = 3424 := (cBS2_eq 15 0 4).symm.trans wb15_0_4.down
noncomputable def wb15_0_5 : PLift (cBS2 15 0 5 = 2226) := ⟨by decide +kernel⟩
lemma w15_0_5 : cS2 mc 15 0 5 = 2226 := (cBS2_eq 15 0 5).symm.trans wb15_0_5.down
noncomputable def wb15_0_6 : PLift (cBS2 15 0 6 = 1376) := ⟨by decide +kernel⟩
lemma w15_0_6 : cS2 mc 15 0 6 = 1376 := (cBS2_eq 15 0 6).symm.trans wb15_0_6.down
noncomputable def wb15_0_7 : PLift (cBS2 15 0 7 = 796) := ⟨by decide +kernel⟩
lemma w15_0_7 : cS2 mc 15 0 7 = 796 := (cBS2_eq 15 0 7).symm.trans wb15_0_7.down
noncomputable def wb15_0_8 : PLift (cBS2 15 0 8 = 420) := ⟨by decide +kernel⟩
lemma w15_0_8 : cS2 mc 15 0 8 = 420 := (cBS2_eq 15 0 8).symm.trans wb15_0_8.down
noncomputable def wb15_0_9 : PLift (cBS2 15 0 9 = 193) := ⟨by decide +kernel⟩
lemma w15_0_9 : cS2 mc 15 0 9 = 193 := (cBS2_eq 15 0 9).symm.trans wb15_0_9.down
noncomputable def wb15_0_10 : PLift (cBS2 15 0 10 = 70) := ⟨by decide +kernel⟩
lemma w15_0_10 : cS2 mc 15 0 10 = 70 := (cBS2_eq 15 0 10).symm.trans wb15_0_10.down
noncomputable def wb15_0_11 : PLift (cBS2 15 0 11 = 15) := ⟨by decide +kernel⟩
lemma w15_0_11 : cS2 mc 15 0 11 = 15 := (cBS2_eq 15 0 11).symm.trans wb15_0_11.down
noncomputable def wb15_0_12 : PLift (cBS2 15 0 12 = 0) := ⟨by decide +kernel⟩
lemma w15_0_12 : cS2 mc 15 0 12 = 0 := (cBS2_eq 15 0 12).symm.trans wb15_0_12.down
noncomputable def wb15_0_13 : PLift (cBS2 15 0 13 = 0) := ⟨by decide +kernel⟩
lemma w15_0_13 : cS2 mc 15 0 13 = 0 := (cBS2_eq 15 0 13).symm.trans wb15_0_13.down
noncomputable def wb15_0_14 : PLift (cBS2 15 0 14 = 0) := ⟨by decide +kernel⟩
lemma w15_0_14 : cS2 mc 15 0 14 = 0 := (cBS2_eq 15 0 14).symm.trans wb15_0_14.down
noncomputable def wb15_0_15 : PLift (cBS2 15 0 15 = 0) := ⟨by decide +kernel⟩
lemma w15_0_15 : cS2 mc 15 0 15 = 0 := (cBS2_eq 15 0 15).symm.trans wb15_0_15.down
noncomputable def wb15_1_0 : PLift (cBS2 15 1 0 = 9670) := ⟨by decide +kernel⟩
lemma w15_1_0 : cS2 mc 15 1 0 = 9670 := (cBS2_eq 15 1 0).symm.trans wb15_1_0.down
noncomputable def wb15_1_1 : PLift (cBS2 15 1 1 = 7676) := ⟨by decide +kernel⟩
lemma w15_1_1 : cS2 mc 15 1 1 = 7676 := (cBS2_eq 15 1 1).symm.trans wb15_1_1.down
noncomputable def wb15_1_2 : PLift (cBS2 15 1 2 = 5959) := ⟨by decide +kernel⟩
lemma w15_1_2 : cS2 mc 15 1 2 = 5959 := (cBS2_eq 15 1 2).symm.trans wb15_1_2.down
noncomputable def wb15_1_3 : PLift (cBS2 15 1 3 = 4159) := ⟨by decide +kernel⟩
lemma w15_1_3 : cS2 mc 15 1 3 = 4159 := (cBS2_eq 15 1 3).symm.trans wb15_1_3.down
noncomputable def wb15_1_4 : PLift (cBS2 15 1 4 = 2814) := ⟨by decide +kernel⟩
lemma w15_1_4 : cS2 mc 15 1 4 = 2814 := (cBS2_eq 15 1 4).symm.trans wb15_1_4.down
noncomputable def wb15_1_5 : PLift (cBS2 15 1 5 = 1833) := ⟨by decide +kernel⟩
lemma w15_1_5 : cS2 mc 15 1 5 = 1833 := (cBS2_eq 15 1 5).symm.trans wb15_1_5.down
noncomputable def wb15_1_6 : PLift (cBS2 15 1 6 = 1138) := ⟨by decide +kernel⟩
lemma w15_1_6 : cS2 mc 15 1 6 = 1138 := (cBS2_eq 15 1 6).symm.trans wb15_1_6.down
noncomputable def wb15_1_7 : PLift (cBS2 15 1 7 = 663) := ⟨by decide +kernel⟩
lemma w15_1_7 : cS2 mc 15 1 7 = 663 := (cBS2_eq 15 1 7).symm.trans wb15_1_7.down
noncomputable def wb15_1_8 : PLift (cBS2 15 1 8 = 353) := ⟨by decide +kernel⟩
lemma w15_1_8 : cS2 mc 15 1 8 = 353 := (cBS2_eq 15 1 8).symm.trans wb15_1_8.down
noncomputable def wb15_1_9 : PLift (cBS2 15 1 9 = 163) := ⟨by decide +kernel⟩
lemma w15_1_9 : cS2 mc 15 1 9 = 163 := (cBS2_eq 15 1 9).symm.trans wb15_1_9.down
noncomputable def wb15_1_10 : PLift (cBS2 15 1 10 = 57) := ⟨by decide +kernel⟩
lemma w15_1_10 : cS2 mc 15 1 10 = 57 := (cBS2_eq 15 1 10).symm.trans wb15_1_10.down
noncomputable def wb15_1_11 : PLift (cBS2 15 1 11 = 11) := ⟨by decide +kernel⟩
lemma w15_1_11 : cS2 mc 15 1 11 = 11 := (cBS2_eq 15 1 11).symm.trans wb15_1_11.down
noncomputable def wb15_1_12 : PLift (cBS2 15 1 12 = 2) := ⟨by decide +kernel⟩
lemma w15_1_12 : cS2 mc 15 1 12 = 2 := (cBS2_eq 15 1 12).symm.trans wb15_1_12.down
noncomputable def wb15_1_13 : PLift (cBS2 15 1 13 = 0) := ⟨by decide +kernel⟩
lemma w15_1_13 : cS2 mc 15 1 13 = 0 := (cBS2_eq 15 1 13).symm.trans wb15_1_13.down
noncomputable def wb15_1_14 : PLift (cBS2 15 1 14 = 0) := ⟨by decide +kernel⟩
lemma w15_1_14 : cS2 mc 15 1 14 = 0 := (cBS2_eq 15 1 14).symm.trans wb15_1_14.down
noncomputable def wb15_2_0 : PLift (cBS2 15 2 0 = 6884) := ⟨by decide +kernel⟩
lemma w15_2_0 : cS2 mc 15 2 0 = 6884 := (cBS2_eq 15 2 0).symm.trans wb15_2_0.down
noncomputable def wb15_2_1 : PLift (cBS2 15 2 1 = 5415) := ⟨by decide +kernel⟩
lemma w15_2_1 : cS2 mc 15 2 1 = 5415 := (cBS2_eq 15 2 1).symm.trans wb15_2_1.down
noncomputable def wb15_2_2 : PLift (cBS2 15 2 2 = 4159) := ⟨by decide +kernel⟩
lemma w15_2_2 : cS2 mc 15 2 2 = 4159 := (cBS2_eq 15 2 2).symm.trans wb15_2_2.down
noncomputable def wb15_2_3 : PLift (cBS2 15 2 3 = 2814) := ⟨by decide +kernel⟩
lemma w15_2_3 : cS2 mc 15 2 3 = 2814 := (cBS2_eq 15 2 3).symm.trans wb15_2_3.down
noncomputable def wb15_2_4 : PLift (cBS2 15 2 4 = 1833) := ⟨by decide +kernel⟩
lemma w15_2_4 : cS2 mc 15 2 4 = 1833 := (cBS2_eq 15 2 4).symm.trans wb15_2_4.down
noncomputable def wb15_2_5 : PLift (cBS2 15 2 5 = 1138) := ⟨by decide +kernel⟩
lemma w15_2_5 : cS2 mc 15 2 5 = 1138 := (cBS2_eq 15 2 5).symm.trans wb15_2_5.down
noncomputable def wb15_2_6 : PLift (cBS2 15 2 6 = 663) := ⟨by decide +kernel⟩
lemma w15_2_6 : cS2 mc 15 2 6 = 663 := (cBS2_eq 15 2 6).symm.trans wb15_2_6.down
noncomputable def wb15_2_7 : PLift (cBS2 15 2 7 = 353) := ⟨by decide +kernel⟩
lemma w15_2_7 : cS2 mc 15 2 7 = 353 := (cBS2_eq 15 2 7).symm.trans wb15_2_7.down
noncomputable def wb15_2_8 : PLift (cBS2 15 2 8 = 163) := ⟨by decide +kernel⟩
lemma w15_2_8 : cS2 mc 15 2 8 = 163 := (cBS2_eq 15 2 8).symm.trans wb15_2_8.down
noncomputable def wb15_2_9 : PLift (cBS2 15 2 9 = 57) := ⟨by decide +kernel⟩
lemma w15_2_9 : cS2 mc 15 2 9 = 57 := (cBS2_eq 15 2 9).symm.trans wb15_2_9.down
noncomputable def wb15_2_10 : PLift (cBS2 15 2 10 = 11) := ⟨by decide +kernel⟩
lemma w15_2_10 : cS2 mc 15 2 10 = 11 := (cBS2_eq 15 2 10).symm.trans wb15_2_10.down
noncomputable def wb15_2_11 : PLift (cBS2 15 2 11 = 2) := ⟨by decide +kernel⟩
lemma w15_2_11 : cS2 mc 15 2 11 = 2 := (cBS2_eq 15 2 11).symm.trans wb15_2_11.down
noncomputable def wb15_2_12 : PLift (cBS2 15 2 12 = 0) := ⟨by decide +kernel⟩
lemma w15_2_12 : cS2 mc 15 2 12 = 0 := (cBS2_eq 15 2 12).symm.trans wb15_2_12.down
noncomputable def wb15_2_13 : PLift (cBS2 15 2 13 = 0) := ⟨by decide +kernel⟩
lemma w15_2_13 : cS2 mc 15 2 13 = 0 := (cBS2_eq 15 2 13).symm.trans wb15_2_13.down
noncomputable def wb15_3_0 : PLift (cBS2 15 3 0 = 5202) := ⟨by decide +kernel⟩
lemma w15_3_0 : cS2 mc 15 3 0 = 5202 := (cBS2_eq 15 3 0).symm.trans wb15_3_0.down
noncomputable def wb15_3_1 : PLift (cBS2 15 3 1 = 3739) := ⟨by decide +kernel⟩
lemma w15_3_1 : cS2 mc 15 3 1 = 3739 := (cBS2_eq 15 3 1).symm.trans wb15_3_1.down
noncomputable def wb15_3_2 : PLift (cBS2 15 3 2 = 2883) := ⟨by decide +kernel⟩
lemma w15_3_2 : cS2 mc 15 3 2 = 2883 := (cBS2_eq 15 3 2).symm.trans wb15_3_2.down
noncomputable def wb15_3_3 : PLift (cBS2 15 3 3 = 1894) := ⟨by decide +kernel⟩
lemma w15_3_3 : cS2 mc 15 3 3 = 1894 := (cBS2_eq 15 3 3).symm.trans wb15_3_3.down
noncomputable def wb15_3_4 : PLift (cBS2 15 3 4 = 1191) := ⟨by decide +kernel⟩
lemma w15_3_4 : cS2 mc 15 3 4 = 1191 := (cBS2_eq 15 3 4).symm.trans wb15_3_4.down
noncomputable def wb15_3_5 : PLift (cBS2 15 3 5 = 708) := ⟨by decide +kernel⟩
lemma w15_3_5 : cS2 mc 15 3 5 = 708 := (cBS2_eq 15 3 5).symm.trans wb15_3_5.down
noncomputable def wb15_3_6 : PLift (cBS2 15 3 6 = 390) := ⟨by decide +kernel⟩
lemma w15_3_6 : cS2 mc 15 3 6 = 390 := (cBS2_eq 15 3 6).symm.trans wb15_3_6.down
noncomputable def wb15_3_7 : PLift (cBS2 15 3 7 = 192) := ⟨by decide +kernel⟩
lemma w15_3_7 : cS2 mc 15 3 7 = 192 := (cBS2_eq 15 3 7).symm.trans wb15_3_7.down
noncomputable def wb15_3_8 : PLift (cBS2 15 3 8 = 78) := ⟨by decide +kernel⟩
lemma w15_3_8 : cS2 mc 15 3 8 = 78 := (cBS2_eq 15 3 8).symm.trans wb15_3_8.down
noncomputable def wb15_3_9 : PLift (cBS2 15 3 9 = 24) := ⟨by decide +kernel⟩
lemma w15_3_9 : cS2 mc 15 3 9 = 24 := (cBS2_eq 15 3 9).symm.trans wb15_3_9.down
noncomputable def wb15_3_10 : PLift (cBS2 15 3 10 = 7) := ⟨by decide +kernel⟩
lemma w15_3_10 : cS2 mc 15 3 10 = 7 := (cBS2_eq 15 3 10).symm.trans wb15_3_10.down
noncomputable def wb15_3_11 : PLift (cBS2 15 3 11 = 1) := ⟨by decide +kernel⟩
lemma w15_3_11 : cS2 mc 15 3 11 = 1 := (cBS2_eq 15 3 11).symm.trans wb15_3_11.down
noncomputable def wb15_3_12 : PLift (cBS2 15 3 12 = 1) := ⟨by decide +kernel⟩
lemma w15_3_12 : cS2 mc 15 3 12 = 1 := (cBS2_eq 15 3 12).symm.trans wb15_3_12.down
noncomputable def wb15_4_0 : PLift (cBS2 15 4 0 = 3535) := ⟨by decide +kernel⟩
lemma w15_4_0 : cS2 mc 15 4 0 = 3535 := (cBS2_eq 15 4 0).symm.trans wb15_4_0.down
noncomputable def wb15_4_1 : PLift (cBS2 15 4 1 = 2473) := ⟨by decide +kernel⟩
lemma w15_4_1 : cS2 mc 15 4 1 = 2473 := (cBS2_eq 15 4 1).symm.trans wb15_4_1.down
noncomputable def wb15_4_2 : PLift (cBS2 15 4 2 = 1894) := ⟨by decide +kernel⟩
lemma w15_4_2 : cS2 mc 15 4 2 = 1894 := (cBS2_eq 15 4 2).symm.trans wb15_4_2.down
noncomputable def wb15_4_3 : PLift (cBS2 15 4 3 = 1191) := ⟨by decide +kernel⟩
lemma w15_4_3 : cS2 mc 15 4 3 = 1191 := (cBS2_eq 15 4 3).symm.trans wb15_4_3.down
noncomputable def wb15_4_4 : PLift (cBS2 15 4 4 = 708) := ⟨by decide +kernel⟩
lemma w15_4_4 : cS2 mc 15 4 4 = 708 := (cBS2_eq 15 4 4).symm.trans wb15_4_4.down
noncomputable def wb15_4_5 : PLift (cBS2 15 4 5 = 390) := ⟨by decide +kernel⟩
lemma w15_4_5 : cS2 mc 15 4 5 = 390 := (cBS2_eq 15 4 5).symm.trans wb15_4_5.down
noncomputable def wb15_4_6 : PLift (cBS2 15 4 6 = 192) := ⟨by decide +kernel⟩
lemma w15_4_6 : cS2 mc 15 4 6 = 192 := (cBS2_eq 15 4 6).symm.trans wb15_4_6.down
noncomputable def wb15_4_7 : PLift (cBS2 15 4 7 = 78) := ⟨by decide +kernel⟩
lemma w15_4_7 : cS2 mc 15 4 7 = 78 := (cBS2_eq 15 4 7).symm.trans wb15_4_7.down
noncomputable def wb15_4_8 : PLift (cBS2 15 4 8 = 24) := ⟨by decide +kernel⟩
lemma w15_4_8 : cS2 mc 15 4 8 = 24 := (cBS2_eq 15 4 8).symm.trans wb15_4_8.down
noncomputable def wb15_4_9 : PLift (cBS2 15 4 9 = 7) := ⟨by decide +kernel⟩
lemma w15_4_9 : cS2 mc 15 4 9 = 7 := (cBS2_eq 15 4 9).symm.trans wb15_4_9.down
noncomputable def wb15_4_10 : PLift (cBS2 15 4 10 = 1) := ⟨by decide +kernel⟩
lemma w15_4_10 : cS2 mc 15 4 10 = 1 := (cBS2_eq 15 4 10).symm.trans wb15_4_10.down
noncomputable def wb15_4_11 : PLift (cBS2 15 4 11 = 1) := ⟨by decide +kernel⟩
lemma w15_4_11 : cS2 mc 15 4 11 = 1 := (cBS2_eq 15 4 11).symm.trans wb15_4_11.down
noncomputable def wb15_5_0 : PLift (cBS2 15 5 0 = 2311) := ⟨by decide +kernel⟩
lemma w15_5_0 : cS2 mc 15 5 0 = 2311 := (cBS2_eq 15 5 0).symm.trans wb15_5_0.down
noncomputable def wb15_5_1 : PLift (cBS2 15 5 1 = 1563) := ⟨by decide +kernel⟩
lemma w15_5_1 : cS2 mc 15 5 1 = 1563 := (cBS2_eq 15 5 1).symm.trans wb15_5_1.down
noncomputable def wb15_5_2 : PLift (cBS2 15 5 2 = 1191) := ⟨by decide +kernel⟩
lemma w15_5_2 : cS2 mc 15 5 2 = 1191 := (cBS2_eq 15 5 2).symm.trans wb15_5_2.down
noncomputable def wb15_5_3 : PLift (cBS2 15 5 3 = 708) := ⟨by decide +kernel⟩
lemma w15_5_3 : cS2 mc 15 5 3 = 708 := (cBS2_eq 15 5 3).symm.trans wb15_5_3.down
noncomputable def wb15_5_4 : PLift (cBS2 15 5 4 = 390) := ⟨by decide +kernel⟩
lemma w15_5_4 : cS2 mc 15 5 4 = 390 := (cBS2_eq 15 5 4).symm.trans wb15_5_4.down
noncomputable def wb15_5_5 : PLift (cBS2 15 5 5 = 192) := ⟨by decide +kernel⟩
lemma w15_5_5 : cS2 mc 15 5 5 = 192 := (cBS2_eq 15 5 5).symm.trans wb15_5_5.down
noncomputable def wb15_5_6 : PLift (cBS2 15 5 6 = 78) := ⟨by decide +kernel⟩
lemma w15_5_6 : cS2 mc 15 5 6 = 78 := (cBS2_eq 15 5 6).symm.trans wb15_5_6.down
noncomputable def wb15_5_7 : PLift (cBS2 15 5 7 = 24) := ⟨by decide +kernel⟩
lemma w15_5_7 : cS2 mc 15 5 7 = 24 := (cBS2_eq 15 5 7).symm.trans wb15_5_7.down
noncomputable def wb15_5_8 : PLift (cBS2 15 5 8 = 7) := ⟨by decide +kernel⟩
lemma w15_5_8 : cS2 mc 15 5 8 = 7 := (cBS2_eq 15 5 8).symm.trans wb15_5_8.down
noncomputable def wb15_5_9 : PLift (cBS2 15 5 9 = 1) := ⟨by decide +kernel⟩
lemma w15_5_9 : cS2 mc 15 5 9 = 1 := (cBS2_eq 15 5 9).symm.trans wb15_5_9.down
noncomputable def wb15_5_10 : PLift (cBS2 15 5 10 = 1) := ⟨by decide +kernel⟩
lemma w15_5_10 : cS2 mc 15 5 10 = 1 := (cBS2_eq 15 5 10).symm.trans wb15_5_10.down
noncomputable def wb15_6_0 : PLift (cBS2 15 6 0 = 1439) := ⟨by decide +kernel⟩
lemma w15_6_0 : cS2 mc 15 6 0 = 1439 := (cBS2_eq 15 6 0).symm.trans wb15_6_0.down
noncomputable def wb15_6_1 : PLift (cBS2 15 6 1 = 931) := ⟨by decide +kernel⟩
lemma w15_6_1 : cS2 mc 15 6 1 = 931 := (cBS2_eq 15 6 1).symm.trans wb15_6_1.down
noncomputable def wb15_6_2 : PLift (cBS2 15 6 2 = 708) := ⟨by decide +kernel⟩
lemma w15_6_2 : cS2 mc 15 6 2 = 708 := (cBS2_eq 15 6 2).symm.trans wb15_6_2.down
noncomputable def wb15_6_3 : PLift (cBS2 15 6 3 = 390) := ⟨by decide +kernel⟩
lemma w15_6_3 : cS2 mc 15 6 3 = 390 := (cBS2_eq 15 6 3).symm.trans wb15_6_3.down
noncomputable def wb15_6_4 : PLift (cBS2 15 6 4 = 192) := ⟨by decide +kernel⟩
lemma w15_6_4 : cS2 mc 15 6 4 = 192 := (cBS2_eq 15 6 4).symm.trans wb15_6_4.down
noncomputable def wb15_6_5 : PLift (cBS2 15 6 5 = 78) := ⟨by decide +kernel⟩
lemma w15_6_5 : cS2 mc 15 6 5 = 78 := (cBS2_eq 15 6 5).symm.trans wb15_6_5.down
noncomputable def wb15_6_6 : PLift (cBS2 15 6 6 = 24) := ⟨by decide +kernel⟩
lemma w15_6_6 : cS2 mc 15 6 6 = 24 := (cBS2_eq 15 6 6).symm.trans wb15_6_6.down
noncomputable def wb15_6_7 : PLift (cBS2 15 6 7 = 7) := ⟨by decide +kernel⟩
lemma w15_6_7 : cS2 mc 15 6 7 = 7 := (cBS2_eq 15 6 7).symm.trans wb15_6_7.down
noncomputable def wb15_6_8 : PLift (cBS2 15 6 8 = 1) := ⟨by decide +kernel⟩
lemma w15_6_8 : cS2 mc 15 6 8 = 1 := (cBS2_eq 15 6 8).symm.trans wb15_6_8.down
noncomputable def wb15_6_9 : PLift (cBS2 15 6 9 = 1) := ⟨by decide +kernel⟩
lemma w15_6_9 : cS2 mc 15 6 9 = 1 := (cBS2_eq 15 6 9).symm.trans wb15_6_9.down
noncomputable def wb15_7_0 : PLift (cBS2 15 7 0 = 841) := ⟨by decide +kernel⟩
lemma w15_7_0 : cS2 mc 15 7 0 = 841 := (cBS2_eq 15 7 0).symm.trans wb15_7_0.down
noncomputable def wb15_7_1 : PLift (cBS2 15 7 1 = 511) := ⟨by decide +kernel⟩
lemma w15_7_1 : cS2 mc 15 7 1 = 511 := (cBS2_eq 15 7 1).symm.trans wb15_7_1.down
noncomputable def wb15_7_2 : PLift (cBS2 15 7 2 = 390) := ⟨by decide +kernel⟩
lemma w15_7_2 : cS2 mc 15 7 2 = 390 := (cBS2_eq 15 7 2).symm.trans wb15_7_2.down
noncomputable def wb15_7_3 : PLift (cBS2 15 7 3 = 192) := ⟨by decide +kernel⟩
lemma w15_7_3 : cS2 mc 15 7 3 = 192 := (cBS2_eq 15 7 3).symm.trans wb15_7_3.down
noncomputable def wb15_7_4 : PLift (cBS2 15 7 4 = 78) := ⟨by decide +kernel⟩
lemma w15_7_4 : cS2 mc 15 7 4 = 78 := (cBS2_eq 15 7 4).symm.trans wb15_7_4.down
noncomputable def wb15_7_5 : PLift (cBS2 15 7 5 = 24) := ⟨by decide +kernel⟩
lemma w15_7_5 : cS2 mc 15 7 5 = 24 := (cBS2_eq 15 7 5).symm.trans wb15_7_5.down
noncomputable def wb15_7_6 : PLift (cBS2 15 7 6 = 7) := ⟨by decide +kernel⟩
lemma w15_7_6 : cS2 mc 15 7 6 = 7 := (cBS2_eq 15 7 6).symm.trans wb15_7_6.down
noncomputable def wb15_7_7 : PLift (cBS2 15 7 7 = 1) := ⟨by decide +kernel⟩
lemma w15_7_7 : cS2 mc 15 7 7 = 1 := (cBS2_eq 15 7 7).symm.trans wb15_7_7.down
noncomputable def wb15_7_8 : PLift (cBS2 15 7 8 = 1) := ⟨by decide +kernel⟩
lemma w15_7_8 : cS2 mc 15 7 8 = 1 := (cBS2_eq 15 7 8).symm.trans wb15_7_8.down
noncomputable def wb15_8_0 : PLift (cBS2 15 8 0 = 451) := ⟨by decide +kernel⟩
lemma w15_8_0 : cS2 mc 15 8 0 = 451 := (cBS2_eq 15 8 0).symm.trans wb15_8_0.down
noncomputable def wb15_8_1 : PLift (cBS2 15 8 1 = 248) := ⟨by decide +kernel⟩
lemma w15_8_1 : cS2 mc 15 8 1 = 248 := (cBS2_eq 15 8 1).symm.trans wb15_8_1.down
noncomputable def wb15_8_2 : PLift (cBS2 15 8 2 = 192) := ⟨by decide +kernel⟩
lemma w15_8_2 : cS2 mc 15 8 2 = 192 := (cBS2_eq 15 8 2).symm.trans wb15_8_2.down
noncomputable def wb15_8_3 : PLift (cBS2 15 8 3 = 78) := ⟨by decide +kernel⟩
lemma w15_8_3 : cS2 mc 15 8 3 = 78 := (cBS2_eq 15 8 3).symm.trans wb15_8_3.down
noncomputable def wb15_8_4 : PLift (cBS2 15 8 4 = 24) := ⟨by decide +kernel⟩
lemma w15_8_4 : cS2 mc 15 8 4 = 24 := (cBS2_eq 15 8 4).symm.trans wb15_8_4.down
noncomputable def wb15_8_5 : PLift (cBS2 15 8 5 = 7) := ⟨by decide +kernel⟩
lemma w15_8_5 : cS2 mc 15 8 5 = 7 := (cBS2_eq 15 8 5).symm.trans wb15_8_5.down
noncomputable def wb15_8_6 : PLift (cBS2 15 8 6 = 1) := ⟨by decide +kernel⟩
lemma w15_8_6 : cS2 mc 15 8 6 = 1 := (cBS2_eq 15 8 6).symm.trans wb15_8_6.down
noncomputable def wb15_8_7 : PLift (cBS2 15 8 7 = 1) := ⟨by decide +kernel⟩
lemma w15_8_7 : cS2 mc 15 8 7 = 1 := (cBS2_eq 15 8 7).symm.trans wb15_8_7.down
noncomputable def wb15_9_0 : PLift (cBS2 15 9 0 = 214) := ⟨by decide +kernel⟩
lemma w15_9_0 : cS2 mc 15 9 0 = 214 := (cBS2_eq 15 9 0).symm.trans wb15_9_0.down
noncomputable def wb15_9_1 : PLift (cBS2 15 9 1 = 97) := ⟨by decide +kernel⟩
lemma w15_9_1 : cS2 mc 15 9 1 = 97 := (cBS2_eq 15 9 1).symm.trans wb15_9_1.down
noncomputable def wb15_9_2 : PLift (cBS2 15 9 2 = 78) := ⟨by decide +kernel⟩
lemma w15_9_2 : cS2 mc 15 9 2 = 78 := (cBS2_eq 15 9 2).symm.trans wb15_9_2.down
noncomputable def wb15_9_3 : PLift (cBS2 15 9 3 = 24) := ⟨by decide +kernel⟩
lemma w15_9_3 : cS2 mc 15 9 3 = 24 := (cBS2_eq 15 9 3).symm.trans wb15_9_3.down
noncomputable def wb15_9_4 : PLift (cBS2 15 9 4 = 7) := ⟨by decide +kernel⟩
lemma w15_9_4 : cS2 mc 15 9 4 = 7 := (cBS2_eq 15 9 4).symm.trans wb15_9_4.down
noncomputable def wb15_9_5 : PLift (cBS2 15 9 5 = 1) := ⟨by decide +kernel⟩
lemma w15_9_5 : cS2 mc 15 9 5 = 1 := (cBS2_eq 15 9 5).symm.trans wb15_9_5.down
noncomputable def wb15_9_6 : PLift (cBS2 15 9 6 = 1) := ⟨by decide +kernel⟩
lemma w15_9_6 : cS2 mc 15 9 6 = 1 := (cBS2_eq 15 9 6).symm.trans wb15_9_6.down
noncomputable def wb15_10_0 : PLift (cBS2 15 10 0 = 85) := ⟨by decide +kernel⟩
lemma w15_10_0 : cS2 mc 15 10 0 = 85 := (cBS2_eq 15 10 0).symm.trans wb15_10_0.down
noncomputable def wb15_10_1 : PLift (cBS2 15 10 1 = 22) := ⟨by decide +kernel⟩
lemma w15_10_1 : cS2 mc 15 10 1 = 22 := (cBS2_eq 15 10 1).symm.trans wb15_10_1.down
noncomputable def wb15_10_2 : PLift (cBS2 15 10 2 = 24) := ⟨by decide +kernel⟩
lemma w15_10_2 : cS2 mc 15 10 2 = 24 := (cBS2_eq 15 10 2).symm.trans wb15_10_2.down
noncomputable def wb15_10_3 : PLift (cBS2 15 10 3 = 7) := ⟨by decide +kernel⟩
lemma w15_10_3 : cS2 mc 15 10 3 = 7 := (cBS2_eq 15 10 3).symm.trans wb15_10_3.down
noncomputable def wb15_10_4 : PLift (cBS2 15 10 4 = 1) := ⟨by decide +kernel⟩
lemma w15_10_4 : cS2 mc 15 10 4 = 1 := (cBS2_eq 15 10 4).symm.trans wb15_10_4.down
noncomputable def wb15_10_5 : PLift (cBS2 15 10 5 = 1) := ⟨by decide +kernel⟩
lemma w15_10_5 : cS2 mc 15 10 5 = 1 := (cBS2_eq 15 10 5).symm.trans wb15_10_5.down
noncomputable def wb15_11_0 : PLift (cBS2 15 11 0 = 32) := ⟨by decide +kernel⟩
lemma w15_11_0 : cS2 mc 15 11 0 = 32 := (cBS2_eq 15 11 0).symm.trans wb15_11_0.down
noncomputable def wb15_11_1 : PLift (cBS2 15 11 1 = 2) := ⟨by decide +kernel⟩
lemma w15_11_1 : cS2 mc 15 11 1 = 2 := (cBS2_eq 15 11 1).symm.trans wb15_11_1.down
noncomputable def wb15_11_2 : PLift (cBS2 15 11 2 = 7) := ⟨by decide +kernel⟩
lemma w15_11_2 : cS2 mc 15 11 2 = 7 := (cBS2_eq 15 11 2).symm.trans wb15_11_2.down
noncomputable def wb15_11_3 : PLift (cBS2 15 11 3 = 1) := ⟨by decide +kernel⟩
lemma w15_11_3 : cS2 mc 15 11 3 = 1 := (cBS2_eq 15 11 3).symm.trans wb15_11_3.down
noncomputable def wb15_11_4 : PLift (cBS2 15 11 4 = 1) := ⟨by decide +kernel⟩
lemma w15_11_4 : cS2 mc 15 11 4 = 1 := (cBS2_eq 15 11 4).symm.trans wb15_11_4.down
noncomputable def wb15_12_0 : PLift (cBS2 15 12 0 = 11) := ⟨by decide +kernel⟩
lemma w15_12_0 : cS2 mc 15 12 0 = 11 := (cBS2_eq 15 12 0).symm.trans wb15_12_0.down
noncomputable def wb15_12_1 : PLift (cBS2 15 12 1 = 0) := ⟨by decide +kernel⟩
lemma w15_12_1 : cS2 mc 15 12 1 = 0 := (cBS2_eq 15 12 1).symm.trans wb15_12_1.down
noncomputable def wb15_12_2 : PLift (cBS2 15 12 2 = 1) := ⟨by decide +kernel⟩
lemma w15_12_2 : cS2 mc 15 12 2 = 1 := (cBS2_eq 15 12 2).symm.trans wb15_12_2.down
noncomputable def wb15_12_3 : PLift (cBS2 15 12 3 = 1) := ⟨by decide +kernel⟩
lemma w15_12_3 : cS2 mc 15 12 3 = 1 := (cBS2_eq 15 12 3).symm.trans wb15_12_3.down
noncomputable def wb15_13_0 : PLift (cBS2 15 13 0 = 6) := ⟨by decide +kernel⟩
lemma w15_13_0 : cS2 mc 15 13 0 = 6 := (cBS2_eq 15 13 0).symm.trans wb15_13_0.down
noncomputable def wb15_13_1 : PLift (cBS2 15 13 1 = 0) := ⟨by decide +kernel⟩
lemma w15_13_1 : cS2 mc 15 13 1 = 0 := (cBS2_eq 15 13 1).symm.trans wb15_13_1.down
noncomputable def wb15_13_2 : PLift (cBS2 15 13 2 = 1) := ⟨by decide +kernel⟩
lemma w15_13_2 : cS2 mc 15 13 2 = 1 := (cBS2_eq 15 13 2).symm.trans wb15_13_2.down
noncomputable def wb15_14_0 : PLift (cBS2 15 14 0 = 0) := ⟨by decide +kernel⟩
lemma w15_14_0 : cS2 mc 15 14 0 = 0 := (cBS2_eq 15 14 0).symm.trans wb15_14_0.down
noncomputable def wb15_14_1 : PLift (cBS2 15 14 1 = 0) := ⟨by decide +kernel⟩
lemma w15_14_1 : cS2 mc 15 14 1 = 0 := (cBS2_eq 15 14 1).symm.trans wb15_14_1.down
noncomputable def wb15_15_0 : PLift (cBS2 15 15 0 = 1) := ⟨by decide +kernel⟩
lemma w15_15_0 : cS2 mc 15 15 0 = 1 := (cBS2_eq 15 15 0).symm.trans wb15_15_0.down
lemma w15_0 : cS1 mc 15 0 = 39338 := by
  simp [cS1, Finset.sum_range_succ, w15_0_0, w15_0_1, w15_0_2, w15_0_3, w15_0_4, w15_0_5, w15_0_6,
    w15_0_7, w15_0_8, w15_0_9, w15_0_10, w15_0_11, w15_0_12, w15_0_13, w15_0_14, w15_0_15]
lemma w15_1 : cS1 mc 15 1 = 34498 := by
  simp [cS1, Finset.sum_range_succ, w15_1_0, w15_1_1, w15_1_2, w15_1_3, w15_1_4, w15_1_5, w15_1_6,
    w15_1_7, w15_1_8, w15_1_9, w15_1_10, w15_1_11, w15_1_12, w15_1_13, w15_1_14]
lemma w15_2 : cS1 mc 15 2 = 23492 := by
  simp [cS1, Finset.sum_range_succ, w15_2_0, w15_2_1, w15_2_2, w15_2_3, w15_2_4, w15_2_5, w15_2_6,
    w15_2_7, w15_2_8, w15_2_9, w15_2_10, w15_2_11, w15_2_12, w15_2_13]
lemma w15_3 : cS1 mc 15 3 = 16310 := by
  simp [cS1, Finset.sum_range_succ, w15_3_0, w15_3_1, w15_3_2, w15_3_3, w15_3_4, w15_3_5, w15_3_6,
    w15_3_7, w15_3_8, w15_3_9, w15_3_10, w15_3_11, w15_3_12]
lemma w15_4 : cS1 mc 15 4 = 10494 := by
  simp [cS1, Finset.sum_range_succ, w15_4_0, w15_4_1, w15_4_2, w15_4_3, w15_4_4, w15_4_5, w15_4_6,
    w15_4_7, w15_4_8, w15_4_9, w15_4_10, w15_4_11]
lemma w15_5 : cS1 mc 15 5 = 6466 := by
  simp [cS1, Finset.sum_range_succ, w15_5_0, w15_5_1, w15_5_2, w15_5_3, w15_5_4, w15_5_5, w15_5_6,
    w15_5_7, w15_5_8, w15_5_9, w15_5_10]
lemma w15_6 : cS1 mc 15 6 = 3771 := by
  simp [cS1, Finset.sum_range_succ, w15_6_0, w15_6_1, w15_6_2, w15_6_3, w15_6_4, w15_6_5, w15_6_6,
    w15_6_7, w15_6_8, w15_6_9]
lemma w15_7 : cS1 mc 15 7 = 2045 := by
  simp [cS1, Finset.sum_range_succ, w15_7_0, w15_7_1, w15_7_2, w15_7_3, w15_7_4, w15_7_5, w15_7_6,
    w15_7_7, w15_7_8]
lemma w15_8 : cS1 mc 15 8 = 1002 := by
  simp [cS1, Finset.sum_range_succ, w15_8_0, w15_8_1, w15_8_2, w15_8_3, w15_8_4, w15_8_5, w15_8_6,
    w15_8_7]
lemma w15_9 : cS1 mc 15 9 = 422 := by
  simp [cS1, Finset.sum_range_succ, w15_9_0, w15_9_1, w15_9_2, w15_9_3, w15_9_4, w15_9_5, w15_9_6]
lemma w15_10 : cS1 mc 15 10 = 140 := by
  simp [cS1, Finset.sum_range_succ, w15_10_0, w15_10_1, w15_10_2, w15_10_3, w15_10_4, w15_10_5]
lemma w15_11 : cS1 mc 15 11 = 43 := by
  simp [cS1, Finset.sum_range_succ, w15_11_0, w15_11_1, w15_11_2, w15_11_3, w15_11_4]
lemma w15_12 : cS1 mc 15 12 = 13 := by
  simp [cS1, Finset.sum_range_succ, w15_12_0, w15_12_1, w15_12_2, w15_12_3]
lemma w15_13 : cS1 mc 15 13 = 7 := by
  simp [cS1, Finset.sum_range_succ, w15_13_0, w15_13_1, w15_13_2]
lemma w15_14 : cS1 mc 15 14 = 0 := by
  simp [cS1, Finset.sum_range_succ, w15_14_0, w15_14_1]
lemma w15_15 : cS1 mc 15 15 = 1 := by
  simp [cS1, w15_15_0]
lemma w15 : cF mc 15 = 138042 := by
  simp [cF, Finset.sum_range_succ, w15_0, w15_1, w15_2, w15_3, w15_4, w15_5, w15_6, w15_7, w15_8,
    w15_9, w15_10, w15_11, w15_12, w15_13, w15_14, w15_15]
noncomputable def wb16_0_0 : PLift (cBS2 16 0 0 = 12273) := ⟨by decide +kernel⟩
lemma w16_0_0 : cS2 mc 16 0 0 = 12273 := (cBS2_eq 16 0 0).symm.trans wb16_0_0.down
noncomputable def wb16_0_1 : PLift (cBS2 16 0 1 = 13252) := ⟨by decide +kernel⟩
lemma w16_0_1 : cS2 mc 16 0 1 = 13252 := (cBS2_eq 16 0 1).symm.trans wb16_0_1.down
noncomputable def wb16_0_2 : PLift (cBS2 16 0 2 = 10087) := ⟨by decide +kernel⟩
lemma w16_0_2 : cS2 mc 16 0 2 = 10087 := (cBS2_eq 16 0 2).symm.trans wb16_0_2.down
noncomputable def wb16_0_3 : PLift (cBS2 16 0 3 = 7242) := ⟨by decide +kernel⟩
lemma w16_0_3 : cS2 mc 16 0 3 = 7242 := (cBS2_eq 16 0 3).symm.trans wb16_0_3.down
noncomputable def wb16_0_4 : PLift (cBS2 16 0 4 = 5061) := ⟨by decide +kernel⟩
lemma w16_0_4 : cS2 mc 16 0 4 = 5061 := (cBS2_eq 16 0 4).symm.trans wb16_0_4.down
noncomputable def wb16_0_5 : PLift (cBS2 16 0 5 = 3424) := ⟨by decide +kernel⟩
lemma w16_0_5 : cS2 mc 16 0 5 = 3424 := (cBS2_eq 16 0 5).symm.trans wb16_0_5.down
noncomputable def wb16_0_6 : PLift (cBS2 16 0 6 = 2226) := ⟨by decide +kernel⟩
lemma w16_0_6 : cS2 mc 16 0 6 = 2226 := (cBS2_eq 16 0 6).symm.trans wb16_0_6.down
noncomputable def wb16_0_7 : PLift (cBS2 16 0 7 = 1376) := ⟨by decide +kernel⟩
lemma w16_0_7 : cS2 mc 16 0 7 = 1376 := (cBS2_eq 16 0 7).symm.trans wb16_0_7.down
noncomputable def wb16_0_8 : PLift (cBS2 16 0 8 = 796) := ⟨by decide +kernel⟩
lemma w16_0_8 : cS2 mc 16 0 8 = 796 := (cBS2_eq 16 0 8).symm.trans wb16_0_8.down
noncomputable def wb16_0_9 : PLift (cBS2 16 0 9 = 420) := ⟨by decide +kernel⟩
lemma w16_0_9 : cS2 mc 16 0 9 = 420 := (cBS2_eq 16 0 9).symm.trans wb16_0_9.down
noncomputable def wb16_0_10 : PLift (cBS2 16 0 10 = 193) := ⟨by decide +kernel⟩
lemma w16_0_10 : cS2 mc 16 0 10 = 193 := (cBS2_eq 16 0 10).symm.trans wb16_0_10.down
noncomputable def wb16_0_11 : PLift (cBS2 16 0 11 = 70) := ⟨by decide +kernel⟩
lemma w16_0_11 : cS2 mc 16 0 11 = 70 := (cBS2_eq 16 0 11).symm.trans wb16_0_11.down
noncomputable def wb16_0_12 : PLift (cBS2 16 0 12 = 15) := ⟨by decide +kernel⟩
lemma w16_0_12 : cS2 mc 16 0 12 = 15 := (cBS2_eq 16 0 12).symm.trans wb16_0_12.down
noncomputable def wb16_0_13 : PLift (cBS2 16 0 13 = 0) := ⟨by decide +kernel⟩
lemma w16_0_13 : cS2 mc 16 0 13 = 0 := (cBS2_eq 16 0 13).symm.trans wb16_0_13.down
noncomputable def wb16_0_14 : PLift (cBS2 16 0 14 = 0) := ⟨by decide +kernel⟩
lemma w16_0_14 : cS2 mc 16 0 14 = 0 := (cBS2_eq 16 0 14).symm.trans wb16_0_14.down
noncomputable def wb16_0_15 : PLift (cBS2 16 0 15 = 0) := ⟨by decide +kernel⟩
lemma w16_0_15 : cS2 mc 16 0 15 = 0 := (cBS2_eq 16 0 15).symm.trans wb16_0_15.down
noncomputable def wb16_0_16 : PLift (cBS2 16 0 16 = 0) := ⟨by decide +kernel⟩
lemma w16_0_16 : cS2 mc 16 0 16 = 0 := (cBS2_eq 16 0 16).symm.trans wb16_0_16.down
noncomputable def wb16_1_0 : PLift (cBS2 16 1 0 = 13252) := ⟨by decide +kernel⟩
lemma w16_1_0 : cS2 mc 16 1 0 = 13252 := (cBS2_eq 16 1 0).symm.trans wb16_1_0.down
noncomputable def wb16_1_1 : PLift (cBS2 16 1 1 = 10609) := ⟨by decide +kernel⟩
lemma w16_1_1 : cS2 mc 16 1 1 = 10609 := (cBS2_eq 16 1 1).symm.trans wb16_1_1.down
noncomputable def wb16_1_2 : PLift (cBS2 16 1 2 = 8319) := ⟨by decide +kernel⟩
lemma w16_1_2 : cS2 mc 16 1 2 = 8319 := (cBS2_eq 16 1 2).symm.trans wb16_1_2.down
noncomputable def wb16_1_3 : PLift (cBS2 16 1 3 = 5959) := ⟨by decide +kernel⟩
lemma w16_1_3 : cS2 mc 16 1 3 = 5959 := (cBS2_eq 16 1 3).symm.trans wb16_1_3.down
noncomputable def wb16_1_4 : PLift (cBS2 16 1 4 = 4159) := ⟨by decide +kernel⟩
lemma w16_1_4 : cS2 mc 16 1 4 = 4159 := (cBS2_eq 16 1 4).symm.trans wb16_1_4.down
noncomputable def wb16_1_5 : PLift (cBS2 16 1 5 = 2814) := ⟨by decide +kernel⟩
lemma w16_1_5 : cS2 mc 16 1 5 = 2814 := (cBS2_eq 16 1 5).symm.trans wb16_1_5.down
noncomputable def wb16_1_6 : PLift (cBS2 16 1 6 = 1833) := ⟨by decide +kernel⟩
lemma w16_1_6 : cS2 mc 16 1 6 = 1833 := (cBS2_eq 16 1 6).symm.trans wb16_1_6.down
noncomputable def wb16_1_7 : PLift (cBS2 16 1 7 = 1138) := ⟨by decide +kernel⟩
lemma w16_1_7 : cS2 mc 16 1 7 = 1138 := (cBS2_eq 16 1 7).symm.trans wb16_1_7.down
noncomputable def wb16_1_8 : PLift (cBS2 16 1 8 = 663) := ⟨by decide +kernel⟩
lemma w16_1_8 : cS2 mc 16 1 8 = 663 := (cBS2_eq 16 1 8).symm.trans wb16_1_8.down
noncomputable def wb16_1_9 : PLift (cBS2 16 1 9 = 353) := ⟨by decide +kernel⟩
lemma w16_1_9 : cS2 mc 16 1 9 = 353 := (cBS2_eq 16 1 9).symm.trans wb16_1_9.down
noncomputable def wb16_1_10 : PLift (cBS2 16 1 10 = 163) := ⟨by decide +kernel⟩
lemma w16_1_10 : cS2 mc 16 1 10 = 163 := (cBS2_eq 16 1 10).symm.trans wb16_1_10.down
noncomputable def wb16_1_11 : PLift (cBS2 16 1 11 = 57) := ⟨by decide +kernel⟩
lemma w16_1_11 : cS2 mc 16 1 11 = 57 := (cBS2_eq 16 1 11).symm.trans wb16_1_11.down
noncomputable def wb16_1_12 : PLift (cBS2 16 1 12 = 11) := ⟨by decide +kernel⟩
lemma w16_1_12 : cS2 mc 16 1 12 = 11 := (cBS2_eq 16 1 12).symm.trans wb16_1_12.down
noncomputable def wb16_1_13 : PLift (cBS2 16 1 13 = 2) := ⟨by decide +kernel⟩
lemma w16_1_13 : cS2 mc 16 1 13 = 2 := (cBS2_eq 16 1 13).symm.trans wb16_1_13.down
noncomputable def wb16_1_14 : PLift (cBS2 16 1 14 = 0) := ⟨by decide +kernel⟩
lemma w16_1_14 : cS2 mc 16 1 14 = 0 := (cBS2_eq 16 1 14).symm.trans wb16_1_14.down
noncomputable def wb16_1_15 : PLift (cBS2 16 1 15 = 0) := ⟨by decide +kernel⟩
lemma w16_1_15 : cS2 mc 16 1 15 = 0 := (cBS2_eq 16 1 15).symm.trans wb16_1_15.down
noncomputable def wb16_2_0 : PLift (cBS2 16 2 0 = 9670) := ⟨by decide +kernel⟩
lemma w16_2_0 : cS2 mc 16 2 0 = 9670 := (cBS2_eq 16 2 0).symm.trans wb16_2_0.down
noncomputable def wb16_2_1 : PLift (cBS2 16 2 1 = 7676) := ⟨by decide +kernel⟩
lemma w16_2_1 : cS2 mc 16 2 1 = 7676 := (cBS2_eq 16 2 1).symm.trans wb16_2_1.down
noncomputable def wb16_2_2 : PLift (cBS2 16 2 2 = 5959) := ⟨by decide +kernel⟩
lemma w16_2_2 : cS2 mc 16 2 2 = 5959 := (cBS2_eq 16 2 2).symm.trans wb16_2_2.down
noncomputable def wb16_2_3 : PLift (cBS2 16 2 3 = 4159) := ⟨by decide +kernel⟩
lemma w16_2_3 : cS2 mc 16 2 3 = 4159 := (cBS2_eq 16 2 3).symm.trans wb16_2_3.down
noncomputable def wb16_2_4 : PLift (cBS2 16 2 4 = 2814) := ⟨by decide +kernel⟩
lemma w16_2_4 : cS2 mc 16 2 4 = 2814 := (cBS2_eq 16 2 4).symm.trans wb16_2_4.down
noncomputable def wb16_2_5 : PLift (cBS2 16 2 5 = 1833) := ⟨by decide +kernel⟩
lemma w16_2_5 : cS2 mc 16 2 5 = 1833 := (cBS2_eq 16 2 5).symm.trans wb16_2_5.down
noncomputable def wb16_2_6 : PLift (cBS2 16 2 6 = 1138) := ⟨by decide +kernel⟩
lemma w16_2_6 : cS2 mc 16 2 6 = 1138 := (cBS2_eq 16 2 6).symm.trans wb16_2_6.down
noncomputable def wb16_2_7 : PLift (cBS2 16 2 7 = 663) := ⟨by decide +kernel⟩
lemma w16_2_7 : cS2 mc 16 2 7 = 663 := (cBS2_eq 16 2 7).symm.trans wb16_2_7.down
noncomputable def wb16_2_8 : PLift (cBS2 16 2 8 = 353) := ⟨by decide +kernel⟩
lemma w16_2_8 : cS2 mc 16 2 8 = 353 := (cBS2_eq 16 2 8).symm.trans wb16_2_8.down
noncomputable def wb16_2_9 : PLift (cBS2 16 2 9 = 163) := ⟨by decide +kernel⟩
lemma w16_2_9 : cS2 mc 16 2 9 = 163 := (cBS2_eq 16 2 9).symm.trans wb16_2_9.down
noncomputable def wb16_2_10 : PLift (cBS2 16 2 10 = 57) := ⟨by decide +kernel⟩
lemma w16_2_10 : cS2 mc 16 2 10 = 57 := (cBS2_eq 16 2 10).symm.trans wb16_2_10.down
noncomputable def wb16_2_11 : PLift (cBS2 16 2 11 = 11) := ⟨by decide +kernel⟩
lemma w16_2_11 : cS2 mc 16 2 11 = 11 := (cBS2_eq 16 2 11).symm.trans wb16_2_11.down
noncomputable def wb16_2_12 : PLift (cBS2 16 2 12 = 2) := ⟨by decide +kernel⟩
lemma w16_2_12 : cS2 mc 16 2 12 = 2 := (cBS2_eq 16 2 12).symm.trans wb16_2_12.down
noncomputable def wb16_2_13 : PLift (cBS2 16 2 13 = 0) := ⟨by decide +kernel⟩
lemma w16_2_13 : cS2 mc 16 2 13 = 0 := (cBS2_eq 16 2 13).symm.trans wb16_2_13.down
noncomputable def wb16_2_14 : PLift (cBS2 16 2 14 = 0) := ⟨by decide +kernel⟩
lemma w16_2_14 : cS2 mc 16 2 14 = 0 := (cBS2_eq 16 2 14).symm.trans wb16_2_14.down
noncomputable def wb16_3_0 : PLift (cBS2 16 3 0 = 7417) := ⟨by decide +kernel⟩
lemma w16_3_0 : cS2 mc 16 3 0 = 7417 := (cBS2_eq 16 3 0).symm.trans wb16_3_0.down
noncomputable def wb16_3_1 : PLift (cBS2 16 3 1 = 5452) := ⟨by decide +kernel⟩
lemma w16_3_1 : cS2 mc 16 3 1 = 5452 := (cBS2_eq 16 3 1).symm.trans wb16_3_1.down
noncomputable def wb16_3_2 : PLift (cBS2 16 3 2 = 4236) := ⟨by decide +kernel⟩
lemma w16_3_2 : cS2 mc 16 3 2 = 4236 := (cBS2_eq 16 3 2).symm.trans wb16_3_2.down
noncomputable def wb16_3_3 : PLift (cBS2 16 3 3 = 2883) := ⟨by decide +kernel⟩
lemma w16_3_3 : cS2 mc 16 3 3 = 2883 := (cBS2_eq 16 3 3).symm.trans wb16_3_3.down
noncomputable def wb16_3_4 : PLift (cBS2 16 3 4 = 1894) := ⟨by decide +kernel⟩
lemma w16_3_4 : cS2 mc 16 3 4 = 1894 := (cBS2_eq 16 3 4).symm.trans wb16_3_4.down
noncomputable def wb16_3_5 : PLift (cBS2 16 3 5 = 1191) := ⟨by decide +kernel⟩
lemma w16_3_5 : cS2 mc 16 3 5 = 1191 := (cBS2_eq 16 3 5).symm.trans wb16_3_5.down
noncomputable def wb16_3_6 : PLift (cBS2 16 3 6 = 708) := ⟨by decide +kernel⟩
lemma w16_3_6 : cS2 mc 16 3 6 = 708 := (cBS2_eq 16 3 6).symm.trans wb16_3_6.down
noncomputable def wb16_3_7 : PLift (cBS2 16 3 7 = 390) := ⟨by decide +kernel⟩
lemma w16_3_7 : cS2 mc 16 3 7 = 390 := (cBS2_eq 16 3 7).symm.trans wb16_3_7.down
noncomputable def wb16_3_8 : PLift (cBS2 16 3 8 = 192) := ⟨by decide +kernel⟩
lemma w16_3_8 : cS2 mc 16 3 8 = 192 := (cBS2_eq 16 3 8).symm.trans wb16_3_8.down
noncomputable def wb16_3_9 : PLift (cBS2 16 3 9 = 78) := ⟨by decide +kernel⟩
lemma w16_3_9 : cS2 mc 16 3 9 = 78 := (cBS2_eq 16 3 9).symm.trans wb16_3_9.down
noncomputable def wb16_3_10 : PLift (cBS2 16 3 10 = 24) := ⟨by decide +kernel⟩
lemma w16_3_10 : cS2 mc 16 3 10 = 24 := (cBS2_eq 16 3 10).symm.trans wb16_3_10.down
noncomputable def wb16_3_11 : PLift (cBS2 16 3 11 = 7) := ⟨by decide +kernel⟩
lemma w16_3_11 : cS2 mc 16 3 11 = 7 := (cBS2_eq 16 3 11).symm.trans wb16_3_11.down
noncomputable def wb16_3_12 : PLift (cBS2 16 3 12 = 1) := ⟨by decide +kernel⟩
lemma w16_3_12 : cS2 mc 16 3 12 = 1 := (cBS2_eq 16 3 12).symm.trans wb16_3_12.down
noncomputable def wb16_3_13 : PLift (cBS2 16 3 13 = 1) := ⟨by decide +kernel⟩
lemma w16_3_13 : cS2 mc 16 3 13 = 1 := (cBS2_eq 16 3 13).symm.trans wb16_3_13.down
noncomputable def wb16_4_0 : PLift (cBS2 16 4 0 = 5202) := ⟨by decide +kernel⟩
lemma w16_4_0 : cS2 mc 16 4 0 = 5202 := (cBS2_eq 16 4 0).symm.trans wb16_4_0.down
noncomputable def wb16_4_1 : PLift (cBS2 16 4 1 = 3739) := ⟨by decide +kernel⟩
lemma w16_4_1 : cS2 mc 16 4 1 = 3739 := (cBS2_eq 16 4 1).symm.trans wb16_4_1.down
noncomputable def wb16_4_2 : PLift (cBS2 16 4 2 = 2883) := ⟨by decide +kernel⟩
lemma w16_4_2 : cS2 mc 16 4 2 = 2883 := (cBS2_eq 16 4 2).symm.trans wb16_4_2.down
noncomputable def wb16_4_3 : PLift (cBS2 16 4 3 = 1894) := ⟨by decide +kernel⟩
lemma w16_4_3 : cS2 mc 16 4 3 = 1894 := (cBS2_eq 16 4 3).symm.trans wb16_4_3.down
noncomputable def wb16_4_4 : PLift (cBS2 16 4 4 = 1191) := ⟨by decide +kernel⟩
lemma w16_4_4 : cS2 mc 16 4 4 = 1191 := (cBS2_eq 16 4 4).symm.trans wb16_4_4.down
noncomputable def wb16_4_5 : PLift (cBS2 16 4 5 = 708) := ⟨by decide +kernel⟩
lemma w16_4_5 : cS2 mc 16 4 5 = 708 := (cBS2_eq 16 4 5).symm.trans wb16_4_5.down
noncomputable def wb16_4_6 : PLift (cBS2 16 4 6 = 390) := ⟨by decide +kernel⟩
lemma w16_4_6 : cS2 mc 16 4 6 = 390 := (cBS2_eq 16 4 6).symm.trans wb16_4_6.down
noncomputable def wb16_4_7 : PLift (cBS2 16 4 7 = 192) := ⟨by decide +kernel⟩
lemma w16_4_7 : cS2 mc 16 4 7 = 192 := (cBS2_eq 16 4 7).symm.trans wb16_4_7.down
noncomputable def wb16_4_8 : PLift (cBS2 16 4 8 = 78) := ⟨by decide +kernel⟩
lemma w16_4_8 : cS2 mc 16 4 8 = 78 := (cBS2_eq 16 4 8).symm.trans wb16_4_8.down
noncomputable def wb16_4_9 : PLift (cBS2 16 4 9 = 24) := ⟨by decide +kernel⟩
lemma w16_4_9 : cS2 mc 16 4 9 = 24 := (cBS2_eq 16 4 9).symm.trans wb16_4_9.down
noncomputable def wb16_4_10 : PLift (cBS2 16 4 10 = 7) := ⟨by decide +kernel⟩
lemma w16_4_10 : cS2 mc 16 4 10 = 7 := (cBS2_eq 16 4 10).symm.trans wb16_4_10.down
noncomputable def wb16_4_11 : PLift (cBS2 16 4 11 = 1) := ⟨by decide +kernel⟩
lemma w16_4_11 : cS2 mc 16 4 11 = 1 := (cBS2_eq 16 4 11).symm.trans wb16_4_11.down
noncomputable def wb16_4_12 : PLift (cBS2 16 4 12 = 1) := ⟨by decide +kernel⟩
lemma w16_4_12 : cS2 mc 16 4 12 = 1 := (cBS2_eq 16 4 12).symm.trans wb16_4_12.down
noncomputable def wb16_5_0 : PLift (cBS2 16 5 0 = 3535) := ⟨by decide +kernel⟩
lemma w16_5_0 : cS2 mc 16 5 0 = 3535 := (cBS2_eq 16 5 0).symm.trans wb16_5_0.down
noncomputable def wb16_5_1 : PLift (cBS2 16 5 1 = 2473) := ⟨by decide +kernel⟩
lemma w16_5_1 : cS2 mc 16 5 1 = 2473 := (cBS2_eq 16 5 1).symm.trans wb16_5_1.down
noncomputable def wb16_5_2 : PLift (cBS2 16 5 2 = 1894) := ⟨by decide +kernel⟩
lemma w16_5_2 : cS2 mc 16 5 2 = 1894 := (cBS2_eq 16 5 2).symm.trans wb16_5_2.down
noncomputable def wb16_5_3 : PLift (cBS2 16 5 3 = 1191) := ⟨by decide +kernel⟩
lemma w16_5_3 : cS2 mc 16 5 3 = 1191 := (cBS2_eq 16 5 3).symm.trans wb16_5_3.down
noncomputable def wb16_5_4 : PLift (cBS2 16 5 4 = 708) := ⟨by decide +kernel⟩
lemma w16_5_4 : cS2 mc 16 5 4 = 708 := (cBS2_eq 16 5 4).symm.trans wb16_5_4.down
noncomputable def wb16_5_5 : PLift (cBS2 16 5 5 = 390) := ⟨by decide +kernel⟩
lemma w16_5_5 : cS2 mc 16 5 5 = 390 := (cBS2_eq 16 5 5).symm.trans wb16_5_5.down
noncomputable def wb16_5_6 : PLift (cBS2 16 5 6 = 192) := ⟨by decide +kernel⟩
lemma w16_5_6 : cS2 mc 16 5 6 = 192 := (cBS2_eq 16 5 6).symm.trans wb16_5_6.down
noncomputable def wb16_5_7 : PLift (cBS2 16 5 7 = 78) := ⟨by decide +kernel⟩
lemma w16_5_7 : cS2 mc 16 5 7 = 78 := (cBS2_eq 16 5 7).symm.trans wb16_5_7.down
noncomputable def wb16_5_8 : PLift (cBS2 16 5 8 = 24) := ⟨by decide +kernel⟩
lemma w16_5_8 : cS2 mc 16 5 8 = 24 := (cBS2_eq 16 5 8).symm.trans wb16_5_8.down
noncomputable def wb16_5_9 : PLift (cBS2 16 5 9 = 7) := ⟨by decide +kernel⟩
lemma w16_5_9 : cS2 mc 16 5 9 = 7 := (cBS2_eq 16 5 9).symm.trans wb16_5_9.down
noncomputable def wb16_5_10 : PLift (cBS2 16 5 10 = 1) := ⟨by decide +kernel⟩
lemma w16_5_10 : cS2 mc 16 5 10 = 1 := (cBS2_eq 16 5 10).symm.trans wb16_5_10.down
noncomputable def wb16_5_11 : PLift (cBS2 16 5 11 = 1) := ⟨by decide +kernel⟩
lemma w16_5_11 : cS2 mc 16 5 11 = 1 := (cBS2_eq 16 5 11).symm.trans wb16_5_11.down
noncomputable def wb16_6_0 : PLift (cBS2 16 6 0 = 2311) := ⟨by decide +kernel⟩
lemma w16_6_0 : cS2 mc 16 6 0 = 2311 := (cBS2_eq 16 6 0).symm.trans wb16_6_0.down
noncomputable def wb16_6_1 : PLift (cBS2 16 6 1 = 1563) := ⟨by decide +kernel⟩
lemma w16_6_1 : cS2 mc 16 6 1 = 1563 := (cBS2_eq 16 6 1).symm.trans wb16_6_1.down
noncomputable def wb16_6_2 : PLift (cBS2 16 6 2 = 1191) := ⟨by decide +kernel⟩
lemma w16_6_2 : cS2 mc 16 6 2 = 1191 := (cBS2_eq 16 6 2).symm.trans wb16_6_2.down
noncomputable def wb16_6_3 : PLift (cBS2 16 6 3 = 708) := ⟨by decide +kernel⟩
lemma w16_6_3 : cS2 mc 16 6 3 = 708 := (cBS2_eq 16 6 3).symm.trans wb16_6_3.down
noncomputable def wb16_6_4 : PLift (cBS2 16 6 4 = 390) := ⟨by decide +kernel⟩
lemma w16_6_4 : cS2 mc 16 6 4 = 390 := (cBS2_eq 16 6 4).symm.trans wb16_6_4.down
noncomputable def wb16_6_5 : PLift (cBS2 16 6 5 = 192) := ⟨by decide +kernel⟩
lemma w16_6_5 : cS2 mc 16 6 5 = 192 := (cBS2_eq 16 6 5).symm.trans wb16_6_5.down
noncomputable def wb16_6_6 : PLift (cBS2 16 6 6 = 78) := ⟨by decide +kernel⟩
lemma w16_6_6 : cS2 mc 16 6 6 = 78 := (cBS2_eq 16 6 6).symm.trans wb16_6_6.down
noncomputable def wb16_6_7 : PLift (cBS2 16 6 7 = 24) := ⟨by decide +kernel⟩
lemma w16_6_7 : cS2 mc 16 6 7 = 24 := (cBS2_eq 16 6 7).symm.trans wb16_6_7.down
noncomputable def wb16_6_8 : PLift (cBS2 16 6 8 = 7) := ⟨by decide +kernel⟩
lemma w16_6_8 : cS2 mc 16 6 8 = 7 := (cBS2_eq 16 6 8).symm.trans wb16_6_8.down
noncomputable def wb16_6_9 : PLift (cBS2 16 6 9 = 1) := ⟨by decide +kernel⟩
lemma w16_6_9 : cS2 mc 16 6 9 = 1 := (cBS2_eq 16 6 9).symm.trans wb16_6_9.down
noncomputable def wb16_6_10 : PLift (cBS2 16 6 10 = 1) := ⟨by decide +kernel⟩
lemma w16_6_10 : cS2 mc 16 6 10 = 1 := (cBS2_eq 16 6 10).symm.trans wb16_6_10.down
noncomputable def wb16_7_0 : PLift (cBS2 16 7 0 = 1439) := ⟨by decide +kernel⟩
lemma w16_7_0 : cS2 mc 16 7 0 = 1439 := (cBS2_eq 16 7 0).symm.trans wb16_7_0.down
noncomputable def wb16_7_1 : PLift (cBS2 16 7 1 = 931) := ⟨by decide +kernel⟩
lemma w16_7_1 : cS2 mc 16 7 1 = 931 := (cBS2_eq 16 7 1).symm.trans wb16_7_1.down
noncomputable def wb16_7_2 : PLift (cBS2 16 7 2 = 708) := ⟨by decide +kernel⟩
lemma w16_7_2 : cS2 mc 16 7 2 = 708 := (cBS2_eq 16 7 2).symm.trans wb16_7_2.down
noncomputable def wb16_7_3 : PLift (cBS2 16 7 3 = 390) := ⟨by decide +kernel⟩
lemma w16_7_3 : cS2 mc 16 7 3 = 390 := (cBS2_eq 16 7 3).symm.trans wb16_7_3.down
noncomputable def wb16_7_4 : PLift (cBS2 16 7 4 = 192) := ⟨by decide +kernel⟩
lemma w16_7_4 : cS2 mc 16 7 4 = 192 := (cBS2_eq 16 7 4).symm.trans wb16_7_4.down
noncomputable def wb16_7_5 : PLift (cBS2 16 7 5 = 78) := ⟨by decide +kernel⟩
lemma w16_7_5 : cS2 mc 16 7 5 = 78 := (cBS2_eq 16 7 5).symm.trans wb16_7_5.down
noncomputable def wb16_7_6 : PLift (cBS2 16 7 6 = 24) := ⟨by decide +kernel⟩
lemma w16_7_6 : cS2 mc 16 7 6 = 24 := (cBS2_eq 16 7 6).symm.trans wb16_7_6.down
noncomputable def wb16_7_7 : PLift (cBS2 16 7 7 = 7) := ⟨by decide +kernel⟩
lemma w16_7_7 : cS2 mc 16 7 7 = 7 := (cBS2_eq 16 7 7).symm.trans wb16_7_7.down
noncomputable def wb16_7_8 : PLift (cBS2 16 7 8 = 1) := ⟨by decide +kernel⟩
lemma w16_7_8 : cS2 mc 16 7 8 = 1 := (cBS2_eq 16 7 8).symm.trans wb16_7_8.down
noncomputable def wb16_7_9 : PLift (cBS2 16 7 9 = 1) := ⟨by decide +kernel⟩
lemma w16_7_9 : cS2 mc 16 7 9 = 1 := (cBS2_eq 16 7 9).symm.trans wb16_7_9.down
noncomputable def wb16_8_0 : PLift (cBS2 16 8 0 = 841) := ⟨by decide +kernel⟩
lemma w16_8_0 : cS2 mc 16 8 0 = 841 := (cBS2_eq 16 8 0).symm.trans wb16_8_0.down
noncomputable def wb16_8_1 : PLift (cBS2 16 8 1 = 511) := ⟨by decide +kernel⟩
lemma w16_8_1 : cS2 mc 16 8 1 = 511 := (cBS2_eq 16 8 1).symm.trans wb16_8_1.down
noncomputable def wb16_8_2 : PLift (cBS2 16 8 2 = 390) := ⟨by decide +kernel⟩
lemma w16_8_2 : cS2 mc 16 8 2 = 390 := (cBS2_eq 16 8 2).symm.trans wb16_8_2.down
noncomputable def wb16_8_3 : PLift (cBS2 16 8 3 = 192) := ⟨by decide +kernel⟩
lemma w16_8_3 : cS2 mc 16 8 3 = 192 := (cBS2_eq 16 8 3).symm.trans wb16_8_3.down
noncomputable def wb16_8_4 : PLift (cBS2 16 8 4 = 78) := ⟨by decide +kernel⟩
lemma w16_8_4 : cS2 mc 16 8 4 = 78 := (cBS2_eq 16 8 4).symm.trans wb16_8_4.down
noncomputable def wb16_8_5 : PLift (cBS2 16 8 5 = 24) := ⟨by decide +kernel⟩
lemma w16_8_5 : cS2 mc 16 8 5 = 24 := (cBS2_eq 16 8 5).symm.trans wb16_8_5.down
noncomputable def wb16_8_6 : PLift (cBS2 16 8 6 = 7) := ⟨by decide +kernel⟩
lemma w16_8_6 : cS2 mc 16 8 6 = 7 := (cBS2_eq 16 8 6).symm.trans wb16_8_6.down
noncomputable def wb16_8_7 : PLift (cBS2 16 8 7 = 1) := ⟨by decide +kernel⟩
lemma w16_8_7 : cS2 mc 16 8 7 = 1 := (cBS2_eq 16 8 7).symm.trans wb16_8_7.down
noncomputable def wb16_8_8 : PLift (cBS2 16 8 8 = 1) := ⟨by decide +kernel⟩
lemma w16_8_8 : cS2 mc 16 8 8 = 1 := (cBS2_eq 16 8 8).symm.trans wb16_8_8.down
noncomputable def wb16_9_0 : PLift (cBS2 16 9 0 = 451) := ⟨by decide +kernel⟩
lemma w16_9_0 : cS2 mc 16 9 0 = 451 := (cBS2_eq 16 9 0).symm.trans wb16_9_0.down
noncomputable def wb16_9_1 : PLift (cBS2 16 9 1 = 248) := ⟨by decide +kernel⟩
lemma w16_9_1 : cS2 mc 16 9 1 = 248 := (cBS2_eq 16 9 1).symm.trans wb16_9_1.down
noncomputable def wb16_9_2 : PLift (cBS2 16 9 2 = 192) := ⟨by decide +kernel⟩
lemma w16_9_2 : cS2 mc 16 9 2 = 192 := (cBS2_eq 16 9 2).symm.trans wb16_9_2.down
noncomputable def wb16_9_3 : PLift (cBS2 16 9 3 = 78) := ⟨by decide +kernel⟩
lemma w16_9_3 : cS2 mc 16 9 3 = 78 := (cBS2_eq 16 9 3).symm.trans wb16_9_3.down
noncomputable def wb16_9_4 : PLift (cBS2 16 9 4 = 24) := ⟨by decide +kernel⟩
lemma w16_9_4 : cS2 mc 16 9 4 = 24 := (cBS2_eq 16 9 4).symm.trans wb16_9_4.down
noncomputable def wb16_9_5 : PLift (cBS2 16 9 5 = 7) := ⟨by decide +kernel⟩
lemma w16_9_5 : cS2 mc 16 9 5 = 7 := (cBS2_eq 16 9 5).symm.trans wb16_9_5.down
noncomputable def wb16_9_6 : PLift (cBS2 16 9 6 = 1) := ⟨by decide +kernel⟩
lemma w16_9_6 : cS2 mc 16 9 6 = 1 := (cBS2_eq 16 9 6).symm.trans wb16_9_6.down
noncomputable def wb16_9_7 : PLift (cBS2 16 9 7 = 1) := ⟨by decide +kernel⟩
lemma w16_9_7 : cS2 mc 16 9 7 = 1 := (cBS2_eq 16 9 7).symm.trans wb16_9_7.down
noncomputable def wb16_10_0 : PLift (cBS2 16 10 0 = 214) := ⟨by decide +kernel⟩
lemma w16_10_0 : cS2 mc 16 10 0 = 214 := (cBS2_eq 16 10 0).symm.trans wb16_10_0.down
noncomputable def wb16_10_1 : PLift (cBS2 16 10 1 = 97) := ⟨by decide +kernel⟩
lemma w16_10_1 : cS2 mc 16 10 1 = 97 := (cBS2_eq 16 10 1).symm.trans wb16_10_1.down
noncomputable def wb16_10_2 : PLift (cBS2 16 10 2 = 78) := ⟨by decide +kernel⟩
lemma w16_10_2 : cS2 mc 16 10 2 = 78 := (cBS2_eq 16 10 2).symm.trans wb16_10_2.down
noncomputable def wb16_10_3 : PLift (cBS2 16 10 3 = 24) := ⟨by decide +kernel⟩
lemma w16_10_3 : cS2 mc 16 10 3 = 24 := (cBS2_eq 16 10 3).symm.trans wb16_10_3.down
noncomputable def wb16_10_4 : PLift (cBS2 16 10 4 = 7) := ⟨by decide +kernel⟩
lemma w16_10_4 : cS2 mc 16 10 4 = 7 := (cBS2_eq 16 10 4).symm.trans wb16_10_4.down
noncomputable def wb16_10_5 : PLift (cBS2 16 10 5 = 1) := ⟨by decide +kernel⟩
lemma w16_10_5 : cS2 mc 16 10 5 = 1 := (cBS2_eq 16 10 5).symm.trans wb16_10_5.down
noncomputable def wb16_10_6 : PLift (cBS2 16 10 6 = 1) := ⟨by decide +kernel⟩
lemma w16_10_6 : cS2 mc 16 10 6 = 1 := (cBS2_eq 16 10 6).symm.trans wb16_10_6.down
noncomputable def wb16_11_0 : PLift (cBS2 16 11 0 = 85) := ⟨by decide +kernel⟩
lemma w16_11_0 : cS2 mc 16 11 0 = 85 := (cBS2_eq 16 11 0).symm.trans wb16_11_0.down
noncomputable def wb16_11_1 : PLift (cBS2 16 11 1 = 22) := ⟨by decide +kernel⟩
lemma w16_11_1 : cS2 mc 16 11 1 = 22 := (cBS2_eq 16 11 1).symm.trans wb16_11_1.down
noncomputable def wb16_11_2 : PLift (cBS2 16 11 2 = 24) := ⟨by decide +kernel⟩
lemma w16_11_2 : cS2 mc 16 11 2 = 24 := (cBS2_eq 16 11 2).symm.trans wb16_11_2.down
noncomputable def wb16_11_3 : PLift (cBS2 16 11 3 = 7) := ⟨by decide +kernel⟩
lemma w16_11_3 : cS2 mc 16 11 3 = 7 := (cBS2_eq 16 11 3).symm.trans wb16_11_3.down
noncomputable def wb16_11_4 : PLift (cBS2 16 11 4 = 1) := ⟨by decide +kernel⟩
lemma w16_11_4 : cS2 mc 16 11 4 = 1 := (cBS2_eq 16 11 4).symm.trans wb16_11_4.down
noncomputable def wb16_11_5 : PLift (cBS2 16 11 5 = 1) := ⟨by decide +kernel⟩
lemma w16_11_5 : cS2 mc 16 11 5 = 1 := (cBS2_eq 16 11 5).symm.trans wb16_11_5.down
noncomputable def wb16_12_0 : PLift (cBS2 16 12 0 = 32) := ⟨by decide +kernel⟩
lemma w16_12_0 : cS2 mc 16 12 0 = 32 := (cBS2_eq 16 12 0).symm.trans wb16_12_0.down
noncomputable def wb16_12_1 : PLift (cBS2 16 12 1 = 2) := ⟨by decide +kernel⟩
lemma w16_12_1 : cS2 mc 16 12 1 = 2 := (cBS2_eq 16 12 1).symm.trans wb16_12_1.down
noncomputable def wb16_12_2 : PLift (cBS2 16 12 2 = 7) := ⟨by decide +kernel⟩
lemma w16_12_2 : cS2 mc 16 12 2 = 7 := (cBS2_eq 16 12 2).symm.trans wb16_12_2.down
noncomputable def wb16_12_3 : PLift (cBS2 16 12 3 = 1) := ⟨by decide +kernel⟩
lemma w16_12_3 : cS2 mc 16 12 3 = 1 := (cBS2_eq 16 12 3).symm.trans wb16_12_3.down
noncomputable def wb16_12_4 : PLift (cBS2 16 12 4 = 1) := ⟨by decide +kernel⟩
lemma w16_12_4 : cS2 mc 16 12 4 = 1 := (cBS2_eq 16 12 4).symm.trans wb16_12_4.down
noncomputable def wb16_13_0 : PLift (cBS2 16 13 0 = 11) := ⟨by decide +kernel⟩
lemma w16_13_0 : cS2 mc 16 13 0 = 11 := (cBS2_eq 16 13 0).symm.trans wb16_13_0.down
noncomputable def wb16_13_1 : PLift (cBS2 16 13 1 = 0) := ⟨by decide +kernel⟩
lemma w16_13_1 : cS2 mc 16 13 1 = 0 := (cBS2_eq 16 13 1).symm.trans wb16_13_1.down
noncomputable def wb16_13_2 : PLift (cBS2 16 13 2 = 1) := ⟨by decide +kernel⟩
lemma w16_13_2 : cS2 mc 16 13 2 = 1 := (cBS2_eq 16 13 2).symm.trans wb16_13_2.down
noncomputable def wb16_13_3 : PLift (cBS2 16 13 3 = 1) := ⟨by decide +kernel⟩
lemma w16_13_3 : cS2 mc 16 13 3 = 1 := (cBS2_eq 16 13 3).symm.trans wb16_13_3.down
noncomputable def wb16_14_0 : PLift (cBS2 16 14 0 = 6) := ⟨by decide +kernel⟩
lemma w16_14_0 : cS2 mc 16 14 0 = 6 := (cBS2_eq 16 14 0).symm.trans wb16_14_0.down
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
lemma w16_0 : cS1 mc 16 0 = 56435 := by
  simp [cS1, Finset.sum_range_succ, w16_0_0, w16_0_1, w16_0_2, w16_0_3, w16_0_4, w16_0_5, w16_0_6,
    w16_0_7, w16_0_8, w16_0_9, w16_0_10, w16_0_11, w16_0_12, w16_0_13, w16_0_14, w16_0_15,
    w16_0_16]
lemma w16_1 : cS1 mc 16 1 = 49332 := by
  simp [cS1, Finset.sum_range_succ, w16_1_0, w16_1_1, w16_1_2, w16_1_3, w16_1_4, w16_1_5, w16_1_6,
    w16_1_7, w16_1_8, w16_1_9, w16_1_10, w16_1_11, w16_1_12, w16_1_13, w16_1_14, w16_1_15]
lemma w16_2 : cS1 mc 16 2 = 34498 := by
  simp [cS1, Finset.sum_range_succ, w16_2_0, w16_2_1, w16_2_2, w16_2_3, w16_2_4, w16_2_5, w16_2_6,
    w16_2_7, w16_2_8, w16_2_9, w16_2_10, w16_2_11, w16_2_12, w16_2_13, w16_2_14]
lemma w16_3 : cS1 mc 16 3 = 24474 := by
  simp [cS1, Finset.sum_range_succ, w16_3_0, w16_3_1, w16_3_2, w16_3_3, w16_3_4, w16_3_5, w16_3_6,
    w16_3_7, w16_3_8, w16_3_9, w16_3_10, w16_3_11, w16_3_12, w16_3_13]
lemma w16_4 : cS1 mc 16 4 = 16310 := by
  simp [cS1, Finset.sum_range_succ, w16_4_0, w16_4_1, w16_4_2, w16_4_3, w16_4_4, w16_4_5, w16_4_6,
    w16_4_7, w16_4_8, w16_4_9, w16_4_10, w16_4_11, w16_4_12]
lemma w16_5 : cS1 mc 16 5 = 10494 := by
  simp [cS1, Finset.sum_range_succ, w16_5_0, w16_5_1, w16_5_2, w16_5_3, w16_5_4, w16_5_5, w16_5_6,
    w16_5_7, w16_5_8, w16_5_9, w16_5_10, w16_5_11]
lemma w16_6 : cS1 mc 16 6 = 6466 := by
  simp [cS1, Finset.sum_range_succ, w16_6_0, w16_6_1, w16_6_2, w16_6_3, w16_6_4, w16_6_5, w16_6_6,
    w16_6_7, w16_6_8, w16_6_9, w16_6_10]
lemma w16_7 : cS1 mc 16 7 = 3771 := by
  simp [cS1, Finset.sum_range_succ, w16_7_0, w16_7_1, w16_7_2, w16_7_3, w16_7_4, w16_7_5, w16_7_6,
    w16_7_7, w16_7_8, w16_7_9]
lemma w16_8 : cS1 mc 16 8 = 2045 := by
  simp [cS1, Finset.sum_range_succ, w16_8_0, w16_8_1, w16_8_2, w16_8_3, w16_8_4, w16_8_5, w16_8_6,
    w16_8_7, w16_8_8]
lemma w16_9 : cS1 mc 16 9 = 1002 := by
  simp [cS1, Finset.sum_range_succ, w16_9_0, w16_9_1, w16_9_2, w16_9_3, w16_9_4, w16_9_5, w16_9_6,
    w16_9_7]
lemma w16_10 : cS1 mc 16 10 = 422 := by
  simp [cS1, Finset.sum_range_succ, w16_10_0, w16_10_1, w16_10_2, w16_10_3, w16_10_4, w16_10_5,
    w16_10_6]
lemma w16_11 : cS1 mc 16 11 = 140 := by
  simp [cS1, Finset.sum_range_succ, w16_11_0, w16_11_1, w16_11_2, w16_11_3, w16_11_4, w16_11_5]
lemma w16_12 : cS1 mc 16 12 = 43 := by
  simp [cS1, Finset.sum_range_succ, w16_12_0, w16_12_1, w16_12_2, w16_12_3, w16_12_4]
lemma w16_13 : cS1 mc 16 13 = 13 := by
  simp [cS1, Finset.sum_range_succ, w16_13_0, w16_13_1, w16_13_2, w16_13_3]
lemma w16_14 : cS1 mc 16 14 = 7 := by
  simp [cS1, Finset.sum_range_succ, w16_14_0, w16_14_1, w16_14_2]
lemma w16_15 : cS1 mc 16 15 = 0 := by
  simp [cS1, Finset.sum_range_succ, w16_15_0, w16_15_1]
lemma w16_16 : cS1 mc 16 16 = 1 := by
  simp [cS1, w16_16_0]
lemma w16 : cF mc 16 = 205453 := by
  simp [cF, Finset.sum_range_succ, w16_0, w16_1, w16_2, w16_3, w16_4, w16_5, w16_6, w16_7, w16_8,
    w16_9, w16_10, w16_11, w16_12, w16_13, w16_14, w16_15, w16_16]
noncomputable def wb17_0_0 : PLift (cBS2 17 0 0 = 16668) := ⟨by decide +kernel⟩
lemma w17_0_0 : cS2 mc 17 0 0 = 16668 := (cBS2_eq 17 0 0).symm.trans wb17_0_0.down
noncomputable def wb17_0_1 : PLift (cBS2 17 0 1 = 17771) := ⟨by decide +kernel⟩
lemma w17_0_1 : cS2 mc 17 0 1 = 17771 := (cBS2_eq 17 0 1).symm.trans wb17_0_1.down
noncomputable def wb17_0_2 : PLift (cBS2 17 0 2 = 13732) := ⟨by decide +kernel⟩
lemma w17_0_2 : cS2 mc 17 0 2 = 13732 := (cBS2_eq 17 0 2).symm.trans wb17_0_2.down
noncomputable def wb17_0_3 : PLift (cBS2 17 0 3 = 10087) := ⟨by decide +kernel⟩
lemma w17_0_3 : cS2 mc 17 0 3 = 10087 := (cBS2_eq 17 0 3).symm.trans wb17_0_3.down
noncomputable def wb17_0_4 : PLift (cBS2 17 0 4 = 7242) := ⟨by decide +kernel⟩
lemma w17_0_4 : cS2 mc 17 0 4 = 7242 := (cBS2_eq 17 0 4).symm.trans wb17_0_4.down
noncomputable def wb17_0_5 : PLift (cBS2 17 0 5 = 5061) := ⟨by decide +kernel⟩
lemma w17_0_5 : cS2 mc 17 0 5 = 5061 := (cBS2_eq 17 0 5).symm.trans wb17_0_5.down
noncomputable def wb17_0_6 : PLift (cBS2 17 0 6 = 3424) := ⟨by decide +kernel⟩
lemma w17_0_6 : cS2 mc 17 0 6 = 3424 := (cBS2_eq 17 0 6).symm.trans wb17_0_6.down
noncomputable def wb17_0_7 : PLift (cBS2 17 0 7 = 2226) := ⟨by decide +kernel⟩
lemma w17_0_7 : cS2 mc 17 0 7 = 2226 := (cBS2_eq 17 0 7).symm.trans wb17_0_7.down
noncomputable def wb17_0_8 : PLift (cBS2 17 0 8 = 1376) := ⟨by decide +kernel⟩
lemma w17_0_8 : cS2 mc 17 0 8 = 1376 := (cBS2_eq 17 0 8).symm.trans wb17_0_8.down
noncomputable def wb17_0_9 : PLift (cBS2 17 0 9 = 796) := ⟨by decide +kernel⟩
lemma w17_0_9 : cS2 mc 17 0 9 = 796 := (cBS2_eq 17 0 9).symm.trans wb17_0_9.down
noncomputable def wb17_0_10 : PLift (cBS2 17 0 10 = 420) := ⟨by decide +kernel⟩
lemma w17_0_10 : cS2 mc 17 0 10 = 420 := (cBS2_eq 17 0 10).symm.trans wb17_0_10.down
noncomputable def wb17_0_11 : PLift (cBS2 17 0 11 = 193) := ⟨by decide +kernel⟩
lemma w17_0_11 : cS2 mc 17 0 11 = 193 := (cBS2_eq 17 0 11).symm.trans wb17_0_11.down
noncomputable def wb17_0_12 : PLift (cBS2 17 0 12 = 70) := ⟨by decide +kernel⟩
lemma w17_0_12 : cS2 mc 17 0 12 = 70 := (cBS2_eq 17 0 12).symm.trans wb17_0_12.down
noncomputable def wb17_0_13 : PLift (cBS2 17 0 13 = 15) := ⟨by decide +kernel⟩
lemma w17_0_13 : cS2 mc 17 0 13 = 15 := (cBS2_eq 17 0 13).symm.trans wb17_0_13.down
noncomputable def wb17_0_14 : PLift (cBS2 17 0 14 = 0) := ⟨by decide +kernel⟩
lemma w17_0_14 : cS2 mc 17 0 14 = 0 := (cBS2_eq 17 0 14).symm.trans wb17_0_14.down
noncomputable def wb17_0_15 : PLift (cBS2 17 0 15 = 0) := ⟨by decide +kernel⟩
lemma w17_0_15 : cS2 mc 17 0 15 = 0 := (cBS2_eq 17 0 15).symm.trans wb17_0_15.down
noncomputable def wb17_0_16 : PLift (cBS2 17 0 16 = 0) := ⟨by decide +kernel⟩
lemma w17_0_16 : cS2 mc 17 0 16 = 0 := (cBS2_eq 17 0 16).symm.trans wb17_0_16.down
noncomputable def wb17_0_17 : PLift (cBS2 17 0 17 = 0) := ⟨by decide +kernel⟩
lemma w17_0_17 : cS2 mc 17 0 17 = 0 := (cBS2_eq 17 0 17).symm.trans wb17_0_17.down
noncomputable def wb17_1_0 : PLift (cBS2 17 1 0 = 17783) := ⟨by decide +kernel⟩
lemma w17_1_0 : cS2 mc 17 1 0 = 17783 := (cBS2_eq 17 1 0).symm.trans wb17_1_0.down
noncomputable def wb17_1_1 : PLift (cBS2 17 1 1 = 14350) := ⟨by decide +kernel⟩
lemma w17_1_1 : cS2 mc 17 1 1 = 14350 := (cBS2_eq 17 1 1).symm.trans wb17_1_1.down
noncomputable def wb17_1_2 : PLift (cBS2 17 1 2 = 11359) := ⟨by decide +kernel⟩
lemma w17_1_2 : cS2 mc 17 1 2 = 11359 := (cBS2_eq 17 1 2).symm.trans wb17_1_2.down
noncomputable def wb17_1_3 : PLift (cBS2 17 1 3 = 8319) := ⟨by decide +kernel⟩
lemma w17_1_3 : cS2 mc 17 1 3 = 8319 := (cBS2_eq 17 1 3).symm.trans wb17_1_3.down
noncomputable def wb17_1_4 : PLift (cBS2 17 1 4 = 5959) := ⟨by decide +kernel⟩
lemma w17_1_4 : cS2 mc 17 1 4 = 5959 := (cBS2_eq 17 1 4).symm.trans wb17_1_4.down
noncomputable def wb17_1_5 : PLift (cBS2 17 1 5 = 4159) := ⟨by decide +kernel⟩
lemma w17_1_5 : cS2 mc 17 1 5 = 4159 := (cBS2_eq 17 1 5).symm.trans wb17_1_5.down
noncomputable def wb17_1_6 : PLift (cBS2 17 1 6 = 2814) := ⟨by decide +kernel⟩
lemma w17_1_6 : cS2 mc 17 1 6 = 2814 := (cBS2_eq 17 1 6).symm.trans wb17_1_6.down
noncomputable def wb17_1_7 : PLift (cBS2 17 1 7 = 1833) := ⟨by decide +kernel⟩
lemma w17_1_7 : cS2 mc 17 1 7 = 1833 := (cBS2_eq 17 1 7).symm.trans wb17_1_7.down
noncomputable def wb17_1_8 : PLift (cBS2 17 1 8 = 1138) := ⟨by decide +kernel⟩
lemma w17_1_8 : cS2 mc 17 1 8 = 1138 := (cBS2_eq 17 1 8).symm.trans wb17_1_8.down
noncomputable def wb17_1_9 : PLift (cBS2 17 1 9 = 663) := ⟨by decide +kernel⟩
lemma w17_1_9 : cS2 mc 17 1 9 = 663 := (cBS2_eq 17 1 9).symm.trans wb17_1_9.down
noncomputable def wb17_1_10 : PLift (cBS2 17 1 10 = 353) := ⟨by decide +kernel⟩
lemma w17_1_10 : cS2 mc 17 1 10 = 353 := (cBS2_eq 17 1 10).symm.trans wb17_1_10.down
noncomputable def wb17_1_11 : PLift (cBS2 17 1 11 = 163) := ⟨by decide +kernel⟩
lemma w17_1_11 : cS2 mc 17 1 11 = 163 := (cBS2_eq 17 1 11).symm.trans wb17_1_11.down
noncomputable def wb17_1_12 : PLift (cBS2 17 1 12 = 57) := ⟨by decide +kernel⟩
lemma w17_1_12 : cS2 mc 17 1 12 = 57 := (cBS2_eq 17 1 12).symm.trans wb17_1_12.down
noncomputable def wb17_1_13 : PLift (cBS2 17 1 13 = 11) := ⟨by decide +kernel⟩
lemma w17_1_13 : cS2 mc 17 1 13 = 11 := (cBS2_eq 17 1 13).symm.trans wb17_1_13.down
noncomputable def wb17_1_14 : PLift (cBS2 17 1 14 = 2) := ⟨by decide +kernel⟩
lemma w17_1_14 : cS2 mc 17 1 14 = 2 := (cBS2_eq 17 1 14).symm.trans wb17_1_14.down
noncomputable def wb17_1_15 : PLift (cBS2 17 1 15 = 0) := ⟨by decide +kernel⟩
lemma w17_1_15 : cS2 mc 17 1 15 = 0 := (cBS2_eq 17 1 15).symm.trans wb17_1_15.down
noncomputable def wb17_1_16 : PLift (cBS2 17 1 16 = 0) := ⟨by decide +kernel⟩
lemma w17_1_16 : cS2 mc 17 1 16 = 0 := (cBS2_eq 17 1 16).symm.trans wb17_1_16.down
noncomputable def wb17_2_0 : PLift (cBS2 17 2 0 = 13252) := ⟨by decide +kernel⟩
lemma w17_2_0 : cS2 mc 17 2 0 = 13252 := (cBS2_eq 17 2 0).symm.trans wb17_2_0.down
noncomputable def wb17_2_1 : PLift (cBS2 17 2 1 = 10609) := ⟨by decide +kernel⟩
lemma w17_2_1 : cS2 mc 17 2 1 = 10609 := (cBS2_eq 17 2 1).symm.trans wb17_2_1.down
noncomputable def wb17_2_2 : PLift (cBS2 17 2 2 = 8319) := ⟨by decide +kernel⟩
lemma w17_2_2 : cS2 mc 17 2 2 = 8319 := (cBS2_eq 17 2 2).symm.trans wb17_2_2.down
noncomputable def wb17_2_3 : PLift (cBS2 17 2 3 = 5959) := ⟨by decide +kernel⟩
lemma w17_2_3 : cS2 mc 17 2 3 = 5959 := (cBS2_eq 17 2 3).symm.trans wb17_2_3.down
noncomputable def wb17_2_4 : PLift (cBS2 17 2 4 = 4159) := ⟨by decide +kernel⟩
lemma w17_2_4 : cS2 mc 17 2 4 = 4159 := (cBS2_eq 17 2 4).symm.trans wb17_2_4.down
noncomputable def wb17_2_5 : PLift (cBS2 17 2 5 = 2814) := ⟨by decide +kernel⟩
lemma w17_2_5 : cS2 mc 17 2 5 = 2814 := (cBS2_eq 17 2 5).symm.trans wb17_2_5.down
noncomputable def wb17_2_6 : PLift (cBS2 17 2 6 = 1833) := ⟨by decide +kernel⟩
lemma w17_2_6 : cS2 mc 17 2 6 = 1833 := (cBS2_eq 17 2 6).symm.trans wb17_2_6.down
noncomputable def wb17_2_7 : PLift (cBS2 17 2 7 = 1138) := ⟨by decide +kernel⟩
lemma w17_2_7 : cS2 mc 17 2 7 = 1138 := (cBS2_eq 17 2 7).symm.trans wb17_2_7.down
noncomputable def wb17_2_8 : PLift (cBS2 17 2 8 = 663) := ⟨by decide +kernel⟩
lemma w17_2_8 : cS2 mc 17 2 8 = 663 := (cBS2_eq 17 2 8).symm.trans wb17_2_8.down
noncomputable def wb17_2_9 : PLift (cBS2 17 2 9 = 353) := ⟨by decide +kernel⟩
lemma w17_2_9 : cS2 mc 17 2 9 = 353 := (cBS2_eq 17 2 9).symm.trans wb17_2_9.down
noncomputable def wb17_2_10 : PLift (cBS2 17 2 10 = 163) := ⟨by decide +kernel⟩
lemma w17_2_10 : cS2 mc 17 2 10 = 163 := (cBS2_eq 17 2 10).symm.trans wb17_2_10.down
noncomputable def wb17_2_11 : PLift (cBS2 17 2 11 = 57) := ⟨by decide +kernel⟩
lemma w17_2_11 : cS2 mc 17 2 11 = 57 := (cBS2_eq 17 2 11).symm.trans wb17_2_11.down
noncomputable def wb17_2_12 : PLift (cBS2 17 2 12 = 11) := ⟨by decide +kernel⟩
lemma w17_2_12 : cS2 mc 17 2 12 = 11 := (cBS2_eq 17 2 12).symm.trans wb17_2_12.down
noncomputable def wb17_2_13 : PLift (cBS2 17 2 13 = 2) := ⟨by decide +kernel⟩
lemma w17_2_13 : cS2 mc 17 2 13 = 2 := (cBS2_eq 17 2 13).symm.trans wb17_2_13.down
noncomputable def wb17_2_14 : PLift (cBS2 17 2 14 = 0) := ⟨by decide +kernel⟩
lemma w17_2_14 : cS2 mc 17 2 14 = 0 := (cBS2_eq 17 2 14).symm.trans wb17_2_14.down
noncomputable def wb17_2_15 : PLift (cBS2 17 2 15 = 0) := ⟨by decide +kernel⟩
lemma w17_2_15 : cS2 mc 17 2 15 = 0 := (cBS2_eq 17 2 15).symm.trans wb17_2_15.down
noncomputable def wb17_3_0 : PLift (cBS2 17 3 0 = 10300) := ⟨by decide +kernel⟩
lemma w17_3_0 : cS2 mc 17 3 0 = 10300 := (cBS2_eq 17 3 0).symm.trans wb17_3_0.down
noncomputable def wb17_3_1 : PLift (cBS2 17 3 1 = 7717) := ⟨by decide +kernel⟩
lemma w17_3_1 : cS2 mc 17 3 1 = 7717 := (cBS2_eq 17 3 1).symm.trans wb17_3_1.down
noncomputable def wb17_3_2 : PLift (cBS2 17 3 2 = 6044) := ⟨by decide +kernel⟩
lemma w17_3_2 : cS2 mc 17 3 2 = 6044 := (cBS2_eq 17 3 2).symm.trans wb17_3_2.down
noncomputable def wb17_3_3 : PLift (cBS2 17 3 3 = 4236) := ⟨by decide +kernel⟩
lemma w17_3_3 : cS2 mc 17 3 3 = 4236 := (cBS2_eq 17 3 3).symm.trans wb17_3_3.down
noncomputable def wb17_3_4 : PLift (cBS2 17 3 4 = 2883) := ⟨by decide +kernel⟩
lemma w17_3_4 : cS2 mc 17 3 4 = 2883 := (cBS2_eq 17 3 4).symm.trans wb17_3_4.down
noncomputable def wb17_3_5 : PLift (cBS2 17 3 5 = 1894) := ⟨by decide +kernel⟩
lemma w17_3_5 : cS2 mc 17 3 5 = 1894 := (cBS2_eq 17 3 5).symm.trans wb17_3_5.down
noncomputable def wb17_3_6 : PLift (cBS2 17 3 6 = 1191) := ⟨by decide +kernel⟩
lemma w17_3_6 : cS2 mc 17 3 6 = 1191 := (cBS2_eq 17 3 6).symm.trans wb17_3_6.down
noncomputable def wb17_3_7 : PLift (cBS2 17 3 7 = 708) := ⟨by decide +kernel⟩
lemma w17_3_7 : cS2 mc 17 3 7 = 708 := (cBS2_eq 17 3 7).symm.trans wb17_3_7.down
noncomputable def wb17_3_8 : PLift (cBS2 17 3 8 = 390) := ⟨by decide +kernel⟩
lemma w17_3_8 : cS2 mc 17 3 8 = 390 := (cBS2_eq 17 3 8).symm.trans wb17_3_8.down
noncomputable def wb17_3_9 : PLift (cBS2 17 3 9 = 192) := ⟨by decide +kernel⟩
lemma w17_3_9 : cS2 mc 17 3 9 = 192 := (cBS2_eq 17 3 9).symm.trans wb17_3_9.down
noncomputable def wb17_3_10 : PLift (cBS2 17 3 10 = 78) := ⟨by decide +kernel⟩
lemma w17_3_10 : cS2 mc 17 3 10 = 78 := (cBS2_eq 17 3 10).symm.trans wb17_3_10.down
noncomputable def wb17_3_11 : PLift (cBS2 17 3 11 = 24) := ⟨by decide +kernel⟩
lemma w17_3_11 : cS2 mc 17 3 11 = 24 := (cBS2_eq 17 3 11).symm.trans wb17_3_11.down
noncomputable def wb17_3_12 : PLift (cBS2 17 3 12 = 7) := ⟨by decide +kernel⟩
lemma w17_3_12 : cS2 mc 17 3 12 = 7 := (cBS2_eq 17 3 12).symm.trans wb17_3_12.down
noncomputable def wb17_3_13 : PLift (cBS2 17 3 13 = 1) := ⟨by decide +kernel⟩
lemma w17_3_13 : cS2 mc 17 3 13 = 1 := (cBS2_eq 17 3 13).symm.trans wb17_3_13.down
noncomputable def wb17_3_14 : PLift (cBS2 17 3 14 = 1) := ⟨by decide +kernel⟩
lemma w17_3_14 : cS2 mc 17 3 14 = 1 := (cBS2_eq 17 3 14).symm.trans wb17_3_14.down
noncomputable def wb17_4_0 : PLift (cBS2 17 4 0 = 7417) := ⟨by decide +kernel⟩
lemma w17_4_0 : cS2 mc 17 4 0 = 7417 := (cBS2_eq 17 4 0).symm.trans wb17_4_0.down
noncomputable def wb17_4_1 : PLift (cBS2 17 4 1 = 5452) := ⟨by decide +kernel⟩
lemma w17_4_1 : cS2 mc 17 4 1 = 5452 := (cBS2_eq 17 4 1).symm.trans wb17_4_1.down
noncomputable def wb17_4_2 : PLift (cBS2 17 4 2 = 4236) := ⟨by decide +kernel⟩
lemma w17_4_2 : cS2 mc 17 4 2 = 4236 := (cBS2_eq 17 4 2).symm.trans wb17_4_2.down
noncomputable def wb17_4_3 : PLift (cBS2 17 4 3 = 2883) := ⟨by decide +kernel⟩
lemma w17_4_3 : cS2 mc 17 4 3 = 2883 := (cBS2_eq 17 4 3).symm.trans wb17_4_3.down
noncomputable def wb17_4_4 : PLift (cBS2 17 4 4 = 1894) := ⟨by decide +kernel⟩
lemma w17_4_4 : cS2 mc 17 4 4 = 1894 := (cBS2_eq 17 4 4).symm.trans wb17_4_4.down
noncomputable def wb17_4_5 : PLift (cBS2 17 4 5 = 1191) := ⟨by decide +kernel⟩
lemma w17_4_5 : cS2 mc 17 4 5 = 1191 := (cBS2_eq 17 4 5).symm.trans wb17_4_5.down
noncomputable def wb17_4_6 : PLift (cBS2 17 4 6 = 708) := ⟨by decide +kernel⟩
lemma w17_4_6 : cS2 mc 17 4 6 = 708 := (cBS2_eq 17 4 6).symm.trans wb17_4_6.down
noncomputable def wb17_4_7 : PLift (cBS2 17 4 7 = 390) := ⟨by decide +kernel⟩
lemma w17_4_7 : cS2 mc 17 4 7 = 390 := (cBS2_eq 17 4 7).symm.trans wb17_4_7.down
noncomputable def wb17_4_8 : PLift (cBS2 17 4 8 = 192) := ⟨by decide +kernel⟩
lemma w17_4_8 : cS2 mc 17 4 8 = 192 := (cBS2_eq 17 4 8).symm.trans wb17_4_8.down
noncomputable def wb17_4_9 : PLift (cBS2 17 4 9 = 78) := ⟨by decide +kernel⟩
lemma w17_4_9 : cS2 mc 17 4 9 = 78 := (cBS2_eq 17 4 9).symm.trans wb17_4_9.down
noncomputable def wb17_4_10 : PLift (cBS2 17 4 10 = 24) := ⟨by decide +kernel⟩
lemma w17_4_10 : cS2 mc 17 4 10 = 24 := (cBS2_eq 17 4 10).symm.trans wb17_4_10.down
noncomputable def wb17_4_11 : PLift (cBS2 17 4 11 = 7) := ⟨by decide +kernel⟩
lemma w17_4_11 : cS2 mc 17 4 11 = 7 := (cBS2_eq 17 4 11).symm.trans wb17_4_11.down
noncomputable def wb17_4_12 : PLift (cBS2 17 4 12 = 1) := ⟨by decide +kernel⟩
lemma w17_4_12 : cS2 mc 17 4 12 = 1 := (cBS2_eq 17 4 12).symm.trans wb17_4_12.down
noncomputable def wb17_4_13 : PLift (cBS2 17 4 13 = 1) := ⟨by decide +kernel⟩
lemma w17_4_13 : cS2 mc 17 4 13 = 1 := (cBS2_eq 17 4 13).symm.trans wb17_4_13.down
noncomputable def wb17_5_0 : PLift (cBS2 17 5 0 = 5202) := ⟨by decide +kernel⟩
lemma w17_5_0 : cS2 mc 17 5 0 = 5202 := (cBS2_eq 17 5 0).symm.trans wb17_5_0.down
noncomputable def wb17_5_1 : PLift (cBS2 17 5 1 = 3739) := ⟨by decide +kernel⟩
lemma w17_5_1 : cS2 mc 17 5 1 = 3739 := (cBS2_eq 17 5 1).symm.trans wb17_5_1.down
noncomputable def wb17_5_2 : PLift (cBS2 17 5 2 = 2883) := ⟨by decide +kernel⟩
lemma w17_5_2 : cS2 mc 17 5 2 = 2883 := (cBS2_eq 17 5 2).symm.trans wb17_5_2.down
noncomputable def wb17_5_3 : PLift (cBS2 17 5 3 = 1894) := ⟨by decide +kernel⟩
lemma w17_5_3 : cS2 mc 17 5 3 = 1894 := (cBS2_eq 17 5 3).symm.trans wb17_5_3.down
noncomputable def wb17_5_4 : PLift (cBS2 17 5 4 = 1191) := ⟨by decide +kernel⟩
lemma w17_5_4 : cS2 mc 17 5 4 = 1191 := (cBS2_eq 17 5 4).symm.trans wb17_5_4.down
noncomputable def wb17_5_5 : PLift (cBS2 17 5 5 = 708) := ⟨by decide +kernel⟩
lemma w17_5_5 : cS2 mc 17 5 5 = 708 := (cBS2_eq 17 5 5).symm.trans wb17_5_5.down
noncomputable def wb17_5_6 : PLift (cBS2 17 5 6 = 390) := ⟨by decide +kernel⟩
lemma w17_5_6 : cS2 mc 17 5 6 = 390 := (cBS2_eq 17 5 6).symm.trans wb17_5_6.down
noncomputable def wb17_5_7 : PLift (cBS2 17 5 7 = 192) := ⟨by decide +kernel⟩
lemma w17_5_7 : cS2 mc 17 5 7 = 192 := (cBS2_eq 17 5 7).symm.trans wb17_5_7.down
noncomputable def wb17_5_8 : PLift (cBS2 17 5 8 = 78) := ⟨by decide +kernel⟩
lemma w17_5_8 : cS2 mc 17 5 8 = 78 := (cBS2_eq 17 5 8).symm.trans wb17_5_8.down
noncomputable def wb17_5_9 : PLift (cBS2 17 5 9 = 24) := ⟨by decide +kernel⟩
lemma w17_5_9 : cS2 mc 17 5 9 = 24 := (cBS2_eq 17 5 9).symm.trans wb17_5_9.down
noncomputable def wb17_5_10 : PLift (cBS2 17 5 10 = 7) := ⟨by decide +kernel⟩
lemma w17_5_10 : cS2 mc 17 5 10 = 7 := (cBS2_eq 17 5 10).symm.trans wb17_5_10.down
noncomputable def wb17_5_11 : PLift (cBS2 17 5 11 = 1) := ⟨by decide +kernel⟩
lemma w17_5_11 : cS2 mc 17 5 11 = 1 := (cBS2_eq 17 5 11).symm.trans wb17_5_11.down
noncomputable def wb17_5_12 : PLift (cBS2 17 5 12 = 1) := ⟨by decide +kernel⟩
lemma w17_5_12 : cS2 mc 17 5 12 = 1 := (cBS2_eq 17 5 12).symm.trans wb17_5_12.down
noncomputable def wb17_6_0 : PLift (cBS2 17 6 0 = 3535) := ⟨by decide +kernel⟩
lemma w17_6_0 : cS2 mc 17 6 0 = 3535 := (cBS2_eq 17 6 0).symm.trans wb17_6_0.down
noncomputable def wb17_6_1 : PLift (cBS2 17 6 1 = 2473) := ⟨by decide +kernel⟩
lemma w17_6_1 : cS2 mc 17 6 1 = 2473 := (cBS2_eq 17 6 1).symm.trans wb17_6_1.down
noncomputable def wb17_6_2 : PLift (cBS2 17 6 2 = 1894) := ⟨by decide +kernel⟩
lemma w17_6_2 : cS2 mc 17 6 2 = 1894 := (cBS2_eq 17 6 2).symm.trans wb17_6_2.down
noncomputable def wb17_6_3 : PLift (cBS2 17 6 3 = 1191) := ⟨by decide +kernel⟩
lemma w17_6_3 : cS2 mc 17 6 3 = 1191 := (cBS2_eq 17 6 3).symm.trans wb17_6_3.down
noncomputable def wb17_6_4 : PLift (cBS2 17 6 4 = 708) := ⟨by decide +kernel⟩
lemma w17_6_4 : cS2 mc 17 6 4 = 708 := (cBS2_eq 17 6 4).symm.trans wb17_6_4.down
noncomputable def wb17_6_5 : PLift (cBS2 17 6 5 = 390) := ⟨by decide +kernel⟩
lemma w17_6_5 : cS2 mc 17 6 5 = 390 := (cBS2_eq 17 6 5).symm.trans wb17_6_5.down
noncomputable def wb17_6_6 : PLift (cBS2 17 6 6 = 192) := ⟨by decide +kernel⟩
lemma w17_6_6 : cS2 mc 17 6 6 = 192 := (cBS2_eq 17 6 6).symm.trans wb17_6_6.down
noncomputable def wb17_6_7 : PLift (cBS2 17 6 7 = 78) := ⟨by decide +kernel⟩
lemma w17_6_7 : cS2 mc 17 6 7 = 78 := (cBS2_eq 17 6 7).symm.trans wb17_6_7.down
noncomputable def wb17_6_8 : PLift (cBS2 17 6 8 = 24) := ⟨by decide +kernel⟩
lemma w17_6_8 : cS2 mc 17 6 8 = 24 := (cBS2_eq 17 6 8).symm.trans wb17_6_8.down
noncomputable def wb17_6_9 : PLift (cBS2 17 6 9 = 7) := ⟨by decide +kernel⟩
lemma w17_6_9 : cS2 mc 17 6 9 = 7 := (cBS2_eq 17 6 9).symm.trans wb17_6_9.down
noncomputable def wb17_6_10 : PLift (cBS2 17 6 10 = 1) := ⟨by decide +kernel⟩
lemma w17_6_10 : cS2 mc 17 6 10 = 1 := (cBS2_eq 17 6 10).symm.trans wb17_6_10.down
noncomputable def wb17_6_11 : PLift (cBS2 17 6 11 = 1) := ⟨by decide +kernel⟩
lemma w17_6_11 : cS2 mc 17 6 11 = 1 := (cBS2_eq 17 6 11).symm.trans wb17_6_11.down
noncomputable def wb17_7_0 : PLift (cBS2 17 7 0 = 2311) := ⟨by decide +kernel⟩
lemma w17_7_0 : cS2 mc 17 7 0 = 2311 := (cBS2_eq 17 7 0).symm.trans wb17_7_0.down
noncomputable def wb17_7_1 : PLift (cBS2 17 7 1 = 1563) := ⟨by decide +kernel⟩
lemma w17_7_1 : cS2 mc 17 7 1 = 1563 := (cBS2_eq 17 7 1).symm.trans wb17_7_1.down
noncomputable def wb17_7_2 : PLift (cBS2 17 7 2 = 1191) := ⟨by decide +kernel⟩
lemma w17_7_2 : cS2 mc 17 7 2 = 1191 := (cBS2_eq 17 7 2).symm.trans wb17_7_2.down
noncomputable def wb17_7_3 : PLift (cBS2 17 7 3 = 708) := ⟨by decide +kernel⟩
lemma w17_7_3 : cS2 mc 17 7 3 = 708 := (cBS2_eq 17 7 3).symm.trans wb17_7_3.down
noncomputable def wb17_7_4 : PLift (cBS2 17 7 4 = 390) := ⟨by decide +kernel⟩
lemma w17_7_4 : cS2 mc 17 7 4 = 390 := (cBS2_eq 17 7 4).symm.trans wb17_7_4.down
noncomputable def wb17_7_5 : PLift (cBS2 17 7 5 = 192) := ⟨by decide +kernel⟩
lemma w17_7_5 : cS2 mc 17 7 5 = 192 := (cBS2_eq 17 7 5).symm.trans wb17_7_5.down
noncomputable def wb17_7_6 : PLift (cBS2 17 7 6 = 78) := ⟨by decide +kernel⟩
lemma w17_7_6 : cS2 mc 17 7 6 = 78 := (cBS2_eq 17 7 6).symm.trans wb17_7_6.down
noncomputable def wb17_7_7 : PLift (cBS2 17 7 7 = 24) := ⟨by decide +kernel⟩
lemma w17_7_7 : cS2 mc 17 7 7 = 24 := (cBS2_eq 17 7 7).symm.trans wb17_7_7.down
noncomputable def wb17_7_8 : PLift (cBS2 17 7 8 = 7) := ⟨by decide +kernel⟩
lemma w17_7_8 : cS2 mc 17 7 8 = 7 := (cBS2_eq 17 7 8).symm.trans wb17_7_8.down
noncomputable def wb17_7_9 : PLift (cBS2 17 7 9 = 1) := ⟨by decide +kernel⟩
lemma w17_7_9 : cS2 mc 17 7 9 = 1 := (cBS2_eq 17 7 9).symm.trans wb17_7_9.down
noncomputable def wb17_7_10 : PLift (cBS2 17 7 10 = 1) := ⟨by decide +kernel⟩
lemma w17_7_10 : cS2 mc 17 7 10 = 1 := (cBS2_eq 17 7 10).symm.trans wb17_7_10.down
noncomputable def wb17_8_0 : PLift (cBS2 17 8 0 = 1439) := ⟨by decide +kernel⟩
lemma w17_8_0 : cS2 mc 17 8 0 = 1439 := (cBS2_eq 17 8 0).symm.trans wb17_8_0.down
noncomputable def wb17_8_1 : PLift (cBS2 17 8 1 = 931) := ⟨by decide +kernel⟩
lemma w17_8_1 : cS2 mc 17 8 1 = 931 := (cBS2_eq 17 8 1).symm.trans wb17_8_1.down
noncomputable def wb17_8_2 : PLift (cBS2 17 8 2 = 708) := ⟨by decide +kernel⟩
lemma w17_8_2 : cS2 mc 17 8 2 = 708 := (cBS2_eq 17 8 2).symm.trans wb17_8_2.down
noncomputable def wb17_8_3 : PLift (cBS2 17 8 3 = 390) := ⟨by decide +kernel⟩
lemma w17_8_3 : cS2 mc 17 8 3 = 390 := (cBS2_eq 17 8 3).symm.trans wb17_8_3.down
noncomputable def wb17_8_4 : PLift (cBS2 17 8 4 = 192) := ⟨by decide +kernel⟩
lemma w17_8_4 : cS2 mc 17 8 4 = 192 := (cBS2_eq 17 8 4).symm.trans wb17_8_4.down
noncomputable def wb17_8_5 : PLift (cBS2 17 8 5 = 78) := ⟨by decide +kernel⟩
lemma w17_8_5 : cS2 mc 17 8 5 = 78 := (cBS2_eq 17 8 5).symm.trans wb17_8_5.down
noncomputable def wb17_8_6 : PLift (cBS2 17 8 6 = 24) := ⟨by decide +kernel⟩
lemma w17_8_6 : cS2 mc 17 8 6 = 24 := (cBS2_eq 17 8 6).symm.trans wb17_8_6.down
noncomputable def wb17_8_7 : PLift (cBS2 17 8 7 = 7) := ⟨by decide +kernel⟩
lemma w17_8_7 : cS2 mc 17 8 7 = 7 := (cBS2_eq 17 8 7).symm.trans wb17_8_7.down
noncomputable def wb17_8_8 : PLift (cBS2 17 8 8 = 1) := ⟨by decide +kernel⟩
lemma w17_8_8 : cS2 mc 17 8 8 = 1 := (cBS2_eq 17 8 8).symm.trans wb17_8_8.down
noncomputable def wb17_8_9 : PLift (cBS2 17 8 9 = 1) := ⟨by decide +kernel⟩
lemma w17_8_9 : cS2 mc 17 8 9 = 1 := (cBS2_eq 17 8 9).symm.trans wb17_8_9.down
noncomputable def wb17_9_0 : PLift (cBS2 17 9 0 = 841) := ⟨by decide +kernel⟩
lemma w17_9_0 : cS2 mc 17 9 0 = 841 := (cBS2_eq 17 9 0).symm.trans wb17_9_0.down
noncomputable def wb17_9_1 : PLift (cBS2 17 9 1 = 511) := ⟨by decide +kernel⟩
lemma w17_9_1 : cS2 mc 17 9 1 = 511 := (cBS2_eq 17 9 1).symm.trans wb17_9_1.down
noncomputable def wb17_9_2 : PLift (cBS2 17 9 2 = 390) := ⟨by decide +kernel⟩
lemma w17_9_2 : cS2 mc 17 9 2 = 390 := (cBS2_eq 17 9 2).symm.trans wb17_9_2.down
noncomputable def wb17_9_3 : PLift (cBS2 17 9 3 = 192) := ⟨by decide +kernel⟩
lemma w17_9_3 : cS2 mc 17 9 3 = 192 := (cBS2_eq 17 9 3).symm.trans wb17_9_3.down
noncomputable def wb17_9_4 : PLift (cBS2 17 9 4 = 78) := ⟨by decide +kernel⟩
lemma w17_9_4 : cS2 mc 17 9 4 = 78 := (cBS2_eq 17 9 4).symm.trans wb17_9_4.down
noncomputable def wb17_9_5 : PLift (cBS2 17 9 5 = 24) := ⟨by decide +kernel⟩
lemma w17_9_5 : cS2 mc 17 9 5 = 24 := (cBS2_eq 17 9 5).symm.trans wb17_9_5.down
noncomputable def wb17_9_6 : PLift (cBS2 17 9 6 = 7) := ⟨by decide +kernel⟩
lemma w17_9_6 : cS2 mc 17 9 6 = 7 := (cBS2_eq 17 9 6).symm.trans wb17_9_6.down
noncomputable def wb17_9_7 : PLift (cBS2 17 9 7 = 1) := ⟨by decide +kernel⟩
lemma w17_9_7 : cS2 mc 17 9 7 = 1 := (cBS2_eq 17 9 7).symm.trans wb17_9_7.down
noncomputable def wb17_9_8 : PLift (cBS2 17 9 8 = 1) := ⟨by decide +kernel⟩
lemma w17_9_8 : cS2 mc 17 9 8 = 1 := (cBS2_eq 17 9 8).symm.trans wb17_9_8.down
noncomputable def wb17_10_0 : PLift (cBS2 17 10 0 = 451) := ⟨by decide +kernel⟩
lemma w17_10_0 : cS2 mc 17 10 0 = 451 := (cBS2_eq 17 10 0).symm.trans wb17_10_0.down
noncomputable def wb17_10_1 : PLift (cBS2 17 10 1 = 248) := ⟨by decide +kernel⟩
lemma w17_10_1 : cS2 mc 17 10 1 = 248 := (cBS2_eq 17 10 1).symm.trans wb17_10_1.down
noncomputable def wb17_10_2 : PLift (cBS2 17 10 2 = 192) := ⟨by decide +kernel⟩
lemma w17_10_2 : cS2 mc 17 10 2 = 192 := (cBS2_eq 17 10 2).symm.trans wb17_10_2.down
noncomputable def wb17_10_3 : PLift (cBS2 17 10 3 = 78) := ⟨by decide +kernel⟩
lemma w17_10_3 : cS2 mc 17 10 3 = 78 := (cBS2_eq 17 10 3).symm.trans wb17_10_3.down
noncomputable def wb17_10_4 : PLift (cBS2 17 10 4 = 24) := ⟨by decide +kernel⟩
lemma w17_10_4 : cS2 mc 17 10 4 = 24 := (cBS2_eq 17 10 4).symm.trans wb17_10_4.down
noncomputable def wb17_10_5 : PLift (cBS2 17 10 5 = 7) := ⟨by decide +kernel⟩
lemma w17_10_5 : cS2 mc 17 10 5 = 7 := (cBS2_eq 17 10 5).symm.trans wb17_10_5.down
noncomputable def wb17_10_6 : PLift (cBS2 17 10 6 = 1) := ⟨by decide +kernel⟩
lemma w17_10_6 : cS2 mc 17 10 6 = 1 := (cBS2_eq 17 10 6).symm.trans wb17_10_6.down
noncomputable def wb17_10_7 : PLift (cBS2 17 10 7 = 1) := ⟨by decide +kernel⟩
lemma w17_10_7 : cS2 mc 17 10 7 = 1 := (cBS2_eq 17 10 7).symm.trans wb17_10_7.down
noncomputable def wb17_11_0 : PLift (cBS2 17 11 0 = 214) := ⟨by decide +kernel⟩
lemma w17_11_0 : cS2 mc 17 11 0 = 214 := (cBS2_eq 17 11 0).symm.trans wb17_11_0.down
noncomputable def wb17_11_1 : PLift (cBS2 17 11 1 = 97) := ⟨by decide +kernel⟩
lemma w17_11_1 : cS2 mc 17 11 1 = 97 := (cBS2_eq 17 11 1).symm.trans wb17_11_1.down
noncomputable def wb17_11_2 : PLift (cBS2 17 11 2 = 78) := ⟨by decide +kernel⟩
lemma w17_11_2 : cS2 mc 17 11 2 = 78 := (cBS2_eq 17 11 2).symm.trans wb17_11_2.down
noncomputable def wb17_11_3 : PLift (cBS2 17 11 3 = 24) := ⟨by decide +kernel⟩
lemma w17_11_3 : cS2 mc 17 11 3 = 24 := (cBS2_eq 17 11 3).symm.trans wb17_11_3.down
noncomputable def wb17_11_4 : PLift (cBS2 17 11 4 = 7) := ⟨by decide +kernel⟩
lemma w17_11_4 : cS2 mc 17 11 4 = 7 := (cBS2_eq 17 11 4).symm.trans wb17_11_4.down
noncomputable def wb17_11_5 : PLift (cBS2 17 11 5 = 1) := ⟨by decide +kernel⟩
lemma w17_11_5 : cS2 mc 17 11 5 = 1 := (cBS2_eq 17 11 5).symm.trans wb17_11_5.down
noncomputable def wb17_11_6 : PLift (cBS2 17 11 6 = 1) := ⟨by decide +kernel⟩
lemma w17_11_6 : cS2 mc 17 11 6 = 1 := (cBS2_eq 17 11 6).symm.trans wb17_11_6.down
noncomputable def wb17_12_0 : PLift (cBS2 17 12 0 = 85) := ⟨by decide +kernel⟩
lemma w17_12_0 : cS2 mc 17 12 0 = 85 := (cBS2_eq 17 12 0).symm.trans wb17_12_0.down
noncomputable def wb17_12_1 : PLift (cBS2 17 12 1 = 22) := ⟨by decide +kernel⟩
lemma w17_12_1 : cS2 mc 17 12 1 = 22 := (cBS2_eq 17 12 1).symm.trans wb17_12_1.down
noncomputable def wb17_12_2 : PLift (cBS2 17 12 2 = 24) := ⟨by decide +kernel⟩
lemma w17_12_2 : cS2 mc 17 12 2 = 24 := (cBS2_eq 17 12 2).symm.trans wb17_12_2.down
noncomputable def wb17_12_3 : PLift (cBS2 17 12 3 = 7) := ⟨by decide +kernel⟩
lemma w17_12_3 : cS2 mc 17 12 3 = 7 := (cBS2_eq 17 12 3).symm.trans wb17_12_3.down
noncomputable def wb17_12_4 : PLift (cBS2 17 12 4 = 1) := ⟨by decide +kernel⟩
lemma w17_12_4 : cS2 mc 17 12 4 = 1 := (cBS2_eq 17 12 4).symm.trans wb17_12_4.down
noncomputable def wb17_12_5 : PLift (cBS2 17 12 5 = 1) := ⟨by decide +kernel⟩
lemma w17_12_5 : cS2 mc 17 12 5 = 1 := (cBS2_eq 17 12 5).symm.trans wb17_12_5.down
noncomputable def wb17_13_0 : PLift (cBS2 17 13 0 = 32) := ⟨by decide +kernel⟩
lemma w17_13_0 : cS2 mc 17 13 0 = 32 := (cBS2_eq 17 13 0).symm.trans wb17_13_0.down
noncomputable def wb17_13_1 : PLift (cBS2 17 13 1 = 2) := ⟨by decide +kernel⟩
lemma w17_13_1 : cS2 mc 17 13 1 = 2 := (cBS2_eq 17 13 1).symm.trans wb17_13_1.down
noncomputable def wb17_13_2 : PLift (cBS2 17 13 2 = 7) := ⟨by decide +kernel⟩
lemma w17_13_2 : cS2 mc 17 13 2 = 7 := (cBS2_eq 17 13 2).symm.trans wb17_13_2.down
noncomputable def wb17_13_3 : PLift (cBS2 17 13 3 = 1) := ⟨by decide +kernel⟩
lemma w17_13_3 : cS2 mc 17 13 3 = 1 := (cBS2_eq 17 13 3).symm.trans wb17_13_3.down
noncomputable def wb17_13_4 : PLift (cBS2 17 13 4 = 1) := ⟨by decide +kernel⟩
lemma w17_13_4 : cS2 mc 17 13 4 = 1 := (cBS2_eq 17 13 4).symm.trans wb17_13_4.down
noncomputable def wb17_14_0 : PLift (cBS2 17 14 0 = 11) := ⟨by decide +kernel⟩
lemma w17_14_0 : cS2 mc 17 14 0 = 11 := (cBS2_eq 17 14 0).symm.trans wb17_14_0.down
noncomputable def wb17_14_1 : PLift (cBS2 17 14 1 = 0) := ⟨by decide +kernel⟩
lemma w17_14_1 : cS2 mc 17 14 1 = 0 := (cBS2_eq 17 14 1).symm.trans wb17_14_1.down
noncomputable def wb17_14_2 : PLift (cBS2 17 14 2 = 1) := ⟨by decide +kernel⟩
lemma w17_14_2 : cS2 mc 17 14 2 = 1 := (cBS2_eq 17 14 2).symm.trans wb17_14_2.down
noncomputable def wb17_14_3 : PLift (cBS2 17 14 3 = 1) := ⟨by decide +kernel⟩
lemma w17_14_3 : cS2 mc 17 14 3 = 1 := (cBS2_eq 17 14 3).symm.trans wb17_14_3.down
noncomputable def wb17_15_0 : PLift (cBS2 17 15 0 = 6) := ⟨by decide +kernel⟩
lemma w17_15_0 : cS2 mc 17 15 0 = 6 := (cBS2_eq 17 15 0).symm.trans wb17_15_0.down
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
lemma w17_0 : cS1 mc 17 0 = 79081 := by
  simp [cS1, Finset.sum_range_succ, w17_0_0, w17_0_1, w17_0_2, w17_0_3, w17_0_4, w17_0_5, w17_0_6,
    w17_0_7, w17_0_8, w17_0_9, w17_0_10, w17_0_11, w17_0_12, w17_0_13, w17_0_14, w17_0_15,
    w17_0_16, w17_0_17]
lemma w17_1 : cS1 mc 17 1 = 68963 := by
  simp [cS1, Finset.sum_range_succ, w17_1_0, w17_1_1, w17_1_2, w17_1_3, w17_1_4, w17_1_5, w17_1_6,
    w17_1_7, w17_1_8, w17_1_9, w17_1_10, w17_1_11, w17_1_12, w17_1_13, w17_1_14, w17_1_15,
    w17_1_16]
lemma w17_2 : cS1 mc 17 2 = 49332 := by
  simp [cS1, Finset.sum_range_succ, w17_2_0, w17_2_1, w17_2_2, w17_2_3, w17_2_4, w17_2_5, w17_2_6,
    w17_2_7, w17_2_8, w17_2_9, w17_2_10, w17_2_11, w17_2_12, w17_2_13, w17_2_14, w17_2_15]
lemma w17_3 : cS1 mc 17 3 = 35666 := by
  simp [cS1, Finset.sum_range_succ, w17_3_0, w17_3_1, w17_3_2, w17_3_3, w17_3_4, w17_3_5, w17_3_6,
    w17_3_7, w17_3_8, w17_3_9, w17_3_10, w17_3_11, w17_3_12, w17_3_13, w17_3_14]
lemma w17_4 : cS1 mc 17 4 = 24474 := by
  simp [cS1, Finset.sum_range_succ, w17_4_0, w17_4_1, w17_4_2, w17_4_3, w17_4_4, w17_4_5, w17_4_6,
    w17_4_7, w17_4_8, w17_4_9, w17_4_10, w17_4_11, w17_4_12, w17_4_13]
lemma w17_5 : cS1 mc 17 5 = 16310 := by
  simp [cS1, Finset.sum_range_succ, w17_5_0, w17_5_1, w17_5_2, w17_5_3, w17_5_4, w17_5_5, w17_5_6,
    w17_5_7, w17_5_8, w17_5_9, w17_5_10, w17_5_11, w17_5_12]
lemma w17_6 : cS1 mc 17 6 = 10494 := by
  simp [cS1, Finset.sum_range_succ, w17_6_0, w17_6_1, w17_6_2, w17_6_3, w17_6_4, w17_6_5, w17_6_6,
    w17_6_7, w17_6_8, w17_6_9, w17_6_10, w17_6_11]
lemma w17_7 : cS1 mc 17 7 = 6466 := by
  simp [cS1, Finset.sum_range_succ, w17_7_0, w17_7_1, w17_7_2, w17_7_3, w17_7_4, w17_7_5, w17_7_6,
    w17_7_7, w17_7_8, w17_7_9, w17_7_10]
lemma w17_8 : cS1 mc 17 8 = 3771 := by
  simp [cS1, Finset.sum_range_succ, w17_8_0, w17_8_1, w17_8_2, w17_8_3, w17_8_4, w17_8_5, w17_8_6,
    w17_8_7, w17_8_8, w17_8_9]
lemma w17_9 : cS1 mc 17 9 = 2045 := by
  simp [cS1, Finset.sum_range_succ, w17_9_0, w17_9_1, w17_9_2, w17_9_3, w17_9_4, w17_9_5, w17_9_6,
    w17_9_7, w17_9_8]
lemma w17_10 : cS1 mc 17 10 = 1002 := by
  simp [cS1, Finset.sum_range_succ, w17_10_0, w17_10_1, w17_10_2, w17_10_3, w17_10_4, w17_10_5,
    w17_10_6, w17_10_7]
lemma w17_11 : cS1 mc 17 11 = 422 := by
  simp [cS1, Finset.sum_range_succ, w17_11_0, w17_11_1, w17_11_2, w17_11_3, w17_11_4, w17_11_5,
    w17_11_6]
lemma w17_12 : cS1 mc 17 12 = 140 := by
  simp [cS1, Finset.sum_range_succ, w17_12_0, w17_12_1, w17_12_2, w17_12_3, w17_12_4, w17_12_5]
lemma w17_13 : cS1 mc 17 13 = 43 := by
  simp [cS1, Finset.sum_range_succ, w17_13_0, w17_13_1, w17_13_2, w17_13_3, w17_13_4]
lemma w17_14 : cS1 mc 17 14 = 13 := by
  simp [cS1, Finset.sum_range_succ, w17_14_0, w17_14_1, w17_14_2, w17_14_3]
lemma w17_15 : cS1 mc 17 15 = 7 := by
  simp [cS1, Finset.sum_range_succ, w17_15_0, w17_15_1, w17_15_2]
lemma w17_16 : cS1 mc 17 16 = 0 := by
  simp [cS1, Finset.sum_range_succ, w17_16_0, w17_16_1]
lemma w17_17 : cS1 mc 17 17 = 1 := by
  simp [cS1, w17_17_0]
lemma w17 : cF mc 17 = 298230 := by
  simp [cF, Finset.sum_range_succ, w17_0, w17_1, w17_2, w17_3, w17_4, w17_5, w17_6, w17_7, w17_8,
    w17_9, w17_10, w17_11, w17_12, w17_13, w17_14, w17_15, w17_16, w17_17]

lemma a0 : a 0 = 0 :=
  (((a_eq 0).trans (card_V_W mc (0 + 2))).trans (card_W mc (0 + 2))).trans w2
/-- Controls: the entry's first terms a(1), ..., a(15). -/
lemma a1 : a 1 = 2 :=
  (((a_eq 1).trans (card_V_W mc (1 + 2))).trans (card_W mc (1 + 2))).trans w3
lemma a2 : a 2 = 5 :=
  (((a_eq 2).trans (card_V_W mc (2 + 2))).trans (card_W mc (2 + 2))).trans w4
lemma a3 : a 3 = 40 :=
  (((a_eq 3).trans (card_V_W mc (3 + 2))).trans (card_W mc (3 + 2))).trans w5
lemma a4 : a 4 = 207 :=
  (((a_eq 4).trans (card_V_W mc (4 + 2))).trans (card_W mc (4 + 2))).trans w6
lemma a5 : a 5 = 778 :=
  (((a_eq 5).trans (card_V_W mc (5 + 2))).trans (card_W mc (5 + 2))).trans w7
lemma a6 : a 6 = 2199 :=
  (((a_eq 6).trans (card_V_W mc (6 + 2))).trans (card_W mc (6 + 2))).trans w8
lemma a7 : a 7 = 5126 :=
  (((a_eq 7).trans (card_V_W mc (7 + 2))).trans (card_W mc (7 + 2))).trans w9
lemma a8 : a 8 = 10501 :=
  (((a_eq 8).trans (card_V_W mc (8 + 2))).trans (card_W mc (8 + 2))).trans w10
lemma a9 : a 9 = 19630 :=
  (((a_eq 9).trans (card_V_W mc (9 + 2))).trans (card_W mc (9 + 2))).trans w11
lemma a10 : a 10 = 34274 :=
  (((a_eq 10).trans (card_V_W mc (10 + 2))).trans (card_W mc (10 + 2))).trans w12
lemma a11 : a 11 = 56754 :=
  (((a_eq 11).trans (card_V_W mc (11 + 2))).trans (card_W mc (11 + 2))).trans w13
lemma a12 : a 12 = 90071 :=
  (((a_eq 12).trans (card_V_W mc (12 + 2))).trans (card_W mc (12 + 2))).trans w14
lemma a13 : a 13 = 138042 :=
  (((a_eq 13).trans (card_V_W mc (13 + 2))).trans (card_W mc (13 + 2))).trans w15
lemma a14 : a 14 = 205453 :=
  (((a_eq 14).trans (card_V_W mc (14 + 2))).trans (card_W mc (14 + 2))).trans w16
lemma a15 : a 15 = 298230 :=
  (((a_eq 15).trans (card_V_W mc (15 + 2))).trans (card_W mc (15 + 2))).trans w17

lemma rec_big (k : ℕ) :
    a (k + 16) + 28 * a (k + 14) + 70 * a (k + 12) + 28 * a (k + 10) + a (k + 8) =
      8 * a (k + 15) + 56 * a (k + 13) + 56 * a (k + 11) + 8 * a (k + 9) := by
  have h := lev0 mc inv0 inv1 inv2 inv3 inv4 inv5 inv6 inv7 (k + 10) (by omega)
  have e0 := a_eq (k + 8)
  have e1 := a_eq (k + 9)
  have e2 := a_eq (k + 10)
  have e3 := a_eq (k + 11)
  have e4 := a_eq (k + 12)
  have e5 := a_eq (k + 13)
  have e6 := a_eq (k + 14)
  have e7 := a_eq (k + 15)
  have e8 := a_eq (k + 16)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h e0 e1 e2 e3 e4 e5 e6 e7 e8
  omega

lemma recur (n : ℕ) (hn : 11 < n) :
    (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  rcases Nat.lt_or_ge n 16 with h | h
  · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 16 := ⟨n - 16, by omega⟩
    rw [show k + 16 - 1 = k + 15 by omega, show k + 16 - 2 = k + 14 by omega, show k + 16 - 3 = k + 13 by omega, show k + 16 - 4 = k + 12 by omega, show k + 16 - 5 = k + 11 by omega, show k + 16 - 6 = k + 10 by omega, show k + 16 - 7 = k + 9 by omega, show k + 16 - 8 = k + 8 by omega]
    have := rec_big k
    omega

lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 8 : PowerSeries ℤ) =
    X * (2 - 11 * X + 56 * X ^ 2 - 85 * X ^ 3 + 102 * X ^ 4 - 231 * X ^ 5 + 302 * X ^ 6 - 129 * X ^ 7 - 44 * X ^ 8 + 49 * X ^ 9 - 10 * X ^ 10) := by
  have e : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 8 : PowerSeries ℤ) =
      PowerSeries.mk (fun n => (a n : ℤ))
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 8 * X ^ 1
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 28 * X ^ 2
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 56 * X ^ 3
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 70 * X ^ 4
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 56 * X ^ 5
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 28 * X ^ 6
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 8 * X ^ 7
      + PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 8 := by
    simp only [map_ofNat]
    ring
  have hN : (X * (2 - 11 * X + 56 * X ^ 2 - 85 * X ^ 3 + 102 * X ^ 4 - 231 * X ^ 5 + 302 * X ^ 6 - 129 * X ^ 7 - 44 * X ^ 8 + 49 * X ^ 9 - 10 * X ^ 10) :
      PowerSeries ℤ) =
      C 2 * X ^ 1 - C 11 * X ^ 2 + C 56 * X ^ 3 - C 85 * X ^ 4 + C 102 * X ^ 5 - C 231 * X ^ 6 + C 302 * X ^ 7 - C 129 * X ^ 8 - C 44 * X ^ 9 + C 49 * X ^ 10 - C 10 * X ^ 11 := by
    simp only [map_ofNat]
    ring
  rw [e, hN]
  ext m
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_mul_C]
  rcases Nat.lt_or_ge m 12 with hm | hm
  · interval_cases m <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 12 := ⟨m - 12, by omega⟩
    have r := recur (j + 12) (by omega)
    simp only [show 1 ≤ j + 12 by omega,
      show 2 ≤ j + 12 by omega,
      show 3 ≤ j + 12 by omega,
      show 4 ≤ j + 12 by omega,
      show 5 ≤ j + 12 by omega,
      show 6 ≤ j + 12 by omega,
      show 7 ≤ j + 12 by omega,
      show 8 ≤ j + 12 by omega,
      show 9 ≤ j + 12 by omega,
      show 10 ≤ j + 12 by omega,
      show 11 ≤ j + 12 by omega,
      if_true,
      show j + 12 - 1 = j + 11 by omega,
      show j + 12 - 2 = j + 10 by omega,
      show j + 12 - 3 = j + 9 by omega,
      show j + 12 - 4 = j + 8 by omega,
      show j + 12 - 5 = j + 7 by omega,
      show j + 12 - 6 = j + 6 by omega,
      show j + 12 - 7 = j + 5 by omega,
      show j + 12 - 8 = j + 4 by omega,
      show j + 12 - 9 = j + 3 by omega,
      show j + 12 - 10 = j + 2 by omega,
      show j + 12 - 11 = j + 1 by omega] at r ⊢
    simp
    linear_combination r

theorem sol : type_of% @OMA.S_oeis_a183910.main := ⟨gf, recur⟩

end OMA.P183910

theorem OMA.solution : type_of% @OMA.S_oeis_a183910.main := OMA.P183910.sol
