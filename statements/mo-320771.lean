import Mathlib

/-!
# Cyclic row minors of an upper triangular matrix

Source: https://mathoverflow.net/questions/320771
Credit: @pq321

Indices start at zero. The source orders a subset starting at row one and
compares the internal gaps of a longest initial segment with gaps starting
outside it. We compare gaps that have a successor in the given ordered list.
The full list passes this comparison vacuously, so it is itself a longest
initial segment under the literal wording. In the two-element case there is
only one order starting at the specified row and no tie to resolve.
-/

namespace OMA.S_mo_320771

def shiftRow {h : ℕ} (s i : Fin h) : Fin h :=
  ⟨(i.val + s.val) % h, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def gap {h : ℕ} (a b : Fin h) : ℕ :=
  (a.val - b.val) + (b.val - a.val)

def separated {d h : ℕ} (rows : Fin d → Fin h) (s : ℕ) : Prop :=
  ∀ j i : Fin d, ∀ hj : j.val + 1 < d, ∀ hi : i.val + 1 < d,
    j.val + 1 < s → s ≤ i.val →
      gap (rows j) (rows ⟨j.val + 1, hj⟩) <
        gap (rows i) (rows ⟨i.val + 1, hi⟩)

def longestPrefix {d h : ℕ} (rows : Fin d → Fin h) : Prop :=
  ∃ s, 2 ≤ s ∧ s ≤ d ∧ separated rows s ∧
    ∀ t, 2 ≤ t → t ≤ d → separated rows t → t ≤ s

def aperiodic {d h : ℕ} (rows : Fin d → Fin h) : Prop :=
  ∀ s : Fin h, 0 < s.val → s.val < h - 1 →
    ¬ (∀ x : Fin h, (∃ i, rows i = x) ↔ (∃ i, shiftRow s (rows i) = x))

def minor {K : Type} {h d k : ℕ} (A : Matrix (Fin h) (Fin h) K)
    (rows : Fin d → Fin h) (hk : k ≤ d) (hh : k ≤ h) (s : Fin h) :
    Matrix (Fin k) (Fin k) K :=
  fun i j => A (shiftRow s (rows (Fin.castLE hk i))) (Fin.castLE hh j)

theorem main : ∀ (K : Type) [Field K] (h d : ℕ) (hd : d ≤ h)
    (A : Matrix (Fin h) (Fin h) K) (rows : Fin d → Fin h),
    A.det ≠ 0 → (∀ i j, j < i → A i j = 0) →
    (∀ i : Fin h, i.val = 0 → A i i = 1) →
    Function.Injective rows → (∀ i : Fin d, i.val = 0 → (rows i).val = 0) →
    longestPrefix rows → aperiodic rows →
    ∀ k, 1 ≤ k → ∀ hk : k ≤ d, ∃ s : Fin h,
      (minor A rows hk (Nat.le_trans hk hd) s).det ≠ 0 := by
  sorry

end OMA.S_mo_320771
