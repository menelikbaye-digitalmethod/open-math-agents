import Mathlib

namespace OMA.S_oeis_a269526

noncomputable def mex (s : Finset ℕ) : ℕ := sInf {n : ℕ | n ∉ s}

def used (F : ℕ → ℕ → ℕ) (c r : ℕ) : Finset ℕ :=
  (Finset.range r).image (F c)

def external (F : ℕ → ℕ → ℕ) (c r : ℕ) : Finset ℕ :=
  (Finset.range c).biUnion fun j =>
    {F j r, F j (r+(c-j))} ∪ (if c-j ≤ r then {F j (r-(c-j))} else ∅)

/-- The three directions into earlier columns and earlier cells in the current
column give the previously entered queen moves under upwards antidiagonal order. -/
def Law (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ c r, F c r = mex (used F c r ∪ external F c r)

/-- Zero-based column c, row r, with the least admissible nonnegative value. -/
noncomputable def T (c r : ℕ) : ℕ :=
  mex (used (fun _ t => if _h : t < r then T c t else 0) c r ∪
       external (fun j t => if _h : j < c then T j t else 0) c r)
termination_by (c,r)

/-- Jones’s positive, one-based array in its original row, column convention. -/
noncomputable def A (n k : ℕ) : ℕ := T (k-1) (n-1)+1

def AddPeriodic (f : ℕ → ℕ) : Prop :=
  ∃ R P : ℕ, 0 < P ∧ ∀ r ≥ R, f (r+P)=f r+P

theorem main :
    (∀ c : ℕ, AddPeriodic (T c)) ∧
    (∀ k : ℕ, 0<k → ∃ R P : ℕ, 0<P ∧ ∀ n ≥ R,
      (A (n+P+1) k:ℤ)-A (n+P) k = (A (n+1) k:ℤ)-A n k) ∧
    ((A 7 4:ℤ)-A 6 4 = -4 ∧ (A 71 4:ℤ)-A 70 4 = -1) ∧
    (∀ r ≥ 139, T 9 (r+64)=T 9 r+64) ∧
    (¬∃ R : ℕ, ∀ r ≥ R, T 9 (r+16)=T 9 r+16) ∧
    (¬∃ (R : ℕ) (C : ℤ), ∀ r ≥ R, (T 9 (r+16):ℤ)=(T 9 r:ℤ)+C) ∧
    (¬∃ q : Polynomial ℚ, PowerSeries.mk (fun r => (T 9 r:ℚ)) *
      (1-PowerSeries.X) * (1-PowerSeries.X^16) = (q:PowerSeries ℚ)) := by
  sorry

end OMA.S_oeis_a269526
