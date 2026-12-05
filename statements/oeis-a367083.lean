import Mathlib

namespace OMA.S_oeis_a367083

noncomputable def alpha : ℝ := Real.log 3 / Real.log 4
noncomputable def beta : ℝ := 1-alpha
noncomputable def c : ℝ := 1/beta
noncomputable def delta : ℝ := 5-c
noncomputable def eps : ℝ := 1/delta-5
noncomputable def zeta : ℝ := 1-eps
noncomputable def omegaSlope : ℝ := 1/zeta-2

end OMA.S_oeis_a367083

namespace OMA.S_oeis_a367083

/-- A367083 is the increasing union, with the common zeroth power counted once. -/
def inMerge (v : ℕ) : Prop := (∃ i : ℕ, 3^i=v) ∨ (∃ j : ℕ, 4^j=v)

noncomputable def earlier (v : ℕ) : Finset ℕ := by
  classical exact (Finset.range v).filter inMerge

def oddAt (k : ℕ) : Prop := ∃ v : ℕ, inMerge v ∧ (earlier v).card=k ∧ Odd v

def oddPair (k : ℕ) : Prop := oddAt k ∧ oddAt (k+1)

noncomputable def F (s : ℝ) (n : ℕ) : ℕ := ⌊(n:ℝ)*s⌋₊

noncomputable def hit (s : ℝ) : ℕ → ℕ := F (1/s)

noncomputable def boundary (n : ℕ) := 2*hit beta n-n
noncomputable def groupLen (n : ℕ) := boundary (n+1)-boundary n
noncomputable def shortAt : ℕ → ℕ := hit delta
noncomputable def runLen (j : ℕ) := shortAt (j+1)-shortAt j-1
noncomputable def fourAt : ℕ → ℕ := hit zeta
noncomputable def doubleAt (j : ℕ) := 2*hit omegaSlope (j+1)+(j+1)
noncomputable def doubleGap (j : ℕ) := doubleAt (j+1)-doubleAt j

noncomputable def countValue (w : ℕ → ℕ) (v n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => w i=v)).card

def frequency (w : ℕ → ℕ) (v : ℕ) (r : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ => (countValue w v n : ℝ)/n) Filter.atTop (nhds r)

end OMA.S_oeis_a367083

namespace OMA.S_oeis_a367083

/-- Positive four-powers between the odd powers at two consecutive
odd-pair starts. A four-power 4^(j+1) below 3^i necessarily has j<i. -/
noncomputable def foursInGroup (n : ℕ) : Finset ℕ :=
  (Finset.range (hit beta (n+1))).filter fun j =>
    3^(hit beta n) < (4:ℕ)^(j+1) ∧ (4:ℕ)^(j+1) < 3^(hit beta (n+1))

end OMA.S_oeis_a367083

namespace OMA.S_oeis_a367083

/-- Hasler's nested run patterns in A367083 and A367084, including the
index of each two-five start and the limiting frequency of each gap. -/
def Statement : Prop :=
  (∀ k, oddPair k ↔ ∃ n, boundary n=k) ∧ StrictMono boundary ∧
  (∀ j : ℕ, ∃ i : ℕ, 4^j < 3^i ∧ 3^i < (4:ℕ)^(j+1)) ∧
  (∀ n, groupLen n=2*(foursInGroup n).card+1) ∧
  (∀ n, groupLen n=7 ∨ groupLen n=9) ∧
  (∀ i, groupLen i=7 ↔ ∃ j, shortAt j=i) ∧ StrictMono shortAt ∧
  (∀ j i, shortAt j < i → i < shortAt (j+1) → groupLen i=9) ∧
  (∀ i, runLen i=4 ∨ runLen i=5) ∧
  (∀ i, runLen i=4 ↔ ∃ j, fourAt j=i) ∧ StrictMono fourAt ∧
  (∀ i, runLen i=4 → runLen (i+1)=5) ∧
  (∀ i, runLen i=5 ∧ runLen (i+1)=5 ↔ ∃ j, doubleAt j=i) ∧ StrictMono doubleAt ∧
  (∀ j, doubleGap j=23 ∨ doubleGap j=25) ∧
  (∀ j, doubleGap j=23 ↔ ∃ t, hit (12-1/omegaSlope) t=j+1) ∧
  (boundary 0=0 ∧ groupLen 0=7 ∧ shortAt 0=0 ∧ runLen 0=4 ∧
    runLen 1=5 ∧ fourAt 0=0 ∧ doubleAt 0=23) ∧
  frequency groupLen 7 (5-c) ∧ frequency groupLen 9 (c-4) ∧
  frequency runLen 4 (1-eps) ∧ frequency runLen 5 eps ∧
  frequency doubleGap 23 (12-1/omegaSlope) ∧ frequency doubleGap 25 (1/omegaSlope-11)

theorem main : Statement := by sorry

end OMA.S_oeis_a367083
