import Mathlib

/-!
# OEIS A304452: the b-solution of a complementary equation

A304452: Solution (b(n)) of the complementary equation in Comments.

The sequence of this entry is `b` below; its partner `a` is OEIS A304451.
The conjecture text in the Comments is shared by both entries (the catalogue
row of A304452 carries the same text as the row of A304451):

Conjectures: a(n)/n -> 5/2 and -1 <= 5/2 - a(n)/n <= 2 for n >= 1;
b(n)/n -> 5/3 and -1 <= 5/3 - b(n)/n <= 2 for n >= 1.

Start with b(0)=1 and a(0)=2. At each later index take for b the least positive
integer previously placed in neither sequence. Then set a(n)=b(n)+b(floor(n/2)).
The finite set of past values below includes zero to require a positive choice.
This is Clark Kimberling's defining recurrence and Peter J. C. Moses's program;
it reproduces the data of both entries (offset 0). The numerical example
following the definition contains transcription errors.

The statement has the same content as the merged statement of OEIS A304451:
both limits, and both two-sided bounds. Read literally for every n >= 1 the
bounds fail at small n (a(1)=4 and a(2)=8 give 5/2 - a(n)/n = -3/2, and b(1)=3
gives 5/3 - 3 = -4/3), so `main` states exactly for which n >= 1 each bound
holds: for a all n except 1 and 2, for b all n except 1.

https://oeis.org/A304452 and https://oeis.org/A304451.
-/
namespace OMA.S_oeis_a304452
open Finset

def used {n : ℕ} (f : Fin n → ℕ × ℕ) : Finset ℕ :=
  insert 0 (univ.image (fun i => (f i).1) ∪ univ.image (fun i => (f i).2))

noncomputable def mex (s : Finset ℕ) := sInf {k : ℕ | k ∉ s}

noncomputable def entry : ℕ → ℕ × ℕ
  | 0 => (1,2)
  | n+1 =>
    let t := mex (used (fun i : Fin (n+1) => entry i))
    (t,t+(entry ((n+1)/2)).1)
termination_by n => n
decreasing_by all_goals omega

noncomputable def b (n : ℕ) := (entry n).1
noncomputable def a (n : ℕ) := (entry n).2

def bounds (x : ℝ) (f : ℕ → ℕ) (n : ℕ) : Prop :=
  -1 ≤ x-(f n:ℝ)/n ∧ x-(f n:ℝ)/n ≤ 2

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n:ℝ)/n) Filter.atTop (nhds (5/2)) ∧
    Filter.Tendsto (fun n : ℕ => (b n:ℝ)/n) Filter.atTop (nhds (5/3)) ∧
    (∀ n : ℕ, 0<n → (bounds (5/2) a n ↔ n≠1 ∧ n≠2)) ∧
    (∀ n : ℕ, 0<n → (bounds (5/3) b n ↔ n≠1)) := by sorry

end OMA.S_oeis_a304452
