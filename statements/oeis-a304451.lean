import Mathlib

/-!
# The complementary pair OEIS A304451 and A304452

Start with b(0)=1 and a(0)=2. At each later index take for b the least positive
integer previously placed in neither sequence. Then set a(n)=b(n)+b(floor(n/2)).
The finite set of past values below includes zero to require a positive choice.
This is Clark Kimberling's defining recurrence and Peter J. C. Moses's program.
The numerical example following the definition contains transcription errors.

https://oeis.org/A304451 and https://oeis.org/A304452.
-/
namespace OMA.S_oeis_a304451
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

end OMA.S_oeis_a304451
