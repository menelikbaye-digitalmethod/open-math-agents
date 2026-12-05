import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A327239: Equal frequencies of the gaps between ones in the Kolakoski sequence

Source: https://oeis.org/A327239 (David James Sycamore)
Credit: @Alienchisel

Start the Kolakoski sequence A000002 with 1, 2, 2. Record the distances
between successive positions of 1 (A013947). The conjecture says that
each of the distances 1, 2, and 3 has limiting frequency one third.
-/

namespace OMA.S_oeis_a327239

open Filter
open scoped Topology

/-- The first k + 2 runs of the Kolakoski sequence. -/
def kolakoskiPrefix : ℕ → List ℕ
  | 0 => [1, 2, 2]
  | k + 1 =>
    let word := kolakoskiPrefix k
    let runLength := (word[k + 2]?).getD 1
    let digit := if k % 2 = 0 then 1 else 2
    word ++ List.replicate runLength digit

/-- The Kolakoski sequence, indexed from zero. -/
def kolakoski (i : ℕ) : ℕ :=
  ((kolakoskiPrefix i)[i]?).getD 1

/-- The zero-based position of the i-th one, also counting ones from zero. -/
noncomputable def onePosition (i : ℕ) : ℕ :=
  Nat.nth (fun k => kolakoski k = 1) i

/-- Gap i is OEIS term a(i + 1). -/
noncomputable def gap (i : ℕ) : ℕ :=
  onePosition (i + 1) - onePosition i

/-- The fraction of the first n gaps that are equal to d. -/
noncomputable def frequency (d n : ℕ) : ℝ := by
  classical
  exact (((Finset.range n).filter fun i => gap i = d).card : ℝ) / (n : ℝ)

theorem main : ∀ d : ℕ, 1 ≤ d → d ≤ 3 →
    Tendsto (frequency d) atTop (𝓝 (1 / 3 : ℝ)) := by
  sorry

end OMA.S_oeis_a327239
