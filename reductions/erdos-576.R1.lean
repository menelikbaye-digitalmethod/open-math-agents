import OMAStatements.S_erdos_576
import Mathlib

/-!
Reduction erdos-576.R1: split ex(n; Q3) is Theta(n^(8/5)) into its two halves.

H1 is the upper bound ex(n; Q3) <= C * n^(8/5) eventually. This half is a known
theorem of Erdos and Simonovits (1970), quoted on the source page; what is missing
here is only its formalization.

H2 is the matching lower bound c * n^(8/5) <= ex(n; Q3) eventually. This is the
open part of Erdos Problem 576: the best known lower bound is of order n^(3/2).
-/

namespace OMA.R_erdos_576_R1

open Filter

/-- Upper half: ex(n; Q3) is eventually at most C * n^(8/5). -/
def H1 : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (OMA.S_erdos_576.ex n : ℝ) ≤ C * (n : ℝ) ^ ((8 : ℝ) / 5)

/-- Lower half: ex(n; Q3) is eventually at least c * n^(8/5). -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ ((8 : ℝ) / 5) ≤ (OMA.S_erdos_576.ex n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_576.main := by
  rintro ⟨C, hC, hU⟩ ⟨c, hc, hL⟩
  exact ⟨c, hc, C, hC, hL.and hU⟩

end OMA.R_erdos_576_R1
