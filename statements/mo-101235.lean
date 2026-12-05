import Mathlib

/-!
# Connected categories with pullbacks need not be weakly contractible

Source: https://mathoverflow.net/questions/101235
-/

namespace OMA.S_mo_101235

open CategoryTheory Limits Topology
open scoped Simplicial

/-- There exists a connected small category with pullbacks whose classifying space `|nerve C|`
is not weakly contractible. -/
theorem main :
    ∃ (C : Type) (_ : SmallCategory C),
      IsConnected C ∧ HasPullbacks C ∧
        ¬ (Nonempty |nerve C| ∧
          ∀ (n : ℕ) (x : |nerve C|), Subsingleton (HomotopyGroup.Pi n |nerve C| x)) := by
  sorry

end OMA.S_mo_101235
