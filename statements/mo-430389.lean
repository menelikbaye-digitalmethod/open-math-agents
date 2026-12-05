import Mathlib

/-! # A regular modulus for pointwise convergence to a Baire-one function

Sam Sanders, MathOverflow 430389, https://mathoverflow.net/questions/430389 .
Given the witnessing sequence, the question asks what regularity a modulus
can have. There exists a modulus on the whole unit square which is jointly
lower semicontinuous; no assertion is made that every choice of modulus has
this regularity. At zero tolerance the question imposes no condition.
-/

namespace OMA.S_mo_430389

abbrev I := Set.Icc (0 : ℝ) 1

theorem main : ∀ (u : ℕ → I → I) (f : I → I), (∀ n, Continuous (u n)) →
    (∀ x, Filter.Tendsto (fun n => u n x) Filter.atTop (nhds (f x))) →
    ∃ Ψ : I × I → ℕ, LowerSemicontinuous Ψ ∧
      ∀ x ε : I, 0 < ε.val → ∀ m ≥ Ψ (x, ε), dist (u m x) (f x) < ε.val := by
  sorry

end OMA.S_mo_430389
