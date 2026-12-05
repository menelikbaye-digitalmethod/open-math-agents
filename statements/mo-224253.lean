import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Diagonal multipartite partitions with odd coordinates

Source: https://mathoverflow.net/questions/224253
Credit: @tewald2024

Binzhou Xia asks for estimates or asymptotics for fixed positive dimension,
especially dimension two. Parts are unordered, may repeat, and have every
coordinate odd. We give a logarithmic estimate for each fixed dimension and
a multiplicative asymptotic up to a positive constant for dimension two.
For positive dimension the counted subtype is finite: every part contributes
at least one in each coordinate, so there are at most n parts and each
coordinate of each part is at most n.
-/

namespace OMA.S_mo_224253

noncomputable def diagonalCount (r n : ℕ) : ℕ := Nat.card
  {s : Multiset (Fin r → ℕ) //
    (∀ v ∈ s, ∀ i, Odd (v i)) ∧ ∀ i, (s.map (fun v => v i)).sum = n}

noncomputable def coefficient (r : ℕ) : ℝ :=
  (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (r + 1)) / 2 ^ r

open Filter

theorem main :
    (∀ r : ℕ, 0 < r →
      Tendsto (fun n : ℕ => Real.log (diagonalCount r n : ℝ) /
        (n : ℝ) ^ ((r : ℝ) / (r + 1))) atTop
        (nhds (((r : ℝ) + 1) * coefficient r ^ (1 / ((r : ℝ) + 1))))) ∧
    (∃ K : ℝ, 0 < K ∧
      Tendsto (fun n : ℕ => (diagonalCount 2 n : ℝ) /
        ((n : ℝ) ^ (-(49 : ℝ) / 36) *
          Real.exp (3 * coefficient 2 ^ (1 / (3 : ℝ)) * (n : ℝ) ^ (2 / (3 : ℝ)))))
        atTop (nhds K)) := by
  sorry

end OMA.S_mo_224253
