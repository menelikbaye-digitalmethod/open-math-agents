import Mathlib

/-!
# Hook-content formula for odd and even cycles

Source: https://mathoverflow.net/questions/263680/hooks-and-contents-part-ii
Credit: @romechenko

We count fixed points as odd cycles. The extra factor in the two-variable
formula is the coefficient of degree `r` in the binomial series with
exponent `-(q - t^2)/2`. Setting `q = t^2` recovers the hook-content
formula from the preceding MathOverflow question.
-/

namespace OMA.S_mo_263680

open scoped BigOperators

def diagram {m : ℕ} (p : Nat.Partition m) : YoungDiagram :=
  YoungDiagram.ofRowLens (p.parts.sort (· ≥ ·))
    (Multiset.pairwise_sort _ _).sortedGE

def hookLength (d : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (d.rowLen c.1 - (c.2 + 1)) + (d.colLen c.2 - (c.1 + 1)) + 1

def hookContentSum (m : ℕ) (t : ℚ) : ℚ :=
  ∑ p : Nat.Partition m, ∏ c ∈ (diagram p).cells,
    (t + (c.2 : ℚ) - (c.1 : ℚ)) / (hookLength (diagram p) c : ℚ)

noncomputable def binomialCoefficient (x : ℚ) (r : ℕ) : ℚ :=
  (ascPochhammer ℚ r).eval x / (r.factorial : ℚ)

theorem main :
    ∀ (n : ℕ) (t q : ℚ),
      (∑ σ : Equiv.Perm (Fin n),
        t ^ (σ.partition.parts.filter Odd).card * q ^ (σ.partition.parts.filter Even).card) /
        (n.factorial : ℚ) =
      ∑ r ∈ Finset.range (n / 2 + 1),
        binomialCoefficient ((q - t ^ 2) / 2) r * hookContentSum (n - 2 * r) t := by
  sorry

end OMA.S_mo_263680
