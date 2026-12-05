import Mathlib

/-!
# The rank-three Littlewood–Richardson interval

Maxime Pelletier and Nicolas Ressayre, *Some unexpected properties of
Littlewood-Richardson coefficients*, Proposition 9.
https://arxiv.org/abs/2005.09877

For partitions λ = (l₁, l₂, 0), μ = (m₁, m₂, 0), and ν of matching total
size, the Littlewood–Richardson coefficient counts the integral hives
with that boundary. The nine inequalities of the hive in Figures 1 and 2
constrain its unique interior label to a translated integer interval.
-/

namespace OMA.S_arxiv_2005_09877

def hiveInterior (l₁ l₂ m₁ m₂ n₁ n₂ : ℤ) : Set ℤ :=
  let L := l₁ + l₂
  let R := L + m₁ + m₂
  {x | x ≤ n₁ + l₁ ∧ R ≤ n₂ + x ∧ l₁ + m₁ ≤ x ∧
       l₁ + n₂ ≤ x ∧ L + m₂ ≤ x ∧ x ≤ n₁ + n₂ ∧
       n₁ + l₂ ≤ x ∧ x ≤ L + m₁ ∧ n₁ + n₂ ≤ x + m₂}

noncomputable def lrCoefficient (l₁ l₂ m₁ m₂ n₁ n₂ : ℤ) : ℕ :=
  (hiveInterior l₁ l₂ m₁ m₂ n₁ n₂).ncard

theorem main :
    ∀ (l₁ l₂ m₁ m₂ n₁ n₂ n₃ : ℤ),
    0 ≤ l₂ → l₂ ≤ l₁ → 0 ≤ m₂ → m₂ ≤ m₁ →
    0 ≤ n₃ → n₃ ≤ n₂ → n₂ ≤ n₁ →
    n₁ + n₂ + n₃ = l₁ + l₂ + m₁ + m₂ →
    lrCoefficient l₁ l₂ m₁ m₂ n₁ n₂ =
      (Finset.Icc
        (max (m₁ - l₂) (max m₂ (max (n₁ - l₁)
          (max (m₁ - n₃) (max (n₂ - l₂) (m₁ + m₂ - n₂))))))
        (min m₁ (min (n₁ - l₂) (m₁ + m₂ - n₃)))).card := by
  sorry

end OMA.S_arxiv_2005_09877
