import Mathlib

/-!
# Notion of positivity in Q(q)

Source: https://mathoverflow.net/questions/52355
Credit: @zarnab222-dev

With the quantum integers [k] = (q^k - q^(-k))/(q - q^(-1)), the source states that [2], [3] and 1/[6]
are non-negative in a proposed sense but that [2][3]/[6] = q^2/(1 - q^2 + q^4) is not.
This states only the identity [2][3]/[6] = q^2/(1 - q^2 + q^4) asserted there, as an identity of rational
functions checked at every real q other than 0, 1, -1 (where [k] is defined and [6] is nonzero); the
non-negativity assertions are not stated.
-/

namespace OMA.S_mo_52355

/-- The quantum integer [k] = (q^k - q^(-k))/(q - q^(-1)). -/
noncomputable def qint (k : ℕ) (q : ℝ) : ℝ := (q ^ k - (q ^ k)⁻¹) / (q - q⁻¹)

theorem main : ∀ q : ℝ, q ≠ 0 → q ≠ 1 → q ≠ -1 →
    qint 2 q * qint 3 q / qint 6 q = q ^ 2 / (1 - q ^ 2 + q ^ 4) := by
  sorry

end OMA.S_mo_52355
