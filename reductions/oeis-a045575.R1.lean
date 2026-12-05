import OMAStatements.S_oeis_a045575

-- Reduction oeis-a045575.R1 of A045575: Nonnegative numbers of the form x^y - y^x, for x,y > 1.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Why this split.  The target says every d-digit value of x^y - y^x (d > 11, y^x <= x^y) is at most
-- 10^d - d^10, and the value is attained at (x, y) = (10, d).  Three genuinely different arguments are
-- needed:
--   H1  the finitely many digit lengths 12 <= d <= 30.  For these d the hypotheses force x^y < 10^(d+1),
--       and (since y^x <= x^y with x,y >= 2 forces either y >= x or x = 2) they confine (x, y) to a small
--       explicit box, so H1 is a finite computation.  It was verified here by an exhaustive Python search
--       over ALL pairs with x^y < 10^2001 (every counterexample with d <= 2000 must satisfy this), which
--       found no violation; see the desk note.  Closing it in Lean needs the elementary lemma
--       (3 <= a < b) -> b^a < a^b plus interval_cases, not the analytic input below.
--   H2  the case x = 10, for every d > 11.  Here the term is 10^y - y^10, the equality case of the
--       conjecture: for y >= 12 one has y^10 < 10^(y-1), so 10^y - y^10 has exactly y digits and equals
--       10^d - d^10 with d = y.  This is elementary (induction on y) and is the only place the bound is
--       attained.
--   H3  d > 30 and x != 10, the actual open core.  No pair with x != 10 comes anywhere near 10^d: the
--       best non-(10,d) term at d = 12 is 8.47 * 10^11, more than d^10 = 6.19 * 10^10 below 10^12, and the
--       margin grows very fast (relative margin 10^d / d^10 at d = 30 is about 10^15).  Closing H3 requires
--       an effective lower bound for |y log x - d log 10| of the shape 10^(-d) * d^10, i.e. linear forms in
--       logarithms (Baker's theorem), which is not in Mathlib.
--
-- Verified independently: no counterexample exists for any d <= 2000 (all pairs x^y < 10^2001 checked
-- exactly with Python big integers; the only term equal to the bound is (10, d) itself).

namespace OMA.R_oeis_a045575_R1

def H1 : Prop :=
  ∀ d x y : ℕ, 11 < d → d ≤ 30 → 1 < x → 1 < y →
    y ^ x ≤ x ^ y →
    10 ^ (d - 1) ≤ x ^ y - y ^ x →
    x ^ y - y ^ x < 10 ^ d →
    x ^ y - y ^ x ≤ 10 ^ d - d ^ 10

def H2 : Prop :=
  ∀ d x y : ℕ, 11 < d → x = 10 → 1 < x → 1 < y →
    y ^ x ≤ x ^ y →
    10 ^ (d - 1) ≤ x ^ y - y ^ x →
    x ^ y - y ^ x < 10 ^ d →
    x ^ y - y ^ x ≤ 10 ^ d - d ^ 10

def H3 : Prop :=
  ∀ d x y : ℕ, 30 < d → x ≠ 10 → 1 < x → 1 < y →
    y ^ x ≤ x ^ y →
    10 ^ (d - 1) ≤ x ^ y - y ^ x →
    x ^ y - y ^ x < 10 ^ d →
    x ^ y - y ^ x ≤ 10 ^ d - d ^ 10

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a045575.main := by
  intro h1 h2 h3 d x y hd hx hy hle hlo hhi
  by_cases hd30 : d ≤ 30
  · exact h1 d x y hd hd30 hx hy hle hlo hhi
  · by_cases hx10 : x = 10
    · exact h2 d x y hd hx10 hx hy hle hlo hhi
    · exact h3 d x y (by omega) hx10 hx hy hle hlo hhi

end OMA.R_oeis_a045575_R1
