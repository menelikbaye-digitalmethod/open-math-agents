import Mathlib

/-!
# When does analytic in the operator norm imply analytic in the trace class norm?

Source: https://mathoverflow.net/questions/209918
Credit: @pankajarm

What is stated: Question 2 of the post, in the form the asker suspects (finite rank and analytic
implies rank bounded). Let H be a complex Hilbert space, U an open connected subset of the complex
plane and W a map from the plane to the bounded operators on H that is analytic on U for the
operator norm. If every W z with z in U has finite rank (its range is finite dimensional), then
there is one natural number N with rank (W z) at most N for all z in U.
Reading choices: the nice region of the post is taken to be an open connected set (IsOpen and
IsPreconnected; the empty set is allowed and harmless), and analytic means AnalyticOnNhd for the
operator norm on H →L[ℂ] H. The rank of W z is Module.finrank of the range of W z; finite rank is
FiniteDimensional of that range. Separability of H is not needed, and trace class is automatic for
finite rank operators, so neither appears. The post asks for the bound along the boundary curve of
a compact region; the statement gives it on the whole open region.
Asks left out: the general question of which conditions give trace norm analyticity, and
Question 1 (what follows from analyticity of the trace alone).
How it is settled: proved. If the rank were unbounded, for each n some Gram minor of size n + 1
would be an analytic function on U that is not identically zero, so its zero set in U is
countable; the sets where rank is at most n lie in these zero sets and cover U, which would make
the nonempty open set U countable.
-/

namespace OMA.S_mo_209918

theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Set ℂ) (W : ℂ → (H →L[ℂ] H)),
    IsOpen U → IsPreconnected U → AnalyticOnNhd ℂ W U →
    (∀ z ∈ U, FiniteDimensional ℂ (LinearMap.range (W z : H →ₗ[ℂ] H))) →
    ∃ N : ℕ, ∀ z ∈ U, Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)) ≤ N := by sorry

end OMA.S_mo_209918
