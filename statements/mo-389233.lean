import Mathlib

/-!
MathOverflow 389233. Tail asymptotics of the Durfee square identity.
https://mathoverflow.net/questions/389233
Credit: @marcusbuffett

For the tail starting at n, sum through m-1 explicitly and bound the
remainder by a geometric series starting with the actual m-th term. One
may advance m until the displayed ratio is below one, even near q = 1.
-/
namespace OMA.S_mo_389233

noncomputable def poch (q : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (1 - q^(i+1))

noncomputable def term (q : ℝ) (k : ℕ) : ℝ :=
  (∏' i : ℕ, (1-q^(i+1))) * q^(k^2) / (poch q k)^2

noncomputable def ratio (q : ℝ) (k : ℕ) : ℝ := q^(2*k+1) / (1-q^(k+1))^2

theorem main : ∀ q : ℝ, 0 < q → q < 1 → ∀ n s : ℕ,
    ratio q (n+s) < 1 →
    let initialSum := ∑ j ∈ Finset.range s, term q (n+j)
    initialSum + term q (n+s) ≤ ∑' j : ℕ, term q (n+j) ∧
    (∑' j : ℕ, term q (n+j)) ≤ initialSum + term q (n+s) / (1-ratio q (n+s)) := by sorry

end OMA.S_mo_389233
