import FormalConjectures.ErdosProblems.«323»

/-!
Reduction R1 for the case $k > 2$ of Erdos Problem 323: the count of integers
up to $x$ that are a sum of $k$ nonnegative $k$-th powers is $o(x)$. The
exponents are split into the small cases $3 \le k \le 5$ and the large cases
$k \ge 6$, and the two bounds are combined by a case split on $k < 6$.
-/

namespace OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1

/-- The small exponents $3 \le k \le 5$: for these $k$ the count of integers
up to $x$ that are a sum of $k$ nonnegative $k$-th powers is $o(x)$. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 < k → k < 6 →
    Asymptotics.IsLittleO Filter.atTop (fun x : ℕ => (Erdos323.f k k x : ℝ))
      (fun x : ℕ => (x : ℝ))

/-- The large exponents $k \ge 6$: for these $k$ the count of integers
up to $x$ that are a sum of $k$ nonnegative $k$-th powers is $o(x)$. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    Asymptotics.IsLittleO Filter.atTop (fun x : ℕ => (Erdos323.f k k x : ℝ))
      (fun x : ℕ => (x : ℝ))

theorem main : H1 → H2 → type_of% @Erdos323.erdos_323.variants.k_gt_2 := by
  intro h1 h2 k hk
  rcases lt_or_ge k 6 with h | h
  · exact h1 k hk h
  · exact h2 k h

end OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1
