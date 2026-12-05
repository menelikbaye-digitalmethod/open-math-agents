import Mathlib

namespace OMA.S_arxiv_1812_01424

/-- The order-2r derivative at zero of the coefficient of u^d in
(1-u)^2 / ((1-exp(x)u)(1-exp(-x)u)). -/
def factor (d r : ℕ) : ℕ :=
  if d = 0 then (if r = 0 then 1 else 0) else
    ∑ a ∈ Finset.range d, ∑ j ∈ Finset.Icc 1 r,
      2 * (2*r).choose (2*j) * (Int.natAbs ((2*a+1 : ℕ) - (d : ℤ)))^(2*(r-j))

/-- The q^n coefficient of the order-2r derivative of the product of the
normalized factors for part sizes 1 through b. -/
def marked : ℕ → ℕ → ℕ → ℕ
  | 0, n, r => if n = 0 ∧ r = 0 then 1 else 0
  | b+1, n, r =>
    ∑ d ∈ Finset.range (n/(b+1)+1), ∑ j ∈ Finset.range (r+1),
      (2*r).choose (2*j) * factor d j * marked b (n-(b+1)*d) (r-j)

/-- Multiplicities of the parts of sizes 1 through N, for a q^n coefficient. -/
abbrev Multiplicities (N n : ℕ) := Fin N → Fin (n+1)

def weight {N n : ℕ} (p : Multiplicities N n) : ℕ :=
  ∑ i, (i.val+1)*(p i).val

def durfee {N n : ℕ} (p : Multiplicities N n) : ℕ :=
  (Finset.univ.filter (fun i : Fin N =>
    i.val+1 ≤ ∑ j : Fin N, if i ≤ j then (p j).val else 0)).card

def crankMoment (N n r : ℕ) : ℕ :=
  ∑ p : Multiplicities N n, if weight p ≤ n then marked N (n-weight p) r else 0

def rankMoment (N n r : ℕ) : ℕ :=
  ∑ p : Multiplicities N n, if weight p ≤ n then marked (durfee p) (n-weight p) r else 0

theorem main : ∀ N k n : ℕ, 0 < N → Even k → 2 < k → 0 < n →
    rankMoment N n (k/2) < crankMoment N n (k/2) := by sorry

end OMA.S_arxiv_1812_01424
