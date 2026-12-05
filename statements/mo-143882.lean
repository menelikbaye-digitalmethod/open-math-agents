import Mathlib

/-!
# Half-length cycles in cubic graphs

Source: https://mathoverflow.net/questions/143882
Reference for the configuration model: https://arxiv.org/abs/math/0609802

For the upper bound, start at a vertex and choose the first edge
in at most three ways and later edges in at most two ways. Each
cycle has 2k descriptions when its length is k.

In the random pairing of stubs, the expected number is
(n falling k) * 6^k / (2k * (3n-1)(3n-3)⋯(3n-2k+1)).
With n = 2k, Stirling's formula gives order (4/3)^n / n.
Conditioning on simplicity changes this by bounded factors.
After fixing the cycle, the residual degrees are one on the cycle
and three elsewhere. Their simplicity probability tends to exp(-21/16),
and an edge of the fixed cycle is repeated with probability at most
k/(4k-1) by the union bound.
-/

namespace OMA.S_mo_143882

abbrev Cubic (n : ℕ) :=
  {G : SimpleGraph (Fin n) // ∀ v, Nat.card (G.neighborSet v) = 3}

def next {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

noncomputable def halfCycles (k : ℕ) (G : Cubic (2 * k)) : ℕ :=
  Nat.card {f : Fin k → Fin (2 * k) //
    Function.Injective f ∧ ∀ i, G.val.Adj (f i) (f (next i))} / (2 * k)

noncomputable def average (k : ℕ) : ℝ := by
  classical
  letI := Fintype.ofFinite (Cubic (2 * k))
  exact (∑ G : Cubic (2 * k), (halfCycles k G : ℝ)) / (Nat.card (Cubic (2 * k)) : ℝ)

theorem main :
    (∀ k : ℕ, 3 ≤ k → ∀ G : Cubic (2 * k), halfCycles k G ≤ 3 * 2 ^ (k - 2)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let scale := (4 / 3 : ℝ) ^ (2 * k) / (2 * (k : ℝ))
      c * scale ≤ average k ∧ average k ≤ C * scale) := by
  sorry

end OMA.S_mo_143882
