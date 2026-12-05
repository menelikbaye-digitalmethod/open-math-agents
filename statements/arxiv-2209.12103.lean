import Mathlib

/-!
# The cubic-curve Cayley graph on (Z/p)^2 is triangle-free and K_{2,3}-free

Source: https://arxiv.org/abs/2209.12103, Theorem 3.2 (Xizhi Liu, Dhruv Mubayi and
David Munhá Correia, "Turán problems in pseudorandom graphs")

Let p ≠ 3 be a prime, H = (Z/p)^2 and S = {(x, x^3) : x ≠ 0}. The paper shows that the Cayley
graph Cay(H, S) is a (p - 1)-regular graph on p^2 vertices which contains neither a triangle nor a
copy of K_{2,3}, and whose second largest eigenvalue in absolute value is at most 2 * sqrt p + 1.

Only the combinatorial part of Theorem 3.2 is stated here: the graph is triangle-free, any two
distinct vertices have at most two common neighbours (which is exactly K_{2,3}-freeness, as the
graph has no loops), and every vertex has exactly p - 1 neighbours. The spectral clause
(the eigenvalue bound, which rests on a Weil-type character sum estimate) is not stated.

Modelling notes: the set S is symmetric because -(x, x^3) = (-x, (-x)^3), so the Cayley graph is a
simple graph; `cubicCayley p` has u adjacent to v exactly when v - u lies in S. The vertex set is
`ZMod p × ZMod p`, which has p^2 elements. Neighbourhoods are counted with `Set.ncard`.
-/

namespace OMA.S_arxiv_2209_12103

/-- The Cayley graph on `ZMod p × ZMod p` with connection set `{(x, x ^ 3) : x ≠ 0}`: `u` and `v`
are adjacent when `v - u = (x, x ^ 3)` for some nonzero `x`. -/
def cubicCayley (p : ℕ) : SimpleGraph (ZMod p × ZMod p) where
  Adj u v := ∃ x : ZMod p, x ≠ 0 ∧ v - u = (x, x ^ 3)
  symm := ⟨fun u v ⟨x, hx, h⟩ => ⟨-x, neg_ne_zero.mpr hx, by
    rw [← neg_sub, h]
    ext
    · rfl
    · simp only [Prod.snd_neg]; ring⟩⟩
  loopless := ⟨fun u ⟨x, hx, h⟩ => hx (by
    rw [sub_self] at h
    exact (congrArg Prod.fst h).symm)⟩

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 3 →
    (cubicCayley p).CliqueFree 3 ∧
    (∀ u v : ZMod p × ZMod p, u ≠ v →
      {w | (cubicCayley p).Adj u w ∧ (cubicCayley p).Adj v w}.ncard ≤ 2) ∧
    (∀ u : ZMod p × ZMod p, {w | (cubicCayley p).Adj u w}.ncard = p - 1) := by
  sorry

end OMA.S_arxiv_2209_12103
