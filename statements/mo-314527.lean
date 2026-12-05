import Mathlib

/-!
Source: https://mathoverflow.net/questions/314527
Credit: @joaonevess

The source asks “what are the optimal strategies for player A and for
player B that maximize the individual expected revenues if the game is
played infinitely often?”

The vertices and available colors are Fin n and Fin k, with 0 < k < n.
B chooses a simple graph with exactly m edges, where m ≥ n. Unordered
pairs of distinct vertices are the possible edges. The net revenue of
B is one on a monochromatic chosen edge and minus one on a differently
colored chosen edge. The revenue of A is the negative of that of B.

The score-2 answer gives both strategies. A uniformly relabels a coloring
whose k classes are as equal in size as possible. The coloring here uses
remainders modulo k and has n / k vertices in each class, with one extra
vertex in each of the first n % k classes. B can choose any legal graph and
uniformly relabel it. Every permutation-invariant distribution on legal
graphs is a mixture of these uniform relabeling strategies.

The expected net revenue is given per round, as in the answer. The
equalities and inequalities are against arbitrary legal pure responses
and therefore extend by averaging to mixed responses. Using a fresh
uniform relabeling each round gives the same guarantees conditional on
earlier play. The stated value is m times twice the fraction of
monochromatic pairs in the balanced coloring minus m. The proof counts
the effect of uniform relabeling and uses Turán's theorem to establish
the minimum number of monochromatic pairs.
-/

open scoped BigOperators

namespace OMA.S_mo_314527

abbrev Pair (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

def color {n k : ℕ} (hk : 0 < k) (x : Fin n) : Fin k :=
  ⟨x.val % k, Nat.mod_lt _ hk⟩

def relabelPair {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pair n) : Pair n :=
  ⟨p.val.map σ, by
    intro h
    apply p.property
    have h' := h.map (f := (σ.symm : Fin n → Fin n))
    rw [Sym2.map_map, show (σ.symm : Fin n → Fin n) ∘ σ = id from
      funext (fun x => σ.symm_apply_apply x), Sym2.map_id] at h'
    exact h'⟩

noncomputable def edgeIndicator {n : ℕ} (G : SimpleGraph (Fin n)) (p : Pair n) : ℝ := by
  classical
  exact if p.val ∈ G.edgeSet then 1 else 0

def monoIndicator {n k : ℕ} (c : Fin n → Fin k) (p : Pair n) : ℝ :=
  if (p.val.map c).IsDiag then 1 else 0

def edgeRevenue {n k : ℕ} (c : Fin n → Fin k) (p : Pair n) : ℝ :=
  2 * monoIndicator c p - 1

noncomputable def expectedRevenue {n : ℕ} (fixed relabeled : Pair n → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), ∑ p : Pair n, fixed p * relabeled (relabelPair σ p)) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

noncomputable def gameValue {n k : ℕ} (m : ℕ) (hk : 0 < k) : ℝ :=
  (m : ℝ) * (2 * (∑ p : Pair n, monoIndicator (color hk) p) / (n.choose 2 : ℝ) - 1)

theorem main :
    ∀ (n k m : ℕ) (hk : 0 < k), k < n → n ≤ m →
      (∀ i : Fin k, Fintype.card {x : Fin n // color hk x = i} =
        n / k + if i.val < n % k then 1 else 0) ∧
      (∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = m →
        expectedRevenue (edgeIndicator G) (edgeRevenue (color hk)) =
          gameValue (n := n) m hk) ∧
      (∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = m → ∀ c : Fin n → Fin k,
        gameValue (n := n) m hk ≤ expectedRevenue (edgeRevenue c) (edgeIndicator G)) := by
  sorry

end OMA.S_mo_314527
