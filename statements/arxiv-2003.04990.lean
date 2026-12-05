import Mathlib

/-!
# Hat guessing numbers with bounded degeneracy and depth

Source: https://arxiv.org/abs/2003.04990, Theorem 1.2 (Xiaoyu He and Ray Li).
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2003_04990

/-- Forward paths follow the given vertex order on Fin n. -/
inductive ForwardPath {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ → Fin n → Prop
  | single (v : Fin n) : ForwardPath G 0 v
  | extend {r : ℕ} {u v : Fin n} :
      ForwardPath G r u → u < v → G.Adj u v → ForwardPath G (r + 1) v

def leftNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun u => G.Adj v u ∧ u < v)

def HatStrategy {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) :=
  (v : Fin n) → ({u : Fin n // G.Adj v u} → Fin q) → Fin q

/-- In a d-degenerate vertex order of depth D, every strategy loses for each palette of size
at least 2^(d^(D+1)). This bounds the hat guessing number strictly below that value. -/
theorem main :
    ∀ (n d D q : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ d → 1 ≤ D → (∀ v, (leftNeighbors G v).card ≤ d) →
      (∀ r v, ForwardPath G r v → r ≤ D) →
      2 ^ (d ^ (D + 1)) ≤ q →
      ∀ guess : HatStrategy G q, ∃ hats : Fin n → Fin q,
        ∀ v, guess v (fun u => hats u.val) ≠ hats v := by
  sorry

end OMA.S_arxiv_2003_04990
