import Mathlib

/-!
# Halving the degrees of an even-degree graph

Source: https://mathoverflow.net/questions/481653
Reference for random-graph connectivity: https://arxiv.org/abs/1603.03254

In the half-degree case, the exact obstruction is parity of the edge
count separately in each connected component. Alternating the edges
of an Euler circuit gives a half-degree subgraph when that count is
even. The handshake lemma gives necessity. For the question's connected
graph on 2m vertices, with m of degree 6 and m of degree 4, the edge
count is 5m, so the half-degree subgraph exists exactly when m is even.
The uniform simple graph with those degrees is connected with high
probability, which settles the random case along the even subsequence.
-/

namespace OMA.S_mo_481653

noncomputable def degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Nat.card (G.neighborSet v)

noncomputable def componentDegreeSum {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact ∑ w : Fin n, (if G.Reachable v w then degree G w else 0)

abbrev Profile (m : ℕ) :=
  {G : SimpleGraph (Fin (2 * m)) // ∀ v, degree G v = if v.val < m then 6 else 4}

def HasHalfFactor (m : ℕ) (G : SimpleGraph (Fin (2 * m))) : Prop :=
  ∃ H : SimpleGraph (Fin (2 * m)), H ≤ G ∧
    ∀ v, degree H v = if v.val < m then 3 else 2

noncomputable def probability (m : ℕ) : ℝ :=
  (Nat.card {G : Profile m // HasHalfFactor m G.val} : ℝ) / (Nat.card (Profile m) : ℝ)

theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ v, Even (degree G v)) →
      ((∃ H : SimpleGraph (Fin n), H ≤ G ∧ ∀ v, 2 * degree H v = degree G v) ↔
        ∀ v, 4 ∣ componentDegreeSum G v)) ∧
    (∀ (m : ℕ) (G : Profile m), G.val.Connected → (HasHalfFactor m G.val ↔ Even m)) ∧
    (∀ m : ℕ, Odd m → probability m = 0) ∧
    Filter.Tendsto (fun k : ℕ => probability (2 * k)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_481653
