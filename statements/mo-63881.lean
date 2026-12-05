import Mathlib

/-!
# r-chromatic graphs with sufficient girth

Source: https://mathoverflow.net/questions/63881
Credit: @JeremyDevs

Question (MathOverflow 63881, 2011). For `k, l` positive integers let `h(k,l)` be the least
integer with the property that in a graph on `h(k,l)` vertices either there is a closed circuit
of `k` or fewer lines, or the graph contains `l` independent points. It is given that for
sufficiently large `l`, `h(k,l) > l^{1+1/2k}`. Now how do we conclude from here that for all `r`,
there is an `r`-chromatic graph with no `k`-polygon in it?

`main` states the deduction: for every `k ≥ 1`, if `h(k,l) > l^{1 + 1/(2k)}` for all sufficiently
large `l`, then for every `r` there is a finite graph with chromatic number exactly `r` and no
cycle of length at most `k`.

Conventions:
* Graphs are finite simple graphs on `Fin N`. A closed circuit of at most `k` lines is a cycle
  (`Walk.IsCycle`) of length `≤ k`; `l` independent points form an independent set of size `l`.
* `h k l` is the infimum (`sInf`) of the set of such `N`; the exponent `1+1/2k` is read as
  `1 + 1/(2k)` (as in Erdős's theorem).
* "`r`-chromatic" means chromatic number exactly `r`. "No `k`-polygon" is rendered, as in the
  hypothesis and the answer (girth), as having no cycle of length at most `k`; in particular
  there is no cycle of length `k`.
-/

namespace OMA.S_mo_63881

/-- `G` has a cycle of length at most `k`. -/
def ShortCycle {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) : Prop :=
  ∃ (v : Fin N) (p : G.Walk v v), p.IsCycle ∧ p.length ≤ k

/-- `G` has `l` independent vertices. -/
def HasIndep {N : ℕ} (G : SimpleGraph (Fin N)) (l : ℕ) : Prop :=
  ∃ s : Finset (Fin N), s.card = l ∧ G.IsIndepSet (s : Set (Fin N))

/-- `h(k,l)`: the least `N` such that every graph on `N` vertices has a cycle of length at most
`k` or `l` independent vertices. -/
noncomputable def h (k l : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ G : SimpleGraph (Fin N), ShortCycle G k ∨ HasIndep G l}

/-- If `h(k,l) > l^{1+1/(2k)}` for all large `l`, then for every `r` there is an `r`-chromatic
graph without cycles of length at most `k`. -/
theorem main : ∀ k : ℕ, 0 < k →
    (∃ L : ℕ, ∀ l : ℕ, L ≤ l → ((h k l : ℕ) : ℝ) > (l : ℝ) ^ ((1 : ℝ) + 1 / (2 * (k : ℝ)))) →
    ∀ r : ℕ, ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.chromaticNumber = r ∧ ¬ ShortCycle G k := by
  sorry

end OMA.S_mo_63881
