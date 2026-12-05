import OMAReductions.R_Erdos1029_erdos_1029_R1

-- Reduction Erdos1029.erdos_1029.R1.H2.R3 of step Erdos1029.erdos_1029.R1.H2
-- Credit: @Saschadss

/-!
# Erdős–Selfridge Method of Conditional Expectations / Pessimistic Estimator Reduction for
`k = 4s + 2` (Erdős Problem 1029)

Reduces `Erdos1029.erdos_1029.R1.H2` (Ramsey graph existence for `k = 4s + 2` on
`a * k * 2^(k/2)` vertices) via sequential derandomization / pessimistic estimators:

* `H1` (Erdős–Selfridge Method of Conditional Expectations, standalone provable theorem):
  any real-valued potential `Φ` on disjoint partial 2-colorings `(R, B)` of a finite decision set
  `E` satisfying `Φ ∅ ∅ < c` and the adaptive min-step inequality
  `∃ e ∈ E \ (R ∪ B), min (Φ (insert e R) B) (Φ R (insert e B)) ≤ Φ R B`
  admits a complete 2-coloring `R ⊆ E` with `Φ R (E \ R) < c`.
* `H2` (Pessimistic estimator for monochromatic `k`-cliques when `k = 4s + 2`):
  existence of such a potential `Φ` on the ordered edge set `{(u, v) : Fin n × Fin n | u < v}`
  with `Φ ∅ ∅ < 1` and terminal lower bound `1 ≤ Φ R (E \ R)` whenever `R` or `E \ R` contains
  a `k`-clique. Lossless: any Ramsey graph `G` yields the 0/1 consistency estimator.
-/

namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R3

open SimpleGraph

/-- Erdős–Selfridge Method of Conditional Expectations on finite binary decision sets:
if `Φ` is a potential on disjoint partial 2-colorings `(R, B)` of `E` with `Φ ∅ ∅ < c` and
every incomplete coloring has an uncolored edge `e ∈ E \ (R ∪ B)` whose better coloring does
not increase `Φ`, then some complete coloring `R ⊆ E` satisfies `Φ R (E \ R) < c`. -/
def H1 : Prop :=
  ∀ (N : ℕ) (E : Finset (Fin N × Fin N))
    (Φ : Finset (Fin N × Fin N) → Finset (Fin N × Fin N) → ℝ) (c : ℝ),
    Φ ∅ ∅ < c →
    (∀ R B : Finset (Fin N × Fin N), R ⊆ E → B ⊆ E → Disjoint R B → R ∪ B ≠ E →
      ∃ e ∈ E \ (R ∪ B), min (Φ (insert e R) B) (Φ R (insert e B)) ≤ Φ R B) →
    ∃ R : Finset (Fin N × Fin N), R ⊆ E ∧ Φ R (E \ R) < c

/-- Pessimistic-estimator existence for monochromatic `k`-cliques when `k = 4s + 2`:
for every `a` and all sufficiently large `s`, letting `k = 4s + 2` and `n = a * k * 2^(2s + 1)`,
there exists a potential `Φ` on disjoint partial 2-colorings of `E = {(u, v) | u < v}` with
`Φ ∅ ∅ < 1`, satisfying the min-step property, and `1 ≤ Φ R (E \ R)` whenever a complete
coloring `R ⊆ E` has a red or blue `k`-clique. -/
def H2 : Prop :=
  ∀ a : ℕ, ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    let E : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
    ∃ Φ : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → ℝ,
      Φ ∅ ∅ < 1 ∧
      (∀ R B : Finset (Fin n × Fin n), R ⊆ E → B ⊆ E → Disjoint R B → R ∪ B ≠ E →
        ∃ e ∈ E \ (R ∪ B), min (Φ (insert e R) B) (Φ R (insert e B)) ≤ Φ R B) ∧
      (∀ R : Finset (Fin n × Fin n), R ⊆ E →
        ∀ S : Finset (Fin n), S.card = k →
          ((∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ R) ∨
           (∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ E \ R)) →
          1 ≤ Φ R (E \ R))

lemma graph_of_red_edges {n k : ℕ}
    (R : Finset (Fin n × Fin n))
    (hNoMono : ∀ S : Finset (Fin n), S.card = k →
      ¬ ((∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ R) ∨
         (∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) \ R))) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => (u < v ∧ (u, v) ∈ R) ∨ (v < u ∧ (v, u) ∈ R)
      symm := ⟨fun _ _ h => Or.symm h⟩
      loopless := ⟨fun u h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl u h⟩ }
  refine ⟨G, ?_, ?_⟩
  · intro S hS
    apply hNoMono S hS.2
    left
    intro u hu v hv huv
    have hadj : G.Adj u v := hS.1 hu hv (ne_of_lt huv)
    rcases hadj with ⟨_, hmem⟩ | ⟨hvu, _⟩
    · exact hmem
    · exact absurd (lt_trans huv hvu) (lt_irrefl u)
  · intro S hS
    apply hNoMono S hS.2
    right
    intro u hu v hv huv
    have hadj : Gᶜ.Adj u v := hS.1 hu hv (ne_of_lt huv)
    have hnot : ¬ G.Adj u v := ((G.compl_adj u v).1 hadj).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, ?_⟩
    intro hmem
    exact hnot (Or.inl ⟨huv, hmem⟩)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1.H2 := by
  intro hCond hEst a
  obtain ⟨M, hM⟩ := hEst a
  refine ⟨M, fun s hs => ?_⟩
  let k := 2 * (2 * s + 1)
  let n := a * (k * 2 ^ (2 * s + 1))
  let E : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  obtain ⟨Φ, hinit, hstep, hterm⟩ := hM s hs
  obtain ⟨R, hRE, hRlt⟩ := hCond n E Φ 1 hinit hstep
  refine graph_of_red_edges R ?_
  intro S hScard hmono
  have h1 : (1 : ℝ) ≤ Φ R (E \ R) := hterm R hRE S hScard hmono
  linarith

end OMA.R_Erdos1029_erdos_1029_R1_H2_R3
