import OMAReductions.R_Erdos1029_erdos_1029_R1

-- Reduction Erdos1029.erdos_1029.R1.H1.R2 of step Erdos1029.erdos_1029.R1.H1
-- Credit: @Saschadss

/-!
# Spencer Hypergraph Independent Set / Random Subsampling Reduction for `k = 4s` (Erdős Problem 1029)

Reduces `Erdos1029.erdos_1029.R1.H1` (Ramsey graph existence for `k = 4s` on `a * k * 2^(k/2)`
vertices) via Spencer's 1972 probabilistic hypergraph independent set bound:

* `H1` (Spencer's Hypergraph Independent Set Theorem, standalone provable theorem):
  every `k`-uniform hypergraph `ℋ` (`1 ≤ k`) on `Fin N` has an independent set of size `n`
  whenever `(n : ℝ) ≤ N * q - |ℋ| * q ^ k` for some subsampling probability `q ∈ [0, 1]`.
* `H2` (Subsampling-admissible Ramsey host graphs for `k = 4s`):
  existence of a larger host graph `G` on `Fin N`, a `k`-uniform hypergraph `ℋ` covering all
  monochromatic `k`-cliques of `G`, and `q ∈ [0, 1]` satisfying `n ≤ N * q - |ℋ| * q ^ k`.
  Lossless: any Ramsey graph on `Fin n` satisfies this with `N = n`, `ℋ = ∅`, `q = 1`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R1_H1_R2

open SimpleGraph

/-- Spencer's Probabilistic Hypergraph Independent Set Theorem (1972):
every `k`-uniform hypergraph `ℋ` (`1 ≤ k`) on `Fin N` has an independent set `W` of cardinality
`n` whenever `(n : ℝ) ≤ (N : ℝ) * q - (ℋ.card : ℝ) * q ^ k` for some `q ∈ [0, 1]`. -/
def H1 : Prop :=
  ∀ (N k n : ℕ) (ℋ : Finset (Finset (Fin N))) (q : ℝ),
    1 ≤ k → 0 ≤ q → q ≤ 1 →
    (∀ S ∈ ℋ, S.card = k) →
    (n : ℝ) ≤ (N : ℝ) * q - (ℋ.card : ℝ) * q ^ k →
    ∃ W : Finset (Fin N), W.card = n ∧ ∀ S ∈ ℋ, ¬ S ⊆ W

/-- Subsampling-admissible Ramsey host graphs for `k = 4s`:
for every `a` and all sufficiently large `s`, letting `k = 4s` and `n = a * k * 2^(2s)`,
there exist a host size `N`, a graph `G` on `Fin N`, a `k`-uniform cover `ℋ` of all monochromatic
`k`-cliques of `G`, and a subsampling rate `q ∈ [0, 1]` with `n ≤ N * q - |ℋ| * q ^ k`. -/
def H2 : Prop :=
  ∀ a : ℕ, ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (ℋ : Finset (Finset (Fin N))) (q : ℝ),
      0 ≤ q ∧ q ≤ 1 ∧
      (∀ S ∈ ℋ, S.card = k) ∧
      (∀ S : Finset (Fin N), (G.IsNClique k S ∨ Gᶜ.IsNClique k S) → S ∈ ℋ) ∧
      (n : ℝ) ≤ (N : ℝ) * q - (ℋ.card : ℝ) * q ^ k

lemma isNClique_map_of_comap {α β : Type*} {G : SimpleGraph β} {k : ℕ}
    (ι : α ↪ β) {T : Finset α} (hT : (G.comap ι).IsNClique k T) :
    G.IsNClique k (T.map ι) := by
  refine ⟨?_, by rw [Finset.card_map, hT.2]⟩
  intro a ha b hb hab
  rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h => hab (congrArg ι h)
  exact hT.1 hx hy hxy

lemma isNClique_compl_map_of_comap {α β : Type*} {G : SimpleGraph β} {k : ℕ}
    (ι : α ↪ β) {T : Finset α} (hT : (G.comap ι)ᶜ.IsNClique k T) :
    Gᶜ.IsNClique k (T.map ι) := by
  refine ⟨?_, by rw [Finset.card_map, hT.2]⟩
  intro a ha b hb hab
  rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h => hab (congrArg ι h)
  have hadj : (G.comap ι)ᶜ.Adj x y := hT.1 hx hy hxy
  exact (G.compl_adj (ι x) (ι y)).2 ⟨hab, ((G.comap ι).compl_adj x y).1 hadj |>.2⟩

lemma cliqueFree_of_indep {N k n : ℕ} (G : SimpleGraph (Fin N))
    (ℋ : Finset (Finset (Fin N)))
    (hmono : ∀ S : Finset (Fin N), (G.IsNClique k S ∨ Gᶜ.IsNClique k S) → S ∈ ℋ)
    (W : Finset (Fin N)) (hWcard : W.card = n) (hWindep : ∀ S ∈ ℋ, ¬ S ⊆ W) :
    ∃ G' : SimpleGraph (Fin n), G'.CliqueFree k ∧ G'ᶜ.CliqueFree k := by
  let e : Fin n ≃ W := (Fintype.equivFinOfCardEq (by simp [hWcard])).symm
  let ι : Fin n ↪ Fin N := ⟨fun x => (e x).1, fun x y hxy => e.injective (Subtype.ext hxy)⟩
  have hmap_sub : ∀ T : Finset (Fin n), T.map ι ⊆ W := by
    intro T u hu
    rcases Finset.mem_map.mp hu with ⟨x, _, rfl⟩
    exact (e x).2
  refine ⟨G.comap ι, ?_, ?_⟩
  · intro T hT
    exact hWindep (T.map ι) (hmono _ (Or.inl (isNClique_map_of_comap ι hT))) (hmap_sub T)
  · intro T hT
    exact hWindep (T.map ι) (hmono _ (Or.inr (isNClique_compl_map_of_comap ι hT))) (hmap_sub T)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1.H1 := by
  intro hSpencer hHost a
  obtain ⟨M, hM⟩ := hHost a
  refine ⟨max M 1, fun s hs => ?_⟩
  have hsM : M ≤ s := le_trans (le_max_left M 1) hs
  have hs1 : 1 ≤ s := le_trans (le_max_right M 1) hs
  obtain ⟨N, G, ℋ, q, hq0, hq1, hunif, hmono, hbound⟩ := hM s hsM
  obtain ⟨W, hWcard, hWindep⟩ :=
    hSpencer N (2 * (2 * s)) (a * (2 * (2 * s) * 2 ^ (2 * s))) ℋ q (by omega) hq0 hq1 hunif hbound
  exact cliqueFree_of_indep G ℋ hmono W hWcard hWindep

end OMA.R_Erdos1029_erdos_1029_R1_H1_R2
