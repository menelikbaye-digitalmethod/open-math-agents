import OMAReductions.R_Erdos1030_erdos_1030_R1

-- Reduction Erdos1030.erdos_1030.R1.H2.R1 of step Erdos1030.erdos_1030.R1.H2
-- Credit: @Saschadss

/-!
# Asymmetric `(k + 1, k)` Mixed-Uniformity Hypergraph Subsampling Reduction for `Erdos1030.R1.H2`

Reduces Burr–Erdős–Faudree–Schelp off-diagonal graph existence (`∃ G` on
`⌊(1 + δ) * R(k, k)⌋₊` vertices with `G.CliqueFree (k + 1)` and `Gᶜ.CliqueFree k`) via an
asymmetric generalization of Spencer's hypergraph independent set bound:

* `H1` (Mixed-Uniformity `(k + 1, k)` Hypergraph Independent Set Theorem, standalone provable
  theorem): for any `(k + 1)`-uniform hypergraph `ℋ₁` and `k`-uniform hypergraph `ℋ₂` (`1 ≤ k`)
  on `Fin M` and `q ∈ [0, 1]`, if `n ≤ M * q - |ℋ₁| * q^(k + 1) - |ℋ₂| * q^k`, there is an
  `n`-vertex subset `W` independent in both `ℋ₁` and `ℋ₂`.
* `H2` (Subsampling-admissible asymmetric Ramsey host graphs at scale `(1 + δ) * R(k, k)`):
  existence of `δ > 0` and host graphs `G` on `Fin M` whose `(k + 1)`-cliques and co-`k`-cliques
  admit a mixed-uniformity subsampling rate `q ∈ [0, 1]`.
  Lossless: any off-diagonal Ramsey graph satisfies `H2` with `M = n, q = 1, ℋ₁ = ∅, ℋ₂ = ∅`.
-/

namespace OMA.R_Erdos1030_erdos_1030_R1_H2_R1

open Filter Finset SimpleGraph

/-- Asymmetric `(k + 1, k)` Mixed-Uniformity Hypergraph Independent Set Theorem:
if `ℋ₁` is `(k + 1)`-uniform and `ℋ₂` is `k`-uniform (`1 ≤ k`) on `Fin M`, and
`(n : ℝ) ≤ M * q - |ℋ₁| * q^(k + 1) - |ℋ₂| * q^k` for some `q ∈ [0, 1]`, then there exists
`W : Finset (Fin M)` of size `n` avoiding all edges of `ℋ₁` and `ℋ₂`. -/
def H1 : Prop :=
  ∀ (M k n : ℕ) (ℋ₁ ℋ₂ : Finset (Finset (Fin M))) (q : ℝ),
    1 ≤ k → 0 ≤ q → q ≤ 1 →
    (∀ S ∈ ℋ₁, S.card = k + 1) →
    (∀ T ∈ ℋ₂, T.card = k) →
    (n : ℝ) ≤ (M : ℝ) * q - (ℋ₁.card : ℝ) * q ^ (k + 1) - (ℋ₂.card : ℝ) * q ^ k →
    ∃ W : Finset (Fin M), W.card = n ∧ (∀ S ∈ ℋ₁, ¬ S ⊆ W) ∧ (∀ T ∈ ℋ₂, ¬ T ⊆ W)

/-- Subsampling-admissible asymmetric `(k + 1, k)` Ramsey host graphs at scale `(1 + δ) * R(k, k)`. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊(1 + δ) * (SimpleGraph.classicalRamsey k k : ℝ)⌋₊
    ∃ (M : ℕ) (G : SimpleGraph (Fin M)) (ℋ₁ ℋ₂ : Finset (Finset (Fin M))) (q : ℝ),
      0 ≤ q ∧ q ≤ 1 ∧
      (∀ S ∈ ℋ₁, S.card = k + 1) ∧
      (∀ T ∈ ℋ₂, T.card = k) ∧
      (∀ S : Finset (Fin M), G.IsNClique (k + 1) S → S ∈ ℋ₁) ∧
      (∀ T : Finset (Fin M), Gᶜ.IsNClique k T → T ∈ ℋ₂) ∧
      (n : ℝ) ≤ (M : ℝ) * q - (ℋ₁.card : ℝ) * q ^ (k + 1) - (ℋ₂.card : ℝ) * q ^ k

lemma isNClique_map_of_comap {α β : Type*} {G : SimpleGraph β} {r : ℕ}
    (ι : α ↪ β) {S : Finset α} (hS : (G.comap ι).IsNClique r S) :
    G.IsNClique r (S.map ι) := by
  refine ⟨?_, by rw [Finset.card_map, hS.2]⟩
  intro a ha b hb hab
  rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
  exact hS.1 hx hy (fun h => hab (congrArg ι h))

lemma isNClique_compl_map_of_comap {α β : Type*} {G : SimpleGraph β} {r : ℕ}
    (ι : α ↪ β) {T : Finset α} (hT : (G.comap ι)ᶜ.IsNClique r T) :
    Gᶜ.IsNClique r (T.map ι) := by
  refine ⟨?_, by rw [Finset.card_map, hT.2]⟩
  intro a ha b hb hab
  rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h => hab (congrArg ι h)
  have hadj : (G.comap ι)ᶜ.Adj x y := hT.1 hx hy hxy
  exact (G.compl_adj (ι x) (ι y)).2 ⟨hab, ((G.comap ι).compl_adj x y).1 hadj |>.2⟩

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R1.H2 := by
  rintro hMix ⟨δ, hδ, hev⟩
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
  obtain ⟨M, G, ℋ₁, ℋ₂, q, hq0, hq1, hu1, hu2, hcov1, hcov2, hbound⟩ := hk
  set n := ⌊(1 + δ) * (SimpleGraph.classicalRamsey k k : ℝ)⌋₊
  obtain ⟨W, hWcard, hind1, hind2⟩ := hMix M k n ℋ₁ ℋ₂ q hk1 hq0 hq1 hu1 hu2 hbound
  let e : Fin n ≃ W := (Fintype.equivFinOfCardEq (by simp [hWcard])).symm
  let ι : Fin n ↪ Fin M := ⟨fun x => (e x).1, fun x y hxy => e.injective (Subtype.ext hxy)⟩
  have hsub : ∀ U : Finset (Fin n), U.map ι ⊆ W := by
    intro U u hu
    rcases Finset.mem_map.mp hu with ⟨x, _, rfl⟩
    exact (e x).2
  refine ⟨G.comap ι, ?_, ?_⟩
  · intro S hS
    exact hind1 (S.map ι) (hcov1 _ (isNClique_map_of_comap ι hS)) (hsub S)
  · intro T hT
    exact hind2 (T.map ι) (hcov2 _ (isNClique_compl_map_of_comap ι hT)) (hsub T)

end OMA.R_Erdos1030_erdos_1030_R1_H2_R1
