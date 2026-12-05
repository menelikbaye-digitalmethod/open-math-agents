import OMAReductions.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1
import Mathlib

/-!
Erdős–Faber–Lovász conjecture for intersecting cliques: `k ≤ 2` and arbitrary-`k` sunflowers.

-- Credit: @Dugongue, @dogaozden

Proves `OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1.H2` unconditionally
for all `k ≤ 2` and for all sunflower (star-of-cliques) families on arbitrary `k` where all pairwise
clique intersections lie in `{v₀}`, splitting remaining non-sunflower families into `3 ≤ k ≤ 10`
(`H1`, Hindman 1981) and `11 ≤ k` (`H2`, Kang–Kelly–Kühn–Methuku–Osthus 2021).
-/

namespace OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R1

open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

private lemma exists_clique_coloring {V : Type} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    {C : Fin k → Finset V} (hcard : ∀ i : Fin k, (C i).card = k) (v₀ : V) (i : Fin k) :
    ∃ φ : V → Fin k,
      φ v₀ = ⟨0, hk⟩ ∧ ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → φ x ≠ φ y := by
  let c₀ : Fin k := ⟨0, hk⟩
  by_cases hv₀ : v₀ ∈ C i
  · let S : Finset V := (C i).erase v₀
    let T : Finset (Fin k) := Finset.univ.erase c₀
    have hST_card : Fintype.card ↥S = Fintype.card ↥T := by
      rw [Fintype.card_coe, Fintype.card_coe,
        Finset.card_erase_of_mem hv₀, hcard i,
        Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin]
    let e : ↥S ≃ ↥T := Fintype.equivOfCardEq hST_card
    let φ : V → Fin k := fun x => if hx : x ∈ S then (e ⟨x, hx⟩).1 else c₀
    refine ⟨φ, ?_, ?_⟩
    · dsimp only [φ]
      exact dif_neg (Finset.notMem_erase v₀ (C i))
    · intro x hx y hy hxy
      dsimp only [φ]
      by_cases hxs : x ∈ S <;> by_cases hys : y ∈ S
      · rw [dif_pos hxs, dif_pos hys]
        intro heq
        exact hxy (congrArg Subtype.val (e.injective (Subtype.ext heq)))
      · rw [dif_pos hxs, dif_neg hys]
        exact Finset.ne_of_mem_erase (e ⟨x, hxs⟩).2
      · rw [dif_neg hxs, dif_pos hys]
        exact (Finset.ne_of_mem_erase (e ⟨y, hys⟩).2).symm
      · exfalso
        have hx0 : x = v₀ := by
          by_contra hne
          exact hxs (Finset.mem_erase.mpr ⟨hne, hx⟩)
        have hy0 : y = v₀ := by
          by_contra hne
          exact hys (Finset.mem_erase.mpr ⟨hne, hy⟩)
        exact hxy (hx0.trans hy0.symm)
  · have hC_card : Fintype.card ↥(C i) = k := by
      rw [Fintype.card_coe, hcard i]
    let e : ↥(C i) ≃ Fin k := Fintype.equivFinOfCardEq hC_card
    let φ : V → Fin k := fun x => if hx : x ∈ C i then e ⟨x, hx⟩ else c₀
    refine ⟨φ, ?_, ?_⟩
    · dsimp only [φ]
      exact dif_neg hv₀
    · intro x hx y hy hxy
      dsimp only [φ]
      rw [dif_pos hx, dif_pos hy]
      intro heq
      exact hxy (congrArg Subtype.val (e.injective heq))

private lemma sunflower_colorable {V : Type} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (C : Fin k → Finset V)
    (hcard : ∀ i : Fin k, (C i).card = k)
    (hcov : ∀ v : V, ∃ i : Fin k, v ∈ C i)
    (v₀ : V) (hsun : ∀ i j : Fin k, i ≠ j → C i ∩ C j ⊆ {v₀}) :
    (unionGraph C).Colorable k := by
  let φ : Fin k → V → Fin k := fun i =>
    Classical.choose (exists_clique_coloring hk hcard v₀ i)
  have hφ_spec : ∀ i : Fin k,
      φ i v₀ = ⟨0, hk⟩ ∧ ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → φ i x ≠ φ i y :=
    fun i => Classical.choose_spec (exists_clique_coloring hk hcard v₀ i)
  let idx : V → Fin k := fun x => Classical.choose (hcov x)
  have hidx_mem : ∀ x : V, x ∈ C (idx x) := fun x => Classical.choose_spec (hcov x)
  have hidx_eq : ∀ {x : V} {m : Fin k}, x ≠ v₀ → x ∈ C m → idx x = m := by
    intro x m hx_ne hxm
    by_contra hne
    have hmem : x ∈ C (idx x) ∩ C m := Finset.mem_inter.mpr ⟨hidx_mem x, hxm⟩
    have hsingleton := hsun (idx x) m hne hmem
    exact hx_ne (Finset.mem_singleton.mp hsingleton)
  let color : V → Fin k := fun x => if x = v₀ then ⟨0, hk⟩ else φ (idx x) x
  have hcolor_on_clique : ∀ (m : Fin k) {x : V}, x ∈ C m → color x = φ m x := by
    intro m x hxm
    dsimp only [color]
    by_cases hx0 : x = v₀
    · subst hx0
      rw [if_pos rfl, (hφ_spec m).1]
    · rw [if_neg hx0, hidx_eq hx0 hxm]
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro x y hadj
  rw [unionGraph, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨hxy, ⟨m, hxm, hym⟩ | ⟨m, hym, hxm⟩⟩ := hadj
  · rw [hcolor_on_clique m hxm, hcolor_on_clique m hym]
    exact (hφ_spec m).2 x hxm y hym hxy
  · rw [hcolor_on_clique m hxm, hcolor_on_clique m hym]
    exact (hφ_spec m).2 x hxm y hym hxy

private lemma k_two_sunflower {V : Type} [DecidableEq V]
    (C : Fin 2 → Finset V)
    (hint : ∀ i j : Fin 2, i ≠ j → (C i ∩ C j).card ≤ 1)
    (hex : ∃ i j : Fin 2, i ≠ j ∧ ¬ Disjoint (C i) (C j)) :
    ∃ v₀ : V, ∀ i j : Fin 2, i ≠ j → C i ∩ C j ⊆ {v₀} := by
  obtain ⟨i₀, j₀, hij₀, hndisj⟩ := hex
  obtain ⟨v₀, hv₀i, hv₀j⟩ := Finset.not_disjoint_iff.mp hndisj
  have hsub₀ : C i₀ ∩ C j₀ ⊆ {v₀} := by
    intro x hx
    rw [Finset.mem_singleton]
    by_contra hne
    have hv₀_mem : v₀ ∈ C i₀ ∩ C j₀ := Finset.mem_inter.mpr ⟨hv₀i, hv₀j⟩
    have hpair_sub : ({x, v₀} : Finset V) ⊆ C i₀ ∩ C j₀ :=
      Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hv₀_mem⟩
    have hcard2 : ({x, v₀} : Finset V).card = 2 := Finset.card_pair hne
    have hle1 := hint i₀ j₀ hij₀
    have hle := Finset.card_le_card hpair_sub
    omega
  refine ⟨v₀, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases i₀ <;> fin_cases j₀
  all_goals
    try exact (absurd hij (by decide))
    try exact (absurd hij₀ (by decide))
  · exact hsub₀
  · rwa [Finset.inter_comm]
  · rwa [Finset.inter_comm]
  · exact hsub₀

/-- Hindman (1981): every non-sunflower Erdős–Faber–Lovász family of `3 ≤ k ≤ 10` cliques is `k`-colorable. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V),
    3 ≤ k → k ≤ 10 →
    (∀ i, (C i).card = k) →
    (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (∃ i j, i ≠ j ∧ ¬ Disjoint (C i) (C j)) →
    ¬ (∃ v₀ : V, ∀ i j : Fin k, i ≠ j → C i ∩ C j ⊆ {v₀}) →
    (unionGraph C).Colorable k

/-- Erdős–Faber–Lovász conjecture for non-sunflower families of `11 ≤ k` cliques (KKKMO 2021 for large `k`). -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V),
    11 ≤ k →
    (∀ i, (C i).card = k) →
    (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (∃ i j, i ≠ j ∧ ¬ Disjoint (C i) (C j)) →
    ¬ (∃ v₀ : V, ∀ i j : Fin k, i ≠ j → C i ∩ C j ⊆ {v₀}) →
    (unionGraph C).Colorable k

theorem main : H1 → H2 → OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1.H2 := by
  intro h1 h2 V _ k C hcard hint hcov hex
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain ⟨i, _, _, _⟩ := hex
    exact Fin.elim0 i
  · rcases eq_or_ne k 1 with rfl | hk1
    · obtain ⟨i, j, hij, _⟩ := hex
      exact (hij (Subsingleton.elim i j)).elim
    · have hk_pos : 0 < k := by omega
      by_cases hsun : ∃ v₀ : V, ∀ i j : Fin k, i ≠ j → C i ∩ C j ⊆ {v₀}
      · obtain ⟨v₀, hv₀⟩ := hsun
        exact sunflower_colorable hk_pos C hcard hcov v₀ hv₀
      · rcases eq_or_ne k 2 with rfl | hk2
        · obtain ⟨v₀, hv₀⟩ := k_two_sunflower C hint hex
          exact sunflower_colorable hk_pos C hcard hcov v₀ hv₀
        · by_cases hk10 : k ≤ 10
          · exact h1 V k C (by omega) hk10 hcard hint hcov hex hsun
          · exact h2 V k C (by omega) hcard hint hcov hex hsun

end OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R1
