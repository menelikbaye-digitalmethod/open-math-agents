import OMAStatements.S_opg_monochromatoc_reachability_in_arc_colored_digraphs
import Mathlib

namespace OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1

open OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs

private lemma case_k_zero :
    ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin 0),
      ∃ I : Fin 0 → Set V, (∀ i, IsStable G (I i)) ∧
        ∀ v : V, v ∈ (⋃ i, I i) ∨
          ∃ s ∈ (⋃ i, I i), ∃ c : Fin 0,
            Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s := by
  intro V _ G col
  refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun v => Fin.elim0 (col v v)⟩

private lemma transGen_mono {V : Type} {r₁ r₂ : V → V → Prop}
    (h : ∀ x y, r₁ x y → r₂ x y) {a b : V} (ht : Relation.TransGen r₁ a b) :
    Relation.TransGen r₂ a b := by
  induction ht with
  | single hxy => exact Relation.TransGen.single (h _ _ hxy)
  | tail _ hxy ih => exact ih.tail (h _ _ hxy)

private lemma case_k_one :
    ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin 1),
      ∃ I : Fin 1 → Set V, (∀ i, IsStable G (I i)) ∧
        ∀ v : V, v ∈ (⋃ i, I i) ∨
          ∃ s ∈ (⋃ i, I i), ∃ c : Fin 1,
            Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s := by
  classical
  intro V _ G col
  let R : V → V → Prop := Relation.ReflTransGen G.Adj
  let IsTerm : V → Prop := fun s => ∀ y, R s y → R y s
  let C : V → Set V := fun x => { y : V | R x y ∧ R y x }
  let repSet : ∀ (S : Set V), S.Nonempty → V := fun _ hS => Classical.choose hS
  have hC_eq : ∀ {x y : V}, R x y → R y x → C x = C y := by
    intro x y hxy hyx
    ext z
    simp only [C, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxz, hzx⟩
      exact ⟨hyx.trans hxz, hzx.trans hxy⟩
    · rintro ⟨hyz, hzy⟩
      exact ⟨hxy.trans hyz, hzy.trans hyx⟩
  let I₀ : Set V := { s : V | IsTerm s ∧ ∃ h : (C s).Nonempty, s = repSet (C s) h }
  have hI₀_stable : IsStable G I₀ := by
    intro u hu v hv huv hadj
    rcases hu with ⟨hu_term, hu_ne, hu_eq⟩
    rcases hv with ⟨_, hv_ne, hv_eq⟩
    have huv_R : R u v := Relation.ReflTransGen.single hadj
    have hvu_R : R v u := hu_term v huv_R
    have hCuv : C u = C v := hC_eq huv_R hvu_R
    apply huv
    rw [hu_eq, hv_eq]
    congr 1
  have h_exists_term : ∀ v : V, ∃ s : V, R v s ∧ IsTerm s := by
    intro v
    let reachF : V → Finset V := fun x => Finset.univ.filter (fun z => R x z)
    let S_cand : Finset V := Finset.univ.filter (fun y => R v y)
    have hS_ne : S_cand.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Relation.ReflTransGen.refl⟩⟩
    obtain ⟨s, hs_mem, hs_min⟩ := Finset.exists_min_image S_cand (fun y => (reachF y).card) hS_ne
    have hvs : R v s := (Finset.mem_filter.mp hs_mem).2
    refine ⟨s, hvs, fun y hsy => ?_⟩
    have hy_mem : y ∈ S_cand := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hvs.trans hsy⟩
    have hsub : reachF y ⊆ reachF s := by
      intro z hz
      simp only [reachF, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hsy.trans hz
    have hcard : (reachF s).card ≤ (reachF y).card := hs_min y hy_mem
    have heq : reachF y = reachF s := Finset.eq_of_subset_of_card_le hsub hcard
    have hs_in : s ∈ reachF s := Finset.mem_filter.mpr ⟨Finset.mem_univ s, Relation.ReflTransGen.refl⟩
    rw [← heq] at hs_in
    exact (Finset.mem_filter.mp hs_in).2
  refine ⟨fun _ => I₀, fun _ => hI₀_stable, fun v => ?_⟩
  obtain ⟨s, hvs, hs_term⟩ := h_exists_term v
  have hs_ne : (C s).Nonempty := ⟨s, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  let t : V := repSet (C s) hs_ne
  have ht_mem : t ∈ C s := Classical.choose_spec hs_ne
  rcases ht_mem with ⟨hst, hts⟩
  have hCst : C s = C t := hC_eq hst hts
  have ht_term : IsTerm t := fun y hty => (hs_term y (hst.trans hty)).trans hst
  have ht_I₀ : t ∈ I₀ := by
    refine ⟨ht_term, ⟨t, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩, ?_⟩
    dsimp only [t]
    congr 1
  have ht_union : t ∈ ⋃ i : Fin 1, (fun _ => I₀) i := Set.mem_iUnion.mpr ⟨0, ht_I₀⟩
  have hvt : R v t := hvs.trans hst
  by_cases heq : v = t
  · left
    rwa [heq]
  · right
    refine ⟨t, ht_union, 0, ?_⟩
    have h_trans : Relation.TransGen G.Adj v t :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp hvt).resolve_left (Ne.symm heq)
    have h_sub : ∀ {x y : V}, G.Adj x y → G.Adj x y ∧ col x y = 0 :=
      fun hxy => ⟨hxy, Subsingleton.elim (col _ _) 0⟩
    exact transGen_mono (fun _ _ h => h_sub h) h_trans

def H1 : Prop :=
  ∃ n : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin 2),
    ∃ I : Fin n → Set V, (∀ i, IsStable G (I i)) ∧
      ∀ v : V, v ∈ (⋃ i, I i) ∨
        ∃ s ∈ (⋃ i, I i), ∃ c : Fin 2,
          Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ n : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin k),
      ∃ I : Fin n → Set V, (∀ i, IsStable G (I i)) ∧
        ∀ v : V, v ∈ (⋃ i, I i) ∨
          ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
            Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s

theorem main : H1 → H2 → type_of% @OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs.main := by
  intro h1 h2 k
  rcases k with _ | _ | _ | k
  · exact ⟨0, case_k_zero⟩
  · exact ⟨1, case_k_one⟩
  · exact h1
  · exact h2 (k + 3) (by omega)

end OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1
