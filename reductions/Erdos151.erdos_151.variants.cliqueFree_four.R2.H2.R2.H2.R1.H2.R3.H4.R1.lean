import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
An inclusion-maximal set that avoids nontrivial maximal cliques has a weighted
boundary of at least twice the size of its complement. An outside vertex has
two neighbors inside the set, or an inside neighbor joined to it by an edge
in no triangle. Count such edges twice. A neighborhood can seed this maximal
set, and its internal adjacencies further tighten the boundary upper bound.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1

open Finset SimpleGraph
open scoped Classical

/-- Edges that form a nontrivial maximal clique by themselves. -/
private def Lone {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) : Prop :=
  G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w

private noncomputable def countIn {n : ℕ} (r : Fin n → Fin n → Prop)
    (S : Finset (Fin n)) (v : Fin n) : ℕ := (S.filter (r v)).card

/-- The ordinary degree plus one extra count for each edge in no triangle. -/
private noncomputable def weightedDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  countIn G.Adj univ v + countIn (Lone G) univ v

/-- The number of ordered adjacent pairs in the neighborhood of `v`. -/
private noncomputable def neighborhoodLinks {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  let N := univ.filter (G.Adj v)
  ∑ x ∈ N, countIn G.Adj N x

private def Free {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S

private theorem lone_symm {n : ℕ} (G : SimpleGraph (Fin n)) : Std.Symm (Lone G) := by
  constructor
  intro v w h
  refine ⟨h.1.symm,?_⟩
  rintro ⟨z,hz₁,hz₂⟩
  exact h.2 ⟨z,hz₂,hz₁⟩

private theorem count_mono {n : ℕ} (r : Fin n → Fin n → Prop)
    {S T : Finset (Fin n)} (h : S ⊆ T) (v : Fin n) : countIn r S v ≤ countIn r T v := by
  unfold countIn
  exact card_le_card (filter_subset_filter _ h)

private theorem insert_free {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.CliqueFree 4)
    {A : Finset (Fin n)} (hA : Free G A) {v : Fin n}
    (hw : countIn G.Adj A v + countIn (Lone G) A v < 2) : Free G (insert v A) := by
  have hf := (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hc A).mp hA
  have one : (A.filter (G.Adj v)).card ≤ 1 := by unfold countIn at hw; omega
  have noPair {x y : Fin n} (hx : x ∈ A) (hy : y ∈ A)
      (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : G.Adj x y) : False :=
    hxy.ne (card_le_one_iff.mp one (mem_filter.mpr ⟨hx,hvx⟩) (mem_filter.mpr ⟨hy,hvy⟩))
  have common {x : Fin n} (hx : x ∈ A) (hvx : G.Adj v x) :
      ∃ z, G.Adj z v ∧ G.Adj z x := by
    by_contra h
    have h₁ : 0 < countIn G.Adj A v := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hvx⟩⟩
    have h₂ : 0 < countIn (Lone G) A v := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hvx,h⟩⟩
    omega
  apply (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hc (insert v A)).mpr
  constructor
  · intro a ha b hb c hc' ⟨hab,hac,hbc⟩
    rcases mem_insert.mp ha with rfl | ha'
    · exact noPair ((mem_insert.mp hb).resolve_left hab.ne.symm)
        ((mem_insert.mp hc').resolve_left hac.ne.symm) hab hac hbc
    rcases mem_insert.mp hb with rfl | hb'
    · exact noPair ha' ((mem_insert.mp hc').resolve_left hbc.ne.symm) hab.symm hbc hac
    rcases mem_insert.mp hc' with rfl | hc''
    · exact noPair ha' hb' hac.symm hbc.symm hab
    · exact hf.1 a ha' b hb' c hc'' ⟨hab,hac,hbc⟩
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha'
    · exact common ((mem_insert.mp hb).resolve_left hab.ne.symm) hab
    rcases mem_insert.mp hb with rfl | hb'
    · obtain ⟨z,hzv,hza⟩ := common ha' hab.symm
      exact ⟨z,hza,hzv⟩
    · exact hf.2 a ha' b hb' hab

private theorem count_partition {n : ℕ} (r : Fin n → Fin n → Prop)
    (A : Finset (Fin n)) (v : Fin n) : countIn r A v + countIn r Aᶜ v = countIn r univ v := by
  unfold countIn
  have hd : Disjoint (A.filter (r v)) (Aᶜ.filter (r v)) :=
    Finset.disjoint_left.mpr fun x hx hy => (mem_compl.mp (mem_filter.mp hy).1) (mem_filter.mp hx).1
  rw [← card_union_of_disjoint hd, ← filter_union, union_compl]

private theorem sum_swap {n : ℕ} (r : Fin n → Fin n → Prop) (hs : Std.Symm r)
    (A B : Finset (Fin n)) : (∑ v ∈ A, countIn r B v) = ∑ v ∈ B, countIn r A v := by
  classical
  change (∑ v ∈ A, (B.bipartiteAbove r v).card) = ∑ v ∈ B, (A.filter (r v)).card
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  apply sum_congr rfl
  intro b _
  congr 1
  ext a
  simp only [mem_bipartiteBelow, mem_filter]
  exact and_congr_right fun _ => ⟨hs.symm a b,hs.symm b a⟩

private theorem boundary {n D : ℕ} (G : SimpleGraph (Fin n)) (hc : G.CliqueFree 4)
    (hD : ∀ v, weightedDegree G v ≤ D) (A : Finset (Fin n)) (hA : Free G A)
    (hmax : ∀ v ∉ A, ¬ Free G (insert v A)) :
    2*n + (∑ v ∈ A, countIn G.Adj A v) ≤ (D+2)*A.card := by
  have lower : 2*Aᶜ.card ≤ ∑ v ∈ Aᶜ, (countIn G.Adj A v + countIn (Lone G) A v) := by
    calc
      2*Aᶜ.card = ∑ _ ∈ Aᶜ, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro v hv
        by_contra! h
        exact hmax v (mem_compl.mp hv) (insert_free hc hA h)
  rw [sum_add_distrib, sum_swap G.Adj G.symm Aᶜ A, sum_swap (Lone G) (lone_symm G) Aᶜ A] at lower
  have upper : (∑ v ∈ A, countIn G.Adj A v) +
      (∑ v ∈ A, countIn G.Adj Aᶜ v) + (∑ v ∈ A, countIn (Lone G) Aᶜ v) ≤ D*A.card := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      _ ≤ ∑ _ ∈ A, D := by
        apply sum_le_sum
        intro v _
        rw [count_partition G.Adj A v]
        exact (Nat.add_le_add_left (count_mono (Lone G) (subset_univ Aᶜ) v) _).trans (hD v)
      _ = _ := by simp [Nat.mul_comm]
  have cards : Aᶜ.card + A.card = n := by
    rw [card_compl, Fintype.card_fin]
    have h := card_le_univ A
    rw [Fintype.card_fin] at h
    omega
  rw [add_mul]
  omega

/-- When all edges lie in triangles, the bound uses only the ordinary degrees. -/
def H1 : Prop :=
  ∀ n, 14 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ a b, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) →
    (∀ v, 2*n + neighborhoodLinks G v ≤
      (univ.sup (fun x => (univ.filter (G.Adj x)).card) + 2)*(Erdos151.H n-1)) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- Graphs with an edge in no triangle satisfy the weighted restriction. -/
def H2 : Prop :=
  ∀ n, 14 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ a b, Lone G a b) →
    (∀ v, 2*n + neighborhoodLinks G v ≤
      (univ.sup (weightedDegree G) + 2)*(Erdos151.H n-1)) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3.H4 := by
  classical
  intro h₁ h₂ n hn G hG hd hcommon
  by_contra! hfail
  have size {A : Finset (Fin n)} (ha : Free G A) : A.card ≤ Erdos151.H n-1 := by
    have hlt : A.card < Erdos151.H n := by
      by_contra! hh
      exact hfail.not_ge (Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G A hh ha)
    omega
  have necessary (v : Fin n) : 2*n + neighborhoodLinks G v ≤
      (univ.sup (weightedDegree G) + 2)*(Erdos151.H n-1) := by
    let N := univ.filter (G.Adj v)
    let candidates := univ.filter fun A : Finset (Fin n) => N ⊆ A ∧ Free G A
    have free_N : Free G N :=
      Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_neighbor_subset
        (fun u hu => (mem_filter.mp hu).2)
    obtain ⟨A,hA,hmax⟩ := exists_max_image candidates card
      ⟨N,mem_filter.mpr ⟨mem_univ _,subset_rfl,free_N⟩⟩
    obtain ⟨hNA,hAf⟩ := (mem_filter.mp hA).2
    have extend : ∀ x ∉ A, ¬ Free G (insert x A) := by
      intro x hx hf
      have hc : insert x A ∈ candidates := mem_filter.mpr
        ⟨mem_univ _,hNA.trans (subset_insert _ _),hf⟩
      have hle := hmax _ hc
      rw [card_insert_of_notMem hx] at hle
      omega
    have hD (x : Fin n) : weightedDegree G x ≤ univ.sup (weightedDegree G) :=
      le_sup (f := weightedDegree G) (mem_univ x)
    have b := boundary G hG hD A hAf extend
    have hin : neighborhoodLinks G v ≤ ∑ x ∈ A, countIn G.Adj A x := by
      unfold neighborhoodLinks
      change (∑ x ∈ N, countIn G.Adj N x) ≤ _
      calc
        _ ≤ ∑ x ∈ N, countIn G.Adj A x := sum_le_sum fun x _ => count_mono G.Adj hNA x
        _ ≤ _ := sum_le_sum_of_subset hNA
    exact ((Nat.add_le_add_left hin _).trans b).trans
      (Nat.mul_le_mul_left _ (size hAf))
  by_cases hL : ∃ a b, Lone G a b
  · exact hfail.not_ge (h₂ n hn G hG hd hcommon hL necessary)
  have noLone (a b : Fin n) (ha : G.Adj a b) : ∃ z, G.Adj z a ∧ G.Adj z b := by
    by_contra hn
    exact hL ⟨a,b,ha,hn⟩
  have weights : weightedDegree G = fun a => (univ.filter (G.Adj a)).card := by
    funext a
    have he : (univ.filter (Lone G a)) = ∅ := by
      ext b
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun hb => hL ⟨a,b,hb⟩
    simp [weightedDegree, countIn, he]
  rw [weights] at necessary
  exact hfail.not_ge (h₁ n hn G hG hd hcommon noLone necessary)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1
