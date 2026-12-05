import OMAStatements.S_mo_11118
import Mathlib

/-!
# How to estimate the growth of the probability that $G(n, M)$ contains a $k$-clique

Source: https://mathoverflow.net/questions/11118
Credit: @tbarton16

Fix an integer $k \ge 3$. Let $t_k(M)$ be the probability that $G(n,M)$
contains a $k$-clique. The graph $G(n,M)$ is chosen uniformly from the
simple undirected graphs on the labeled vertices $0,\ldots,n-1$ with
exactly $M$ edges. A $k$-clique is a set of $k$ distinct pairwise adjacent
vertices. Each graph is counted once, regardless of how many cliques it has.

The question asks how $t_k(M)$ grows with $M$. For very small $M$ the
consecutive probabilities are both zero, and for sufficiently large
feasible $M$ they are both one by Turán’s theorem. Fix a real constant
$1<c<2$ and consider all integer edge counts
$k(k+1)/2 \le M \le n^c$, with both endpoints included. The upper
cutoff uses real exponentiation, and the lower endpoint is an integer.

Is there a real polynomial $p$, positive for all sufficiently large $n$,
such that for every sufficiently large $n$ and every $M$ in this interval,
either $t_k(M+1)-t_k(M) \ge 1/p(n)$ or
$t_k(M+1)/t_k(M) \ge 1+1/p(n)$? The polynomial and the threshold for $n$
may depend on $k$ and $c$, but not on $M$. The threshold may be taken large
enough that $n \ge k$ and both edge counts are feasible throughout the
interval, so $t_k(M)$ is positive there. The theorem states the affirmative
assertion asked about.
-/

namespace Src.S_mo_11118

noncomputable def cliqueProbability (k n M : ℕ) : ℝ := by
  classical
  let samples := Finset.powersetCard M (⊤ : SimpleGraph (Fin n)).edgeFinset
  let favorable := samples.filter (fun E =>
    ∃ s : Finset (Fin n), (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsNClique k s)
  exact (favorable.card : ℝ) / (samples.card : ℝ)

def Claim : Prop :=
    ∀ (k : ℕ) (c : ℝ), 3 ≤ k → 1 < c → c < 2 →
      ∃ (p : Polynomial ℝ) (N : ℕ), k ≤ N ∧
        ∀ n : ℕ, N ≤ n → 0 < p.eval (n : ℝ) ∧
          ∀ M : ℕ, k * (k + 1) / 2 ≤ M → (M : ℝ) ≤ Real.rpow (n : ℝ) c →
            (1 / p.eval (n : ℝ) ≤ cliqueProbability k n (M + 1) - cliqueProbability k n M) ∨
            (1 + 1 / p.eval (n : ℝ) ≤ cliqueProbability k n (M + 1) / cliqueProbability k n M) 

end Src.S_mo_11118


namespace Task

open Finset

variable {α : Type*} [DecidableEq α]

lemma sum_powerset_weight (R : Finset α) (p : ℝ) :
    ∑ E ∈ R.powerset, p ^ E.card * (1 - p) ^ (R.card - E.card) = 1 := by
  classical
  have h := Finset.prod_add (fun _ : α => p) (fun _ => 1 - p) R
  have h1 : (∏ i ∈ R, (p + (1 - p))) = 1 := by simp
  rw [h1] at h
  have h2 : (∑ E ∈ R.powerset, (∏ i ∈ E, p) * ∏ i ∈ R \ E, (1 - p)) =
      ∑ E ∈ R.powerset, p ^ E.card * (1 - p) ^ (R.card - E.card) := by
    apply Finset.sum_congr rfl
    intro E hE
    rw [Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hE)]
  exact h2.symm.trans h.symm


lemma sum_filter_not_subset_of_card_three (R T : Finset α) (hd : Disjoint R T)
    (hT : T.card = 3) (Q : Finset α → Prop) [DecidablePred Q] (p : ℝ) :
    ∑ E ∈ (R ∪ T).powerset.filter (fun E => ¬ T ⊆ E ∧ Q (E ∩ R)),
      p ^ E.card * (1 - p) ^ ((R ∪ T).card - E.card)
      = (1 - p ^ 3) * ∑ F ∈ R.powerset.filter Q,
        p ^ F.card * (1 - p) ^ (R.card - F.card) := by
  classical
  let Srest := R.powerset.filter Q
  let ST := T.powerset.filter (fun A => ¬ T ⊆ A)
  have hbij :
      ∑ E ∈ (R ∪ T).powerset.filter (fun E => ¬ T ⊆ E ∧ Q (E ∩ R)),
        p ^ E.card * (1 - p) ^ ((R ∪ T).card - E.card)
        = ∑ x ∈ Srest ×ˢ ST,
          (p ^ x.1.card * (1 - p) ^ (R.card - x.1.card)) *
            (p ^ x.2.card * (1 - p) ^ (3 - x.2.card)) := by
    apply Finset.sum_nbij' (fun E => (E ∩ R, E ∩ T)) (fun x => x.1 ∪ x.2)
    · intro E hE
      simp only [mem_filter, mem_powerset] at hE
      obtain ⟨hsub, hnT, hQ⟩ := hE
      simp only [Srest, ST, mem_product, mem_filter, mem_powerset]
      refine ⟨⟨inter_subset_right, hQ⟩, inter_subset_right, ?_⟩
      intro hsubT
      apply hnT
      -- T ⊆ E ∩ T ⊆ E
      exact hsubT.trans inter_subset_left
    · intro x hx
      rcases x with ⟨F, A⟩
      simp only [Srest, ST, mem_product, mem_filter, mem_powerset] at hx
      obtain ⟨⟨hF, hQ⟩, hA, hnA⟩ := hx
      simp only [mem_filter, mem_powerset]
      refine ⟨union_subset (hF.trans subset_union_left) (hA.trans subset_union_right), ?_, ?_⟩
      · intro hsubT
        apply hnA
        -- T ⊆ F ∪ A and T ∩ R = ∅, so T ⊆ A
        intro a ha
        have := hsubT ha
        simp only [mem_union] at this
        rcases this with hFmem | hAmem
        · exact absurd (hF hFmem) (Finset.disjoint_left.1 hd.symm ha)
        · exact hAmem
      · -- Q ((F ∪ A) ∩ R) = Q F
        have hinter : (F ∪ A) ∩ R = F := by
          ext a
          simp only [mem_inter, mem_union]
          constructor
          · intro h
            rcases h with ⟨hFa | hAa, haR⟩
            · exact hFa
            · exact absurd haR (Finset.disjoint_left.1 hd.symm (hA hAa))
          · intro hFmem
            exact ⟨Or.inl hFmem, hF hFmem⟩
        rw [hinter]
        exact hQ
    · intro E hE
      simp only [mem_filter, mem_powerset] at hE
      obtain ⟨hsub, _, _⟩ := hE
      ext a
      simp only [mem_union, mem_inter]
      constructor
      · intro h
        rcases h with ⟨haE, haR⟩ | ⟨haE, haT⟩ <;> exact haE
      · intro haE
        have := hsub haE
        simp only [mem_union] at this
        rcases this with hR | hTmem
        · exact Or.inl ⟨haE, hR⟩
        · exact Or.inr ⟨haE, hTmem⟩
    · intro x hx
      rcases x with ⟨F, A⟩
      simp only [Srest, ST, mem_product, mem_filter, mem_powerset] at hx
      obtain ⟨⟨hF, _⟩, hA, _⟩ := hx
      have hFR : (F ∪ A) ∩ R = F := by
        ext a
        simp only [mem_inter, mem_union]
        constructor
        · intro h
          rcases h with ⟨hFa | hAa, haR⟩
          · exact hFa
          · exact absurd haR (Finset.disjoint_left.1 hd.symm (hA hAa))
        · intro hFmem
          exact ⟨Or.inl hFmem, hF hFmem⟩
      have hAT : (F ∪ A) ∩ T = A := by
        ext a
        simp only [mem_inter, mem_union]
        constructor
        · intro h
          rcases h with ⟨hFa | hAa, haT⟩
          · exact absurd haT (Finset.disjoint_left.1 hd (hF hFa))
          · exact hAa
        · intro hAmem
          exact ⟨Or.inr hAmem, hA hAmem⟩
      exact Prod.ext hFR hAT
    · intro E hE
      simp only [mem_filter, mem_powerset] at hE
      obtain ⟨hsub, _, _⟩ := hE
      have hdisj : Disjoint (E ∩ R) (E ∩ T) :=
        hd.mono inter_subset_right inter_subset_right
      have hcardE : E.card = (E ∩ R).card + (E ∩ T).card := by
        have hu : (E ∩ R) ∪ (E ∩ T) = E := by
          ext a
          simp only [mem_union, mem_inter]
          constructor
          · intro h
            rcases h with ⟨haE, haR⟩ | ⟨haE, haT⟩ <;> exact haE
          · intro haE
            have := hsub haE
            simp only [mem_union] at this
            rcases this with hR | hTmem
            · exact Or.inl ⟨haE, hR⟩
            · exact Or.inr ⟨haE, hTmem⟩
        have hE : E = (E ∩ R) ∪ (E ∩ T) := hu.symm
        conv_lhs => rw [hE]
        exact card_union_of_disjoint hdisj
      have hcardU : (R ∪ T).card = R.card + 3 := by
        rw [card_union_of_disjoint hd, hT]
      have hF : (E ∩ R).card ≤ R.card := card_le_card inter_subset_right
      have hA : (E ∩ T).card ≤ 3 := hT ▸ card_le_card inter_subset_right
      have hexp : (R ∪ T).card - ((E ∩ R).card + (E ∩ T).card) = (R.card - (E ∩ R).card) + (3 - (E ∩ T).card) := by
        omega
      dsimp
      rw [hcardE, hexp, pow_add, pow_add]
      ring
  have hfact :
      ∑ x ∈ Srest ×ˢ ST,
        (p ^ x.1.card * (1 - p) ^ (R.card - x.1.card)) *
          (p ^ x.2.card * (1 - p) ^ (3 - x.2.card))
        = (∑ F ∈ Srest, p ^ F.card * (1 - p) ^ (R.card - F.card)) *
          ∑ A ∈ ST, p ^ A.card * (1 - p) ^ (3 - A.card) := by
    rw [Finset.sum_product]
    dsimp
    exact (Finset.sum_mul_sum _ _ _ _).symm
  have hTsum : ∑ A ∈ ST, p ^ A.card * (1 - p) ^ (3 - A.card) = 1 - p ^ 3 := by
    have hall := sum_powerset_weight T p
    rw [hT] at hall
    have hfil : T.powerset.filter (fun A => T ⊆ A) = {T} := by
      ext A
      simp only [mem_filter, mem_powerset, mem_singleton]
      constructor
      · intro h
        exact Finset.Subset.antisymm h.1 h.2
      · intro h
        subst A
        exact ⟨Subset.refl T, Subset.refl T⟩
    have hsplit := Finset.sum_filter_add_sum_filter_not T.powerset (fun A => T ⊆ A)
      (fun A => p ^ A.card * (1 - p) ^ (3 - A.card))
    rw [hfil, sum_singleton] at hsplit
    have hfull : p ^ T.card * (1 - p) ^ (3 - T.card) = p ^ 3 := by
      rw [hT]
      simp
    rw [hfull] at hsplit
    -- hsplit : p ^ 3 + ∑ A ∈ T.powerset with ¬ T ⊆ A, ... = 1
    have hproper : ∑ A ∈ T.powerset.filter (fun A => ¬ T ⊆ A),
        p ^ A.card * (1 - p) ^ (3 - A.card) = 1 - p ^ 3 := by
      linarith
    exact hproper
  rw [hbij, hfact, hTsum]
  exact mul_comm _ _


lemma sum_filter_blocks (B : Finset (Finset α)) (R : Finset α)
    (hdisj : (B : Set (Finset α)).PairwiseDisjoint id)
    (hcard : ∀ T ∈ B, T.card = 3) (hR : Disjoint R (B.biUnion id)) (p : ℝ) :
    ∑ E ∈ (R ∪ B.biUnion id).powerset.filter (fun E => ∀ T ∈ B, ¬ T ⊆ E),
      p ^ E.card * (1 - p) ^ ((R ∪ B.biUnion id).card - E.card)
      = (∏ T ∈ B, (1 - p ^ 3)) * ∑ F ∈ R.powerset,
        p ^ F.card * (1 - p) ^ (R.card - F.card) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
      simp
  | insert T B' hnotB ih =>
      have hdisj' : (B' : Set (Finset α)).PairwiseDisjoint id :=
        hdisj.subset (Finset.coe_subset.2 (Finset.subset_insert T B'))
      have hcard' : ∀ U ∈ B', U.card = 3 := fun U hU => hcard U (mem_insert_of_mem hU)
      have hR' : Disjoint R (B'.biUnion id) := by
        have := hR
        rw [biUnion_insert] at this
        exact (disjoint_union_right.1 this).2
      have hTU : Disjoint T (B'.biUnion id) := by
        apply Finset.disjoint_left.2
        intro a haT haU
        simp only [mem_biUnion] at haU
        obtain ⟨U, hU, haU⟩ := haU
        have hne : T ≠ U := fun h => hnotB (h.symm ▸ hU)
        have hd := hdisj (mem_insert_self T B') (mem_insert_of_mem hU) hne
        exact Finset.disjoint_left.1 hd haT haU
      have hTR : Disjoint T R := by
        have := hR
        rw [biUnion_insert] at this
        exact (disjoint_union_right.1 this).1.symm
      have hTRU : Disjoint (R ∪ B'.biUnion id) T := disjoint_union_left.2 ⟨hTR.symm, hTU.symm⟩
      have hUeq : R ∪ (T ∪ B'.biUnion id) = (R ∪ B'.biUnion id) ∪ T := by
        ext a
        simp only [mem_union]
        tauto
      have hQE : ∀ E : Finset α, (∀ U ∈ B', ¬ U ⊆ E ∩ (R ∪ B'.biUnion id)) ↔ ∀ U ∈ B', ¬ U ⊆ E := by
        intro E
        apply forall_congr'
        intro U
        apply forall_congr'
        intro hU
        have hUR : U ⊆ R ∪ B'.biUnion id :=
          (subset_biUnion_of_mem id hU).trans subset_union_right
        have : U ⊆ E ∩ (R ∪ B'.biUnion id) ↔ U ⊆ E := by
          rw [subset_inter_iff]
          exact and_iff_left hUR
        rw [this]
      have hfilter :
          ((R ∪ B'.biUnion id) ∪ T).powerset.filter (fun E => ¬ T ⊆ E ∧ ∀ U ∈ B', ¬ U ⊆ E ∩ (R ∪ B'.biUnion id))
            = ((R ∪ B'.biUnion id) ∪ T).powerset.filter (fun E => ∀ U ∈ insert T B', ¬ U ⊆ E) := by
        apply filter_congr
        intro E hE
        rw [forall_mem_insert]
        apply and_congr_right
        intro _
        exact hQE E
      have hblock := sum_filter_not_subset_of_card_three (R ∪ B'.biUnion id) T hTRU (hcard T (mem_insert_self T B'))
        (fun F => ∀ U ∈ B', ¬ U ⊆ F) p
      have hih := ih hdisj' hcard' hR'
      -- rewrite goal using biUnion_insert and hUeq
      have hgoal :
          ∑ E ∈ (R ∪ (insert T B').biUnion id).powerset.filter (fun E => ∀ U ∈ insert T B', ¬ U ⊆ E),
            p ^ E.card * (1 - p) ^ ((R ∪ (insert T B').biUnion id).card - E.card)
            = ∑ E ∈ ((R ∪ B'.biUnion id) ∪ T).powerset.filter (fun E => ∀ U ∈ insert T B', ¬ U ⊆ E),
              p ^ E.card * (1 - p) ^ (((R ∪ B'.biUnion id) ∪ T).card - E.card) := by
        simp only [biUnion_insert, id_eq]
        rw [hUeq]
      rw [hgoal, ← hfilter]
      rw [hblock]
      -- hblock second factor matches hih
      change (1 - p ^ 3) *
          (∑ F ∈ (R ∪ B'.biUnion id).powerset.filter (fun F => ∀ U ∈ B', ¬ U ⊆ F),
            p ^ F.card * (1 - p) ^ ((R ∪ B'.biUnion id).card - F.card))
        = (∏ U ∈ insert T B', (1 - p ^ 3)) * ∑ F ∈ R.powerset, p ^ F.card * (1 - p) ^ (R.card - F.card)
      rw [hih, prod_insert hnotB]
      ring


noncomputable def tripleEdges (n i : ℕ) : Finset (Sym2 (Fin n)) :=
  if h : 3 * i + 2 < n then
    {s(⟨3 * i, by omega⟩, ⟨3 * i + 1, by omega⟩),
      s(⟨3 * i, by omega⟩, ⟨3 * i + 2, by omega⟩),
      s(⟨3 * i + 1, by omega⟩, ⟨3 * i + 2, by omega⟩)}
  else ∅

noncomputable def tripleVerts (n i : ℕ) : Finset (Fin n) :=
  if h : 3 * i + 2 < n then
    {⟨3 * i, by omega⟩, ⟨3 * i + 1, by omega⟩, ⟨3 * i + 2, by omega⟩}
  else ∅


lemma triangleEdges_card {n : ℕ} {v0 v1 v2 : Fin n} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2)
    (h12 : v1 ≠ v2) :
    ({s(v0, v1), s(v0, v2), s(v1, v2)} : Finset (Sym2 (Fin n))).card = 3 := by
  have hE01 : s(v0, v1) ≠ s(v0, v2) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h12 h2
    · exact h02 h1
  have hE02 : s(v0, v1) ≠ s(v1, v2) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h01 h1
    · exact h02 h1
  have hE12 : s(v0, v2) ≠ s(v1, v2) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h01 h1
    · exact h12 h2.symm
  have hnot1 : s(v0, v1) ∉ ({s(v0, v2), s(v1, v2)} : Finset (Sym2 (Fin n))) := by
    simp [hE01, hE02]
  have hnot2 : s(v0, v2) ∉ ({s(v1, v2)} : Finset (Sym2 (Fin n))) := by
    simp [hE12]
  rw [card_insert_of_notMem hnot1, card_insert_of_notMem hnot2, card_singleton]

lemma triangleEdges_subset_top {n : ℕ} {v0 v1 v2 : Fin n} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2)
    (h12 : v1 ≠ v2) :
    ({s(v0, v1), s(v0, v2), s(v1, v2)} : Finset (Sym2 (Fin n))) ⊆
      (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  intro e he
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · simp [SimpleGraph.edgeFinset_top, Sym2.mem_diagSet, Sym2.mk_isDiag_iff, h01]
  · simp [SimpleGraph.edgeFinset_top, Sym2.mem_diagSet, Sym2.mk_isDiag_iff, h02]
  · simp [SimpleGraph.edgeFinset_top, Sym2.mem_diagSet, Sym2.mk_isDiag_iff, h12]

lemma triangle_clique {n : ℕ} {E : Finset (Sym2 (Fin n))} {v0 v1 v2 : Fin n}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
    (e01 : s(v0, v1) ∈ E) (e02 : s(v0, v2) ∈ E) (e12 : s(v1, v2) ∈ E) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsNClique 3 {v0, v1, v2} := by
  classical
  have adj_of : ∀ {a b : Fin n}, s(a, b) ∈ E → a ≠ b →
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).Adj a b := by
    intro a b h hne
    exact (SimpleGraph.fromEdgeSet_adj (E : Set (Sym2 (Fin n)))).2 ⟨Finset.mem_coe.2 h, hne⟩
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact adj_of e01 h01
    · exact adj_of e02 h02
    · apply adj_of _ (Ne.symm h01)
      rwa [Sym2.eq_swap]
    · exact absurd rfl hab
    · exact adj_of e12 h12
    · apply adj_of _ (Ne.symm h02)
      rwa [Sym2.eq_swap]
    · apply adj_of _ (Ne.symm h12)
      rwa [Sym2.eq_swap]
    · exact absurd rfl hab
  · simp [h01, h02, h12]


lemma triple_lt {n i : ℕ} (hi : i < n / 3) : 3 * i + 2 < n := by
  have h := Nat.div_add_mod n 3
  have h2 := Nat.mod_lt n (by norm_num : 0 < 3)
  omega

lemma tripleEdges_eq_of_lt {n i : ℕ} (h : 3 * i + 2 < n) :
    tripleEdges n i =
      {s(⟨3 * i, by omega⟩, ⟨3 * i + 1, by omega⟩),
        s(⟨3 * i, by omega⟩, ⟨3 * i + 2, by omega⟩),
        s(⟨3 * i + 1, by omega⟩, ⟨3 * i + 2, by omega⟩)} := by
  unfold tripleEdges
  exact dif_pos h

lemma tripleVerts_eq_of_lt {n i : ℕ} (h : 3 * i + 2 < n) :
    tripleVerts n i =
      {⟨3 * i, by omega⟩, ⟨3 * i + 1, by omega⟩, ⟨3 * i + 2, by omega⟩} := by
  unfold tripleVerts
  exact dif_pos h

lemma triple_distinct_of_lt {n i : ℕ} (h : 3 * i + 2 < n) :
    (⟨3 * i, by omega⟩ : Fin n) ≠ ⟨3 * i + 1, by omega⟩ ∧
      (⟨3 * i, by omega⟩ : Fin n) ≠ ⟨3 * i + 2, by omega⟩ ∧
        (⟨3 * i + 1, by omega⟩ : Fin n) ≠ ⟨3 * i + 2, by omega⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := Fin.ext_iff.1 h <;> dsimp at this <;> omega

lemma triple_block_of_mem {n i : ℕ} {e : Sym2 (Fin n)} (h : 3 * i + 2 < n)
    (he : e ∈ tripleEdges n i) : ∀ v ∈ e, v.val / 3 = i := by
  rw [tripleEdges_eq_of_lt h] at he
  intro v hv
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · rw [← Sym2.mem_iff_mem, Sym2.mem_iff'] at hv
    rcases hv with rfl | rfl <;> dsimp <;> omega
  · rw [← Sym2.mem_iff_mem, Sym2.mem_iff'] at hv
    rcases hv with rfl | rfl <;> dsimp <;> omega
  · rw [← Sym2.mem_iff_mem, Sym2.mem_iff'] at hv
    rcases hv with rfl | rfl <;> dsimp <;> omega


lemma tripleEdges_disjoint {n i j : ℕ} (hi : i < n / 3) (hj : j < n / 3) (hij : i ≠ j) :
    Disjoint (tripleEdges n i) (tripleEdges n j) := by
  apply Finset.disjoint_left.2
  intro e hei hej
  let v := e.out.1
  have hv : v ∈ e := Sym2.out_fst_mem e
  have hbi := triple_block_of_mem (triple_lt hi) hei v hv
  have hbj := triple_block_of_mem (triple_lt hj) hej v hv
  exact hij (hbi.symm.trans hbj)

lemma tripleEdges_card_of_lt {n i : ℕ} (h : 3 * i + 2 < n) : (tripleEdges n i).card = 3 := by
  rw [tripleEdges_eq_of_lt h]
  obtain ⟨h01, h02, h12⟩ := triple_distinct_of_lt h
  exact triangleEdges_card h01 h02 h12

lemma tripleEdges_subset_top_of_lt {n i : ℕ} (h : 3 * i + 2 < n) :
    tripleEdges n i ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  rw [tripleEdges_eq_of_lt h]
  obtain ⟨h01, h02, h12⟩ := triple_distinct_of_lt h
  exact triangleEdges_subset_top h01 h02 h12

lemma triple_clique_of_subset {n i : ℕ} {E : Finset (Sym2 (Fin n))} (h : 3 * i + 2 < n)
    (hsub : tripleEdges n i ⊆ E) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsNClique 3 (tripleVerts n i) := by
  rw [tripleEdges_eq_of_lt h] at hsub
  rw [tripleVerts_eq_of_lt h]
  obtain ⟨h01, h02, h12⟩ := triple_distinct_of_lt h
  apply triangle_clique h01 h02 h12
  · apply hsub
    simp
  · apply hsub
    simp
  · apply hsub
    simp


noncomputable def edgeSetTop (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

lemma edgeSetTop_card (n : ℕ) : (edgeSetTop n).card = Nat.choose n 2 := by
  dsimp [edgeSetTop]
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  simp

noncomputable def tripleBlocks (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  (Finset.range (n / 3)).image (tripleEdges n)


lemma tripleBlocks_card (n : ℕ) : (tripleBlocks n).card = n / 3 := by
  unfold tripleBlocks
  rw [card_image_of_injOn, card_range]
  intro i hi j hj hij
  by_contra hne
  have hd := tripleEdges_disjoint (mem_range.1 hi) (mem_range.1 hj) hne
  rw [hij] at hd
  have hemp := (Finset.disjoint_self_iff_empty (tripleEdges n j)).1 hd
  have hcard := tripleEdges_card_of_lt (triple_lt (mem_range.1 hj))
  rw [hemp] at hcard
  simp at hcard

lemma tripleBlocks_pairwise (n : ℕ) : (tripleBlocks n : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint id := by
  intro T hT U hU hne
  simp only [tripleBlocks, mem_coe, mem_image, mem_range] at hT hU
  obtain ⟨i, hi, rfl⟩ := hT
  obtain ⟨j, hj, rfl⟩ := hU
  apply tripleEdges_disjoint hi hj
  intro hij
  exact hne (by rw [hij])

lemma tripleBlocks_card_eq (n : ℕ) : ∀ T ∈ tripleBlocks n, T.card = 3 := by
  intro T hT
  simp only [tripleBlocks, mem_image, mem_range] at hT
  obtain ⟨i, hi, rfl⟩ := hT
  exact tripleEdges_card_of_lt (triple_lt hi)

lemma tripleBlocks_subset (n : ℕ) : (tripleBlocks n).biUnion id ⊆ edgeSetTop n := by
  intro e he
  simp only [tripleBlocks, mem_biUnion, mem_image, mem_range] at he
  obtain ⟨T, ⟨i, hi, rfl⟩, he⟩ := he
  exact tripleEdges_subset_top_of_lt (triple_lt hi) he


lemma triangleFree_weighted_bound {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (Finset (Sym2 (Fin n))))
    (hF : ∀ E, E ∈ F ↔ E ∈ Finset.powersetCard M (edgeSetTop n) ∧
      ¬ ∃ s : Finset (Fin n),
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsNClique 3 s) :
    (F.card : ℝ) * (p ^ M * (1 - p) ^ ((edgeSetTop n).card - M))
      ≤ (1 - p ^ 3) ^ (n / 3) := by
  classical
  have hU : (tripleBlocks n).biUnion id ⊆ edgeSetTop n := tripleBlocks_subset n
  have hRU : (edgeSetTop n \ (tripleBlocks n).biUnion id) ∪ (tripleBlocks n).biUnion id
      = edgeSetTop n := sdiff_union_of_subset hU
  have hRdisj : Disjoint (edgeSetTop n \ (tripleBlocks n).biUnion id)
      ((tripleBlocks n).biUnion id) := disjoint_sdiff_self_left
  have hblocks := sum_filter_blocks (tripleBlocks n) (edgeSetTop n \ (tripleBlocks n).biUnion id)
    (tripleBlocks_pairwise n) (tripleBlocks_card_eq n) hRdisj p
  rw [hRU] at hblocks
  rw [Finset.filter_congr_decidable _ _ _] at hblocks
  have hprod : ∏ T ∈ tripleBlocks n, (1 - p ^ 3) = (1 - p ^ 3) ^ (n / 3) := by
    rw [prod_const, tripleBlocks_card]
  have hsumR := sum_powerset_weight (edgeSetTop n \ (tripleBlocks n).biUnion id) p
  rw [hprod, hsumR, mul_one] at hblocks
  have hterm : ∀ E ∈ F, p ^ E.card * (1 - p) ^ ((edgeSetTop n).card - E.card) =
      p ^ M * (1 - p) ^ ((edgeSetTop n).card - M) := by
    intro E hE
    obtain ⟨hEmem, _⟩ := (hF E).1 hE
    simp only [mem_powersetCard] at hEmem
    rw [hEmem.2]
  have hsumF : ∑ E ∈ F, p ^ E.card * (1 - p) ^ ((edgeSetTop n).card - E.card) =
      (F.card : ℝ) * (p ^ M * (1 - p) ^ ((edgeSetTop n).card - M)) := by
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  rw [← hsumF, ← hblocks]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro E hE
    obtain ⟨hEmem, hnP⟩ := (hF E).1 hE
    simp only [mem_powersetCard] at hEmem
    obtain ⟨hEsub, hEcard⟩ := hEmem
    apply mem_filter.2
    refine ⟨mem_powerset.2 hEsub, ?_⟩
    intro T hT
    simp only [tripleBlocks, mem_image, mem_range] at hT
    obtain ⟨i, hi, rfl⟩ := hT
    intro hsubT
    apply hnP
    exact ⟨tripleVerts n i, triple_clique_of_subset (triple_lt hi) hsubT⟩
  · intro E hE _
    exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _)


lemma cliqueProbability_eq_finset (k n M : ℕ) :
    Src.S_mo_11118.cliqueProbability k n M =
      (((Finset.powersetCard M (edgeSetTop n)).filter (fun E : Finset (Sym2 (Fin n)) =>
        ∃ s : Finset (Fin n),
          (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsNClique k s)).card : ℝ)
        / (Finset.powersetCard M (edgeSetTop n)).card := by
  classical
  unfold Src.S_mo_11118.cliqueProbability
  dsimp [edgeSetTop]
  apply congrArg₂ (fun a b : ℕ => (a : ℝ) / (b : ℝ)) ?_ rfl
  -- favorable.card = finset filter card
  symm
  apply Finset.card_bij (fun (E : Finset (Sym2 (Fin n))) _ => (E : Set (Sym2 (Fin n))))
  · intro E hE
    simp only [mem_filter, mem_powersetCard] at hE
    obtain ⟨hEmem, hP⟩ := hE
    -- show ↑E ∈ samples.sup ... and P
    apply mem_filter.2
    refine ⟨?_, hP⟩
    simp only [mem_sup, mem_singleton]
    exact ⟨E, mem_powersetCard.2 hEmem, rfl⟩
  · intro E₁ hE₁ E₂ hE₂ h
    exact Finset.coe_injective h
  · intro E hE
    simp only [mem_filter] at hE
    obtain ⟨hEsup, hP⟩ := hE
    simp only [mem_sup, mem_singleton] at hEsup
    obtain ⟨F, hF, rfl⟩ := hEsup
    exact ⟨F, mem_filter.2 ⟨hF, hP⟩, rfl⟩

lemma cliqueProbability_le_one (k n M : ℕ) : Src.S_mo_11118.cliqueProbability k n M ≤ 1 := by
  classical
  rw [cliqueProbability_eq_finset]
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)

lemma cliqueProbability_nonneg (k n M : ℕ) : 0 ≤ Src.S_mo_11118.cliqueProbability k n M := by
  classical
  rw [cliqueProbability_eq_finset]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma one_sub_cliqueProb_mul_binom_le {n M : ℕ} (hM : M ≤ (edgeSetTop n).card)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - Src.S_mo_11118.cliqueProbability 3 n M) *
        ((Nat.choose (edgeSetTop n).card M : ℝ) * p ^ M * (1 - p) ^ ((edgeSetTop n).card - M))
      ≤ (1 - p ^ 3) ^ (n / 3) := by
  classical
  let samples := Finset.powersetCard M (edgeSetTop n)
  let fav := samples.filter (fun E : Finset (Sym2 (Fin n)) =>
    ∃ s : Finset (Fin n),
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsNClique 3 s)
  let F := samples.filter (fun E : Finset (Sym2 (Fin n)) => ¬ ∃ s : Finset (Fin n),
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsNClique 3 s)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := samples) (p := fun E : Finset (Sym2 (Fin n)) => ∃ s : Finset (Fin n),
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsNClique 3 s)
  have hFle : fav.card ≤ samples.card := by
    dsimp [fav]
    exact Finset.card_filter_le _ _
  have hFcard : F.card = samples.card - fav.card := by
    dsimp [F, fav]
    omega
  have hcast : (F.card : ℝ) = samples.card - fav.card := by
    rw [hFcard, Nat.cast_sub hFle]
  have hsamples : samples.card = Nat.choose (edgeSetTop n).card M := by
    exact Finset.card_powersetCard _ _
  have hsamples_pos : 0 < samples.card := by
    rw [hsamples]
    exact Nat.choose_pos hM
  have hsamples_ne : (samples.card : ℝ) ≠ 0 := by
    exact_mod_cast hsamples_pos.ne'
  have hq : 1 - Src.S_mo_11118.cliqueProbability 3 n M = (F.card : ℝ) / samples.card := by
    rw [cliqueProbability_eq_finset]
    change 1 - (fav.card : ℝ) / samples.card = _
    rw [one_sub_div hsamples_ne, ← hcast]
  have hFmem : ∀ E, E ∈ F ↔ E ∈ Finset.powersetCard M (edgeSetTop n) ∧
      ¬ ∃ s : Finset (Fin n),
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsNClique 3 s := by
    intro E
    simp [F, samples]
  have hweighted := triangleFree_weighted_bound p hp0 hp1 F hFmem
  have hsamples_choose : (samples.card : ℝ) = Nat.choose (edgeSetTop n).card M := by
    exact_mod_cast hsamples
  rw [hq]
  -- (F/samples) * (choose * w) = F * w
  have heq : (F.card : ℝ) / samples.card *
      ((Nat.choose (edgeSetTop n).card M : ℝ) * p ^ M * (1 - p) ^ ((edgeSetTop n).card - M))
      = (F.card : ℝ) * (p ^ M * (1 - p) ^ ((edgeSetTop n).card - M)) := by
    rw [← hsamples_choose]
    field_simp [hsamples_ne]
  rw [heq]
  exact hweighted


noncomputable def binomTerm (N j : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j)

section BinomMode

variable {N M : ℕ} (hMN : M < N) (p : ℝ) (hp : p = (M : ℝ) / N)

include hMN p hp

lemma binom_N_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le M) hMN

lemma binom_p_lt_one : p < 1 := by
  rw [hp]
  have hN : 0 < (N : ℝ) := by exact_mod_cast binom_N_pos hMN p hp
  have hM : (M : ℝ) < N := by exact_mod_cast hMN
  exact (div_lt_one hN).2 hM

lemma binom_p_nonneg : 0 ≤ p := by
  rw [hp]
  positivity

lemma binom_one_sub_pos : 0 < 1 - p := sub_pos.2 (binom_p_lt_one hMN p hp)

lemma binom_step (j : ℕ) (hj : j < N) :
    (Nat.choose N (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (N - (j + 1)) * ((j + 1 : ℝ) * (1 - p))
      = (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) * (((N - j : ℕ) : ℝ) * p) := by
  have hchoose : (Nat.choose N (j + 1) : ℝ) * (j + 1) =
      (Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N j
  have hexp : N - (j + 1) + 1 = N - j := by omega
  have hpow : (1 - p) ^ (N - (j + 1)) * (1 - p) = (1 - p) ^ (N - j) := by
    rw [← pow_succ, hexp]
  calc
    (Nat.choose N (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (N - (j + 1)) * ((j + 1 : ℝ) * (1 - p))
        = ((Nat.choose N (j + 1) : ℝ) * (j + 1)) * p ^ (j + 1) *
            ((1 - p) ^ (N - (j + 1)) * (1 - p)) := by ring
    _ = ((Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ)) * (p ^ j * p) * (1 - p) ^ (N - j) := by
          rw [hchoose, hpow, pow_succ]
    _ = (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) * (((N - j : ℕ) : ℝ) * p) := by ring

lemma binom_cond_of_lt_M (j : ℕ) (hjM : j < M) :
    (j + 1 : ℝ) * (1 - p) ≤ ((N - j : ℕ) : ℝ) * p := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast binom_N_pos hMN p hp
  have hM : (M : ℝ) ≤ N := by exact_mod_cast le_of_lt hMN
  have hjM' : (j : ℝ) + 1 ≤ M := by exact_mod_cast hjM
  have hjN : j ≤ N := le_trans (le_of_lt hjM) (le_of_lt hMN)
  have hcast : ((N - j : ℕ) : ℝ) = N - j := Nat.cast_sub hjN
  rw [hp, hcast]
  field_simp [hN.ne']
  nlinarith [hjM', hM, hN]

lemma binom_cond_of_le_M (j : ℕ) (hMj : M ≤ j) (hjN : j < N) :
    ((N - j : ℕ) : ℝ) * p ≤ (j + 1 : ℝ) * (1 - p) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast binom_N_pos hMN p hp
  have hM : (M : ℝ) ≤ N := by exact_mod_cast le_of_lt hMN
  have hMj' : (M : ℝ) ≤ j := by exact_mod_cast hMj
  have hjN : j ≤ N := le_of_lt hjN
  have hcast : ((N - j : ℕ) : ℝ) = N - j := Nat.cast_sub hjN
  rw [hp, hcast]
  field_simp [hN.ne']
  nlinarith [hMj', hM, hN]


lemma binom_succ_le_of_lt_M (j : ℕ) (hjM : j < M) : binomTerm N j p ≤ binomTerm N (j + 1) p := by
  have hjN : j < N := lt_trans hjM hMN
  have hstep := binom_step hMN p hp j hjN
  have hcond := binom_cond_of_lt_M hMN p hp j hjM
  have hA : 0 < (j + 1 : ℝ) * (1 - p) :=
    mul_pos (by positivity) (binom_one_sub_pos hMN p hp)
  have hB : 0 ≤ binomTerm N j p := by
    dsimp [binomTerm]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (binom_p_nonneg hMN p hp) _))
      (pow_nonneg (le_of_lt (binom_one_sub_pos hMN p hp)) _)
  have hmul := mul_le_mul_of_nonneg_left hcond hB
  dsimp [binomTerm] at hstep ⊢
  have hstep' : binomTerm N (j + 1) p * ((j + 1 : ℝ) * (1 - p)) =
      binomTerm N j p * (((N - j : ℕ) : ℝ) * p) := hstep
  -- hmul : B j * ((j+1)(1-p)) ≤ B j * ((N-j)p)
  have hle : binomTerm N j p * ((j + 1 : ℝ) * (1 - p)) ≤
      binomTerm N (j + 1) p * ((j + 1 : ℝ) * (1 - p)) := hmul.trans_eq hstep'.symm
  exact le_of_mul_le_mul_right hle hA

lemma binom_succ_le_of_le_M (j : ℕ) (hMj : M ≤ j) (hjN : j < N) :
    binomTerm N (j + 1) p ≤ binomTerm N j p := by
  have hstep := binom_step hMN p hp j hjN
  have hcond := binom_cond_of_le_M hMN p hp j hMj hjN
  have hA : 0 < (j + 1 : ℝ) * (1 - p) :=
    mul_pos (by positivity) (binom_one_sub_pos hMN p hp)
  have hB : 0 ≤ binomTerm N j p := by
    dsimp [binomTerm]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (binom_p_nonneg hMN p hp) _))
      (pow_nonneg (le_of_lt (binom_one_sub_pos hMN p hp)) _)
  have hmul := mul_le_mul_of_nonneg_left hcond hB
  dsimp [binomTerm] at hstep ⊢
  have hstep' : binomTerm N (j + 1) p * ((j + 1 : ℝ) * (1 - p)) =
      binomTerm N j p * (((N - j : ℕ) : ℝ) * p) := hstep
  -- hmul : B j * ((N-j)p) ≤ B j * ((j+1)(1-p))
  have hle : binomTerm N (j + 1) p * ((j + 1 : ℝ) * (1 - p)) ≤
      binomTerm N j p * ((j + 1 : ℝ) * (1 - p)) := hstep'.le.trans hmul
  exact le_of_mul_le_mul_right hle hA

lemma binom_le_of_le_M (j : ℕ) (hj : j ≤ M) : binomTerm N j p ≤ binomTerm N M p := by
  have H := Nat.le_induction (P := fun m _ => m ≤ M → binomTerm N j p ≤ binomTerm N m p)
    (fun _ => le_refl _)
    (fun m hjm ih hmM =>
      (ih (le_trans (Nat.le_succ m) hmM)).trans
        (binom_succ_le_of_lt_M hMN p hp m (Nat.lt_of_succ_le hmM)))
    M hj
  exact H le_rfl

lemma binom_le_of_M_le (j : ℕ) (hMj : M ≤ j) (hjN : j ≤ N) : binomTerm N j p ≤ binomTerm N M p := by
  have H := Nat.le_induction (P := fun m _ => m ≤ N → binomTerm N m p ≤ binomTerm N M p)
    (fun _ => le_refl _)
    (fun m hMm ih hmN =>
      (binom_succ_le_of_le_M hMN p hp m hMm (Nat.lt_of_succ_le hmN)).trans
        (ih (le_trans (Nat.le_succ m) hmN)))
    j hMj
  exact H hjN

lemma binom_sum : ∑ j ∈ Finset.range (N + 1), binomTerm N j p = 1 := by
  classical
  have hw := sum_powerset_weight (Finset.range N) p
  rw [Finset.card_range] at hw
  have hps := Finset.sum_powerset (Finset.range N)
    (fun E => p ^ E.card * (1 - p) ^ (N - E.card))
  rw [Finset.card_range] at hps
  rw [hps] at hw
  have hinner : ∀ j ∈ Finset.range (N + 1),
      ∑ E ∈ Finset.powersetCard j (Finset.range N), p ^ E.card * (1 - p) ^ (N - E.card) =
        binomTerm N j p := by
    intro j hj
    have h := Finset.sum_powersetCard j (Finset.range N) (fun c => p ^ c * (1 - p) ^ (N - c))
    rw [Finset.card_range] at h
    simpa [binomTerm, nsmul_eq_mul, mul_assoc] using h
  rw [Finset.sum_congr rfl hinner] at hw
  exact hw

lemma binom_mode_lower : 1 / (N + 1 : ℝ) ≤ binomTerm N M p := by
  classical
  have hsum := binom_sum hMN p hp
  have hle : ∀ j ∈ Finset.range (N + 1), binomTerm N j p ≤ binomTerm N M p := by
    intro j hj
    simp only [Finset.mem_range] at hj
    have hjN : j ≤ N := Nat.le_of_lt_succ hj
    rcases le_total j M with h | h
    · exact binom_le_of_le_M hMN p hp j h
    · exact binom_le_of_M_le hMN p hp j h hjN
  have hbound : ∑ j ∈ Finset.range (N + 1), binomTerm N j p ≤
      ∑ j ∈ Finset.range (N + 1), binomTerm N M p := Finset.sum_le_sum hle
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbound
  have hNpos : 0 < (N + 1 : ℝ) := by positivity
  -- 1 ≤ (N+1) * B M
  have := hbound
  rw [div_le_iff₀ hNpos]
  -- goal 1 ≤ B M * (N+1)? div_le_iff gives 1 ≤ B M*(N+1)
  simpa [mul_comm] using this

end BinomMode

lemma one_sub_cliqueProb_le {n M : ℕ} (hMN : M < (edgeSetTop n).card) :
    1 - Src.S_mo_11118.cliqueProbability 3 n M ≤
      ((edgeSetTop n).card + 1 : ℝ) *
        (1 - ((M : ℝ) / (edgeSetTop n).card) ^ 3) ^ (n / 3) := by
  classical
  let N := (edgeSetTop n).card
  let p := (M : ℝ) / N
  have hp : p = (M : ℝ) / N := rfl
  have hp0 : 0 ≤ p := by
    dsimp [p]
    positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    have hN : 0 < (N : ℝ) := by
      dsimp [N]
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le M) hMN
    exact (div_le_one hN).2 (by exact_mod_cast le_of_lt hMN)
  have hqB := one_sub_cliqueProb_mul_binom_le (le_of_lt hMN) p hp0 hp1
  have hmode := binom_mode_lower hMN p hp
  have hqnonneg : 0 ≤ 1 - Src.S_mo_11118.cliqueProbability 3 n M := by
    apply sub_nonneg.2
    rw [cliqueProbability_eq_finset]
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_filter_le _ _
  have hmul := mul_le_mul_of_nonneg_left hmode hqnonneg
  -- hmul : (1-t) * (1/(N+1)) ≤ (1-t) * binomTerm
  have hle := hmul.trans hqB
  have hNpos : 0 < (N + 1 : ℝ) := by positivity
  -- rewrite binomTerm as choose*p^M*(1-p)^(N-M)
  dsimp [binomTerm, N, p] at hmode hle ⊢
  have hdiv : (1 - Src.S_mo_11118.cliqueProbability 3 n M) / (N + 1 : ℝ) ≤
      (1 - ((M : ℝ) / N) ^ 3) ^ (n / 3) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hle
  have := (div_le_iff₀ hNpos).1 hdiv
  simpa [mul_comm] using this



lemma numeric_M (m : ℕ) (hm : 3 ≤ m) : m ^ 7 + 1 ≤ Nat.choose (m ^ 4) 2 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hm3 : (27 : ℝ) ≤ (m : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hmR 3
    norm_num at h
    exact h
  have hm4 : (81 : ℝ) ≤ (m : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hmR 4
    norm_num at h
    exact h
  have hm7 : (27 : ℝ) * (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 7 := by
    calc
      (27 : ℝ) * (m : ℝ) ^ 4 = (m : ℝ) ^ 4 * 27 := by ring
      _ ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hm3 (pow_nonneg hm0 4)
      _ = (m : ℝ) ^ 7 := by ring
  have hN : (Nat.choose (m ^ 4) 2 : ℝ) = (m : ℝ) ^ 4 * ((m : ℝ) ^ 4 - 1) / 2 := by
    rw [Nat.cast_choose_two]
    norm_cast
  have hmain : (m : ℝ) ^ 7 + 1 ≤ (m : ℝ) ^ 4 * ((m : ℝ) ^ 4 - 1) / 2 := by
    nlinarith [hmR, hm3, hm4, hm7]
  have hcast : ((m ^ 7 + 1 : ℕ) : ℝ) ≤ Nat.choose (m ^ 4) 2 := by
    push_cast
    exact hmain.trans_eq hN.symm
  exact_mod_cast hcast


lemma numeric_sp (m : ℕ) (hm : 3 ≤ m) :
    (m : ℝ) ≤ ((m ^ 4 / 3 : ℕ) : ℝ) * ((m ^ 7 : ℝ) / (Nat.choose (m ^ 4) 2 : ℝ)) ^ 3 := by
  classical
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm4 : (81 : ℝ) ≤ (m : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hmR 4
    norm_num at h
    exact h
  have hn : ((m ^ 4 : ℕ) : ℝ) = (m : ℝ) ^ 4 := by norm_cast
  have hdiv := Nat.div_add_mod (m ^ 4) 3
  have hmod := Nat.mod_lt (m ^ 4) (by norm_num : 0 < 3)
  have hmodR : ((m ^ 4 % 3 : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast Nat.le_of_lt_succ hmod
  have hdivR : (3 : ℝ) * ((m ^ 4 / 3 : ℕ) : ℝ) + ((m ^ 4 % 3 : ℕ) : ℝ) = (m : ℝ) ^ 4 := by
    exact_mod_cast hdiv
  have hs : ((m : ℝ) ^ 4 - 2) / 3 ≤ ((m ^ 4 / 3 : ℕ) : ℝ) := by
    linarith [hdivR, hmodR]
  have hN : (Nat.choose (m ^ 4) 2 : ℝ) = (m : ℝ) ^ 4 * ((m : ℝ) ^ 4 - 1) / 2 := by
    rw [Nat.cast_choose_two]
    norm_cast
  have hNle : (Nat.choose (m ^ 4) 2 : ℝ) ≤ (m : ℝ) ^ 8 / 2 := by
    rw [hN]
    have h4 : 0 ≤ (m : ℝ) ^ 4 := pow_nonneg (le_of_lt hm0) 4
    nlinarith [h4]
  have hMpos : 0 < m ^ 7 + 1 := Nat.succ_pos _
  have hNpos : (0 : ℝ) < Nat.choose (m ^ 4) 2 := by
    exact_mod_cast lt_of_lt_of_le hMpos (numeric_M m hm)
  have hM0 : (0 : ℝ) ≤ (m ^ 7 : ℝ) := by positivity
  have hle := div_le_div_of_nonneg_left hM0 hNpos hNle
  have hleft : (m ^ 7 : ℝ) / ((m : ℝ) ^ 8 / 2) = 2 / (m : ℝ) := by
    field_simp [hm0.ne']
  rw [hleft] at hle
  have hcube := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 / (m : ℝ)) hle 3
  have hprod := mul_le_mul hs hcube (by positivity) (Nat.cast_nonneg _)
  have hfinal : (m : ℝ) ≤ ((m : ℝ) ^ 4 - 2) / 3 * (2 / (m : ℝ)) ^ 3 := by
    field_simp [hm0.ne']
    nlinarith [hm4, hmR]
  exact hfinal.trans hprod


noncomputable def edgePoly : Polynomial ℝ :=
  Polynomial.C (1 / 2) * (Polynomial.X ^ 4 * (Polynomial.X ^ 4 - 1))

lemma cast_choose_two_real (n : ℕ) :
    (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right]
  have hdiv : 2 ∣ n * (n - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
  rw [Nat.cast_div hdiv (by norm_num : (2 : ℝ) ≠ 0)]
  cases n with
  | zero => norm_num
  | succ k =>
      have h1 : 1 ≤ k + 1 := by omega
      rw [Nat.cast_mul, Nat.cast_sub h1]
      push_cast
      ring

lemma edgePoly_eval (m : ℕ) : edgePoly.eval (m : ℝ) = (Nat.choose (m ^ 4) 2 : ℝ) := by
  rw [edgePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  rw [cast_choose_two_real]
  push_cast
  ring

lemma Q_eval (P : Polynomial ℝ) (m : ℕ) :
    (Polynomial.C 2 * ((edgePoly + 1) * (P.comp (Polynomial.X ^ 4)))).eval (m : ℝ)
      = 2 * ((Nat.choose (m ^ 4) 2 : ℝ) + 1) * P.eval ((m ^ 4 : ℕ) : ℝ) := by
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_add,
    edgePoly_eval, Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X]
  push_cast
  ring

lemma one_sub_cliqueProb_exp_le {m : ℕ} (hm : 3 ≤ m) :
    1 - Src.S_mo_11118.cliqueProbability 3 (m ^ 4) (m ^ 7) ≤
      ((Nat.choose (m ^ 4) 2 : ℝ) + 1) * Real.exp (-(m : ℝ)) := by
  have hMN : m ^ 7 < (edgeSetTop (m ^ 4)).card := by
    rw [edgeSetTop_card]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (numeric_M m hm)
  have hcle := one_sub_cliqueProb_le hMN
  rw [edgeSetTop_card] at hcle
  push_cast at hcle
  have hNpos : (0 : ℝ) < (Nat.choose (m ^ 4) 2 : ℝ) := by
    have h := lt_of_lt_of_le (Nat.succ_pos (m ^ 7)) (numeric_M m hm)
    exact_mod_cast h
  have hM0 : (0 : ℝ) ≤ (m ^ 7 : ℝ) := by positivity
  have hpM : (m ^ 7 : ℝ) ≤ (Nat.choose (m ^ 4) 2 : ℝ) := by
    have h := le_trans (Nat.le_succ (m ^ 7)) (numeric_M m hm)
    exact_mod_cast h
  have hpdiv : (m ^ 7 : ℝ) / (Nat.choose (m ^ 4) 2 : ℝ) ≤ 1 := (div_le_one hNpos).2 hpM
  have hpdiv0 : 0 ≤ (m ^ 7 : ℝ) / (Nat.choose (m ^ 4) 2 : ℝ) := div_nonneg hM0 hNpos.le
  have hp3le : ((m ^ 7 : ℝ) / (Nat.choose (m ^ 4) 2 : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ hpdiv0 hpdiv
  have hbase : 0 ≤ 1 - ((m ^ 7 : ℝ) / (Nat.choose (m ^ 4) 2 : ℝ)) ^ 3 := sub_nonneg.2 hp3le
  have h1exp : 1 - ((m ^ 7 : ℝ) / (Nat.choose (m ^ 4) 2 : ℝ)) ^ 3 ≤
      Real.exp (-(((m ^ 7 : ℝ) / (Nat.choose (m ^ 4) 2 : ℝ)) ^ 3)) := Real.one_sub_le_exp_neg _
  have h2 := pow_le_pow_left₀ hbase h1exp (m ^ 4 / 3)
  have h3 : (Real.exp (-(((m ^ 7 : ℝ) / (Nat.choose (m ^ 4) 2 : ℝ)) ^ 3))) ^ (m ^ 4 / 3)
      = Real.exp (-(((m ^ 4 / 3 : ℕ) : ℝ) * (((m ^ 7 : ℝ) / (Nat.choose (m ^ 4) 2 : ℝ)) ^ 3))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h4 : -(((m ^ 4 / 3 : ℕ) : ℝ) * (((m ^ 7 : ℝ) / (Nat.choose (m ^ 4) 2 : ℝ)) ^ 3)) ≤ -(m : ℝ) := by
    have := numeric_sp m hm
    linarith [this]
  have hpow : (1 - ((m ^ 7 : ℝ) / (Nat.choose (m ^ 4) 2 : ℝ)) ^ 3) ^ (m ^ 4 / 3) ≤ Real.exp (-(m : ℝ)) := by
    rw [h3] at h2
    exact h2.trans (Real.exp_le_exp.2 h4)
  have hA0 : 0 ≤ (Nat.choose (m ^ 4) 2 : ℝ) + 1 := by positivity
  exact hcle.trans (mul_le_mul_of_nonneg_left hpow hA0)

lemma half_exp_bound {m : ℕ}
    (hR : (edgePoly + 1).eval (m : ℝ) / Real.exp (m : ℝ) < 1 / 2) :
    ((Nat.choose (m ^ 4) 2 : ℝ) + 1) * Real.exp (-(m : ℝ)) ≤ 1 / 2 := by
  have hReval : (edgePoly + 1).eval (m : ℝ) = (Nat.choose (m ^ 4) 2 : ℝ) + 1 := by
    rw [Polynomial.eval_add, edgePoly_eval, Polynomial.eval_one]
  have hpos := Real.exp_pos (m : ℝ)
  have hlt : (Nat.choose (m ^ 4) 2 : ℝ) + 1 < (1 / 2) * Real.exp (m : ℝ) := by
    have := (div_lt_iff₀ hpos).1 hR
    rwa [hReval] at this
  rw [Real.exp_neg, mul_inv_le_iff₀ hpos]
  exact le_of_lt hlt

lemma two_mul_one_sub_cliqueProb_mul_eval_lt_one {m : ℕ} {P : Polynomial ℝ} (hm : 3 ≤ m)
    (hQ : (Polynomial.C 2 * ((edgePoly + 1) * (P.comp (Polynomial.X ^ 4)))).eval (m : ℝ) /
        Real.exp (m : ℝ) < 1)
    (hP : 0 < P.eval ((m ^ 4 : ℕ) : ℝ)) :
    2 * (1 - Src.S_mo_11118.cliqueProbability 3 (m ^ 4) (m ^ 7)) * P.eval ((m ^ 4 : ℕ) : ℝ) < 1 := by
  have hbound := one_sub_cliqueProb_exp_le hm
  have hpos := Real.exp_pos (m : ℝ)
  have hQlt : 2 * ((Nat.choose (m ^ 4) 2 : ℝ) + 1) * P.eval ((m ^ 4 : ℕ) : ℝ) < Real.exp (m : ℝ) := by
    have := (div_lt_iff₀ hpos).1 hQ
    rw [Q_eval] at this
    simpa using this
  have h1 : 2 * (1 - Src.S_mo_11118.cliqueProbability 3 (m ^ 4) (m ^ 7)) * P.eval ((m ^ 4 : ℕ) : ℝ) ≤
      2 * (((Nat.choose (m ^ 4) 2 : ℝ) + 1) * Real.exp (-(m : ℝ))) * P.eval ((m ^ 4 : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hbound (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hP.le)
    ring_nf at h ⊢
    linarith [h]
  have h2 : 2 * (((Nat.choose (m ^ 4) 2 : ℝ) + 1) * Real.exp (-(m : ℝ))) * P.eval ((m ^ 4 : ℕ) : ℝ) < 1 := by
    rw [Real.exp_neg]
    have hQinv := mul_lt_mul_of_pos_right hQlt (inv_pos.2 hpos)
    rw [mul_inv_cancel₀ hpos.ne'] at hQinv
    have heq : 2 * (((Nat.choose (m ^ 4) 2 : ℝ) + 1) * (Real.exp (m : ℝ))⁻¹) * P.eval ((m ^ 4 : ℕ) : ℝ)
        = (2 * ((Nat.choose (m ^ 4) 2 : ℝ) + 1) * P.eval ((m ^ 4 : ℕ) : ℝ)) * (Real.exp (m : ℝ))⁻¹ := by ring
    rw [heq]
    exact hQinv
  exact h1.trans_lt h2

lemma key_contradiction {tM tM1 q P : ℝ} (hP : 0 < P) (htM : 1 / 2 ≤ tM) (ht1 : tM1 ≤ 1)
    (htMle : tM ≤ 1) (hqdef : q = 1 - tM) (hkey : 2 * q * P < 1)
    (hdisj : 1 / P ≤ tM1 - tM ∨ 1 + 1 / P ≤ tM1 / tM) : False := by
  have htMpos : 0 < tM := by linarith
  have hδ : tM1 - tM ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hratio : tM1 / tM ≤ 1 + 2 * q := by
    rw [div_le_iff₀ htMpos]
    nlinarith [ht1, htM, hq0, hqdef]
  rcases hdisj with hA | hB
  · have h1 : 1 / P ≤ q := hA.trans hδ
    have h2 : 1 ≤ q * P := by
      have := (div_le_iff₀ hP).1 h1
      simpa using this
    nlinarith [hkey, h2]
  · have h1 : 1 / P ≤ 2 * q := by
      have := hB.trans hratio
      linarith
    have h2 : 1 ≤ 2 * q * P := by
      have := (div_le_iff₀ hP).1 h1
      simpa using this
    linarith [hkey, h2]

theorem claim_fails : ¬ Src.S_mo_11118.Claim := by
  intro hClaim
  obtain ⟨P, N, hN, hprop⟩ := hClaim 3 (7 / 4 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  have hQt := (Polynomial.tendsto_div_exp_atTop
      (Polynomial.C 2 * ((edgePoly + 1) * (P.comp (Polynomial.X ^ 4))))).comp
      tendsto_natCast_atTop_atTop
  have hRt := (Polynomial.tendsto_div_exp_atTop (edgePoly + 1)).comp tendsto_natCast_atTop_atTop
  have hQev : ∀ᶠ m : ℕ in Filter.atTop,
      (Polynomial.C 2 * ((edgePoly + 1) * (P.comp (Polynomial.X ^ 4)))).eval (m : ℝ) /
        Real.exp (m : ℝ) < 1 :=
    hQt.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hRev : ∀ᶠ m : ℕ in Filter.atTop,
      (edgePoly + 1).eval (m : ℝ) / Real.exp (m : ℝ) < 1 / 2 :=
    hRt.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨mQ, hmQ⟩ := Filter.eventually_atTop.1 hQev
  obtain ⟨mR, hmR⟩ := Filter.eventually_atTop.1 hRev
  let m := max mQ (max mR (max N 3)) + 1
  have hmdef : m = max mQ (max mR (max N 3)) + 1 := rfl
  have hmQle : mQ ≤ m := by
    rw [hmdef]
    exact le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
  have hmRle : mR ≤ m := by
    rw [hmdef]
    exact le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_succ _)
  have hmN : N ≤ m := by
    rw [hmdef]
    exact le_trans (le_trans (le_trans (Nat.le_max_left N 3) (Nat.le_max_right mR _))
      (Nat.le_max_right mQ _)) (Nat.le_succ _)
  have hm3 : 3 ≤ m := by
    rw [hmdef]
    exact le_trans (le_trans (le_trans (Nat.le_max_right N 3) (Nat.le_max_right mR _))
      (Nat.le_max_right mQ _)) (Nat.le_succ _)
  have hm4le : m ≤ m ^ 4 := le_self_pow₀ (by omega) (by norm_num)
  have hnN : N ≤ m ^ 4 := le_trans hmN hm4le
  obtain ⟨hPpos, hMprop⟩ := hprop (m ^ 4) hnN
  have h27 : (3 : ℕ) ^ 7 ≤ m ^ 7 := pow_le_pow_left₀ (by norm_num) hm3 7
  have hMlower : 3 * (3 + 1) / 2 ≤ m ^ 7 := by
    have h6 : 6 ≤ m ^ 7 := le_trans (by norm_num : 6 ≤ 3 ^ 7) h27
    exact h6
  have hncast : ((m ^ 4 : ℕ) : ℝ) = (m : ℝ) ^ 4 := by norm_cast
  have hMcast : ((m ^ 7 : ℕ) : ℝ) = (m : ℝ) ^ 7 := by norm_cast
  have hrpow : ((m : ℝ) ^ 4) ^ (7 / 4 : ℝ) = (m : ℝ) ^ 7 := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg m) 4 (7 / 4 : ℝ)]
    norm_num
  have hMrpow : ((m ^ 7 : ℕ) : ℝ) ≤ Real.rpow ((m ^ 4 : ℕ) : ℝ) (7 / 4 : ℝ) := by
    rw [hMcast, hncast]
    exact le_of_eq hrpow.symm
  have hQ := hmQ m hmQle
  have hR := hmR m hmRle
  have hbound := one_sub_cliqueProb_exp_le hm3
  have hhalf := half_exp_bound hR
  have htM : 1 / 2 ≤ Src.S_mo_11118.cliqueProbability 3 (m ^ 4) (m ^ 7) := by
    have := hbound.trans hhalf
    linarith
  have hkey := two_mul_one_sub_cliqueProb_mul_eval_lt_one hm3 hQ hPpos
  have hdisj := hMprop (m ^ 7) hMlower hMrpow
  exact key_contradiction hPpos htM (cliqueProbability_le_one 3 (m ^ 4) (m ^ 7 + 1))
    (cliqueProbability_le_one 3 (m ^ 4) (m ^ 7)) rfl hkey hdisj

end Task

namespace Src.S_mo_11118.Bridge

lemma graphsWithEdges_eq (n M : ℕ) :
    OMA.S_mo_11118.graphsWithEdges n M = Finset.powersetCard M (Task.edgeSetTop n) := by
  unfold OMA.S_mo_11118.graphsWithEdges Task.edgeSetTop
  congr 1
  ext e
  induction e using Sym2.ind with
  | h a b => simp

lemma hasClique_iff {n : ℕ} (k : ℕ) (E : Finset (Sym2 (Fin n))) :
    OMA.S_mo_11118.HasClique k E ↔
      ∃ s : Finset (Fin n), (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsNClique k s := by
  unfold OMA.S_mo_11118.HasClique
  constructor
  · rintro ⟨S, hcard, hS⟩
    refine ⟨S, (SimpleGraph.isNClique_iff _).2 ⟨?_, hcard⟩⟩
    intro u hu v hv huv
    exact (SimpleGraph.fromEdgeSet_adj _).2 ⟨hS u hu v hv huv, huv⟩
  · rintro ⟨S, hS⟩
    obtain ⟨hcl, hcard⟩ := (SimpleGraph.isNClique_iff _).1 hS
    refine ⟨S, hcard, fun u hu v hv huv => ?_⟩
    exact ((SimpleGraph.fromEdgeSet_adj _).1 (hcl hu hv huv)).1

lemma cliqueProb_eq (n k M : ℕ) :
    OMA.S_mo_11118.cliqueProb n k M = Src.S_mo_11118.cliqueProbability k n M := by
  classical
  rw [Task.cliqueProbability_eq_finset]
  unfold OMA.S_mo_11118.cliqueProb
  rw [graphsWithEdges_eq]
  simp only [hasClique_iff]

end Src.S_mo_11118.Bridge

open Src.S_mo_11118.Bridge in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_11118.main) := by
  intro hmain
  apply Task.claim_fails
  intro k c hk hc1 hc2
  obtain ⟨d, n₀, h⟩ := hmain k hk c hc1 hc2
  refine ⟨Polynomial.X ^ d, max n₀ (max k 1), le_trans (le_max_left k 1) (le_max_right _ _), ?_⟩
  intro n hn
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right k 1) (le_max_right _ _)) hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  refine ⟨pow_pos hnR d, fun M hM1 hM2 => Or.inl ?_⟩
  have hM := h n M hn0 hM1 hM2
  rw [cliqueProb_eq, cliqueProb_eq] at hM
  exact hM
