import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3
import Mathlib

-- Step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H2: hypothesis H2 of reduction
-- Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3

/-! Index the pairs of colours by the two-element subsets `P` of `Fin q`. For each `P` let `V P`
be the vertices coloured in `P` and `B P` the listed bare edges with both colours in `P`. Removing
the first endpoint of every edge of `B P` from `V P` leaves a set containing no maximal clique on
at least two vertices, so its complement is a clique transversal and `|V P| ≤ (n - τ) + |B P|`.
Each vertex lies in at least `q - 1` of the `V P`, and the `B P` are pairwise disjoint. -/

open Finset SimpleGraph

namespace OMA.Erdos151PairCount

lemma key (n : ℕ) (G : SimpleGraph (Fin n)) (E : Finset (Fin n × Fin n))
    (hE : ∀ u v : Fin n, u < v → G.Adj u v → (¬ ∃ z, G.Adj u z ∧ G.Adj v z) → (u, v) ∈ E)
    (q : ℕ) (c : G.Coloring (Fin q)) :
    (q - 1) * n ≤ q.choose 2 * (n - G.cliqueTransversalNumber) + E.card := by
  classical
  let I : Finset (Finset (Fin q)) := powersetCard 2 (univ : Finset (Fin q))
  let V : Finset (Fin q) → Finset (Fin n) := fun P => univ.filter (fun v => c v ∈ P)
  let B : Finset (Fin q) → Finset (Fin n × Fin n) := fun P =>
    E.filter (fun e => c e.1 ∈ P ∧ c e.2 ∈ P ∧ G.Adj e.1 e.2)
  have hIcard : I.card = q.choose 2 := by
    simp [I, card_powersetCard]
  -- each colour lies in at least q - 1 pairs
  have hcount : ∀ a : Fin q, q - 1 ≤ (I.filter (fun P => a ∈ P)).card := by
    intro a
    have hsub : ((univ.erase a).image (fun x => ({a, x} : Finset (Fin q))))
        ⊆ I.filter (fun P => a ∈ P) := by
      intro P hP
      simp only [mem_image, mem_erase, mem_univ, and_true] at hP
      obtain ⟨x, hx, rfl⟩ := hP
      simp [I, mem_powersetCard, card_pair (Ne.symm hx)]
    have hinj : Set.InjOn (fun x => ({a, x} : Finset (Fin q)))
        ((univ.erase a : Finset (Fin q)) : Set (Fin q)) := by
      intro x hx y hy h
      have hxa : x ≠ a := by simpa using hx
      have hmem : x ∈ ({a, y} : Finset (Fin q)) := by
        have h' : ({a, x} : Finset (Fin q)) = {a, y} := h
        rw [← h']; simp
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h1
      · exact absurd h1 hxa
      · exact h1
    calc q - 1 = (univ.erase a : Finset (Fin q)).card := by simp
      _ = ((univ.erase a).image (fun x => ({a, x} : Finset (Fin q)))).card :=
          (card_image_of_injOn hinj).symm
      _ ≤ _ := card_le_card hsub
  have h1 : (q - 1) * n ≤ ∑ P ∈ I, (V P).card := by
    have e1 : ∑ P ∈ I, (V P).card
        = ∑ v : Fin n, (I.filter (fun P => c v ∈ P)).card := by
      simp only [V, card_filter]
      exact sum_comm
    rw [e1]
    calc (q - 1) * n = ∑ _v : Fin n, (q - 1) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun v _ => hcount (c v))
  have h2 : ∀ P ∈ I, (V P).card ≤ (n - G.cliqueTransversalNumber) + (B P).card := by
    intro P hP
    have hT : G.IsCliqueTransversal (univ \ (V P \ (B P).image Prod.fst)) := by
      intro Q hQ
      by_contra hno
      push_neg at hno
      have hQS : ∀ v ∈ Q, c v ∈ P ∧ v ∉ (B P).image Prod.fst := by
        intro v hv
        simpa [V] using hno v hv
      obtain ⟨hmax, hcard⟩ := hQ
      have hclq : G.IsClique (Q : Set (Fin n)) := hmax.prop
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 hcard
      wlog hlt : u < v generalizing u v
      · exact this v hv u hu huv.symm (lt_of_le_of_ne (not_lt.1 hlt) huv.symm)
      have hadj : G.Adj u v := hclq (mem_coe.2 hu) (mem_coe.2 hv) huv
      have hcu : c u ∈ P := (hQS u hu).1
      have hcv : c v ∈ P := (hQS v hv).1
      have hne : c u ≠ c v := c.valid hadj
      have hPeq : ({c u, c v} : Finset (Fin q)) = P := by
        apply eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [(mem_powersetCard.1 hP).2, card_pair hne]
      have hall : ∀ w ∈ Q, w = u ∨ w = v := by
        intro w hw
        by_contra h
        push_neg at h
        have hcw : c w ∈ P := (hQS w hw).1
        rw [← hPeq] at hcw
        simp only [mem_insert, mem_singleton] at hcw
        rcases hcw with h1 | h1
        · exact c.valid (hclq (mem_coe.2 hw) (mem_coe.2 hu) h.1) h1
        · exact c.valid (hclq (mem_coe.2 hw) (mem_coe.2 hv) h.2) h1
      have hbare : ¬ ∃ z, G.Adj u z ∧ G.Adj v z := by
        rintro ⟨z, hz1, hz2⟩
        have hins : G.IsClique ((insert z Q : Finset (Fin n)) : Set (Fin n)) := by
          rw [coe_insert, isClique_insert]
          refine ⟨hclq, ?_⟩
          intro w hw _
          rcases hall w (mem_coe.1 hw) with rfl | rfl
          · exact hz1.symm
          · exact hz2.symm
        have hsub : insert z Q ⊆ Q := hmax.le_of_ge hins (subset_insert z Q)
        have hzQ : z ∈ Q := hsub (mem_insert_self z Q)
        rcases hall z hzQ with h | h
        · exact G.ne_of_adj hz1 h.symm
        · exact G.ne_of_adj hz2 h.symm
      have huR : u ∈ (B P).image Prod.fst := by
        refine mem_image.2 ⟨(u, v), ?_, rfl⟩
        simp only [B, mem_filter]
        exact ⟨hE u v hlt hadj hbare, hcu, hcv, hadj⟩
      exact (hQS u hu).2 huR
    have hτ : G.cliqueTransversalNumber ≤ (univ \ (V P \ (B P).image Prod.fst)).card :=
      Nat.sInf_le ⟨_, hT, rfl⟩
    rw [← compl_eq_univ_sdiff, card_compl, Fintype.card_fin] at hτ
    have hSn : (V P \ (B P).image Prod.fst).card ≤ n := by
      simpa using card_le_univ (V P \ (B P).image Prod.fst)
    have hV : (V P).card ≤ (V P \ (B P).image Prod.fst).card + ((B P).image Prod.fst).card :=
      card_le_card_sdiff_add_card
    have hR : ((B P).image Prod.fst).card ≤ (B P).card := card_image_le
    omega
  have h3 : ∑ P ∈ I, (B P).card ≤ E.card := by
    have hpt : ∀ Q ∈ I, ∀ e ∈ B Q, ({c e.1, c e.2} : Finset (Fin q)) = Q := by
      intro Q hQ e he
      simp only [B, mem_filter] at he
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact he.2.1
        · exact he.2.2.1
      · rw [(mem_powersetCard.1 hQ).2, card_pair (c.valid he.2.2.2)]
    have hdis : ∀ P ∈ I, ∀ P' ∈ I, P ≠ P' → Disjoint (B P) (B P') := by
      intro P hP P' hP' hne
      rw [Finset.disjoint_left]
      intro e he he'
      exact hne ((hpt P hP e he).symm.trans (hpt P' hP' e he'))
    rw [← card_biUnion hdis]
    apply card_le_card
    intro e he
    obtain ⟨P, _, heP⟩ := mem_biUnion.1 he
    exact (mem_filter.1 heP).1
  calc (q - 1) * n ≤ ∑ P ∈ I, (V P).card := h1
    _ ≤ ∑ P ∈ I, ((n - G.cliqueTransversalNumber) + (B P).card) := sum_le_sum h2
    _ = q.choose 2 * (n - G.cliqueTransversalNumber) + ∑ P ∈ I, (B P).card := by
        rw [sum_add_distrib, sum_const, hIcard, smul_eq_mul]
    _ ≤ _ := Nat.add_le_add_left h3 _

end OMA.Erdos151PairCount

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3.H2 := by
  intro n G b q _ hcol
  obtain ⟨c⟩ := hcol
  apply OMA.Erdos151PairCount.key n G _ _ q c
  intro u v hlt hadj hbare
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨hlt, hadj, hbare⟩
