import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic

namespace OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

private theorem lengths_finite {V : Type} [Fintype V] (G : SimpleGraph V) :
    G.cycleLengths.Finite := by
  classical
  refine (Set.finite_le_nat G.edgeFinset.card).subset ?_
  rintro m ⟨_, w, hw, rfl⟩
  exact hw.isTrail.length_le_card_edgeFinset

private theorem induced_sum_le {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    (∑ᶠ j ∈ (G.induce S).cycleLengths, (1 : ℝ) / j) ≤
      ∑ᶠ j ∈ G.cycleLengths, (1 : ℝ) / j := by
  classical
  have inc : (G.induce S).cycleLengths ⊆ G.cycleLengths := by
    rintro m ⟨x, w, hw, rfl⟩
    let e := SimpleGraph.Embedding.induce (G := G) S
    exact ⟨e x, w.map e.toHom, hw.map e.injective, w.length_map _⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ (lengths_finite (G.induce S)),
      finsum_mem_eq_finite_toFinset_sum _ (lengths_finite G)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact (lengths_finite G).mem_toFinset.mpr (inc ((lengths_finite (G.induce S)).mem_toFinset.mp hj))
  · intros
    positivity

private theorem short_lengths {V : Type} [Fintype V] (G : SimpleGraph V) (a : ℕ)
    (f : ℕ → ℕ) (hinj : Set.InjOn f (↑(Finset.Icc 2 a) : Set ℕ))
    (hlen : ∀ j ∈ Finset.Icc 2 a, f j ∈ G.cycleLengths ∧ f j ≤ 2*j) :
    (∑ j ∈ Finset.Icc 2 a, (1 : ℝ)/(2*(j : ℝ))) ≤
      ∑ᶠ c ∈ G.cycleLengths, (1 : ℝ)/c := by
  classical
  let T := Finset.Icc 2 a
  have hfin := lengths_finite G
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc
    _ ≤ ∑ j ∈ T, (1 : ℝ)/(f j : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hm, hb⟩ := hlen j hj
      have hp : 0 < f j := by
        obtain ⟨_, w, hw, he⟩ := hm
        have := hw.three_le_length
        omega
      exact one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast hb)
    _ = ∑ c ∈ T.image f, (1 : ℝ)/(c : ℝ) := by
      rw [Finset.sum_image]
      exact hinj
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro c hc
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
        exact hfin.mem_toFinset.mpr (hlen j hj).1
      · intros
        positivity

private theorem reduce_induced (a : ℕ) (ha : 2 ≤ a) (B : ℝ)
    (terminal : ∀ (m : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = m → 2*a ≤ m → a*(m-a) ≤ G.edgeSet.ncard →
      ((m-2*a)^2+5 < 2*m ∨ ((∀ x, a < (G.neighborSet x).ncard) ∧
        ∀ S : Set V, 2*a ≤ S.ncard → S.ncard < m →
          (G.induce S).edgeSet.ncard < a*(S.ncard-a))) →
      B ≤ ∑ᶠ c ∈ G.cycleLengths, (1 : ℝ)/c) :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → 2*a ≤ n → a*(n-a) ≤ G.edgeSet.ncard →
      B ≤ ∑ᶠ c ∈ G.cycleLengths, (1 : ℝ)/c := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V hV G hsize hbig he
    by_cases band : (n-2*a)^2+5 < 2*n
    · exact terminal n V G hsize hbig he (Or.inl band)
    by_cases high : ∀ x, a < (G.neighborSet x).ncard
    · by_cases small : ∀ S : Set V, 2*a ≤ S.ncard → S.ncard < n →
          (G.induce S).edgeSet.ncard < a*(S.ncard-a)
      · exact terminal n V G hsize hbig he (Or.inr ⟨high, small⟩)
      · push_neg at small
        obtain ⟨S, horder, hlt, hEdges⟩ := small
        exact (ih S.ncard hlt S (G.induce S) (Set.fintypeCard_eq_ncard S)
          horder hEdges).trans (induced_sum_le G S)
    push_neg at high
    obtain ⟨x, hx⟩ := high
    have hgt : 2*a < n := by
      by_contra! hn
      have eqn : n = 2*a := by omega
      rw [eqn, Nat.sub_self] at band
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at band
      omega
    let S : Set V := {x}ᶜ
    have hsize' : Fintype.card S = n-1 := by
      rw [Fintype.card_compl_set, hsize, Set.fintypeCard_eq_ncard, Set.ncard_singleton]
    have hd : G.degree x ≤ a := by
      simpa only [← Set.fintypeCard_eq_ncard, G.card_neighborSet_eq_degree] using hx
    have ec {U : Type} [Fintype U] (J : SimpleGraph U) [DecidableRel J.Adj] :
        J.edgeFinset.card = J.edgeSet.ncard :=
      J.edgeFinset_card.trans (Set.fintypeCard_eq_ncard _)
    have he' : (G.induce S).edgeSet.ncard = G.edgeSet.ncard - G.degree x := by
      rw [← ec (G.induce S), ← ec G, SimpleGraph.card_edgeFinset_induce_compl_singleton,
        SimpleGraph.card_edgeFinset_deleteIncidenceSet]
    have hprod : a*(n-a) = a*(n-1-a)+a := by
      rw [show n-a = (n-1-a)+1 by omega, Nat.mul_add, Nat.mul_one]
    rw [hprod] at he
    exact (ih (n-1) (by omega) S (G.induce S) hsize' (by omega)
      (by rw [he']; omega)).trans (induced_sum_le G S)

/-- In the dense band the missing edges of a bipartite graph can be
avoided by cycles through matched pairs. -/
def H1 : Prop :=
  ∀ (n a : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → 2 ≤ a → 2*a ≤ n → a*(n-a) ≤ G.edgeSet.ncard →
    (n-2*a)^2+5 < 2*n → G.IsBipartite →
    ∀ j ∈ Finset.Icc 2 a, 2*j ∈ G.cycleLengths

/-- Brandt's theorem gives the interval from three to the circumference.
The Erdős–Gallai edge bound puts the circumference above a. -/
def H2 : Prop :=
  ∀ (n a : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → 2 ≤ a → 2*a ≤ n → a*(n-a) ≤ G.edgeSet.ncard →
    (n-2*a)^2+5 < 2*n → ¬G.IsBipartite →
    ∀ j ∈ Finset.Icc 2 a, j+1 ∈ G.cycleLengths

/-- It remains to treat graphs outside the dense band with minimum
degree above a. Every smaller induced graph on at least 2a vertices
falls below its edge threshold, and there is no short-cycle injection. -/
def H3 : Prop :=
  ∀ (n a : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → 2 ≤ a → 2*a ≤ n → a*(n-a) ≤ G.edgeSet.ncard →
    2*n ≤ (n-2*a)^2+5 → (∀ x, a < (G.neighborSet x).ncard) →
    (∀ S : Set V, 2*a ≤ S.ncard → S.ncard < n →
      (G.induce S).edgeSet.ncard < a*(S.ncard-a)) →
    (¬ ∃ f : ℕ → ℕ, Set.InjOn f (↑(Finset.Icc 2 a) : Set ℕ) ∧
      ∀ j ∈ Finset.Icc 2 a, f j ∈ G.cycleLengths ∧ f j ≤ 2*j) →
    (∑ j ∈ Finset.Icc 2 a, (1 : ℝ)/(2*(j : ℝ))) ≤ ∑ᶠ c ∈ G.cycleLengths, (1 : ℝ)/c

theorem main : H1 → H2 → H3 → OMA.R_Erdos65_erdos_65_parts_ii_R1.H2 := by
  intro hb hn hs n u v G _ _ _ huv he
  let a := min u v
  have hbig : 2*a ≤ n := by dsimp [a]; omega
  have hcount : a*(n-a) ≤ G.edgeSet.ncard := by
    rw [he]
    by_cases h : u ≤ v
    · simp [a, min_eq_left h, ← huv]
    · have h' : v ≤ u := by omega
      simp [a, min_eq_right h', ← huv, Nat.mul_comm]
  by_cases ha : 2 ≤ a
  · refine reduce_induced a ha _ ?_ n (Fin n) G (Fintype.card_fin n) hbig hcount
    intro m W hW J hm hlarge hE casesLeft
    by_cases near : (m-2*a)^2+5 < 2*m
    · by_cases bip : J.IsBipartite
      · apply short_lengths J a (fun j => 2*j)
        · intro i _ j _ eqij
          dsimp at eqij
          omega
        · exact fun j hj => ⟨hb m a W J hm ha hlarge hE near bip j hj, le_rfl⟩
      · apply short_lengths J a (fun j => j+1)
        · exact fun i _ j _ h => Nat.add_right_cancel h
        · intro j hj
          have := (Finset.mem_Icc.mp hj).1
          exact ⟨hn m a W J hm ha hlarge hE near bip j hj, by omega⟩
    · by_cases cert : ∃ f : ℕ → ℕ, Set.InjOn f (↑(Finset.Icc 2 a) : Set ℕ) ∧
          ∀ j ∈ Finset.Icc 2 a, f j ∈ J.cycleLengths ∧ f j ≤ 2*j
      · obtain ⟨f, hi, hf⟩ := cert
        exact short_lengths J a f hi hf
      · exact hs m a W J hm ha hlarge hE (Nat.le_of_not_gt near) (casesLeft.resolve_left near).1
          (casesLeft.resolve_left near).2 cert
  · apply short_lengths G a id (Function.injective_id.injOn)
    intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
    omega

end OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1
