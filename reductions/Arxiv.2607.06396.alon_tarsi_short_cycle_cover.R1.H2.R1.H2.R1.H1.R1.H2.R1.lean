import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R1

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @sovrana

/-!
# Alon-Tarsi, subcubic graphs with degree-two vertices: parity-join three-colour covers

Proved case (`parity_join_cover`, Theorem G4 of our notes in parity form; it holds in every graph):
let `S`, `T` be even edge sets (the two coordinates of a `ℤ₂ × ℤ₂`-flow with support `S ∪ T`), with
colour classes `Q₁ = S \ T`, `Q₂ = T \ S`, `Q₃ = S ∩ T`; these have the same parity at every vertex.
If `J` is a set of edges with the parity of `Q₁` at every vertex, the three sets `J ∆ Qₐ` are even,
cover `S ∪ T ∪ J`, and have total size `|S ∪ T| + |J ∩ (S ∪ T)| + 3 |J \ (S ∪ T)|`. With cycles `D`
through the remaining edges this is a cycle cover (Veblen), of length at most `7/5 |E|` whenever
`5 (|S ∪ T| + |J ∩ (S ∪ T)| + 3 |J \ (S ∪ T)| + len D) ≤ 7 |E|`.

Special case (Steffen's perfect-matching 4-covers): in a subdivision of a cubic graph with a
colourable gate (an induced even cycle `C` with halves `H`, `K` such that `G - K` has a nowhere-zero
`ℤ₂ × ℤ₂`-flow), take `S ∪ T = E \ K`, `J = N \ H` for a perfect matching `N ⊇ H` and `D = {C}`; the
bound reads `|E| + |N| ≤ 7/5 |E|`, i.e. `N` lifts to at most `2/5` of the edges. Unlike the Petersen
pullback of the parent step, this needs no Petersen colouring of the suppressed cubic graph.

What is left (no such cover) is split by whether two degree-two vertices are adjacent:
* `H1`: some edge joins two vertices of degree two (a thread of length at least three);
* `H2`: no two vertices of degree two are adjacent.
-/

open Finset SimpleGraph

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R1_H2_R1

lemma card_symm_diff {α : Type} [DecidableEq α] (A B : Finset α) :
    #((A \ B) ∪ (B \ A)) + 2 * #(A ∩ B) = #A + #B := by
  rw [card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h2
  omega

lemma filt_split {V : Type} [DecidableEq V] (S T : Finset (Sym2 V)) (v : V) :
    ((S \ T).filter (v ∈ ·)).card + ((S ∩ T).filter (v ∈ ·)).card = (S.filter (v ∈ ·)).card := by
  have h1 : (S \ T).filter (v ∈ ·) = S.filter (v ∈ ·) \ T.filter (v ∈ ·) := by
    ext e; simp only [mem_filter, mem_sdiff]; tauto
  have h2 : (S ∩ T).filter (v ∈ ·) = S.filter (v ∈ ·) ∩ T.filter (v ∈ ·) := by
    ext e; simp only [mem_filter, mem_inter]; tauto
  rw [h1, h2]; exact card_sdiff_add_card_inter _ _

lemma even_symm_diff {V : Type} [DecidableEq V] (A B : Finset (Sym2 V)) (v : V)
    (h : Even ((A.filter (v ∈ ·)).card + (B.filter (v ∈ ·)).card)) :
    Even (((A \ B) ∪ (B \ A)).filter (v ∈ ·)).card := by
  have e : ((A \ B) ∪ (B \ A)).filter (v ∈ ·) =
      (A.filter (v ∈ ·) \ B.filter (v ∈ ·)) ∪ (B.filter (v ∈ ·) \ A.filter (v ∈ ·)) := by
    ext x; simp only [mem_filter, mem_union, mem_sdiff]; tauto
  rw [e]
  have := card_symm_diff (A.filter (v ∈ ·)) (B.filter (v ∈ ·))
  rw [Nat.even_iff] at h ⊢
  omega

lemma card_three {α : Type} [DecidableEq α] (S T : Finset α) :
    #(S \ T) + #(T \ S) + #(S ∩ T) = #(S ∪ T) := by
  have h1 := card_union_add_card_inter S T
  have h2 := card_sdiff_add_card_inter S T
  have h3 := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at h3
  omega

lemma card_three_inter {α : Type} [DecidableEq α] (J S T : Finset α) :
    #(J ∩ (S \ T)) + #(J ∩ (T \ S)) + #(J ∩ (S ∩ T)) = #(J ∩ (S ∪ T)) := by
  have e1 : J ∩ (S \ T) = (J ∩ S) \ (J ∩ T) := by ext x; simp only [mem_inter, mem_sdiff]; tauto
  have e2 : J ∩ (T \ S) = (J ∩ T) \ (J ∩ S) := by ext x; simp only [mem_inter, mem_sdiff]; tauto
  have e3 : J ∩ (S ∩ T) = (J ∩ S) ∩ (J ∩ T) := by ext x; simp only [mem_inter]; tauto
  have e4 : J ∩ (S ∪ T) = (J ∩ S) ∪ (J ∩ T) := by ext x; simp only [mem_inter, mem_union]; tauto
  rw [e1, e2, e3, e4]; exact card_three _ _

/-- Theorem G4 in parity form: two even sets `S`, `T`, a parity join `J` for the colour classes of
`(S, T)`, and cycles `D` through the edges outside `S ∪ T ∪ J` give a cycle cover of length at most
`|S ∪ T| + |J ∩ (S ∪ T)| + 3 |J \ (S ∪ T)| + len D`. -/
theorem parity_join_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T J : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) (hT : T ⊆ G.edgeFinset)
    (hJ : J ⊆ G.edgeFinset) (hSe : ∀ v, Even (S.filter (v ∈ ·)).card)
    (hTe : ∀ v, Even (T.filter (v ∈ ·)).card)
    (hJe : ∀ v, Even ((J.filter (v ∈ ·)).card + ((S \ T).filter (v ∈ ·)).card))
    (D : Multiset (Cycle G)) (hD : ∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∉ J → ∃ c ∈ D, e ∈ c.edges) :
    ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      Arxiv.«2607.06396».totalLength C ≤
        #(S ∪ T) + #(J ∩ (S ∪ T)) + 3 * #(J \ (S ∪ T)) + Arxiv.«2607.06396».totalLength D := by
  -- parities of the three colour classes
  have p3 : ∀ v, Even ((J.filter (v ∈ ·)).card + ((S ∩ T).filter (v ∈ ·)).card) := by
    intro v
    have a := hJe v; have b := hSe v; have c := filt_split S T v
    rw [Nat.even_iff] at a b ⊢; omega
  have p2 : ∀ v, Even ((J.filter (v ∈ ·)).card + ((T \ S).filter (v ∈ ·)).card) := by
    intro v
    have a := p3 v; have b := hTe v; have c := filt_split T S v
    rw [inter_comm T S] at c
    rw [Nat.even_iff] at a b ⊢; omega
  have sub : ∀ Q : Finset (Sym2 V), Q ⊆ G.edgeFinset → (J \ Q) ∪ (Q \ J) ⊆ G.edgeFinset := by
    intro Q hQ e he
    rcases mem_union.mp he with h | h
    · exact hJ (mem_sdiff.mp h).1
    · exact hQ (mem_sdiff.mp h).1
  have hQ1 : S \ T ⊆ G.edgeFinset := fun e he => hS (mem_sdiff.mp he).1
  have hQ2 : T \ S ⊆ G.edgeFinset := fun e he => hT (mem_sdiff.mp he).1
  have hQ3 : S ∩ T ⊆ G.edgeFinset := fun e he => hS (mem_inter.mp he).1
  obtain ⟨C1, c1, l1⟩ := OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R1.even_set_cover G
    ((J \ (S \ T)) ∪ ((S \ T) \ J)) (sub _ hQ1) (fun v => even_symm_diff _ _ v (hJe v))
  obtain ⟨C2, c2, l2⟩ := OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R1.even_set_cover G
    ((J \ (T \ S)) ∪ ((T \ S) \ J)) (sub _ hQ2) (fun v => even_symm_diff _ _ v (p2 v))
  obtain ⟨C3, c3, l3⟩ := OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R1.even_set_cover G
    ((J \ (S ∩ T)) ∪ ((S ∩ T) \ J)) (sub _ hQ3) (fun v => even_symm_diff _ _ v (p3 v))
  refine ⟨C1 + C2 + C3 + D, ?_, ?_⟩
  · intro e he
    have m1 : ∀ c ∈ C1, c ∈ C1 + C2 + C3 + D := fun c hc => by simp [hc]
    have m2 : ∀ c ∈ C2, c ∈ C1 + C2 + C3 + D := fun c hc => by simp [hc]
    have m3 : ∀ c ∈ C3, c ∈ C1 + C2 + C3 + D := fun c hc => by simp [hc]
    have m4 : ∀ c ∈ D, c ∈ C1 + C2 + C3 + D := fun c hc => by simp [hc]
    by_cases hj : e ∈ J
    · by_cases h1 : e ∈ S \ T
      · have : e ∈ (J \ (T \ S)) ∪ ((T \ S) \ J) := by
          rw [mem_sdiff] at h1
          simp only [mem_union, mem_sdiff]; tauto
        obtain ⟨c, hc, hce⟩ := c2 e this; exact ⟨c, m2 c hc, hce⟩
      · have : e ∈ (J \ (S \ T)) ∪ ((S \ T) \ J) := by
          simp only [mem_sdiff] at h1
          simp only [mem_union, mem_sdiff]; tauto
        obtain ⟨c, hc, hce⟩ := c1 e this; exact ⟨c, m1 c hc, hce⟩
    · by_cases hst : e ∈ S ∪ T
      · rcases mem_union.mp hst with hs | ht
        · by_cases htt : e ∈ T
          · have : e ∈ (J \ (S ∩ T)) ∪ ((S ∩ T) \ J) := by
              simp only [mem_union, mem_sdiff, mem_inter]; tauto
            obtain ⟨c, hc, hce⟩ := c3 e this; exact ⟨c, m3 c hc, hce⟩
          · have : e ∈ (J \ (S \ T)) ∪ ((S \ T) \ J) := by
              simp only [mem_union, mem_sdiff]; tauto
            obtain ⟨c, hc, hce⟩ := c1 e this; exact ⟨c, m1 c hc, hce⟩
        · by_cases hss : e ∈ S
          · have : e ∈ (J \ (S ∩ T)) ∪ ((S ∩ T) \ J) := by
              simp only [mem_union, mem_sdiff, mem_inter]; tauto
            obtain ⟨c, hc, hce⟩ := c3 e this; exact ⟨c, m3 c hc, hce⟩
          · have : e ∈ (J \ (T \ S)) ∪ ((T \ S) \ J) := by
              simp only [mem_union, mem_sdiff]; tauto
            obtain ⟨c, hc, hce⟩ := c2 e this; exact ⟨c, m2 c hc, hce⟩
      · obtain ⟨c, hc, hce⟩ := hD e he hst hj; exact ⟨c, m4 c hc, hce⟩
  · simp only [Arxiv.«2607.06396».totalLength_add]
    have k1 := card_symm_diff J (S \ T)
    have k2 := card_symm_diff J (T \ S)
    have k3 := card_symm_diff J (S ∩ T)
    have k4 := card_three S T
    have k5 := card_three_inter J S T
    have k6 := card_sdiff_add_card_inter J (S ∪ T)
    omega

/-- What is left when two vertices of degree two are adjacent. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∃ v, Odd (G.degree v)) → (∀ v, G.degree v ≤ 3) → (∃ v w, v ≠ w ∧ G.degree v = 2 ∧ G.degree w = 2) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset) →
    (¬ ∃ (S T : Finset (Sym2 V)) (c : Cycle G), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∈ c.edges) ∧
      15 * c.length ≤ #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))) →
    (¬ ∃ φ : Sym2 V → Fin 15, ∀ K : Finset (Fin 15), (∀ w, Even (K ∩
      (![{0, 4, 5}, {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9}, {5, 10, 13}, {6, 11, 14}, {7, 10, 12}, {8, 11, 13}, {9, 12, 14}] : Fin 10 → Finset (Fin 15)) w).card) →
      ∀ v, Even ((G.edgeFinset.filter (fun e => φ e ∈ K)).filter (v ∈ ·)).card) →
(¬ ∃ (S T J : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      J ⊆ G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ v, Even ((J.filter (v ∈ ·)).card + ((S \ T).filter (v ∈ ·)).card)) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∉ J → ∃ c ∈ D, e ∈ c.edges) ∧
      5 * (#(S ∪ T) + #(J ∩ (S ∪ T)) + 3 * #(J \ (S ∪ T)) + Arxiv.«2607.06396».totalLength D) ≤
        7 * #G.edgeFinset) →
    (∃ v w, G.Adj v w ∧ G.degree v = 2 ∧ G.degree w = 2) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- What is left when no two vertices of degree two are adjacent. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∃ v, Odd (G.degree v)) → (∀ v, G.degree v ≤ 3) → (∃ v w, v ≠ w ∧ G.degree v = 2 ∧ G.degree w = 2) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset) →
    (¬ ∃ (S T : Finset (Sym2 V)) (c : Cycle G), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∈ c.edges) ∧
      15 * c.length ≤ #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))) →
    (¬ ∃ φ : Sym2 V → Fin 15, ∀ K : Finset (Fin 15), (∀ w, Even (K ∩
      (![{0, 4, 5}, {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9}, {5, 10, 13}, {6, 11, 14}, {7, 10, 12}, {8, 11, 13}, {9, 12, 14}] : Fin 10 → Finset (Fin 15)) w).card) →
      ∀ v, Even ((G.edgeFinset.filter (fun e => φ e ∈ K)).filter (v ∈ ·)).card) →
(¬ ∃ (S T J : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      J ⊆ G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ v, Even ((J.filter (v ∈ ·)).card + ((S \ T).filter (v ∈ ·)).card)) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∉ J → ∃ c ∈ D, e ∈ c.edges) ∧
      5 * (#(S ∪ T) + #(J ∩ (S ∪ T)) + 3 * #(J \ (S ∪ T)) + Arxiv.«2607.06396».totalLength D) ≤
        7 * #G.edgeFinset) →
    (∀ v w, G.Adj v w → G.degree v = 2 → G.degree w ≠ 2) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 V _ _ G _ hb hodd hsub h2v h2e hnear hcyc hpet
  by_cases hj : ∃ (S T J : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      J ⊆ G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ v, Even ((J.filter (v ∈ ·)).card + ((S \ T).filter (v ∈ ·)).card)) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∉ J → ∃ c ∈ D, e ∈ c.edges) ∧
      5 * (#(S ∪ T) + #(J ∩ (S ∪ T)) + 3 * #(J \ (S ∪ T)) + Arxiv.«2607.06396».totalLength D) ≤
        7 * #G.edgeFinset
  · obtain ⟨S, T, J, D, hS, hT, hJ, hSe, hTe, hJe, hD, hl⟩ := hj
    obtain ⟨C, hC, hlC⟩ := parity_join_cover G S T J hS hT hJ hSe hTe hJe D hD
    exact ⟨C, hC, (Arxiv.«2607.06396».totalLength_le_seven_fifths_iff G C).mpr (by omega)⟩
  by_cases ha : ∃ v w, G.Adj v w ∧ G.degree v = 2 ∧ G.degree w = 2
  · exact h1 V G hb hodd hsub h2v h2e hnear hcyc hpet hj ha
  · exact h2 V G hb hodd hsub h2v h2e hnear hcyc hpet hj
      (fun v w hvw hv hw' => ha ⟨v, w, hvw, hv, hw'⟩)

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R1_H2_R1
