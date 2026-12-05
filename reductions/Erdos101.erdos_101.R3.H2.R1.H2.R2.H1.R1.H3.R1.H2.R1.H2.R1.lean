import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private lemma point_on {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : (U.filter (fun p => p ∈ L)).card = 1) : ∃ p ∈ U, p ∈ L := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (U.filter (fun p => p ∈ L)).card by omega)
  exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩

private lemma same_point {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : (U.filter (fun p => p ∈ L)).card = 1) {p q : ℝ²}
    (hp : p ∈ U) (hq : q ∈ U) (hpL : p ∈ L) (hqL : q ∈ L) : p = q := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hp' : p ∈ U.filter (fun y => y ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
  have hq' : q ∈ U.filter (fun y => y ∈ L) := Finset.mem_filter.mpr ⟨hq, hqL⟩
  rw [hx] at hp' hq'
  exact (Finset.mem_singleton.mp hp').trans (Finset.mem_singleton.mp hq').symm

private lemma incidence_card {A : Finset (AffineSubspace ℝ ℝ²)} {S U : Finset ℝ²}
    (hSU : S ⊆ U) (hU : ∀ L ∈ A, (U.filter (fun p => p ∈ L)).card = 1) :
    (A.filter (fun L => ∃ p ∈ S, p ∈ L)).card =
      ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card := by
  have he : A.filter (fun L => ∃ p ∈ S, p ∈ L) =
      S.biUnion (fun p => A.filter (fun L => p ∈ L)) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hLA, p, hp, hpL⟩
      exact ⟨p, hp, hLA, hpL⟩
    · rintro ⟨p, hp, hLA, hpL⟩
      exact ⟨hLA, p, hp, hpL⟩
  have hd : (S : Set ℝ²).PairwiseDisjoint (fun p => A.filter (fun L => p ∈ L)) := by
    intro p hp q hq hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro L hpL hqL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hpL
    exact hpq (same_point (hU L hLA) (hSU hp) (hSU hq) hpL (Finset.mem_filter.mp hqL).2)
  rw [he, Finset.card_biUnion hd]

private lemma capture_marked {V U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {d : ℕ} {c μ : ℝ} (P : ℝ² → Prop) (hμ : 0 < μ) (hUV : U ⊆ V)
    (hU : ∀ L ∈ A, (U.filter (fun p => p ∈ L)).card = 1)
    (hA : 4 * (μ * (V.card : ℝ) ^ 2) ≤ (A.card : ℝ))
    (extract : ∀ (S : Finset ℝ²), S ⊆ U →
      ∀ (E : Finset (AffineSubspace ℝ ℝ²)), E ⊆ A →
        (∀ L ∈ E, (S.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ S, μ * (V.card : ℝ) ≤ (E.filter (fun L => p ∈ L)).card) →
        μ * (V.card : ℝ) ^ 2 ≤ (E.card : ℝ) →
        ((∀ p ∈ S, P p) ∨ (∀ p ∈ S, ¬ P p)) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * (V.card : ℝ) ≤ (S.filter (fun p => eval (fun i => p i) F = 0)).card) :
    ∃ (F : MvPolynomial (Fin 2) ℝ) (R : Finset (AffineSubspace ℝ ℝ²)),
      F ≠ 0 ∧ F.totalDegree ≤ d ∧ R ⊆ A ∧
      (∀ L ∈ R, ∀ p ∈ U, p ∈ L → eval (fun i => p i) F = 0) ∧
      c * μ * (V.card : ℝ) ^ 2 ≤ (R.card : ℝ) := by
  let high (p : ℝ²) : Prop := μ * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card
  let through (S : Finset ℝ²) := A.filter (fun L => ∃ p ∈ S, p ∈ L)
  let X := U.filter (fun p => ¬ high p)
  let Y := U.filter (fun p => high p ∧ P p)
  let Z := U.filter (fun p => high p ∧ ¬ P p)
  have hX : X ⊆ U := fun _ hp => (Finset.mem_filter.mp hp).1
  have hY : Y ⊆ U := fun _ hp => (Finset.mem_filter.mp hp).1
  have hZ : Z ⊆ U := fun _ hp => (Finset.mem_filter.mp hp).1
  have hcover : A ⊆ (through X ∪ through Y) ∪ through Z := by
    intro L hLA
    obtain ⟨p, hpU, hpL⟩ := point_on (hU L hLA)
    have hit (W : Finset ℝ²) (hpW : p ∈ W) : L ∈ through W :=
      Finset.mem_filter.mpr ⟨hLA, p, hpW, hpL⟩
    simp only [Finset.mem_union]
    by_cases hh : high p
    · by_cases ht : P p
      · exact Or.inl (Or.inr (hit Y (Finset.mem_filter.mpr ⟨hpU, hh, ht⟩)))
      · exact Or.inr (hit Z (Finset.mem_filter.mpr ⟨hpU, hh, ht⟩))
    · exact Or.inl (Or.inl (hit X (Finset.mem_filter.mpr ⟨hpU, hh⟩)))
  have hcards : A.card ≤ (through X).card + (through Y).card + (through Z).card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcardsR : (A.card : ℝ) ≤
      ((through X).card : ℝ) + ((through Y).card : ℝ) + ((through Z).card : ℝ) := by
    exact_mod_cast hcards
  have hsmall : ((through X).card : ℝ) ≤ μ * (V.card : ℝ) ^ 2 := by
    change ((A.filter (fun L => ∃ p ∈ X, p ∈ L)).card : ℝ) ≤ _
    rw [incidence_card hX hU]
    push_cast
    have hXV : (X.card : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card (hX.trans hUV))
    calc
      (∑ p ∈ X, ((A.filter (fun L => p ∈ L)).card : ℝ))
          ≤ ∑ _p ∈ X, μ * (V.card : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have hn : ¬ high p := (Finset.mem_filter.mp hp).2
            exact (lt_of_not_ge hn).le
      _ = (X.card : ℝ) * (μ * (V.card : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (V.card : ℝ) * (μ * (V.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hXV (by positivity)
      _ = μ * (V.card : ℝ) ^ 2 := by ring
  have hpick : ∃ S : Finset ℝ², S ⊆ U ∧ (∀ p ∈ S, high p) ∧
      μ * (V.card : ℝ) ^ 2 ≤ ((through S).card : ℝ) ∧
      ((∀ p ∈ S, P p) ∨ (∀ p ∈ S, ¬ P p)) := by
    by_cases hy : μ * (V.card : ℝ) ^ 2 ≤ ((through Y).card : ℝ)
    · exact ⟨Y, hY, fun p hp => (Finset.mem_filter.mp hp).2.1, hy,
        Or.inl (fun p hp => (Finset.mem_filter.mp hp).2.2)⟩
    · have hz : μ * (V.card : ℝ) ^ 2 ≤ ((through Z).card : ℝ) := by
        by_contra hn
        have hy' := lt_of_not_ge hy
        have hz' := lt_of_not_ge hn
        have ht : 0 ≤ μ * (V.card : ℝ) ^ 2 := by positivity
        linarith only [hA, hcardsR, hsmall, hy', hz', ht]
      exact ⟨Z, hZ, fun p hp => (Finset.mem_filter.mp hp).2.1, hz,
        Or.inr (fun p hp => (Finset.mem_filter.mp hp).2.2)⟩
  obtain ⟨S, hSU, hhigh, hE, htype⟩ := hpick
  let E := through S
  have hEA : E ⊆ A := fun _ hL => (Finset.mem_filter.mp hL).1
  have hmark : ∀ L ∈ E, (S.filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    obtain ⟨hLA, p, hpS, hpL⟩ := Finset.mem_filter.mp
      (show L ∈ A.filter (fun L => ∃ p ∈ S, p ∈ L) from hL)
    apply le_antisymm
    · rw [← hU L hLA]
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hSU hqS, hqL⟩
    · have hpos : 0 < (S.filter (fun p => p ∈ L)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpL⟩⟩
      omega
  have hdegree : ∀ p ∈ S, μ * (V.card : ℝ) ≤ (E.filter (fun L => p ∈ L)).card := by
    intro p hp
    have he : E.filter (fun L => p ∈ L) = A.filter (fun L => p ∈ L) := by
      ext L
      simp only [E, through, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, p, hp, h.2⟩, h.2⟩⟩
    rw [he]
    exact hhigh p hp
  obtain ⟨F, hF, hd, hzeros⟩ := extract S hSU E hEA hmark hdegree hE htype
  let T := S.filter (fun p => eval (fun i => p i) F = 0)
  have hTS : T ⊆ S := fun _ hp => (Finset.mem_filter.mp hp).1
  refine ⟨F, through T, hF, hd, fun _ hL => (Finset.mem_filter.mp hL).1, ?_, ?_⟩
  · intro L hL p hpU hpL
    obtain ⟨hLA, q, hqT, hqL⟩ := Finset.mem_filter.mp
      (show L ∈ A.filter (fun L => ∃ q ∈ T, q ∈ L) from hL)
    rw [same_point (hU L hLA) hpU (hSU (hTS hqT)) hpL hqL]
    exact (Finset.mem_filter.mp hqT).2
  · change c * μ * (V.card : ℝ) ^ 2 ≤
      ((A.filter (fun L => ∃ p ∈ T, p ∈ L)).card : ℝ)
    rw [incidence_card (hTS.trans hSU) hU]
    push_cast
    calc
      c * μ * (V.card : ℝ) ^ 2 = (c * (V.card : ℝ)) * (μ * (V.card : ℝ)) := by ring
      _ ≤ (T.card : ℝ) * (μ * (V.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hzeros (by positivity)
      _ = ∑ _p ∈ T, μ * (V.card : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, ((A.filter (fun L => p ∈ L)).card : ℝ) :=
        Finset.sum_le_sum (fun p hp => hhigh p (hTS hp))

private lemma four_points {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (V.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((V.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
      (L : Set ℝ²) ∩ (V : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma distinct_of_disjoint {U W : Finset ℝ²} {p q : ℝ²}
    (h : Disjoint U W) (hp : p ∈ U) (hq : q ∈ W) : p ≠ q := by
  rintro rfl
  exact Finset.disjoint_left.mp h hp hq

def H1 : Prop :=
  ∀ (K : ℕ) (η μ : ℝ), 5 ≤ K → 0 < η → 12 * η < 1 → 0 < μ →
  ∃ (d : ℕ) (c : ℝ), 0 < c ∧ ∃ N : ℕ,
  ∀ V B S : Finset ℝ², N ≤ V.card → Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    4 * V.card < B.card ^ 2 → B.card ^ 2 ≤ K * V.card →
    (η / 2) * (V.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (V : Set ℝ²)).ncard →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    S ⊆ V →
    (∀ p ∈ S, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ p ∈ line[ℝ, a, b] ∧
      (V.filter (fun q => q ∈ line[ℝ, a, b])).card = 1) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (S.filter (fun p => p ∈ L)).card = 1) →
      (∀ L ∈ A, ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L →
        p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      (∀ p ∈ S, μ * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
      μ * (V.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (V.card : ℝ) ≤ (S.filter (fun p => eval (fun i => p i) F = 0)).card

def H2 : Prop :=
  ∀ (K : ℕ) (η μ : ℝ), 5 ≤ K → 0 < η → 12 * η < 1 → 0 < μ →
  ∃ (d : ℕ) (c : ℝ), 0 < c ∧ ∃ N : ℕ,
  ∀ V B S : Finset ℝ², N ≤ V.card → Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    4 * V.card < B.card ^ 2 → B.card ^ 2 ≤ K * V.card →
    (η / 2) * (V.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (V : Set ℝ²)).ncard →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    S ⊆ V →
    (∀ p ∈ S, ∀ a ∈ B, ∀ b ∈ B, a ≠ b → p ∈ line[ℝ, a, b] →
      (V.filter (fun q => q ∈ line[ℝ, a, b])).card = 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (S.filter (fun p => p ∈ L)).card = 1) →
      (∀ L ∈ A, ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L →
        p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      (∀ p ∈ S, μ * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
      μ * (V.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (V.card : ℝ) ≤ (S.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2
  intro K η hK hη hη12
  have color (ρ : ℝ) (hρ : 0 < ρ) :
      ∃ (d : ℕ) (c : ℝ), 0 < c ∧ ∃ N : ℕ,
      ∀ V B U : Finset ℝ², N ≤ V.card → Disjoint V B →
        NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
        4 * V.card < B.card ^ 2 → B.card ^ 2 ≤ K * V.card →
        (η / 2) * (V.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (V : Set ℝ²)).ncard →
        (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
        (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
          a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
        U ⊆ V → ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
            (U.filter (fun p => p ∈ L)).card = 1) →
          (∀ L ∈ A, ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L →
            p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
          ρ * (V.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
          ∃ (F : MvPolynomial (Fin 2) ℝ) (R : Finset (AffineSubspace ℝ ℝ²)),
            F ≠ 0 ∧ F.totalDegree ≤ d ∧ R ⊆ A ∧
            (∀ L ∈ R, ∀ p ∈ U, p ∈ L → eval (fun i => p i) F = 0) ∧
            c * (V.card : ℝ) ^ 2 ≤ (R.card : ℝ) := by
    let μ : ℝ := ρ / 4
    have hμ : 0 < μ := div_pos hρ (by norm_num)
    obtain ⟨d₁, c₁, hc₁, N₁, run₁⟩ := h1 K η μ hK hη hη12 hμ
    obtain ⟨d₂, c₂, hc₂, N₂, run₂⟩ := h2 K η μ hK hη hη12 hμ
    refine ⟨max d₁ d₂, min c₁ c₂ * μ, mul_pos (lt_min hc₁ hc₂) hμ, max N₁ N₂, ?_⟩
    intro V B U hN hVB hnc hBlo hBhi hord hcap hgen hUV A hmark hslope hdense
    let P (p : ℝ²) : Prop := ∃ a ∈ B, ∃ b ∈ B,
      a ≠ b ∧ p ∈ line[ℝ, a, b] ∧ (V.filter (fun q => q ∈ line[ℝ, a, b])).card = 1
    have hA : 4 * (μ * (V.card : ℝ) ^ 2) ≤ (A.card : ℝ) := by
      have he : 4 * (μ * (V.card : ℝ) ^ 2) = ρ * (V.card : ℝ) ^ 2 := by
        dsimp [μ]
        ring
      exact he.symm ▸ hdense
    refine capture_marked (d := max d₁ d₂) (c := min c₁ c₂) P hμ hUV
      (fun L hL => (hmark L hL).2) hA ?_
    intro S hSU E hEA hS hdeg hE htype
    have htag : ∀ L ∈ E, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (S.filter (fun p => p ∈ L)).card = 1 :=
      fun L hL => ⟨(hmark L (hEA hL)).1, hS L hL⟩
    have hsl : ∀ L ∈ E, ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L →
        p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1 :=
      fun L hL => hslope L (hEA hL)
    rcases htype with hsingle | hnonsingle
    · obtain ⟨F, hF, hd, hc⟩ := run₁ V B S ((le_max_left N₁ N₂).trans hN)
        hVB hnc hBlo hBhi hord hcap hgen (hSU.trans hUV) hsingle E htag hsl hdeg hE
      exact ⟨F, hF, hd.trans (le_max_left d₁ d₂),
        (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (by positivity)).trans hc⟩
    · have hdouble : ∀ p ∈ S, ∀ a ∈ B, ∀ b ∈ B, a ≠ b → p ∈ line[ℝ, a, b] →
          (V.filter (fun q => q ∈ line[ℝ, a, b])).card = 2 := by
        intro p hp a ha b hb hab hpL
        have hpos : 0 < (V.filter (fun q => q ∈ line[ℝ, a, b])).card :=
          Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hUV (hSU hp), hpL⟩⟩
        have hne : (V.filter (fun q => q ∈ line[ℝ, a, b])).card ≠ 1 :=
          fun he => hnonsingle p hp ⟨a, ha, b, hb, hab, hpL, he⟩
        have hle := hcap a ha b hb hab
        omega
      obtain ⟨F, hF, hd, hc⟩ := run₂ V B S ((le_max_right N₁ N₂).trans hN)
        hVB hnc hBlo hBhi hord hcap hgen (hSU.trans hUV) hdouble E htag hsl hdeg hE
      exact ⟨F, hF, hd.trans (le_max_right d₁ d₂),
        (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (by positivity)).trans hc⟩
  obtain ⟨d₀, c₀, hc₀, N₀, run₀⟩ := color η hη
  obtain ⟨d₁, c₁, hc₁, N₁, run₁⟩ := color c₀ hc₀
  obtain ⟨d₂, c₂, hc₂, N₂, run₂⟩ := color c₁ hc₁
  obtain ⟨d₃, c₃, hc₃, N₃, run₃⟩ := color c₂ hc₂
  refine ⟨d₀ + d₁ + d₂ + d₃, c₃, hc₃, max (max N₀ N₁) (max N₂ N₃), ?_⟩
  intro V B hN hVB hnc hBlo hBhi hord hcap hgen U₀ U₁ U₂ U₃ hsub hdis A hmark hslope _ hdense
  obtain ⟨hv₀, hv₁, hv₂, hv₃⟩ := hsub
  have hn₀ := (le_max_left N₀ N₁).trans ((le_max_left (max N₀ N₁) (max N₂ N₃)).trans hN)
  have hn₁ := (le_max_right N₀ N₁).trans ((le_max_left (max N₀ N₁) (max N₂ N₃)).trans hN)
  have hn₂ := (le_max_left N₂ N₃).trans ((le_max_right (max N₀ N₁) (max N₂ N₃)).trans hN)
  have hn₃ := (le_max_right N₂ N₃).trans ((le_max_right (max N₀ N₁) (max N₂ N₃)).trans hN)
  obtain ⟨F₀, A₁, hF₀, hd₀, h₁₀, hz₀, ha₁⟩ :=
    run₀ V B U₀ hn₀ hVB hnc hBlo hBhi hord hcap hgen hv₀ A
      (fun L hL => ⟨(hmark L hL).1, (hmark L hL).2.1⟩) hslope hdense
  obtain ⟨F₁, A₂, hF₁, hd₁, h₂₁, hz₁, ha₂⟩ :=
    run₁ V B U₁ hn₁ hVB hnc hBlo hBhi hord hcap hgen hv₁ A₁
      (fun L hL => ⟨(hmark L (h₁₀ hL)).1, (hmark L (h₁₀ hL)).2.2.1⟩)
      (fun L hL => hslope L (h₁₀ hL)) ha₁
  have h₂₀ := h₂₁.trans h₁₀
  obtain ⟨F₂, A₃, hF₂, hd₂, h₃₂, hz₂, ha₃⟩ :=
    run₂ V B U₂ hn₂ hVB hnc hBlo hBhi hord hcap hgen hv₂ A₂
      (fun L hL => ⟨(hmark L (h₂₀ hL)).1, (hmark L (h₂₀ hL)).2.2.2.1⟩)
      (fun L hL => hslope L (h₂₀ hL)) ha₂
  have h₃₀ := h₃₂.trans h₂₀
  obtain ⟨F₃, A₄, hF₃, hd₃, h₄₃, hz₃, ha₄⟩ :=
    run₃ V B U₃ hn₃ hVB hnc hBlo hBhi hord hcap hgen hv₃ A₃
      (fun L hL => ⟨(hmark L (h₃₀ hL)).1, (hmark L (h₃₀ hL)).2.2.2.2⟩)
      (fun L hL => hslope L (h₃₀ hL)) ha₃
  refine ⟨F₀ * F₁ * F₂ * F₃, mul_ne_zero (mul_ne_zero (mul_ne_zero hF₀ hF₁) hF₂) hF₃, ?_, ?_⟩
  · have h01 := MvPolynomial.totalDegree_mul F₀ F₁
    have h012 := MvPolynomial.totalDegree_mul (F₀ * F₁) F₂
    have h0123 := MvPolynomial.totalDegree_mul (F₀ * F₁ * F₂) F₃
    omega
  · have hkeep : A₄ ⊆ A.filter (fun L => ∀ p ∈ V, p ∈ L →
        eval (fun i => p i) (F₀ * F₁ * F₂ * F₃) = 0) := by
      intro L hL₄
      have hL₃ := h₄₃ hL₄
      have hL₂ := h₃₂ hL₃
      have hL₁ := h₂₁ hL₂
      have hLA := h₁₀ hL₁
      obtain ⟨hfour, hm₀, hm₁, hm₂, hm₃⟩ := hmark L hLA
      obtain ⟨p₀, hp₀, hp₀L⟩ := point_on hm₀
      obtain ⟨p₁, hp₁, hp₁L⟩ := point_on hm₁
      obtain ⟨p₂, hp₂, hp₂L⟩ := point_on hm₂
      obtain ⟨p₃, hp₃, hp₃L⟩ := point_on hm₃
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hdis
      have e01 := distinct_of_disjoint h01 hp₀ hp₁
      have e02 := distinct_of_disjoint h02 hp₀ hp₂
      have e03 := distinct_of_disjoint h03 hp₀ hp₃
      have e12 := distinct_of_disjoint h12 hp₁ hp₂
      have e13 := distinct_of_disjoint h13 hp₁ hp₃
      have e23 := distinct_of_disjoint h23 hp₂ hp₃
      let Q : Finset ℝ² := {p₀, p₁, p₂, p₃}
      have hQsub : Q ⊆ V.filter (fun p => p ∈ L) := by
        intro p hp
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hv₀ hp₀, hp₀L⟩
        · exact Finset.mem_filter.mpr ⟨hv₁ hp₁, hp₁L⟩
        · exact Finset.mem_filter.mpr ⟨hv₂ hp₂, hp₂L⟩
        · exact Finset.mem_filter.mpr ⟨hv₃ hp₃, hp₃L⟩
      have hQcard : Q.card = 4 := by
        have h₀ : p₀ ∉ ({p₁, p₂, p₃} : Finset ℝ²) := by simp [e01, e02, e03]
        have h₁ : p₁ ∉ ({p₂, p₃} : Finset ℝ²) := by simp [e12, e13]
        have h₂ : p₂ ∉ ({p₃} : Finset ℝ²) := by simp [e23]
        unfold Q
        rw [Finset.card_insert_of_notMem h₀, Finset.card_insert_of_notMem h₁,
          Finset.card_insert_of_notMem h₂]
        simp
      have hQeq : Q = V.filter (fun p => p ∈ L) :=
        Finset.eq_of_subset_of_card_le hQsub (by rw [hQcard, four_points hfour])
      refine Finset.mem_filter.mpr ⟨hLA, ?_⟩
      intro p hp hpL
      have hpQ : p ∈ Q := by
        rw [hQeq]
        exact Finset.mem_filter.mpr ⟨hp, hpL⟩
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hpQ
      simp only [map_mul]
      rcases hpQ with e | e | e | e
      · simp [e, hz₀ L hL₁ p₀ hp₀ hp₀L]
      · simp [e, hz₁ L hL₂ p₁ hp₁ hp₁L]
      · simp [e, hz₂ L hL₃ p₂ hp₂ hp₂L]
      · simp [e, hz₃ L hL₄ p₃ hp₃ hp₃L]
    refine ha₄.trans ?_
    exact_mod_cast (Finset.card_le_card hkeep)

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1
