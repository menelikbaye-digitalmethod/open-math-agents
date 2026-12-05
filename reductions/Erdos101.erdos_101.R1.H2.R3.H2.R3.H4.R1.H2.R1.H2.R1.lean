import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1

/-!
Split the residual lines into those meeting small traces, those supported on
one large trace, and those witnessed by a mixed collinear triple.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1_H2_R1

open Finset EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1 (point_line)

/-- Uniform sparsity of mixed collinear triples on three large traces. -/
def H1 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (S : Finset ℝ²) (F G H : MvPolynomial (Fin 2) ℝ),
      S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) → ¬ Associated F G →
      let T (P : MvPolynomial (Fin 2) ℝ) :=
        S.filter (fun p => eval (fun i => p i) P = 0)
      (∀ P ∈ ({F, G, H} : Finset (MvPolynomial (Fin 2) ℝ)),
        Irreducible P ∧ P.totalDegree ≤ d ∧ 4 < (T P).card) →
      ((((T F ×ˢ T G) ×ˢ T H).filter (fun z =>
        z.1.1 ≠ z.1.2 ∧ z.2 ≠ z.1.1 ∧ z.2 ≠ z.1.2 ∧
          z.2 ∈ line[ℝ,z.1.1,z.1.2])).card : ℝ) ≤ ε * (n : ℝ)^2

/-- Four-point lines in a single large trace lacking a quartic chart. -/
def H2 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (C : Finset ℝ²) (G : MvPolynomial (Fin 2) ℝ),
      C.card ≤ n → Irreducible G → G.totalDegree ≤ d →
      (∀ p ∈ C, eval (fun i => p i) G = 0) → 4 < C.card →
      ¬ (∃ (f : ℝ² → ℝ) (u v : ℝ), Set.InjOn f (C : Set ℝ²) ∧
        ∀ L ∈ linesWithPointsFor 4 (C : Set ℝ²),
          ∃ m b : ℝ, ∀ p ∈ C, p ∈ L →
            (f p)^4 + u*(f p)^3 + v*(f p)^2 = m*f p + b) →
      ∀ B : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (C : Set ℝ²)) →
        (B.card : ℝ) ≤ ε * (n : ℝ)^2

theorem main :
    H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1.H2 := by
  classical
  intro mixed pure d ε hε
  let δ := ε / (2 * ((d : ℝ)^3 + (d : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N₀, threshold⟩ := exists_nat_ge (8 * (d : ℝ) / ε)
  obtain ⟨N₁, mixedN⟩ := mixed d δ hδ
  obtain ⟨N₂, pureN⟩ := pure d δ hδ
  refine ⟨max N₀ (max N₁ N₂), ?_⟩
  intro n hn S U size nc uc ir cover A rich escape
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁₂ : max N₁ N₂ ≤ n := (le_max_right _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn₁₂
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn₁₂
  have rate : 0 ≤ δ * (n : ℝ)^2 := mul_nonneg hδ.le (sq_nonneg _)

  let T (G : MvPolynomial (Fin 2) ℝ) := S.filter (fun p => eval (fun i => p i) G = 0)
  let Q (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have qmem {L : AffineSubspace ℝ ℝ²} {p : ℝ²} (h : p ∈ Q L) :
      p ∈ S ∧ p ∈ L := mem_filter.mp h
  have tmem {G : MvPolynomial (Fin 2) ℝ} {p : ℝ²} (h : p ∈ T G) :
      p ∈ S ∧ eval (fun i => p i) G = 0 := mem_filter.mp h
  have coverT {p : ℝ²} (hp : p ∈ S) : ∃ G ∈ U, p ∈ T G := by
    obtain ⟨G, hG, hz⟩ := cover p hp
    exact ⟨G, hG, mem_filter.mpr ⟨hp, hz⟩⟩
  have qcard (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) : (Q L).card = 4 := by
    have eq : (Q L : Set ℝ²) = (L : Set ℝ²) ∩ S := by
      ext p
      simp [Q, and_comm]
    have h := (rich L hL).2
    rw [← eq, Set.ncard_coe_finset] at h
    exact h
  have more {L : AffineSubspace ℝ ℝ²} (hL : L ∈ A) {K : Finset ℝ²}
      (hK : K ⊆ Q L) (hk : K.card ≤ 2) : (Q L \ K).Nonempty := by
    have h := card_sdiff_add_card_eq_card hK
    have c := qcard L hL
    apply card_pos.mp
    omega
  have trace_rich {G : MvPolynomial (Fin 2) ℝ} {L : AffineSubspace ℝ ℝ²}
      (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
      (hz : ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0) :
      L ∈ linesWithPointsFor 4 (T G : Set ℝ²) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := hL.1
      have hxL : x ∈ line[ℝ,x,y] := by
        apply subset_affineSpan
        simp
      have hyL : y ∈ line[ℝ,x,y] := by
        apply subset_affineSpan
        simp
      have hxT : x ∈ T G := mem_filter.mpr ⟨hx, hz x hx hxL⟩
      have hyT : y ∈ T G := mem_filter.mpr ⟨hy, hz y hy hyL⟩
      exact ⟨x, hxT, y, hyT, hxy, rfl⟩
    · have eq : (L : Set ℝ²) ∩ (T G : Set ℝ²) = (L : Set ℝ²) ∩ S := by
        ext p
        constructor
        · intro hp
          exact ⟨hp.1, (tmem hp.2).1⟩
        · intro hp
          exact ⟨hp.1, mem_filter.mpr ⟨hp.2, hz p hp.2 hp.1⟩⟩
      rw [eq]
      exact hL.2
  have count_lines {α : Type} [DecidableEq α]
      (C : Finset (AffineSubspace ℝ ℝ²)) (W : Finset α) (p q : α → ℝ²)
      (hC : C ⊆ A)
      (wit : ∀ L ∈ C, ∃ t ∈ W, p t ∈ L ∧ q t ∈ L ∧ p t ≠ q t) :
      C.card ≤ W.card := by
    calc
      C.card ≤ (W.image (fun t => line[ℝ,p t,q t])).card := by
        apply card_le_card
        intro L hL
        obtain ⟨t, ht, hp, hq, hpq⟩ := wit L hL
        exact mem_image.mpr ⟨t, ht, point_line (rich L (hC hL)) hp hq hpq⟩
      _ ≤ W.card := card_image_le
  have union_bound {α : Type} (I : Finset α)
      (C : α → Finset (AffineSubspace ℝ ℝ²)) (c : ℝ)
      (h : ∀ i ∈ I, ((C i).card : ℝ) ≤ c) :
      ((I.biUnion C).card : ℝ) ≤ (I.card : ℝ) * c := by
    calc
      _ ≤ ((∑ i ∈ I, (C i).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ = ∑ i ∈ I, ((C i).card : ℝ) := by simp
      _ ≤ ∑ _i ∈ I, c := sum_le_sum h
      _ = _ := by simp

  let small := U.filter (fun G => (T G).card ≤ 4)
  let E := small.biUnion T
  let B := A.filter (fun L => ∃ p ∈ E, p ∈ L)
  have bsub : B ⊆ A := fun _ hL => (mem_filter.mp hL).1
  have ecard : E.card ≤ 4 * d := by
    calc
      E.card ≤ ∑ G ∈ small, (T G).card := card_biUnion_le
      _ ≤ ∑ _G ∈ small, 4 := sum_le_sum (fun G hG => (mem_filter.mp hG).2)
      _ = small.card * 4 := by simp
      _ ≤ 4 * d := by
        rw [Nat.mul_comm small.card 4]
        exact Nat.mul_le_mul_left 4 ((card_filter_le _ _).trans uc)
  have bcard : B.card ≤ (4 * d) * n := by
    calc
      B.card ≤ (E ×ˢ S).card := by
        apply count_lines B (E ×ˢ S) Prod.fst Prod.snd bsub
        intro L hL
        obtain ⟨p, hp, hpL⟩ := (mem_filter.mp hL).2
        obtain ⟨G, _, hpG⟩ := mem_biUnion.mp hp
        have hpQ : p ∈ Q L := mem_filter.mpr ⟨(tmem hpG).1, hpL⟩
        have sub : ({p} : Finset ℝ²) ⊆ Q L := by
          intro x hx
          rcases mem_singleton.mp hx with rfl
          exact hpQ
        obtain ⟨q, hq⟩ := more (bsub hL) sub (by simp)
        obtain ⟨hqQ, hqp⟩ := mem_sdiff.mp hq
        exact ⟨(p, q), mem_product.mpr ⟨hp, (qmem hqQ).1⟩,
          hpL, (qmem hqQ).2, fun eq => hqp (mem_singleton.mpr eq.symm)⟩
      _ = E.card * S.card := by simp
      _ ≤ (4 * d) * n := Nat.mul_le_mul ecard size
  have large {L : AffineSubspace ℝ ℝ²} (hL : L ∈ A \ B)
      {G : MvPolynomial (Fin 2) ℝ} (hG : G ∈ U) {p : ℝ²}
      (hp : p ∈ T G) (hpL : p ∈ L) : 4 < (T G).card := by
    by_contra! h
    have hpE : p ∈ E := mem_biUnion.mpr ⟨G, mem_filter.mpr ⟨hG, h⟩, hp⟩
    exact (mem_sdiff.mp hL).2 (mem_filter.mpr ⟨(mem_sdiff.mp hL).1, p, hpE, hpL⟩)

  let P (G : MvPolynomial (Fin 2) ℝ) :=
    (A \ B).filter (fun L => ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0)
  let D := U.biUnion P
  let R := (A \ B) \ D
  have dsub : D ⊆ A \ B := by
    intro L hL
    obtain ⟨G, _, h⟩ := mem_biUnion.mp hL
    exact (mem_filter.mp h).1
  have pure_bound (G : MvPolynomial (Fin 2) ℝ) (hG : G ∈ U) :
      ((P G).card : ℝ) ≤ δ * (n : ℝ)^2 := by
    by_cases empty : P G = ∅
    · simpa [empty] using rate
    obtain ⟨L, hL⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨hLB, hall⟩ := mem_filter.mp hL
    have hLA := (mem_sdiff.mp hLB).1
    have nonempty : (Q L).Nonempty := card_pos.mp (by have h := qcard L hLA; omega)
    obtain ⟨p, hp⟩ := nonempty
    obtain ⟨hpS, hpL⟩ := qmem hp
    have hpG : p ∈ T G := mem_filter.mpr ⟨hpS, hall p hpS hpL⟩
    refine pureN n hn₂ (T G) G ((card_filter_le _ _).trans size)
      (ir G hG).1 (ir G hG).2 (fun x hx => (tmem hx).2)
      (large hLB hG hpG hpL) ?_ (P G) ?_
    · rintro ⟨f, u, v, inject, chart⟩
      suffices hs : ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) G ≠ 0 by
        obtain ⟨q, hqS, hqL, hqoff⟩ := hs
        exact hqoff (hall q hqS hqL)
      refine escape G hG ⟨f, u, v, inject, ?_⟩ L hLA
      intro K hK allK
      obtain ⟨m, b, law⟩ := chart K (trace_rich hK allK)
      exact ⟨m, b, fun q hqS hqK => law q (mem_filter.mpr ⟨hqS, allK q hqS hqK⟩) hqK⟩
    · intro K hK
      obtain ⟨hKB, hz⟩ := mem_filter.mp hK
      exact trace_rich (rich K (mem_sdiff.mp hKB).1) hz
  have dcard : (D.card : ℝ) ≤ (d : ℝ) * (δ * (n : ℝ)^2) :=
    (union_bound U P _ pure_bound).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr uc) rate)

  let I := ((U ×ˢ U) ×ˢ U).filter (fun i =>
    ¬ Associated i.1.1 i.1.2 ∧
      4 < (T i.1.1).card ∧ 4 < (T i.1.2).card ∧ 4 < (T i.2).card)
  let X (i : (MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ) × MvPolynomial (Fin 2) ℝ) :=
    ((T i.1.1 ×ˢ T i.1.2) ×ˢ T i.2).filter (fun z =>
      z.1.1 ≠ z.1.2 ∧ z.2 ≠ z.1.1 ∧ z.2 ≠ z.1.2 ∧ z.2 ∈ line[ℝ,z.1.1,z.1.2])
  let M (i : (MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ) × MvPolynomial (Fin 2) ℝ) :=
    R.filter (fun L => ∃ z ∈ X i, z.1.1 ∈ L ∧ z.1.2 ∈ L)
  have rcover : R ⊆ I.biUnion M := by
    intro L hL
    obtain ⟨hLB, hLD⟩ := mem_sdiff.mp hL
    have hLA := (mem_sdiff.mp hLB).1
    have nonempty : (Q L).Nonempty := card_pos.mp (by have h := qcard L hLA; omega)
    obtain ⟨p, hp⟩ := nonempty
    obtain ⟨hpS, hpL⟩ := qmem hp
    obtain ⟨F, hFU, hpF⟩ := coverT hpS
    have outside : ∃ q ∈ Q L, eval (fun i => q i) F ≠ 0 := by
      by_contra! h
      have hall : ∀ q ∈ S, q ∈ L → eval (fun i => q i) F = 0 :=
        fun q hqS hqL => h q (mem_filter.mpr ⟨hqS, hqL⟩)
      exact hLD (mem_biUnion.mpr ⟨F, hFU, mem_filter.mpr ⟨hLB, hall⟩⟩)
    obtain ⟨q, hq, hqoff⟩ := outside
    obtain ⟨hqS, hqL⟩ := qmem hq
    obtain ⟨G, hGU, hqG⟩ := coverT hqS
    have hpq : p ≠ q := by
      intro eq
      subst q
      exact hqoff (tmem hpF).2
    have different : ¬ Associated F G := by
      intro h
      exact hqoff ((Associated.map (eval (fun i => q i)) h).eq_zero_iff.mpr (tmem hqG).2)
    have sub : ({p, q} : Finset ℝ²) ⊆ Q L := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp
      · exact hq
    obtain ⟨r, hr⟩ := more hLA sub (card_pair hpq).le
    obtain ⟨hrQ, hrnot⟩ := mem_sdiff.mp hr
    obtain ⟨hrS, hrL⟩ := qmem hrQ
    obtain ⟨H, hHU, hrH⟩ := coverT hrS
    have hrp : r ≠ p := fun eq => hrnot (by simp [eq])
    have hrq : r ≠ q := fun eq => hrnot (by simp [eq])
    have hrline : r ∈ line[ℝ,p,q] := by
      rw [point_line (rich L hLA) hpL hqL hpq]
      exact hrL
    refine mem_biUnion.mpr ⟨((F, G), H), ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hFU, hGU⟩, hHU⟩,
        different, large hLB hFU hpF hpL, large hLB hGU hqG hqL, large hLB hHU hrH hrL⟩
    · refine mem_filter.mpr ⟨hL, ⟨((p, q), r), ?_, hpL, hqL⟩⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hpF, hqG⟩, hrH⟩,
        hpq, hrp, hrq, hrline⟩

  have mixed_bound (i) (hi : i ∈ I) : ((M i).card : ℝ) ≤ δ * (n : ℝ)^2 := by
    obtain ⟨hiU, hne, hF, hG, hH⟩ := mem_filter.mp hi
    obtain ⟨hiFG, hiH⟩ := mem_product.mp hiU
    obtain ⟨hiF, hiG⟩ := mem_product.mp hiFG
    have hx : ((X i).card : ℝ) ≤ δ * (n : ℝ)^2 := by
      apply mixedN n hn₁ S i.1.1 i.1.2 i.2 size nc hne
      intro K hK
      simp only [mem_insert, mem_singleton] at hK
      rcases hK with rfl | rfl | rfl
      · exact ⟨(ir _ hiF).1, (ir _ hiF).2, hF⟩
      · exact ⟨(ir _ hiG).1, (ir _ hiG).2, hG⟩
      · exact ⟨(ir _ hiH).1, (ir _ hiH).2, hH⟩
    have hm : (M i).card ≤ (X i).card := by
      apply count_lines (M i) (X i) (fun z => z.1.1) (fun z => z.1.2)
      · intro L hL
        have hLR : L ∈ R := (mem_filter.mp hL).1
        exact (mem_sdiff.mp (mem_sdiff.mp hLR).1).1
      · intro L hL
        obtain ⟨z, hz, hp, hq⟩ := (mem_filter.mp hL).2
        exact ⟨z, hz, hp, hq, (mem_filter.mp hz).2.1⟩
    exact (Nat.cast_le.mpr hm).trans hx
  have icard : I.card ≤ d^3 := by
    calc
      I.card ≤ ((U ×ˢ U) ×ˢ U).card := card_filter_le _ _
      _ = U.card * U.card * U.card := by simp
      _ ≤ d * d * d := Nat.mul_le_mul (Nat.mul_le_mul uc uc) uc
      _ = d^3 := by ring
  have icardR : (I.card : ℝ) ≤ (d : ℝ)^3 := by exact_mod_cast icard
  have rcard : (R.card : ℝ) ≤ (d : ℝ)^3 * (δ * (n : ℝ)^2) :=
    (Nat.cast_le.mpr (card_le_card rcover)).trans
      ((union_bound I M _ mixed_bound).trans (mul_le_mul_of_nonneg_right icardR rate))

  have bc : (B.card : ℝ) ≤ (4 * (d : ℝ)) * (n : ℝ) := by exact_mod_cast bcard
  have hnR : 8 * (d : ℝ) / ε ≤ (n : ℝ) := threshold.trans (Nat.cast_le.mpr hn₀)
  have bn : (B.card : ℝ) ≤ (ε / 2) * (n : ℝ)^2 := by
    apply bc.trans
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hnR)
      (show 0 ≤ (n : ℝ) by positivity)
    nlinarith only [h]
  have coeff : ((d : ℝ)^3 + (d : ℝ)) * δ ≤ ε / 2 := by
    have den : 0 < 2 * ((d : ℝ)^3 + (d : ℝ) + 1) := by positivity
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ den).mpr
    nlinarith only [hε.le]
  have part := mul_le_mul_of_nonneg_right coeff (sq_nonneg (n : ℝ))
  have splitB := card_sdiff_add_card_eq_card bsub
  have splitD := card_sdiff_add_card_eq_card dsub
  change R.card + D.card = (A \ B).card at splitD
  have total : A.card = B.card + D.card + R.card := by omega
  have totalR : (A.card : ℝ) = (B.card : ℝ) + (D.card : ℝ) + (R.card : ℝ) := by
    exact_mod_cast total
  nlinarith only [totalR, bn, dcard, rcard, part]

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1_H2_R1
