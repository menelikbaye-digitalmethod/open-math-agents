import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2
import Mathlib

/-!
# Proofs of `H2` and `H3` for `Erdos101.erdos_101.R1.H2.R3.H2.R2`
Four-coloring rainbow averaging (`≤ 256×`) and 4-tuple component pigeonhole + core peeling.
Credit: @DPS0340
-/

namespace ScratchR1H2R3H2R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply Set.Finite.subset (((S ×ˢ S : Finset (ℝ² × ℝ²)).finite_toSet).image
    (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2]))
  rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, -⟩
  exact ⟨(p, q), by simpa using ⟨hp, hq⟩, rfl⟩

private lemma four_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

theorem h2 :
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ∃ V0 V1 V2 V3 : Finset ℝ²,
        V0 ⊆ S ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
        Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
        Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
        ∃ A : Finset (AffineSubspace ℝ ℝ²),
          (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ 256 * A.card ∧
          ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (V0.filter (fun p => p ∈ L)).card = 1 ∧
            (V1.filter (fun p => p ∈ L)).card = 1 ∧
            (V2.filter (fun p => p ∈ L)).card = 1 ∧
            (V3.filter (fun p => p ∈ L)).card = 1 := by
  intro S _
  let All := (four_lines_finite S).toFinset
  have hAll_card : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = All.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite S)
  let Col := S → Fin 4
  have hCol_ne : (Finset.univ : Finset Col).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  let cls (c : Col) (k : Fin 4) : Finset ℝ² :=
    (S.attach.filter (fun x => c x = k)).image Subtype.val
  have hcls_mem : ∀ c k x, x ∈ cls c k ↔ ∃ hx : x ∈ S, c ⟨x, hx⟩ = k := by
    intro c k x
    simp only [cls, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨fun ⟨⟨y, hy⟩, hcy, hyx⟩ => hyx ▸ ⟨hy, hcy⟩, fun ⟨hx, hcx⟩ => ⟨⟨x, hx⟩, hcx, rfl⟩⟩
  let wit : ∀ L ∈ All, Fin 4 ↪ S := fun L hL => by
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (four_lines_finite S).mem_toFinset.mp hL
    have hcard : (S.filter (fun p => p ∈ L)).card = 4 := four_card hL4
    let e := (S.filter (fun p => p ∈ L)).equivFinOfCardEq hcard
    refine ⟨fun i => ⟨(e.symm i).1, (Finset.mem_filter.mp (e.symm i).2).1⟩, ?_⟩
    intro i j hij
    exact e.symm.injective (Subtype.ext (congrArg (fun x : S => (x : ℝ²)) hij))
  have hwit_on : ∀ (L : AffineSubspace ℝ ℝ²) (hL : L ∈ All) (i : Fin 4),
      ((wit L hL i : S) : ℝ²) ∈ L := by
    intro L hL i
    dsimp only [wit]
    exact (Finset.mem_filter.mp (((S.filter (fun p => p ∈ L)).equivFinOfCardEq _).symm i).2).2
  let goodLine (c : Col) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ∃ hL : L ∈ All, ∀ i : Fin 4, c (wit L hL i) = i
  have hper_L : ∀ L ∈ All,
      Fintype.card Col ≤ 256 * (Finset.univ.filter (fun c : Col => goodLine c L)).card := by
    intro L hL
    let w := wit L hL
    let paint : Col → Col := fun c x =>
      if h : ∃ i : Fin 4, w i = x then Classical.choose h else c x
    have hpainted : ∀ c i, paint c (w i) = i := by
      intro c i
      have h : ∃ j : Fin 4, w j = w i := ⟨i, rfl⟩
      change (if h' : ∃ j : Fin 4, w j = w i then Classical.choose h' else c (w i)) = i
      rw [dif_pos h]
      exact w.injective (Classical.choose_spec h)
    let encode : Col → Col × (Fin 4 → Fin 4) := fun c => (paint c, fun i => c (w i))
    have hinj : Function.Injective encode := by
      intro c₁ c₂ heq
      have hp1 : paint c₁ = paint c₂ := congrArg Prod.fst heq
      have hp2 : (fun i => c₁ (w i)) = (fun i => c₂ (w i)) := congrArg Prod.snd heq
      funext x
      by_cases hx : ∃ i : Fin 4, w i = x
      · obtain ⟨i, rfl⟩ := hx; exact congrFun hp2 i
      · have hfx := congrFun hp1 x
        simp only [paint, dif_neg hx] at hfx
        exact hfx
    have himg : Finset.univ.image encode ⊆
        (Finset.univ.filter (fun c : Col => goodLine c L)) ×ˢ (Finset.univ : Finset (Fin 4 → Fin 4)) := by
      intro q hq
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hpainted c⟩, Finset.mem_univ _⟩
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_product, Finset.card_univ] at hle
    have h44 : Fintype.card (Fin 4 → Fin 4) = 256 := by
      rw [Fintype.card_fun, Fintype.card_fin]; norm_num
    rw [h44] at hle
    linarith
  have hsum_le : Fintype.card Col * All.card ≤
      256 * ∑ c : Col, (All.filter (goodLine c)).card := by
    calc Fintype.card Col * All.card
        = ∑ _L ∈ All, Fintype.card Col := by simp [mul_comm]
      _ ≤ ∑ L ∈ All, 256 * (Finset.univ.filter (fun c : Col => goodLine c L)).card :=
          Finset.sum_le_sum fun L hL => hper_L L hL
      _ = 256 * ∑ L ∈ All, (Finset.univ.filter (fun c : Col => goodLine c L)).card := by
          rw [Finset.mul_sum]
      _ = 256 * ∑ c : Col, (All.filter (goodLine c)).card := by
          congr 1; simp only [Finset.card_filter]; exact Finset.sum_comm
  have hex : ∃ c : Col, All.card ≤ 256 * (All.filter (goodLine c)).card := by
    by_contra hall
    push Not at hall
    have hlt : 256 * ∑ c : Col, (All.filter (goodLine c)).card < Fintype.card Col * All.card := by
      calc 256 * ∑ c : Col, (All.filter (goodLine c)).card
          = ∑ c : Col, 256 * (All.filter (goodLine c)).card := by rw [Finset.mul_sum]
        _ < ∑ _c ∈ (Finset.univ : Finset Col), All.card :=
            Finset.sum_lt_sum_of_nonempty hCol_ne (fun c _ => hall c)
        _ = Fintype.card Col * All.card := by simp
    omega
  obtain ⟨c, hc⟩ := hex
  have hcls_sub : ∀ k, cls c k ⊆ S := by
    intro k x hx; exact (hcls_mem c k x).mp hx |>.1
  have hcls_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (cls c i) (cls c j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨hx1, h1⟩ := (hcls_mem c i x).mp hxi
    obtain ⟨_, h2⟩ := (hcls_mem c j x).mp hxj
    exact hij (h1.symm.trans h2)
  refine ⟨cls c 0, cls c 1, cls c 2, cls c 3,
    hcls_sub 0, hcls_sub 1, hcls_sub 2, hcls_sub 3,
    hcls_disj 0 1 (by decide), hcls_disj 0 2 (by decide), hcls_disj 0 3 (by decide),
    hcls_disj 1 2 (by decide), hcls_disj 1 3 (by decide), hcls_disj 2 3 (by decide),
    All.filter (goodLine c), ?_, ?_⟩
  · rw [hAll_card]; exact hc
  · intro L hL
    obtain ⟨hLAll, _, hgood⟩ := Finset.mem_filter.mp hL
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (four_lines_finite S).mem_toFinset.mp hLAll
    have hcard4 : (S.filter (fun p => p ∈ L)).card = 4 := four_card hL4
    have himg_eq : Finset.univ.image (fun i : Fin 4 => ((wit L hLAll i : S) : ℝ²)) =
        S.filter (fun p => p ∈ L) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨(wit L hLAll i).2, hwit_on L hLAll i⟩
      · have hinj : Function.Injective (fun i : Fin 4 => ((wit L hLAll i : S) : ℝ²)) :=
          Subtype.val_injective.comp (wit L hLAll).injective
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard4]
    have hcls_one : ∀ k : Fin 4, ((cls c k).filter (fun p => p ∈ L)).card = 1 := by
      intro k
      have heq : (cls c k).filter (fun p => p ∈ L) = {((wit L hLAll k : S) : ℝ²)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hpcls, hpL⟩
          obtain ⟨hpS, hcp⟩ := (hcls_mem c k p).mp hpcls
          have hpimg : p ∈ Finset.univ.image (fun i : Fin 4 => ((wit L hLAll i : S) : ℝ²)) := by
            rw [himg_eq]; exact Finset.mem_filter.mpr ⟨hpS, hpL⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpimg
          have hi : i = k := (hgood i).symm.trans hcp
          subst hi; rfl
        · rintro rfl
          exact ⟨(hcls_mem c k _).mpr ⟨(wit L hLAll k).2, hgood k⟩, hwit_on L hLAll k⟩
      rw [heq, Finset.card_singleton]
    exact ⟨hL4, hcls_one 0, hcls_one 1, hcls_one 2, hcls_one 3⟩

private lemma core_peeling {τ : ℝ} (hτ : 0 ≤ τ)
    {W0 W1 W2 W3 : Finset ℝ²}
    (hd01 : Disjoint W0 W1) (hd02 : Disjoint W0 W2) (hd03 : Disjoint W0 W3)
    (hd12 : Disjoint W1 W2) (hd13 : Disjoint W1 W3) (hd23 : Disjoint W2 W3)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hAr : ∀ L ∈ A,
      (W0.filter (fun p => p ∈ L)).card = 1 ∧
      (W1.filter (fun p => p ∈ L)).card = 1 ∧
      (W2.filter (fun p => p ∈ L)).card = 1 ∧
      (W3.filter (fun p => p ∈ L)).card = 1) :
    ∃ U0 ⊆ W0, ∃ U1 ⊆ W1, ∃ U2 ⊆ W2, ∃ U3 ⊆ W3, ∃ B ⊆ A,
      (A.card : ℝ) - ((W0.card + W1.card + W2.card + W3.card : ℕ) : ℝ) * τ ≤ (B.card : ℝ) ∧
      (∀ L ∈ B,
        (U0.filter (fun p => p ∈ L)).card = 1 ∧
        (U1.filter (fun p => p ∈ L)).card = 1 ∧
        (U2.filter (fun p => p ∈ L)).card = 1 ∧
        (U3.filter (fun p => p ∈ L)).card = 1) ∧
      (∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3, τ ≤ ((B.filter (fun L => p ∈ L)).card : ℝ)) := by
  have hmain : ∀ m : ℕ, ∀ W0 W1 W2 W3 : Finset ℝ²,
      W0.card + W1.card + W2.card + W3.card = m →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A,
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        ∃ U0 ⊆ W0, ∃ U1 ⊆ W1, ∃ U2 ⊆ W2, ∃ U3 ⊆ W3, ∃ B ⊆ A,
          (A.card : ℝ) - (m : ℝ) * τ ≤ (B.card : ℝ) ∧
          (∀ L ∈ B,
            (U0.filter (fun p => p ∈ L)).card = 1 ∧
            (U1.filter (fun p => p ∈ L)).card = 1 ∧
            (U2.filter (fun p => p ∈ L)).card = 1 ∧
            (U3.filter (fun p => p ∈ L)).card = 1) ∧
          (∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3, τ ≤ ((B.filter (fun L => p ∈ L)).card : ℝ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro W0 W1 W2 W3 hm hd01 hd02 hd03 hd12 hd13 hd23 A hAr
      by_cases hall : ∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, τ ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)
      · refine ⟨W0, Finset.Subset.refl _, W1, Finset.Subset.refl _, W2, Finset.Subset.refl _,
          W3, Finset.Subset.refl _, A, Finset.Subset.refl _, ?_, hAr, hall⟩
        have hm0 : (0 : ℝ) ≤ (m : ℝ) * τ := by positivity
        linarith
      · push Not at hall
        obtain ⟨p, hpU, hpdeg⟩ := hall
        let A' := A.filter (fun L => p ∉ L)
        let W0' := W0.erase p
        let W1' := W1.erase p
        let W2' := W2.erase p
        let W3' := W3.erase p
        have hA'drop : (A.card : ℝ) - τ ≤ (A'.card : ℝ) := by
          have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun L => p ∈ L)
          have hreal : ((A.filter (fun L => p ∈ L)).card : ℝ) + (A'.card : ℝ) = (A.card : ℝ) := by
            exact_mod_cast hsplit
          linarith
        have hlt : W0'.card + W1'.card + W2'.card + W3'.card < m := by
          have h0 : W0'.card ≤ W0.card := Finset.card_erase_le
          have h1 : W1'.card ≤ W1.card := Finset.card_erase_le
          have h2 : W2'.card ≤ W2.card := Finset.card_erase_le
          have h3 : W3'.card ≤ W3.card := Finset.card_erase_le
          simp only [Finset.mem_union] at hpU
          rcases hpU with ((h | h) | h) | h
          · have : W0'.card < W0.card := Finset.card_erase_lt_of_mem h; omega
          · have : W1'.card < W1.card := Finset.card_erase_lt_of_mem h; omega
          · have : W2'.card < W2.card := Finset.card_erase_lt_of_mem h; omega
          · have : W3'.card < W3.card := Finset.card_erase_lt_of_mem h; omega
        have hAr' : ∀ L ∈ A',
            (W0'.filter (fun q => q ∈ L)).card = 1 ∧
            (W1'.filter (fun q => q ∈ L)).card = 1 ∧
            (W2'.filter (fun q => q ∈ L)).card = 1 ∧
            (W3'.filter (fun q => q ∈ L)).card = 1 := by
          intro L hL
          obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
          have hfilter_erase : ∀ X : Finset ℝ², (X.erase p).filter (fun q => q ∈ L) =
              X.filter (fun q => q ∈ L) := by
            intro X
            ext q
            simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hqX⟩, hqL⟩ => ⟨hqX, hqL⟩,
              fun ⟨hqX, hqL⟩ => ⟨⟨fun hqp => hpL (hqp ▸ hqL), hqX⟩, hqL⟩⟩
          rw [hfilter_erase W0, hfilter_erase W1, hfilter_erase W2, hfilter_erase W3]
          exact hAr L hLA
        obtain ⟨U0, hU0, U1, hU1, U2, hU2, U3, hU3, B, hBA', hBcard, hBr, hBdeg⟩ :=
          ih (W0'.card + W1'.card + W2'.card + W3'.card) hlt W0' W1' W2' W3' rfl
            (hd01.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
            (hd02.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
            (hd03.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
            (hd12.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
            (hd13.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
            (hd23.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
            A' hAr'
        refine ⟨U0, hU0.trans (Finset.erase_subset _ _),
          U1, hU1.trans (Finset.erase_subset _ _),
          U2, hU2.trans (Finset.erase_subset _ _),
          U3, hU3.trans (Finset.erase_subset _ _),
          B, hBA'.trans (Finset.filter_subset _ _), ?_, hBr, hBdeg⟩
        have hm' : ((W0'.card + W1'.card + W2'.card + W3'.card : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast hlt
        nlinarith
  exact hmain (W0.card + W1.card + W2.card + W3.card) W0 W1 W2 W3 rfl
    hd01 hd02 hd03 hd12 hd13 hd23 A hAr

theorem h3 :
    ∀ d n : ℕ, 0 < d → ∀ ρ : ℝ, 0 < ρ →
      ∀ S V0 V1 V2 V3 : Finset ℝ², S.card ≤ n → S.Nonempty →
        V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
        Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
        Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
        ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
          (∀ p ∈ S, ∃ G ∈ C, eval (fun i => p i) G = 0) →
          ∀ A : Finset (AffineSubspace ℝ ℝ²), ρ * (n : ℝ) ^ 2 ≤ (A.card : ℝ) →
            (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
              (V0.filter (fun p => p ∈ L)).card = 1 ∧
              (V1.filter (fun p => p ∈ L)).card = 1 ∧
              (V2.filter (fun p => p ∈ L)).card = 1 ∧
              (V3.filter (fun p => p ∈ L)).card = 1) →
            ∃ G0 ∈ C, ∃ G1 ∈ C, ∃ G2 ∈ C, ∃ G3 ∈ C,
              ∃ U0 ⊆ V0, ∃ U1 ⊆ V1, ∃ U2 ⊆ V2, ∃ U3 ⊆ V3,
                (∀ p ∈ U0, eval (fun i => p i) G0 = 0) ∧
                (∀ p ∈ U1, eval (fun i => p i) G1 = 0) ∧
                (∀ p ∈ U2, eval (fun i => p i) G2 = 0) ∧
                (∀ p ∈ U3, eval (fun i => p i) G3 = 0) ∧
                ∃ B ⊆ A, (ρ / (2 * (d : ℝ) ^ 4)) * (n : ℝ) ^ 2 ≤ (B.card : ℝ) ∧
                  (∀ L ∈ B,
                    (U0.filter (fun p => p ∈ L)).card = 1 ∧
                    (U1.filter (fun p => p ∈ L)).card = 1 ∧
                    (U2.filter (fun p => p ∈ L)).card = 1 ∧
                    (U3.filter (fun p => p ∈ L)).card = 1) ∧
                  ∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3,
                    (ρ / (16 * (d : ℝ) ^ 4)) * (n : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := by
  intro d n hd ρ hρ S V0 V1 V2 V3 hSn hSne hV0 hV1 hV2 hV3
    hd01 hd02 hd03 hd12 hd13 hd23 C hCcard hCcov A hAcard hArain
  obtain ⟨p₀, hp₀S⟩ := hSne
  obtain ⟨Gdef, hGdefC, _⟩ := hCcov p₀ hp₀S
  let pickG : ℝ² → MvPolynomial (Fin 2) ℝ := fun p =>
    if h : p ∈ S then Classical.choose (hCcov p h) else Gdef
  have hpickG_mem : ∀ p ∈ S, pickG p ∈ C ∧ eval (fun i => p i) (pickG p) = 0 := by
    intro p hp
    simp only [pickG, dif_pos hp]
    exact Classical.choose_spec (hCcov p hp)
  let pickPt : Finset ℝ² → AffineSubspace ℝ ℝ² → ℝ² := fun V L =>
    if h : (V.filter (fun p => p ∈ L)).Nonempty then Classical.choose h else p₀
  have hpickPt_spec : ∀ {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²},
      (V.filter (fun p => p ∈ L)).card = 1 →
      pickPt V L ∈ V ∧ pickPt V L ∈ L := by
    intro V L h1
    have hne : (V.filter (fun p => p ∈ L)).Nonempty := Finset.card_pos.mp (by omega)
    simp only [pickPt, dif_pos hne]
    exact Finset.mem_filter.mp (Classical.choose_spec hne)
  let tup : AffineSubspace ℝ ℝ² →
      (MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ) ×
      (MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ) := fun L =>
    ((pickG (pickPt V0 L), pickG (pickPt V1 L)),
     (pickG (pickPt V2 L), pickG (pickPt V3 L)))
  let Q := (C ×ˢ C) ×ˢ (C ×ˢ C)
  have hQne : Q.Nonempty := ⟨((Gdef, Gdef), (Gdef, Gdef)),
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hGdefC, hGdefC⟩,
      Finset.mem_product.mpr ⟨hGdefC, hGdefC⟩⟩⟩
  have hmaps : Set.MapsTo tup (A : Set (AffineSubspace ℝ ℝ²)) (Q : Set _) := by
    intro L hL
    have h0 := hpickPt_spec (hArain L hL).2.1
    have h1 := hpickPt_spec (hArain L hL).2.2.1
    have h2 := hpickPt_spec (hArain L hL).2.2.2.1
    have h3 := hpickPt_spec (hArain L hL).2.2.2.2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨(hpickG_mem _ (hV0 h0.1)).1, (hpickG_mem _ (hV1 h1.1)).1⟩,
       Finset.mem_product.mpr ⟨(hpickG_mem _ (hV2 h2.1)).1, (hpickG_mem _ (hV3 h3.1)).1⟩⟩
  have hsum : A.card = ∑ q ∈ Q, (A.filter (fun L => tup L = q)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hQcard : Q.card ≤ d ^ 4 := by
    have h1 : Q.card = C.card ^ 4 := by
      simp only [Q, Finset.card_product]; ring
    rw [h1]
    exact Nat.pow_le_pow_left hCcard 4
  have hex_q : ∃ q ∈ Q, A.card ≤ d ^ 4 * (A.filter (fun L => tup L = q)).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ q ∈ Q, (d ^ 4 * (A.filter (fun L => tup L = q)).card) < Q.card * A.card := by
      calc ∑ q ∈ Q, (d ^ 4 * (A.filter (fun L => tup L = q)).card)
          < ∑ _q ∈ Q, A.card := Finset.sum_lt_sum_of_nonempty hQne hall
        _ = Q.card * A.card := by simp
    rw [← Finset.mul_sum, ← hsum] at hlt
    have hge : Q.card * A.card ≤ d ^ 4 * A.card := Nat.mul_le_mul_right A.card hQcard
    omega
  obtain ⟨⟨⟨G0, G1⟩, ⟨G2, G3⟩⟩, hqQ, hA1card⟩ := hex_q
  obtain ⟨hq01, hq23⟩ := Finset.mem_product.mp hqQ
  obtain ⟨hG0C, hG1C⟩ := Finset.mem_product.mp hq01
  obtain ⟨hG2C, hG3C⟩ := Finset.mem_product.mp hq23
  let A1 := A.filter (fun L => tup L = ((G0, G1), (G2, G3)))
  let W0 := V0.filter (fun p => eval (fun i => p i) G0 = 0)
  let W1 := V1.filter (fun p => eval (fun i => p i) G1 = 0)
  let W2 := V2.filter (fun p => eval (fun i => p i) G2 = 0)
  let W3 := V3.filter (fun p => eval (fun i => p i) G3 = 0)
  have hA1r : ∀ L ∈ A1,
      (W0.filter (fun p => p ∈ L)).card = 1 ∧
      (W1.filter (fun p => p ∈ L)).card = 1 ∧
      (W2.filter (fun p => p ∈ L)).card = 1 ∧
      (W3.filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    obtain ⟨hLA, htup⟩ := Finset.mem_filter.mp hL
    have hG0eq : pickG (pickPt V0 L) = G0 := congrArg (fun x => x.1.1) htup
    have hG1eq : pickG (pickPt V1 L) = G1 := congrArg (fun x => x.1.2) htup
    have hG2eq : pickG (pickPt V2 L) = G2 := congrArg (fun x => x.2.1) htup
    have hG3eq : pickG (pickPt V3 L) = G3 := congrArg (fun x => x.2.2) htup
    have hpart : ∀ {V : Finset ℝ²} {G : MvPolynomial (Fin 2) ℝ},
        V ⊆ S → (V.filter (fun p => p ∈ L)).card = 1 → pickG (pickPt V L) = G →
        ((V.filter (fun p => eval (fun i => p i) G = 0)).filter (fun p => p ∈ L)).card = 1 := by
      intro V G hVS h1 hGeq
      have hpt := hpickPt_spec h1
      have hev : eval (fun i => (pickPt V L) i) G = 0 := by
        rw [← hGeq]; exact (hpickG_mem _ (hVS hpt.1)).2
      have hsub : (V.filter (fun p => eval (fun i => p i) G = 0)).filter (fun p => p ∈ L) ⊆
          V.filter (fun p => p ∈ L) := by
        intro p hp
        obtain ⟨hpV, hpL⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpV).1, hpL⟩
      have hle : ((V.filter (fun p => eval (fun i => p i) G = 0)).filter (fun p => p ∈ L)).card ≤ 1 := by
        rw [← h1]; exact Finset.card_le_card hsub
      have hpos : 0 < ((V.filter (fun p => eval (fun i => p i) G = 0)).filter (fun p => p ∈ L)).card :=
        Finset.card_pos.mpr ⟨pickPt V L, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpt.1, hev⟩, hpt.2⟩⟩
      omega
    exact ⟨hpart hV0 (hArain L hLA).2.1 hG0eq,
      hpart hV1 (hArain L hLA).2.2.1 hG1eq,
      hpart hV2 (hArain L hLA).2.2.2.1 hG2eq,
      hpart hV3 (hArain L hLA).2.2.2.2 hG3eq⟩
  let τ : ℝ := (ρ / (16 * (d : ℝ) ^ 4)) * (n : ℝ)
  have hτ : 0 ≤ τ := by positivity
  obtain ⟨U0, hU0W, U1, hU1W, U2, hU2W, U3, hU3W, B, hBA1, hBcard, hBr, hBdeg⟩ :=
    core_peeling hτ
      (hd01.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (hd02.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (hd03.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (hd12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (hd13.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (hd23.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      hA1r
  have hWsum_le : W0.card + W1.card + W2.card + W3.card ≤ 4 * n := by
    have h0 : W0.card ≤ n := le_trans (Finset.card_le_card ((Finset.filter_subset _ _).trans hV0)) hSn
    have h1 : W1.card ≤ n := le_trans (Finset.card_le_card ((Finset.filter_subset _ _).trans hV1)) hSn
    have h2 : W2.card ≤ n := le_trans (Finset.card_le_card ((Finset.filter_subset _ _).trans hV2)) hSn
    have h3 : W3.card ≤ n := le_trans (Finset.card_le_card ((Finset.filter_subset _ _).trans hV3)) hSn
    omega
  have hA1real : (ρ / ((d : ℝ) ^ 4)) * (n : ℝ) ^ 2 ≤ (A1.card : ℝ) := by
    have h1 : (A.card : ℝ) ≤ (d : ℝ) ^ 4 * (A1.card : ℝ) := by exact_mod_cast hA1card
    have hd4 : (0 : ℝ) < (d : ℝ) ^ 4 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hd4]
    linarith
  have hBfinal : (ρ / (2 * (d : ℝ) ^ 4)) * (n : ℝ) ^ 2 ≤ (B.card : ℝ) := by
    have hWreal : ((W0.card + W1.card + W2.card + W3.card : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
      exact_mod_cast hWsum_le
    have hsub : ((W0.card + W1.card + W2.card + W3.card : ℕ) : ℝ) * τ ≤
        (4 * (n : ℝ)) * τ := mul_le_mul_of_nonneg_right hWreal hτ
    have h4tau : (4 * (n : ℝ)) * τ = (ρ / (4 * (d : ℝ) ^ 4)) * (n : ℝ) ^ 2 := by
      dsimp only [τ]; ring
    have hd4 : (0 : ℝ) < (d : ℝ) ^ 4 := by positivity
    have hhalf : (ρ / (2 * (d : ℝ) ^ 4)) * (n : ℝ) ^ 2 ≤
        (ρ / ((d : ℝ) ^ 4)) * (n : ℝ) ^ 2 - (ρ / (4 * (d : ℝ) ^ 4)) * (n : ℝ) ^ 2 := by
      have h1 : ρ / ((d : ℝ) ^ 4) - ρ / (4 * (d : ℝ) ^ 4) = 3 * ρ / (4 * (d : ℝ) ^ 4) := by ring
      have h2 : ρ / (2 * (d : ℝ) ^ 4) = 2 * ρ / (4 * (d : ℝ) ^ 4) := by ring
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      have h3 : 2 * ρ / (4 * (d : ℝ) ^ 4) ≤ 3 * ρ / (4 * (d : ℝ) ^ 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      nlinarith
    linarith
  refine ⟨G0, hG0C, G1, hG1C, G2, hG2C, G3, hG3C,
    U0, hU0W.trans (Finset.filter_subset _ _),
    U1, hU1W.trans (Finset.filter_subset _ _),
    U2, hU2W.trans (Finset.filter_subset _ _),
    U3, hU3W.trans (Finset.filter_subset _ _),
    fun p hp => (Finset.mem_filter.mp (hU0W hp)).2,
    fun p hp => (Finset.mem_filter.mp (hU1W hp)).2,
    fun p hp => (Finset.mem_filter.mp (hU2W hp)).2,
    fun p hp => (Finset.mem_filter.mp (hU3W hp)).2,
    B, hBA1.trans (Finset.filter_subset _ _), hBfinal, hBr, hBdeg⟩

end ScratchR1H2R3H2R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2.H3 := ScratchR1H2R3H2R2.h3
