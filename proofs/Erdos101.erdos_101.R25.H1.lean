import OMAReductions.R_Erdos101_erdos_101_R25
import Mathlib.Tactic

/-!
# Proof of Erdos101.erdos_101.R25.H1

First-moment `Bool` 2-coloring expectation (`4 / 16 = 1 / 4`) partitions `S ⊆ ℝ²` into disjoint
parts `A0, B0` capturing at least `(1 / 4) * |B|` pointed `(1, 3)` four-point lines. Minimum-size
surplus peeling at rate `η / 8` then extracts `SA ⊆ A0`, `SB ⊆ B0`, and `B' ⊆ B` with
`(η / 8) * |S|² ≤ |B'|`, exact `(1, 3)` split on every `L ∈ B'`, and minimum degree
`≥ (η / 8) * |S|` on `SA ∪ SB`.
-/

namespace ProofErdos101R25H1

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma card_eq_four_iff {α : Type*} {S : Finset α} (hcard : S.card = 4) :
    ∃ a0 a1 a2 a3 : α, a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
      S = {a0, a1, a2, a3} := by
  obtain ⟨a0, S1, ha0, rfl, h1⟩ := Finset.card_eq_succ.mp hcard
  obtain ⟨a1, S2, ha1, rfl, h2⟩ := Finset.card_eq_succ.mp h1
  obtain ⟨a2, S3, ha2, rfl, h3⟩ := Finset.card_eq_succ.mp h2
  obtain ⟨a3, rfl⟩ := Finset.card_eq_one.mp h3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha0 ha1 ha2
  exact ⟨a0, a1, a2, a3, ha0.1, ha0.2.1, ha0.2.2, ha1.1, ha1.2, ha2, rfl⟩

private lemma count_pointed_two_colorings {Z F : Finset ℝ²} (hFZ : F ⊆ Z) (hFcard : F.card = 4) :
    4 * (Finset.univ.filter (fun c : {z // z ∈ Z} → Bool =>
      (F.filter (fun z => ∃ h : z ∈ Z, c ⟨z, h⟩ = false)).card = 1 ∧
      (F.filter (fun z => ∃ h : z ∈ Z, c ⟨z, h⟩ = true)).card = 3)).card =
      2 ^ Z.card := by
  obtain ⟨a0, a1, a2, a3, h01, h02, h03, h12, h13, h23, hFeq⟩ := card_eq_four_iff hFcard
  have ha0 : a0 ∈ Z := hFZ (by rw [hFeq]; simp)
  have ha1 : a1 ∈ Z := hFZ (by rw [hFeq]; simp)
  have ha2 : a2 ∈ Z := hFZ (by rw [hFeq]; simp)
  have ha3 : a3 ∈ Z := hFZ (by rw [hFeq]; simp)
  let e : ({z // z ∈ Z} → Bool) ≃ (Fin 4 → Bool) × ({z // z ∈ Z \ F} → Bool) :=
    { toFun := fun c =>
        (fun k => match k with
          | ⟨0, _⟩ => c ⟨a0, ha0⟩
          | ⟨1, _⟩ => c ⟨a1, ha1⟩
          | ⟨2, _⟩ => c ⟨a2, ha2⟩
          | ⟨3, _⟩ => c ⟨a3, ha3⟩,
         fun x => c ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
      invFun := fun fg x =>
        if h0 : x.1 = a0 then fg.1 0
        else if h1 : x.1 = a1 then fg.1 1
        else if h2 : x.1 = a2 then fg.1 2
        else if h3 : x.1 = a3 then fg.1 3
        else fg.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by
          rw [hFeq]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h0, h1, h2, h3⟩⟩⟩
      left_inv := fun c => by
        funext ⟨x, hx⟩
        by_cases h0 : x = a0
        · subst h0; simp
        · by_cases h1 : x = a1
          · subst h1; simp [h0]
          · by_cases h2 : x = a2
            · subst h2; simp [h0, h1]
            · by_cases h3 : x = a3
              · subst h3; simp [h0, h1, h2]
              · simp [h0, h1, h2, h3]
      right_inv := fun ⟨f, g⟩ => by
        ext k
        · fin_cases k
          · simp
          · simp [h01.symm]
          · simp [h02.symm, h12.symm]
          · simp [h03.symm, h13.symm, h23.symm]
        · obtain ⟨x, hx⟩ := k
          have hxnotF : x ∉ F := (Finset.mem_sdiff.mp hx).2
          rw [hFeq] at hxnotF
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnotF
          simp [hxnotF.1, hxnotF.2.1, hxnotF.2.2.1, hxnotF.2.2.2] }
  let Pt4 : Finset (Fin 4 → Bool) := Finset.univ.filter (fun f =>
    (Finset.univ.filter (fun k : Fin 4 => f k = false)).card = 1 ∧
    (Finset.univ.filter (fun k : Fin 4 => f k = true)).card = 3)
  have hPt4_card : Pt4.card = 4 := by decide
  let GoodC : Finset ({z // z ∈ Z} → Bool) :=
    Finset.univ.filter (fun c =>
      (F.filter (fun z => ∃ h : z ∈ Z, c ⟨z, h⟩ = false)).card = 1 ∧
      (F.filter (fun z => ∃ h : z ∈ Z, c ⟨z, h⟩ = true)).card = 3)
  have hiff : ∀ c : {z // z ∈ Z} → Bool,
      c ∈ GoodC ↔ e c ∈ Pt4 ×ˢ (Finset.univ : Finset ({z // z ∈ Z \ F} → Bool)) := by
    intro c
    simp only [GoodC, Pt4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      and_true]
    let f : Fin 4 → Bool := (e c).1
    have hcard_eq : ∀ b : Bool,
        (F.filter (fun z => ∃ h : z ∈ Z, c ⟨z, h⟩ = b)).card =
          (Finset.univ.filter (fun k : Fin 4 => f k = b)).card := by
      intro b
      let φ : Fin 4 → ℝ² := fun k => match k with
        | ⟨0, _⟩ => a0
        | ⟨1, _⟩ => a1
        | ⟨2, _⟩ => a2
        | ⟨3, _⟩ => a3
      have hφ_inj : Function.Injective φ := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp [φ, h01, h02, h03, h12, h13, h23,
          h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] at hxy ⊢
      have himg : (Finset.univ.filter (fun k : Fin 4 => f k = b)).image φ =
          F.filter (fun z => ∃ h : z ∈ Z, c ⟨z, h⟩ = b) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, rfl⟩
          fin_cases k
          · exact ⟨by rw [hFeq]; simp [φ], ha0, hk⟩
          · exact ⟨by rw [hFeq]; simp [φ], ha1, hk⟩
          · exact ⟨by rw [hFeq]; simp [φ], ha2, hk⟩
          · exact ⟨by rw [hFeq]; simp [φ], ha3, hk⟩
        · rintro ⟨hzF, hzZ, hcb⟩
          rw [hFeq] at hzF
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
          rcases hzF with rfl | rfl | rfl | rfl
          · exact ⟨0, hcb, rfl⟩
          · exact ⟨1, hcb, rfl⟩
          · exact ⟨2, hcb, rfl⟩
          · exact ⟨3, hcb, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hφ_inj]
    change ((F.filter (fun z => ∃ h : z ∈ Z, c ⟨z, h⟩ = false)).card = 1 ∧
        (F.filter (fun z => ∃ h : z ∈ Z, c ⟨z, h⟩ = true)).card = 3) ↔
      ((Finset.univ.filter (fun k : Fin 4 => f k = false)).card = 1 ∧
        (Finset.univ.filter (fun k : Fin 4 => f k = true)).card = 3)
    rw [hcard_eq false, hcard_eq true]
  have himg_eq : GoodC.image e = Pt4 ×ˢ (Finset.univ : Finset ({z // z ∈ Z \ F} → Bool)) := by
    ext p
    simp only [Finset.mem_image]
    exact ⟨fun ⟨c, hc, hp⟩ => hp ▸ (hiff c).mp hc,
      fun hp => ⟨e.symm p, (hiff (e.symm p)).mpr (by simpa using hp), e.apply_symm_apply p⟩⟩
  have hGood_card : GoodC.card = 4 * 2 ^ (Z.card - 4) := by
    have h1 := Finset.card_image_of_injective GoodC e.injective
    rw [← h1, himg_eq, Finset.card_product, hPt4_card, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, Finset.card_sdiff_of_subset hFZ, hFcard]
  have h4le : 4 ≤ Z.card := hFcard ▸ Finset.card_le_card hFZ
  change 4 * GoodC.card = 2 ^ Z.card
  rw [hGood_card]
  calc
    4 * (4 * 2 ^ (Z.card - 4)) = 2 ^ 4 * 2 ^ (Z.card - 4) := by ring
    _ = 2 ^ (4 + (Z.card - 4)) := by rw [pow_add]
    _ = 2 ^ Z.card := by rw [Nat.add_sub_of_le h4le]

private lemma exists_pointed_bipartition {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB4 : ∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4) :
    ∃ (A0 B0 : Finset ℝ²) (B_pt : Finset (AffineSubspace ℝ ℝ²)),
      A0 ⊆ S ∧ B0 ⊆ S ∧ Disjoint A0 B0 ∧ A0 ∪ B0 = S ∧ B_pt ⊆ B ∧
      B.card ≤ 4 * B_pt.card ∧
      ∀ L ∈ B_pt,
        (A0.filter (fun p => p ∈ L)).card = 1 ∧
        (B0.filter (fun p => p ∈ L)).card = 3 := by
  let Colors := Finset.univ (α := {p // p ∈ S} → Bool)
  let IsPt : ({p // p ∈ S} → Bool) → AffineSubspace ℝ ℝ² → Prop := fun c L =>
    ((S.filter (fun p => p ∈ L)).filter (fun p => ∃ h : p ∈ S, c ⟨p, h⟩ = false)).card = 1 ∧
    ((S.filter (fun p => p ∈ L)).filter (fun p => ∃ h : p ∈ S, c ⟨p, h⟩ = true)).card = 3
  have hdouble : (∑ c ∈ Colors, (B.filter (IsPt c)).card) =
      ∑ L ∈ B, (Colors.filter (fun c => IsPt c L)).card := by
    have hb := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Colors) (t := B) (r := IsPt)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hb
    convert hb
  have hsum : 4 * (∑ c ∈ Colors, (B.filter (IsPt c)).card) = 2 ^ S.card * B.card := by
    rw [hdouble, Finset.mul_sum]
    calc
      ∑ L ∈ B, 4 * (Colors.filter (fun c => IsPt c L)).card
          = ∑ _L ∈ B, (2 ^ S.card) := by
            refine Finset.sum_congr rfl fun L hL =>
              count_pointed_two_colorings (Finset.filter_subset _ S) (hB4 L hL)
      _ = B.card * (2 ^ S.card) := by simp
      _ = 2 ^ S.card * B.card := by ring
  have hColors_card : Colors.card = 2 ^ S.card := by simp [Colors, Fintype.card_bool]
  have hColors_ne : Colors.Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  have hex : ∃ c ∈ Colors, B.card ≤ 4 * (B.filter (IsPt c)).card := by
    by_contra! hall
    have hlt : ∑ c ∈ Colors, (4 * (B.filter (IsPt c)).card) < ∑ _c ∈ Colors, B.card :=
      Finset.sum_lt_sum_of_nonempty hColors_ne hall
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hColors_card, hsum] at hlt
    omega
  obtain ⟨c, _, hc_card⟩ := hex
  let A0 : Finset ℝ² := S.filter (fun p => ∃ h : p ∈ S, c ⟨p, h⟩ = false)
  let B0 : Finset ℝ² := S.filter (fun p => ∃ h : p ∈ S, c ⟨p, h⟩ = true)
  have hA0_sub : A0 ⊆ S := Finset.filter_subset ..
  have hB0_sub : B0 ⊆ S := Finset.filter_subset ..
  have hdisj : Disjoint A0 B0 := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    obtain ⟨_, _, hf⟩ := Finset.mem_filter.mp hpA
    obtain ⟨_, _, ht⟩ := Finset.mem_filter.mp hpB
    exact Bool.false_ne_true (hf.symm.trans ht)
  have hunion : A0 ∪ B0 = S := by
    ext p
    simp only [A0, B0, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      cases hc : c ⟨p, hp⟩
      · exact Or.inl ⟨hp, hp, hc⟩
      · exact Or.inr ⟨hp, hp, hc⟩
  refine ⟨A0, B0, B.filter (IsPt c), hA0_sub, hB0_sub, hdisj, hunion,
    Finset.filter_subset .., hc_card, ?_⟩
  intro L hL
  obtain ⟨_, hpt⟩ := Finset.mem_filter.mp hL
  have hA_eq : A0.filter (fun p => p ∈ L) =
      (S.filter (fun p => p ∈ L)).filter (fun p => ∃ h : p ∈ S, c ⟨p, h⟩ = false) := by
    ext p; simp only [A0, Finset.mem_filter]; tauto
  have hB_eq : B0.filter (fun p => p ∈ L) =
      (S.filter (fun p => p ∈ L)).filter (fun p => ∃ h : p ∈ S, c ⟨p, h⟩ = true) := by
    ext p; simp only [B0, Finset.mem_filter]; tauto
  rw [hA_eq, hB_eq]
  exact hpt

private lemma peel_pointed_core {S A0 B0 : Finset ℝ²} {B_pt : Finset (AffineSubspace ℝ ℝ²)}
    {δ : ℝ} (hδ : 0 < δ) (hunion : A0 ∪ B0 = S)
    (hpt : ∀ L ∈ B_pt,
      (A0.filter (fun p => p ∈ L)).card = 1 ∧
      (B0.filter (fun p => p ∈ L)).card = 3)
    (hdense : 2 * δ * (S.card : ℝ) ^ 2 ≤ B_pt.card) :
    ∃ (SA SB : Finset ℝ²) (B' : Finset (AffineSubspace ℝ ℝ²)),
      SA ⊆ A0 ∧ SB ⊆ B0 ∧ B' ⊆ B_pt ∧
      δ * (S.card : ℝ) ^ 2 ≤ B'.card ∧
      (∀ L ∈ B',
        (SA.filter (fun p => p ∈ L)).card = 1 ∧
        (SB.filter (fun p => p ∈ L)).card = 3) ∧
      ∀ p ∈ SA ∪ SB,
        δ * (S.card : ℝ) ≤ (B'.filter (fun L => p ∈ L)).card := by
  let Bof : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) := fun W =>
    B_pt.filter (fun L => S.filter (fun p => p ∈ L) ⊆ W)
  let valid : Finset (Finset ℝ²) := (Finset.powerset S).filter (fun W =>
    δ * (S.card : ℝ) ^ 2 + (W.card : ℝ) * (δ * (S.card : ℝ)) ≤ (Bof W).card)
  have hBof_S : Bof S = B_pt := by
    ext L
    simp only [Bof, Finset.mem_filter, and_iff_left_iff_imp]
    exact fun _ => Finset.filter_subset _ S
  have hS_valid : S ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
    rw [hBof_S]; linarith
  obtain ⟨W, hWmem, hWmin⟩ := Finset.exists_min_image valid Finset.card ⟨S, hS_valid⟩
  obtain ⟨hWS_pow, hWfeas⟩ := Finset.mem_filter.mp hWmem
  have hWS : W ⊆ S := Finset.mem_powerset.mp hWS_pow
  have hW_union : (A0 ∩ W) ∪ (B0 ∩ W) = W := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro hpW
      have hpS : p ∈ A0 ∪ B0 := hunion ▸ hWS hpW
      rcases Finset.mem_union.mp hpS with hA | hB
      · exact Or.inl ⟨hA, hpW⟩
      · exact Or.inr ⟨hB, hpW⟩
  refine ⟨A0 ∩ W, B0 ∩ W, Bof W, Finset.inter_subset_left, Finset.inter_subset_left,
    Finset.filter_subset .., ?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ (W.card : ℝ) * (δ * (S.card : ℝ)) := by positivity
    linarith
  · intro L hL
    obtain ⟨hL0, hLW⟩ := Finset.mem_filter.mp hL
    have hA_sub : A0 ⊆ S := hunion ▸ Finset.subset_union_left
    have hB_sub : B0 ⊆ S := hunion ▸ Finset.subset_union_right
    have hA_eq : (A0 ∩ W).filter (fun p => p ∈ L) = A0.filter (fun p => p ∈ L) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun ⟨⟨hpA, _⟩, hpL⟩ => ⟨hpA, hpL⟩,
        fun ⟨hpA, hpL⟩ => ⟨⟨hpA, hLW (Finset.mem_filter.mpr ⟨hA_sub hpA, hpL⟩)⟩, hpL⟩⟩
    have hB_eq : (B0 ∩ W).filter (fun p => p ∈ L) = B0.filter (fun p => p ∈ L) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun ⟨⟨hpB, _⟩, hpL⟩ => ⟨hpB, hpL⟩,
        fun ⟨hpB, hpL⟩ => ⟨⟨hpB, hLW (Finset.mem_filter.mpr ⟨hB_sub hpB, hpL⟩)⟩, hpL⟩⟩
    rw [hA_eq, hB_eq]
    exact hpt L hL0
  · intro p hp
    rw [hW_union] at hp
    let W' := W.erase p
    have hW'S : W' ⊆ S := (Finset.erase_subset p W).trans hWS
    have hW'card : W'.card + 1 = W.card := Finset.card_erase_add_one hp
    have hW'not : W' ∉ valid := by
      intro hmem
      have := hWmin W' hmem
      omega
    have hW'lt : ((Bof W').card : ℝ) <
        δ * (S.card : ℝ) ^ 2 + (W'.card : ℝ) * (δ * (S.card : ℝ)) :=
      lt_of_not_ge fun hge => hW'not (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW'S, hge⟩)
    let Bhit := (Bof W).filter (fun L => p ∈ L)
    let Bmiss := (Bof W).filter (fun L => p ∉ L)
    have hmiss_sub : Bmiss ⊆ Bof W' := by
      intro L hL
      obtain ⟨hLW, hnot⟩ := Finset.mem_filter.mp hL
      obtain ⟨hL0, hsubW⟩ := Finset.mem_filter.mp hLW
      refine Finset.mem_filter.mpr ⟨hL0, fun z hz => Finset.mem_erase.mpr ⟨?_, hsubW hz⟩⟩
      rintro rfl
      exact hnot (Finset.mem_filter.mp hz).2
    have hsplit : (Bof W).card = Bhit.card + Bmiss.card := by
      have hd : Disjoint Bhit Bmiss := by
        rw [Finset.disjoint_left]
        intro L h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hun : Bhit ∪ Bmiss = Bof W := by
        ext L
        simp only [Bhit, Bmiss, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← hun, Finset.card_union_of_disjoint hd]
    have hmiss_le : Bmiss.card ≤ (Bof W').card := Finset.card_le_card hmiss_sub
    have hcard_le : ((Bof W).card : ℝ) ≤ (Bhit.card : ℝ) + ((Bof W').card : ℝ) := by
      exact_mod_cast (show (Bof W).card ≤ Bhit.card + (Bof W').card by omega)
    have hW'real : (W'.card : ℝ) + 1 = (W.card : ℝ) := by exact_mod_cast hW'card
    change δ * (S.card : ℝ) ≤ (Bhit.card : ℝ)
    nlinarith

theorem prove_h1 : OMA.R_Erdos101_erdos_101_R25.H1 := by
  intro S B η hη hB4 hge
  let δ : ℝ := η / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A0, B0, B_pt, hA0S, hB0S, hdisj0, hunion0, hBptB, hBpt_card, hBpt_13⟩ :=
    exists_pointed_bipartition hB4
  have hBpt_dense : 2 * δ * (S.card : ℝ) ^ 2 ≤ B_pt.card := by
    have hnat : (B.card : ℝ) ≤ (4 * B_pt.card : ℝ) := by exact_mod_cast hBpt_card
    dsimp [δ]
    linarith
  obtain ⟨SA, SB, B', hL0, hR0, hB'0, hB'dense, hB'13, hB'deg⟩ :=
    peel_pointed_core hδ hunion0 hBpt_13 hBpt_dense
  exact ⟨SA, SB, B', hL0.trans hA0S, hR0.trans hB0S, hdisj0.mono hL0 hR0,
    hB'0.trans hBptB, hB'dense, hB'13, hB'deg⟩

end ProofErdos101R25H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R25.H1 :=
  ProofErdos101R25H1.prove_h1
