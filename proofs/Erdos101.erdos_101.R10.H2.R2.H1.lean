import OMAReductions.R_Erdos101_erdos_101_R10_H2_R2
import Mathlib.Tactic

/-!
# Proof of Erdos101.erdos_101.R10.H2.R2.H1

First-moment `Fin 4` vertex-coloring expectation (`24 / 256 = 3 / 32`) partitions `U` on `S² \ {N}`
into four pairwise-disjoint parts `A0, A1, A2, A3` capturing at least `(3 / 32) * |C|` rainbow
North-Pole circles. Minimum-cardinality surplus peeling (`ρ = 3 * η / 64`) then extracts
`U0, U1, U2, U3` and `C' ⊆ C` with `ρ * |U|² ≤ |C'|` and minimum degree `≥ ρ * |U|`.
-/

namespace ProofErdos101R10H2R2H1

open Finset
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

private lemma count_rainbow_colorings {U S : Finset (Fin 3 → ℝ)} (hSU : S ⊆ U) (hScard : S.card = 4) :
    32 * (Finset.univ.filter (fun c : {u // u ∈ U} → Fin 4 =>
      ∀ j : Fin 4, (S.filter (fun u => ∃ h : u ∈ U, c ⟨u, h⟩ = j)).card = 1)).card =
      3 * 4 ^ U.card := by
  obtain ⟨a0, a1, a2, a3, h01, h02, h03, h12, h13, h23, hSeq⟩ := card_eq_four_iff hScard
  have ha0 : a0 ∈ U := hSU (by rw [hSeq]; simp)
  have ha1 : a1 ∈ U := hSU (by rw [hSeq]; simp)
  have ha2 : a2 ∈ U := hSU (by rw [hSeq]; simp)
  have ha3 : a3 ∈ U := hSU (by rw [hSeq]; simp)
  let e : ({u // u ∈ U} → Fin 4) ≃ (Fin 4 → Fin 4) × ({u // u ∈ U \ S} → Fin 4) :=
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
          rw [hSeq]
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
          have hxnotS : x ∉ S := (Finset.mem_sdiff.mp hx).2
          rw [hSeq] at hxnotS
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnotS
          simp [hxnotS.1, hxnotS.2.1, hxnotS.2.2.1, hxnotS.2.2.2] }
  let Bij4 : Finset (Fin 4 → Fin 4) := Finset.univ.filter Function.Bijective
  have hBij4_card : Bij4.card = 24 := by decide
  let GoodC : Finset ({u // u ∈ U} → Fin 4) :=
    Finset.univ.filter (fun c =>
      ∀ j : Fin 4, (S.filter (fun u => ∃ h : u ∈ U, c ⟨u, h⟩ = j)).card = 1)
  have hiff : ∀ c : {u // u ∈ U} → Fin 4,
      c ∈ GoodC ↔ e c ∈ Bij4 ×ˢ (Finset.univ : Finset ({u // u ∈ U \ S} → Fin 4)) := by
    intro c
    simp only [GoodC, Bij4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      and_true]
    let f : Fin 4 → Fin 4 := (e c).1
    have hcard_eq : ∀ j : Fin 4,
        (S.filter (fun u => ∃ h : u ∈ U, c ⟨u, h⟩ = j)).card =
          (Finset.univ.filter (fun k : Fin 4 => f k = j)).card := by
      intro j
      let φ : Fin 4 → (Fin 3 → ℝ) := fun k => match k with
        | ⟨0, _⟩ => a0
        | ⟨1, _⟩ => a1
        | ⟨2, _⟩ => a2
        | ⟨3, _⟩ => a3
      have hφ_inj : Function.Injective φ := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp [φ, h01, h02, h03, h12, h13, h23,
          h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] at hxy ⊢
      have himg : (Finset.univ.filter (fun k : Fin 4 => f k = j)).image φ =
          S.filter (fun u => ∃ h : u ∈ U, c ⟨u, h⟩ = j) := by
        ext u
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, rfl⟩
          fin_cases k
          · exact ⟨by rw [hSeq]; simp [φ], ha0, hk⟩
          · exact ⟨by rw [hSeq]; simp [φ], ha1, hk⟩
          · exact ⟨by rw [hSeq]; simp [φ], ha2, hk⟩
          · exact ⟨by rw [hSeq]; simp [φ], ha3, hk⟩
        · rintro ⟨huS, huU, hcj⟩
          rw [hSeq] at huS
          simp only [Finset.mem_insert, Finset.mem_singleton] at huS
          rcases huS with rfl | rfl | rfl | rfl
          · exact ⟨0, hcj, rfl⟩
          · exact ⟨1, hcj, rfl⟩
          · exact ⟨2, hcj, rfl⟩
          · exact ⟨3, hcj, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hφ_inj]
    constructor
    · intro hall
      have hsurj : Function.Surjective f := by
        intro j
        have hc1 : (Finset.univ.filter (fun k : Fin 4 => f k = j)).card = 1 := by
          rw [← hcard_eq j]; exact hall j
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc1
        have hkm : k ∈ Finset.univ.filter (fun k : Fin 4 => f k = j) := by
          rw [hk]; exact Finset.mem_singleton_self k
        exact ⟨k, (Finset.mem_filter.mp hkm).2⟩
      exact ⟨(Finite.injective_iff_surjective).mpr hsurj, hsurj⟩
    · intro hbij j
      rw [hcard_eq j]
      obtain ⟨k, hk⟩ := hbij.2 j
      have hflt : Finset.univ.filter (fun x : Fin 4 => f x = j) = {k} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hx => hbij.1 (hx.trans hk.symm), fun hx => hx ▸ hk⟩
      rw [hflt, Finset.card_singleton]
  have himg_eq : GoodC.image e = Bij4 ×ˢ (Finset.univ : Finset ({u // u ∈ U \ S} → Fin 4)) := by
    ext p
    simp only [Finset.mem_image]
    exact ⟨fun ⟨c, hc, hp⟩ => hp ▸ (hiff c).mp hc,
      fun hp => ⟨e.symm p, (hiff (e.symm p)).mpr (by simpa using hp), e.apply_symm_apply p⟩⟩
  have hGood_card : GoodC.card = 24 * 4 ^ (U.card - 4) := by
    have h1 := Finset.card_image_of_injective GoodC e.injective
    rw [← h1, himg_eq, Finset.card_product, hBij4_card, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset hSU, hScard]
  have h4le : 4 ≤ U.card := hScard ▸ Finset.card_le_card hSU
  change 32 * GoodC.card = 3 * 4 ^ U.card
  rw [hGood_card]
  calc
    32 * (24 * 4 ^ (U.card - 4)) = 3 * (4 ^ 4 * 4 ^ (U.card - 4)) := by ring
    _ = 3 * 4 ^ (4 + (U.card - 4)) := by rw [pow_add]
    _ = 3 * 4 ^ U.card := by rw [Nat.add_sub_of_le h4le]

private lemma exists_rainbow_four_web {U C : Finset (Fin 3 → ℝ)}
    (hC : ∀ n ∈ C, (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) :
    ∃ A0 A1 A2 A3 Crb : Finset (Fin 3 → ℝ),
      A0 ⊆ U ∧ A1 ⊆ U ∧ A2 ⊆ U ∧ A3 ⊆ U ∧ Crb ⊆ C ∧
      Disjoint A0 A1 ∧ Disjoint A0 A2 ∧ Disjoint A0 A3 ∧
      Disjoint A1 A2 ∧ Disjoint A1 A3 ∧ Disjoint A2 A3 ∧
      3 * C.card ≤ 32 * Crb.card ∧
      ∀ n ∈ Crb,
        (A0.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
        (A1.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
        (A2.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
        (A3.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 := by
  let Colors := Finset.univ (α := {u // u ∈ U} → Fin 4)
  let IsRb : ({u // u ∈ U} → Fin 4) → (Fin 3 → ℝ) → Prop := fun c n =>
    ∀ j : Fin 4, ((U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).filter
      (fun u => ∃ h : u ∈ U, c ⟨u, h⟩ = j)).card = 1
  have hdouble : (∑ c ∈ Colors, (C.filter (IsRb c)).card) =
      ∑ n ∈ C, (Colors.filter (fun c => IsRb c n)).card := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := Colors) (t := C) (r := IsRb)
  have hsum : 32 * (∑ c ∈ Colors, (C.filter (IsRb c)).card) = 3 * 4 ^ U.card * C.card := by
    rw [hdouble, Finset.mul_sum]
    calc
      ∑ n ∈ C, 32 * (Colors.filter (fun c => IsRb c n)).card
          = ∑ _n ∈ C, (3 * 4 ^ U.card) := by
            refine Finset.sum_congr rfl fun n hn =>
              count_rainbow_colorings (Finset.filter_subset ..) (hC n hn)
      _ = C.card * (3 * 4 ^ U.card) := by simp
      _ = 3 * 4 ^ U.card * C.card := by ring
  have hColors_card : Colors.card = 4 ^ U.card := by simp [Colors, Fintype.card_fin]
  have hColors_ne : Colors.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  have hex : ∃ c ∈ Colors, 3 * C.card ≤ 32 * (C.filter (IsRb c)).card := by
    by_contra! hall
    have hlt : ∑ c ∈ Colors, (32 * (C.filter (IsRb c)).card) < ∑ _c ∈ Colors, (3 * C.card) :=
      Finset.sum_lt_sum_of_nonempty hColors_ne hall
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hColors_card, hsum] at hlt
    have hring : 3 * 4 ^ U.card * C.card = 4 ^ U.card * (3 * C.card) := by ring
    omega
  obtain ⟨c, _, hc_card⟩ := hex
  let part : Fin 4 → Finset (Fin 3 → ℝ) := fun j => U.filter (fun u => ∃ h : u ∈ U, c ⟨u, h⟩ = j)
  have hpart_sub : ∀ j, part j ⊆ U := fun _ => Finset.filter_subset ..
  have hpart_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (part i) (part j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro u hui huj
    obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp hui
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp huj
    exact hij (hc1.symm.trans hc2)
  have hflt_eq : ∀ (j : Fin 4) (n : Fin 3 → ℝ),
      (part j).filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) =
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).filter
          (fun u => ∃ h : u ∈ U, c ⟨u, h⟩ = j) := by
    intro j n
    ext u
    simp only [part, Finset.mem_filter]
    tauto
  refine ⟨part 0, part 1, part 2, part 3, C.filter (IsRb c),
    hpart_sub 0, hpart_sub 1, hpart_sub 2, hpart_sub 3, Finset.filter_subset ..,
    hpart_disj 0 1 (by decide), hpart_disj 0 2 (by decide), hpart_disj 0 3 (by decide),
    hpart_disj 1 2 (by decide), hpart_disj 1 3 (by decide), hpart_disj 2 3 (by decide),
    hc_card, ?_⟩
  intro n hn
  have hrb := (Finset.mem_filter.mp hn).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hflt_eq 0 n]; exact hrb 0
  · rw [hflt_eq 1 n]; exact hrb 1
  · rw [hflt_eq 2 n]; exact hrb 2
  · rw [hflt_eq 3 n]; exact hrb 3

private lemma peel_four_web {U A0 A1 A2 A3 Crb : Finset (Fin 3 → ℝ)} {ρ : ℝ} (hρ : 0 < ρ)
    (h0U : A0 ⊆ U) (h1U : A1 ⊆ U) (h2U : A2 ⊆ U) (h3U : A3 ⊆ U)
    (hCrb : ∀ n ∈ Crb,
      (A0.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
      (A1.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
      (A2.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
      (A3.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1)
    (hdense : 2 * ρ * (U.card : ℝ) ^ 2 ≤ Crb.card) :
    ∃ B0 B1 B2 B3 C' : Finset (Fin 3 → ℝ),
      B0 ⊆ A0 ∧ B1 ⊆ A1 ∧ B2 ⊆ A2 ∧ B3 ⊆ A3 ∧ C' ⊆ Crb ∧
      ρ * (U.card : ℝ) ^ 2 ≤ C'.card ∧
      (∀ n ∈ C',
        (B0.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
        (B1.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
        (B2.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
        (B3.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1) ∧
      ∀ u ∈ B0 ∪ B1 ∪ B2 ∪ B3,
        ρ * (U.card : ℝ) ≤
          (C'.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card := by
  let W0 : Finset (Fin 3 → ℝ) := A0 ∪ A1 ∪ A2 ∪ A3
  have hW0_sub : W0 ⊆ U := by
    intro u hu
    simp only [W0, Finset.mem_union] at hu
    rcases hu with ((hu | hu) | hu) | hu
    · exact h0U hu
    · exact h1U hu
    · exact h2U hu
    · exact h3U hu
  let Cof : Finset (Fin 3 → ℝ) → Finset (Fin 3 → ℝ) := fun B =>
    Crb.filter (fun n =>
      ((A0 ∩ B).filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
      ((A1 ∩ B).filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
      ((A2 ∩ B).filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1 ∧
      ((A3 ∩ B).filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 1)
  let valid : Finset (Finset (Fin 3 → ℝ)) := (Finset.powerset W0).filter (fun B =>
    ρ * (U.card : ℝ) ^ 2 + (B.card : ℝ) * (ρ * (U.card : ℝ)) ≤ (Cof B).card)
  have hCof_W0 : Cof W0 = Crb := by
    ext n
    simp only [Cof, Finset.mem_filter, and_iff_left_iff_imp]
    intro hn
    have h0 : A0 ∩ W0 = A0 := Finset.inter_eq_left.mpr (by intro u hu; simp [W0, hu])
    have h1 : A1 ∩ W0 = A1 := Finset.inter_eq_left.mpr (by intro u hu; simp [W0, hu])
    have h2 : A2 ∩ W0 = A2 := Finset.inter_eq_left.mpr (by intro u hu; simp [W0, hu])
    have h3 : A3 ∩ W0 = A3 := Finset.inter_eq_left.mpr (by intro u hu; simp [W0, hu])
    rw [h0, h1, h2, h3]
    exact hCrb n hn
  have hW0_valid : W0 ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
    rw [hCof_W0]
    have hle : (W0.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card hW0_sub
    have hterm : (W0.card : ℝ) * (ρ * (U.card : ℝ)) ≤ ρ * (U.card : ℝ) ^ 2 := by
      have hnonneg : 0 ≤ ρ * (U.card : ℝ) := by positivity
      calc
        (W0.card : ℝ) * (ρ * (U.card : ℝ)) ≤ (U.card : ℝ) * (ρ * (U.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hle hnonneg
        _ = ρ * (U.card : ℝ) ^ 2 := by ring
    linarith
  obtain ⟨B, hBmem, hBmin⟩ := Finset.exists_min_image valid Finset.card ⟨W0, hW0_valid⟩
  obtain ⟨hBW0_pow, hBfeas⟩ := Finset.mem_filter.mp hBmem
  have hBW0 : B ⊆ W0 := Finset.mem_powerset.mp hBW0_pow
  have hB_union : (A0 ∩ B) ∪ (A1 ∩ B) ∪ (A2 ∩ B) ∪ (A3 ∩ B) = B := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
    · intro huB
      have huW := hBW0 huB
      simp only [W0, Finset.mem_union] at huW
      rcases huW with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl ⟨h, huB⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h, huB⟩))
      · exact Or.inl (Or.inr ⟨h, huB⟩)
      · exact Or.inr ⟨h, huB⟩
  refine ⟨A0 ∩ B, A1 ∩ B, A2 ∩ B, A3 ∩ B, Cof B,
    Finset.inter_subset_left, Finset.inter_subset_left,
    Finset.inter_subset_left, Finset.inter_subset_left,
    Finset.filter_subset .., ?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ (B.card : ℝ) * (ρ * (U.card : ℝ)) := by positivity
    linarith
  · intro n hn
    exact (Finset.mem_filter.mp hn).2
  · intro u hu
    rw [hB_union] at hu
    let B' := B.erase u
    have hB'W0 : B' ⊆ W0 := (Finset.erase_subset u B).trans hBW0
    have hB'card : B'.card + 1 = B.card := Finset.card_erase_add_one hu
    have hB'not : B' ∉ valid := by
      intro hmem
      have := hBmin B' hmem
      omega
    have hB'lt : ((Cof B').card : ℝ) <
        ρ * (U.card : ℝ) ^ 2 + (B'.card : ℝ) * (ρ * (U.card : ℝ)) :=
      lt_of_not_ge fun hge => hB'not (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'W0, hge⟩)
    let Chit := (Cof B).filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
    let Cmiss := (Cof B).filter (fun n => ¬ n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
    have hmiss_sub : Cmiss ⊆ Cof B' := by
      intro n hn
      obtain ⟨hnB, hnmiss⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnrb, hc0, hc1, hc2, hc3⟩ := Finset.mem_filter.mp hnB
      have hsame : ∀ X : Finset (Fin 3 → ℝ),
          (X ∩ B').filter (fun b => n 0 * b 0 + n 1 * b 1 + n 2 * (1 - b 2) = 0) =
            (X ∩ B).filter (fun b => n 0 * b 0 + n 1 * b 1 + n 2 * (1 - b 2) = 0) := by
        intro X
        ext b
        simp only [B', Finset.mem_filter, Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hbX, _, hbB⟩, hnb⟩
          exact ⟨⟨hbX, hbB⟩, hnb⟩
        · rintro ⟨⟨hbX, hbB⟩, hnb⟩
          refine ⟨⟨hbX, ?_, hbB⟩, hnb⟩
          rintro rfl
          exact hnmiss hnb
      refine Finset.mem_filter.mpr ⟨hnrb, ?_, ?_, ?_, ?_⟩
      · rw [hsame A0]; exact hc0
      · rw [hsame A1]; exact hc1
      · rw [hsame A2]; exact hc2
      · rw [hsame A3]; exact hc3
    have hsplit : (Cof B).card = Chit.card + Cmiss.card := by
      have hd : Disjoint Chit Cmiss := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu' : Chit ∪ Cmiss = Cof B := by
        ext n
        simp only [Chit, Cmiss, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← hu', Finset.card_union_of_disjoint hd]
    have hmiss_le : Cmiss.card ≤ (Cof B').card := Finset.card_le_card hmiss_sub
    have hcard_le : ((Cof B).card : ℝ) ≤ (Chit.card : ℝ) + ((Cof B').card : ℝ) := by
      exact_mod_cast (show (Cof B).card ≤ Chit.card + (Cof B').card by omega)
    have hB'real : (B'.card : ℝ) + 1 = (B.card : ℝ) := by exact_mod_cast hB'card
    nlinarith

theorem prove_h1 : OMA.R_Erdos101_erdos_101_R10_H2_R2.H1 := by
  intro η hη
  let ρ : ℝ := 3 * η / 64
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨ρ, hρ, fun U C hC4 hCdense => ?_⟩
  obtain ⟨A0, A1, A2, A3, Crb, h0U, h1U, h2U, h3U, hCrbC,
    hd01, hd02, hd03, hd12, hd13, hd23, hCrb_card, hCrb_rb⟩ := exists_rainbow_four_web hC4
  have hCrb_dense : 2 * ρ * (U.card : ℝ) ^ 2 ≤ Crb.card := by
    have hnat : (3 * C.card : ℝ) ≤ (32 * Crb.card : ℝ) := by exact_mod_cast hCrb_card
    dsimp [ρ]
    linarith
  obtain ⟨B0, B1, B2, B3, C', hB0, hB1, hB2, hB3, hC'rb, hC'dense, hC'rb_inc, hC'deg⟩ :=
    peel_four_web hρ h0U h1U h2U h3U hCrb_rb hCrb_dense
  exact ⟨B0, B1, B2, B3, C', hB0.trans h0U, hB1.trans h1U, hB2.trans h2U, hB3.trans h3U,
    hC'rb.trans hCrbC,
    hd01.mono hB0 hB1, hd02.mono hB0 hB2, hd03.mono hB0 hB3,
    hd12.mono hB1 hB2, hd13.mono hB1 hB3, hd23.mono hB2 hB3,
    hC'dense, hC'rb_inc, hC'deg⟩

end ProofErdos101R10H2R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R2.H1 :=
  ProofErdos101R10H2R2H1.prove_h1
