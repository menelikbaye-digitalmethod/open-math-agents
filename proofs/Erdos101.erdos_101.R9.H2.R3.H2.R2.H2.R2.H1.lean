import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R2_H2_R2
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Simultaneous color selection for the exterior chart in sabinad2016’s Erdős 101 reducer. -/

open Finset
open scoped BigOperators Classical

namespace Erdos101ExteriorFrameColoring

private theorem mean_coordinate_product {β : Type*} [Fintype β] [DecidableEq β] (weight : β → Fin 3 → ℝ) :
    (𝔼 χ : β → Fin 3, ∏ b, weight b (χ b)) = ∏ b, (∑ c, weight b c) / 3 := by
  rw [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib, Fintype.prod_sum]
  simp

private noncomputable def hit {β : Type*} (T : Finset β) (g χ : β → Fin 3) : ℝ :=
  if ∀ b ∈ T, χ b = g b then 1 else 0

private theorem hit_prod {β : Type*} [Fintype β] [DecidableEq β] (T : Finset β) (g χ : β → Fin 3) :
    hit T g χ = ∏ b : β, if b ∈ T then (if χ b = g b then 1 else 0) else 1 := by
  have hf : (Finset.univ : Finset β).filter (fun b => b ∈ T) = T := by ext; simp
  rw [← Finset.prod_filter, hf]
  by_cases h : ∀ b ∈ T, χ b = g b
  · exact (if_pos h).trans (Finset.prod_eq_one (fun b hb => if_pos (h b hb))).symm
  · obtain ⟨b, hb, hne⟩ : ∃ b ∈ T, χ b ≠ g b := by
      by_contra hnone
      apply h
      intro b hb
      by_contra hne
      exact hnone ⟨b, hb, hne⟩
    exact (if_neg h).trans (Finset.prod_eq_zero hb (if_neg hne)).symm

private theorem mean_hit {β : Type*} [Fintype β] [DecidableEq β] (T : Finset β) (g : β → Fin 3) :
    (𝔼 χ : β → Fin 3, hit T g χ) = (1 / 3 : ℝ) ^ T.card := by
  simp_rw [hit_prod]
  rw [mean_coordinate_product (fun b c => if b ∈ T then (if c = g b then 1 else 0) else 1)]
  have hweight (b : β) :
      (∑ c : Fin 3, if b ∈ T then (if c = g b then (1 : ℝ) else 0) else 1) / 3 =
        if b ∈ T then 1 / 3 else 1 := by
    by_cases hb : b ∈ T <;> simp [hb]
  simp_rw [hweight]
  have hf : (Finset.univ : Finset β).filter (fun b => b ∈ T) = T := by ext; simp
  rw [← Finset.prod_filter, hf, Finset.prod_const]

private theorem mean_hit_mul {β : Type*} [Fintype β] [DecidableEq β] {T U : Finset β}
    (hdisj : Disjoint T U) (g h : β → Fin 3) :
    (𝔼 χ : β → Fin 3, hit T g χ * hit U h χ) = (1 / 3 : ℝ) ^ (T.card + U.card) := by
  let both (b : β) := if b ∈ T then g b else h b
  have hcombine (χ : β → Fin 3) :
      hit T g χ * hit U h χ = hit (T ∪ U) both χ := by
    have hmatch : (∀ b ∈ T ∪ U, χ b = both b) ↔
        (∀ b ∈ T, χ b = g b) ∧ (∀ b ∈ U, χ b = h b) := by
      have outside : ∀ b ∈ U, b ∉ T := fun b hb hT => (Finset.disjoint_left.mp hdisj hT hb).elim
      constructor
      · intro hall
        exact ⟨fun b hb => by simpa [both, hb] using hall b (mem_union_left _ hb),
          fun b hb => by simpa [both, outside b hb] using hall b (mem_union_right _ hb)⟩
      · rintro ⟨hT, hU⟩ b hb
        rcases mem_union.mp hb with hmem | hmem
        · simpa [both, hmem] using hT b hmem
        · simpa [both, outside b hmem] using hU b hmem
    simp only [hit, hmatch]
    by_cases hT : ∀ b ∈ T, χ b = g b <;> by_cases hU : ∀ b ∈ U, χ b = h b
    · rw [if_pos hT, if_pos hU, if_pos ⟨hT, hU⟩, one_mul]
    · rw [if_pos hT, if_neg hU, if_neg (fun hh => hU hh.2), mul_zero]
    · rw [if_neg hT, if_pos hU, if_neg (fun hh => hT hh.1), zero_mul]
    · rw [if_neg hT, if_neg hU, if_neg (fun hh => hT hh.1), zero_mul]
  simp_rw [hcombine, mean_hit, Finset.card_union_of_disjoint hdisj]

private theorem mean_square_hits {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (T : α → Finset β) (g : α → β → Fin 3) (hcard : ∀ i, (T i).card = 3)
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j)) :
    (𝔼 χ : β → Fin 3, ((∑ i, hit (T i) (g i) χ) - (Fintype.card α : ℝ) / 27)^2) ≤
      (Fintype.card α : ℝ) := by
  let p : ℝ := 1 / 27
  let centered (i : α) (χ : β → Fin 3) := hit (T i) (g i) χ - p
  have hmean (i : α) : (𝔼 χ : β → Fin 3, hit (T i) (g i) χ) = p := by
    rw [mean_hit, hcard i]
    norm_num [p]
  have hmean_pair (i j : α) (hij : i ≠ j) :
      (𝔼 χ : β → Fin 3, hit (T i) (g i) χ * hit (T j) (g j) χ) = p * p := by
    rw [mean_hit_mul (hdisj hij), hcard i, hcard j]
    norm_num [p]
  have hcross (i j : α) (hij : i ≠ j) :
      (𝔼 χ : β → Fin 3, centered i χ * centered j χ) = 0 := by
    calc
      _ = 𝔼 χ : β → Fin 3, (hit (T i) (g i) χ * hit (T j) (g j) χ -
          hit (T i) (g i) χ * p - hit (T j) (g j) χ * p + p * p) := by
        apply Finset.expect_congr rfl
        intro χ _
        dsimp [centered]
        ring
      _ = 0 := by
        simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib]
        rw [← Finset.expect_mul, ← Finset.expect_mul, hmean_pair i j hij, hmean i, hmean j,
          Fintype.expect_const]
        ring
  have hdiag (i : α) : (𝔼 χ : β → Fin 3, centered i χ * centered i χ) ≤ 1 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro χ _
    by_cases h : ∀ b ∈ T i, χ b = g i b
    · simp only [centered, hit, if_pos h]
      norm_num [p]
    · simp only [centered, hit, if_neg h]
      norm_num [p]
  have hexpand (χ : β → Fin 3) :
      ((∑ i, hit (T i) (g i) χ) - (Fintype.card α : ℝ) / 27)^2 =
        ∑ i, ∑ j, centered i χ * centered j χ := by
    rw [← Finset.sum_mul_sum, ← pow_two]
    congr 1
    simp [centered, p, Finset.sum_sub_distrib, nsmul_eq_mul, div_eq_mul_inv]
  simp_rw [hexpand, Finset.expect_sum_comm]
  calc
    _ = ∑ i : α, 𝔼 χ : β → Fin 3, centered i χ * centered i χ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_eq_single i
      · intro j _ hji
        exact hcross i j hji.symm
      · simp
    _ ≤ ∑ _ : α, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hdiag i)
    _ = _ := by simp

private noncomputable def rich {P : Type*} (B : Finset P) (f : P → ℝ) : Finset ℝ :=
  (B.image f).filter (fun y => 3 ≤ (B.filter (fun b => f b = y)).card)

private theorem rich_card_le {P : Type*} (B : Finset P) (f : P → ℝ) :
    (rich B f).card ≤ B.card :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans Finset.card_image_le

private theorem projection_hits {P : Type*} [DecidableEq P] (B : Finset P) (f : P → ℝ)
    (desired : Fin 3 → Fin 3) :
    ∃ hits : (↥B → Fin 3) → Finset ℝ,
      (∀ χ y, y ∈ hits χ → ∃ reps : Fin 3 ↪ ↥B,
        ∀ i, f (reps i).val = y ∧ χ (reps i) = desired i) ∧
      (𝔼 χ : ↥B → Fin 3, ((hits χ).card - ((rich B f).card : ℝ) / 27)^2) ≤
        ((rich B f).card : ℝ) := by
  have hRep (y : ↥(rich B f)) : ∃ e : Fin 3 ↪ ↥B, ∀ i, f (e i).val = y.val := by
    have hw : 3 ≤ (B.filter (fun b => f b = y.val)).card :=
      (Finset.mem_filter.mp y.property).2
    obtain ⟨U, hU, hcard⟩ := Finset.exists_subset_card_eq hw
    have hUB : U ⊆ B := hU.trans (Finset.filter_subset _ _)
    let intoB : ↥U ↪ ↥B :=
      ⟨fun x => ⟨x.val, hUB x.property⟩,
        fun _ _ h => Subtype.ext (congrArg (fun b : ↥B => b.val) h)⟩
    let e := (U.equivFinOfCardEq hcard).symm
    refine ⟨e.toEmbedding.trans intoB, ?_⟩
    intro i
    exact (Finset.mem_filter.mp (hU (e i).property)).2
  choose reps hloc using hRep
  let T (y : ↥(rich B f)) : Finset ↥B := Finset.univ.map (reps y)
  let pattern (y : ↥(rich B f)) (p : ↥B) := desired (Function.invFun (reps y) p)
  have hcard (y : ↥(rich B f)) : (T y).card = 3 := by simp [T]
  have hdisj : Pairwise fun y z => Disjoint (T y) (T z) := by
    intro y z hne
    refine Finset.disjoint_left.mpr ?_
    intro p hy hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hz
    have he := congrArg (fun b : ↥B => f b.val) hj
    rw [hloc z j, hloc y i] at he
    exact hne (Subtype.ext he.symm)
  let hits (χ : ↥B → Fin 3) :=
    (Finset.univ.filter (fun y : ↥(rich B f) => hit (T y) (pattern y) χ = 1)).image Subtype.val
  refine ⟨hits, ?_, ?_⟩
  · intro χ y hy
    obtain ⟨label, hlabel, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨reps label, fun i => ⟨hloc label i, ?_⟩⟩
    have hall : ∀ p ∈ T label, χ p = pattern label p := by
      by_contra hfail
      have hzero : hit (T label) (pattern label) χ = 0 := if_neg hfail
      exact zero_ne_one (hzero.symm.trans (Finset.mem_filter.mp hlabel).2)
    have htest := hall (reps label i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    exact htest.trans (congrArg desired (Function.leftInverse_invFun (reps label).injective i))
  · have heq (χ : ↥B → Fin 3) : ((hits χ).card : ℝ) = ∑ y, hit (T y) (pattern y) χ := by
      simp only [hits, Finset.card_image_of_injective _ Subtype.val_injective]
      rw [← Finset.sum_boole (fun y : ↥(rich B f) => hit (T y) (pattern y) χ = 1) Finset.univ]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : ∀ p ∈ T y, χ p = pattern y p
      · rw [hit, if_pos h, if_pos rfl]
      · rw [hit, if_neg h, if_neg zero_ne_one]
    simp_rw [heq, ← Fintype.card_coe (rich B f)]
    exact mean_square_hits T pattern hcard hdisj

private theorem exists_small_potential {A C : Type*} [Fintype A] [Fintype C] [Nonempty C]
    (n : ℕ) (hA : Fintype.card A ≤ n) (r : A → C → ℝ) (f : Fin 3 → C → ℝ)
    (hr : ∀ i, (𝔼 χ : C, (r i χ)^2) ≤ (n : ℝ))
    (hf : ∀ i, (𝔼 χ : C, (f i χ)^2) ≤ (n : ℝ)) :
    ∃ χ : C, (∑ i, (r i χ)^2) + n * (∑ i, (f i χ)^2) ≤ 4 * (n : ℝ)^2 := by
  have hradial : (𝔼 χ : C, ∑ i, (r i χ)^2) ≤ (n : ℝ)^2 := by
    rw [Finset.expect_sum_comm, pow_two]
    calc
      _ ≤ ∑ _ : A, (n : ℝ) := Finset.sum_le_sum (fun i _ => hr i)
      _ = (Fintype.card A : ℝ) * n := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (Nat.cast_nonneg _)
  have hframe : (𝔼 χ : C, ∑ i, (f i χ)^2) ≤ 3 * (n : ℝ) := by
    rw [Finset.expect_sum_comm]
    calc
      _ ≤ ∑ _ : Fin 3, (n : ℝ) := Finset.sum_le_sum (fun i _ => hf i)
      _ = _ := by simp [nsmul_eq_mul]
  let potential (χ : C) := (∑ i, (r i χ)^2) + n * (∑ i, (f i χ)^2)
  have havg : (𝔼 χ : C, potential χ) ≤ 4 * (n : ℝ)^2 := by
    simp only [potential, Finset.expect_add_distrib, ← Finset.mul_expect]
    calc
      _ ≤ (n : ℝ)^2 + n * (3 * (n : ℝ)) :=
        add_le_add hradial (mul_le_mul_of_nonneg_left hframe (Nat.cast_nonneg _))
      _ = _ := by ring
  rw [Fintype.expect_eq_sum_div_card] at havg
  have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ χ : C, potential χ) ≤ ∑ _ : C, 4 * (n : ℝ)^2 := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using (div_le_iff₀ hc).mp havg
  obtain ⟨χ, _, hχ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨χ, hχ⟩

private theorem retain_columns {P K : Type*} [DecidableEq K] (A : Finset P) (key : P → K)
    (bad : Finset ↥A) :
    ∃ E ⊆ A, (A.image key).card ≤ (E.image key).card + bad.card ∧
      (∀ x ∈ E.image key,
        (E.filter (fun p => key p = x)).card = (A.filter (fun p => key p = x)).card) ∧
      (∀ a : ↥A, a.val ∈ E → a ∉ bad) := by
  let lost := bad.image (fun a => key a.val)
  let E := A.filter (fun a => key a ∉ lost)
  have hkey : E.image key = A.image key \ lost := by
    ext x
    constructor
    · rintro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1,
        (Finset.mem_filter.mp ha).2⟩
    · intro hx
      obtain ⟨ha, hlost⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hlost⟩)
  refine ⟨E, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · rw [hkey]
    exact Finset.card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_left Finset.card_image_le _)
  · intro x hx
    have hnot := (Finset.mem_sdiff.mp (hkey ▸ hx)).2
    congr 1
    ext p
    simp only [E, Finset.mem_filter, and_assoc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by simpa only [h.2] using hnot, h.2⟩⟩
  · intro a ha hb
    exact (Finset.mem_filter.mp ha).2 (Finset.mem_image_of_mem _ hb)

private noncomputable def rainbow {P : Type*} (B : Finset P) (f : P → ℝ)
    (χ : P → Fin 3) : Finset ℝ :=
  (B.image f).filter (fun y => ∀ i, ∃ p ∈ B, f p = y ∧ χ p = i)

private theorem rainbow_of_reps {P : Type*} {B : Finset P} {f : P → ℝ} {χ : P → Fin 3} {y : ℝ}
    (rep : Fin 3 ↪ ↥B) (hr : ∀ i, f (rep i).val = y ∧ χ (rep i).val = i) :
    y ∈ rainbow B f χ := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(rep 0).val, (rep 0).property, (hr 0).1⟩, ?_⟩
  exact fun i => ⟨(rep i).val, (rep i).property, hr i⟩

private theorem monochrome_of_reps {P : Type*} {B : Finset P} {f : P → ℝ} {χ : P → Fin 3}
    {color : Fin 3} {y : ℝ} (rep : Fin 3 ↪ ↥B)
    (hr : ∀ i, f (rep i).val = y ∧ χ (rep i).val = color) :
    y ∈ rich (B.filter (fun p => χ p = color)) f := by
  have hm (i : Fin 3) : (rep i).val ∈ B.filter (fun p => χ p = color) :=
    Finset.mem_filter.mpr ⟨(rep i).property, (hr i).2⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(rep 0).val, hm 0, (hr 0).1⟩, ?_⟩
  have hc := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 3)))
    (t := (B.filter (fun p => χ p = color)).filter (fun p => f p = y))
    (fun i => (rep i).val) (fun i _ => Finset.mem_filter.mpr ⟨hm i, (hr i).1⟩)
    (Subtype.val_injective.comp rep.injective).injOn
  simpa using hc

end Erdos101ExteriorFrameColoring

open Erdos101ExteriorFrameColoring in
/-- A single coloring retains many whole viewpoint columns and all three monochromatic pencils. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R2_H2_R2.H1 := by
  dsimp only [OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R2_H2_R2.H1]
  intro ε hε
  let δ : ℝ := ε / 54
  have hδ : 0 < δ := by positivity
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hδsmall : δ ≤ ε / 2 := by
    dsimp only [δ]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (4 / δ ^ 2) (8 / (ε * δ ^ 2)))
  refine ⟨δ, hδ, N, ?_⟩
  intro n hn A B t hsize hcolumns hmany hradial hparallel
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hmax := hN.trans_le hNn
  have hframe : 4 / δ ^ 2 < (n : ℝ) := (le_max_left _ _).trans_lt hmax
  have hthin : 8 / (ε * δ ^ 2) < (n : ℝ) := (le_max_right _ _).trans_lt hmax
  have hn_pos : 0 < (n : ℝ) := (by positivity : (0 : ℝ) < 4 / δ ^ 2).trans hframe
  have hbad_limit : 4 / δ ^ 2 < ε * (n : ℝ) / 2 := by
    have h := (div_lt_iff₀ (mul_pos hε hδsq)).mp hthin
    apply (div_lt_iff₀ hδsq).mpr
    calc
      4 < (n : ℝ) * (ε * δ ^ 2) / 2 := by linarith only [h]
      _ = _ := by ring
  have hframe_limit : 4 * (n : ℝ)^2 < (n : ℝ) * (δ * n)^2 := by
    have h := (div_lt_iff₀ hδsq).mp hframe
    calc
      4 * (n : ℝ)^2 < ((n : ℝ) * δ ^ 2) * (n : ℝ)^2 :=
        mul_lt_mul_of_pos_right h (sq_pos_of_pos hn_pos)
      _ = _ := by ring
  have charge {s m : ℝ} (hm : ε * (n : ℝ) < m) (hs : s ≤ δ * n) :
      (δ * (n : ℝ))^2 ≤ (s - m / 27)^2 := by
    have h : δ * n ≤ m / 27 - s := by
      dsimp only [δ] at hs ⊢
      linarith only [hm, hs]
    exact (pow_le_pow_left₀ (mul_nonneg hδ.le hn_pos.le) h 2).trans_eq (by ring)
  have hA : A.card ≤ n := (Finset.card_le_card Finset.subset_union_left).trans hsize
  have hB : B.card ≤ n := (Finset.card_le_card Finset.subset_union_right).trans hsize
  let slope (q p : ℝ × ℝ) := (p.2 - q.2) / (p.1 - q.1)
  let proj (i : Fin 3) (p : ℝ × ℝ) := p.2 - t i * p.1
  have radialTests (q : ↥A) := projection_hits B (slope q.val) id
  have frameTests (i : Fin 3) := projection_hits B (proj i) (fun _ => i)
  choose R hRhit hRmean using radialTests
  choose F hFhit hFmean using frameTests
  let r (q : ↥A) (χ : ↥B → Fin 3) := (R q χ).card - ((rich B (slope q.val)).card : ℝ) / 27
  let f (i : Fin 3) (χ : ↥B → Fin 3) := (F i χ).card - ((rich B (proj i)).card : ℝ) / 27
  obtain ⟨χ, hχ⟩ := exists_small_potential n (by simpa using hA : Fintype.card ↥A ≤ n) r f
    (fun q => (hRmean q).trans (by exact_mod_cast (rich_card_le B (slope q.val)).trans hB))
    (fun i => (hFmean i).trans (by exact_mod_cast (rich_card_le B (proj i)).trans hB))
  have hRle : (∑ q : ↥A, (r q χ)^2) ≤ 4 * (n : ℝ)^2 :=
    (le_add_of_nonneg_right (mul_nonneg hn_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans hχ
  have hFle : (n : ℝ) * (∑ i, (f i χ)^2) ≤ 4 * (n : ℝ)^2 :=
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hχ
  have hFgood (i : Fin 3) : δ * (n : ℝ) < (F i χ).card := by
    apply lt_of_not_ge
    intro hi
    have hterm : (f i χ)^2 ≤ ∑ j, (f j χ)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (f j χ)) (Finset.mem_univ i)
    have hcost : (n : ℝ) * (δ * n)^2 ≤ 4 * (n : ℝ)^2 :=
      (mul_le_mul_of_nonneg_left ((charge (hparallel i) hi).trans hterm) hn_pos.le).trans hFle
    exact (not_lt_of_ge hcost) hframe_limit
  let bad : Finset ↥A := Finset.univ.filter (fun q => (R q χ).card ≤ δ * (n : ℝ))
  have hbad : (bad.card : ℝ) * (δ * n)^2 ≤ 4 * (n : ℝ)^2 := by
    calc
      _ = ∑ _ ∈ bad, (δ * (n : ℝ))^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ q ∈ bad, (r q χ)^2 := by
        apply Finset.sum_le_sum
        intro q hq
        exact charge (hradial q.val q.property) (Finset.mem_filter.mp hq).2
      _ ≤ ∑ q : ↥A, (r q χ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hRle
  have hbad' : (bad.card : ℝ) ≤ 4 / δ ^ 2 := by
    rw [mul_pow, ← mul_assoc] at hbad
    exact (le_div_iff₀ hδsq).mpr (le_of_mul_le_mul_right hbad (sq_pos_of_pos hn_pos))
  obtain ⟨E, hEA, hEcard, hwhole, hkeep⟩ := retain_columns A Prod.fst bad
  let color (p : ℝ × ℝ) : Fin 3 := if hp : p ∈ B then χ ⟨p, hp⟩ else 0
  have hcolor (p : ↥B) : color p.val = χ p := by simp [color, p.property]
  refine ⟨E, hEA, color, ?_, ?_, ?_, ?_⟩
  · have hcard : ((A.image Prod.fst).card : ℝ) ≤ (E.image Prod.fst).card + bad.card := by
      exact_mod_cast hEcard
    have hδn : δ * (n : ℝ) ≤ ε * (n : ℝ) / 2 := by
      calc
        _ ≤ (ε / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hδsmall hn_pos.le
        _ = _ := by ring
    linarith only [hmany, hcard, hδn, hbad', hbad_limit]
  · intro x hx
    rw [hwhole x hx]
    exact hcolumns x (Finset.image_subset_image hEA hx)
  · intro q hq
    let a : ↥A := ⟨q, hEA hq⟩
    have hgood : δ * (n : ℝ) < (R a χ).card := by
      apply lt_of_not_ge
      intro hmiss
      exact hkeep a hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss⟩)
    have hsub : R a χ ⊆ rainbow B (slope q) color := by
      intro y hy
      obtain ⟨rep, hrep⟩ := hRhit a χ y hy
      exact rainbow_of_reps rep (fun i => ⟨(hrep i).1, (hcolor _).trans (hrep i).2⟩)
    exact hgood.trans_le (by exact_mod_cast Finset.card_le_card hsub)
  · intro i
    have hsub : F i χ ⊆ rich (B.filter (fun p => color p = i)) (proj i) := by
      intro y hy
      obtain ⟨rep, hrep⟩ := hFhit i χ y hy
      exact monochrome_of_reps rep (fun j => ⟨(hrep j).1, (hcolor _).trans (hrep j).2⟩)
    exact (hFgood i).trans_le (by exact_mod_cast Finset.card_le_card hsub)
