import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R1
import Mathlib

/-!
# Probabilistic Sampling in a Linear 4-Uniform Hypergraph (`Erdos101.R11.H2.R1.H3.R1.H1`)

Proves `OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1.H1` by explicit Bernoulli product weights
`wt p Z S = p ^ S.card * (1 - p) ^ (Z \ S).card` over `Z.powerset` with `p = 1 / (4 * (r + 1))`,
where `r = Nat.sqrt (Nat.sqrt Z.card)`:
- Markov's inequality bounds the probability that `S.card ^ 4 > Z.card ^ 3` by `< 1 / 3`;
- Markov's inequality bounds the probability that more than half of `Q` meets `S` by `< 1 / 3`;
- Pairwise disjointness of `{F.erase x | F ∈ Q, x ∈ F}` gives an exact exponential-moment
  factorization `∑ wt * (1 / 2) ^ Y_x = (1 - p ^ 3 / 2) ^ deg(x)` and a union bound `< 1 / 3`.
-/

namespace R11H2R1H3R1H1

open Finset
open scoped BigOperators

private def wt {α : Type*} [DecidableEq α] (p : ℝ) (Z S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (Z \ S).card

private lemma wt_nonneg {α : Type*} [DecidableEq α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Z S : Finset α) : 0 ≤ wt p Z S :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

private lemma sum_wt {α : Type*} [DecidableEq α] (p : ℝ) (Z : Finset α) :
    ∑ S ∈ Z.powerset, wt p Z S = 1 := by
  have h := prod_add (fun _ : α => p) (fun _ : α => 1 - p) Z
  simp only [add_sub_cancel, prod_const_one, prod_const] at h
  simpa only [wt] using h.symm

private lemma sum_wt_split {α : Type*} [DecidableEq α] (p : ℝ) {Z T : Finset α} (hT : T ⊆ Z)
    (g : Finset α → Finset α → ℝ) :
    ∑ S ∈ Z.powerset, wt p Z S * g (S ∩ T) (S ∩ (Z \ T)) =
      ∑ A ∈ T.powerset, wt p T A *
        ∑ B ∈ (Z \ T).powerset, wt p (Z \ T) B * g A B := by
  have hprod :
      ∑ A ∈ T.powerset, wt p T A * ∑ B ∈ (Z \ T).powerset, wt p (Z \ T) B * g A B =
        ∑ ab ∈ T.powerset ×ˢ (Z \ T).powerset,
          wt p T ab.1 * wt p (Z \ T) ab.2 * g ab.1 ab.2 := by
    rw [sum_product]
    refine sum_congr rfl fun A _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun B _ => by ring
  rw [hprod]
  symm
  refine sum_bij (fun ab _ => ab.1 ∪ ab.2) ?_ ?_ ?_ ?_
  · intro ab hab
    obtain ⟨hA, hB⟩ := mem_product.mp hab
    exact mem_powerset.mpr
      (union_subset ((mem_powerset.mp hA).trans hT)
        ((mem_powerset.mp hB).trans sdiff_subset))
  · intro ab₁ hab₁ ab₂ hab₂ heq
    obtain ⟨hA₁, hB₁⟩ := mem_product.mp hab₁
    obtain ⟨hA₂, hB₂⟩ := mem_product.mp hab₂
    have hA₁' := mem_powerset.mp hA₁
    have hB₁' := mem_powerset.mp hB₁
    have hA₂' := mem_powerset.mp hA₂
    have hB₂' := mem_powerset.mp hB₂
    have h1 : (ab₁.1 ∪ ab₁.2) ∩ T = ab₁.1 := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxT⟩
        · exact hx
        · exact absurd hxT (mem_sdiff.mp (hB₁' hx)).2
      · intro hx; exact ⟨Or.inl hx, hA₁' hx⟩
    have h2 : (ab₂.1 ∪ ab₂.2) ∩ T = ab₂.1 := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxT⟩
        · exact hx
        · exact absurd hxT (mem_sdiff.mp (hB₂' hx)).2
      · intro hx; exact ⟨Or.inl hx, hA₂' hx⟩
    have h3 : (ab₁.1 ∪ ab₁.2) ∩ (Z \ T) = ab₁.2 := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxZ⟩
        · exact absurd (hA₁' hx) (mem_sdiff.mp hxZ).2
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hB₁' hx⟩
    have h4 : (ab₂.1 ∪ ab₂.2) ∩ (Z \ T) = ab₂.2 := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxZ⟩
        · exact absurd (hA₂' hx) (mem_sdiff.mp hxZ).2
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hB₂' hx⟩
    exact Prod.ext (by rw [← h1, ← h2, heq]) (by rw [← h3, ← h4, heq])
  · intro S hS
    have hS' := mem_powerset.mp hS
    refine ⟨(S ∩ T, S ∩ (Z \ T)),
      mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr inter_subset_right⟩, ?_⟩
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases hxT : x ∈ T
      · exact Or.inl ⟨hx, hxT⟩
      · exact Or.inr ⟨hx, hS' hx, hxT⟩
  · intro ab hab
    obtain ⟨hA, hB⟩ := mem_product.mp hab
    have hA' := mem_powerset.mp hA
    have hB' := mem_powerset.mp hB
    have hdisjAB : Disjoint ab.1 ab.2 :=
      disjoint_left.mpr fun x hxA hxB =>
        (mem_sdiff.mp (hB' hxB)).2 (hA' hxA)
    have hdisjC : Disjoint (T \ ab.1) ((Z \ T) \ ab.2) :=
      disjoint_left.mpr fun x hx1 hx2 =>
        (mem_sdiff.mp (mem_sdiff.mp hx2).1).2 (mem_sdiff.mp hx1).1
    have hcomp : Z \ (ab.1 ∪ ab.2) = (T \ ab.1) ∪ ((Z \ T) \ ab.2) := by
      ext x
      simp only [mem_sdiff, mem_union, not_or]
      constructor
      · rintro ⟨hxZ, hxA, hxB⟩
        by_cases hxT : x ∈ T
        · exact Or.inl ⟨hxT, hxA⟩
        · exact Or.inr ⟨⟨hxZ, hxT⟩, hxB⟩
      · rintro (⟨hxT, hxA⟩ | ⟨⟨hxZ, hxT⟩, hxB⟩)
        · exact ⟨hT hxT, hxA, fun hxB => (mem_sdiff.mp (hB' hxB)).2 hxT⟩
        · exact ⟨hxZ, fun hxA => hxT (hA' hxA), hxB⟩
    have h1 : (ab.1 ∪ ab.2) ∩ T = ab.1 := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxT⟩
        · exact hx
        · exact absurd hxT (mem_sdiff.mp (hB' hx)).2
      · intro hx; exact ⟨Or.inl hx, hA' hx⟩
    have h2 : (ab.1 ∪ ab.2) ∩ (Z \ T) = ab.2 := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxZ⟩
        · exact absurd (hA' hx) (mem_sdiff.mp hxZ).2
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hB' hx⟩
    rw [h1, h2]
    have hwt : wt p Z (ab.1 ∪ ab.2) = wt p T ab.1 * wt p (Z \ T) ab.2 := by
      simp only [wt, card_union_of_disjoint hdisjAB, hcomp,
        card_union_of_disjoint hdisjC, pow_add]
      ring
    rw [hwt]

private lemma sum_wt_mem {α : Type*} [DecidableEq α] (p : ℝ) {Z : Finset α} {x : α} (hx : x ∈ Z) :
    ∑ S ∈ Z.powerset, wt p Z S * (if x ∈ S then (1 : ℝ) else 0) = p := by
  have h := sum_wt_split p (singleton_subset_iff.mpr hx)
    (fun A _ => if x ∈ A then (1 : ℝ) else 0)
  have hL :
      ∑ S ∈ Z.powerset, wt p Z S * (if x ∈ S then (1 : ℝ) else 0) =
        ∑ S ∈ Z.powerset, wt p Z S * (if x ∈ S ∩ {x} then (1 : ℝ) else 0) := by
    refine sum_congr rfl fun S _ => ?_
    simp only [mem_inter, mem_singleton, and_true]
  rw [hL, h]
  have hR :
      ∑ A ∈ ({x} : Finset α).powerset,
        wt p {x} A * ∑ B ∈ (Z \ {x}).powerset, wt p (Z \ {x}) B * (if x ∈ A then (1 : ℝ) else 0) =
      ∑ A ∈ ({x} : Finset α).powerset, wt p {x} A * (if x ∈ A then (1 : ℝ) else 0) := by
    refine sum_congr rfl fun A _ => ?_
    rw [← sum_mul, sum_wt, one_mul]
  rw [hR]
  have hpow : ({x} : Finset α).powerset = {∅, {x}} := by
    ext A
    simp only [mem_powerset, mem_insert, mem_singleton,
      subset_singleton_iff]
  rw [hpow, sum_pair (singleton_ne_empty x).symm]
  simp [wt]

private lemma sum_wt_card {α : Type*} [DecidableEq α] (p : ℝ) (Z : Finset α) :
    ∑ S ∈ Z.powerset, wt p Z S * (S.card : ℝ) = p * (Z.card : ℝ) := by
  have h1 :
      ∑ S ∈ Z.powerset, wt p Z S * (S.card : ℝ) =
        ∑ S ∈ Z.powerset, ∑ x ∈ Z, wt p Z S * (if x ∈ S then (1 : ℝ) else 0) := by
    refine sum_congr rfl fun S hS => ?_
    rw [← mul_sum]
    congr 1
    have hS' := mem_powerset.mp hS
    simp only [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hS']
  rw [h1, sum_comm]
  calc
    ∑ x ∈ Z, ∑ S ∈ Z.powerset, wt p Z S * (if x ∈ S then (1 : ℝ) else 0)
        = ∑ _x ∈ Z, p := sum_congr rfl fun x hx => sum_wt_mem p hx
    _ = p * (Z.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

private lemma sum_wt_not_disjoint {α : Type*} [DecidableEq α] (p : ℝ) {Z F : Finset α}
    (hF : F ⊆ Z) :
    ∑ S ∈ Z.powerset, wt p Z S * (if Disjoint F S then (0 : ℝ) else 1) =
      1 - (1 - p) ^ F.card := by
  have h := sum_wt_split p hF (fun A _ => if A = ∅ then (0 : ℝ) else 1)
  have hL :
      ∑ S ∈ Z.powerset, wt p Z S * (if Disjoint F S then (0 : ℝ) else 1) =
        ∑ S ∈ Z.powerset, wt p Z S * (if S ∩ F = ∅ then (0 : ℝ) else 1) := by
    refine sum_congr rfl fun S _ => ?_
    congr 1
    have hiff : Disjoint F S ↔ S ∩ F = ∅ := by
      rw [disjoint_iff_inter_eq_empty, inter_comm]
    simp [hiff]
  rw [hL, h]
  have hR :
      ∑ A ∈ F.powerset, wt p F A *
          ∑ B ∈ (Z \ F).powerset, wt p (Z \ F) B * (if A = ∅ then (0 : ℝ) else 1) =
        ∑ A ∈ F.powerset, (wt p F A - if A = ∅ then wt p F A else 0) := by
    refine sum_congr rfl fun A _ => ?_
    rw [← sum_mul, sum_wt, one_mul]
    split_ifs <;> ring
  rw [hR, sum_sub_distrib, sum_wt, sum_ite_eq' F.powerset ∅]
  simp [wt]

set_option maxHeartbeats 2000000 in
private lemma sum_wt_pow_half {α : Type*} [DecidableEq α] (p : ℝ) :
    ∀ (𝒯 : Finset (Finset α)) (Z : Finset α),
      (∀ T ∈ 𝒯, T ⊆ Z) →
      (∀ T ∈ 𝒯, T.card = 3) →
      (𝒯 : Set (Finset α)).PairwiseDisjoint id →
      ∑ S ∈ Z.powerset, wt p Z S * (1 / 2 : ℝ) ^ (𝒯.filter (fun T => T ⊆ S)).card =
        (1 - p ^ 3 / 2) ^ 𝒯.card := by
  intro 𝒯
  induction 𝒯 using Finset.induction with
  | empty =>
    intro Z _ _ _
    simp [sum_wt]
  | @insert T₀ 𝒯' hnotmem ih =>
    intro Z hsub hcard hdisj
    have hT₀Z : T₀ ⊆ Z := hsub T₀ (mem_insert_self T₀ 𝒯')
    have hT₀card : T₀.card = 3 := hcard T₀ (mem_insert_self T₀ 𝒯')
    have hsub' : ∀ T ∈ 𝒯', T ⊆ Z \ T₀ := by
      intro T hT
      have hTZ : T ⊆ Z := hsub T (mem_insert_of_mem hT)
      have hTne : T ≠ T₀ := fun h => hnotmem (h ▸ hT)
      have hTd : Disjoint T T₀ :=
        hdisj (mem_insert_of_mem hT) (mem_insert_self T₀ 𝒯') hTne
      exact subset_sdiff.mpr ⟨hTZ, hTd⟩
    have hcard' : ∀ T ∈ 𝒯', T.card = 3 := fun T hT => hcard T (mem_insert_of_mem hT)
    have hdisj' : (𝒯' : Set (Finset α)).PairwiseDisjoint id :=
      hdisj.subset (coe_subset.mpr (subset_insert T₀ 𝒯'))
    have hL :
        ∑ S ∈ Z.powerset,
          wt p Z S * (1 / 2 : ℝ) ^ ((insert T₀ 𝒯').filter (fun T => T ⊆ S)).card =
        ∑ S ∈ Z.powerset,
          wt p Z S *
            ((if S ∩ T₀ = T₀ then (1 / 2 : ℝ) else 1) *
              (1 / 2 : ℝ) ^ (𝒯'.filter (fun T => T ⊆ S ∩ (Z \ T₀))).card) := by
      refine sum_congr rfl fun S _ => ?_
      congr 1
      have hf :
          (𝒯'.filter (fun T => T ⊆ S)) = (𝒯'.filter (fun T => T ⊆ S ∩ (Z \ T₀))) := by
        refine filter_congr fun T hT => ?_
        constructor
        · intro hTS; exact subset_inter hTS (hsub' T hT)
        · intro hTS; exact hTS.trans inter_subset_left
      have hT₀iff : T₀ ⊆ S ↔ S ∩ T₀ = T₀ := by
        rw [inter_eq_right]
      rw [filter_insert]
      by_cases hT₀S : T₀ ⊆ S
      · rw [if_pos hT₀S, if_pos (hT₀iff.mp hT₀S),
          card_insert_of_notMem (fun hm => hnotmem (mem_filter.mp hm).1),
          hf, pow_succ']
      · rw [if_neg hT₀S, if_neg (mt hT₀iff.mpr hT₀S), hf, one_mul]
    rw [hL, sum_wt_split p hT₀Z
      (fun A B => (if A = T₀ then (1 / 2 : ℝ) else 1) *
        (1 / 2 : ℝ) ^ (𝒯'.filter (fun T => T ⊆ B)).card)]
    have hinner :
        ∑ A ∈ T₀.powerset,
          wt p T₀ A *
            ∑ B ∈ (Z \ T₀).powerset,
              wt p (Z \ T₀) B *
                ((if A = T₀ then (1 / 2 : ℝ) else 1) *
                  (1 / 2 : ℝ) ^ (𝒯'.filter (fun T => T ⊆ B)).card) =
        (∑ A ∈ T₀.powerset, wt p T₀ A * (if A = T₀ then (1 / 2 : ℝ) else 1)) *
          (1 - p ^ 3 / 2) ^ 𝒯'.card := by
      rw [sum_mul]
      refine sum_congr rfl fun A _ => ?_
      have hfactor :
          ∑ B ∈ (Z \ T₀).powerset,
            wt p (Z \ T₀) B *
              ((if A = T₀ then (1 / 2 : ℝ) else 1) *
                (1 / 2 : ℝ) ^ (𝒯'.filter (fun T => T ⊆ B)).card) =
          (if A = T₀ then (1 / 2 : ℝ) else 1) *
            ∑ B ∈ (Z \ T₀).powerset,
              wt p (Z \ T₀) B * (1 / 2 : ℝ) ^ (𝒯'.filter (fun T => T ⊆ B)).card := by
        rw [mul_sum]
        refine sum_congr rfl fun B _ => by ring
      rw [hfactor, ih (Z \ T₀) hsub' hcard' hdisj']
      ring
    rw [hinner]
    have hfirst :
        ∑ A ∈ T₀.powerset, wt p T₀ A * (if A = T₀ then (1 / 2 : ℝ) else 1) =
          1 - p ^ 3 / 2 := by
      have hrew :
          ∑ A ∈ T₀.powerset, wt p T₀ A * (if A = T₀ then (1 / 2 : ℝ) else 1) =
            ∑ A ∈ T₀.powerset, (wt p T₀ A - if A = T₀ then wt p T₀ A / 2 else 0) := by
        refine sum_congr rfl fun A _ => by split_ifs <;> ring
      rw [hrew, sum_sub_distrib, sum_wt, sum_ite_eq' T₀.powerset T₀]
      simp [wt, hT₀card]
    rw [hfirst, card_insert_of_notMem hnotmem, pow_succ']
    ring

private lemma one_sub_pow_four_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (1 - p) ^ 4 ≤ 4 * p := by
  nlinarith [sq_nonneg p, sq_nonneg (1 - p), mul_nonneg hp0 (sq_nonneg (1 - p)),
    mul_nonneg hp0 (sub_nonneg.mpr hp1)]

private lemma le_fourth_root_bounds (n : ℕ) :
    let r := Nat.sqrt (Nat.sqrt n)
    r ^ 4 ≤ n ∧ n < (r + 1) ^ 4 := by
  intro r
  have hr1 : r * r ≤ Nat.sqrt n := Nat.sqrt_le (Nat.sqrt n)
  have hr2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hlo : r ^ 4 ≤ n := by
    calc
      r ^ 4 = (r * r) * (r * r) := by ring
      _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hr1 hr1
      _ ≤ n := hr2
  have hu1 : Nat.sqrt n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (Nat.sqrt n)
  have hu2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hhi : n < (r + 1) ^ 4 := by
    have hle : Nat.sqrt n + 1 ≤ (r + 1) * (r + 1) := hu1
    calc
      n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := hu2
      _ ≤ ((r + 1) * (r + 1)) * ((r + 1) * (r + 1)) := Nat.mul_le_mul hle hle
      _ = (r + 1) ^ 4 := by ring
  exact ⟨hlo, hhi⟩

end R11H2R1H3R1H1

open Finset R11H2R1H3R1H1
open scoped BigOperators

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1.H1 := by
  intro η hη
  let R₀ : ℕ := max 20 (Nat.ceil (48 * (2560 / η) ^ 5) + 1)
  refine ⟨R₀ ^ 4, ?_⟩
  intro α _ Z Q hn hQ hlin hdeg
  set n : ℕ := Z.card
  set r : ℕ := Nat.sqrt (Nat.sqrt n)
  have hr_ge : R₀ ≤ r := by
    have h1 : R₀ ^ 2 ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]
      calc
        R₀ ^ 2 * R₀ ^ 2 = R₀ ^ 4 := by ring
        _ ≤ n := hn
    rw [Nat.le_sqrt]
    simpa [sq] using h1
  have hr20 : 20 ≤ r := (le_max_left _ _).trans hr_ge
  have hr_big : (48 * (2560 / η) ^ 5 : ℝ) < (r : ℝ) := by
    have h1 : Nat.ceil (48 * (2560 / η) ^ 5) + 1 ≤ r := (le_max_right _ _).trans hr_ge
    have h2 : (Nat.ceil (48 * (2560 / η) ^ 5) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (48 * (2560 / η) ^ 5)]
  have ⟨hr_lo, hr_hi⟩ := le_fourth_root_bounds n
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  let p : ℝ := 1 / (4 * ((r + 1 : ℕ) : ℝ))
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + 1)
    linarith
  have hwt0 : ∀ S : Finset α, 0 ≤ wt p Z S := fun S => wt_nonneg hp0 hp1 Z S
  let Bad1 : Finset (Finset α) := Z.powerset.filter (fun S => n ^ 3 < S.card ^ 4)
  let Bad2 : Finset (Finset α) :=
    Z.powerset.filter (fun S => 2 * (Q.filter (fun F => Disjoint F S)).card < Q.card)
  let k : ℕ := Nat.floor (η / 512 * (r : ℝ))
  let Bad3 : α → Finset (Finset α) := fun x =>
    Z.powerset.filter (fun S => (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card ≤ k)
  have hB1 : ∑ S ∈ Bad1, wt p Z S < 1 / 3 := by
    have hmarkov :
        ((r : ℝ) ^ 3) * ∑ S ∈ Bad1, wt p Z S ≤ ∑ S ∈ Z.powerset, wt p Z S * (S.card : ℝ) := by
      rw [mul_sum]
      calc
        ∑ S ∈ Bad1, (r : ℝ) ^ 3 * wt p Z S
            ≤ ∑ S ∈ Bad1, wt p Z S * (S.card : ℝ) := by
              refine sum_le_sum fun S hS => ?_
              have hlt : n ^ 3 < S.card ^ 4 := (mem_filter.mp hS).2
              have hle : r ^ 3 ≤ S.card := by
                by_contra hgt
                push Not at hgt
                have h1 : S.card ^ 4 ≤ (r ^ 3) ^ 4 := Nat.pow_le_pow_left hgt.le 4
                have h2 : (r ^ 3) ^ 4 = (r ^ 4) ^ 3 := by ring
                have h3 : (r ^ 4) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hr_lo 3
                omega
              have hle' : (r : ℝ) ^ 3 ≤ (S.card : ℝ) := by exact_mod_cast hle
              rw [mul_comm (wt p Z S)]
              exact mul_le_mul_of_nonneg_right hle' (hwt0 S)
        _ ≤ ∑ S ∈ Z.powerset, wt p Z S * (S.card : ℝ) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun S _ _ => mul_nonneg (hwt0 S) (Nat.cast_nonneg _))
    rw [sum_wt_card] at hmarkov
    have hn_lt : (n : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hr_hi
    have hnum : p * (n : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 3 / 4 := by
      dsimp only [p]
      rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hcube : 3 * ((r + 1 : ℕ) : ℝ) ^ 3 < 4 * (r : ℝ) ^ 3 := by
      have hr20' : (20 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr20
      push_cast
      nlinarith [sq_nonneg ((r : ℝ) - 20)]
    have hfinal : ((r : ℝ) ^ 3) * ∑ S ∈ Bad1, wt p Z S < ((r : ℝ) ^ 3) * (1 / 3) := by
      linarith
    exact lt_of_mul_lt_mul_left hfinal (by positivity)
  have hB2 : ∑ S ∈ Bad2, wt p Z S < 1 / 3 := by
    by_cases hQ0 : Q.card = 0
    · have hEmpty : Bad2 = ∅ := by
        rw [filter_eq_empty_iff]
        intro S _
        omega
      rw [hEmpty, sum_empty]
      norm_num
    · have hQpos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hQ0)
      have hmarkov :
          ((Q.card : ℝ) / 2) * ∑ S ∈ Bad2, wt p Z S ≤
            ∑ S ∈ Z.powerset,
              wt p Z S * ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ) := by
        rw [mul_sum]
        calc
          ∑ S ∈ Bad2, ((Q.card : ℝ) / 2) * wt p Z S
              ≤ ∑ S ∈ Bad2,
                  wt p Z S * ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ) := by
                refine sum_le_sum fun S hS => ?_
                have hlt : 2 * (Q.filter (fun F => Disjoint F S)).card < Q.card :=
                  (mem_filter.mp hS).2
                have hpart :
                    (Q.filter (fun F => Disjoint F S)).card +
                      (Q.filter (fun F => ¬ Disjoint F S)).card = Q.card := by
                  rw [← card_union_of_disjoint]
                  · congr 1; ext F; simp only [mem_union, mem_filter]; tauto
                  · exact disjoint_left.mpr fun F h1 h2 =>
                      (mem_filter.mp h2).2 (mem_filter.mp h1).2
                have hle : Q.card ≤ 2 * (Q.filter (fun F => ¬ Disjoint F S)).card := by omega
                have hle' : (Q.card : ℝ) / 2 ≤ ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ) := by
                  have : (Q.card : ℝ) ≤ 2 * ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ) := by
                    exact_mod_cast hle
                  linarith
                rw [mul_comm (wt p Z S)]
                exact mul_le_mul_of_nonneg_right hle' (hwt0 S)
          _ ≤ ∑ S ∈ Z.powerset,
                wt p Z S * ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ) :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                  (fun S _ _ => mul_nonneg (hwt0 S) (Nat.cast_nonneg _))
      have hexp :
          ∑ S ∈ Z.powerset, wt p Z S * ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ) ≤
            4 * p * (Q.card : ℝ) := by
        have hswap :
            ∑ S ∈ Z.powerset, wt p Z S * ((Q.filter (fun F => ¬ Disjoint F S)).card : ℝ) =
              ∑ F ∈ Q, ∑ S ∈ Z.powerset, wt p Z S * (if Disjoint F S then (0 : ℝ) else 1) := by
          trans ∑ S ∈ Z.powerset, ∑ F ∈ Q, wt p Z S * (if Disjoint F S then (0 : ℝ) else 1)
          · refine sum_congr rfl fun S _ => ?_
            rw [← mul_sum]
            congr 1
            have hboole :
                ∑ F ∈ Q, (if Disjoint F S then (0 : ℝ) else 1) =
                  ∑ F ∈ Q, (if ¬ Disjoint F S then (1 : ℝ) else 0) :=
              sum_congr rfl fun F _ => by split_ifs <;> simp_all
            rw [hboole, sum_boole]
          · exact sum_comm
        rw [hswap]
        calc
          ∑ F ∈ Q, ∑ S ∈ Z.powerset, wt p Z S * (if Disjoint F S then (0 : ℝ) else 1)
              = ∑ F ∈ Q, (1 - (1 - p) ^ 4) := by
                refine sum_congr rfl fun F hF => ?_
                rw [sum_wt_not_disjoint p (hQ F hF).1, (hQ F hF).2]
          _ ≤ ∑ _F ∈ Q, (4 * p) :=
                sum_le_sum fun _ _ => one_sub_pow_four_le hp0 hp1
          _ = 4 * p * (Q.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      have h8p : 8 * p < 1 / 3 := by
        dsimp only [p]
        have hr20' : (20 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr20
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        push_cast
        linarith
      have hle : ∑ S ∈ Bad2, wt p Z S ≤ 8 * p := by
        have hcomb : ((Q.card : ℝ) / 2) * ∑ S ∈ Bad2, wt p Z S ≤ ((Q.card : ℝ) / 2) * (8 * p) := by
          linarith
        exact le_of_mul_le_mul_left hcomb (by positivity)
      linarith
  have hB3_each : ∀ x ∈ Z, ∑ S ∈ Bad3 x, wt p Z S < 1 / (3 * (n : ℝ)) := by
    intro x hx
    let Qx : Finset (Finset α) := Q.filter (fun F => x ∈ F)
    let 𝒯 : Finset (Finset α) := Qx.image (fun F => F.erase x)
    have hTsub : ∀ T ∈ 𝒯, T ⊆ Z := by
      intro T hT
      obtain ⟨F, hF, rfl⟩ := mem_image.mp hT
      exact (erase_subset x F).trans (hQ F (mem_filter.mp hF).1).1
    have hTcard : ∀ T ∈ 𝒯, T.card = 3 := by
      intro T hT
      obtain ⟨F, hF, rfl⟩ := mem_image.mp hT
      obtain ⟨hFQ, hxF⟩ := mem_filter.mp hF
      rw [card_erase_of_mem hxF, (hQ F hFQ).2]
    have hTdisj : (𝒯 : Set (Finset α)).PairwiseDisjoint id := by
      intro T₁ hT₁ T₂ hT₂ hne
      obtain ⟨F₁, hF₁, rfl⟩ := mem_image.mp hT₁
      obtain ⟨F₂, hF₂, rfl⟩ := mem_image.mp hT₂
      obtain ⟨hF₁Q, hxF₁⟩ := mem_filter.mp hF₁
      obtain ⟨hF₂Q, hxF₂⟩ := mem_filter.mp hF₂
      refine disjoint_left.mpr fun y hy₁ hy₂ => ?_
      have hyne : y ≠ x := (mem_erase.mp hy₁).1
      have hFeq : F₁ = F₂ :=
        hlin F₁ hF₁Q F₂ hF₂Q x hxF₁ y (mem_erase.mp hy₁).2 hyne.symm hxF₂
          (mem_erase.mp hy₂).2
      exact hne (congrArg (fun F => F.erase x) hFeq)
    have hTsize : 𝒯.card = Qx.card := by
      refine card_image_of_injOn ?_
      intro F₁ hF₁ F₂ hF₂ heq
      have hx₁ := (mem_filter.mp hF₁).2
      have hx₂ := (mem_filter.mp hF₂).2
      simpa only [insert_erase hx₁, insert_erase hx₂] using
        congrArg (insert x) heq
    have hYeq : ∀ S : Finset α,
        (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card =
          (𝒯.filter (fun T => T ⊆ S)).card := by
      intro S
      have hfilt :
          𝒯.filter (fun T => T ⊆ S) =
            (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).image (fun F => F.erase x) := by
        ext T
        simp only [mem_filter, mem_image, 𝒯, Qx]
        constructor
        · rintro ⟨⟨F, ⟨hFQ, hxF⟩, rfl⟩, hTS⟩
          exact ⟨F, ⟨hFQ, hxF, hTS⟩, rfl⟩
        · rintro ⟨F, ⟨hFQ, hxF, hTS⟩, rfl⟩
          exact ⟨⟨F, ⟨hFQ, hxF⟩, rfl⟩, hTS⟩
      rw [hfilt]
      symm
      refine card_image_of_injOn ?_
      intro F₁ hF₁ F₂ hF₂ heq
      have hx₁ := (mem_filter.mp hF₁).2.1
      have hx₂ := (mem_filter.mp hF₂).2.1
      simpa only [insert_erase hx₁, insert_erase hx₂] using
        congrArg (insert x) heq
    have hchernoff :
        ∑ S ∈ Bad3 x, wt p Z S ≤ (2 : ℝ) ^ k * (1 - p ^ 3 / 2) ^ 𝒯.card := by
      have h1 :
          ((1 / 2 : ℝ) ^ k) * ∑ S ∈ Bad3 x, wt p Z S ≤
            ∑ S ∈ Z.powerset,
              wt p Z S * (1 / 2 : ℝ) ^ (𝒯.filter (fun T => T ⊆ S)).card := by
        rw [mul_sum]
        calc
          ∑ S ∈ Bad3 x, (1 / 2 : ℝ) ^ k * wt p Z S
              ≤ ∑ S ∈ Bad3 x,
                  wt p Z S * (1 / 2 : ℝ) ^ (𝒯.filter (fun T => T ⊆ S)).card := by
                refine sum_le_sum fun S hS => ?_
                have hle : (𝒯.filter (fun T => T ⊆ S)).card ≤ k := by
                  rw [← hYeq S]
                  exact (mem_filter.mp hS).2
                have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (𝒯.filter (fun T => T ⊆ S)).card :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
                rw [mul_comm (wt p Z S)]
                exact mul_le_mul_of_nonneg_right hpow (hwt0 S)
          _ ≤ ∑ S ∈ Z.powerset,
                wt p Z S * (1 / 2 : ℝ) ^ (𝒯.filter (fun T => T ⊆ S)).card :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                  (fun S _ _ => mul_nonneg (hwt0 S) (by positivity))
      rw [sum_wt_pow_half p 𝒯 Z hTsub hTcard hTdisj] at h1
      have hinv : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
      rw [← mul_assoc, hinv, one_mul] at h2
      exact h2
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1me : 1 - p ^ 3 / 2 ≤ Real.exp (-(p ^ 3 / 2)) := by
      linarith [Real.add_one_le_exp (-(p ^ 3 / 2))]
    have h1m0 : 0 ≤ 1 - p ^ 3 / 2 := by
      have : p ^ 3 ≤ 1 := pow_le_one₀ hp0 hp1
      linarith
    have hexp_bound :
        (2 : ℝ) ^ k * (1 - p ^ 3 / 2) ^ 𝒯.card ≤
          Real.exp ((k : ℝ) - (𝒯.card : ℝ) * (p ^ 3 / 2)) := by
      calc
        (2 : ℝ) ^ k * (1 - p ^ 3 / 2) ^ 𝒯.card
            ≤ (Real.exp 1) ^ k * (Real.exp (-(p ^ 3 / 2))) ^ 𝒯.card :=
              mul_le_mul (pow_le_pow_left₀ (by norm_num) h2e k)
                (pow_le_pow_left₀ h1m0 h1me 𝒯.card) (pow_nonneg h1m0 _) (by positivity)
        _ = Real.exp ((k : ℝ) * 1) * Real.exp ((𝒯.card : ℝ) * (-(p ^ 3 / 2))) := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        _ = Real.exp ((k : ℝ) - (𝒯.card : ℝ) * (p ^ 3 / 2)) := by
              rw [← Real.exp_add]; ring_nf
    have hmu : η / 128 * (r : ℝ) ≤ (𝒯.card : ℝ) * p ^ 3 := by
      have hdeg' : η * (n : ℝ) ≤ (𝒯.card : ℝ) := by
        rw [hTsize]
        exact hdeg x hx
      have hnr : (r : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hr_lo
      have hrat : (r : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 ≤ 2 * (r : ℝ) ^ 4 := by
        have hr20' : (20 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr20
        push_cast
        nlinarith [sq_nonneg ((r : ℝ) - 20), sq_nonneg (r : ℝ)]
      have h1 : η / 128 * (r : ℝ) ≤ η * (n : ℝ) * p ^ 3 := by
        dsimp only [p]
        rw [div_pow, one_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
        have hp3 : (4 * ((r + 1 : ℕ) : ℝ)) ^ 3 = 64 * ((r + 1 : ℕ) : ℝ) ^ 3 := by ring
        rw [hp3]
        nlinarith [mul_le_mul_of_nonneg_left hnr hη.le, mul_le_mul_of_nonneg_left hrat hη.le]
      exact h1.trans (mul_le_mul_of_nonneg_right hdeg' (by positivity))
    have hk_le : (k : ℝ) ≤ η / 512 * (r : ℝ) :=
      Nat.floor_le (by positivity)
    let y : ℝ := η / 2560 * (r : ℝ)
    have hy0 : 0 < y := by positivity
    have hexp_neg : (k : ℝ) - (𝒯.card : ℝ) * (p ^ 3 / 2) ≤ -(5 * y) := by
      dsimp only [y]
      linarith
    have hy5 : y ^ 5 ≤ Real.exp (5 * y) := by
      calc
        y ^ 5 ≤ (Real.exp y) ^ 5 :=
          pow_le_pow_left₀ hy0.le (by linarith [Real.add_one_le_exp y]) 5
        _ = Real.exp ((5 : ℕ) * y) := (Real.exp_nat_mul y 5).symm
        _ = Real.exp (5 * y) := by norm_num
    have hinv_le : Real.exp (-(5 * y)) ≤ (y ^ 5)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) hy5
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := lt_of_lt_of_le (by positivity) hr_lo
      exact_mod_cast this
    have hn_ub : (n : ℝ) < 16 * (r : ℝ) ^ 4 := by
      have h1 : (n : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hr_hi
      have hr1 : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
        have hr20' : (20 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr20
        push_cast; linarith
      have h2 : ((r + 1 : ℕ) : ℝ) ^ 4 ≤ (2 * (r : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hr1 4
      linarith [show (2 * (r : ℝ)) ^ 4 = 16 * (r : ℝ) ^ 4 by ring]
    have hy5_big : 3 * (n : ℝ) < y ^ 5 := by
      have h1 : 3 * (n : ℝ) < 48 * (r : ℝ) ^ 4 := by linarith
      have h2 : 48 * (r : ℝ) ^ 4 < y ^ 5 := by
        dsimp only [y]
        have h3 : 48 * (2560 / η) ^ 5 * (η / 2560) ^ 5 = 48 := by
          field_simp
        have h4 : 48 * (r : ℝ) ^ 4 < (r : ℝ) * (η / 2560) ^ 5 * (r : ℝ) ^ 4 := by
          have := mul_lt_mul_of_pos_right hr_big (by positivity : (0 : ℝ) < (η / 2560) ^ 5 * (r : ℝ) ^ 4)
          have hL : 48 * (2560 / η) ^ 5 * ((η / 2560) ^ 5 * (r : ℝ) ^ 4) = 48 * (r : ℝ) ^ 4 := by
            field_simp
          linarith
        calc
          48 * (r : ℝ) ^ 4 < (r : ℝ) * (η / 2560) ^ 5 * (r : ℝ) ^ 4 := h4
          _ = (η / 2560 * (r : ℝ)) ^ 5 := by ring
      linarith
    have hlt_inv : (y ^ 5)⁻¹ < 1 / (3 * (n : ℝ)) := by
      rw [one_div]
      exact inv_strictAnti₀ (by positivity) hy5_big
    exact ((hchernoff.trans hexp_bound).trans (Real.exp_le_exp.mpr hexp_neg)).trans_lt
      (hinv_le.trans_lt hlt_inv)
  let Bad : Finset (Finset α) := Bad1 ∪ Bad2 ∪ Z.biUnion Bad3
  have hBad_lt : ∑ S ∈ Bad, wt p Z S < 1 := by
    have h1 : ∑ S ∈ Bad, wt p Z S ≤
        ∑ S ∈ Bad1, wt p Z S + ∑ S ∈ Bad2, wt p Z S + ∑ x ∈ Z, ∑ S ∈ Bad3 x, wt p Z S := by
      have hunion : ∀ A B : Finset (Finset α),
          ∑ S ∈ A ∪ B, wt p Z S ≤ ∑ S ∈ A, wt p Z S + ∑ S ∈ B, wt p Z S := by
        intro A B
        have h := sum_union_inter (s₁ := A) (s₂ := B) (f := wt p Z)
        have hnn : 0 ≤ ∑ S ∈ A ∩ B, wt p Z S := sum_nonneg fun S _ => hwt0 S
        linarith
      have hu1 := hunion (Bad1 ∪ Bad2) (Z.biUnion Bad3)
      have hu2 := hunion Bad1 Bad2
      have hbi : ∀ T : Finset α,
          ∑ S ∈ T.biUnion Bad3, wt p Z S ≤ ∑ x ∈ T, ∑ S ∈ Bad3 x, wt p Z S := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [biUnion_insert, sum_insert hx]
          exact (hunion (Bad3 x) (s.biUnion Bad3)).trans (add_le_add le_rfl ih)
      have hu3 := hbi Z
      linarith
    have hB3_sum : ∑ x ∈ Z, ∑ S ∈ Bad3 x, wt p Z S < 1 / 3 := by
      have hZne : Z.Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro hZe
        have : n = 0 := by simp [n, hZe]
        have : 0 < n := lt_of_lt_of_le (by positivity) hr_lo
        omega
      calc
        ∑ x ∈ Z, ∑ S ∈ Bad3 x, wt p Z S
            < ∑ _x ∈ Z, (1 / (3 * (n : ℝ))) := sum_lt_sum_of_nonempty hZne hB3_each
        _ = (n : ℝ) * (1 / (3 * (n : ℝ))) := by rw [sum_const, nsmul_eq_mul]
        _ = 1 / 3 := by
              have hn0 : (n : ℝ) ≠ 0 := by
                have : 0 < n := lt_of_lt_of_le (by positivity) hr_lo
                exact_mod_cast this.ne'
              field_simp
    linarith
  have hex : ∃ S ∈ Z.powerset, S ∉ Bad := by
    by_contra hall
    push Not at hall
    have hsub : Z.powerset ⊆ Bad := fun S hS => hall S hS
    have hle : ∑ S ∈ Z.powerset, wt p Z S ≤ ∑ S ∈ Bad, wt p Z S :=
      sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => hwt0 S)
    rw [sum_wt] at hle
    linarith
  obtain ⟨S, hSpow, hSnotBad⟩ := hex
  have hSZ : S ⊆ Z := mem_powerset.mp hSpow
  have hnot1 : S ∉ Bad1 := fun h => hSnotBad (mem_union_left _ (mem_union_left _ h))
  have hnot2 : S ∉ Bad2 := fun h => hSnotBad (mem_union_left _ (mem_union_right _ h))
  have hnot3 : ∀ x ∈ Z, S ∉ Bad3 x := fun x hx h =>
    hSnotBad (mem_union_right _ (mem_biUnion.mpr ⟨x, hx, h⟩))
  refine ⟨S, hSZ, ?_, ?_, ?_⟩
  · simp only [Bad1, mem_filter, hSpow, true_and, not_lt] at hnot1
    exact hnot1
  · simp only [Bad2, mem_filter, hSpow, true_and, not_lt] at hnot2
    exact hnot2
  · intro x hx
    have hxZ : x ∈ Z := (mem_sdiff.mp hx).1
    have hgt : k < (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card := by
      have h := hnot3 x hxZ
      simp only [Bad3, mem_filter, hSpow, true_and, not_le] at h
      exact h
    have hnk : n ≤ (k + 1) ^ 5 := by
      have hk1 : η / 512 * (r : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one (η / 512 * (r : ℝ))
      have hn_lt : (n : ℝ) < 16 * (r : ℝ) ^ 4 := by
        have h1 : (n : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hr_hi
        have hr1 : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
          have hr20' : (20 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr20
          push_cast; linarith
        have h2 : ((r + 1 : ℕ) : ℝ) ^ 4 ≤ (2 * (r : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hr1 4
        linarith [show (2 * (r : ℝ)) ^ 4 = 16 * (r : ℝ) ^ 4 by ring]
      have hr_big2 : 16 * (512 / η) ^ 5 < (r : ℝ) := by
        have hle : 16 * (512 / η) ^ 5 ≤ 48 * (2560 / η) ^ 5 := by
          have : (512 / η) ^ 5 ≤ (2560 / η) ^ 5 :=
            pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) 5
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 512 / η) 5]
        linarith
      have hpow_lt : 16 * (r : ℝ) ^ 4 < (η / 512 * (r : ℝ)) ^ 5 := by
        have := mul_lt_mul_of_pos_right hr_big2 (by positivity : (0 : ℝ) < (η / 512) ^ 5 * (r : ℝ) ^ 4)
        have hL : 16 * (512 / η) ^ 5 * ((η / 512) ^ 5 * (r : ℝ) ^ 4) = 16 * (r : ℝ) ^ 4 := by
          field_simp
        have hR : (r : ℝ) * ((η / 512) ^ 5 * (r : ℝ) ^ 4) = (η / 512 * (r : ℝ)) ^ 5 := by ring
        linarith
      have hreal : (n : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 5 := by
        calc
          (n : ℝ) < 16 * (r : ℝ) ^ 4 := hn_lt
          _ < (η / 512 * (r : ℝ)) ^ 5 := hpow_lt
          _ < ((k + 1 : ℕ) : ℝ) ^ 5 := pow_lt_pow_left₀ hk1 (by positivity) (by norm_num)
      exact_mod_cast hreal.le
    exact hnk.trans (Nat.pow_le_pow_left hgt 5)
