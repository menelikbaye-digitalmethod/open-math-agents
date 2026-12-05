import FormalConjectures.ErdosProblems.«963»

-- Reduction Erdos963.erdos_963.parts.ii.R3
-- Credit: @sntntHb (thanks to @PostRoadDotDev and @jleguina for task-board notes on sign folding and positive real thresholds)

namespace OMA.R_Erdos963_erdos_963_parts_ii_R3

open Finset

def H1 : Prop :=
  ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) → 4 ≤ P.card → P.card ≤ 63 →
    ∃ B ⊆ P, Nat.log 2 P.card + 1 ≤ B.card ∧ AddDissociated (B : Set ℝ)

def H2 : Prop :=
  ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) → 64 ≤ P.card →
    ∃ B ⊆ P, Nat.log 2 P.card + 1 ≤ B.card ∧ AddDissociated (B : Set ℝ)

lemma addDissociated_image_sign {B₀ : Finset ℝ} (hpos : ∀ x ∈ B₀, 0 < x)
    (hdiss : AddDissociated (B₀ : Set ℝ)) (g : ℝ → ℝ)
    (hg : ∀ x ∈ B₀, g x = x ∨ g x = -x) :
    AddDissociated ((B₀.image g : Finset ℝ) : Set ℝ) := by
  classical
  have hinj : Set.InjOn g (B₀ : Set ℝ) := by
    intro x hx y hy hxy
    have hx' : |g x| = x := by
      rcases hg x (mem_coe.1 hx) with h | h <;> simp [h, abs_of_pos (hpos x (mem_coe.1 hx))]
    have hy' : |g y| = y := by
      rcases hg y (mem_coe.1 hy) with h | h <;> simp [h, abs_of_pos (hpos y (mem_coe.1 hy))]
    rw [← hx', ← hy', hxy]
  by_contra hnd
  obtain ⟨t, u, ht, hu, htu, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.1 hnd
  rw [coe_subset] at ht hu
  let t₀ := B₀.filter fun x => (g x ∈ t ∧ g x = x) ∨ (g x ∈ u ∧ g x = -x)
  let u₀ := B₀.filter fun x => (g x ∈ u ∧ g x = x) ∨ (g x ∈ t ∧ g x = -x)
  have hpoint : ∀ x ∈ B₀,
      (if x ∈ t₀ then x else 0) - (if x ∈ u₀ then x else 0) =
      (if g x ∈ t then g x else 0) - (if g x ∈ u then g x else 0) := by
    intro x hx
    have hx0 : 0 < x := hpos x hx
    have hnotboth : ¬ (g x ∈ t ∧ g x ∈ u) := fun ⟨h1, h2⟩ => disjoint_left.1 htu h1 h2
    have hne_neg : x ≠ -x := by linarith
    rcases hg x hx with hgx | hgx
    · by_cases hgt : x ∈ t <;> by_cases hgu : x ∈ u
      · exact False.elim (hnotboth ⟨by rwa [hgx], by rwa [hgx]⟩)
      · simp [t₀, u₀, hx, hgt, hgu, hgx, hne_neg]
      · simp [t₀, u₀, hx, hgt, hgu, hgx, hne_neg]
      · simp [t₀, u₀, hx, hgt, hgu, hgx, hne_neg]
    · by_cases hgt : -x ∈ t <;> by_cases hgu : -x ∈ u
      · exact False.elim (hnotboth ⟨by rwa [hgx], by rwa [hgx]⟩)
      · simp [t₀, u₀, hx, hgt, hgu, hgx, hne_neg.symm]
      · simp [t₀, u₀, hx, hgt, hgu, hgx, hne_neg.symm]
      · simp [t₀, u₀, hx, hgt, hgu, hgx, hne_neg.symm]
  have hsum₀ : ∑ x ∈ t₀, x = ∑ x ∈ u₀, x := by
    have h1 : ∑ x ∈ t₀, x - ∑ x ∈ u₀, x =
        ∑ x ∈ B₀, ((if x ∈ t₀ then x else 0) - (if x ∈ u₀ then x else 0)) := by
      rw [sum_sub_distrib, sum_ite_mem, sum_ite_mem,
        inter_eq_right.2 (filter_subset _ _), inter_eq_right.2 (filter_subset _ _)]
    have h2 : ∑ x ∈ B₀, ((if g x ∈ t then g x else 0) - (if g x ∈ u then g x else 0)) =
        ∑ y ∈ t, y - ∑ y ∈ u, y := by
      rw [← sum_image (f := fun y => (if y ∈ t then y else 0) - (if y ∈ u then y else 0)) hinj,
        sum_sub_distrib, sum_ite_mem, sum_ite_mem, inter_eq_right.2 ht, inter_eq_right.2 hu]
    have h3 := sum_congr rfl hpoint
    linarith
  have ht0_eq_u0 : t₀ = u₀ := hdiss (coe_subset.2 (filter_subset _ _)) (coe_subset.2 (filter_subset _ _)) hsum₀
  apply hne
  ext y
  constructor
  · intro hyt
    obtain ⟨x, hxB, rfl⟩ := mem_image.1 (ht hyt)
    rcases hg x hxB with hgx | hgx
    · have : x ∈ t₀ := mem_filter.2 ⟨hxB, Or.inl ⟨hyt, hgx⟩⟩
      rw [ht0_eq_u0] at this
      rcases (mem_filter.1 this).2 with ⟨hgu, _⟩ | ⟨_, hneg⟩
      · exact hgu
      · linarith [hpos x hxB]
    · have : x ∈ u₀ := mem_filter.2 ⟨hxB, Or.inr ⟨hyt, hgx⟩⟩
      rw [← ht0_eq_u0] at this
      rcases (mem_filter.1 this).2 with ⟨_, hpos'⟩ | ⟨hgu, _⟩
      · linarith [hpos x hxB]
      · exact hgu
  · intro hyu
    obtain ⟨x, hxB, rfl⟩ := mem_image.1 (hu hyu)
    rcases hg x hxB with hgx | hgx
    · have : x ∈ u₀ := mem_filter.2 ⟨hxB, Or.inl ⟨hyu, hgx⟩⟩
      rw [← ht0_eq_u0] at this
      rcases (mem_filter.1 this).2 with ⟨hgt, _⟩ | ⟨_, hneg⟩
      · exact hgt
      · linarith [hpos x hxB]
    · have : x ∈ t₀ := mem_filter.2 ⟨hxB, Or.inr ⟨hyu, hgx⟩⟩
      rw [ht0_eq_u0] at this
      rcases (mem_filter.1 this).2 with ⟨_, hpos'⟩ | ⟨hgt, _⟩
      · linarith [hpos x hxB]
      · exact hgt

theorem main : H1 → H2 → type_of% @Erdos963.erdos_963.parts.ii := by
  classical
  intro h1 h2 n hn1
  refine Erdos963.le_f fun A hA => ?_
  let P : Finset ℝ := (A.erase 0).image abs
  have hPpos : ∀ x ∈ P, 0 < x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    exact abs_pos.2 (mem_erase.1 ha).1
  have hn_le : n ≤ 2 * P.card + 1 := by
    have her_sub : A.erase 0 ⊆ P.biUnion (fun x => ({x, -x} : Finset ℝ)) := by
      intro a ha
      refine mem_biUnion.2 ⟨|a|, mem_image.2 ⟨a, ha, rfl⟩, ?_⟩
      rcases abs_choice a with h | h <;> simp [h]
    have her_card : (A.erase 0).card ≤ 2 * P.card := by
      calc (A.erase 0).card ≤ (P.biUnion fun x => ({x, -x} : Finset ℝ)).card := card_le_card her_sub
        _ ≤ ∑ x ∈ P, ({x, -x} : Finset ℝ).card := card_biUnion_le
        _ ≤ ∑ _ ∈ P, 2 := sum_le_sum fun x _ => card_le_two
        _ = 2 * P.card := by simp [mul_comm]
    have hA_sub : A ⊆ insert 0 (A.erase 0) := fun a ha => by
      by_cases h0 : a = 0 <;> simp [h0, ha]
    have hA_card : A.card ≤ (A.erase 0).card + 1 :=
      (card_le_card hA_sub).trans (card_insert_le _ _)
    omega
  let g : ℝ → ℝ := fun x => if x ∈ A then x else -x
  have hg_mem : ∀ x ∈ P, g x ∈ A ∧ (g x = x ∨ g x = -x) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    have haA : a ∈ A := mem_of_mem_erase ha
    by_cases hpos_a : |a| ∈ A
    · exact ⟨by simp [g, hpos_a], Or.inl (by simp [g, hpos_a])⟩
    · have hneg_a : -|a| ∈ A := by
        rcases abs_choice a with h | h
        · rw [h] at hpos_a; exact absurd haA hpos_a
        · rw [h]; simpa using haA
      exact ⟨by simp [g, hpos_a, hneg_a], Or.inr (by simp [g, hpos_a])⟩
  have liftB : ∀ B₀ ⊆ P, AddDissociated (B₀ : Set ℝ) →
      ∃ B ⊆ A, B.card = B₀.card ∧ AddDissociated (B : Set ℝ) := by
    intro B₀ hB₀P hd₀
    have hinj : Set.InjOn g (B₀ : Set ℝ) := by
      intro x hx y hy hxy
      have hx' : |g x| = x := by
        rcases (hg_mem x (hB₀P hx)).2 with h | h <;> simp [h, abs_of_pos (hPpos x (hB₀P hx))]
      have hy' : |g y| = y := by
        rcases (hg_mem y (hB₀P hy)).2 with h | h <;> simp [h, abs_of_pos (hPpos y (hB₀P hy))]
      rw [← hx', ← hy', hxy]
    refine ⟨B₀.image g, image_subset_iff.2 fun x hx => (hg_mem x (hB₀P hx)).1,
      card_image_of_injOn hinj,
      addDissociated_image_sign (fun x hx => hPpos x (hB₀P hx)) hd₀ g fun x hx => (hg_mem x (hB₀P hx)).2⟩
  by_cases hP4 : 4 ≤ P.card
  · have hB₀ : ∃ B₀ ⊆ P, Nat.log 2 P.card + 1 ≤ B₀.card ∧ AddDissociated (B₀ : Set ℝ) := by
      by_cases hP64 : 64 ≤ P.card
      · exact h2 P hPpos hP64
      · exact h1 P hPpos hP4 (by omega)
    obtain ⟨B₀, hB₀P, hB₀card, hd₀⟩ := hB₀
    obtain ⟨B, hBA, hBcard, hd⟩ := liftB B₀ hB₀P hd₀
    have hlog_n : Nat.log 2 n ≤ Nat.log 2 P.card + 1 := by
      have hlt_pow : P.card < 2 ^ (Nat.log 2 P.card + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) P.card
      have hn_lt : n < 2 ^ (Nat.log 2 P.card + 2) := by
        have : 2 ^ (Nat.log 2 P.card + 2) = 2 * 2 ^ (Nat.log 2 P.card + 1) := by ring
        omega
      exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) hn_lt)
    exact ⟨B, hBA, by omega, hd⟩
  · by_cases hn_eq1 : n = 1
    · subst hn_eq1
      exact ⟨∅, empty_subset _, by simp, by simp⟩
    have hP1 : 1 ≤ P.card := by omega
    by_cases hn_le3 : n ≤ 3
    · obtain ⟨x, hxP⟩ := card_pos.1 (by omega : 0 < P.card)
      obtain ⟨B, hBA, hBcard, hd⟩ := liftB {x} (singleton_subset_iff.2 hxP) (by
        rw [coe_singleton]; exact addDissociated_singleton.2 (ne_of_gt (hPpos x hxP)))
      have hlog : Nat.log 2 n = 1 :=
        le_antisymm (Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (by omega : n < 2 ^ 2)))
          (Nat.le_log_of_pow_le (by norm_num) (by omega))
      exact ⟨B, hBA, by simp [hlog, hBcard], hd⟩
    · have hP2 : 2 ≤ P.card := by omega
      obtain ⟨x, y, hxP, hyP, hxy⟩ := one_lt_card_iff.1 (by omega : 1 < P.card)
      have hd2 : AddDissociated (({x, y} : Finset ℝ) : Set ℝ) := by
        by_contra hnd
        obtain ⟨t, u, ht, hu, htu, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.1 hnd
        rw [coe_subset] at ht hu
        have hx0 := hPpos x hxP
        have hy0 := hPpos y hyP
        have hcases : ∀ S ⊆ ({x, y} : Finset ℝ), S = ∅ ∨ S = {x} ∨ S = {y} ∨ S = {x, y} := by
          intro S hS
          by_cases hxs : x ∈ S
          · rcases subset_singleton_iff.1 (subset_insert_iff.1 hS) with he | he
            · right; left; ext z; simp only [mem_singleton]; refine ⟨fun hz => ?_, ?_⟩
              · by_contra hzx; have : z ∈ S.erase x := mem_erase.2 ⟨hzx, hz⟩; simp [he] at this
              · rintro rfl; exact hxs
            · right; right; right; ext z; simp only [mem_insert, mem_singleton]
              refine ⟨fun hz => by simpa using hS hz, fun hz => ?_⟩
              rcases hz with rfl | rfl
              · exact hxs
              · have : z ∈ S.erase x := by rw [he]; simp
                exact mem_of_mem_erase this
          · rcases subset_singleton_iff.1 ((subset_insert_iff_of_notMem hxs).1 hS) with rfl | rfl
            · left; rfl
            · right; right; left; rfl
        rcases hcases t ht with rfl | rfl | rfl | rfl <;>
          rcases hcases u hu with rfl | rfl | rfl | rfl
        all_goals try exact hne rfl
        all_goals simp only [sum_empty, sum_singleton, sum_pair hxy] at hsum
        all_goals try linarith
        · exact absurd (by linarith : x = y) hxy
        · exact absurd (by linarith : x = y) hxy
      obtain ⟨B, hBA, hBcard, hd⟩ := liftB {x, y} (insert_subset hxP (singleton_subset_iff.2 hyP)) hd2
      have hlog : Nat.log 2 n = 2 :=
        le_antisymm (Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (by omega : n < 2 ^ 3)))
          (Nat.le_log_of_pow_le (by norm_num) (by omega))
      rw [card_pair hxy] at hBcard
      exact ⟨B, hBA, by omega, hd⟩

end OMA.R_Erdos963_erdos_963_parts_ii_R3
