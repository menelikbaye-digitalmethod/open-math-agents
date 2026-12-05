import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
Each line prescribes a role on each of four distinct points. A single coloring
honors all four prescriptions on at least one line in 256, even when a point
has witnesses from several different anchor blocks. A weighted pruning lemma
then retains at least half those lines and gives minimum degree on every part.
-/

open Finset EuclideanGeometry
open scoped Classical

namespace OMA.PrescribedRoleCore

/-- An edge prescribing k distinct vertices has exactly one acceptable coloring
in k^k. Colors of the other vertices are free. -/
private theorem color_count {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ} [NeZero k]
    (v : Fin k → α) (hv : Function.Injective v) :
    Fintype.card (α → Fin k) =
      k ^ k * (univ.filter (fun c : α → Fin k => ∀ i, c (v i) = i)).card := by
  classical
  let D := univ.image v
  let free : Finset α := univ \ D
  let prescribed := Function.extend v id (fun _ => (0 : Fin k))
  have pin (i : Fin k) : prescribed (v i) = i := hv.extend_apply ..
  let choices (a : α) : Finset (Fin k) := if a ∈ D then {prescribed a} else univ
  have members (i : Fin k) : v i ∈ D := mem_image_of_mem v (mem_univ i)
  have exact_set : (univ.filter (fun c : α → Fin k => ∀ i, c (v i) = i)) =
      Fintype.piFinset choices := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h a
      by_cases ha : a ∈ D
      · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
        simpa [choices, members, pin] using h i
      · simp [choices, ha]
    · intro h i
      simpa [choices, members, pin] using h (v i)
  have sizes (a : α) : (choices a).card = if a ∈ D then 1 else k := by
    by_cases ha : a ∈ D <;> simp [choices, ha]
  have extensions : (Fintype.piFinset choices).card = k ^ free.card := by
    rw [Fintype.card_piFinset]
    simp_rw [sizes]
    rw [prod_ite]
    simp [free, sdiff_eq_filter]
  have domain : D.card = k := by simp [D, card_image_of_injective _ hv]
  have split : D.card + free.card = Fintype.card α := by
    simpa [free, Nat.add_comm] using card_sdiff_add_card_eq_card (subset_univ D)
  rw [exact_set, extensions, Fintype.card_fun, Fintype.card_fin, ← split, pow_add, domain]

/-- One coloring honors prescribed roles on at least one out of every k^k
edges. Each edge has its own ordered list of k distinct vertices. -/
theorem prescribed_coloring {α β : Type*} [DecidableEq α] [Fintype α]
    {k : ℕ} [NeZero k] (E : Finset β) (tag : β → Fin k → α)
    (distinct : ∀ e ∈ E, Function.Injective (tag e)) :
    ∃ c : α → Fin k, E.card ≤
      k ^ k * (E.filter (fun e => ∀ i, c (tag e i) = i)).card := by
  classical
  let good (e : β) (c : α → Fin k) := ∀ i, c (tag e i) = i
  let kept (c : α → Fin k) := (E.filter (fun e => good e c)).card
  obtain ⟨c, _, best⟩ := exists_max_image (univ : Finset (α → Fin k)) kept univ_nonempty
  refine ⟨c, ?_⟩
  have swap : (∑ e ∈ E, (univ.filter (good e)).card) = ∑ b : α → Fin k, kept b :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
  let N := Fintype.card (α → Fin k)
  have total : N * E.card ≤ N * (k ^ k * kept c) := calc
    _ = ∑ _e ∈ E, N := by simp [Nat.mul_comm]
    _ = ∑ e ∈ E, k ^ k * (univ.filter (good e)).card :=
      sum_congr rfl (fun e he => color_count (tag e) (distinct e he))
    _ = k ^ k * ∑ b : α → Fin k, kept b := by rw [← Finset.mul_sum, swap]
    _ ≤ k ^ k * ∑ _b : α → Fin k, kept c :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun b hb => best b hb))
    _ = _ := by simp [N, Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_left total Fintype.card_pos

/-- Maximize the retained edge count less the cost of retained vertices.
Every retained vertex then has its prescribed minimum degree, and the removed
edges cost at most the sum of the thresholds over the removed vertices. -/
theorem weighted_core {α β : Type*} [DecidableEq α] (V : Finset α) (E : Finset β)
    (support : β → Finset α) (w : α → ℝ) (inside : ∀ e ∈ E, support e ⊆ V) :
    ∃ D ⊆ V, ∃ F ⊆ E, (∀ e ∈ F, support e ⊆ D) ∧
      (E.card : ℝ) ≤ F.card + ∑ a ∈ V \ D, w a ∧
      ∀ a ∈ D, w a ≤ ((F.filter (fun e => a ∈ support e)).card : ℝ) := by
  classical
  let active (D : Finset α) := E.filter (fun e => support e ⊆ D)
  let value (D : Finset α) : ℝ := (active D).card - ∑ a ∈ D, w a
  obtain ⟨D, hDV, best⟩ := exists_max_image V.powerset value ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have sub := mem_powerset.mp hDV
  refine ⟨D, sub, active D, filter_subset .., fun _ he => (mem_filter.mp he).2, ?_, ?_⟩
  · have all : active V = E := filter_eq_self.mpr inside
    have h := best V (mem_powerset.mpr (Subset.rfl : V ⊆ V))
    dsimp only [value] at h
    rw [all] at h
    have parts : (∑ a ∈ V \ D, w a) + ∑ a ∈ D, w a = ∑ a ∈ V, w a := sum_sdiff sub
    linarith
  · intro a ha
    have erased : active (D.erase a) = (active D).filter (fun e => a ∉ support e) := by
      ext e
      simp only [active, mem_filter, subset_erase, and_assoc]
    have best' := best (D.erase a) (mem_powerset.mpr ((erase_subset ..).trans sub))
    dsimp only [value] at best'
    rw [erased] at best'
    have cards : (((active D).filter (fun e => a ∈ support e)).card : ℝ) +
        ((active D).filter (fun e => a ∉ support e)).card = (active D).card := by
      exact_mod_cast card_filter_add_card_filter_not (s := active D) (fun e => a ∈ support e)
    have costs := sum_erase_add D w ha
    linarith

private abbrev supported (P : Finset ℝ²) (p : ℝ²) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]

end OMA.PrescribedRoleCore

open OMA.PrescribedRoleCore in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1.H1 := by
  classical
  intro η hη
  refine ⟨η / 512, by positivity, 0, ?_⟩
  intro U _ P _ _ A dense rich
  have witness (e : ↥A) : ∃ v : Fin 4 → ℝ², Function.Injective v ∧
      ∀ i, v i ∈ U ∧ v i ∈ e.val ∧ supported (P i) (v i) :=
    (rich e.val e.prop).2
  choose vertex distinct facts using witness
  let tag (e : ↥A) (i : Fin 4) : ↥U := ⟨vertex e i, (facts e i).1⟩
  obtain ⟨c, hc⟩ := prescribed_coloring (univ : Finset ↥A) tag
    (fun e _ i j he => distinct e (congrArg Subtype.val he))
  let E := (univ : Finset ↥A).filter (fun e => ∀ i, c (tag e i) = i)
  have coloring_count : A.card ≤ 256 * E.card := by
    simpa [E, show (4 : ℕ) ^ 4 = 256 by decide] using hc
  let supp (e : ↥A) := univ.image (vertex e)
  have inside (e : ↥A) (_ : e ∈ E) : supp e ⊆ U := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact (facts e i).1
  let fee : ℝ := η / 512 * U.card
  obtain ⟨D, dsub, F, fsub, survives, loss, degree⟩ :=
    weighted_core U E supp (fun _ => fee) inside
  let color (p : ℝ²) : Fin 4 := if h : p ∈ U then c ⟨p, h⟩ else 0
  let W (i : Fin 4) := D.filter (fun p => color p = i ∧ supported (P i) p)
  let family := F.image (fun e : ↥A => e.val)
  have family_count : family.card = F.card := card_image_of_injective _ Subtype.val_injective
  refine ⟨W, ?_, ?_, ?_, family, ?_, ?_, ?_, ?_⟩
  · exact fun i => (filter_subset _ D).trans dsub
  · intro i j hij
    apply disjoint_left.mpr
    intro p hi hj
    exact hij ((mem_filter.mp hi).2.1.symm.trans (mem_filter.mp hj).2.1)
  · exact fun _ _ hp => (mem_filter.mp hp).2.2
  · intro L hL
    obtain ⟨e, _, rfl⟩ := mem_image.mp hL
    exact e.prop
  · rw [family_count]
    have hc' : (A.card : ℝ) ≤ 256 * E.card := by exact_mod_cast coloring_count
    have hE : η / 256 * (U.card : ℝ)^2 ≤ E.card := by linarith
    have bound : (E.card : ℝ) ≤ F.card + ((U \ D).card : ℝ) * fee := by
      simpa using loss
    have fee_nonneg : 0 ≤ fee := by dsimp [fee]; positivity
    have removed : ((U \ D).card : ℝ) ≤ U.card := by
      exact_mod_cast card_le_card (sdiff_subset (s := U) (t := D))
    have total := mul_le_mul_of_nonneg_right removed fee_nonneg
    dsimp [fee] at bound total
    nlinarith only [hE, bound, total]
  · intro L hL i
    obtain ⟨e, he, rfl⟩ := mem_image.mp hL
    have at_role := (mem_filter.mp (fsub he)).2 i
    have at_color : color (vertex e i) = i := by
      simpa [color, tag, (facts e i).1] using at_role
    exact ⟨vertex e i, mem_filter.mpr
      ⟨survives e he (mem_image_of_mem _ (mem_univ i)), at_color, (facts e i).2.2⟩,
      (facts e i).2.1⟩
  · intro i p hp
    have sub : (F.filter (fun e => p ∈ supp e)).image (fun e : ↥A => e.val) ⊆
        family.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨e, he, rfl⟩ := mem_image.mp hL
      obtain ⟨heF, hpE⟩ := mem_filter.mp he
      obtain ⟨j, _, hj⟩ := mem_image.mp hpE
      exact mem_filter.mpr ⟨mem_image_of_mem _ heF, hj ▸ (facts e j).2.1⟩
    have counts := card_le_card sub
    rw [card_image_of_injective _ Subtype.val_injective] at counts
    exact (degree p (mem_filter.mp hp).1).trans (Nat.cast_le.mpr counts)
