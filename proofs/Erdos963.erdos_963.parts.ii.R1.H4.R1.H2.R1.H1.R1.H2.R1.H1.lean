import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos963.erdos_963.parts.ii.R1.H4.R1.H2.R1.H1.R1.H2.R1.H1: a set of integers congruent to
-- 1 mod 4 with no dissociated 7-subset has at most 32 elements (W33.w33 below).
--
-- Credit. The following lemmas of this file are taken, with their names unchanged, from the merged
-- proof of Erdos963.erdos_963.parts.ii.R1.H2 by @dasante78 (pull 11523; there they are private
-- declarations of the namespace Erdos963H2): Aff, aff_of_card_le_three, aff_neg, aff_four_iff,
-- sorted_list_strict, finset_card_three_sorted, finset_card_four_sorted, mod_two_split,
-- two_adic_split, subset_sum_congr, split_parity, aff_insert_of_split, aff_union_of_split_le_three,
-- exists_aff_four, pair_diff_sum_three, pair_diff_sum_two, exists_aff_five_of_four_four_aux,
-- exists_aff_five, exists_aff_six_of_h3_pair_aux, exists_aff_six_of_h3_pair, exists_aff_six,
-- exists_two_aff_four and exists_two_aff_five. The statement of classify_seven_no_aff_five is the
-- one of that file; its proof here is new. Everything else in this file is ours. The reduction
-- chain above this step is by @MrSeizy (Erdos963.erdos_963.parts.ii.R1) and by us.

open Finset
namespace W33
def Aff (M : Finset ℤ) : Prop :=
  ∀ T ⊆ M, ∀ S ⊆ M, Disjoint T S → T.card = S.card → T.sum id = S.sum id → T = S
lemma aff_of_card_le_three {M : Finset ℤ} (hM : M.card ≤ 3) : Aff M := by
  intro T hT S hS hdisj hc hsum
  have hle : T.card + S.card ≤ M.card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hT hS)
  by_cases h0 : T.card = 0
  · rw [card_eq_zero.mp h0, card_eq_zero.mp (by omega : S.card = 0)]
  · have h1 : T.card = 1 := by omega
    obtain ⟨x, rfl⟩ := card_eq_one.mp h1
    obtain ⟨y, rfl⟩ := card_eq_one.mp (by omega : S.card = 1)
    simp only [sum_singleton, id_eq] at hsum
    rw [hsum]
lemma Aff.mono {M N : Finset ℤ} (h : M ⊆ N) (hN : Aff N) : Aff M :=
  fun T hT S hS hd hc hs => hN T (hT.trans h) S (hS.trans h) hd hc hs
lemma mod_two_split {x r q : ℤ} (h : x ≡ r [ZMOD q]) :
    (x ≡ r [ZMOD 2 * q]) ∨ (x ≡ r + q [ZMOD 2 * q]) := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  by_cases hk0 : k % 2 = 0
  · left
    refine Int.modEq_iff_dvd.mpr ⟨-(k / 2), ?_⟩
    have he : k = 2 * (k / 2) := by omega
    rw [show r - x = -(x - r) by ring, hk]
    nth_rw 1 [he]
    ring
  · right
    refine Int.modEq_iff_dvd.mpr ⟨-(k / 2), ?_⟩
    have he : k = 2 * (k / 2) + 1 := by omega
    rw [show r + q - x = q - (x - r) by ring, hk]
    nth_rw 1 [he]
    ring
lemma two_adic_split {X : Finset ℤ} (hX : 2 ≤ X.card) :
    ∃ (X₀ X₁ : Finset ℤ) (q r : ℤ), 0 < q ∧ X₀ ⊆ X ∧ X₁ ⊆ X ∧ Disjoint X₀ X₁ ∧
      X₀ ∪ X₁ = X ∧ X₀.Nonempty ∧ X₁.Nonempty ∧ X₁.card ≤ X₀.card ∧
      (∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) ∧ (∀ x ∈ X₁, x ≡ r + q [ZMOD 2 * q]) := by
  classical
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := one_lt_card.mp (show 1 < X.card by omega)
  let bad (m : ℕ) : Prop := ¬ (∀ x ∈ X, x ≡ x₀ [ZMOD (2 : ℤ) ^ m])
  have hex : ∃ m, bad m := by
    refine ⟨(x₀ - x₁).natAbs, ?_⟩
    intro hall
    have hd := (hall x₁ hx₁).dvd
    have hd' : (2 : ℕ) ^ (x₀ - x₁).natAbs ∣ (x₀ - x₁).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    have hp : 0 < (x₀ - x₁).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have hle := Nat.le_of_dvd hp hd'
    have hlt : (x₀ - x₁).natAbs < 2 ^ (x₀ - x₁).natAbs := Nat.lt_two_pow_self
    omega
  let m := Nat.find hex
  have hm0 : 0 < m := by
    by_contra h
    have hm : m = 0 := by omega
    have hf : bad m := Nat.find_spec hex
    rw [hm] at hf
    exact hf (fun x _ ↦ by simp [Int.ModEq])
  let q : ℤ := (2 : ℤ) ^ (m - 1)
  have hq : 0 < q := by positivity
  have hXq : ∀ x ∈ X, x ≡ x₀ [ZMOD q] := by
    by_contra hh
    exact Nat.find_min hex (show m - 1 < m by omega) hh
  have hnot : ¬ (∀ x ∈ X, x ≡ x₀ [ZMOD 2 * q]) := by
    have hpow : 2 * q = (2 : ℤ) ^ m := by
      dsimp only [q]
      rw [← pow_succ']
      congr 1
      omega
    rw [hpow]
    exact Nat.find_spec hex
  let A := X.filter (fun x ↦ x ≡ x₀ [ZMOD 2 * q])
  let B := X.filter (fun x ↦ ¬ (x ≡ x₀ [ZMOD 2 * q]))
  have hA : A ⊆ X := filter_subset _ _
  have hB : B ⊆ X := filter_subset _ _
  have hdisj : Disjoint A B := disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
  have hunion : A ∪ B = X := filter_union_filter_not_eq _ _
  have hAne : A.Nonempty := ⟨x₀, mem_filter.mpr ⟨hx₀, Int.ModEq.refl _⟩⟩
  have hBne : B.Nonempty := by
    push Not at hnot
    obtain ⟨y, hyX, hyn⟩ := hnot
    exact ⟨y, mem_filter.mpr ⟨hyX, hyn⟩⟩
  have hAmod : ∀ x ∈ A, x ≡ x₀ [ZMOD 2 * q] := fun x hx ↦ (mem_filter.mp hx).2
  have hBmod : ∀ x ∈ B, x ≡ x₀ + q [ZMOD 2 * q] := fun x hx ↦
    (mod_two_split (hXq x (hB hx))).resolve_left (mem_filter.mp hx).2
  by_cases hle : B.card ≤ A.card
  · exact ⟨A, B, q, x₀, hq, hA, hB, hdisj, hunion, hAne, hBne, hle, hAmod, hBmod⟩
  · refine ⟨B, A, q, x₀ + q, hq, hB, hA, hdisj.symm, by rw [union_comm, hunion],
      hBne, hAne, by omega, hBmod, ?_⟩
    intro x hx
    exact (hAmod x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
lemma subset_sum_congr {F T : Finset ℤ} (hT : T ⊆ F) {q r : ℤ}
    (hF : ∀ x ∈ F, x ≡ r [ZMOD q]) : T.sum id ≡ (T.card : ℤ) * r [ZMOD q] := by
  simpa using (Int.ModEq.sum (s := T) (f := id) (g := fun _ ↦ r)
    (fun x hx ↦ hF x (hT hx)))
lemma split_parity {A B : Finset ℤ} {q r : ℤ} (hq : 0 < q)
    (hA : ∀ x ∈ A, x ≡ r [ZMOD 2 * q]) (hB : ∀ x ∈ B, x ≡ r + q [ZMOD 2 * q]) :
    Disjoint A B ∧
    ∀ T ⊆ A ∪ B, ∀ S ⊆ A ∪ B, T.card = S.card → T.sum id = S.sum id →
      (T ∩ B).card % 2 = (S ∩ B).card % 2 := by
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro x hxA hxB
    have h := (hA x hxA).symm.trans (hB x hxB)
    obtain ⟨k, hk⟩ := h.dvd
    have : q = 2 * q * k := by linarith
    have : 2 * k = 1 := mul_left_cancel₀ (ne_of_gt hq) (by linarith)
    omega
  refine ⟨hAB, ?_⟩
  have hdecomp : ∀ U ⊆ A ∪ B,
      U.sum id ≡ (U.card : ℤ) * r + ((U ∩ B).card : ℤ) * q [ZMOD 2 * q] := by
    intro U hU
    have he : (U ∩ A) ∪ (U ∩ B) = U := by
      ext z
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro hz
        rcases mem_union.mp (hU hz) with h1 | h1
        · exact Or.inl ⟨hz, h1⟩
        · exact Or.inr ⟨hz, h1⟩
    have hd : Disjoint (U ∩ A) (U ∩ B) := hAB.mono inter_subset_right inter_subset_right
    have hsumU : U.sum id = (U ∩ A).sum id + (U ∩ B).sum id := by
      rw [← sum_union hd, he]
    have hcardU : U.card = (U ∩ A).card + (U ∩ B).card := by
      rw [← card_union_of_disjoint hd, he]
    have h1 := subset_sum_congr (inter_subset_right : U ∩ A ⊆ A) hA
    have h2 := subset_sum_congr (inter_subset_right : U ∩ B ⊆ B) hB
    have h3 := h1.add h2
    rw [← hsumU] at h3
    convert h3 using 1
    rw [hcardU]
    push_cast
    ring
  intro T hT S hS hc hsum
  have h1 := (hdecomp T hT).symm.trans (hsum ▸ hdecomp S hS)
  rw [hc] at h1
  have h2 := Int.ModEq.add_left_cancel' ((S.card : ℤ) * r) h1
  obtain ⟨k, hk⟩ := h2.dvd
  have hmul : ((S ∩ B).card : ℤ) - ((T ∩ B).card : ℤ) = 2 * k := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    linarith
  omega
lemma aff_insert_of_split {F : Finset ℤ} {a q r : ℤ} (hq : 0 < q)
    (hF : ∀ x ∈ F, x ≡ r [ZMOD 2 * q]) (hA : a ≡ r + q [ZMOD 2 * q]) (haff : Aff F) :
    a ∉ F ∧ Aff (insert a F) := by
  have hB : ∀ x ∈ ({a} : Finset ℤ), x ≡ r + q [ZMOD 2 * q] := by
    intro x hx; rw [mem_singleton.mp hx]; exact hA
  obtain ⟨hdisj, hpar⟩ := split_parity hq hF hB
  have hna : a ∉ F := fun hm ↦ disjoint_left.mp hdisj hm (mem_singleton_self a)
  refine ⟨hna, ?_⟩
  intro T hT S hS hTS hc hsum
  have hU : insert a F = F ∪ {a} := by rw [union_comm, singleton_union]
  rw [hU] at hT hS
  have hp := hpar T hT S hS hc hsum
  have hle : (T ∩ {a}).card + (S ∩ {a}).card ≤ 1 := by
    rw [← card_union_of_disjoint (hTS.mono inter_subset_left inter_subset_left)]
    exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (by simp)
  have hT0 : (T ∩ {a}).card = 0 := by omega
  have hS0 : (S ∩ {a}).card = 0 := by omega
  have hTa : a ∉ T := by
    intro hm
    have : a ∈ T ∩ {a} := mem_inter.mpr ⟨hm, mem_singleton_self a⟩
    rw [card_eq_zero.mp hT0] at this
    exact notMem_empty a this
  have hSa : a ∉ S := by
    intro hm
    have : a ∈ S ∩ {a} := mem_inter.mpr ⟨hm, mem_singleton_self a⟩
    rw [card_eq_zero.mp hS0] at this
    exact notMem_empty a this
  have hT' : T ⊆ F := fun x hx ↦
    (mem_union.mp (hT hx)).resolve_right (fun h ↦ hTa (mem_singleton.mp h ▸ hx))
  have hS' : S ⊆ F := fun x hx ↦
    (mem_union.mp (hS hx)).resolve_right (fun h ↦ hSa (mem_singleton.mp h ▸ hx))
  exact haff T hT' S hS' hTS hc hsum
lemma exists_aff_four {X : Finset ℤ} (hX : 5 ≤ X.card) :
    ∃ D ⊆ X, D.card = 4 ∧ Aff D := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, _, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq (show 3 ≤ X₀.card by omega)
  obtain ⟨a, ha⟩ := hX₁ne
  obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha)
    (aff_of_card_le_three (by omega))
  exact ⟨insert a F, insert_subset (hX₁ ha) (hF.trans hX₀),
    by rw [card_insert_of_notMem hna, hFc], haff⟩
lemma sorted_list_strict {M : Finset ℤ} :
    (M.sort (· ≤ ·)).length = M.card ∧
    (M.sort (· ≤ ·)).Pairwise (· < ·) ∧
    ∀ x, x ∈ M.sort (· ≤ ·) ↔ x ∈ M := by
  refine ⟨length_sort (· ≤ ·), ?_, fun x ↦ mem_sort (· ≤ ·)⟩
  have hp := pairwise_sort M (· ≤ ·)
  have hnd := sort_nodup M (· ≤ ·)
  exact (hp.and hnd).imp (fun h ↦ lt_of_le_of_ne h.1 h.2)
lemma finset_card_three_sorted {M : Finset ℤ} (hM : M.card = 3) :
    ∃ a b c : ℤ, a < b ∧ b < c ∧ M = {a, b, c} := by
  obtain ⟨hlen, hp, hmem⟩ := sorted_list_strict (M := M)
  rw [hM] at hlen
  match hl : M.sort (· ≤ ·) with
  | [a, b, c] =>
    rw [hl] at hp hmem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hp
    refine ⟨a, b, c, hp.1.1, hp.2.1, ?_⟩
    ext x
    rw [← hmem]
    simp [List.mem_cons]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    rw [hl] at hlen; simp at hlen
lemma finset_card_four_sorted {M : Finset ℤ} (hM : M.card = 4) :
    ∃ a b c d : ℤ, a < b ∧ b < c ∧ c < d ∧ M = {a, b, c, d} := by
  obtain ⟨hlen, hp, hmem⟩ := sorted_list_strict (M := M)
  rw [hM] at hlen
  match hl : M.sort (· ≤ ·) with
  | [a, b, c, d] =>
    rw [hl] at hp hmem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hp
    refine ⟨a, b, c, d, hp.1.1, hp.2.1.1, hp.2.2.1, ?_⟩
    ext x
    rw [← hmem]
    simp [List.mem_cons]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hl] at hlen; simp at hlen
lemma aff_four_iff {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Aff ({a, b, c, d} : Finset ℤ) ↔ a + d ≠ b + c := by
  constructor
  · intro haff heq
    have hdisj : Disjoint ({a, d} : Finset ℤ) ({b, c} : Finset ℤ) := by
      rw [disjoint_left]
      intro x hx1 hx2
      simp only [mem_insert, mem_singleton] at hx1 hx2
      omega
    have hT : ({a, d} : Finset ℤ) ⊆ {a, b, c, d} := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    have hS : ({b, c} : Finset ℤ) ⊆ {a, b, c, d} := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    have hc : ({a, d} : Finset ℤ).card = ({b, c} : Finset ℤ).card := by
      rw [card_pair (by omega), card_pair (by omega)]
    have hs : ({a, d} : Finset ℤ).sum id = ({b, c} : Finset ℤ).sum id := by
      rw [sum_pair (by omega), sum_pair (by omega)]
      simpa using heq
    have hEq := haff _ hT _ hS hdisj hc hs
    have ha : a ∈ ({b, c} : Finset ℤ) := hEq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at ha
    omega
  · intro hne T hT S hS hdisj hc hsum
    have hMcard : ({a, b, c, d} : Finset ℤ).card = 4 := by
      simp [show a ≠ b by omega, show a ≠ c by omega, show a ≠ d by omega,
        show b ≠ c by omega, show b ≠ d by omega, show c ≠ d by omega]
    have hle : T.card + S.card ≤ 4 := by
      rw [← card_union_of_disjoint hdisj, ← hMcard]
      exact card_le_card (union_subset hT hS)
    by_cases h0 : T.card = 0
    · rw [card_eq_zero.mp h0, card_eq_zero.mp (by omega : S.card = 0)]
    by_cases h1 : T.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      obtain ⟨y, rfl⟩ := card_eq_one.mp (by omega : S.card = 1)
      simp only [sum_singleton, id_eq] at hsum
      rw [hsum]
    · have h2T : T.card = 2 := by omega
      have h2S : S.card = 2 := by omega
      obtain ⟨x₁, x₂, hxne, rfl⟩ := card_eq_two.mp h2T
      obtain ⟨y₁, y₂, hyne, rfl⟩ := card_eq_two.mp h2S
      have hx₁ : x₁ ∈ ({a, b, c, d} : Finset ℤ) := hT (by simp)
      have hx₂ : x₂ ∈ ({a, b, c, d} : Finset ℤ) := hT (by simp)
      have hy₁ : y₁ ∈ ({a, b, c, d} : Finset ℤ) := hS (by simp)
      have hy₂ : y₂ ∈ ({a, b, c, d} : Finset ℤ) := hS (by simp)
      have hd11 : x₁ ≠ y₁ := fun h ↦ by
        subst h; exact (disjoint_left.mp hdisj) (by simp : x₁ ∈ ({x₁, x₂} : Finset ℤ)) (by simp)
      have hd12 : x₁ ≠ y₂ := fun h ↦ by
        subst h; exact (disjoint_left.mp hdisj) (by simp : x₁ ∈ ({x₁, x₂} : Finset ℤ)) (by simp)
      have hd21 : x₂ ≠ y₁ := fun h ↦ by
        subst h; exact (disjoint_left.mp hdisj) (by simp : x₂ ∈ ({x₁, x₂} : Finset ℤ)) (by simp)
      have hd22 : x₂ ≠ y₂ := fun h ↦ by
        subst h; exact (disjoint_left.mp hdisj) (by simp : x₂ ∈ ({x₁, x₂} : Finset ℤ)) (by simp)
      rw [sum_pair hxne, sum_pair hyne] at hsum
      simp only [id_eq] at hsum
      simp only [mem_insert, mem_singleton] at hx₁ hx₂ hy₁ hy₂
      exfalso
      rcases hx₁ with rfl | rfl | rfl | rfl <;>
        rcases hx₂ with rfl | rfl | rfl | rfl <;>
        rcases hy₁ with rfl | rfl | rfl | rfl <;>
        rcases hy₂ with rfl | rfl | rfl | rfl <;>
        omega
lemma aff_neg {M : Finset ℤ} (hM : Aff M) : Aff (M.image Neg.neg) := by
  intro T hT S hS hdisj hc hsum
  have hinj : Function.Injective (Neg.neg : ℤ → ℤ) := neg_injective
  let T' := T.image Neg.neg
  let S' := S.image Neg.neg
  have hT' : T' ⊆ M := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (hT hy)
    simpa using hz
  have hS' : S' ⊆ M := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (hS hy)
    simpa using hz
  have hd' : Disjoint T' S' := by
    rw [disjoint_left]
    intro x hxT hxS
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hxT
    obtain ⟨z, hz, hzy⟩ := mem_image.mp hxS
    have : y = z := neg_injective hzy.symm
    exact disjoint_left.mp hdisj hy (this ▸ hz)
  have hc' : T'.card = S'.card := by
    simp only [T', S', card_image_of_injective _ hinj, hc]
  have hs' : T'.sum id = S'.sum id := by
    simp only [T', S', sum_image (fun _ _ _ _ h ↦ hinj h), id_eq]
    have h1 : (∑ x ∈ T, -x) = -(∑ x ∈ T, x) := sum_neg_distrib (f := fun x : ℤ ↦ x)
    have h2 : (∑ x ∈ S, -x) = -(∑ x ∈ S, x) := sum_neg_distrib (f := fun x : ℤ ↦ x)
    change (∑ x ∈ T, x) = (∑ x ∈ S, x) at hsum
    omega
  have heq := hM T' hT' S' hS' hd' hc' hs'
  ext x
  have : -x ∈ T' ↔ -x ∈ S' := by rw [heq]
  simp only [T', S', mem_image] at this
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := this.mp ⟨x, hx, rfl⟩
    exact (neg_injective hyx) ▸ hy
  · intro hx
    obtain ⟨y, hy, hyx⟩ := this.mpr ⟨x, hx, rfl⟩
    exact (neg_injective hyx) ▸ hy
lemma aff_union_of_split_le_three {T₀ T₁ : Finset ℤ} {q r : ℤ} (hq : 0 < q)
    (h0 : ∀ x ∈ T₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ T₁, y ≡ r + q [ZMOD 2 * q])
    (hc0 : T₀.card ≤ 3) (hc1 : T₁.card ≤ 3)
    (hdiff : ∀ x ∈ T₀, ∀ x' ∈ T₀, x ≠ x' → ∀ y ∈ T₁, ∀ y' ∈ T₁, y ≠ y' → |x - x'| ≠ |y - y'|)
    (hsum : ∀ x ∈ T₀, ∀ x' ∈ T₀, x ≠ x' → ∀ y ∈ T₁, ∀ y' ∈ T₁, y ≠ y' → x + x' ≠ y + y') :
    Disjoint T₀ T₁ ∧ Aff (T₀ ∪ T₁) := by
  obtain ⟨hdisj, hpar⟩ := split_parity hq h0 h1
  refine ⟨hdisj, ?_⟩
  intro U hU V hV hUV hc hs
  have hp := hpar U hU V hV hc hs
  have hsplit : ∀ W ⊆ T₀ ∪ T₁, W.card = (W ∩ T₀).card + (W ∩ T₁).card ∧
      W.sum id = (W ∩ T₀).sum id + (W ∩ T₁).sum id := by
    intro W hW
    have he : (W ∩ T₀) ∪ (W ∩ T₁) = W := by
      ext z
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz
        rcases mem_union.mp (hW hz) with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩
    have hd := hdisj.mono (inter_subset_right (s₁ := W)) (inter_subset_right (s₁ := W))
    exact ⟨by rw [← card_union_of_disjoint hd, he], by rw [← sum_union hd, he]⟩
  obtain ⟨hUc, hUs⟩ := hsplit U hU
  obtain ⟨hVc, hVs⟩ := hsplit V hV
  have hle0 : (U ∩ T₀).card + (V ∩ T₀).card ≤ T₀.card := by
    rw [← card_union_of_disjoint (hUV.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hle1 : (U ∩ T₁).card + (V ∩ T₁).card ≤ T₁.card := by
    rw [← card_union_of_disjoint (hUV.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  by_cases hcard0 : U.card = 0
  · rw [card_eq_zero.mp hcard0, card_eq_zero.mp (by omega : V.card = 0)]
  by_cases hcard1 : U.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp hcard1
    obtain ⟨y, rfl⟩ := card_eq_one.mp (by omega : V.card = 1)
    simp only [sum_singleton, id_eq] at hs
    rw [hs]
  · have hcard2 : U.card = 2 := by omega
    exfalso
    by_cases hu1 : (U ∩ T₁).card = 1
    · have hv1 : (V ∩ T₁).card = 1 := by omega
      have hu0 : (U ∩ T₀).card = 1 := by omega
      have hv0 : (V ∩ T₀).card = 1 := by omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hu0
      obtain ⟨x', hx'⟩ := card_eq_one.mp hv0
      obtain ⟨y, hy⟩ := card_eq_one.mp hu1
      obtain ⟨y', hy'⟩ := card_eq_one.mp hv1
      have hxU : x ∈ U ∩ T₀ := hx ▸ mem_singleton_self x
      have hx'V : x' ∈ V ∩ T₀ := hx' ▸ mem_singleton_self x'
      have hyU : y ∈ U ∩ T₁ := hy ▸ mem_singleton_self y
      have hy'V : y' ∈ V ∩ T₁ := hy' ▸ mem_singleton_self y'
      have hxx' : x ≠ x' := fun h ↦
        disjoint_left.mp hUV (mem_inter.mp hxU).1 (h ▸ (mem_inter.mp hx'V).1)
      have hyy' : y ≠ y' := fun h ↦
        disjoint_left.mp hUV (mem_inter.mp hyU).1 (h ▸ (mem_inter.mp hy'V).1)
      rw [hx, hy] at hUs
      rw [hx', hy'] at hVs
      simp only [sum_singleton, id_eq] at hUs hVs hs
      have heq : x - x' = -(y - y') := by omega
      exact hdiff x (mem_inter.mp hxU).2 x' (mem_inter.mp hx'V).2 hxx'
        y (mem_inter.mp hyU).2 y' (mem_inter.mp hy'V).2 hyy' (by rw [heq, abs_neg])
    · by_cases hu2 : (U ∩ T₁).card = 0
      · have hv1 : (V ∩ T₁).card = 2 := by omega
        have hu0 : (U ∩ T₀).card = 2 := by omega
        have hv0 : (V ∩ T₀).card = 0 := by omega
        obtain ⟨x, x', hxx', hx⟩ := card_eq_two.mp hu0
        obtain ⟨y, y', hyy', hy⟩ := card_eq_two.mp hv1
        have hx0 : x ∈ T₀ := (mem_inter.mp (hx ▸ (by simp : x ∈ ({x, x'} : Finset ℤ)))).2
        have hx'0 : x' ∈ T₀ := (mem_inter.mp (hx ▸ (by simp : x' ∈ ({x, x'} : Finset ℤ)))).2
        have hy1 : y ∈ T₁ := (mem_inter.mp (hy ▸ (by simp : y ∈ ({y, y'} : Finset ℤ)))).2
        have hy'1 : y' ∈ T₁ := (mem_inter.mp (hy ▸ (by simp : y' ∈ ({y, y'} : Finset ℤ)))).2
        rw [hx, card_eq_zero.mp hu2, sum_pair hxx', sum_empty, add_zero] at hUs
        rw [hy, card_eq_zero.mp hv0, sum_pair hyy', sum_empty, zero_add] at hVs
        simp only [id_eq] at hUs hVs hs
        exact hsum x hx0 x' hx'0 hxx' y hy1 y' hy'1 hyy' (by omega)
      · have hu1' : (U ∩ T₁).card = 2 := by omega
        have hv1 : (V ∩ T₁).card = 0 := by omega
        have hu0 : (U ∩ T₀).card = 0 := by omega
        have hv0 : (V ∩ T₀).card = 2 := by omega
        obtain ⟨x, x', hxx', hx⟩ := card_eq_two.mp hv0
        obtain ⟨y, y', hyy', hy⟩ := card_eq_two.mp hu1'
        have hx0 : x ∈ T₀ := (mem_inter.mp (hx ▸ (by simp : x ∈ ({x, x'} : Finset ℤ)))).2
        have hx'0 : x' ∈ T₀ := (mem_inter.mp (hx ▸ (by simp : x' ∈ ({x, x'} : Finset ℤ)))).2
        have hy1 : y ∈ T₁ := (mem_inter.mp (hy ▸ (by simp : y ∈ ({y, y'} : Finset ℤ)))).2
        have hy'1 : y' ∈ T₁ := (mem_inter.mp (hy ▸ (by simp : y' ∈ ({y, y'} : Finset ℤ)))).2
        rw [hy, card_eq_zero.mp hu0, sum_pair hyy', sum_empty, zero_add] at hUs
        rw [hx, card_eq_zero.mp hv1, sum_pair hxx', sum_empty, add_zero] at hVs
        simp only [id_eq] at hUs hVs hs
        exact hsum x hx0 x' hx'0 hxx' y hy1 y' hy'1 hyy' (by omega)
lemma pair_diff_sum_three {x y z u v : ℤ} (h1 : x < y) (h2 : y < z)
    (hu : u ∈ ({x, y, z} : Finset ℤ)) (hv : v ∈ ({x, y, z} : Finset ℤ)) (hne : u ≠ v) :
    (|u - v| = y - x ∨ |u - v| = z - y ∨ |u - v| = z - x) ∧
    (u + v = x + y ∨ u + v = x + z ∨ u + v = y + z) := by
  simp only [mem_insert, mem_singleton] at hu hv
  have hxy : |x - y| = y - x := by rw [abs_of_nonpos (by omega)]; ring
  have hyx : |y - x| = y - x := abs_of_nonneg (by omega)
  have hxz : |x - z| = z - x := by rw [abs_of_nonpos (by omega)]; ring
  have hzx : |z - x| = z - x := abs_of_nonneg (by omega)
  have hyz : |y - z| = z - y := by rw [abs_of_nonpos (by omega)]; ring
  have hzy : |z - y| = z - y := abs_of_nonneg (by omega)
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    (try exact absurd rfl hne) <;>
    exact ⟨by omega, by omega⟩
lemma pair_diff_sum_two {x y u v : ℤ} (h1 : x < y)
    (hu : u ∈ ({x, y} : Finset ℤ)) (hv : v ∈ ({x, y} : Finset ℤ)) (hne : u ≠ v) :
    |u - v| = y - x ∧ u + v = x + y := by
  simp only [mem_insert, mem_singleton] at hu hv
  have hxy : |x - y| = y - x := by rw [abs_of_nonpos (by omega)]; ring
  have hyx : |y - x| = y - x := abs_of_nonneg (by omega)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    (try exact absurd rfl hne) <;>
    exact ⟨by omega, by omega⟩
lemma exists_aff_five_of_four_four_aux {X₀ X₁ : Finset ℤ} {q r : ℤ}
    (hq : 0 < q) (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    {p₀ a b q₀ c d : ℤ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hX₀ : X₀ = {p₀, p₀ + a, p₀ + b, p₀ + a + b})
    (hX₁ : X₁ = {q₀, q₀ + c, q₀ + d, q₀ + c + d})
    (hord : 2 * p₀ + a + b < 2 * q₀ + c + d ∨
      (2 * p₀ + a + b = 2 * q₀ + c + d ∧ a + b ≤ c + d)) :
    ∃ D ⊆ X₀ ∪ X₁, D.card = 5 ∧ Aff D := by
  have hdisj : Disjoint X₀ X₁ := (split_parity hq h0 h1).1
  have finish (u₁ u₂ u₃ v₁ v₂ : ℤ)
      (hu12 : u₁ < u₂) (hu23 : u₂ < u₃) (hv12 : v₁ < v₂)
      (hU : ({u₁, u₂, u₃} : Finset ℤ) ⊆ X₀) (hV : ({v₁, v₂} : Finset ℤ) ⊆ X₁)
      (hd1 : u₂ - u₁ ≠ v₂ - v₁) (hd2 : u₃ - u₂ ≠ v₂ - v₁) (hd3 : u₃ - u₁ ≠ v₂ - v₁)
      (hs1 : u₁ + u₂ ≠ v₁ + v₂) (hs2 : u₁ + u₃ ≠ v₁ + v₂) (hs3 : u₂ + u₃ ≠ v₁ + v₂) :
      ∃ D ⊆ X₀ ∪ X₁, D.card = 5 ∧ Aff D := by
    have hUc : ({u₁, u₂, u₃} : Finset ℤ).card = 3 := by
      simp [show u₁ ≠ u₂ by omega, show u₁ ≠ u₃ by omega, show u₂ ≠ u₃ by omega]
    have hVc : ({v₁, v₂} : Finset ℤ).card = 2 := card_pair (by omega)
    obtain ⟨hUVd, haff⟩ := aff_union_of_split_le_three hq
      (fun x hx ↦ h0 x (hU hx)) (fun y hy ↦ h1 y (hV hy)) (by omega) (by omega)
      (by
        intro x hx x' hx' hxx' y hy y' hy' hyy'
        have hpx := (pair_diff_sum_three hu12 hu23 hx hx' hxx').1
        have hpy := (pair_diff_sum_two hv12 hy hy' hyy').1
        omega)
      (by
        intro x hx x' hx' hxx' y hy y' hy' hyy'
        have hpx := (pair_diff_sum_three hu12 hu23 hx hx' hxx').2
        have hpy := (pair_diff_sum_two hv12 hy hy' hyy').2
        omega)
    refine ⟨{u₁, u₂, u₃} ∪ {v₁, v₂}, union_subset_union hU hV, ?_, haff⟩
    rw [card_union_of_disjoint hUVd, hUc, hVc]
  have hTa : ({p₀, p₀ + a, p₀ + b} : Finset ℤ) ⊆ X₀ := by
    rw [hX₀]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hTb : ({p₀, p₀ + a, p₀ + a + b} : Finset ℤ) ⊆ X₀ := by
    rw [hX₀]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hV13 : ({q₀ + c, q₀ + c + d} : Finset ℤ) ⊆ X₁ := by
    rw [hX₁]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hV23 : ({q₀ + d, q₀ + c + d} : Finset ℤ) ⊆ X₁ := by
    rw [hX₁]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hV03 : ({q₀, q₀ + c + d} : Finset ℤ) ⊆ X₁ := by
    rw [hX₁]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  by_cases hd : d ≠ a ∧ d ≠ b - a ∧ d ≠ b
  · exact finish p₀ (p₀ + a) (p₀ + b) (q₀ + c) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTa hV13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hc' : c ≠ a ∧ c ≠ b - a ∧ c ≠ b
  · exact finish p₀ (p₀ + a) (p₀ + b) (q₀ + d) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTa hV23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hcab : c = a ∧ d = b
  · have hlt : 2 * p₀ + a + b < 2 * q₀ + c + d := by
      rcases hord with h | ⟨heq, _⟩
      · exact h
      · exfalso
        have hpq : p₀ = q₀ := by omega
        have hp : p₀ ∈ X₀ := by rw [hX₀]; simp
        have hq' : p₀ ∈ X₁ := by rw [hX₁, hpq]; simp
        exact disjoint_left.mp hdisj hp hq'
    exact finish p₀ (p₀ + a) (p₀ + b) q₀ (q₀ + c + d) (by omega) (by omega) (by omega)
      hTa hV03 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hcbab : c = b - a ∧ d = b
  · exact finish p₀ (p₀ + a) (p₀ + a + b) (q₀ + d) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTb hV23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hcaba : c = a ∧ d = b - a
  · exact finish p₀ (p₀ + a) (p₀ + a + b) (q₀ + c) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTb hV13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hcb : c = b - a ∧ d = a := by omega
    exact finish p₀ (p₀ + a) (p₀ + a + b) (q₀ + d) (q₀ + c + d) (by omega) (by omega) (by omega)
      hTb hV23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
lemma exists_aff_five {X : Finset ℤ} (hX : 8 ≤ X.card) :
    ∃ D ⊆ X, D.card = 5 ∧ Aff D := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, hX₀ne, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  by_cases h5 : 5 ≤ X₀.card
  · obtain ⟨F, hF, hFc, hFaff⟩ := exists_aff_four h5
    obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha) hFaff
    exact ⟨insert a F, insert_subset (hX₁ ha) (hF.trans hX₀),
      by rw [card_insert_of_notMem hna, hFc], haff⟩
  · have hc0 : X₀.card = 4 := by omega
    have hc1 : X₁.card = 4 := by omega
    by_cases haff0 : Aff X₀
    · obtain ⟨a, ha⟩ := hX₁ne
      obtain ⟨hna, haff⟩ := aff_insert_of_split hq h0 (h1 a ha) haff0
      exact ⟨insert a X₀, insert_subset (hX₁ ha) hX₀,
        by rw [card_insert_of_notMem hna, hc0], haff⟩
    by_cases haff1 : Aff X₁
    · obtain ⟨a, ha⟩ := hX₀ne
      have h0' : ∀ x ∈ X₀, x ≡ (r + q) + q [ZMOD 2 * q] := fun x hx ↦
        (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
      obtain ⟨hna, haff⟩ := aff_insert_of_split hq h1 (h0' a ha) haff1
      exact ⟨insert a X₁, insert_subset (hX₀ ha) hX₁,
        by rw [card_insert_of_notMem hna, hc1], haff⟩
    · obtain ⟨p₀, p₁, p₂, p₃, hp1, hp2, hp3, hpEq⟩ := finset_card_four_sorted hc0
      obtain ⟨q₀, q₁, q₂, q₃, hq1, hq2, hq3, hqEq⟩ := finset_card_four_sorted hc1
      have hpeq : p₀ + p₃ = p₁ + p₂ := by
        by_contra hne
        exact haff0 (hpEq ▸ (aff_four_iff hp1 hp2 hp3).mpr hne)
      have hqeq : q₀ + q₃ = q₁ + q₂ := by
        by_contra hne
        exact haff1 (hqEq ▸ (aff_four_iff hq1 hq2 hq3).mpr hne)
      let a := p₁ - p₀
      let b := p₂ - p₀
      let c := q₁ - q₀
      let d := q₂ - q₀
      have hpEq' : X₀ = {p₀, p₀ + a, p₀ + b, p₀ + a + b} := by
        have h1 : p₁ = p₀ + a := by omega
        have h2 : p₂ = p₀ + b := by omega
        have h3 : p₃ = p₀ + a + b := by omega
        rw [hpEq, h1, h2, h3]
      have hqEq' : X₁ = {q₀, q₀ + c, q₀ + d, q₀ + c + d} := by
        have h1 : q₁ = q₀ + c := by omega
        have h2 : q₂ = q₀ + d := by omega
        have h3 : q₃ = q₀ + c + d := by omega
        rw [hqEq, h1, h2, h3]
      by_cases hord : 2 * p₀ + a + b < 2 * q₀ + c + d ∨
          (2 * p₀ + a + b = 2 * q₀ + c + d ∧ a + b ≤ c + d)
      · obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_five_of_four_four_aux hq h0 h1
          (by omega) (by omega) (by omega) (by omega) hpEq' hqEq' hord
        exact ⟨D, hD.trans (by rw [hunion]), hDc, hDa⟩
      · have h0' : ∀ x ∈ X₀, x ≡ (r + q) + q [ZMOD 2 * q] := fun x hx ↦
          (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
        have hord' : 2 * q₀ + c + d < 2 * p₀ + a + b ∨
            (2 * q₀ + c + d = 2 * p₀ + a + b ∧ c + d ≤ a + b) := by omega
        obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_five_of_four_four_aux hq h1 h0'
          (by omega) (by omega) (by omega) (by omega) hqEq' hpEq' hord'
        exact ⟨D, hD.trans (by rw [union_comm, hunion]), hDc, hDa⟩
lemma c7_seven_eq_A (x s t : ℤ) :
    ({x - (s + t), x - s, x + s, x + (s + t)} : Finset ℤ) ∪ {x - t, x, x + t} =
      {x, x - s, x + s, x - t, x + t, x - (s + t), x + (s + t)} := by
  ext z
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · rintro ((h | h | h | h) | (h | h | h)) <;> simp only [h, true_or, or_true]
  · rintro (h | h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
lemma c7_seven_eq_B (x s t : ℤ) :
    ({x - (t + s), x - s, x + s, x + (t + s)} : Finset ℤ) ∪ {x - t, x, x + t} =
      {x, x - t, x + t, x - s, x + s, x - (t + s), x + (t + s)} := by
  ext z
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · rintro ((h | h | h | h) | (h | h | h)) <;> simp only [h, true_or, or_true]
  · rintro (h | h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
lemma c7_seven_eq_C (x s t : ℤ) :
    ({x - t, x - s, x + s, x + t} : Finset ℤ) ∪ {x - (s + t), x, x + (s + t)} =
      {x, x - s, x + s, x - t, x + t, x - (s + t), x + (s + t)} := by
  ext z
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · rintro ((h | h | h | h) | (h | h | h)) <;> simp only [h, true_or, or_true]
  · rintro (h | h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
lemma c7_check_triple {X X₀ X₁ : Finset ℤ} {q r u v u₁ u₂ u₃ : ℤ} (hq : 0 < q)
    (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    (hunion : X₀ ∪ X₁ = X) (hno : ∀ F ⊆ X, F.card = 5 → ¬ Aff F)
    (huv : u < v) (hu : u ∈ X₁) (hv : v ∈ X₁) (h12 : u₁ < u₂) (h23 : u₂ < u₃)
    (hU : ({u₁, u₂, u₃} : Finset ℤ) ⊆ X₀) :
    (v - u = u₂ - u₁ ∨ v - u = u₃ - u₂ ∨ v - u = u₃ - u₁) ∨
      (u + v = u₁ + u₂ ∨ u + v = u₁ + u₃ ∨ u + v = u₂ + u₃) := by
  by_contra hok
  simp only [not_or] at hok
  obtain ⟨⟨hd1, hd2, hd3⟩, hs1, hs2, hs3⟩ := hok
  have hUc : ({u₁, u₂, u₃} : Finset ℤ).card = 3 := by
    rw [card_insert_of_notMem, card_pair (ne_of_lt h23)]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne_of_lt h12, ne_of_lt (h12.trans h23)⟩
  have hVc : ({u, v} : Finset ℤ).card = 2 := card_pair (ne_of_lt huv)
  have hV : ({u, v} : Finset ℤ) ⊆ X₁ := insert_subset hu (singleton_subset_iff.mpr hv)
  obtain ⟨hUVd, haff⟩ := aff_union_of_split_le_three hq
    (fun x hx ↦ h0 x (hU hx)) (fun y hy ↦ h1 y (hV hy)) (by rw [hUc]) (by rw [hVc]; omega)
    (by
      intro x hx x' hx' hxx' y hy y' hy' hyy' heq
      have hpx := (pair_diff_sum_three h12 h23 hx hx' hxx').1
      have hpy := (pair_diff_sum_two huv hy hy' hyy').1
      rw [heq, hpy] at hpx
      rcases hpx with h | h | h
      · exact hd1 h
      · exact hd2 h
      · exact hd3 h)
    (by
      intro x hx x' hx' hxx' y hy y' hy' hyy' heq
      have hpx := (pair_diff_sum_three h12 h23 hx hx' hxx').2
      have hpy := (pair_diff_sum_two huv hy hy' hyy').2
      rw [heq, hpy] at hpx
      rcases hpx with h | h | h
      · exact hs1 h
      · exact hs2 h
      · exact hs3 h)
  exact hno ({u₁, u₂, u₃} ∪ {u, v}) ((union_subset_union hU hV).trans (by rw [hunion]))
    (by rw [card_union_of_disjoint hUVd, hUc, hVc]) haff
lemma c7_pair_contra {u v p₀ p₁ p₂ p₃ a b : ℤ} (ha : 0 < a) (hab : a < b)
    (hp1 : p₁ = p₀ + a) (hp2 : p₂ = p₀ + b) (hp3 : p₃ = p₀ + a + b)
    (hs : u + v ≠ 2 * p₀ + a + b) (hda : v - u ≠ a) (hdb : v - u ≠ b)
    (c1 : (v - u = p₁ - p₀ ∨ v - u = p₂ - p₁ ∨ v - u = p₂ - p₀) ∨
      (u + v = p₀ + p₁ ∨ u + v = p₀ + p₂ ∨ u + v = p₁ + p₂))
    (c2 : (v - u = p₂ - p₁ ∨ v - u = p₃ - p₂ ∨ v - u = p₃ - p₁) ∨
      (u + v = p₁ + p₂ ∨ u + v = p₁ + p₃ ∨ u + v = p₂ + p₃))
    (c3 : (v - u = p₁ - p₀ ∨ v - u = p₃ - p₁ ∨ v - u = p₃ - p₀) ∨
      (u + v = p₀ + p₁ ∨ u + v = p₀ + p₃ ∨ u + v = p₁ + p₃))
    (c4 : (v - u = p₂ - p₀ ∨ v - u = p₃ - p₂ ∨ v - u = p₃ - p₀) ∨
      (u + v = p₀ + p₂ ∨ u + v = p₀ + p₃ ∨ u + v = p₂ + p₃)) : False := by
  subst hp1 hp2 hp3
  by_cases hD : v - u = b - a
  · clear c1 c2
    rcases c3 with (h | h | h) | (h | h | h)
    · exact hda (by linarith)
    · exact hdb (by linarith)
    · linarith
    · rcases c4 with (h' | h' | h') | (h' | h' | h')
      · exact hdb (by linarith)
      · exact hda (by linarith)
      · linarith
      · linarith
      · exact hs (by linarith)
      · linarith
    · exact hs (by linarith)
    · rcases c4 with (h' | h' | h') | (h' | h' | h')
      · exact hdb (by linarith)
      · exact hda (by linarith)
      · linarith
      · linarith
      · exact hs (by linarith)
      · linarith
  · clear c3 c4
    rcases c1 with (h | h | h) | (h | h | h)
    · exact hda (by linarith)
    · exact hD (by linarith)
    · exact hdb (by linarith)
    · rcases c2 with (h' | h' | h') | (h' | h' | h')
      · exact hD (by linarith)
      · exact hda (by linarith)
      · exact hdb (by linarith)
      · exact hs (by linarith)
      · linarith
      · linarith
    · rcases c2 with (h' | h' | h') | (h' | h' | h')
      · exact hD (by linarith)
      · exact hda (by linarith)
      · exact hdb (by linarith)
      · exact hs (by linarith)
      · linarith
      · linarith
    · exact hs (by linarith)
lemma c7_classify {y₀ y₁ y₂ a b S : ℤ} (hy1 : y₀ < y₁) (hy2 : y₁ < y₂) (ha : 0 < a) (hab : a < b)
    (h01 : y₀ + y₁ = S ∨ y₁ - y₀ = a ∨ y₁ - y₀ = b)
    (h12 : y₁ + y₂ = S ∨ y₂ - y₁ = a ∨ y₂ - y₁ = b)
    (h02 : y₀ + y₂ = S ∨ y₂ - y₀ = a ∨ y₂ - y₀ = b) :
    (y₁ - y₀ = a ∧ y₂ - y₁ = a ∧ y₀ + y₂ = S) ∨ (y₁ - y₀ = b ∧ y₂ - y₁ = b ∧ y₀ + y₂ = S) ∨
      (y₁ - y₀ = a ∧ y₂ - y₁ = a ∧ y₂ - y₀ = b) ∨ (y₀ + y₁ = S ∧ y₁ - y₀ = b - a) ∨
      (y₁ + y₂ = S ∧ y₂ - y₁ = b - a) ∨ (y₀ + y₂ = S ∧ y₂ - y₀ = a + b) := by
  rcases h02 with h02 | h02 | h02
  · rcases h01 with h01 | h01 | h01
    · exfalso; linarith
    · rcases h12 with h12 | h12 | h12
      · exfalso; linarith
      · exact Or.inl ⟨h01, h12, h02⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h02, by linarith⟩))))
    · rcases h12 with h12 | h12 | h12
      · exfalso; linarith
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h02, by linarith⟩))))
      · exact Or.inr (Or.inl ⟨h01, h12, h02⟩)
  · exfalso
    rcases h01 with h01 | h01 | h01 <;> rcases h12 with h12 | h12 | h12 <;> linarith
  · rcases h01 with h01 | h01 | h01
    · rcases h12 with h12 | h12 | h12
      · exfalso; linarith
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h01, by linarith⟩)))
      · exfalso; linarith
    · rcases h12 with h12 | h12 | h12
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h12, by linarith⟩))))
      · exact Or.inr (Or.inr (Or.inl ⟨h01, h12, h02⟩))
      · exfalso; linarith
    · exfalso; linarith
lemma c7_center_a {X X₀ X₁ : Finset ℤ} {p₀ p₁ p₂ p₃ y₀ y₁ y₂ a b : ℤ}
    (hunion : X₀ ∪ X₁ = X) (hpEq : X₀ = {p₀, p₁, p₂, p₃}) (hyEq : X₁ = {y₀, y₁, y₂})
    (ha : 0 < a) (hab : a < b) (hp1' : p₁ = p₀ + a) (hp2' : p₂ = p₀ + b)
    (hp3' : p₃ = p₀ + a + b) (hn01 : y₀ ≠ p₁)
    (hd1 : y₁ - y₀ = a) (hd2 : y₂ - y₁ = a) (hsum : y₀ + y₂ = 2 * p₀ + a + b) :
    ∃ x a' b' : ℤ, 0 < a' ∧ a' < b' ∧
      X = {x, x - a', x + a', x - b', x + b', x - (a' + b'), x + (a' + b')} := by
  have h2y1 : 2 * y₁ = 2 * p₀ + a + b := by linear_combination hsum + hd1 - hd2
  obtain ⟨u, hu0⟩ : ∃ u, y₁ = p₀ + a + u := ⟨y₁ - p₀ - a, by ring⟩
  have hu : 2 * u = b - a := by linear_combination h2y1 - 2 * hu0
  have hu_pos : 0 < u := by linarith
  have hu_ne : u ≠ a := fun heq ↦ hn01 (by linear_combination -hd1 + hu0 - hp1' + heq)
  have ep1 : p₁ = y₁ - u := by linear_combination hp1' - hu0
  have ep2 : p₂ = y₁ + u := by linear_combination hp2' - hu0 - hu
  have ey0 : y₀ = y₁ - a := by linear_combination -hd1
  have ey2 : y₂ = y₁ + a := by linear_combination hd2
  rcases lt_or_gt_of_ne hu_ne with hua | hua
  · refine ⟨y₁, u, a, hu_pos, hua, ?_⟩
    have ep0 : p₀ = y₁ - (u + a) := by linear_combination -hu0
    have ep3 : p₃ = y₁ + (u + a) := by linear_combination hp3' - hu0 - hu
    rw [← hunion, hpEq, hyEq, ep0, ep1, ep2, ep3, ey0, ey2]
    exact c7_seven_eq_A y₁ u a
  · refine ⟨y₁, a, u, ha, hua, ?_⟩
    have ep0 : p₀ = y₁ - (a + u) := by linear_combination -hu0
    have ep3 : p₃ = y₁ + (a + u) := by linear_combination hp3' - hu0 - hu
    rw [← hunion, hpEq, hyEq, ep0, ep1, ep2, ep3, ey0, ey2]
    exact c7_seven_eq_B y₁ u a
lemma c7_center_b {X X₀ X₁ : Finset ℤ} {p₀ p₁ p₂ p₃ y₀ y₁ y₂ a b : ℤ}
    (hunion : X₀ ∪ X₁ = X) (hpEq : X₀ = {p₀, p₁, p₂, p₃}) (hyEq : X₁ = {y₀, y₁, y₂})
    (ha : 0 < a) (hab : a < b) (hp1' : p₁ = p₀ + a) (hp2' : p₂ = p₀ + b)
    (hp3' : p₃ = p₀ + a + b)
    (hd1 : y₁ - y₀ = b) (hd2 : y₂ - y₁ = b) (hsum : y₀ + y₂ = 2 * p₀ + a + b) :
    ∃ x a' b' : ℤ, 0 < a' ∧ a' < b' ∧
      X = {x, x - a', x + a', x - b', x + b', x - (a' + b'), x + (a' + b')} := by
  have h2y1 : 2 * y₁ = 2 * p₀ + a + b := by linear_combination hsum + hd1 - hd2
  obtain ⟨v, hv0⟩ : ∃ v, y₁ = p₀ + v := ⟨y₁ - p₀, by ring⟩
  obtain ⟨u, hu0⟩ : ∃ u, v = a + u := ⟨v - a, by ring⟩
  have hv : 2 * v = a + b := by linear_combination h2y1 - 2 * hv0
  have hu : 2 * u = b - a := by linear_combination hv - 2 * hu0
  refine ⟨y₁, u, v, by linarith, by linarith, ?_⟩
  have ep0 : p₀ = y₁ - v := by linear_combination -hv0
  have ep1 : p₁ = y₁ - u := by linear_combination hp1' - hv0 - hu0
  have ep2 : p₂ = y₁ + u := by linear_combination hp2' - hv0 - hv + hu0
  have ep3 : p₃ = y₁ + v := by linear_combination hp3' - hv0 - hv
  have ey0 : y₀ = y₁ - (u + v) := by linear_combination -hd1 + hv - hu0
  have ey2 : y₂ = y₁ + (u + v) := by linear_combination hd2 - hv + hu0
  rw [← hunion, hpEq, hyEq, ep0, ep1, ep2, ep3, ey0, ey2]
  exact c7_seven_eq_C y₁ u v
lemma c7_hbad03 {X X₀ X₁ : Finset ℤ} {q r p₀ p₁ p₃ y₀ y₁ y₂ a b : ℤ} (hq : 0 < q)
    (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    (hunion : X₀ ∪ X₁ = X) (hno : ∀ F ⊆ X, F.card = 5 → ¬ Aff F)
    (hyEq : X₁ = {y₀, y₁, y₂}) (hy1 : y₀ < y₁) (hy2 : y₁ < y₂) (hc1 : X₁.card = 3)
    (hm0 : p₀ ∈ X₀) (hm3 : p₃ ∈ X₀) (ha : 0 < a) (hab : a < b)
    (hp1' : p₁ = p₀ + a) (hp3' : p₃ = p₀ + a + b) (hn00 : y₀ ≠ p₀) (hn01 : y₀ ≠ p₁)
    (e1 : y₁ - y₀ = a) (e2 : y₂ - y₁ = a) (e3 : y₂ - y₀ = b) :
    y₀ + y₂ = 2 * p₀ + a + b := by
  by_contra hne
  have h0' : ∀ x ∈ X₀, x ≡ (r + q) + q [ZMOD 2 * q] := fun x hx ↦
    (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
  have hV : ({p₀, p₃} : Finset ℤ) ⊆ X₀ := insert_subset hm0 (singleton_subset_iff.mpr hm3)
  have hp03 : p₀ < p₃ := by linarith
  have hVc : ({p₀, p₃} : Finset ℤ).card = 2 := card_pair (ne_of_lt hp03)
  obtain ⟨hUVd, haff⟩ := aff_union_of_split_le_three hq
    h1 (fun x hx ↦ h0' x (hV hx)) (by rw [hc1]) (by rw [hVc]; omega)
    (by
      intro x hx x' hx' hxx' y hy y' hy' hyy' heq
      rw [hyEq] at hx hx'
      have hpx := (pair_diff_sum_three hy1 hy2 hx hx' hxx').1
      have hpy := (pair_diff_sum_two hp03 hy hy' hyy').1
      rw [heq, hpy] at hpx
      rcases hpx with h | h | h <;> linarith)
    (by
      intro x hx x' hx' hxx' y hy y' hy' hyy' heq
      rw [hyEq] at hx hx'
      have hpx := (pair_diff_sum_three hy1 hy2 hx hx' hxx').2
      have hpy := (pair_diff_sum_two hp03 hy hy' hyy').2
      rw [heq, hpy] at hpx
      rcases hpx with h | h | h
      · exact hn01 (by linarith)
      · exact hne (by linarith)
      · exact hn00 (by linarith))
  exact hno (X₁ ∪ {p₀, p₃})
    ((union_subset_union (Subset.refl X₁) hV).trans (by rw [union_comm, hunion]))
    (by rw [card_union_of_disjoint hUVd, hc1, hVc]) haff
lemma classify_seven_no_aff_five {X : Finset ℤ} (hXc : X.card = 7)
    (hno : ∀ F ⊆ X, F.card = 5 → ¬ Aff F) :
    ∃ x a b : ℤ, 0 < a ∧ a < b ∧
      X = {x, x - a, x + a, x - b, x + b, x - (a + b), x + (a + b)} := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, _, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = 7 := by rw [← card_union_of_disjoint hdisj, hunion, hXc]
  have hnot5 : ¬ (5 ≤ X₀.card) := by
    intro h5
    obtain ⟨F, hF, hFc, hFaff⟩ := exists_aff_four h5
    obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha) hFaff
    exact hno (insert a F) (insert_subset (hX₁ ha) (hF.trans hX₀))
      (by rw [card_insert_of_notMem hna, hFc]) haff
  have hc0 : X₀.card = 4 := by omega
  have hc1 : X₁.card = 3 := by omega
  have haff0 : ¬ Aff X₀ := by
    intro haff
    obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨hna, haff'⟩ := aff_insert_of_split hq h0 (h1 a ha) haff
    exact hno (insert a X₀) (insert_subset (hX₁ ha) hX₀)
      (by rw [card_insert_of_notMem hna, hc0]) haff'
  obtain ⟨p₀, p₁, p₂, p₃, hp1, hp2, hp3, hpEq⟩ := finset_card_four_sorted hc0
  obtain ⟨y₀, y₁, y₂, hy1, hy2, hyEq⟩ := finset_card_three_sorted hc1
  have hpeq : p₀ + p₃ = p₁ + p₂ := by
    by_contra hne
    exact haff0 (hpEq ▸ (aff_four_iff hp1 hp2 hp3).mpr hne)
  let a := p₁ - p₀
  let b := p₂ - p₀
  have ha : 0 < a := by omega
  have hab : a < b := by omega
  have hp1' : p₁ = p₀ + a := by omega
  have hp2' : p₂ = p₀ + b := by omega
  have hp3' : p₃ = p₀ + a + b := by omega
  have hm0 : p₀ ∈ X₀ := by rw [hpEq]; exact mem_insert_self _ _
  have hm1 : p₁ ∈ X₀ := by rw [hpEq]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hm2 : p₂ ∈ X₀ := by
    rw [hpEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hm3 : p₃ ∈ X₀ := by
    rw [hpEq]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hpair_bad : ∀ u v : ℤ, u < v → u ∈ X₁ → v ∈ X₁ →
      u + v = 2 * p₀ + a + b ∨ v - u = a ∨ v - u = b := by
    intro u v huv hu hv
    by_contra hbad
    simp only [not_or] at hbad
    obtain ⟨hs, hda, hdb⟩ := hbad
    exact c7_pair_contra ha hab hp1' hp2' hp3' hs hda hdb
      (c7_check_triple hq h0 h1 hunion hno huv hu hv hp1 hp2
        (insert_subset hm0 (insert_subset hm1 (singleton_subset_iff.mpr hm2))))
      (c7_check_triple hq h0 h1 hunion hno huv hu hv hp2 hp3
        (insert_subset hm1 (insert_subset hm2 (singleton_subset_iff.mpr hm3))))
      (c7_check_triple hq h0 h1 hunion hno huv hu hv hp1 (hp2.trans hp3)
        (insert_subset hm0 (insert_subset hm1 (singleton_subset_iff.mpr hm3))))
      (c7_check_triple hq h0 h1 hunion hno huv hu hv (hp1.trans hp2) hp3
        (insert_subset hm0 (insert_subset hm2 (singleton_subset_iff.mpr hm3))))
  have hy0X : y₀ ∈ X₁ := by rw [hyEq]; exact mem_insert_self _ _
  have hy1X : y₁ ∈ X₁ := by rw [hyEq]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hy2X : y₂ ∈ X₁ := by
    rw [hyEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hnot_in : ∀ y ∈ X₁, y ≠ p₀ ∧ y ≠ p₁ ∧ y ≠ p₂ ∧ y ≠ p₃ := by
    intro y hy
    have hn : y ∉ X₀ := fun hm ↦ disjoint_left.mp hdisj hm hy
    rw [hpEq] at hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact hn
  obtain ⟨hn00, hn01, -, -⟩ := hnot_in y₀ hy0X
  obtain ⟨-, hn11, -, -⟩ := hnot_in y₁ hy1X
  rcases c7_classify hy1 hy2 ha hab (hpair_bad y₀ y₁ hy1 hy0X hy1X)
      (hpair_bad y₁ y₂ hy2 hy1X hy2X) (hpair_bad y₀ y₂ (hy1.trans hy2) hy0X hy2X) with
    ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact c7_center_a hunion hpEq hyEq ha hab hp1' hp2' hp3' hn01 e1 e2 e3
  · exact c7_center_b hunion hpEq hyEq ha hab hp1' hp2' hp3' e1 e2 e3
  · exact c7_center_a hunion hpEq hyEq ha hab hp1' hp2' hp3' hn01 e1 e2
      (c7_hbad03 hq h0 h1 hunion hno hyEq hy1 hy2 hc1 hm0 hm3 ha hab hp1' hp3' hn00 hn01
        e1 e2 e3)
  · exact absurd (by linarith : y₀ = p₁) hn01
  · exact absurd (by linarith : y₁ = p₁) hn11
  · exact absurd (by linarith : y₀ = p₀) hn00
lemma exists_aff_six_of_h3_pair_aux {X₀ X₁ : Finset ℤ} {q r : ℤ}
    (hq : 0 < q) (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    {x a b y c d : ℤ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hX₀ : X₀ = {x, x - a, x + a, x - b, x + b, x - (a + b), x + (a + b)})
    (hX₁ : X₁ = {y, y - c, y + c, y - d, y + d, y - (c + d), y + (c + d)})
    (hle : a + b ≤ c + d) (hxy : x < y) :
    ∃ D ⊆ X₀ ∪ X₁, D.card = 6 ∧ Aff D := by
  have finish (u₁ u₂ u₃ v₁ v₂ v₃ : ℤ)
      (hu12 : u₁ < u₂) (hu23 : u₂ < u₃) (hv12 : v₁ < v₂) (hv23 : v₂ < v₃)
      (hU : ({u₁, u₂, u₃} : Finset ℤ) ⊆ X₀) (hV : ({v₁, v₂, v₃} : Finset ℤ) ⊆ X₁)
      (hdiff : ∀ du dv : ℤ,
        (du = u₂ - u₁ ∨ du = u₃ - u₂ ∨ du = u₃ - u₁) →
        (dv = v₂ - v₁ ∨ dv = v₃ - v₂ ∨ dv = v₃ - v₁) → du ≠ dv)
      (hsum : ∀ su sv : ℤ,
        (su = u₁ + u₂ ∨ su = u₁ + u₃ ∨ su = u₂ + u₃) →
        (sv = v₁ + v₂ ∨ sv = v₁ + v₃ ∨ sv = v₂ + v₃) → su ≠ sv) :
      ∃ D ⊆ X₀ ∪ X₁, D.card = 6 ∧ Aff D := by
    have hUc : ({u₁, u₂, u₃} : Finset ℤ).card = 3 := by
      simp [show u₁ ≠ u₂ by omega, show u₁ ≠ u₃ by omega, show u₂ ≠ u₃ by omega]
    have hVc : ({v₁, v₂, v₃} : Finset ℤ).card = 3 := by
      simp [show v₁ ≠ v₂ by omega, show v₁ ≠ v₃ by omega, show v₂ ≠ v₃ by omega]
    obtain ⟨hUVd, haff⟩ := aff_union_of_split_le_three hq
      (fun z hz ↦ h0 z (hU hz)) (fun z hz ↦ h1 z (hV hz)) (by omega) (by omega)
      (by
        intro z₁ hz₁ z₂ hz₂ hne w₁ hw₁ w₂ hw₂ hne'
        exact hdiff _ _ (pair_diff_sum_three hu12 hu23 hz₁ hz₂ hne).1
          (pair_diff_sum_three hv12 hv23 hw₁ hw₂ hne').1)
      (by
        intro z₁ hz₁ z₂ hz₂ hne w₁ hw₁ w₂ hw₂ hne'
        exact hsum _ _ (pair_diff_sum_three hu12 hu23 hz₁ hz₂ hne).2
          (pair_diff_sum_three hv12 hv23 hw₁ hw₂ hne').2)
    refine ⟨{u₁, u₂, u₃} ∪ {v₁, v₂, v₃}, union_subset_union hU hV, ?_, haff⟩
    rw [card_union_of_disjoint hUVd, hUc, hVc]
  have hT1 : ({y - (c + d), y, y + (c + d)} : Finset ℤ) ⊆ X₁ := by
    rw [hX₁]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  have hU_bot : ({x - (a + b), x - b, x - a} : Finset ℤ) ⊆ X₀ := by
    rw [hX₀]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  by_cases hneq : 2 * y - (c + d) ≠ 2 * x - (a + b)
  · by_cases heq : a + b = c + d
    · exact finish (x - (a + b)) (x - b) (x - a) (y - (c + d)) y (y + (c + d))
        (by omega) (by omega) (by omega) (by omega) hU_bot hT1
        (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
    · have hlt : a + b < c + d := by omega
      let s := 2 * y - (c + d)
      have hU3 : ({x - b, x - a, x} : Finset ℤ) ⊆ X₀ := by
        rw [hX₀]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
      by_cases hs1 : s ≠ 2 * x - (a + 2 * b) ∧ s ≠ 2 * x - (2 * a + b)
      · exact finish (x - (a + b)) (x - b) (x - a) (y - (c + d)) y (y + (c + d))
          (by omega) (by omega) (by omega) (by omega) hU_bot hT1
          (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
      · exact finish (x - b) (x - a) x (y - (c + d)) y (y + (c + d))
          (by omega) (by omega) (by omega) (by omega) hU3 hT1
          (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
  · push Not at hneq
    by_cases h2k : 2 * (y - x) ≠ a
    · have hUa : ({x - a, x, x + a} : Finset ℤ) ⊆ X₀ := by
        rw [hX₀]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
      exact finish (x - a) x (x + a) (y - (c + d)) y (y + (c + d))
        (by omega) (by omega) (by omega) (by omega) hUa hT1
        (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
    · push Not at h2k
      by_cases hb2a : b ≠ 2 * a
      · have hUb : ({x - b, x, x + b} : Finset ℤ) ⊆ X₀ := by
          rw [hX₀]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
        exact finish (x - b) x (x + b) (y - (c + d)) y (y + (c + d))
          (by omega) (by omega) (by omega) (by omega) hUb hT1
          (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
      · push Not at hb2a
        have hT1' : ({y - d, y, y + (c + d)} : Finset ℤ) ⊆ X₁ := by
          rw [hX₁]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
        exact finish (x - (a + b)) (x - b) (x - a) (y - d) y (y + (c + d))
          (by omega) (by omega) (by omega) (by omega) hU_bot hT1'
          (fun _ _ h1 h2 ↦ by omega) (fun _ _ h1 h2 ↦ by omega)
lemma exists_aff_six_of_h3_pair {X₀ X₁ : Finset ℤ} {q r : ℤ}
    (hq : 0 < q) (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ y ∈ X₁, y ≡ r + q [ZMOD 2 * q])
    {x a b y c d : ℤ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hX₀ : X₀ = {x, x - a, x + a, x - b, x + b, x - (a + b), x + (a + b)})
    (hX₁ : X₁ = {y, y - c, y + c, y - d, y + d, y - (c + d), y + (c + d)}) :
    ∃ D ⊆ X₀ ∪ X₁, D.card = 6 ∧ Aff D := by
  have hdisj : Disjoint X₀ X₁ := (split_parity hq h0 h1).1
  have hxy_ne : x ≠ y := by
    intro h
    have hx : x ∈ X₀ := by rw [hX₀]; simp
    have hy : x ∈ X₁ := by rw [hX₁, h]; simp
    exact disjoint_left.mp hdisj hx hy
  have solve_ordered {A B : Finset ℤ} {r' : ℤ}
      (hA : ∀ z ∈ A, z ≡ r' [ZMOD 2 * q]) (hB : ∀ z ∈ B, z ≡ r' + q [ZMOD 2 * q])
      {x' a' b' y' c' d' : ℤ} (ha' : 0 < a') (hab' : a' < b') (hc' : 0 < c') (hcd' : c' < d')
      (hAeq : A = {x', x' - a', x' + a', x' - b', x' + b', x' - (a' + b'), x' + (a' + b')})
      (hBeq : B = {y', y' - c', y' + c', y' - d', y' + d', y' - (c' + d'), y' + (c' + d')})
      (hle : a' + b' ≤ c' + d') (hne : x' ≠ y') :
      ∃ D ⊆ A ∪ B, D.card = 6 ∧ Aff D := by
    by_cases hlt : x' < y'
    · exact exists_aff_six_of_h3_pair_aux hq hA hB ha' hab' hc' hcd' hAeq hBeq hle hlt
    · have hgt : -x' < -y' := by omega
      let A' := A.image Neg.neg
      let B' := B.image Neg.neg
      have hA' : ∀ z ∈ A', z ≡ -r' [ZMOD 2 * q] := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        exact (hA w hw).neg
      have hB' : ∀ z ∈ B', z ≡ -r' + q [ZMOD 2 * q] := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        exact (hB w hw).neg.trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
      have hA'eq : A' = {-x', -x' - a', -x' + a', -x' - b', -x' + b',
          -x' - (a' + b'), -x' + (a' + b')} := by
        dsimp only [A']; rw [hAeq]
        ext z; simp only [mem_image, mem_insert, mem_singleton]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl (by ring)))
          · exact Or.inr (Or.inl (by ring))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ring))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
        · intro hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨x', Or.inl rfl, by ring⟩
          · exact ⟨x' + a', Or.inr (Or.inr (Or.inl rfl)), by ring⟩
          · exact ⟨x' - a', Or.inr (Or.inl rfl), by ring⟩
          · exact ⟨x' + b', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by ring⟩
          · exact ⟨x' - b', Or.inr (Or.inr (Or.inr (Or.inl rfl))), by ring⟩
          · exact ⟨x' + (a' + b'), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
              by ring⟩
          · exact ⟨x' - (a' + b'), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
              by ring⟩
      have hB'eq : B' = {-y', -y' - c', -y' + c', -y' - d', -y' + d',
          -y' - (c' + d'), -y' + (c' + d')} := by
        dsimp only [B']; rw [hBeq]
        ext z; simp only [mem_image, mem_insert, mem_singleton]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl (by ring)))
          · exact Or.inr (Or.inl (by ring))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ring))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
        · intro hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨y', Or.inl rfl, by ring⟩
          · exact ⟨y' + c', Or.inr (Or.inr (Or.inl rfl)), by ring⟩
          · exact ⟨y' - c', Or.inr (Or.inl rfl), by ring⟩
          · exact ⟨y' + d', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by ring⟩
          · exact ⟨y' - d', Or.inr (Or.inr (Or.inr (Or.inl rfl))), by ring⟩
          · exact ⟨y' + (c' + d'), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
              by ring⟩
          · exact ⟨y' - (c' + d'), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
              by ring⟩
      obtain ⟨D', hD', hD'c, hD'a⟩ :=
        exists_aff_six_of_h3_pair_aux hq hA' hB' ha' hab' hc' hcd' hA'eq hB'eq hle hgt
      refine ⟨D'.image Neg.neg, ?_, ?_, aff_neg hD'a⟩
      · intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        rcases mem_union.mp (hD' hw) with hwA | hwB
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp hwA
          simpa using mem_union_left B hu
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp hwB
          simpa using mem_union_right A hu
      · rw [card_image_of_injective _ neg_injective, hD'c]
  by_cases hle : a + b ≤ c + d
  · exact solve_ordered h0 h1 ha hab hc hcd hX₀ hX₁ hle hxy_ne
  · have h0' : ∀ z ∈ X₀, z ≡ (r + q) + q [ZMOD 2 * q] := fun z hz ↦
      (h0 z hz).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
    obtain ⟨D, hD, hDc, hDa⟩ :=
      solve_ordered h1 h0' hc hcd ha hab hX₁ hX₀ (by omega) hxy_ne.symm
    exact ⟨D, by rwa [union_comm] at hD, hDc, hDa⟩
lemma exists_aff_six {X : Finset ℤ} (hX : 14 ≤ X.card) :
    ∃ D ⊆ X, D.card = 6 ∧ Aff D := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, hX₀ne, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  by_cases h8 : 8 ≤ X₀.card
  · obtain ⟨F, hF, hFc, hFaff⟩ := exists_aff_five h8
    obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha) hFaff
    exact ⟨insert a F, insert_subset (hX₁ ha) (hF.trans hX₀),
      by rw [card_insert_of_notMem hna, hFc], haff⟩
  · have hc0 : X₀.card = 7 := by omega
    have hc1 : X₁.card = 7 := by omega
    by_cases h50 : ∃ F ⊆ X₀, F.card = 5 ∧ Aff F
    · obtain ⟨F, hF, hFc, hFaff⟩ := h50
      obtain ⟨a, ha⟩ := hX₁ne
      obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a ha) hFaff
      exact ⟨insert a F, insert_subset (hX₁ ha) (hF.trans hX₀),
        by rw [card_insert_of_notMem hna, hFc], haff⟩
    by_cases h51 : ∃ F ⊆ X₁, F.card = 5 ∧ Aff F
    · obtain ⟨F, hF, hFc, hFaff⟩ := h51
      obtain ⟨a, ha⟩ := hX₀ne
      have h0' : ∀ x ∈ X₀, x ≡ (r + q) + q [ZMOD 2 * q] := fun x hx ↦
        (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
      obtain ⟨hna, haff⟩ := aff_insert_of_split hq (fun x hx ↦ h1 x (hF hx)) (h0' a ha) hFaff
      exact ⟨insert a F, insert_subset (hX₀ ha) (hF.trans hX₁),
        by rw [card_insert_of_notMem hna, hFc], haff⟩
    · push Not at h50 h51
      obtain ⟨x, a, b, ha, hab, hX₀eq⟩ := classify_seven_no_aff_five hc0 h50
      obtain ⟨y, c, d, hc, hcd, hX₁eq⟩ := classify_seven_no_aff_five hc1 h51
      obtain ⟨D, hD, hDc, hDa⟩ :=
        exists_aff_six_of_h3_pair hq h0 h1 ha hab hc hcd hX₀eq hX₁eq
      exact ⟨D, hD.trans (by rw [hunion]), hDc, hDa⟩
lemma exists_two_aff_four {X : Finset ℤ} (hX : 5 ≤ X.card) :
    ∃ D ⊆ X, ∃ E ⊆ X, D.card = 4 ∧ E.card = 4 ∧ Aff D ∧ Aff E ∧ D.sum id ≠ E.sum id := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, _, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  by_cases h2 : 2 ≤ X₁.card
  · obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq (show 3 ≤ X₀.card by omega)
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := one_lt_card.mp (show 1 < X₁.card by omega)
    have hFaff := aff_of_card_le_three (by omega : F.card ≤ 3)
    obtain ⟨hn1, haff1⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a₁ ha₁) hFaff
    obtain ⟨hn2, haff2⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a₂ ha₂) hFaff
    refine ⟨insert a₁ F, insert_subset (hX₁ ha₁) (hF.trans hX₀),
      insert a₂ F, insert_subset (hX₁ ha₂) (hF.trans hX₀),
      by rw [card_insert_of_notMem hn1, hFc], by rw [card_insert_of_notMem hn2, hFc],
      haff1, haff2, ?_⟩
    rw [sum_insert hn1, sum_insert hn2]
    simp only [id_eq]
    omega
  · obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨G, hG, hGc⟩ := exists_subset_card_eq (show 4 ≤ X₀.card by omega)
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := one_lt_card.mp (show 1 < G.card by omega)
    let F₁ := G.erase x₁
    let F₂ := G.erase x₂
    have hF₁c : F₁.card = 3 := by rw [card_erase_of_mem hx₁, hGc]
    have hF₂c : F₂.card = 3 := by rw [card_erase_of_mem hx₂, hGc]
    have hF₁ : F₁ ⊆ X₀ := (erase_subset _ _).trans hG
    have hF₂ : F₂ ⊆ X₀ := (erase_subset _ _).trans hG
    obtain ⟨hn1, haff1⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF₁ hx)) (h1 a ha)
      (aff_of_card_le_three (by omega))
    obtain ⟨hn2, haff2⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF₂ hx)) (h1 a ha)
      (aff_of_card_le_three (by omega))
    have hs1 := sum_erase_add G id hx₁
    have hs2 := sum_erase_add G id hx₂
    refine ⟨insert a F₁, insert_subset (hX₁ ha) (hF₁.trans hX₀),
      insert a F₂, insert_subset (hX₁ ha) (hF₂.trans hX₀),
      by rw [card_insert_of_notMem hn1, hF₁c], by rw [card_insert_of_notMem hn2, hF₂c],
      haff1, haff2, ?_⟩
    rw [sum_insert hn1, sum_insert hn2]
    dsimp only [F₁, F₂]
    simp only [id_eq] at hs1 hs2 ⊢
    omega
lemma exists_two_aff_five {X : Finset ℤ} (hX : 9 ≤ X.card) :
    ∃ D ⊆ X, ∃ E ⊆ X, D.card = 5 ∧ E.card = 5 ∧ Aff D ∧ Aff E ∧ D.sum id ≠ E.sum id := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, _, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  by_cases h2 : 2 ≤ X₁.card
  · obtain ⟨F, hF, hFc, hFaff⟩ := exists_aff_four (show 5 ≤ X₀.card by omega)
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := one_lt_card.mp (show 1 < X₁.card by omega)
    obtain ⟨hn1, haff1⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a₁ ha₁) hFaff
    obtain ⟨hn2, haff2⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF hx)) (h1 a₂ ha₂) hFaff
    refine ⟨insert a₁ F, insert_subset (hX₁ ha₁) (hF.trans hX₀),
      insert a₂ F, insert_subset (hX₁ ha₂) (hF.trans hX₀),
      by rw [card_insert_of_notMem hn1, hFc], by rw [card_insert_of_notMem hn2, hFc],
      haff1, haff2, ?_⟩
    rw [sum_insert hn1, sum_insert hn2]
    simp only [id_eq]
    omega
  · obtain ⟨a, ha⟩ := hX₁ne
    obtain ⟨F₁, hF₁, F₂, hF₂, hF₁c, hF₂c, hF₁a, hF₂a, hFsum⟩ :=
      exists_two_aff_four (show 5 ≤ X₀.card by omega)
    obtain ⟨hn1, haff1⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF₁ hx)) (h1 a ha) hF₁a
    obtain ⟨hn2, haff2⟩ := aff_insert_of_split hq (fun x hx ↦ h0 x (hF₂ hx)) (h1 a ha) hF₂a
    refine ⟨insert a F₁, insert_subset (hX₁ ha) (hF₁.trans hX₀),
      insert a F₂, insert_subset (hX₁ ha) (hF₂.trans hX₀),
      by rw [card_insert_of_notMem hn1, hF₁c], by rw [card_insert_of_notMem hn2, hF₂c],
      haff1, haff2, ?_⟩
    rw [sum_insert hn1, sum_insert hn2]
    simp only [id_eq] at hFsum ⊢
    omega
def Form (G : Finset ℤ) (σ v : ℤ) : Prop :=
  ∃ T ⊆ G, ∃ S ⊆ G, Disjoint T S ∧ (T.card : ℤ) - S.card = σ ∧ v = T.sum id - S.sum id
lemma form_empty {σ v : ℤ} : Form ∅ σ v ↔ σ = 0 ∧ v = 0 := by
  constructor
  · rintro ⟨T, hT, S, hS, -, hc, hv⟩
    rw [subset_empty.mp hT, subset_empty.mp hS] at hc hv
    simp at hc hv
    exact ⟨hc.symm, hv⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨∅, empty_subset _, ∅, empty_subset _, disjoint_empty_left _, by simp, by simp⟩
lemma form_insert {G : Finset ℤ} {a σ v : ℤ} (ha : a ∉ G) :
    Form (insert a G) σ v ↔ Form G σ v ∨ Form G (σ - 1) (v - a) ∨ Form G (σ + 1) (v + a) := by
  constructor
  · rintro ⟨T, hT, S, hS, hd, hc, hv⟩
    by_cases haT : a ∈ T
    · have haS : a ∉ S := fun h => disjoint_left.mp hd haT h
      have hT' : T.erase a ⊆ G := fun x hx => by
        have := hT (mem_of_mem_erase hx)
        rcases mem_insert.mp this with rfl | h
        · exact absurd hx (notMem_erase _ _)
        · exact h
      have hS' : S ⊆ G := fun x hx => by
        rcases mem_insert.mp (hS hx) with rfl | h
        · exact absurd hx haS
        · exact h
      refine Or.inr (Or.inl ⟨T.erase a, hT', S, hS', hd.mono_left (erase_subset _ _), ?_, ?_⟩)
      · rw [card_erase_of_mem haT]
        have := card_pos.mpr ⟨a, haT⟩
        push_cast [Nat.cast_sub (by omega : 1 ≤ T.card)]
        omega
      · have := sum_erase_add T id haT
        simp only [id_eq] at this hv ⊢
        linarith
    · by_cases haS : a ∈ S
      · have hT' : T ⊆ G := fun x hx => by
          rcases mem_insert.mp (hT hx) with rfl | h
          · exact absurd hx haT
          · exact h
        have hS' : S.erase a ⊆ G := fun x hx => by
          have := hS (mem_of_mem_erase hx)
          rcases mem_insert.mp this with rfl | h
          · exact absurd hx (notMem_erase _ _)
          · exact h
        refine Or.inr (Or.inr ⟨T, hT', S.erase a, hS', hd.mono_right (erase_subset _ _), ?_, ?_⟩)
        · rw [card_erase_of_mem haS]
          have := card_pos.mpr ⟨a, haS⟩
          push_cast [Nat.cast_sub (by omega : 1 ≤ S.card)]
          omega
        · have := sum_erase_add S id haS
          simp only [id_eq] at this hv ⊢
          linarith
      · have hT' : T ⊆ G := fun x hx => by
          rcases mem_insert.mp (hT hx) with rfl | h
          · exact absurd hx haT
          · exact h
        have hS' : S ⊆ G := fun x hx => by
          rcases mem_insert.mp (hS hx) with rfl | h
          · exact absurd hx haS
          · exact h
        exact Or.inl ⟨T, hT', S, hS', hd, hc, hv⟩
  · rintro (⟨T, hT, S, hS, hd, hc, hv⟩ | ⟨T, hT, S, hS, hd, hc, hv⟩ | ⟨T, hT, S, hS, hd, hc, hv⟩)
    · exact ⟨T, hT.trans (subset_insert _ _), S, hS.trans (subset_insert _ _), hd, hc, hv⟩
    · have haT : a ∉ T := fun h => ha (hT h)
      have haS : a ∉ S := fun h => ha (hS h)
      refine ⟨insert a T, insert_subset_insert _ hT, S, hS.trans (subset_insert _ _), ?_, ?_, ?_⟩
      · rw [disjoint_insert_left]; exact ⟨haS, hd⟩
      · rw [card_insert_of_notMem haT]; push_cast; omega
      · rw [sum_insert haT]; simp only [id_eq] at hv ⊢; linarith
    · have haT : a ∉ T := fun h => ha (hT h)
      have haS : a ∉ S := fun h => ha (hS h)
      refine ⟨T, hT.trans (subset_insert _ _), insert a S, insert_subset_insert _ hS, ?_, ?_, ?_⟩
      · rw [disjoint_insert_right]; exact ⟨haT, hd⟩
      · rw [card_insert_of_notMem haS]; push_cast; omega
      · rw [sum_insert haS]; simp only [id_eq] at hv ⊢; linarith
lemma form_singleton {a σ v : ℤ} :
    Form {a} σ v ↔ (σ = 0 ∧ v = 0) ∨ (σ = 1 ∧ v = a) ∨ (σ = -1 ∧ v = -a) := by
  rw [← insert_empty_eq a, form_insert (notMem_empty a), form_empty, form_empty, form_empty]
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
lemma form4_three {a b c d v : ℤ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (h : Form {a, b, c, d} 3 v) :
    v = b + c + d ∨ v = a + c + d ∨ v = a + b + d ∨ v = a + b + c := by
  simp only [form_insert (show a ∉ ({b, c, d} : Finset ℤ) by simp [hab, hac, had]),
    form_insert (show b ∉ ({c, d} : Finset ℤ) by simp [hbc, hbd]),
    form_insert (show c ∉ ({d} : Finset ℤ) by simp [hcd]), form_singleton] at h
  omega
def aff (r q : ℤ) (x : ℤ) : ℤ := r + q * x
lemma aff_injective {r q : ℤ} (hq : q ≠ 0) : Function.Injective (aff r q) := by
  intro x y h
  simp only [aff] at h
  exact mul_left_cancel₀ hq (by linarith)
lemma card_image_aff {r q : ℤ} (hq : q ≠ 0) (T : Finset ℤ) :
    (T.image (aff r q)).card = T.card :=
  card_image_of_injective _ (aff_injective hq)
lemma sum_image_aff {r q : ℤ} (hq : q ≠ 0) (T : Finset ℤ) :
    (T.image (aff r q)).sum id = T.card * r + q * T.sum id := by
  rw [sum_image (fun x _ y _ h => aff_injective hq h)]
  simp only [aff, id_eq, sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
lemma subset_image_aff {r q : ℤ} {T G : Finset ℤ} (h : T ⊆ G.image (aff r q)) :
    ∃ T' ⊆ G, T = T'.image (aff r q) := by
  classical
  refine ⟨G.filter (fun x => aff r q x ∈ T), filter_subset _ _, ?_⟩
  ext y
  simp only [mem_image, mem_filter]
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (h hy)
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩
    exact hx
lemma form_image_aff {G : Finset ℤ} {r q σ v : ℤ} (hq : q ≠ 0) :
    Form (G.image (aff r q)) σ v ↔ ∃ w, v = σ * r + q * w ∧ Form G σ w := by
  constructor
  · rintro ⟨T, hT, S, hS, hd, hc, hv⟩
    obtain ⟨T', hT', rfl⟩ := subset_image_aff hT
    obtain ⟨S', hS', rfl⟩ := subset_image_aff hS
    rw [card_image_aff hq, card_image_aff hq] at hc
    rw [sum_image_aff hq, sum_image_aff hq] at hv
    refine ⟨T'.sum id - S'.sum id, ?_, T', hT', S', hS', ?_, hc, rfl⟩
    · rw [← hc]; linear_combination hv
    · exact (disjoint_image (aff_injective hq)).mp hd
  · rintro ⟨w, rfl, T, hT, S, hS, hd, hc, hw⟩
    refine ⟨T.image (aff r q), image_subset_image hT, S.image (aff r q), image_subset_image hS,
      (disjoint_image (aff_injective hq)).mpr hd, ?_, ?_⟩
    · rw [card_image_aff hq, card_image_aff hq]; exact hc
    · rw [sum_image_aff hq, sum_image_aff hq, hw, ← hc]; ring
lemma aff_image_aff_iff {G : Finset ℤ} {r q : ℤ} (hq : q ≠ 0) :
    Aff (G.image (aff r q)) ↔ Aff G := by
  constructor
  · intro h T hT S hS hd hc hs
    have := h (T.image (aff r q)) (image_subset_image hT) (S.image (aff r q))
      (image_subset_image hS) ((disjoint_image (aff_injective hq)).mpr hd)
      (by rw [card_image_aff hq, card_image_aff hq, hc])
      (by rw [sum_image_aff hq, sum_image_aff hq, hc, hs])
    exact image_injective (aff_injective hq) this
  · intro h T hT S hS hd hc hs
    obtain ⟨T', hT', rfl⟩ := subset_image_aff hT
    obtain ⟨S', hS', rfl⟩ := subset_image_aff hS
    rw [card_image_aff hq, card_image_aff hq] at hc
    rw [sum_image_aff hq, sum_image_aff hq, hc] at hs
    have hs' : T'.sum id = S'.sum id := mul_left_cancel₀ hq (by linarith)
    rw [h T' hT' S' hS' ((disjoint_image (aff_injective hq)).mp hd) hc hs']
lemma normalize_split {X₀ X₁ : Finset ℤ} {q r : ℤ} (hq : 0 < q)
    (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ x ∈ X₁, x ≡ r + q [ZMOD 2 * q]) :
    ∃ Z₀ Z₁ : Finset ℤ, (∀ z ∈ Z₀, z % 2 = 0) ∧ (∀ z ∈ Z₁, z % 2 = 1) ∧
      X₀ = Z₀.image (aff r q) ∧ X₁ = Z₁.image (aff r q) := by
  have key : ∀ x : ℤ, q ∣ x - r → x = aff r q ((x - r) / q) := by
    intro x hx
    simp only [aff]
    rw [Int.mul_ediv_cancel' hx]; ring
  refine ⟨X₀.image (fun x => (x - r) / q), X₁.image (fun x => (x - r) / q), ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨k, hk⟩ := (h0 x hx).symm.dvd
    have : x - r = q * (2 * k) := by linarith
    rw [this, Int.mul_ediv_cancel_left _ hq.ne']
    omega
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨k, hk⟩ := (h1 x hx).symm.dvd
    have : x - r = q * (2 * k + 1) := by linarith
    rw [this, Int.mul_ediv_cancel_left _ hq.ne']
    omega
  · rw [image_image]
    ext x
    simp only [mem_image, Function.comp]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := (h0 x hx).symm.dvd
      exact ⟨x, hx, (key x ⟨2 * k, by linarith⟩).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := (h0 y hy).symm.dvd
      rw [← key y ⟨2 * k, by linarith⟩]; exact hy
  · rw [image_image]
    ext x
    simp only [mem_image, Function.comp]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := (h1 x hx).symm.dvd
      exact ⟨x, hx, (key x ⟨2 * k + 1, by linarith⟩).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := (h1 y hy).symm.dvd
      rw [← key y ⟨2 * k + 1, by linarith⟩]; exact hy
lemma child_free {Y X₀ X₁ : Finset ℤ} {q r : ℤ} {k : ℕ} (hq : 0 < q) (hX₀ : X₀ ⊆ Y)
    (hX₁ : X₁ ⊆ Y) (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ x ∈ X₁, x ≡ r + q [ZMOD 2 * q])
    (hne : X₁.Nonempty) (hY : ∀ F ⊆ Y, F.card = k + 1 → ¬ Aff F) :
    ∀ F ⊆ X₀, F.card = k → ¬ Aff F := by
  intro F hF hc ha
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hyF, ha'⟩ := aff_insert_of_split hq (fun x hx => h0 x (hF hx)) (h1 y hy) ha
  exact hY (insert y F) (insert_subset (hX₁ hy) (hF.trans hX₀))
    (by rw [card_insert_of_notMem hyF, hc]) ha'
lemma child_free' {Y X₀ X₁ : Finset ℤ} {q r : ℤ} {k : ℕ} (hq : 0 < q) (hX₀ : X₀ ⊆ Y)
    (hX₁ : X₁ ⊆ Y) (h0 : ∀ x ∈ X₀, x ≡ r [ZMOD 2 * q]) (h1 : ∀ x ∈ X₁, x ≡ r + q [ZMOD 2 * q])
    (hne : X₀.Nonempty) (hY : ∀ F ⊆ Y, F.card = k + 1 → ¬ Aff F) :
    ∀ F ⊆ X₁, F.card = k → ¬ Aff F := by
  refine child_free (X₁ := X₀) (r := r + q) hq hX₁ hX₀ h1 (fun x hx => ?_) hne hY
  exact (h0 x hx).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
lemma ne_of_emod_ne {x y : ℤ} (h : x % 2 ≠ y % 2) : x ≠ y := fun e => h (by rw [e])
lemma card_le_four_of_free {X : Finset ℤ} (h : ∀ F ⊆ X, F.card = 4 → ¬ Aff F) : X.card ≤ 4 := by
  by_contra hc
  obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_four (by omega : 5 ≤ X.card)
  exact h D hD hDc hDa
lemma aff_three_one {a b c y : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : a % 2 = b % 2) (hpb : b % 2 = c % 2) (hy : y % 2 ≠ a % 2) :
    Aff ({a, b, c, y} : Finset ℤ) := by
  have hK : Aff ({a, b, c} : Finset ℤ) := aff_of_card_le_three (card_le_three)
  have hres : ∀ x ∈ ({a, b, c} : Finset ℤ), x ≡ a % 2 [ZMOD 2 * 1] := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    simp only [Int.ModEq]
    rcases hx with rfl | rfl | rfl <;> omega
  have hya : y ≡ a % 2 + 1 [ZMOD 2 * 1] := by simp only [Int.ModEq]; omega
  obtain ⟨_, h⟩ := aff_insert_of_split (by norm_num) hres hya hK
  have he : ({a, b, c, y} : Finset ℤ) = insert y {a, b, c} := by
    ext x; simp only [mem_insert, mem_singleton]; tauto
  rw [he]; exact h
lemma common_pair4 {a b c d t : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c) (h1 : t = c + d ∨ t = b + d ∨ t = b + c)
    (h2 : t = c + d ∨ t = a + d ∨ t = a + c) (h3 : t = b + d ∨ t = a + d ∨ t = a + b)
    (h4 : t = b + c ∨ t = a + c ∨ t = a + b) : t = a + d := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega
lemma K1_four {a b c d y1 y2 w : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c) (hy : y1 ≠ y2)
    (F : ∀ y, y = y1 ∨ y = y2 → Form {2 * b, 2 * c, 2 * d, 2 * y + 1} 3 w ∧
      Form {2 * a, 2 * c, 2 * d, 2 * y + 1} 3 w ∧ Form {2 * a, 2 * b, 2 * d, 2 * y + 1} 3 w ∧
      Form {2 * a, 2 * b, 2 * c, 2 * y + 1} 3 w) : False := by
  have key : ∀ y, y = y1 ∨ y = y2 →
      (∀ e, w = 2 * e → False) ∧ (∀ e, w = 2 * e + 1 → e - y = a + d) := by
    intro y hyy
    obtain ⟨f1, f2, f3, f4⟩ := F y hyy
    have g1 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f1
    have g2 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f2
    have g3 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f3
    have g4 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f4
    clear f1 f2 f3 f4 F hy
    constructor
    · intro e he
      subst he
      clear g3 g4
      omega
    · intro e he
      subst he
      apply common_pair4 hab hbc hcd hrel <;> omega
  rcases Int.emod_two_eq_zero_or_one w with hw | hw
  · exact (key y1 (Or.inl rfl)).1 (w / 2) (by omega)
  · have := (key y1 (Or.inl rfl)).2 (w / 2) (by omega)
    have := (key y2 (Or.inr rfl)).2 (w / 2) (by omega)
    omega
lemma k1t_two_ne {x y : ℤ} (h : x ≠ y) : 2 * x ≠ 2 * y := fun e ↦ h (by omega)
lemma k1t_odd_ne {x y : ℤ} (h : x ≠ y) : 2 * x + 1 ≠ 2 * y + 1 := fun e ↦ h (by omega)
lemma k1t_even_odd (x y : ℤ) : 2 * x ≠ 2 * y + 1 := by omega
lemma k1t_odd_even (x y : ℤ) : 2 * y + 1 ≠ 2 * x := by omega
lemma k1t_par (c t : ℤ) (h : 2 * c = 2 * t + 3) : False := by omega
lemma k1t_F_even {x1 x2 x3 y w c : ℤ} (hw : w = 2 * c)
    (h : w = 2 * x2 + 2 * x3 + (2 * y + 1) ∨ w = 2 * x1 + 2 * x3 + (2 * y + 1) ∨
      w = 2 * x1 + 2 * x2 + (2 * y + 1) ∨ w = 2 * x1 + 2 * x2 + 2 * x3) :
    c = x1 + x2 + x3 := by
  subst hw
  rcases h with h | h | h | h <;> omega
lemma k1t_F_odd {x1 x2 x3 y w c : ℤ} (hw : w = 2 * c + 1)
    (h : w = 2 * x2 + 2 * x3 + (2 * y + 1) ∨ w = 2 * x1 + 2 * x3 + (2 * y + 1) ∨
      w = 2 * x1 + 2 * x2 + (2 * y + 1) ∨ w = 2 * x1 + 2 * x2 + 2 * x3) :
    c = x2 + x3 + y ∨ c = x1 + x3 + y ∨ c = x1 + x2 + y := by
  subst hw
  rcases h with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))
  · exfalso; omega
lemma k1t_G_even {y1 y2 y3 x w c : ℤ} (hw : w = 2 * c)
    (h : w = 2 * y2 + 1 + (2 * y3 + 1) + 2 * x ∨ w = 2 * y1 + 1 + (2 * y3 + 1) + 2 * x ∨
      w = 2 * y1 + 1 + (2 * y2 + 1) + 2 * x ∨ w = 2 * y1 + 1 + (2 * y2 + 1) + (2 * y3 + 1)) :
    c = y2 + y3 + 1 + x ∨ c = y1 + y3 + 1 + x ∨ c = y1 + y2 + 1 + x := by
  subst hw
  rcases h with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))
  · exfalso; omega
lemma k1t_G_odd {y1 y2 y3 x w c : ℤ} (hw : w = 2 * c + 1)
    (h : w = 2 * y2 + 1 + (2 * y3 + 1) + 2 * x ∨ w = 2 * y1 + 1 + (2 * y3 + 1) + 2 * x ∨
      w = 2 * y1 + 1 + (2 * y2 + 1) + 2 * x ∨ w = 2 * y1 + 1 + (2 * y2 + 1) + (2 * y3 + 1)) :
    c = y1 + y2 + y3 + 1 := by
  subst hw
  rcases h with h | h | h | h <;> omega
lemma k1t_close {x1 x2 x3 p1 p2 p3 c : ℤ} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (e1 : c = p1 + x1 ∨ c = p2 + x1 ∨ c = p3 + x1)
    (e2 : c = p1 + x2 ∨ c = p2 + x2 ∨ c = p3 + x2)
    (e3 : c = p1 + x3 ∨ c = p2 + x3 ∨ c = p3 + x3)
    (hperm : c + c + c ≠ p1 + p2 + p3 + (x1 + x2 + x3)) : False := by
  rcases e1 with h1 | h1 | h1 <;> rcases e2 with h2 | h2 | h2
  · exact h12 (by linear_combination h2 - h1)
  · rcases e3 with h3 | h3 | h3
    · exact h13 (by linear_combination h3 - h1)
    · exact h23 (by linear_combination h3 - h2)
    · exact hperm (by linear_combination h1 + h2 + h3)
  · rcases e3 with h3 | h3 | h3
    · exact h13 (by linear_combination h3 - h1)
    · exact hperm (by linear_combination h1 + h2 + h3)
    · exact h23 (by linear_combination h3 - h2)
  · rcases e3 with h3 | h3 | h3
    · exact h23 (by linear_combination h3 - h2)
    · exact h13 (by linear_combination h3 - h1)
    · exact hperm (by linear_combination h1 + h2 + h3)
  · exact h12 (by linear_combination h2 - h1)
  · rcases e3 with h3 | h3 | h3
    · exact hperm (by linear_combination h1 + h2 + h3)
    · exact h13 (by linear_combination h3 - h1)
    · exact h23 (by linear_combination h3 - h2)
  · rcases e3 with h3 | h3 | h3
    · exact h23 (by linear_combination h3 - h2)
    · exact hperm (by linear_combination h1 + h2 + h3)
    · exact h13 (by linear_combination h3 - h1)
  · rcases e3 with h3 | h3 | h3
    · exact hperm (by linear_combination h1 + h2 + h3)
    · exact h23 (by linear_combination h3 - h2)
    · exact h13 (by linear_combination h3 - h1)
  · exact h12 (by linear_combination h2 - h1)
lemma K1_three {a1 a2 a3 b1 b2 b3 w : ℤ} (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (g12 : b1 ≠ b2) (g13 : b1 ≠ b3) (g23 : b2 ≠ b3)
    (F1 : Form {2 * a1, 2 * a2, 2 * a3, 2 * b1 + 1} 3 w)
    (G1 : Form {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, 2 * a1} 3 w)
    (G2 : Form {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, 2 * a2} 3 w)
    (G3 : Form {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, 2 * a3} 3 w)
    (F2 : Form {2 * a1, 2 * a2, 2 * a3, 2 * b2 + 1} 3 w)
    (F3 : Form {2 * a1, 2 * a2, 2 * a3, 2 * b3 + 1} 3 w) : False := by
  have k1 := form4_three (k1t_two_ne h12) (k1t_two_ne h13) (k1t_even_odd a1 b1)
    (k1t_two_ne h23) (k1t_even_odd a2 b1) (k1t_even_odd a3 b1) F1
  have k2 := form4_three (k1t_two_ne h12) (k1t_two_ne h13) (k1t_even_odd a1 b2)
    (k1t_two_ne h23) (k1t_even_odd a2 b2) (k1t_even_odd a3 b2) F2
  have k3 := form4_three (k1t_two_ne h12) (k1t_two_ne h13) (k1t_even_odd a1 b3)
    (k1t_two_ne h23) (k1t_even_odd a2 b3) (k1t_even_odd a3 b3) F3
  have e1 := form4_three (k1t_odd_ne g12) (k1t_odd_ne g13) (k1t_odd_even a1 b1)
    (k1t_odd_ne g23) (k1t_odd_even a1 b2) (k1t_odd_even a1 b3) G1
  have e2 := form4_three (k1t_odd_ne g12) (k1t_odd_ne g13) (k1t_odd_even a2 b1)
    (k1t_odd_ne g23) (k1t_odd_even a2 b2) (k1t_odd_even a2 b3) G2
  have e3 := form4_three (k1t_odd_ne g12) (k1t_odd_ne g13) (k1t_odd_even a3 b1)
    (k1t_odd_ne g23) (k1t_odd_even a3 b2) (k1t_odd_even a3 b3) G3
  obtain ⟨c, hc | hc⟩ := Int.even_or_odd' w
  · exact k1t_close h12 h13 h23 (k1t_G_even hc e1) (k1t_G_even hc e2) (k1t_G_even hc e3)
      fun h ↦ k1t_par c (b1 + b2 + b3) (by linear_combination h - k1t_F_even hc k1)
  · exact k1t_close g12 g13 g23 (k1t_F_odd hc k1) (k1t_F_odd hc k2) (k1t_F_odd hc k3)
      fun h ↦ k1t_par c (a1 + a2 + a3 - 2) (by linear_combination h - k1t_G_odd hc e1)
lemma transfer_forms {Y Z : Finset ℤ} {r q σ v : ℤ} {k : ℕ} (hq : q ≠ 0)
    (hYZ : Y = Z.image (aff r q)) (hv : ∀ H ⊆ Y, H.card = k → Aff H → Form H σ v)
    {H0 : Finset ℤ} (hH0 : H0 ⊆ Z) (hH0c : H0.card = k) (hH0a : Aff H0) :
    ∃ w, v = σ * r + q * w ∧ ∀ H ⊆ Z, H.card = k → Aff H → Form H σ w := by
  have himg : ∀ H ⊆ Z, H.card = k → Aff H → ∃ w, v = σ * r + q * w ∧ Form H σ w := by
    intro H hH hc ha
    exact (form_image_aff hq).mp (hv _ (hYZ ▸ image_subset_image hH)
      (by rw [card_image_aff hq]; exact hc) ((aff_image_aff_iff hq).mpr ha))
  obtain ⟨w, hw, -⟩ := himg H0 hH0 hH0c hH0a
  refine ⟨w, hw, fun H hH hc ha => ?_⟩
  obtain ⟨w', hw', hf⟩ := himg H hH hc ha
  have : w' = w := mul_left_cancel₀ hq (by linarith)
  rwa [this] at hf
lemma even_four {Z : Finset ℤ} (hZ : ∀ z ∈ Z, z % 2 = 0) (hc : Z.card = 4) :
    ∃ a b c d : ℤ, a < b ∧ b < c ∧ c < d ∧ Z = {2 * a, 2 * b, 2 * c, 2 * d} := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := finset_card_four_sorted hc
  have ha := hZ a (by simp); have hb := hZ b (by simp)
  have hc' := hZ c (by simp); have hd := hZ d (by simp)
  refine ⟨a / 2, b / 2, c / 2, d / 2, by omega, by omega, by omega, ?_⟩
  rw [show 2 * (a / 2) = a by omega, show 2 * (b / 2) = b by omega,
    show 2 * (c / 2) = c by omega, show 2 * (d / 2) = d by omega]
lemma even_three {Z : Finset ℤ} (hZ : ∀ z ∈ Z, z % 2 = 0) (hc : Z.card = 3) :
    ∃ a b c : ℤ, a < b ∧ b < c ∧ Z = {2 * a, 2 * b, 2 * c} := by
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := finset_card_three_sorted hc
  have ha := hZ a (by simp); have hb := hZ b (by simp); have hc' := hZ c (by simp)
  refine ⟨a / 2, b / 2, c / 2, by omega, by omega, ?_⟩
  rw [show 2 * (a / 2) = a by omega, show 2 * (b / 2) = b by omega,
    show 2 * (c / 2) = c by omega]
lemma odd_three {Z : Finset ℤ} (hZ : ∀ z ∈ Z, z % 2 = 1) (hc : Z.card = 3) :
    ∃ a b c : ℤ, a < b ∧ b < c ∧ Z = {2 * a + 1, 2 * b + 1, 2 * c + 1} := by
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := finset_card_three_sorted hc
  have ha := hZ a (by simp); have hb := hZ b (by simp); have hc' := hZ c (by simp)
  refine ⟨a / 2, b / 2, c / 2, by omega, by omega, ?_⟩
  rw [show 2 * (a / 2) + 1 = a by omega, show 2 * (b / 2) + 1 = b by omega,
    show 2 * (c / 2) + 1 = c by omega]
lemma odd_two {Z : Finset ℤ} (hZ : ∀ z ∈ Z, z % 2 = 1) (hc : 2 ≤ Z.card) :
    ∃ a b : ℤ, a ≠ b ∧ 2 * a + 1 ∈ Z ∧ 2 * b + 1 ∈ Z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < Z.card by omega)
  have h1 := hZ x hx; have h2 := hZ y hy
  refine ⟨x / 2, y / 2, by omega, ?_, ?_⟩
  · rw [show 2 * (x / 2) + 1 = x by omega]; exact hx
  · rw [show 2 * (y / 2) + 1 = y by omega]; exact hy
lemma card_four_of {a b c d : ℤ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset ℤ).card = 4 := by
  rw [card_insert_of_notMem (by simp [hab, hac, had]),
    card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
lemma aff_eeeo {a b c y : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Aff ({2 * a, 2 * b, 2 * c, 2 * y + 1} : Finset ℤ) :=
  aff_three_one (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
lemma aff_oooe {a b c y : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Aff ({2 * a + 1, 2 * b + 1, 2 * c + 1, 2 * y} : Finset ℤ) :=
  aff_three_one (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem K1 {Y : Finset ℤ} (hY : ∀ F ⊆ Y, F.card = 5 → ¬ Aff F) (h6 : 6 ≤ Y.card) {v : ℤ}
    (hv : ∀ H ⊆ Y, H.card = 4 → Aff H → Form H 3 v) : False := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, hX₀ne, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ Y.card)
  have hcard : X₀.card + X₁.card = Y.card := by rw [← card_union_of_disjoint hdisj, hunion]
  have f0 := child_free hq hX₀ hX₁ h0 h1 hX₁ne hY
  have f1 := child_free' hq hX₀ hX₁ h0 h1 hX₀ne hY
  have c0 := card_le_four_of_free f0
  have c1 := card_le_four_of_free f1
  obtain ⟨Z₀, Z₁, e0, o1, rfl, rfl⟩ := normalize_split hq h0 h1
  have hq' : q ≠ 0 := hq.ne'
  rw [card_image_aff hq'] at c0 hle hcard
  rw [card_image_aff hq'] at c1 hle hcard
  have hYZ : Y = (Z₀ ∪ Z₁).image (aff r q) := by rw [image_union, hunion]
  have h3 : 3 ≤ Z₀.card := by omega
  obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq h3
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := even_three (fun z hz => e0 z (hK hz)) hKc
  obtain ⟨y, hy⟩ := (card_pos.mp (show 0 < Z₁.card by
    have := card_pos.mpr hX₁ne; rwa [card_image_aff hq'] at this))
  obtain ⟨y', rfl⟩ : ∃ y', y = 2 * y' + 1 := ⟨y / 2, by have := o1 y hy; omega⟩
  have hH0 : ({2 * a, 2 * b, 2 * c, 2 * y' + 1} : Finset ℤ) ⊆ Z₀ ∪ Z₁ := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_union_left _ (hK (by simp))
    · exact mem_union_left _ (hK (by simp))
    · exact mem_union_left _ (hK (by simp))
    · exact mem_union_right _ hy
  obtain ⟨w, -, hw⟩ := transfer_forms hq' hYZ hv hH0
    (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (aff_eeeo (by omega) (by omega) (by omega))
  clear hK hKc hH0 hy
  rcases (show Z₀.card = 4 ∨ (Z₀.card = 3 ∧ Z₁.card = 3) by omega) with h4 | ⟨h3', h3''⟩
  · obtain ⟨α, β, γ, δ, h1', h2', h3', rfl⟩ := even_four e0 h4
    have hna : ¬ Aff ({2 * α, 2 * β, 2 * γ, 2 * δ} : Finset ℤ) := by
      intro ha
      exact f0 _ (subset_refl _) (by rw [card_image_aff hq', h4])
        ((aff_image_aff_iff hq').mpr ha)
    have hrel : α + δ = β + γ := by
      by_contra hne
      exact hna ((aff_four_iff (by omega) (by omega) (by omega)).mpr (by omega))
    obtain ⟨y1, y2, hy12, hy1, hy2⟩ := odd_two o1 (by omega)
    refine K1_four (w := w) h1' h2' h3' hrel hy12 (fun t ht => ?_)
    have hyt : 2 * t + 1 ∈ Z₁ := by rcases ht with rfl | rfl <;> assumption
    have mem : ∀ x ∈ ({2 * α, 2 * β, 2 * γ, 2 * δ} : Finset ℤ), x ∈
        ({2 * α, 2 * β, 2 * γ, 2 * δ} : Finset ℤ) ∪ Z₁ := fun x hx => mem_union_left _ hx
    have sub : ∀ u v' z : ℤ, u ∈ ({2 * α, 2 * β, 2 * γ, 2 * δ} : Finset ℤ) →
        v' ∈ ({2 * α, 2 * β, 2 * γ, 2 * δ} : Finset ℤ) →
        z ∈ ({2 * α, 2 * β, 2 * γ, 2 * δ} : Finset ℤ) →
        ({u, v', z, 2 * t + 1} : Finset ℤ) ⊆ {2 * α, 2 * β, 2 * γ, 2 * δ} ∪ Z₁ := by
      intro u v' z hu hv' hz x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with h | h | h | h <;> rw [h]
      · exact mem _ hu
      · exact mem _ hv'
      · exact mem _ hz
      · exact mem_union_right _ hyt
    refine ⟨hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (card_four_of (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega)),
      hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (card_four_of (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega)),
      hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (card_four_of (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega)),
      hw _ (sub _ _ _ (by simp) (by simp) (by simp)) (card_four_of (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega))⟩
  · obtain ⟨a1, a2, a3, g1, g2, rfl⟩ := even_three e0 h3'
    obtain ⟨b1, b2, b3, k1, k2, rfl⟩ := odd_three o1 h3''
    have sub1 : ∀ z, z ∈ ({2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1} : Finset ℤ) →
        ({2 * a1, 2 * a2, 2 * a3, z} : Finset ℤ) ⊆
          {2 * a1, 2 * a2, 2 * a3} ∪ {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1} := by
      intro z hz x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_union_left _ (by simp)
      · exact mem_union_left _ (by simp)
      · exact mem_union_left _ (by simp)
      · exact mem_union_right _ hz
    have sub2 : ∀ z, z ∈ ({2 * a1, 2 * a2, 2 * a3} : Finset ℤ) →
        ({2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, z} : Finset ℤ) ⊆
          {2 * a1, 2 * a2, 2 * a3} ∪ {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1} := by
      intro z hz x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_union_right _ (by simp)
      · exact mem_union_right _ (by simp)
      · exact mem_union_right _ (by simp)
      · exact mem_union_left _ hz
    exact K1_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hw _ (sub1 _ (by simp)) (card_four_of (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega)))
      (hw _ (sub2 _ (by simp)) (card_four_of (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (aff_oooe (by omega) (by omega) (by omega)))
      (hw _ (sub2 _ (by simp)) (card_four_of (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (aff_oooe (by omega) (by omega) (by omega)))
      (hw _ (sub2 _ (by simp)) (card_four_of (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (aff_oooe (by omega) (by omega) (by omega)))
      (hw _ (sub1 _ (by simp)) (card_four_of (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega)))
      (hw _ (sub1 _ (by simp)) (card_four_of (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega)))
lemma K1p_four_one {a b c d y w : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c)
    (f1 : Form {2 * b, 2 * c, 2 * d, 2 * y + 1} 3 w) (f2 : Form {2 * a, 2 * c, 2 * d, 2 * y + 1} 3 w)
    (f3 : Form {2 * a, 2 * b, 2 * d, 2 * y + 1} 3 w) (f4 : Form {2 * a, 2 * b, 2 * c, 2 * y + 1} 3 w) :
    w = 2 * y + 1 + 2 * (a + d) := by
  have g1 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f1
  have g2 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f2
  have g3 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f3
  have g4 := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) f4
  clear f1 f2 f3 f4
  rcases Int.emod_two_eq_zero_or_one w with hw | hw
  · exfalso; clear g3 g4; omega
  · obtain ⟨e, rfl⟩ : ∃ e, w = 2 * e + 1 := ⟨w / 2, by omega⟩
    clear hw
    have := common_pair4 (t := e - y) hab hbc hcd hrel (by omega) (by omega) (by omega) (by omega)
    omega
lemma sum_perm3 {u1 u2 u3 p1 p2 p3 : ℤ} (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (k1 : u1 = p1 ∨ u1 = p2 ∨ u1 = p3) (k2 : u2 = p1 ∨ u2 = p2 ∨ u2 = p3)
    (k3 : u3 = p1 ∨ u3 = p2 ∨ u3 = p3) : u1 + u2 + u3 = p1 + p2 + p3 := by
  rcases k1 with k1 | k1 | k1 <;> rcases k2 with k2 | k2 | k2 <;>
    rcases k3 with k3 | k3 | k3 <;> omega
lemma K1p_three_two {a1 a2 a3 y1 y2 w1 w2 w3 w4 : ℤ} (h12 : a1 ≠ a2) (h13 : a1 ≠ a3)
    (h23 : a2 ≠ a3) (hy : y1 ≠ y2)
    (hw : ∀ w, w = w1 ∨ w = w2 ∨ w = w3 ∨ w = w4 →
      Form {2 * a1, 2 * a2, 2 * a3, 2 * y1 + 1} 3 w ∧ Form {2 * a1, 2 * a2, 2 * a3, 2 * y2 + 1} 3 w)
    (d12 : w1 ≠ w2) (d13 : w1 ≠ w3) (d14 : w1 ≠ w4) (d23 : w2 ≠ w3) (d24 : w2 ≠ w4)
    (d34 : w3 ≠ w4) : False := by
  have key : ∀ w, w = w1 ∨ w = w2 ∨ w = w3 ∨ w = w4 →
      w = 2 * (a1 + a2 + a3) ∨ ∃ x, w = 2 * x + 1 ∧
        (x - y1 = a2 + a3 ∨ x - y1 = a1 + a3 ∨ x - y1 = a1 + a2) ∧
        (x - y2 = a2 + a3 ∨ x - y2 = a1 + a3 ∨ x - y2 = a1 + a2) := by
    intro w hw'
    obtain ⟨f1, f2⟩ := hw w hw'
    clear hw hw' d12 d13 d14 d23 d24 d34
    have e12 : 2 * a1 ≠ 2 * a2 := by omega
    have e13 : 2 * a1 ≠ 2 * a3 := by omega
    have e23 : 2 * a2 ≠ 2 * a3 := by omega
    have o1 : ∀ a y : ℤ, 2 * a ≠ 2 * y + 1 := fun a y => by omega
    have g1 := form4_three e12 e13 (o1 _ _) e23 (o1 _ _) (o1 _ _) f1
    have g2 := form4_three e12 e13 (o1 _ _) e23 (o1 _ _) (o1 _ _) f2
    clear f1 f2 e12 e13 e23 o1 h12 h13 h23 hy
    rcases Int.emod_two_eq_zero_or_one w with h | h
    · left; clear g2; omega
    · right
      refine ⟨w / 2, by omega, ?_, ?_⟩
      · clear g2; omega
      · clear g1; omega
  have hp12 : a2 + a3 ≠ a1 + a3 := by omega
  have hp13 : a2 + a3 ≠ a1 + a2 := by omega
  have hp23 : a1 + a3 ≠ a1 + a2 := by omega
  have three : ∀ x x' x'' : ℤ, x ≠ x' → x ≠ x'' → x' ≠ x'' →
      ((x - y1 = a2 + a3 ∨ x - y1 = a1 + a3 ∨ x - y1 = a1 + a2) ∧
        (x - y2 = a2 + a3 ∨ x - y2 = a1 + a3 ∨ x - y2 = a1 + a2)) →
      ((x' - y1 = a2 + a3 ∨ x' - y1 = a1 + a3 ∨ x' - y1 = a1 + a2) ∧
        (x' - y2 = a2 + a3 ∨ x' - y2 = a1 + a3 ∨ x' - y2 = a1 + a2)) →
      ((x'' - y1 = a2 + a3 ∨ x'' - y1 = a1 + a3 ∨ x'' - y1 = a1 + a2) ∧
        (x'' - y2 = a2 + a3 ∨ x'' - y2 = a1 + a3 ∨ x'' - y2 = a1 + a2)) → False := by
    intro x x' x'' n1 n2 n3 ⟨u1, v1⟩ ⟨u2, v2⟩ ⟨u3, v3⟩
    have s1 := sum_perm3 (sub_left_injective.ne n1) (sub_left_injective.ne n2)
      (sub_left_injective.ne n3) u1 u2 u3
    have s2 := sum_perm3 (sub_left_injective.ne n1) (sub_left_injective.ne n2)
      (sub_left_injective.ne n3) v1 v2 v3
    exact hy (by linarith)
  have odd_of : ∀ w, (w = w1 ∨ w = w2 ∨ w = w3 ∨ w = w4) → w ≠ 2 * (a1 + a2 + a3) →
      ∃ x, w = 2 * x + 1 ∧
        ((x - y1 = a2 + a3 ∨ x - y1 = a1 + a3 ∨ x - y1 = a1 + a2) ∧
        (x - y2 = a2 + a3 ∨ x - y2 = a1 + a3 ∨ x - y2 = a1 + a2)) := by
    intro w hw' hne
    rcases key w hw' with h | ⟨x, hx, h⟩
    · exact absurd h hne
    · exact ⟨x, hx, h⟩
  have dist : ∀ x x' : ℤ, 2 * x + 1 ≠ 2 * x' + 1 → x ≠ x' := fun x x' h e => h (by rw [e])
  have m1 : w1 = w1 ∨ w1 = w2 ∨ w1 = w3 ∨ w1 = w4 := Or.inl rfl
  have m2 : w2 = w1 ∨ w2 = w2 ∨ w2 = w3 ∨ w2 = w4 := Or.inr (Or.inl rfl)
  have m3 : w3 = w1 ∨ w3 = w2 ∨ w3 = w3 ∨ w3 = w4 := Or.inr (Or.inr (Or.inl rfl))
  have m4 : w4 = w1 ∨ w4 = w2 ∨ w4 = w3 ∨ w4 = w4 := Or.inr (Or.inr (Or.inr rfl))
  by_cases e1 : w1 = 2 * (a1 + a2 + a3)
  · obtain ⟨x2, rfl, p2⟩ := odd_of _ m2 (fun h => d12 (by rw [e1, h]))
    obtain ⟨x3, rfl, p3⟩ := odd_of _ m3 (fun h => d13 (by rw [e1, h]))
    obtain ⟨x4, rfl, p4⟩ := odd_of _ m4 (fun h => d14 (by rw [e1, h]))
    exact three _ _ _ (dist _ _ d23) (dist _ _ d24) (dist _ _ d34) p2 p3 p4
  · obtain ⟨x1, rfl, p1⟩ := odd_of _ m1 e1
    by_cases e2 : w2 = 2 * (a1 + a2 + a3)
    · obtain ⟨x3, rfl, p3⟩ := odd_of _ m3 (fun h => d23 (by rw [e2, h]))
      obtain ⟨x4, rfl, p4⟩ := odd_of _ m4 (fun h => d24 (by rw [e2, h]))
      exact three _ _ _ (dist _ _ d13) (dist _ _ d14) (dist _ _ d34) p1 p3 p4
    · obtain ⟨x2, rfl, p2⟩ := odd_of _ m2 e2
      by_cases e3 : w3 = 2 * (a1 + a2 + a3)
      · obtain ⟨x4, rfl, p4⟩ := odd_of _ m4 (fun h => d34 (by rw [e3, h]))
        exact three _ _ _ (dist _ _ d12) (dist _ _ d14) (dist _ _ d24) p1 p2 p4
      · obtain ⟨x3, rfl, p3⟩ := odd_of _ m3 e3
        exact three _ _ _ (dist _ _ d12) (dist _ _ d13) (dist _ _ d23) p1 p2 p3
lemma form_mod {G : Finset ℤ} {c n σ v : ℤ} (hG : ∀ x ∈ G, x ≡ c [ZMOD n])
    (h : Form G σ v) : v ≡ σ * c [ZMOD n] := by
  obtain ⟨T, hT, S, hS, -, hc, rfl⟩ := h
  have h1 := subset_sum_congr hT hG
  have h2 := subset_sum_congr hS hG
  have := h1.sub h2
  rw [← hc]
  convert this using 1
  ring
lemma form_card_le {G : Finset ℤ} {σ v : ℤ} (h : Form G σ v) : |σ| ≤ G.card := by
  obtain ⟨T, hT, S, hS, hd, hc, -⟩ := h
  have : T.card + S.card ≤ G.card := by
    rw [← card_union_of_disjoint hd]; exact card_le_card (union_subset hT hS)
  rw [abs_le]; constructor <;> omega
lemma diss_of_aff {F : Finset ℤ} {r : ℤ} (hr : r % 2 = 1) (hF : ∀ x ∈ F, x % 8 = r % 8)
    (hc : F.card ≤ 7) (ha : Aff F) : AddDissociated (F : Set ℤ) := by
  rw [← not_not (a := AddDissociated _), not_addDissociated_iff_exists_disjoint]
  rintro ⟨T, S, hT, hS, hd, hne, hs⟩
  rw [coe_subset] at hT hS
  have hTS : T.card + S.card ≤ 7 := by
    rw [← card_union_of_disjoint hd]; exact (card_le_card (union_subset hT hS)).trans hc
  have hF8 : ∀ x ∈ F, x ≡ r [ZMOD 8] := fun x hx => hF x hx
  have hmod := (subset_sum_congr hT hF8).symm.trans (hs ▸ subset_sum_congr hS hF8)
  have hcard : T.card = S.card := by
    have h1 := hmod.dvd
    obtain ⟨k, hk⟩ := h1
    have : ((S.card : ℤ) - T.card) * r = 8 * k := by linarith
    have hodd : ((S.card : ℤ) - T.card) % 8 = 0 := by
      have h2 : (((S.card : ℤ) - T.card) * r) % 8 = 0 := by rw [this]; simp
      have hr8 : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
      rcases hr8 with h | h | h | h <;>
        · rw [Int.mul_emod, h] at h2; omega
    omega
  exact hne (ha T hT S hS hd hcard hs)
lemma cross_form {D : Finset ℤ} {p r : ℤ} (hr : r % 2 = 1) (hD : ∀ x ∈ D, x % 8 = r % 8)
    (hp : p % 8 = (r + 4) % 8) (hc : D.card = 6) (ha : Aff D)
    (hdep : ¬ AddDissociated ((insert p D : Finset ℤ) : Set ℤ)) :
    Form D 5 p ∨ Form D (-3) p := by
  have hpD : p ∉ D := fun h => by have := hD p h; omega
  rw [not_addDissociated_iff_exists_disjoint] at hdep
  obtain ⟨T, S, hT, hS, hd, hne, hs⟩ := hdep
  rw [coe_subset] at hT hS
  have hDdiss := diss_of_aff hr hD (by omega) ha
  have key : ∀ T S : Finset ℤ, T ⊆ insert p D → S ⊆ insert p D → Disjoint T S →
      T.sum id = S.sum id → p ∈ T → Form D 5 p ∨ Form D (-3) p := by
    intro T S hT hS hd hs hpT
    have hpS : p ∉ S := fun h => disjoint_left.mp hd hpT h
    have hT' : T.erase p ⊆ D := fun x hx => by
      rcases mem_insert.mp (hT (mem_of_mem_erase hx)) with rfl | h
      · exact absurd hx (notMem_erase _ _)
      · exact h
    have hS' : S ⊆ D := fun x hx => by
      rcases mem_insert.mp (hS hx) with rfl | h
      · exact absurd hx hpS
      · exact h
    have hsum : p = S.sum id - (T.erase p).sum id := by
      have := sum_erase_add T id hpT
      simp only [id_eq] at this hs ⊢
      linarith
    have hform : Form D ((S.card : ℤ) - (T.erase p).card) p :=
      ⟨S, hS', T.erase p, hT', (hd.mono_left (erase_subset _ _)).symm, rfl, hsum⟩
    have hD8 : ∀ x ∈ D, x ≡ r [ZMOD 8] := fun x hx => hD x hx
    have hm := form_mod hD8 hform
    have hle := form_card_le hform
    rw [hc] at hle
    set σ : ℤ := (S.card : ℤ) - (T.erase p).card with hσ
    have hσ5 : σ = 5 ∨ σ = -3 := by
      have h1 : p % 8 = (σ * r) % 8 := hm
      rw [abs_le] at hle
      have hr8 : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
      obtain ⟨hlo, hhi⟩ := hle
      have hσ' : σ = -6 ∨ σ = -5 ∨ σ = -4 ∨ σ = -3 ∨ σ = -2 ∨ σ = -1 ∨ σ = 0 ∨ σ = 1 ∨
          σ = 2 ∨ σ = 3 ∨ σ = 4 ∨ σ = 5 ∨ σ = 6 := by omega
      rcases hσ' with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at h1 <;>
        rcases hr8 with h' | h' | h' | h' <;> omega
    rcases hσ5 with h5 | h3
    · left; rw [← h5]; exact hform
    · right; rw [← h3]; exact hform
  by_cases hpT : p ∈ T
  · exact key T S hT hS hd hs hpT
  · by_cases hpS : p ∈ S
    · exact key S T hS hT hd.symm hs.symm hpS
    · have hT' : T ⊆ D := fun x hx => by
        rcases mem_insert.mp (hT hx) with rfl | h
        · exact absurd hx hpT
        · exact h
      have hS' : S ⊆ D := fun x hx => by
        rcases mem_insert.mp (hS hx) with rfl | h
        · exact absurd hx hpS
        · exact h
      exact absurd (hDdiss (coe_subset.mpr hT') (coe_subset.mpr hS') hs) hne
lemma cycle {G : Finset ℤ} {p u c : ℤ} (hc : c % 2 = 1) (hp : p % 16 = c % 16)
    (hG : ∀ x ∈ G, x % 16 = (5 * c) % 16) (hu : u % 16 = (5 * c + 8) % 16)
    (hGc : G.card = 5) (ha : Aff G)
    (hdep : ¬ AddDissociated ((insert p (insert u G) : Finset ℤ) : Set ℤ)) :
    Form G (-3) p ∨ Form G 4 (p - u) := by
  have hG16 : ∀ x ∈ G, x ≡ 5 * c [ZMOD 2 * 8] := fun x hx => hG x hx
  have hu16 : u ≡ 5 * c + 8 [ZMOD 2 * 8] := hu
  obtain ⟨huG, haff⟩ := aff_insert_of_split (by norm_num) hG16 hu16 ha
  have hD8 : ∀ x ∈ insert u G, x % 8 = (5 * c) % 8 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · omega
    · have := hG x h; omega
  have hcr := cross_form (r := 5 * c) (by omega) hD8 (by omega)
    (by rw [card_insert_of_notMem huG, hGc]) haff hdep
  have hGm : ∀ x ∈ G, x ≡ 5 * c [ZMOD 16] := fun x hx => hG x hx
  rcases hcr with h | h
  · rcases (form_insert huG).mp h with h1 | h1 | h1
    · have := form_mod hGm h1
      simp only [Int.ModEq] at this; omega
    · right; simpa using h1
    · have := form_card_le h1
      rw [hGc] at this; norm_num at this
  · rcases (form_insert huG).mp h with h1 | h1 | h1
    · left; exact h1
    · have := form_mod hGm h1
      simp only [Int.ModEq] at this; omega
    · have := form_mod hGm h1
      simp only [Int.ModEq] at this; omega
def Free (k : ℕ) (X : Finset ℤ) : Prop := ∀ F ⊆ X, F.card = k → ¬ Aff F
lemma form_neg {G : Finset ℤ} {σ v : ℤ} (h : Form G σ v) : Form G (-σ) (-v) := by
  obtain ⟨T, hT, S, hS, hd, hc, hv⟩ := h
  exact ⟨S, hS, T, hT, hd.symm, by linarith, by linarith⟩
lemma card_le_13_of_free6 {X : Finset ℤ} (h : Free 6 X) : X.card ≤ 13 := by
  by_contra hc
  obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_six (by omega : 14 ≤ X.card)
  exact h D hD hDc hDa
lemma card_le_26_of_free7 {X : Finset ℤ} (h : Free 7 X) : X.card ≤ 26 := by
  by_contra hc
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, -, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split (by omega : 2 ≤ X.card)
  have hcard : X₀.card + X₁.card = X.card := by rw [← card_union_of_disjoint hdisj, hunion]
  have := card_le_13_of_free6 (child_free (k := 6) hq hX₀ hX₁ h0 h1 hX₁ne h)
  omega
lemma free7_of_class {W C : Finset ℤ} {r : ℤ} (hr : r % 2 = 1) (hC : C ⊆ W)
    (hCr : ∀ x ∈ C, x % 8 = r % 8)
    (hfree : ∀ D ⊆ W, D.card = 7 → ¬ AddDissociated (D : Set ℤ)) : Free 7 C := by
  intro F hF hFc hFa
  exact hfree F (hF.trans hC) hFc (diss_of_aff hr (fun x hx => hCr x (hF hx)) (by omega) hFa)
lemma free6_of_sibling {W C : Finset ℤ} {x u : ℤ} (hx : x % 2 = 1) (hC : C ⊆ W)
    (hCx : ∀ y ∈ C, y % 16 = x % 16) (hu : u ∈ W) (hux : u % 16 = (x + 8) % 16)
    (hfree : ∀ D ⊆ W, D.card = 7 → ¬ AddDissociated (D : Set ℤ)) : Free 6 C := by
  intro F hF hFc hFa
  have h16 : ∀ y ∈ F, y ≡ x [ZMOD 2 * 8] := fun y hy => hCx y (hF hy)
  have hu16 : u ≡ x + 8 [ZMOD 2 * 8] := hux
  obtain ⟨huF, haff⟩ := aff_insert_of_split (by norm_num) h16 hu16 hFa
  have h8 : ∀ y ∈ insert u F, y % 8 = x % 8 := by
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · omega
    · have := hCx y (hF h); omega
  have hcard : (insert u F).card = 7 := by rw [card_insert_of_notMem huF, hFc]
  exact hfree (insert u F) (insert_subset hu (hF.trans hC)) hcard
    (diss_of_aff hx h8 (by omega) haff)
lemma beta_rel {G : Finset ℤ} {p u x : ℤ} (hx : x % 2 = 1) (hp : p % 16 = (5 * x) % 16)
    (hG : ∀ y ∈ G, y % 16 = x % 16) (hu : u % 16 = (x + 8) % 16)
    (hGc : G.card = 5) (ha : Aff G)
    (hdep : ¬ AddDissociated ((insert p (insert u G) : Finset ℤ) : Set ℤ)) :
    Form G 5 p ∨ Form G 4 (u - p) ∨ Form G (-2) (p + u) := by
  have hG16 : ∀ y ∈ G, y ≡ x [ZMOD 2 * 8] := fun y hy => hG y hy
  have hu16 : u ≡ x + 8 [ZMOD 2 * 8] := hu
  obtain ⟨huG, haff⟩ := aff_insert_of_split (by norm_num) hG16 hu16 ha
  have hD8 : ∀ y ∈ insert u G, y % 8 = x % 8 := by
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · omega
    · have := hG y h; omega
  have hcr := cross_form (r := x) hx hD8 (by omega)
    (by rw [card_insert_of_notMem huG, hGc]) haff hdep
  have hGm : ∀ y ∈ G, y ≡ x [ZMOD 16] := fun y hy => hG y hy
  rcases hcr with h | h
  · rcases (form_insert huG).mp h with h1 | h1 | h1
    · exact Or.inl h1
    · have := form_mod hGm h1
      simp only [Int.ModEq] at this; omega
    · have := form_card_le h1
      rw [hGc] at this; norm_num at this
  · rcases (form_insert huG).mp h with h1 | h1 | h1
    · have := form_mod hGm h1
      simp only [Int.ModEq] at this; omega
    · have h2 := form_neg h1
      refine Or.inr (Or.inl ?_)
      convert h2 using 1 <;> ring
    · exact Or.inr (Or.inr (by convert h1 using 1; norm_num))
lemma class_rel {D : Finset ℤ} {p x : ℤ} (hx : x % 2 = 1) (hD : ∀ y ∈ D, y % 16 = x % 16)
    (hDc : D.card = 6) (ha : Aff D)
    (hdep : ¬ AddDissociated ((insert p D : Finset ℤ) : Set ℤ)) :
    (p % 16 = (5 * x) % 16 → Form D 5 p) ∧ (p % 16 = (13 * x) % 16 → Form D (-3) p) := by
  have hD8 : ∀ y ∈ D, y % 8 = x % 8 := fun y hy => by have := hD y hy; omega
  have hDm : ∀ y ∈ D, y ≡ x [ZMOD 16] := fun y hy => hD y hy
  constructor
  · intro hp
    rcases cross_form hx hD8 (by omega) hDc ha hdep with h | h
    · exact h
    · have := form_mod hDm h; simp only [Int.ModEq] at this; omega
  · intro hp
    rcases cross_form hx hD8 (by omega) hDc ha hdep with h | h
    · have := form_mod hDm h; simp only [Int.ModEq] at this; omega
    · exact h
lemma form5_six {D : Finset ℤ} {p : ℤ} (hc : D.card = 6) (h : Form D 5 p) :
    ∃ d ∈ D, p = D.sum id - d := by
  obtain ⟨T, hT, S, hS, hd, hcard, hv⟩ := h
  have hle : T.card + S.card ≤ 6 := by
    rw [← hc, ← card_union_of_disjoint hd]; exact card_le_card (union_subset hT hS)
  have hS0 : S.card = 0 := by omega
  have hT5 : T.card = 5 := by omega
  rw [card_eq_zero.mp hS0, sum_empty, sub_zero] at hv
  have hdiff : (D \ T).card = 1 := by rw [card_sdiff_of_subset hT, hc, hT5]
  obtain ⟨d, hd'⟩ := card_eq_one.mp hdiff
  refine ⟨d, (mem_sdiff.mp (hd' ▸ mem_singleton_self d)).1, ?_⟩
  have := sum_sdiff hT (f := id)
  rw [hd', sum_singleton] at this
  simp only [id_eq] at this hv ⊢; linarith
lemma form4_five {G : Finset ℤ} {v : ℤ} (hc : G.card = 5) (h : Form G 4 v) :
    ∃ g ∈ G, v = G.sum id - g := by
  obtain ⟨T, hT, S, hS, hd, hcard, hv⟩ := h
  have hle : T.card + S.card ≤ 5 := by
    rw [← hc, ← card_union_of_disjoint hd]; exact card_le_card (union_subset hT hS)
  have hS0 : S.card = 0 := by omega
  have hT4 : T.card = 4 := by omega
  rw [card_eq_zero.mp hS0, sum_empty, sub_zero] at hv
  have hdiff : (G \ T).card = 1 := by rw [card_sdiff_of_subset hT, hc, hT4]
  obtain ⟨g, hg⟩ := card_eq_one.mp hdiff
  refine ⟨g, (mem_sdiff.mp (hg ▸ mem_singleton_self g)).1, ?_⟩
  have := sum_sdiff hT (f := id)
  rw [hg, sum_singleton] at this
  simp only [id_eq] at this hv ⊢; linarith
lemma card_le_six_of_t5 {D P : Finset ℤ} (hc : D.card = 6) (hP : ∀ p ∈ P, Form D 5 p) :
    P.card ≤ 6 := by
  have hsub : P ⊆ D.image (fun d => D.sum id - d) := by
    intro p hp
    obtain ⟨d, hd, rfl⟩ := form5_six hc (hP p hp)
    exact mem_image_of_mem _ hd
  calc P.card ≤ (D.image (fun d => D.sum id - d)).card := card_le_card hsub
    _ ≤ D.card := card_image_le
    _ = 6 := hc
def TauC (X : Finset ℤ) (p : ℤ) : Prop := ∀ G ⊆ X, G.card = 5 → Aff G → Form G (-3) p
def OmC (X : Finset ℤ) (u p : ℤ) : Prop :=
  ∀ G ⊆ X, G.card = 5 → Aff G → Form G (-3) p ∨ Form G 4 (p - u)
def BetaC (X : Finset ℤ) (u p : ℤ) : Prop :=
  ∀ G ⊆ X, G.card = 5 → Aff G → Form G 5 p ∨ Form G 4 (u - p) ∨ Form G (-2) (p + u)
lemma tau_of_om {X C : Finset ℤ} {p : ℤ} (hC : 6 ≤ C.card) (h : ∀ u ∈ C, OmC X u p) :
    TauC X p := by
  intro G hG hGc hGa
  by_contra hn
  have hsub : C.image (fun u => p - u) ⊆ G.image (fun g => G.sum id - g) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    obtain ⟨g, hg, he⟩ := form4_five hGc ((h u hu G hG hGc hGa).resolve_left hn)
    exact mem_image.mpr ⟨g, hg, he.symm⟩
  have h1 : (C.image (fun u => p - u)).card = C.card :=
    card_image_of_injective _ (fun a b hab => by simpa using hab)
  have h2 := card_le_card hsub
  have h3 : (G.image (fun g => G.sum id - g)).card ≤ 5 := card_image_le.trans hGc.le
  omega
lemma Free.mono {k : ℕ} {Y Z : Finset ℤ} (h : Free k Y) (hZ : Z ⊆ Y) : Free k Z :=
  fun F hF hc ha => h F (hF.trans hZ) hc ha
lemma free_image_iff {k : ℕ} {Z : Finset ℤ} {r q : ℤ} (hq : q ≠ 0) :
    Free k (Z.image (aff r q)) ↔ Free k Z := by
  constructor
  · intro h F hF hc ha
    exact h (F.image (aff r q)) (image_subset_image hF) (by rw [card_image_aff hq, hc])
      ((aff_image_aff_iff hq).mpr ha)
  · intro h F hF hc ha
    classical
    obtain ⟨F', hF', rfl⟩ : ∃ F' ⊆ Z, F = F'.image (aff r q) := by
      refine ⟨Z.filter (fun x => aff r q x ∈ F), filter_subset _ _, ?_⟩
      ext y
      simp only [mem_image, mem_filter]
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (hF hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩
        exact hx
    exact h F' hF' (by rwa [card_image_aff hq] at hc) ((aff_image_aff_iff hq).mp ha)
lemma card_le_seven_of_free5 {X : Finset ℤ} (h : Free 5 X) : X.card ≤ 7 := by
  by_contra hc
  obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_five (by omega : 8 ≤ X.card)
  exact h D hD hDc hDa
lemma card_le_four_of_free4 {X : Finset ℤ} (h : Free 4 X) : X.card ≤ 4 := by
  by_contra hc
  obtain ⟨D, hD, hDc, hDa⟩ := exists_aff_four (by omega : 5 ≤ X.card)
  exact h D hD hDc hDa
lemma normal_form {Y : Finset ℤ} (hY : 2 ≤ Y.card) :
    ∃ (A B : Finset ℤ) (r q : ℤ), 0 < q ∧ (∀ z ∈ A, z % 2 = 0) ∧ (∀ z ∈ B, z % 2 = 1) ∧
      A.Nonempty ∧ B.Nonempty ∧ B.card ≤ A.card ∧ A.card + B.card = Y.card ∧
      Y = (A ∪ B).image (aff r q) ∧ (∀ k, Free (k + 1) Y → Free k A ∧ Free k B) := by
  obtain ⟨X₀, X₁, q, r, hq, hX₀, hX₁, hdisj, hunion, hX₀ne, hX₁ne, hle, h0, h1⟩ :=
    two_adic_split hY
  have hcard : X₀.card + X₁.card = Y.card := by rw [← card_union_of_disjoint hdisj, hunion]
  obtain ⟨A, B, eA, oB, hA, hB⟩ := normalize_split hq h0 h1
  have hq' : q ≠ 0 := hq.ne'
  refine ⟨A, B, r, q, hq, eA, oB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hX₀ne
    rw [hA] at hx
    obtain ⟨z, hz, -⟩ := mem_image.mp hx
    exact ⟨z, hz⟩
  · obtain ⟨x, hx⟩ := hX₁ne
    rw [hB] at hx
    obtain ⟨z, hz, -⟩ := mem_image.mp hx
    exact ⟨z, hz⟩
  · rw [hA, hB, card_image_aff hq', card_image_aff hq'] at hle; exact hle
  · rw [hA, hB, card_image_aff hq', card_image_aff hq'] at hcard; exact hcard
  · rw [image_union, ← hA, ← hB, hunion]
  · intro k hk
    have f0 := child_free hq hX₀ hX₁ h0 h1 hX₁ne hk
    have f1 := child_free' hq hX₀ hX₁ h0 h1 hX₀ne hk
    rw [hA] at f0
    rw [hB] at f1
    exact ⟨(free_image_iff hq').mp f0, (free_image_iff hq').mp f1⟩
lemma form_top {G : Finset ℤ} {v : ℤ} (h : Form G (G.card : ℤ) v) : v = G.sum id := by
  obtain ⟨T, hT, S, hS, hd, hcard, hv⟩ := h
  have hle : T.card + S.card ≤ G.card := by
    rw [← card_union_of_disjoint hd]; exact card_le_card (union_subset hT hS)
  have hT' : T.card ≤ G.card := card_le_card hT
  have hS0 : S.card = 0 := by omega
  have hTG : T = G := eq_of_subset_of_card_le hT (by omega)
  rw [card_eq_zero.mp hS0, sum_empty, sub_zero, hTG] at hv
  exact hv
lemma form_top1 {G : Finset ℤ} {v : ℤ} (h : Form G ((G.card : ℤ) - 1) v) :
    ∃ g ∈ G, v = G.sum id - g := by
  obtain ⟨T, hT, S, hS, hd, hcard, hv⟩ := h
  have hle : T.card + S.card ≤ G.card := by
    rw [← card_union_of_disjoint hd]; exact card_le_card (union_subset hT hS)
  have hS0 : S.card = 0 := by omega
  have hT1 : T.card + 1 = G.card := by omega
  rw [card_eq_zero.mp hS0, sum_empty, sub_zero] at hv
  have hdiff : (G \ T).card = 1 := by rw [card_sdiff_of_subset hT]; omega
  obtain ⟨g, hg⟩ := card_eq_one.mp hdiff
  refine ⟨g, (mem_sdiff.mp (hg ▸ mem_singleton_self g)).1, ?_⟩
  have := sum_sdiff hT (f := id)
  rw [hg, sum_singleton] at this
  simp only [id_eq] at this hv ⊢; linarith
lemma form_parity {G : Finset ℤ} {c σ v : ℤ} (hG : ∀ x ∈ G, x % 2 = c % 2) (h : Form G σ v) :
    v % 2 = (σ * c) % 2 :=
  form_mod (n := 2) (fun x hx => hG x hx) h
lemma aff_insert_parity {G : Finset ℤ} {a c : ℤ} (hG : ∀ x ∈ G, x % 2 = c % 2)
    (ha : a % 2 ≠ c % 2) (hGa : Aff G) : a ∉ G ∧ Aff (insert a G) := by
  refine aff_insert_of_split (q := 1) (r := c) (by norm_num) (fun x hx => ?_) ?_ hGa
  · have := hG x hx; simp only [Int.ModEq]; omega
  · simp only [Int.ModEq]; omega
lemma card_le_five_of_form4 {G C : Finset ℤ} (hGc : G.card = 5) {f : ℤ → ℤ}
    (hf : Function.Injective f) (h : ∀ u ∈ C, Form G 4 (f u)) : C.card ≤ 5 := by
  have hsub : C.image f ⊆ G.image (fun g => G.sum id - g) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    obtain ⟨g, hg, he⟩ := form4_five hGc (h u hu)
    exact mem_image.mpr ⟨g, hg, he.symm⟩
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ hf] at h1
  exact h1.trans (card_image_le.trans hGc.le)
lemma noT4 {Y : Finset ℤ} (hY : Free 6 Y) (h11 : 11 ≤ Y.card) {t : ℤ}
    (ht : ∀ G ⊆ Y, G.card = 5 → Aff G → Form G 4 t) : False := by
  obtain ⟨A, B, r, q, hq, eA, oB, hAne, hBne, hle, hcard, hYAB, hfree⟩ := normal_form
    (by omega : 2 ≤ Y.card)
  obtain ⟨fA, fB⟩ := hfree 5 hY
  have cA := card_le_seven_of_free5 fA
  have cB := card_le_seven_of_free5 fB
  obtain ⟨H0, hH0, hH0c, hH0a⟩ := exists_aff_four (by omega : 5 ≤ A.card)
  obtain ⟨b0, hb0⟩ := hBne
  have hpar : ∀ x ∈ H0, x % 2 = 0 % 2 := fun x hx => by have := eA x (hH0 hx); omega
  obtain ⟨hb0H, hG0a⟩ := aff_insert_parity (a := b0) hpar (by have := oB b0 hb0; omega) hH0a
  obtain ⟨t', -, ht'⟩ := transfer_forms hq.ne' hYAB ht
    (H0 := insert b0 H0) (insert_subset (mem_union_right _ hb0) (hH0.trans subset_union_left))
    (by rw [card_insert_of_notMem hb0H, hH0c]) hG0a
  have tree : ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B, Form H 4 t' ∨ Form H 3 (t' - b) := by
    intro H hH hHc hHa b hb
    have hp : ∀ x ∈ H, x % 2 = 0 % 2 := fun x hx => by have := eA x (hH hx); omega
    obtain ⟨hbH, hGa⟩ := aff_insert_parity (a := b) hp (by have := oB b hb; omega) hHa
    have hf := ht' (insert b H) (insert_subset (mem_union_right _ hb) (hH.trans subset_union_left))
      (by rw [card_insert_of_notMem hbH, hHc]) hGa
    rcases (form_insert hbH).mp hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
    · have := form_card_le h; rw [hHc] at this; norm_num at this
  rcases Int.emod_two_eq_zero_or_one t' with he | ho
  ·
    obtain ⟨D, hD, E, hE, hDc, hEc, hDa, hEa, hne⟩ := exists_two_aff_four (by omega : 5 ≤ A.card)
    have key : ∀ H ⊆ A, H.card = 4 → Aff H → t' = H.sum id := by
      intro H hH hHc hHa
      have hp : ∀ x ∈ H, x % 2 = 0 % 2 := fun x hx => by have := eA x (hH hx); omega
      rcases tree H hH hHc hHa b0 hb0 with h | h
      · exact form_top (by rw [hHc]; exact h)
      · have := form_parity hp h; have := oB b0 hb0; omega
    exact hne ((key D hD hDc hDa).symm.trans (key E hE hEc hEa))
  ·
    refine K1 fA (by omega) (v := t' - b0) (fun H hH hHc hHa => ?_)
    have hp : ∀ x ∈ H, x % 2 = 0 % 2 := fun x hx => by have := eA x (hH hx); omega
    rcases tree H hH hHc hHa b0 hb0 with h | h
    · have := form_parity hp h; omega
    · exact h
theorem L55 {X : Finset ℤ} (hX : Free 7 X) (h16 : 16 ≤ X.card) (q : ℤ) :
    ¬ ∀ D ⊆ X, D.card = 6 → Aff D → Form D 5 q := by
  intro hq
  obtain ⟨A, B, r, s, hs, eA, oB, hAne, hBne, hle, hcard, hXAB, hfree⟩ := normal_form
    (by omega : 2 ≤ X.card)
  obtain ⟨fA, fB⟩ := hfree 6 hX
  have cA := card_le_13_of_free6 fA
  have cB := card_le_13_of_free6 fB
  obtain ⟨G0, hG0, hG0c, hG0a⟩ := exists_aff_five (by omega : 8 ≤ A.card)
  obtain ⟨b0, hb0⟩ := hBne
  have hparA : ∀ G ⊆ A, ∀ x ∈ G, x % 2 = 0 % 2 := fun G hG x hx => by
    have := eA x (hG hx); omega
  have hparB : ∀ G ⊆ B, ∀ x ∈ G, x % 2 = 1 % 2 := fun G hG x hx => by
    have := oB x (hG hx); omega
  obtain ⟨hb0G, hD0a⟩ := aff_insert_parity (a := b0) (hparA G0 hG0)
    (by have := oB b0 hb0; omega) hG0a
  obtain ⟨w, -, hw⟩ := transfer_forms hs.ne' hXAB hq
    (H0 := insert b0 G0) (insert_subset (mem_union_right _ hb0) (hG0.trans subset_union_left))
    (by rw [card_insert_of_notMem hb0G, hG0c]) hD0a
  have treeA : ∀ G ⊆ A, G.card = 5 → Aff G → ∀ b ∈ B, Form G 5 w ∨ Form G 4 (w - b) := by
    intro G hG hGc hGa b hb
    obtain ⟨hbG, hDa⟩ := aff_insert_parity (a := b) (hparA G hG) (by have := oB b hb; omega) hGa
    have hf := hw (insert b G) (insert_subset (mem_union_right _ hb) (hG.trans subset_union_left))
      (by rw [card_insert_of_notMem hbG, hGc]) hDa
    rcases (form_insert hbG).mp hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
    · have := form_card_le h; rw [hGc] at this; norm_num at this
  have treeB : ∀ G ⊆ B, G.card = 5 → Aff G → ∀ a ∈ A, Form G 5 w ∨ Form G 4 (w - a) := by
    intro G hG hGc hGa a ha
    obtain ⟨haG, hDa⟩ := aff_insert_parity (a := a) (hparB G hG) (by have := eA a ha; omega) hGa
    have hf := hw (insert a G) (insert_subset (mem_union_left _ ha) (hG.trans subset_union_right))
      (by rw [card_insert_of_notMem haG, hGc]) hDa
    rcases (form_insert haG).mp hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
    · have := form_card_le h; rw [hGc] at this; norm_num at this
  rcases Int.emod_two_eq_zero_or_one w with he | ho
  ·
    have sumA : ∀ G ⊆ A, G.card = 5 → Aff G → w = G.sum id := by
      intro G hG hGc hGa
      rcases treeA G hG hGc hGa b0 hb0 with h | h
      · exact form_top (by rw [hGc]; exact h)
      · have := form_parity (hparA G hG) h; have := oB b0 hb0; omega
    by_cases hB5 : ∃ G ⊆ B, G.card = 5 ∧ Aff G
    · obtain ⟨G, hG, hGc, hGa⟩ := hB5
      have hA5 : A.card ≤ 5 := card_le_five_of_form4 hGc (f := fun a => w - a)
        (fun x y h => by simpa using h) (fun a ha => by
          rcases treeB G hG hGc hGa a ha with h | h
          · have := form_parity (hparB G hG) h; omega
          · exact h)
      omega
    · have fB5 : Free 5 B := fun F hF hFc hFa => hB5 ⟨F, hF, hFc, hFa⟩
      have := card_le_seven_of_free5 fB5
      obtain ⟨D, hD, E, hE, hDc, hEc, hDa, hEa, hne⟩ := exists_two_aff_five (by omega : 9 ≤ A.card)
      exact hne ((sumA D hD hDc hDa).symm.trans (sumA E hE hEc hEa))
  ·
    have t4A : ∀ G ⊆ A, G.card = 5 → Aff G → ∀ b ∈ B, Form G 4 (w - b) := by
      intro G hG hGc hGa b hb
      rcases treeA G hG hGc hGa b hb with h | h
      · have := form_parity (hparA G hG) h; omega
      · exact h
    have hB5 : B.card ≤ 5 := card_le_five_of_form4 hG0c (f := fun b => w - b)
      (fun x y h => by simpa using h) (fun b hb => t4A G0 hG0 hG0c hG0a b hb)
    exact noT4 fA (by omega) (t := w - b0) (fun G hG hGc hGa => t4A G hG hGc hGa b0 hb0)
lemma card_le_seven' (a b c d e f g : ℤ) : ({a, b, c, d, e, f, g} : Finset ℤ).card ≤ 7 := by
  have : ({a, b, c, d, e, f, g} : Finset ℤ) = [a, b, c, d, e, f, g].toFinset := by simp
  rw [this]; exact List.toFinset_card_le _
lemma card_le_three' (a b c : ℤ) : ({a, b, c} : Finset ℤ).card ≤ 3 := by
  have : ({a, b, c} : Finset ℤ) = [a, b, c].toFinset := by simp
  rw [this]; exact List.toFinset_card_le _
lemma sum_four {a b c d : ℤ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset ℤ).sum id = a + b + c + d := by
  rw [sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]), sum_pair hcd]
  simp only [id_eq]; ring
lemma form4_m2 {a b c d v : ℤ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (h : Form {a, b, c, d} (-2) v) :
    v = -(a + b) ∨ v = -(a + c) ∨ v = -(a + d) ∨ v = -(b + c) ∨ v = -(b + d) ∨ v = -(c + d) ∨
    v = a - b - c - d ∨ v = b - a - c - d ∨ v = c - a - b - d ∨ v = d - a - b - c := by
  simp [form_insert (show a ∉ ({b, c, d} : Finset ℤ) by simp [hab, hac, had]),
    form_insert (show b ∉ ({c, d} : Finset ℤ) by simp [hbc, hbd]),
    form_insert (show c ∉ ({d} : Finset ℤ) by simp [hcd]), form_singleton, ← eq_sub_iff_add_eq,
    sub_eq_iff_eq_add] at h
  rcases h with (h | h | h) | h | (h | h) | h | h | h | h <;> subst h <;> omega
lemma trans_bound {T D S : Finset ℤ} (hD : D.Nonempty) (h : ∀ t ∈ T, ∀ d ∈ D, t + d ∈ S) :
    T.card + D.card ≤ S.card + 1 ∨ T.card = 0 := by
  rcases T.eq_empty_or_nonempty with hT | hT
  · right; rw [hT]; rfl
  left
  have hdm : D.min' hD ∈ D := min'_mem D hD
  have htM : T.max' hT ∈ T := max'_mem T hT
  have hU1 : T.image (· + D.min' hD) ⊆ S := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact h t ht _ hdm
  have hU2 : D.image (T.max' hT + ·) ⊆ S := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    exact h _ htM d hd
  have hI : T.image (· + D.min' hD) ∩ D.image (T.max' hT + ·) ⊆ {T.max' hT + D.min' hD} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx1
    obtain ⟨d, hd, he⟩ := mem_image.mp hx2
    have h1 : t ≤ T.max' hT := le_max' T t ht
    have h2 : D.min' hD ≤ d := min'_le D d hd
    rw [mem_singleton]
    linarith
  have c1 : (T.image (· + D.min' hD)).card = T.card :=
    card_image_of_injective _ (add_left_injective _)
  have c2 : (D.image (T.max' hT + ·)).card = D.card :=
    card_image_of_injective _ (add_right_injective _)
  have h3 := card_union_add_card_inter (T.image (· + D.min' hD)) (D.image (T.max' hT + ·))
  have h4 := card_le_card (union_subset hU1 hU2)
  have h5 := card_le_card hI
  rw [card_singleton] at h5
  omega
lemma trans_parity {T D Se So : Finset ℤ}
    (he : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ Se)
    (ho : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 1 → t + d ∈ So) (hSo : So.card ≤ 7) :
    (Se.card ≤ 3 → 4 ≤ D.card → T.card ≤ 4) ∧ (Se.card ≤ 3 → 3 ≤ D.card → T.card ≤ 6) ∧
    (Se.card ≤ 1 → 2 ≤ D.card → T.card ≤ 6) := by
  have hT : (T.filter (fun t => t % 2 = 0)).card + (T.filter (fun t => ¬ t % 2 = 0)).card =
      T.card := card_filter_add_card_filter_not _
  have hD : (D.filter (fun t => t % 2 = 0)).card + (D.filter (fun t => ¬ t % 2 = 0)).card =
      D.card := card_filter_add_card_filter_not _
  have k1 : (D.filter (fun t => t % 2 = 0)).Nonempty →
      (T.filter (fun t => t % 2 = 0)).card + (D.filter (fun t => t % 2 = 0)).card ≤ Se.card + 1 ∨
      (T.filter (fun t => t % 2 = 0)).card = 0 := fun hne =>
    trans_bound hne (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact he t ht1 d hd1 (by omega))
  have k2 : (D.filter (fun t => ¬ t % 2 = 0)).Nonempty →
      (T.filter (fun t => t % 2 = 0)).card + (D.filter (fun t => ¬ t % 2 = 0)).card ≤
        So.card + 1 ∨ (T.filter (fun t => t % 2 = 0)).card = 0 := fun hne =>
    trans_bound hne (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact ho t ht1 d hd1 (by omega))
  have k3 : (D.filter (fun t => t % 2 = 0)).Nonempty →
      (T.filter (fun t => ¬ t % 2 = 0)).card + (D.filter (fun t => t % 2 = 0)).card ≤
        So.card + 1 ∨ (T.filter (fun t => ¬ t % 2 = 0)).card = 0 := fun hne =>
    trans_bound hne (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact ho t ht1 d hd1 (by omega))
  have k4 : (D.filter (fun t => ¬ t % 2 = 0)).Nonempty →
      (T.filter (fun t => ¬ t % 2 = 0)).card + (D.filter (fun t => ¬ t % 2 = 0)).card ≤
        Se.card + 1 ∨ (T.filter (fun t => ¬ t % 2 = 0)).card = 0 := fun hne =>
    trans_bound hne (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact he t ht1 d hd1 (by omega))
  generalize (T.filter (fun t => t % 2 = 0)).card = te at hT k1 k2
  generalize (T.filter (fun t => ¬ t % 2 = 0)).card = tod at hT k3 k4
  rcases (D.filter (fun t => t % 2 = 0)).eq_empty_or_nonempty with z1 | p1 <;>
    rcases (D.filter (fun t => ¬ t % 2 = 0)).eq_empty_or_nonempty with z2 | p2
  · simp only [z1, z2, card_empty] at hD
    refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  · have a2 := k2 p2
    have a4 := k4 p2
    simp only [z1, card_empty] at hD
    refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  · have a1 := k1 p1
    have a3 := k3 p1
    simp only [z2, card_empty] at hD
    refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  · have a1 := k1 p1
    have a2 := k2 p2
    have a3 := k3 p1
    have a4 := k4 p2
    have q1 := card_pos.mpr p1
    have q2 := card_pos.mpr p2
    refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
lemma esPoint {E : Finset ℤ} {r2 q2 w b : ℤ} (hq2 : 0 < q2) (hq2e : q2 % 2 = 0)
    (hr2 : r2 % 2 = 0) (hb : b % 2 = 1)
    {H1 H2 : Finset ℤ} (hH1 : H1 ⊆ E) (hH2 : H2 ⊆ E) (hH1c : H1.card = 4) (hH2c : H2.card = 4)
    (hH1a : Aff H1) (hH2a : Aff H2) (hne : H1.sum id ≠ H2.sum id)
    (hcond : ∀ H ⊆ E, H.card = 4 → Aff H →
      w - b = -(4 * r2 + q2 * H.sum id) ∨ ∃ z', w + b = -2 * r2 + q2 * z' ∧ Form H (-2) z') :
    q2 ∣ (w + b + 2 * r2) ∧ ∃ s, ((w + b + 2 * r2) / q2 + s) % 2 = 1 ∧
      ∀ H ⊆ E, H.card = 4 → Aff H → Form H (-2) ((w + b + 2 * r2) / q2) ∨ H.sum id = s := by
  have hq0 : q2 ≠ 0 := hq2.ne'
  by_cases hP : q2 ∣ (w + b + 2 * r2)
  · refine ⟨hP, ?_⟩
    obtain ⟨z, hz⟩ := hP
    have hzq : (w + b + 2 * r2) / q2 = z := by rw [hz]; exact Int.mul_ediv_cancel_left z hq0
    rw [hzq]
    have R2 : ∀ H ⊆ E, H.card = 4 → Aff H →
        (∃ z', w + b = -2 * r2 + q2 * z' ∧ Form H (-2) z') → Form H (-2) z := by
      rintro H - - - ⟨z', hz', hf⟩
      have : z' = z := mul_left_cancel₀ hq0 (by linarith)
      rwa [this] at hf
    by_cases hQ : q2 ∣ (w - b + 4 * r2)
    · obtain ⟨y, hy⟩ := hQ
      refine ⟨-y, ?_, fun H hH hHc hHa => ?_⟩
      · have h1 : q2 * (z - y) = 2 * b - 2 * r2 := by linarith
        by_contra hpar
        obtain ⟨k, hk⟩ : ∃ k, z - y = 2 * k := ⟨(z - y) / 2, by omega⟩
        obtain ⟨m, hm⟩ : ∃ m, q2 = 2 * m := ⟨q2 / 2, by omega⟩
        rw [hk, hm] at h1
        have h2 : b - r2 = 2 * (m * k) := by linarith
        have h3 : (b - r2) % 2 = 0 := by rw [h2]; exact Int.mul_emod_right 2 (m * k)
        omega
      · rcases hcond H hH hHc hHa with h | h
        · right
          apply mul_left_cancel₀ hq0
          linarith
        · left; exact R2 H hH hHc hHa h
    · refine ⟨z + 1, by omega, fun H hH hHc hHa => ?_⟩
      rcases hcond H hH hHc hHa with h | h
      · exact absurd ⟨-(H.sum id), by linarith⟩ hQ
      · left; exact R2 H hH hHc hHa h
  · exfalso
    have R1 : ∀ H ⊆ E, H.card = 4 → Aff H → w - b = -(4 * r2 + q2 * H.sum id) := by
      intro H hH hHc hHa
      rcases hcond H hH hHc hHa with h | ⟨z', hz', -⟩
      · exact h
      · exact absurd ⟨z', by linarith⟩ hP
    have e1 := R1 H1 hH1 hH1c hH1a
    have e2 := R1 H2 hH2 hH2c hH2a
    exact hne (mul_left_cancel₀ hq0 (by linarith))
lemma zm_two_ne {x y : ℤ} (h : x ≠ y) : 2 * x ≠ 2 * y := fun e ↦ h (by omega)
lemma zm_two_lt {x y : ℤ} (h : x < y) : 2 * x < 2 * y := by omega
lemma zm_even_odd (x y : ℤ) : 2 * x ≠ 2 * y + 1 := by omega
lemma zm_ne_last {p q r u v : ℤ} (h : u ≠ v) : p + q + r + (2 * u + 1) ≠ p + q + r + (2 * v + 1) :=
  fun e ↦ h (by omega)
lemma zm_tri {C D : Finset ℤ} {u v t y : ℤ} (hu : 2 * u ∈ C) (hv : 2 * v ∈ C) (ht : 2 * t ∈ C)
    (hy : 2 * y + 1 ∈ D) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    ({2 * u, 2 * v, 2 * t, 2 * y + 1} : Finset ℤ) ⊆ C ∪ D ∧
      ({2 * u, 2 * v, 2 * t, 2 * y + 1} : Finset ℤ).card = 4 ∧
      Aff ({2 * u, 2 * v, 2 * t, 2 * y + 1} : Finset ℤ) :=
  ⟨insert_subset (mem_union_left _ hu) (insert_subset (mem_union_left _ hv)
      (insert_subset (mem_union_left _ ht) (singleton_subset_iff.2 (mem_union_right _ hy)))),
    card_four_of (zm_two_ne huv) (zm_two_ne hut) (zm_even_odd u y) (zm_two_ne hvt)
      (zm_even_odd v y) (zm_even_odd t y),
    aff_eeeo huv hut hvt⟩
lemma zm_sum {u v t y : ℤ} (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    ({2 * u, 2 * v, 2 * t, 2 * y + 1} : Finset ℤ).sum id = 2 * u + 2 * v + 2 * t + (2 * y + 1) :=
  sum_four (zm_two_ne huv) (zm_two_ne hut) (zm_even_odd u y) (zm_two_ne hvt) (zm_even_odd v y)
    (zm_even_odd t y)
lemma zm_val {u v t y z s : ℤ} (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (hzs : (z + s) % 2 = 1)
    (h : Form {2 * u, 2 * v, 2 * t, 2 * y + 1} (-2) z ∨
      ({2 * u, 2 * v, 2 * t, 2 * y + 1} : Finset ℤ).sum id = s) :
    (z % 2 = 0 → (z = -(2 * u + 2 * v) ∨ z = -(2 * u + 2 * t) ∨ z = -(2 * v + 2 * t)) ∨
        2 * u + 2 * v + 2 * t + (2 * y + 1) = s) ∧
    (z % 2 = 1 → z ∈ ({-(2 * u + (2 * y + 1)), -(2 * v + (2 * y + 1)), -(2 * t + (2 * y + 1)),
      2 * u - 2 * v - 2 * t - (2 * y + 1), 2 * v - 2 * u - 2 * t - (2 * y + 1),
      2 * t - 2 * u - 2 * v - (2 * y + 1), (2 * y + 1) - 2 * u - 2 * v - 2 * t} : Finset ℤ)) := by
  rcases h with h | h
  · have k := form4_m2 (zm_two_ne huv) (zm_two_ne hut) (zm_even_odd u y) (zm_two_ne hvt)
      (zm_even_odd v y) (zm_even_odd t y) h
    clear h hzs huv hut hvt
    simp only [mem_insert, mem_singleton]
    rcases k with k | k | k | k | k | k | k | k | k | k
    · exact ⟨fun _ ↦ Or.inl (Or.inl k), fun hz ↦ absurd hz (by omega)⟩
    · exact ⟨fun _ ↦ Or.inl (Or.inr (Or.inl k)), fun hz ↦ absurd hz (by omega)⟩
    · exact ⟨fun hz ↦ absurd hz (by omega), fun _ ↦ Or.inl k⟩
    · exact ⟨fun _ ↦ Or.inl (Or.inr (Or.inr k)), fun hz ↦ absurd hz (by omega)⟩
    · exact ⟨fun hz ↦ absurd hz (by omega), fun _ ↦ Or.inr (Or.inl k)⟩
    · exact ⟨fun hz ↦ absurd hz (by omega), fun _ ↦ Or.inr (Or.inr (Or.inl k))⟩
    · exact ⟨fun hz ↦ absurd hz (by omega), fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inl k)))⟩
    · exact ⟨fun hz ↦ absurd hz (by omega),
        fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k))))⟩
    · exact ⟨fun hz ↦ absurd hz (by omega),
        fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k)))))⟩
    · exact ⟨fun hz ↦ absurd hz (by omega),
        fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr k)))))⟩
  · rw [zm_sum huv hut hvt] at h
    clear huv hut hvt
    exact ⟨fun _ ↦ Or.inr h, fun hz ↦ absurd hz (by omega)⟩
lemma zm_four_even {a b c d y z s : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c)
    (T1 : (z = -(2 * b + 2 * c) ∨ z = -(2 * b + 2 * d) ∨ z = -(2 * c + 2 * d)) ∨
      2 * b + 2 * c + 2 * d + (2 * y + 1) = s)
    (T2 : (z = -(2 * a + 2 * c) ∨ z = -(2 * a + 2 * d) ∨ z = -(2 * c + 2 * d)) ∨
      2 * a + 2 * c + 2 * d + (2 * y + 1) = s)
    (T3 : (z = -(2 * a + 2 * b) ∨ z = -(2 * a + 2 * d) ∨ z = -(2 * b + 2 * d)) ∨
      2 * a + 2 * b + 2 * d + (2 * y + 1) = s)
    (T4 : (z = -(2 * a + 2 * b) ∨ z = -(2 * a + 2 * c) ∨ z = -(2 * b + 2 * c)) ∨
      2 * a + 2 * b + 2 * c + (2 * y + 1) = s) :
    z = -(2 * a + 2 * d) := by
  rcases T1 with (h1 | h1 | h1) | h1
  · linarith
  · rcases T2 with (h2 | h2 | h2) | h2
    · linarith
    · exact h2
    · linarith
    · rcases T4 with (h4 | h4 | h4) | h4 <;> linarith
  · rcases T3 with (h3 | h3 | h3) | h3
    · linarith
    · exact h3
    · linarith
    · rcases T4 with (h4 | h4 | h4) | h4 <;> linarith
  · rcases T2 with (h2 | h2 | h2) | h2
    · rcases T3 with (h3 | h3 | h3) | h3
      · linarith
      · exact h3
      · linarith
      · linarith
    · exact h2
    · rcases T3 with (h3 | h3 | h3) | h3
      · linarith
      · exact h3
      · linarith
      · linarith
    · linarith
lemma zmem {C D : Finset ℤ} (eC : ∀ z ∈ C, z % 2 = 0) (oD : ∀ z ∈ D, z % 2 = 1)
    (fC : Free 4 C) (hle : D.card ≤ C.card) (h5 : 5 ≤ C.card + D.card) (cC : C.card ≤ 4) :
    ∃ Se So : Finset ℤ, (4 ≤ C.card → Se.card ≤ 1) ∧ Se.card ≤ 3 ∧ So.card ≤ 7 ∧
      ∀ z s : ℤ, (z + s) % 2 = 1 →
        (∀ H ⊆ C ∪ D, H.card = 4 → Aff H → Form H (-2) z ∨ H.sum id = s) →
        (z % 2 = 0 → z ∈ Se) ∧ (z % 2 = 1 → z ∈ So) := by
  rcases (show C.card = 4 ∨ C.card = 3 by omega) with h4 | h3
  · obtain ⟨a, b, c, d, hab, hbc, hcd, hC⟩ := even_four eC h4
    have hac := hab.trans hbc
    have hbd := hbc.trans hcd
    have had := hab.trans hbd
    have hrel : a + d = b + c := by
      by_contra hne
      exact fC C (subset_refl _) h4 (hC ▸ (aff_four_iff (zm_two_lt hab) (zm_two_lt hbc)
        (zm_two_lt hcd)).mpr fun e ↦ hne (by linarith only [e]))
    obtain ⟨y0, hy0⟩ := card_pos.mp (show 0 < D.card by omega)
    obtain ⟨y, rfl⟩ : ∃ y, y0 = 2 * y + 1 := ⟨y0 / 2, by have := oD y0 hy0; omega⟩
    have ma : 2 * a ∈ C := by rw [hC]; exact mem_insert_self _ _
    have mb : 2 * b ∈ C := by rw [hC]; exact mem_insert_of_mem (mem_insert_self _ _)
    have mc : 2 * c ∈ C := by
      rw [hC]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    have md : 2 * d ∈ C := by
      rw [hC]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    refine ⟨{-(2 * a + 2 * d)}, {-(2 * a + (2 * y + 1)), -(2 * b + (2 * y + 1)),
      -(2 * c + (2 * y + 1)), 2 * a - 2 * b - 2 * c - (2 * y + 1), 2 * b - 2 * a - 2 * c - (2 * y + 1),
      2 * c - 2 * a - 2 * b - (2 * y + 1), (2 * y + 1) - 2 * a - 2 * b - 2 * c},
      fun _ ↦ (card_singleton _).le, (card_singleton _).trans_le (by norm_num),
      card_le_seven' _ _ _ _ _ _ _, ?_⟩
    intro z s hzs hH
    have P1 := zm_tri mb mc md hy0 hbc.ne hbd.ne hcd.ne
    have P2 := zm_tri ma mc md hy0 hac.ne had.ne hcd.ne
    have P3 := zm_tri ma mb md hy0 hab.ne had.ne hbd.ne
    have P4 := zm_tri ma mb mc hy0 hab.ne hac.ne hbc.ne
    have V1 := zm_val hbc.ne hbd.ne hcd.ne hzs (hH _ P1.1 P1.2.1 P1.2.2)
    have V2 := zm_val hac.ne had.ne hcd.ne hzs (hH _ P2.1 P2.2.1 P2.2.2)
    have V3 := zm_val hab.ne had.ne hbd.ne hzs (hH _ P3.1 P3.2.1 P3.2.2)
    have V4 := zm_val hab.ne hac.ne hbc.ne hzs (hH _ P4.1 P4.2.1 P4.2.2)
    exact ⟨fun hz ↦ mem_singleton.2
      (zm_four_even hab hbc hcd hrel (V1.1 hz) (V2.1 hz) (V3.1 hz) (V4.1 hz)), V4.2⟩
  · obtain ⟨a1, a2, a3, h12, h23, hC⟩ := even_three eC h3
    obtain ⟨y1, y2, hy, hy1, hy2⟩ := odd_two oD (by omega)
    have h13 := h12.trans h23
    have m1 : 2 * a1 ∈ C := by rw [hC]; exact mem_insert_self _ _
    have m2 : 2 * a2 ∈ C := by rw [hC]; exact mem_insert_of_mem (mem_insert_self _ _)
    have m3 : 2 * a3 ∈ C := by
      rw [hC]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    refine ⟨{-(2 * a1 + 2 * a2), -(2 * a1 + 2 * a3), -(2 * a2 + 2 * a3)},
      {-(2 * a1 + (2 * y1 + 1)), -(2 * a2 + (2 * y1 + 1)), -(2 * a3 + (2 * y1 + 1)),
        2 * a1 - 2 * a2 - 2 * a3 - (2 * y1 + 1), 2 * a2 - 2 * a1 - 2 * a3 - (2 * y1 + 1),
        2 * a3 - 2 * a1 - 2 * a2 - (2 * y1 + 1), (2 * y1 + 1) - 2 * a1 - 2 * a2 - 2 * a3},
      fun h ↦ absurd h (by rw [h3]; norm_num), card_le_three' _ _ _, card_le_seven' _ _ _ _ _ _ _,
      ?_⟩
    intro z s hzs hH
    have P1 := zm_tri m1 m2 m3 hy1 h12.ne h13.ne h23.ne
    have P2 := zm_tri m1 m2 m3 hy2 h12.ne h13.ne h23.ne
    have V1 := zm_val h12.ne h13.ne h23.ne hzs (hH _ P1.1 P1.2.1 P1.2.2)
    have V2 := zm_val h12.ne h13.ne h23.ne hzs (hH _ P2.1 P2.2.1 P2.2.2)
    refine ⟨fun hz ↦ ?_, V1.2⟩
    simp only [mem_insert, mem_singleton]
    rcases V1.1 hz with h1 | h1
    · exact h1
    · rcases V2.1 hz with h2 | h2
      · exact h2
      · exact absurd (h1.trans h2.symm) (zm_ne_last hy)
theorem eside {A B Q : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (fA : Free 5 A) (hA5 : 5 ≤ A.card)
    (oB : ∀ x ∈ B, x % 2 = 1) (hB2 : 2 ≤ B.card) (h9 : 9 ≤ A.card + B.card)
    (hQ : ∀ w ∈ Q, ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      w - b = -H.sum id ∨ Form H (-2) (w + b)) :
    Q.card ≤ 6 ∧ (4 ≤ B.card → Q.card ≤ 4) := by
  obtain ⟨C, D, r2, q2, hq2, eC, oD, hCne, hDne, hle, hcard, hACD, hfree⟩ :=
    normal_form (by omega : 2 ≤ A.card)
  obtain ⟨fC, fD⟩ := hfree 4 fA
  have cC := card_le_four_of_free4 fC
  have cD := card_le_four_of_free4 fD
  have hq0 : q2 ≠ 0 := hq2.ne'
  obtain ⟨c0, hc0⟩ := hCne
  obtain ⟨d0, hd0⟩ := hDne
  have hc0A : aff r2 q2 c0 ∈ A := by
    rw [hACD]; exact mem_image_of_mem (aff r2 q2) (mem_union_left _ hc0)
  have hd0A : aff r2 q2 d0 ∈ A := by
    rw [hACD]; exact mem_image_of_mem (aff r2 q2) (mem_union_right _ hd0)
  obtain ⟨k, hk⟩ : ∃ k, c0 = 2 * k := ⟨c0 / 2, by have := eC c0 hc0; omega⟩
  obtain ⟨j, hj⟩ : ∃ j, d0 = 2 * j + 1 := ⟨d0 / 2, by have := oD d0 hd0; omega⟩
  have e1 := eA _ hc0A
  have e2 := eA _ hd0A
  simp only [aff] at e1 e2
  rw [hk, show q2 * (2 * k) = 2 * (q2 * k) by ring] at e1
  rw [hj, show q2 * (2 * j + 1) = q2 + 2 * (q2 * j) by ring] at e2
  have hr2 : r2 % 2 = 0 := by omega
  have hq2e : q2 % 2 = 0 := by omega
  have hdCD : Disjoint C D := disjoint_left.mpr fun x hx hx' => by
    have := eC x hx; have := oD x hx'; omega
  have hCDc : (C ∪ D).card = A.card := by rw [card_union_of_disjoint hdCD]; omega
  obtain ⟨H1, hH1, H2, hH2, hH1c, hH2c, hH1a, hH2a, hne⟩ :=
    exists_two_aff_four (by omega : 5 ≤ (C ∪ D).card)
  have hcond : ∀ w ∈ Q, ∀ b ∈ B, ∀ H ⊆ C ∪ D, H.card = 4 → Aff H →
      w - b = -(4 * r2 + q2 * H.sum id) ∨ ∃ z', w + b = -2 * r2 + q2 * z' ∧ Form H (-2) z' := by
    intro w hw b hb H hH hHc hHa
    have hHA : H.image (aff r2 q2) ⊆ A := by rw [hACD]; exact image_subset_image hH
    rcases hQ w hw _ hHA (by rw [card_image_aff hq0, hHc]) ((aff_image_aff_iff hq0).mpr hHa) b hb
      with h | h
    · left
      rw [sum_image_aff hq0, hHc] at h
      push_cast at h
      linarith
    · right
      obtain ⟨z', hz', hf⟩ := (form_image_aff hq0).mp h
      exact ⟨z', by linarith, hf⟩
  have hpt : ∀ w ∈ Q, ∀ b ∈ B, q2 ∣ (w + b + 2 * r2) ∧
      ∃ s, ((w + b + 2 * r2) / q2 + s) % 2 = 1 ∧
      ∀ H ⊆ C ∪ D, H.card = 4 → Aff H → Form H (-2) ((w + b + 2 * r2) / q2) ∨ H.sum id = s :=
    fun w hw b hb => esPoint hq2 hq2e hr2 (oB b hb) hH1 hH2 hH1c hH2c hH1a hH2a hne
      (fun H hH hHc hHa => hcond w hw b hb H hH hHc hHa)
  obtain ⟨Se, So, hSe4, hSe3, hSo, hz⟩ := zmem eC oD fC hle (by omega) cC
  rcases Q.eq_empty_or_nonempty with hQe | ⟨w0, hw0⟩
  · rw [hQe, card_empty]; exact ⟨by omega, fun _ => by omega⟩
  obtain ⟨b1, hb1⟩ := card_pos.mp (show 0 < B.card by omega)
  have hdvd : ∀ b ∈ B, q2 ∣ (b - b1) := by
    intro b hb
    have := dvd_sub (hpt w0 hw0 b hb).1 (hpt w0 hw0 b1 hb1).1
    rwa [show w0 + b + 2 * r2 - (w0 + b1 + 2 * r2) = b - b1 by ring] at this
  have hdiv : ∀ x : ℤ, q2 ∣ x → q2 * (x / q2) = x := fun x hx => Int.mul_ediv_cancel' hx
  set T := Q.image (fun w => (w + b1 + 2 * r2) / q2) with hTdef
  set D' := B.image (fun b => (b - b1) / q2) with hD'def
  have hTc : T.card = Q.card := by
    refine card_image_of_injOn (fun w hw w' hw' he => ?_)
    have h1 := hdiv _ (hpt w hw b1 hb1).1
    have h2 := hdiv _ (hpt w' hw' b1 hb1).1
    rw [he] at h1
    linarith
  have hDc : D'.card = B.card := by
    refine card_image_of_injOn (fun b hb b' hb' he => ?_)
    have h1 := hdiv _ (hdvd b hb)
    have h2 := hdiv _ (hdvd b' hb')
    rw [he] at h1
    linarith
  have hsum : ∀ w ∈ Q, ∀ b ∈ B,
      (w + b1 + 2 * r2) / q2 + (b - b1) / q2 = (w + b + 2 * r2) / q2 := by
    intro w hw b hb
    have h1 := hdiv _ (hpt w hw b1 hb1).1
    have h2 := hdiv _ (hdvd b hb)
    have h3 := hdiv _ (hpt w hw b hb).1
    apply mul_left_cancel₀ hq0
    rw [mul_add]
    linarith
  have he : ∀ t ∈ T, ∀ d ∈ D', (t + d) % 2 = 0 → t + d ∈ Se := by
    intro t ht d hd hpar
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    rw [hsum w hw b hb] at hpar ⊢
    obtain ⟨-, s, hs, hH⟩ := hpt w hw b hb
    exact (hz _ s hs hH).1 hpar
  have ho : ∀ t ∈ T, ∀ d ∈ D', (t + d) % 2 = 1 → t + d ∈ So := by
    intro t ht d hd hpar
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    rw [hsum w hw b hb] at hpar ⊢
    obtain ⟨-, s, hs, hH⟩ := hpt w hw b hb
    exact (hz _ s hs hH).2 hpar
  obtain ⟨k4, k3, k2⟩ := trans_parity he ho hSo
  rw [hTc, hDc] at *
  refine ⟨?_, fun h4 => k4 hSe3 h4⟩
  rcases (show 4 ≤ B.card ∨ B.card = 3 ∨ B.card = 2 by omega) with h | h | h
  · have := k4 hSe3 h; omega
  · exact k3 hSe3 (by omega)
  ·
    exact k2 (hSe4 (by omega)) (by omega)
theorem K1p {Y V : Finset ℤ} (fY : Free 5 Y) (h5 : Y.card = 5)
    (hV : ∀ v ∈ V, ∀ H ⊆ Y, H.card = 4 → Aff H → Form H 3 v) : V.card ≤ 3 := by
  obtain ⟨C, D, r, q, hq, eC, oD, hCne, hDne, hle, hcard, hY, hfree⟩ :=
    normal_form (by omega : 2 ≤ Y.card)
  obtain ⟨fC, -⟩ := hfree 4 fY
  have cC := card_le_four_of_free4 fC
  have hq0 : q ≠ 0 := hq.ne'
  by_contra hV4
  obtain ⟨V4, hV4s, hV4c⟩ := exists_subset_card_eq (show 4 ≤ V.card by omega)
  obtain ⟨v1, v2, v3, v4, h12, h23, h34, hV4⟩ := finset_card_four_sorted hV4c
  have mV : ∀ v, v = v1 ∨ v = v2 ∨ v = v3 ∨ v = v4 → v ∈ V := by
    intro v hv; apply hV4s; rw [hV4]; simp only [mem_insert, mem_singleton]; exact hv
  rcases (show C.card = 4 ∨ C.card = 3 by omega) with h4 | h3
  · obtain ⟨a, b, c, d, hab, hbc, hcd, hC⟩ := even_four eC h4
    have hrel : a + d = b + c := by
      by_contra hne
      exact fC C (subset_refl _) h4 (hC ▸ (aff_four_iff (by omega) (by omega) (by omega)).mpr
        (by omega))
    obtain ⟨y0, hy0⟩ := hDne
    obtain ⟨y, rfl⟩ : ∃ y, y0 = 2 * y + 1 := ⟨y0 / 2, by have := oD y0 hy0; omega⟩
    have sub : ∀ u v t : ℤ, u ∈ C → v ∈ C → t ∈ C →
        ({u, v, t, 2 * y + 1} : Finset ℤ) ⊆ C ∪ D := by
      intro u v t hu hv ht x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_union_left _ hu
      · exact mem_union_left _ hv
      · exact mem_union_left _ ht
      · exact mem_union_right _ hy0
    have mC : ∀ x, x = 2 * a ∨ x = 2 * b ∨ x = 2 * c ∨ x = 2 * d → x ∈ C := by
      intro x hx; rw [hC]; simp only [mem_insert, mem_singleton]; exact hx
    have key : ∀ v ∈ V, ∃ w, v = 3 * r + q * w ∧ w = 2 * y + 1 + 2 * (a + d) := by
      intro v hv
      obtain ⟨w, hw, hall⟩ := transfer_forms hq0 hY (hV v hv) (H0 := {2 * a, 2 * b, 2 * c, 2 * y + 1})
        (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
        (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (aff_eeeo (by omega) (by omega) (by omega))
      refine ⟨w, hw, K1p_four_one hab hbc hcd hrel ?_ ?_ ?_ ?_⟩
      · exact hall _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
          (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (aff_eeeo (by omega) (by omega) (by omega))
      · exact hall _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
          (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (aff_eeeo (by omega) (by omega) (by omega))
      · exact hall _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
          (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (aff_eeeo (by omega) (by omega) (by omega))
      · exact hall _ (sub _ _ _ (mC _ (by tauto)) (mC _ (by tauto)) (mC _ (by tauto)))
          (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (aff_eeeo (by omega) (by omega) (by omega))
    obtain ⟨w1, e1, f1⟩ := key v1 (mV _ (by tauto))
    obtain ⟨w2, e2, f2⟩ := key v2 (mV _ (by tauto))
    rw [f1] at e1
    rw [f2] at e2
    linarith
  · obtain ⟨a1, a2, a3, h12', h23', hC⟩ := even_three eC h3
    obtain ⟨y1, y2, hy, hy1, hy2⟩ := odd_two oD (by omega)
    have sub : ∀ yy, 2 * yy + 1 ∈ D →
        ({2 * a1, 2 * a2, 2 * a3, 2 * yy + 1} : Finset ℤ) ⊆ C ∪ D := by
      intro yy hyy x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_union_left _ (by rw [hC]; simp)
      · exact mem_union_left _ (by rw [hC]; simp)
      · exact mem_union_left _ (by rw [hC]; simp)
      · exact mem_union_right _ hyy
    have key : ∀ v ∈ V, ∃ w, v = 3 * r + q * w ∧ Form {2 * a1, 2 * a2, 2 * a3, 2 * y1 + 1} 3 w ∧
        Form {2 * a1, 2 * a2, 2 * a3, 2 * y2 + 1} 3 w := by
      intro v hv
      obtain ⟨w, hw, hall⟩ := transfer_forms hq0 hY (hV v hv) (sub y1 hy1)
        (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (aff_eeeo (by omega) (by omega) (by omega))
      exact ⟨w, hw, hall _ (sub y1 hy1)
        (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (aff_eeeo (by omega) (by omega) (by omega)), hall _ (sub y2 hy2)
        (card_four_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (aff_eeeo (by omega) (by omega) (by omega))⟩
    obtain ⟨w1, e1, f1, g1⟩ := key v1 (mV _ (by tauto))
    obtain ⟨w2, e2, f2, g2⟩ := key v2 (mV _ (by tauto))
    obtain ⟨w3, e3, f3, g3⟩ := key v3 (mV _ (by tauto))
    obtain ⟨w4, e4, f4, g4⟩ := key v4 (mV _ (by tauto))
    have dne : ∀ {x x' y y' : ℤ}, x < x' → x = 3 * r + q * y → x' = 3 * r + q * y' → y ≠ y' :=
      fun hlt hx hx' hyy => by rw [hyy] at hx; linarith
    refine K1p_three_two (a1 := a1) (a2 := a2) (a3 := a3) (y1 := y1) (y2 := y2)
      (by omega) (by omega) (by omega) hy (fun w hw => ?_)
      (dne h12 e1 e2) (dne (by omega) e1 e3) (dne (by omega) e1 e4) (dne h23 e2 e3)
      (dne (by omega) e2 e4) (dne h34 e3 e4)
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨f1, g1⟩
    · exact ⟨f2, g2⟩
    · exact ⟨f3, g3⟩
    · exact ⟨f4, g4⟩
lemma card_le_four_of_form3 {H V : Finset ℤ} (hH : H.card = 4) (hV : ∀ v ∈ V, Form H 3 v) :
    V.card ≤ 4 := by
  have h3 : ((H.card : ℤ) - 1) = 3 := by rw [hH]; norm_num
  have hsub : V ⊆ H.image (fun h => H.sum id - h) := by
    intro v hv
    obtain ⟨g, hg, he⟩ := form_top1 (G := H) (by rw [h3]; exact hV v hv)
    exact mem_image.mpr ⟨g, hg, he.symm⟩
  exact (card_le_card hsub).trans (card_image_le.trans hH.le)
theorem tauZ {A B Q : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (oB : ∀ x ∈ B, x % 2 = 1)
    (fA : Free 5 A) (fB : Free 5 B) (hle : B.card ≤ A.card) (hBne : B.Nonempty)
    (h9 : 9 ≤ A.card + B.card)
    (hQ : ∀ w ∈ Q, ∀ G ⊆ A ∪ B, G.card = 5 → Aff G → Form G (-3) w) :
    Q.card + A.card + B.card ≤ 16 ∧
      (11 ≤ A.card + B.card → Q.card + A.card + B.card ≤ 15) := by
  have cA := card_le_seven_of_free5 fA
  have cB := card_le_seven_of_free5 fB
  obtain ⟨b0, hb0⟩ := hBne
  obtain ⟨a0, ha0⟩ : A.Nonempty := card_pos.mp (by omega)
  have hparA : ∀ H ⊆ A, ∀ x ∈ H, x % 2 = 0 % 2 := fun H hH x hx => by
    have := eA x (hH hx); omega
  have hparB : ∀ H ⊆ B, ∀ x ∈ H, x % 2 = 1 % 2 := fun H hH x hx => by
    have := oB x (hH hx); omega
  have hQc : (Q.filter (fun w => w % 2 = 0)).card + (Q.filter (fun w => ¬ w % 2 = 0)).card =
      Q.card := card_filter_add_card_filter_not _
  have treeA : ∀ w ∈ Q, ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      Form H (-3) w ∨ Form H (-4) (w - b) ∨ Form H (-2) (w + b) := by
    intro w hw H hH hHc hHa b hb
    obtain ⟨hbH, hGa⟩ := aff_insert_parity (a := b) (hparA H hH) (by have := oB b hb; omega) hHa
    have hf := hQ w hw (insert b H)
      (insert_subset (mem_union_right _ hb) (hH.trans subset_union_left))
      (by rw [card_insert_of_notMem hbH, hHc]) hGa
    rcases (form_insert hbH).mp hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
    · exact Or.inr (Or.inr (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h))
  have treeB : ∀ w ∈ Q, ∀ H ⊆ B, H.card = 4 → Aff H → ∀ a ∈ A,
      Form H (-3) w ∨ Form H (-4) (w - a) ∨ Form H (-2) (w + a) := by
    intro w hw H hH hHc hHa a ha
    obtain ⟨haH, hGa⟩ := aff_insert_parity (a := a) (hparB H hH) (by have := eA a ha; omega) hHa
    have hf := hQ w hw (insert a H)
      (insert_subset (mem_union_left _ ha) (hH.trans subset_union_right))
      (by rw [card_insert_of_notMem haH, hHc]) hGa
    rcases (form_insert haH).mp hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
    · exact Or.inr (Or.inr (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h))
  have hQ0 : ∀ w ∈ Q.filter (fun w => w % 2 = 0), ∀ H ⊆ A, H.card = 4 → Aff H →
      Form H 3 (-w) := by
    intro w hw H hH hHc hHa
    obtain ⟨hwQ, hwe⟩ := mem_filter.mp hw
    rcases treeA w hwQ H hH hHc hHa b0 hb0 with h | h | h
    · simpa using form_neg h
    · have := form_parity (hparA H hH) h; have := oB b0 hb0; omega
    · have := form_parity (hparA H hH) h; have := oB b0 hb0; omega
  have hQ1B : ∀ w ∈ Q.filter (fun w => ¬ w % 2 = 0), ∀ H ⊆ B, H.card = 4 → Aff H →
      Form H 3 (-w) := by
    intro w hw H hH hHc hHa
    obtain ⟨hwQ, hwo⟩ := mem_filter.mp hw
    rcases treeB w hwQ H hH hHc hHa a0 ha0 with h | h | h
    · simpa using form_neg h
    · have := form_parity (hparB H hH) h; have := eA a0 ha0; omega
    · have := form_parity (hparB H hH) h; have := eA a0 ha0; omega
  have hQ1A : ∀ w ∈ Q.filter (fun w => ¬ w % 2 = 0), ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      w - b = -H.sum id ∨ Form H (-2) (w + b) := by
    intro w hw H hH hHc hHa b hb
    obtain ⟨hwQ, hwo⟩ := mem_filter.mp hw
    rcases treeA w hwQ H hH hHc hHa b hb with h | h | h
    · have := form_parity (hparA H hH) h; omega
    · left
      have h' := form_neg h
      have h4 : -(-4 : ℤ) = (H.card : ℤ) := by rw [hHc]; norm_num
      rw [h4] at h'
      have := form_top h'
      linarith
    · exact Or.inr h
  have bQ0 : (Q.filter (fun w => w % 2 = 0)).card ≤ 3 ∧
      (6 ≤ A.card → (Q.filter (fun w => w % 2 = 0)).card = 0) := by
    have z6 : 6 ≤ A.card → (Q.filter (fun w => w % 2 = 0)).card = 0 := by
      intro h6
      by_contra hne
      obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
      exact K1 fA h6 (v := -w) (fun H hH hHc hHa => hQ0 w hw H hH hHc hHa)
    refine ⟨?_, z6⟩
    rcases (show A.card = 5 ∨ 6 ≤ A.card by omega) with h | h
    · have := K1p fA h (V := (Q.filter (fun w => w % 2 = 0)).image Neg.neg)
        (fun v hv H hH hHc hHa => by
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
          exact hQ0 w hw H hH hHc hHa)
      rwa [card_image_of_injective _ neg_injective] at this
    · rw [z6 h]; omega
  have bQ1 : (6 ≤ B.card → (Q.filter (fun w => ¬ w % 2 = 0)).card = 0) ∧
      (B.card = 5 → (Q.filter (fun w => ¬ w % 2 = 0)).card ≤ 3) ∧
      (B.card ≤ 4 → (Q.filter (fun w => ¬ w % 2 = 0)).card ≤ 6 ∧
        (B.card = 4 → (Q.filter (fun w => ¬ w % 2 = 0)).card ≤ 4)) := by
    refine ⟨fun h6 => ?_, fun h5 => ?_, fun h4 => ?_⟩
    · by_contra hne
      obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
      exact K1 fB h6 (v := -w) (fun H hH hHc hHa => hQ1B w hw H hH hHc hHa)
    · have := K1p fB h5 (V := (Q.filter (fun w => ¬ w % 2 = 0)).image Neg.neg)
        (fun v hv H hH hHc hHa => by
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
          exact hQ1B w hw H hH hHc hHa)
      rwa [card_image_of_injective _ neg_injective] at this
    · have hes := eside eA fA (by omega) oB (by omega) h9 hQ1A
      by_cases hBa : B.card = 4 ∧ Aff B
      · have := card_le_four_of_form3 hBa.1 (V := (Q.filter (fun w => ¬ w % 2 = 0)).image Neg.neg)
          (fun v hv => by
            obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
            exact hQ1B w hw B (subset_refl _) hBa.1 hBa.2)
        rw [card_image_of_injective _ neg_injective] at this
        exact ⟨hes.1, fun _ => this⟩
      · exact ⟨hes.1, fun h => hes.2 (by omega)⟩
  obtain ⟨b0a, b0b⟩ := bQ0
  obtain ⟨b1a, b1b, b1c⟩ := bQ1
  rcases (show 6 ≤ B.card ∨ B.card = 5 ∨ B.card = 4 ∨ B.card ≤ 3 by omega) with h | h | h | h
  · have := b1a h; have := b0b (by omega); exact ⟨by omega, fun _ => by omega⟩
  · have := b1b h
    rcases (show A.card = 5 ∨ 6 ≤ A.card by omega) with ha | ha
    · exact ⟨by omega, fun _ => by omega⟩
    · have := b0b ha; exact ⟨by omega, fun _ => by omega⟩
  · have := (b1c (by omega)).2 h
    rcases (show A.card = 5 ∨ 6 ≤ A.card by omega) with ha | ha
    · exact ⟨by omega, fun _ => by omega⟩
    · have := b0b ha; exact ⟨by omega, fun _ => by omega⟩
  · have := (b1c (by omega)).1
    have := b0b (by omega)
    exact ⟨by omega, fun _ => by omega⟩
theorem CL_tau {X P : Finset ℤ} (hX : Free 6 X) (h9 : 9 ≤ X.card) (hP : ∀ p ∈ P, TauC X p) :
    P.card + X.card ≤ 16 ∧ (11 ≤ X.card → P.card + X.card ≤ 15) := by
  obtain ⟨A, B, r, s, hs, eA, oB, hAne, hBne, hle, hcard, hXAB, hfree⟩ :=
    normal_form (by omega : 2 ≤ X.card)
  obtain ⟨fA, fB⟩ := hfree 5 hX
  have cA := card_le_seven_of_free5 fA
  have hs0 : s ≠ 0 := hs.ne'
  obtain ⟨H0, hH0, hH0c, hH0a⟩ := exists_aff_four (by omega : 5 ≤ A.card)
  obtain ⟨b0, hb0⟩ := hBne
  obtain ⟨hb0H, hG0a⟩ := aff_insert_parity (a := b0) (c := 0)
    (fun x hx => by have := eA x (hH0 hx); omega) (by have := oB b0 hb0; omega) hH0a
  have hG0 : insert b0 H0 ⊆ A ∪ B :=
    insert_subset (mem_union_right _ hb0) (hH0.trans subset_union_left)
  have key : ∀ p ∈ P, p = -3 * r + s * ((p + 3 * r) / s) ∧
      ∀ G ⊆ A ∪ B, G.card = 5 → Aff G → Form G (-3) ((p + 3 * r) / s) := by
    intro p hp
    obtain ⟨w, hw, hall⟩ := transfer_forms hs0 hXAB (hP p hp) hG0
      (by rw [card_insert_of_notMem hb0H, hH0c]) hG0a
    have hw' : (p + 3 * r) / s = w := by
      rw [show p + 3 * r = s * w by linarith]
      exact Int.mul_ediv_cancel_left w hs0
    rw [hw']
    exact ⟨by linarith, hall⟩
  have hQc : (P.image (fun p => (p + 3 * r) / s)).card = P.card := by
    refine card_image_of_injOn (fun p hp p' hp' he => ?_)
    have h1 := (key p hp).1
    have h2 := (key p' hp').1
    rw [he] at h1
    linarith
  have := tauZ eA oB fA fB hle ⟨b0, hb0⟩ (by omega) (Q := P.image (fun p => (p + 3 * r) / s))
    (fun w hw G hG hGc hGa => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
      exact (key p hp).2 G hG hGc hGa)
  rw [hQc] at this
  constructor
  · omega
  · intro h; have := this.2 (by omega); omega
lemma noT4_10 {Y : Finset ℤ} (hY : Free 6 Y) (h10 : 10 ≤ Y.card) {t : ℤ}
    (ht : ∀ G ⊆ Y, G.card = 5 → Aff G → Form G 4 t) : False := by
  rcases (show 11 ≤ Y.card ∨ Y.card = 10 by omega) with h | h
  · exact noT4 hY h ht
  obtain ⟨A, B, r, q, hq, eA, oB, hAne, hBne, hle, hcard, hYAB, hfree⟩ := normal_form
    (by omega : 2 ≤ Y.card)
  obtain ⟨fA, fB⟩ := hfree 5 hY
  have cA := card_le_seven_of_free5 fA
  have cB := card_le_seven_of_free5 fB
  obtain ⟨H0, hH0, hH0c, hH0a⟩ := exists_aff_four (by omega : 5 ≤ A.card)
  obtain ⟨b0, hb0⟩ := hBne
  have hpar : ∀ x ∈ H0, x % 2 = 0 % 2 := fun x hx => by have := eA x (hH0 hx); omega
  obtain ⟨hb0H, hG0a⟩ := aff_insert_parity (a := b0) hpar (by have := oB b0 hb0; omega) hH0a
  obtain ⟨t', -, ht'⟩ := transfer_forms hq.ne' hYAB ht
    (H0 := insert b0 H0) (insert_subset (mem_union_right _ hb0) (hH0.trans subset_union_left))
    (by rw [card_insert_of_notMem hb0H, hH0c]) hG0a
  have tree : ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B, Form H 4 t' ∨ Form H 3 (t' - b) := by
    intro H hH hHc hHa b hb
    have hp : ∀ x ∈ H, x % 2 = 0 % 2 := fun x hx => by have := eA x (hH hx); omega
    obtain ⟨hbH, hGa⟩ := aff_insert_parity (a := b) hp (by have := oB b hb; omega) hHa
    have hf := ht' (insert b H) (insert_subset (mem_union_right _ hb) (hH.trans subset_union_left))
      (by rw [card_insert_of_notMem hbH, hHc]) hGa
    rcases (form_insert hbH).mp hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
    · have := form_card_le h; rw [hHc] at this; norm_num at this
  rcases Int.emod_two_eq_zero_or_one t' with he | ho
  · obtain ⟨D, hD, E, hE, hDc, hEc, hDa, hEa, hne⟩ := exists_two_aff_four (by omega : 5 ≤ A.card)
    have key : ∀ H ⊆ A, H.card = 4 → Aff H → t' = H.sum id := by
      intro H hH hHc hHa
      have hp : ∀ x ∈ H, x % 2 = 0 % 2 := fun x hx => by have := eA x (hH hx); omega
      rcases tree H hH hHc hHa b0 hb0 with h | h
      · exact form_top (by rw [hHc]; exact h)
      · have := form_parity hp h; have := oB b0 hb0; omega
    exact hne ((key D hD hDc hDa).symm.trans (key E hE hEc hEa))
  · have odd3 : ∀ b ∈ B, ∀ H ⊆ A, H.card = 4 → Aff H → Form H 3 (t' - b) := by
      intro b hb H hH hHc hHa
      have hp : ∀ x ∈ H, x % 2 = 0 % 2 := fun x hx => by have := eA x (hH hx); omega
      rcases tree H hH hHc hHa b hb with h | h
      · have := form_parity hp h; omega
      · exact h
    rcases (show 6 ≤ A.card ∨ A.card = 5 by omega) with hA | hA
    · exact K1 fA hA (v := t' - b0) (fun H hH hHc hHa => odd3 b0 hb0 H hH hHc hHa)
    · have := K1p fA hA (V := B.image (fun b => t' - b)) (fun v hv H hH hHc hHa => by
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
        exact odd3 b hb H hH hHc hHa)
      rw [card_image_of_injective _ (fun x y hxy => by simpa using hxy)] at this
      omega
lemma K1x_four {a b c d y1 y2 t σ : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c) (hy : y1 ≠ y2)
    (F : ∀ y, y = y1 ∨ y = y2 →
      (Form {2 * b, 2 * c, 2 * d, 2 * y + 1} 3 t ∨ 2 * b + 2 * c + 2 * d + (2 * y + 1) = σ) ∧
      (Form {2 * a, 2 * c, 2 * d, 2 * y + 1} 3 t ∨ 2 * a + 2 * c + 2 * d + (2 * y + 1) = σ) ∧
      (Form {2 * a, 2 * b, 2 * d, 2 * y + 1} 3 t ∨ 2 * a + 2 * b + 2 * d + (2 * y + 1) = σ) ∧
      (Form {2 * a, 2 * b, 2 * c, 2 * y + 1} 3 t ∨ 2 * a + 2 * b + 2 * c + (2 * y + 1) = σ)) :
    False := by
  have key : ∀ y, y = y1 ∨ y = y2 → t % 2 = 1 ∧ t - (2 * y + 1) = 2 * a + 2 * d := by
    intro y hyy
    obtain ⟨f1, f2, f3, f4⟩ := F y hyy
    have V : ∀ u v w : ℤ, u < v → v < w →
        (Form {2 * u, 2 * v, 2 * w, 2 * y + 1} 3 t ∨ 2 * u + 2 * v + 2 * w + (2 * y + 1) = σ) →
        t = 2 * u + 2 * v + 2 * w ∨ t = 2 * v + 2 * w + (2 * y + 1) ∨
          t = 2 * u + 2 * w + (2 * y + 1) ∨ t = 2 * u + 2 * v + (2 * y + 1) ∨
          2 * u + 2 * v + 2 * w + (2 * y + 1) = σ := by
      intro u v w huv hvw h
      rcases h with h | h
      · have := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
        omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have g1 := V b c d hbc hcd f1
    have g2 := V a c d (by omega) hcd f2
    have g3 := V a b d hab (by omega) f3
    have g4 := V a b c hab hbc f4
    clear f1 f2 f3 f4 V F hy
    rcases Int.emod_two_eq_zero_or_one t with ht | ht
    · exfalso
      rcases g1 with g1 | g1 | g1 | g1 | g1 <;> rcases g2 with g2 | g2 | g2 | g2 | g2 <;> omega
    · refine ⟨ht, ?_⟩
      rcases g1 with g1 | g1 | g1 | g1 | g1 <;> rcases g2 with g2 | g2 | g2 | g2 | g2 <;> omega
  have k1 := key y1 (Or.inl rfl)
  have k2 := key y2 (Or.inr rfl)
  omega
lemma K1x_three {a1 a2 a3 b1 b2 b3 t σ : ℤ} (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (g12 : b1 ≠ b2) (g13 : b1 ≠ b3) (g23 : b2 ≠ b3)
    (F : ∀ b, b = b1 ∨ b = b2 ∨ b = b3 →
      Form {2 * a1, 2 * a2, 2 * a3, 2 * b + 1} 3 t ∨ 2 * a1 + 2 * a2 + 2 * a3 + (2 * b + 1) = σ)
    (G : ∀ a, a = a1 ∨ a = a2 ∨ a = a3 →
      Form {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, 2 * a} 3 t ∨
        (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + 2 * a = σ) :
    t = 2 * a1 + 2 * a2 + 2 * a3 ∨ t = (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) := by
  rcases Int.emod_two_eq_zero_or_one t with ht | ht
  · left
    have e : ∀ b, b = b1 ∨ b = b2 ∨ b = b3 → 2 * a1 + 2 * a2 + 2 * a3 + (2 * b + 1) ≠ σ →
        t = 2 * a1 + 2 * a2 + 2 * a3 := by
      intro b hb hs
      rcases F b hb with h | h
      · have := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
        omega
      · exact absurd h hs
    by_cases hs : 2 * a1 + 2 * a2 + 2 * a3 + (2 * b1 + 1) = σ
    · exact e b2 (by tauto) (by omega)
    · exact e b1 (by tauto) hs
  · right
    have e : ∀ a, a = a1 ∨ a = a2 ∨ a = a3 →
        (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + 2 * a ≠ σ →
        t = (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) := by
      intro a ha hs
      rcases G a ha with h | h
      · have := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
        omega
      · exact absurd h hs
    by_cases hs : (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + 2 * a1 = σ
    · exact e a2 (by tauto) (by omega)
    · exact e a1 (by tauto) hs
lemma kx_odd_ne {x y : ℤ} (h : x ≠ y) : 2 * x + 1 ≠ 2 * y + 1 := fun e ↦ h (by omega)
lemma kx_odd_even (x y : ℤ) : 2 * y + 1 ≠ 2 * x := by omega
lemma kx_tri_odd {C D : Finset ℤ} {u v t x : ℤ} (hu : 2 * u + 1 ∈ D) (hv : 2 * v + 1 ∈ D)
    (ht : 2 * t + 1 ∈ D) (hx : 2 * x ∈ C) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    ({2 * u + 1, 2 * v + 1, 2 * t + 1, 2 * x} : Finset ℤ) ⊆ C ∪ D ∧
      ({2 * u + 1, 2 * v + 1, 2 * t + 1, 2 * x} : Finset ℤ).card = 4 ∧
      Aff ({2 * u + 1, 2 * v + 1, 2 * t + 1, 2 * x} : Finset ℤ) :=
  ⟨insert_subset (mem_union_right _ hu) (insert_subset (mem_union_right _ hv)
      (insert_subset (mem_union_right _ ht) (singleton_subset_iff.2 (mem_union_left _ hx)))),
    card_four_of (kx_odd_ne huv) (kx_odd_ne hut) (kx_odd_even x u) (kx_odd_ne hvt)
      (kx_odd_even x v) (kx_odd_even x t),
    aff_oooe huv hut hvt⟩
lemma kx_sum_odd {u v t x : ℤ} (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    ({2 * u + 1, 2 * v + 1, 2 * t + 1, 2 * x} : Finset ℤ).sum id =
      (2 * u + 1) + (2 * v + 1) + (2 * t + 1) + 2 * x :=
  sum_four (kx_odd_ne huv) (kx_odd_ne hut) (kx_odd_even x u) (kx_odd_ne hvt) (kx_odd_even x v)
    (kx_odd_even x t)
theorem K1x {A Q : Finset ℤ} (fA : Free 5 A) (h6 : 6 ≤ A.card)
    (hQ : ∀ w ∈ Q, ∃ s, ∀ H ⊆ A, H.card = 4 → Aff H → Form H 3 w ∨ H.sum id = s) :
    Q.card ≤ 2 ∧ (A.card = 7 → Q.card = 0) := by
  obtain ⟨C, D, r, q, hq, eC, oD, hCne, hDne, hle, hcard, hACD, hfree⟩ :=
    normal_form (by omega : 2 ≤ A.card)
  obtain ⟨fC, fD⟩ := hfree 4 fA
  have cC := card_le_four_of_free4 fC
  have cD := card_le_four_of_free4 fD
  have hq0 : q ≠ 0 := hq.ne'
  have hdCD : Disjoint C D := disjoint_left.mpr fun x hx hx' => by
    have := eC x hx; have := oD x hx'; omega
  have hCDc : (C ∪ D).card = A.card := by rw [card_union_of_disjoint hdCD]; omega
  obtain ⟨H1, hH1, H2, hH2, hH1c, hH2c, hH1a, hH2a, hne⟩ :=
    exists_two_aff_four (by omega : 5 ≤ (C ∪ D).card)
  have hnorm : ∀ w ∈ Q, ∃ t σ : ℤ, w = 3 * r + q * t ∧
      ∀ H ⊆ C ∪ D, H.card = 4 → Aff H → Form H 3 t ∨ H.sum id = σ := by
    intro w hw
    obtain ⟨s, hs⟩ := hQ w hw
    have img : ∀ H ⊆ C ∪ D, H.card = 4 → Aff H →
        (∃ t', w = 3 * r + q * t' ∧ Form H 3 t') ∨ 4 * r + q * H.sum id = s := by
      intro H hH hHc hHa
      have hHA : H.image (aff r q) ⊆ A := by rw [hACD]; exact image_subset_image hH
      rcases hs _ hHA (by rw [card_image_aff hq0, hHc]) ((aff_image_aff_iff hq0).mpr hHa) with
        h | h
      · left
        obtain ⟨t', ht', hf⟩ := (form_image_aff hq0).mp h
        exact ⟨t', by linarith, hf⟩
      · right
        rw [sum_image_aff hq0, hHc] at h
        push_cast at h
        linarith
    obtain ⟨t, ht⟩ : ∃ t, w = 3 * r + q * t := by
      rcases img H1 hH1 hH1c hH1a with ⟨t', ht', -⟩ | h1
      · exact ⟨t', ht'⟩
      rcases img H2 hH2 hH2c hH2a with ⟨t', ht', -⟩ | h2
      · exact ⟨t', ht'⟩
      exact absurd (mul_left_cancel₀ hq0 (by linarith)) hne
    by_cases hd : q ∣ (s - 4 * r)
    · obtain ⟨σ, hσ⟩ := hd
      refine ⟨t, σ, ht, fun H hH hHc hHa => ?_⟩
      rcases img H hH hHc hHa with ⟨t', ht', hf⟩ | h
      · left
        have : t' = t := mul_left_cancel₀ hq0 (by linarith)
        rwa [this] at hf
      · right
        exact mul_left_cancel₀ hq0 (by linarith)
    · refine ⟨t, 0, ht, fun H hH hHc hHa => ?_⟩
      rcases img H hH hHc hHa with ⟨t', ht', hf⟩ | h
      · left
        have : t' = t := mul_left_cancel₀ hq0 (by linarith)
        rwa [this] at hf
      · exact absurd ⟨H.sum id, by linarith⟩ hd
  rcases (show C.card = 4 ∨ C.card = 3 by omega) with h4 | h3
  ·
    obtain ⟨a, b, c, d, hab, hbc, hcd, hC⟩ := even_four eC h4
    have hac := hab.trans hbc
    have hbd := hbc.trans hcd
    have had := hab.trans hbd
    have hrel : a + d = b + c := by
      by_contra hne'
      exact fC C (subset_refl _) h4 (hC ▸ (aff_four_iff (zm_two_lt hab) (zm_two_lt hbc)
        (zm_two_lt hcd)).mpr fun e ↦ hne' (by linarith only [e]))
    obtain ⟨y1, y2, hy, hy1, hy2⟩ := odd_two oD (by omega)
    have ma : 2 * a ∈ C := hC ▸ mem_insert_self _ _
    have mb : 2 * b ∈ C := hC ▸ mem_insert_of_mem (mem_insert_self _ _)
    have mc : 2 * c ∈ C := hC ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    have md : 2 * d ∈ C :=
      hC ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have empty : Q = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨t, σ, -, hall⟩ := hnorm w hw
      refine K1x_four (t := t) (σ := σ) hab hbc hcd hrel hy (fun y hyy => ?_)
      have hyD : 2 * y + 1 ∈ D := by rcases hyy with rfl | rfl <;> assumption
      obtain ⟨s1, c1, a1⟩ := zm_tri mb mc md hyD hbc.ne hbd.ne hcd.ne
      obtain ⟨s2, c2, a2⟩ := zm_tri ma mc md hyD hac.ne had.ne hcd.ne
      obtain ⟨s3, c3, a3⟩ := zm_tri ma mb md hyD hab.ne had.ne hbd.ne
      obtain ⟨s4, c4, a4⟩ := zm_tri ma mb mc hyD hab.ne hac.ne hbc.ne
      rw [← zm_sum hbc.ne hbd.ne hcd.ne, ← zm_sum hac.ne had.ne hcd.ne,
        ← zm_sum hab.ne had.ne hbd.ne, ← zm_sum hab.ne hac.ne hbc.ne]
      exact ⟨hall _ s1 c1 a1, hall _ s2 c2 a2, hall _ s3 c3 a3, hall _ s4 c4 a4⟩
    rw [empty, card_empty]
    exact ⟨by omega, fun _ => rfl⟩
  ·
    have hD3 : D.card = 3 := by omega
    obtain ⟨a1, a2, a3, h12, h23, hC⟩ := even_three eC h3
    obtain ⟨b1, b2, b3, g12, g23, hD⟩ := odd_three oD hD3
    have h13 := h12.trans h23
    have g13 := g12.trans g23
    have mC : ∀ a, a = a1 ∨ a = a2 ∨ a = a3 → 2 * a ∈ C := by
      rintro a (rfl | rfl | rfl) <;> rw [hC]
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have mD : ∀ b, b = b1 ∨ b = b2 ∨ b = b3 → 2 * b + 1 ∈ D := by
      rintro b (rfl | rfl | rfl) <;> rw [hD]
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hsub : Q ⊆ {3 * r + q * (2 * a1 + 2 * a2 + 2 * a3),
        3 * r + q * ((2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1))} := by
      intro w hw
      obtain ⟨t, σ, ht, hall⟩ := hnorm w hw
      have key := K1x_three (t := t) (σ := σ) h12.ne h13.ne h23.ne g12.ne g13.ne g23.ne
        (fun b hb ↦ by
          obtain ⟨s, c, f⟩ := zm_tri (mC _ (.inl rfl)) (mC _ (.inr (.inl rfl)))
            (mC _ (.inr (.inr rfl))) (mD b hb) h12.ne h13.ne h23.ne
          rw [← zm_sum h12.ne h13.ne h23.ne]
          exact hall _ s c f)
        (fun a ha ↦ by
          obtain ⟨s, c, f⟩ := kx_tri_odd (mD _ (.inl rfl)) (mD _ (.inr (.inl rfl)))
            (mD _ (.inr (.inr rfl))) (mC a ha) g12.ne g13.ne g23.ne
          rw [← kx_sum_odd g12.ne g13.ne g23.ne]
          exact hall _ s c f)
      simp only [mem_insert, mem_singleton]
      rcases key with h | h
      · left; rw [ht, h]
      · right; rw [ht, h]
    refine ⟨(card_le_card hsub).trans (card_le_two), fun h7 => by omega⟩
lemma card_le_four_finsets (a b c d : Finset ℤ) :
    ({a, b, c, d} : Finset (Finset ℤ)).card ≤ 4 := by
  have : ({a, b, c, d} : Finset (Finset ℤ)) = [a, b, c, d].toFinset := by simp
  rw [this]; exact List.toFinset_card_le _
lemma trans_parity2 {T D Se So : Finset ℤ}
    (he : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ Se)
    (ho : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 1 → t + d ∈ So) (hSo : So.card ≤ 7) :
    (Se.card ≤ 3 → 4 ≤ D.card → T.card ≤ 4) ∧ (Se.card ≤ 3 → 3 ≤ D.card → T.card ≤ 6) ∧
    (Se.card ≤ 1 → 2 ≤ D.card → T.card ≤ 6) ∧ (Se.card ≤ 1 → 3 ≤ D.card → T.card ≤ 5) := by
  have hT : (T.filter (fun t => t % 2 = 0)).card + (T.filter (fun t => ¬ t % 2 = 0)).card =
      T.card := card_filter_add_card_filter_not _
  have hD : (D.filter (fun t => t % 2 = 0)).card + (D.filter (fun t => ¬ t % 2 = 0)).card =
      D.card := card_filter_add_card_filter_not _
  have k1 : (D.filter (fun t => t % 2 = 0)).Nonempty →
      (T.filter (fun t => t % 2 = 0)).card + (D.filter (fun t => t % 2 = 0)).card ≤ Se.card + 1 ∨
      (T.filter (fun t => t % 2 = 0)).card = 0 := fun hne =>
    trans_bound hne (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact he t ht1 d hd1 (by omega))
  have k2 : (D.filter (fun t => ¬ t % 2 = 0)).Nonempty →
      (T.filter (fun t => t % 2 = 0)).card + (D.filter (fun t => ¬ t % 2 = 0)).card ≤
        So.card + 1 ∨ (T.filter (fun t => t % 2 = 0)).card = 0 := fun hne =>
    trans_bound hne (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact ho t ht1 d hd1 (by omega))
  have k3 : (D.filter (fun t => t % 2 = 0)).Nonempty →
      (T.filter (fun t => ¬ t % 2 = 0)).card + (D.filter (fun t => t % 2 = 0)).card ≤
        So.card + 1 ∨ (T.filter (fun t => ¬ t % 2 = 0)).card = 0 := fun hne =>
    trans_bound hne (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact ho t ht1 d hd1 (by omega))
  have k4 : (D.filter (fun t => ¬ t % 2 = 0)).Nonempty →
      (T.filter (fun t => ¬ t % 2 = 0)).card + (D.filter (fun t => ¬ t % 2 = 0)).card ≤
        Se.card + 1 ∨ (T.filter (fun t => ¬ t % 2 = 0)).card = 0 := fun hne =>
    trans_bound hne (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact he t ht1 d hd1 (by omega))
  generalize (T.filter (fun t => t % 2 = 0)).card = te at hT k1 k2
  generalize (T.filter (fun t => ¬ t % 2 = 0)).card = tod at hT k3 k4
  rcases (D.filter (fun t => t % 2 = 0)).eq_empty_or_nonempty with z1 | p1 <;>
    rcases (D.filter (fun t => ¬ t % 2 = 0)).eq_empty_or_nonempty with z2 | p2
  · simp only [z1, z2, card_empty] at hD
    exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  · have a2 := k2 p2
    have a4 := k4 p2
    simp only [z1, card_empty] at hD
    exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  · have a1 := k1 p1
    have a3 := k3 p1
    simp only [z2, card_empty] at hD
    exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  · have a1 := k1 p1
    have a2 := k2 p2
    have a3 := k3 p1
    have a4 := k4 p2
    have q1 := card_pos.mpr p1
    have q2 := card_pos.mpr p2
    exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
lemma esPointF {P : Finset ℤ → Prop} {r2 q2 w b : ℤ} (hq2 : 0 < q2) (hq2e : q2 % 2 = 0)
    (hr2 : r2 % 2 = 0) (hb : b % 2 = 1)
    {H1 H2 : Finset ℤ} (hP1 : P H1) (hP2 : P H2) (hne : H1.sum id ≠ H2.sum id)
    (hcond : ∀ H, P H →
      w - b = -(4 * r2 + q2 * H.sum id) ∨ ∃ z', w + b = -2 * r2 + q2 * z' ∧ Form H (-2) z') :
    q2 ∣ (w + b + 2 * r2) ∧ ∃ s, ((w + b + 2 * r2) / q2 + s) % 2 = 1 ∧
      ∀ H, P H → Form H (-2) ((w + b + 2 * r2) / q2) ∨ H.sum id = s := by
  have hq0 : q2 ≠ 0 := hq2.ne'
  by_cases hP : q2 ∣ (w + b + 2 * r2)
  · refine ⟨hP, ?_⟩
    obtain ⟨z, hz⟩ := hP
    have hzq : (w + b + 2 * r2) / q2 = z := by rw [hz]; exact Int.mul_ediv_cancel_left z hq0
    rw [hzq]
    have R2 : ∀ H, (∃ z', w + b = -2 * r2 + q2 * z' ∧ Form H (-2) z') → Form H (-2) z := by
      rintro H ⟨z', hz', hf⟩
      have : z' = z := mul_left_cancel₀ hq0 (by linarith)
      rwa [this] at hf
    by_cases hQ : q2 ∣ (w - b + 4 * r2)
    · obtain ⟨y, hy⟩ := hQ
      refine ⟨-y, ?_, fun H hH => ?_⟩
      · have h1 : q2 * (z - y) = 2 * b - 2 * r2 := by linarith
        by_contra hpar
        obtain ⟨k, hk⟩ : ∃ k, z - y = 2 * k := ⟨(z - y) / 2, by omega⟩
        obtain ⟨m, hm⟩ : ∃ m, q2 = 2 * m := ⟨q2 / 2, by omega⟩
        rw [hk, hm] at h1
        have h2 : b - r2 = 2 * (m * k) := by linarith
        have h3 : (b - r2) % 2 = 0 := by rw [h2]; exact Int.mul_emod_right 2 (m * k)
        omega
      · rcases hcond H hH with h | h
        · right
          apply mul_left_cancel₀ hq0
          linarith
        · left; exact R2 H h
    · refine ⟨z + 1, by omega, fun H hH => ?_⟩
      rcases hcond H hH with h | h
      · exact absurd ⟨-(H.sum id), by linarith⟩ hQ
      · left; exact R2 H h
  · exfalso
    have R1 : ∀ H, P H → w - b = -(4 * r2 + q2 * H.sum id) := by
      intro H hH
      rcases hcond H hH with h | ⟨z', hz', -⟩
      · exact h
      · exact absurd ⟨z', by linarith⟩ hP
    have e1 := R1 H1 hP1
    have e2 := R1 H2 hP2
    exact hne (mul_left_cancel₀ hq0 (by linarith))
lemma zf_ne_first {u v p q r : ℤ} (h : u ≠ v) : 2 * u + p + q + r ≠ 2 * v + p + q + r :=
  fun e ↦ h (by omega)
lemma zmemF {C D : Finset ℤ} (eC : ∀ z ∈ C, z % 2 = 0) (oD : ∀ z ∈ D, z % 2 = 1)
    (fC : Free 4 C) (hle : D.card ≤ C.card) (h5 : 5 ≤ C.card + D.card) (cC : C.card ≤ 4) :
    ∃ (Se So : Finset ℤ) (F : Finset (Finset ℤ)), (4 ≤ C.card → Se.card ≤ 1) ∧ Se.card ≤ 3 ∧
      So.card ≤ 7 ∧ F.card ≤ 4 ∧ (∀ H ∈ F, H ⊆ C ∪ D ∧ H.card = 4 ∧ Aff H) ∧
      (∃ H1 ∈ F, ∃ H2 ∈ F, H1.sum id ≠ H2.sum id) ∧
      ∀ z s : ℤ, (z + s) % 2 = 1 → (∀ H ∈ F, Form H (-2) z ∨ H.sum id = s) →
        (z % 2 = 0 → z ∈ Se) ∧ (z % 2 = 1 → z ∈ So) := by
  rcases (show C.card = 4 ∨ C.card = 3 by omega) with h4 | h3
  · obtain ⟨a, b, c, d, hab, hbc, hcd, hC⟩ := even_four eC h4
    have hac := hab.trans hbc
    have hbd := hbc.trans hcd
    have had := hab.trans hbd
    have hrel : a + d = b + c := by
      by_contra hne
      exact fC C (subset_refl _) h4 (hC ▸ (aff_four_iff (zm_two_lt hab) (zm_two_lt hbc)
        (zm_two_lt hcd)).mpr fun e ↦ hne (by linarith only [e]))
    obtain ⟨y0, hy0⟩ := card_pos.mp (show 0 < D.card by omega)
    obtain ⟨y, rfl⟩ : ∃ y, y0 = 2 * y + 1 := ⟨y0 / 2, by have := oD y0 hy0; omega⟩
    have ma : 2 * a ∈ C := by rw [hC]; exact mem_insert_self _ _
    have mb : 2 * b ∈ C := by rw [hC]; exact mem_insert_of_mem (mem_insert_self _ _)
    have mc : 2 * c ∈ C := by
      rw [hC]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    have md : 2 * d ∈ C := by
      rw [hC]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    refine ⟨{-(2 * a + 2 * d)}, {-(2 * a + (2 * y + 1)), -(2 * b + (2 * y + 1)),
      -(2 * c + (2 * y + 1)), 2 * a - 2 * b - 2 * c - (2 * y + 1), 2 * b - 2 * a - 2 * c - (2 * y + 1),
      2 * c - 2 * a - 2 * b - (2 * y + 1), (2 * y + 1) - 2 * a - 2 * b - 2 * c},
      {{2 * b, 2 * c, 2 * d, 2 * y + 1}, {2 * a, 2 * c, 2 * d, 2 * y + 1},
        {2 * a, 2 * b, 2 * d, 2 * y + 1}, {2 * a, 2 * b, 2 * c, 2 * y + 1}},
      fun _ ↦ (card_singleton _).le, (card_singleton _).trans_le (by norm_num),
      card_le_seven' _ _ _ _ _ _ _, card_le_four_finsets _ _ _ _, ?_,
      ⟨{2 * b, 2 * c, 2 * d, 2 * y + 1}, mem_insert_self _ _, {2 * a, 2 * c, 2 * d, 2 * y + 1},
        mem_insert_of_mem (mem_insert_self _ _), by
        rw [zm_sum hbc.ne hbd.ne hcd.ne, zm_sum hac.ne had.ne hcd.ne]; exact zf_ne_first hab.ne'⟩,
      ?_⟩
    · intro H hH
      simp only [mem_insert, mem_singleton] at hH
      rcases hH with rfl | rfl | rfl | rfl
      · exact zm_tri mb mc md hy0 hbc.ne hbd.ne hcd.ne
      · exact zm_tri ma mc md hy0 hac.ne had.ne hcd.ne
      · exact zm_tri ma mb md hy0 hab.ne had.ne hbd.ne
      · exact zm_tri ma mb mc hy0 hab.ne hac.ne hbc.ne
    intro z s hzs hH
    have V1 := zm_val hbc.ne hbd.ne hcd.ne hzs (hH _ (mem_insert_self _ _))
    have V2 := zm_val hac.ne had.ne hcd.ne hzs (hH _ (mem_insert_of_mem (mem_insert_self _ _)))
    have V3 := zm_val hab.ne had.ne hbd.ne hzs
      (hH _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
    have V4 := zm_val hab.ne hac.ne hbc.ne hzs
      (hH _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
    exact ⟨fun hz ↦ mem_singleton.2
      (zm_four_even hab hbc hcd hrel (V1.1 hz) (V2.1 hz) (V3.1 hz) (V4.1 hz)), V4.2⟩
  · obtain ⟨a1, a2, a3, h12, h23, hC⟩ := even_three eC h3
    obtain ⟨y1, y2, hy, hy1, hy2⟩ := odd_two oD (by omega)
    have h13 := h12.trans h23
    have m1 : 2 * a1 ∈ C := by rw [hC]; exact mem_insert_self _ _
    have m2 : 2 * a2 ∈ C := by rw [hC]; exact mem_insert_of_mem (mem_insert_self _ _)
    have m3 : 2 * a3 ∈ C := by
      rw [hC]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    refine ⟨{-(2 * a1 + 2 * a2), -(2 * a1 + 2 * a3), -(2 * a2 + 2 * a3)},
      {-(2 * a1 + (2 * y1 + 1)), -(2 * a2 + (2 * y1 + 1)), -(2 * a3 + (2 * y1 + 1)),
        2 * a1 - 2 * a2 - 2 * a3 - (2 * y1 + 1), 2 * a2 - 2 * a1 - 2 * a3 - (2 * y1 + 1),
        2 * a3 - 2 * a1 - 2 * a2 - (2 * y1 + 1), (2 * y1 + 1) - 2 * a1 - 2 * a2 - 2 * a3},
      {{2 * a1, 2 * a2, 2 * a3, 2 * y1 + 1}, {2 * a1, 2 * a2, 2 * a3, 2 * y2 + 1}},
      fun h ↦ absurd h (by rw [h3]; norm_num), card_le_three' _ _ _, card_le_seven' _ _ _ _ _ _ _,
      (card_insert_le _ _).trans (by simp), ?_,
      ⟨{2 * a1, 2 * a2, 2 * a3, 2 * y1 + 1}, mem_insert_self _ _,
        {2 * a1, 2 * a2, 2 * a3, 2 * y2 + 1}, mem_insert_of_mem (mem_singleton_self _), by
        rw [zm_sum h12.ne h13.ne h23.ne, zm_sum h12.ne h13.ne h23.ne]; exact zm_ne_last hy⟩, ?_⟩
    · intro H hH
      simp only [mem_insert, mem_singleton] at hH
      rcases hH with rfl | rfl
      · exact zm_tri m1 m2 m3 hy1 h12.ne h13.ne h23.ne
      · exact zm_tri m1 m2 m3 hy2 h12.ne h13.ne h23.ne
    intro z s hzs hH
    have V1 := zm_val h12.ne h13.ne h23.ne hzs (hH _ (mem_insert_self _ _))
    have V2 := zm_val h12.ne h13.ne h23.ne hzs (hH _ (mem_insert_of_mem (mem_singleton_self _)))
    refine ⟨fun hz ↦ ?_, V1.2⟩
    simp only [mem_insert, mem_singleton]
    rcases V1.1 hz with h1 | h1
    · exact h1
    · rcases V2.1 hz with h2 | h2
      · exact h2
      · exact absurd (h1.trans h2.symm) (zm_ne_last hy)
theorem esideF {A B : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (fA : Free 5 A) (hA5 : 5 ≤ A.card)
    (oB : ∀ x ∈ B, x % 2 = 1) (hB2 : 2 ≤ B.card) (h9 : 9 ≤ A.card + B.card) :
    ∃ F : Finset (Finset ℤ), F.card ≤ 4 ∧ (∀ H ∈ F, H ⊆ A ∧ H.card = 4 ∧ Aff H) ∧
      ∀ Q : Finset ℤ, (∀ w ∈ Q, ∀ H ∈ F, ∀ b ∈ B, w - b = -H.sum id ∨ Form H (-2) (w + b)) →
        Q.card ≤ 6 ∧ (4 ≤ B.card → Q.card ≤ 4) ∧ (7 ≤ A.card → 3 ≤ B.card → Q.card ≤ 5) := by
  obtain ⟨C, D, r2, q2, hq2, eC, oD, hCne, hDne, hle, hcard, hACD, hfree⟩ :=
    normal_form (by omega : 2 ≤ A.card)
  obtain ⟨fC, fD⟩ := hfree 4 fA
  have cC := card_le_four_of_free4 fC
  have cD := card_le_four_of_free4 fD
  have hq0 : q2 ≠ 0 := hq2.ne'
  obtain ⟨c0, hc0⟩ := hCne
  obtain ⟨d0, hd0⟩ := hDne
  have hc0A : aff r2 q2 c0 ∈ A := by
    rw [hACD]; exact mem_image_of_mem (aff r2 q2) (mem_union_left _ hc0)
  have hd0A : aff r2 q2 d0 ∈ A := by
    rw [hACD]; exact mem_image_of_mem (aff r2 q2) (mem_union_right _ hd0)
  obtain ⟨k, hk⟩ : ∃ k, c0 = 2 * k := ⟨c0 / 2, by have := eC c0 hc0; omega⟩
  obtain ⟨j, hj⟩ : ∃ j, d0 = 2 * j + 1 := ⟨d0 / 2, by have := oD d0 hd0; omega⟩
  have e1 := eA _ hc0A
  have e2 := eA _ hd0A
  simp only [aff] at e1 e2
  rw [hk, show q2 * (2 * k) = 2 * (q2 * k) by ring] at e1
  rw [hj, show q2 * (2 * j + 1) = q2 + 2 * (q2 * j) by ring] at e2
  have hr2 : r2 % 2 = 0 := by omega
  have hq2e : q2 % 2 = 0 := by omega
  obtain ⟨Se, So, F, hSe4, hSe3, hSo, hFc, hF, ⟨H1, hH1, H2, hH2, hne⟩, hz⟩ :=
    zmemF eC oD fC hle (by omega) cC
  refine ⟨F.image (fun H => H.image (aff r2 q2)), card_image_le.trans hFc, ?_, ?_⟩
  · intro H' hH'
    obtain ⟨H, hH, rfl⟩ := mem_image.mp hH'
    obtain ⟨hHs, hHc, hHa⟩ := hF H hH
    exact ⟨by rw [hACD]; exact image_subset_image hHs, by rw [card_image_aff hq0, hHc],
      (aff_image_aff_iff hq0).mpr hHa⟩
  intro Q hQ
  have hcond : ∀ w ∈ Q, ∀ b ∈ B, ∀ H ∈ F,
      w - b = -(4 * r2 + q2 * H.sum id) ∨ ∃ z', w + b = -2 * r2 + q2 * z' ∧ Form H (-2) z' := by
    intro w hw b hb H hH
    have hHc := (hF H hH).2.1
    rcases hQ w hw _ (mem_image_of_mem _ hH) b hb with h | h
    · left
      rw [sum_image_aff hq0, hHc] at h
      push_cast at h
      linarith
    · right
      obtain ⟨z', hz', hf⟩ := (form_image_aff hq0).mp h
      exact ⟨z', by linarith, hf⟩
  have hpt : ∀ w ∈ Q, ∀ b ∈ B, q2 ∣ (w + b + 2 * r2) ∧
      ∃ s, ((w + b + 2 * r2) / q2 + s) % 2 = 1 ∧
      ∀ H ∈ F, Form H (-2) ((w + b + 2 * r2) / q2) ∨ H.sum id = s :=
    fun w hw b hb => esPointF (P := fun H => H ∈ F) hq2 hq2e hr2 (oB b hb) hH1 hH2 hne
      (fun H hH => hcond w hw b hb H hH)
  rcases Q.eq_empty_or_nonempty with hQe | ⟨w0, hw0⟩
  · rw [hQe, card_empty]; exact ⟨by omega, fun _ => by omega, fun _ _ => by omega⟩
  obtain ⟨b1, hb1⟩ := card_pos.mp (show 0 < B.card by omega)
  have hdvd : ∀ b ∈ B, q2 ∣ (b - b1) := by
    intro b hb
    have := dvd_sub (hpt w0 hw0 b hb).1 (hpt w0 hw0 b1 hb1).1
    rwa [show w0 + b + 2 * r2 - (w0 + b1 + 2 * r2) = b - b1 by ring] at this
  have hdiv : ∀ x : ℤ, q2 ∣ x → q2 * (x / q2) = x := fun x hx => Int.mul_ediv_cancel' hx
  have hTc : (Q.image (fun w => (w + b1 + 2 * r2) / q2)).card = Q.card := by
    refine card_image_of_injOn (fun w hw w' hw' he => ?_)
    have h1 := hdiv _ (hpt w hw b1 hb1).1
    have h2 := hdiv _ (hpt w' hw' b1 hb1).1
    rw [he] at h1
    linarith
  have hDc : (B.image (fun b => (b - b1) / q2)).card = B.card := by
    refine card_image_of_injOn (fun b hb b' hb' he => ?_)
    have h1 := hdiv _ (hdvd b hb)
    have h2 := hdiv _ (hdvd b' hb')
    rw [he] at h1
    linarith
  have hsum : ∀ w ∈ Q, ∀ b ∈ B,
      (w + b1 + 2 * r2) / q2 + (b - b1) / q2 = (w + b + 2 * r2) / q2 := by
    intro w hw b hb
    have h1 := hdiv _ (hpt w hw b1 hb1).1
    have h2 := hdiv _ (hdvd b hb)
    have h3 := hdiv _ (hpt w hw b hb).1
    apply mul_left_cancel₀ hq0
    rw [mul_add]
    linarith
  have he : ∀ t ∈ Q.image (fun w => (w + b1 + 2 * r2) / q2), ∀ d ∈ B.image (fun b => (b - b1) / q2),
      (t + d) % 2 = 0 → t + d ∈ Se := by
    intro t ht d hd hpar
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    rw [hsum w hw b hb] at hpar ⊢
    obtain ⟨-, s, hs, hH⟩ := hpt w hw b hb
    exact (hz _ s hs hH).1 hpar
  have ho : ∀ t ∈ Q.image (fun w => (w + b1 + 2 * r2) / q2), ∀ d ∈ B.image (fun b => (b - b1) / q2),
      (t + d) % 2 = 1 → t + d ∈ So := by
    intro t ht d hd hpar
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    rw [hsum w hw b hb] at hpar ⊢
    obtain ⟨-, s, hs, hH⟩ := hpt w hw b hb
    exact (hz _ s hs hH).2 hpar
  obtain ⟨k4, k3, k2, k5⟩ := trans_parity2 he ho hSo
  rw [hTc, hDc] at k4 k3 k2 k5
  refine ⟨?_, fun h4 => k4 hSe3 h4, fun h7 h3 => k5 (hSe4 (by omega)) h3⟩
  rcases (show 4 ≤ B.card ∨ B.card = 3 ∨ B.card = 2 by omega) with h | h | h
  · have := k4 hSe3 h; omega
  · exact k3 hSe3 (by omega)
  · exact k2 (hSe4 (by omega)) (by omega)
theorem eside_sum {A B Q : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (fA : Free 5 A) (hA6 : 6 ≤ A.card)
    (oB : ∀ x ∈ B, x % 2 = 1) (hB3 : 3 ≤ B.card) (hB4 : B.card ≤ 4)
    (hBna : B.card = 4 → ¬ Aff B) (h10 : 10 ≤ A.card + B.card) {c : ℤ} (hc : c % 2 = 1)
    (hQ : ∀ w ∈ Q, ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      w - b = -H.sum id ∨ Form H (-2) (w + b) ∨ w - c = H.sum id) :
    (A.card = 6 → Q.card ≤ 9) ∧ (A.card = 7 → Q.card + B.card ≤ 12) := by
  have cA := card_le_seven_of_free5 fA
  obtain ⟨F, hFc, hF, hb⟩ := esideF eA fA (by omega) oB (by omega) (by omega)
  have hS : (F.image (fun H => H.sum id)).card ≤ 4 := card_image_le.trans hFc
  have hsplit : (Q.filter (fun w => w - c ∈ F.image (fun H => H.sum id))).card +
      (Q.filter (fun w => ¬ (w - c ∈ F.image (fun H => H.sum id)))).card = Q.card :=
    card_filter_add_card_filter_not _
  have hQx : (Q.filter (fun w => w - c ∈ F.image (fun H => H.sum id))).card ≤ 4 := by
    have hsub : (Q.filter (fun w => w - c ∈ F.image (fun H => H.sum id))).image (fun w => w - c) ⊆
        F.image (fun H => H.sum id) := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hw).2
    have := card_le_card hsub
    rw [card_image_of_injective _ (fun x y hxy => by simpa using hxy)] at this
    omega
  have hQ0 := hb (Q.filter (fun w => ¬ (w - c ∈ F.image (fun H => H.sum id)))) (by
    intro w hw H hH bb hbb
    obtain ⟨hwQ, hwn⟩ := mem_filter.mp hw
    obtain ⟨hHs, hHc, hHa⟩ := hF H hH
    rcases hQ w hwQ H hHs hHc hHa bb hbb with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (mem_image.mpr ⟨H, hH, h.symm⟩) hwn)
  obtain ⟨q6, q4, q5⟩ := hQ0
  refine ⟨fun h6 => ?_, fun h7 => ?_⟩
  · have := q4 (by omega); omega
  · rcases (show B.card = 4 ∨ B.card = 3 by omega) with h | h
    · have := q4 (by omega); omega
    · have := q5 (by omega) (by omega); omega
lemma K1_four_exc {a b c d y1 y2 t : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c) (hy : y1 ≠ y2) (E1 E2 E3 E4 : ℤ → Prop)
    (h12 : ∀ y, ¬ (E1 y ∧ E2 y)) (h13 : ∀ y, ¬ (E1 y ∧ E3 y)) (h14 : ∀ y, ¬ (E1 y ∧ E4 y))
    (h23 : ∀ y, ¬ (E2 y ∧ E3 y)) (h24 : ∀ y, ¬ (E2 y ∧ E4 y)) (h34 : ∀ y, ¬ (E3 y ∧ E4 y))
    (F : ∀ y, y = y1 ∨ y = y2 →
      (Form {2 * b, 2 * c, 2 * d, 2 * y + 1} 3 t ∨ E1 y) ∧
      (Form {2 * a, 2 * c, 2 * d, 2 * y + 1} 3 t ∨ E2 y) ∧
      (Form {2 * a, 2 * b, 2 * d, 2 * y + 1} 3 t ∨ E3 y) ∧
      (Form {2 * a, 2 * b, 2 * c, 2 * y + 1} 3 t ∨ E4 y)) : False := by
  have V : ∀ u v w y : ℤ, u < v → v < w → Form {2 * u, 2 * v, 2 * w, 2 * y + 1} 3 t →
      t = 2 * u + 2 * v + 2 * w ∨ t = 2 * v + 2 * w + (2 * y + 1) ∨
        t = 2 * u + 2 * w + (2 * y + 1) ∨ t = 2 * u + 2 * v + (2 * y + 1) := by
    intro u v w y huv hvw h
    have := form4_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
    omega
  have key : ∀ y, y = y1 ∨ y = y2 → t % 2 = 1 ∧ t - (2 * y + 1) = 2 * a + 2 * d := by
    intro y hyy
    obtain ⟨f1, f2, f3, f4⟩ := F y hyy
    have three : (Form {2 * b, 2 * c, 2 * d, 2 * y + 1} 3 t ∧
          Form {2 * a, 2 * c, 2 * d, 2 * y + 1} 3 t ∧ Form {2 * a, 2 * b, 2 * d, 2 * y + 1} 3 t) ∨
        (Form {2 * b, 2 * c, 2 * d, 2 * y + 1} 3 t ∧
          Form {2 * a, 2 * c, 2 * d, 2 * y + 1} 3 t ∧ Form {2 * a, 2 * b, 2 * c, 2 * y + 1} 3 t) ∨
        (Form {2 * b, 2 * c, 2 * d, 2 * y + 1} 3 t ∧
          Form {2 * a, 2 * b, 2 * d, 2 * y + 1} 3 t ∧ Form {2 * a, 2 * b, 2 * c, 2 * y + 1} 3 t) ∨
        (Form {2 * a, 2 * c, 2 * d, 2 * y + 1} 3 t ∧
          Form {2 * a, 2 * b, 2 * d, 2 * y + 1} 3 t ∧ Form {2 * a, 2 * b, 2 * c, 2 * y + 1} 3 t) := by
      have k12 := h12 y
      have k13 := h13 y
      have k14 := h14 y
      have k23 := h23 y
      have k24 := h24 y
      have k34 := h34 y
      by_cases g1 : E1 y
      · exact Or.inr (Or.inr (Or.inr ⟨f2.resolve_right (fun e => k12 ⟨g1, e⟩),
          f3.resolve_right (fun e => k13 ⟨g1, e⟩), f4.resolve_right (fun e => k14 ⟨g1, e⟩)⟩))
      have f1' := f1.resolve_right g1
      by_cases g2 : E2 y
      · exact Or.inr (Or.inr (Or.inl ⟨f1', f3.resolve_right (fun e => k23 ⟨g2, e⟩),
          f4.resolve_right (fun e => k24 ⟨g2, e⟩)⟩))
      have f2' := f2.resolve_right g2
      by_cases g3 : E3 y
      · exact Or.inr (Or.inl ⟨f1', f2', f4.resolve_right (fun e => k34 ⟨g3, e⟩)⟩)
      exact Or.inl ⟨f1', f2', f3.resolve_right g3⟩
    rcases three with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · have v1 := V b c d y hbc hcd g1
      have v2 := V a c d y (by omega) hcd g2
      have v3 := V a b d y hab (by omega) g3
      clear g1 g2 g3 f1 f2 f3 f4 F
      constructor <;> omega
    · have v1 := V b c d y hbc hcd g1
      have v2 := V a c d y (by omega) hcd g2
      have v3 := V a b c y hab hbc g3
      clear g1 g2 g3 f1 f2 f3 f4 F
      constructor <;> omega
    · have v1 := V b c d y hbc hcd g1
      have v2 := V a b d y hab (by omega) g2
      have v3 := V a b c y hab hbc g3
      clear g1 g2 g3 f1 f2 f3 f4 F
      constructor <;> omega
    · have v1 := V a c d y (by omega) hcd g1
      have v2 := V a b d y hab (by omega) g2
      have v3 := V a b c y hab hbc g3
      clear g1 g2 g3 f1 f2 f3 f4 F
      constructor <;> omega
  have k1 := key y1 (Or.inl rfl)
  have k2 := key y2 (Or.inr rfl)
  omega
lemma t3_share {u v x z Y t1 t2 t3 : ℤ} (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x) (huz : u ≠ z)
    (hvz : v ≠ z) (hxz : x ≠ z) (hu : u % 2 = 0) (hv : v % 2 = 0) (hx : x % 2 = 0)
    (hz : z % 2 = 0) (hY : Y % 2 = 1) (d12 : t1 ≠ t2) (d13 : t1 ≠ t3) (d23 : t2 ≠ t3)
    (A1 : Form {u, v, x, Y} 3 t1) (A2 : Form {u, v, x, Y} 3 t2) (A3 : Form {u, v, x, Y} 3 t3)
    (B1 : Form {u, v, z, Y} 3 t1) (B2 : Form {u, v, z, Y} 3 t2) (B3 : Form {u, v, z, Y} 3 t3) :
    False := by
  have C : ∀ t : ℤ, Form {u, v, x, Y} 3 t → Form {u, v, z, Y} 3 t →
      t = u + v + Y ∨ t = u + x + Y ∧ u + x = v + z ∨ t = v + x + Y ∧ v + x = u + z := by
    intro t ha hb
    have e2 := form4_three huv huz (by omega) hvz (by omega) (by omega) hb
    rcases form4_three huv hux (by omega) hvx (by omega) (by omega) ha with h | h | h | h <;>
      rcases e2 with k | k | k | k
    all_goals first
      | exact .inl h | exact .inl k | exact absurd (by linarith) hxz
      | exact .inr (.inl ⟨h, by linarith⟩) | exact .inr (.inr ⟨h, by linarith⟩) | (exfalso; omega)
  have c1 := C t1 A1 B1
  have c2 := C t2 A2 B2
  have c3 := C t3 A3 B3
  clear huv hux hvx huz hvz hu hv hx hz hY
  omega
lemma s3_even (x : ℤ) : 2 * x % 2 = 0 := by omega
lemma s3_odd (y : ℤ) : (2 * y + 1) % 2 = 1 := by omega
lemma s3_perm1 {p q r Y σ v : ℤ} (h : Form {p, q, r, Y} σ v) : Form {q, r, p, Y} σ v := by
  rwa [insert_comm p q, insert_comm p r] at h
lemma s3_perm2 {p q r Y σ v : ℤ} (h : Form {p, q, r, Y} σ v) : Form {p, r, q, Y} σ v := by
  rwa [insert_comm q r] at h
lemma s3_share {u v x z y t1 t2 t3 : ℤ} (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x) (huz : u ≠ z)
    (hvz : v ≠ z) (hxz : x ≠ z) (d12 : t1 ≠ t2) (d13 : t1 ≠ t3) (d23 : t2 ≠ t3)
    (A1 : Form {2 * u, 2 * v, 2 * x, 2 * y + 1} 3 t1) (A2 : Form {2 * u, 2 * v, 2 * x, 2 * y + 1} 3 t2)
    (A3 : Form {2 * u, 2 * v, 2 * x, 2 * y + 1} 3 t3) (B1 : Form {2 * u, 2 * v, 2 * z, 2 * y + 1} 3 t1)
    (B2 : Form {2 * u, 2 * v, 2 * z, 2 * y + 1} 3 t2) (B3 : Form {2 * u, 2 * v, 2 * z, 2 * y + 1} 3 t3) :
    False :=
  t3_share (zm_two_ne huv) (zm_two_ne hux) (zm_two_ne hvx) (zm_two_ne huz) (zm_two_ne hvz)
    (zm_two_ne hxz) (s3_even u) (s3_even v) (s3_even x) (s3_even z) (s3_odd y) d12 d13 d23
    A1 A2 A3 B1 B2 B3
theorem S3p {A B Q : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (fA : Free 5 A) (hA7 : A.card = 7)
    (oB : ∀ x ∈ B, x % 2 = 1) (hB3 : B.card = 3) {c : ℤ}
    (hQ : ∀ w ∈ Q, ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      Form H 3 (-w) ∨ Form H 3 (w - c - b)) : Q.card = 0 := by
  obtain ⟨C, D, r, q, hq, eC, oD, hCne, hDne, hle, hcard, hACD, hfree⟩ :=
    normal_form (by omega : 2 ≤ A.card)
  obtain ⟨fC, fD⟩ := hfree 4 fA
  have cC := card_le_four_of_free4 fC
  have cD := card_le_four_of_free4 fD
  have hq0 : q ≠ 0 := hq.ne'
  have hdCD : Disjoint C D := disjoint_left.mpr fun x hx hx' => by
    have := eC x hx; have := oD x hx'; omega
  have hCDc : (C ∪ D).card = A.card := by rw [card_union_of_disjoint hdCD]; omega
  have fCD : Free 5 (C ∪ D) := (free_image_iff hq0).mp (hACD ▸ fA)
  have h4 : C.card = 4 := by omega
  obtain ⟨a, b, cc, d, hab, hbc, hcd, hC⟩ := even_four eC h4
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hab.trans hbd
  have hrel : a + d = b + cc := by
    by_contra hne'
    exact fC C (subset_refl _) h4 (hC ▸ (aff_four_iff (zm_two_lt hab) (zm_two_lt hbc)
      (zm_two_lt hcd)).mpr fun e ↦ hne' (by linarith only [e]))
  obtain ⟨y1, y2, hy, hy1, hy2⟩ := odd_two oD (by omega)
  suffices hQe : Q = ∅ by rw [hQe, card_empty]
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  have img : ∀ H ⊆ C ∪ D, H.card = 4 → Aff H → ∀ bb ∈ B,
      (∃ t, -w = 3 * r + q * t ∧ Form H 3 t) ∨ (∃ t, w - c - bb = 3 * r + q * t ∧ Form H 3 t) := by
    intro H hH hHc hHa bb hbb
    have hHA : H.image (aff r q) ⊆ A := by rw [hACD]; exact image_subset_image hH
    rcases hQ w hw _ hHA (by rw [card_image_aff hq0, hHc]) ((aff_image_aff_iff hq0).mpr hHa) bb hbb
      with h | h
    · exact Or.inl ((form_image_aff hq0).mp h)
    · exact Or.inr ((form_image_aff hq0).mp h)
  have ma : 2 * a ∈ C := by rw [hC]; exact mem_insert_self _ _
  have mb : 2 * b ∈ C := by rw [hC]; exact mem_insert_of_mem (mem_insert_self _ _)
  have mc : 2 * cc ∈ C := by
    rw [hC]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have md : 2 * d ∈ C := by
    rw [hC]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  obtain ⟨b0, hb0⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨S1, S1c, S1a⟩ := zm_tri ma mb mc hy1 hab.ne hac.ne hbc.ne
  have ht : ∃ t, -w = 3 * r + q * t := by
    by_contra hn
    push Not at hn
    have opt2 : ∀ H ⊆ C ∪ D, H.card = 4 → Aff H → ∃ t, w - c - b0 = 3 * r + q * t ∧ Form H 3 t :=
      fun H hH hHc hHa => (img H hH hHc hHa b0 hb0).resolve_left
        (fun ⟨t, ht, _⟩ => hn t ht)
    obtain ⟨t0, ht0, -⟩ := opt2 _ S1 S1c S1a
    refine K1 fCD (by omega) (v := t0) (fun H hH hHc hHa => ?_)
    obtain ⟨t1, ht1, hf⟩ := opt2 H hH hHc hHa
    have : t1 = t0 := mul_left_cancel₀ hq0 (by linarith)
    rwa [this] at hf
  obtain ⟨t, ht⟩ := ht
  have hb' : ∀ bb ∈ B, ∃ t', w - c - bb = 3 * r + q * t' := by
    intro bb hbb
    by_contra hn
    push Not at hn
    refine K1 fCD (by omega) (v := t) (fun H hH hHc hHa => ?_)
    rcases img H hH hHc hHa bb hbb with ⟨t1, ht1, hf⟩ | ⟨t1, ht1, -⟩
    · have : t1 = t := mul_left_cancel₀ hq0 (by linarith)
      rwa [this] at hf
    · exact absurd ht1 (hn t1)
  obtain ⟨bb1, hbb1, bb2, hbb2, bb3, hbb3, h12', h13', h23', -⟩ : ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ True := by
    obtain ⟨x, y, z, hxy, hxz, hyz, hB⟩ := card_eq_three.mp hB3
    exact ⟨x, by rw [hB]; simp, y, by rw [hB]; simp, z, by rw [hB]; simp, hxy, hxz, hyz, trivial⟩
  obtain ⟨s1, hs1⟩ := hb' bb1 hbb1
  obtain ⟨s2, hs2⟩ := hb' bb2 hbb2
  obtain ⟨s3, hs3⟩ := hb' bb3 hbb3
  have ds12 : s1 ≠ s2 := fun h => h12' (by rw [h] at hs1; linarith)
  have ds13 : s1 ≠ s3 := fun h => h13' (by rw [h] at hs1; linarith)
  have ds23 : s2 ≠ s3 := fun h => h23' (by rw [h] at hs2; linarith)
  have per : ∀ H ⊆ C ∪ D, H.card = 4 → Aff H →
      Form H 3 t ∨ (Form H 3 s1 ∧ Form H 3 s2 ∧ Form H 3 s3) := by
    intro H hH hHc hHa
    by_cases hf : Form H 3 t
    · exact Or.inl hf
    · right
      have get : ∀ bb ∈ B, ∀ s, w - c - bb = 3 * r + q * s → Form H 3 s := by
        intro bb hbb s hs
        rcases img H hH hHc hHa bb hbb with ⟨t1, ht1, hf1⟩ | ⟨t1, ht1, hf1⟩
        · have : t1 = t := mul_left_cancel₀ hq0 (by linarith)
          rw [this] at hf1; exact absurd hf1 hf
        · have : t1 = s := mul_left_cancel₀ hq0 (by linarith)
          rwa [this] at hf1
      exact ⟨get bb1 hbb1 s1 hs1, get bb2 hbb2 s2 hs2, get bb3 hbb3 s3 hs3⟩
  refine K1_four_exc (t := t) hab hbc hcd hrel hy
    (fun y => Form {2 * b, 2 * cc, 2 * d, 2 * y + 1} 3 s1 ∧
      Form {2 * b, 2 * cc, 2 * d, 2 * y + 1} 3 s2 ∧ Form {2 * b, 2 * cc, 2 * d, 2 * y + 1} 3 s3)
    (fun y => Form {2 * a, 2 * cc, 2 * d, 2 * y + 1} 3 s1 ∧
      Form {2 * a, 2 * cc, 2 * d, 2 * y + 1} 3 s2 ∧ Form {2 * a, 2 * cc, 2 * d, 2 * y + 1} 3 s3)
    (fun y => Form {2 * a, 2 * b, 2 * d, 2 * y + 1} 3 s1 ∧
      Form {2 * a, 2 * b, 2 * d, 2 * y + 1} 3 s2 ∧ Form {2 * a, 2 * b, 2 * d, 2 * y + 1} 3 s3)
    (fun y => Form {2 * a, 2 * b, 2 * cc, 2 * y + 1} 3 s1 ∧
      Form {2 * a, 2 * b, 2 * cc, 2 * y + 1} 3 s2 ∧ Form {2 * a, 2 * b, 2 * cc, 2 * y + 1} 3 s3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro y ⟨⟨f1, f2, f3⟩, g1, g2, g3⟩
    exact s3_share hcd.ne hbc.ne' hbd.ne' hac.ne' had.ne' hab.ne' ds12 ds13 ds23 (s3_perm1 f1)
      (s3_perm1 f2) (s3_perm1 f3) (s3_perm1 g1) (s3_perm1 g2) (s3_perm1 g3)
  · rintro y ⟨⟨f1, f2, f3⟩, g1, g2, g3⟩
    exact s3_share hbd.ne hbc.ne hcd.ne' hab.ne' had.ne' hac.ne' ds12 ds13 ds23 (s3_perm2 f1)
      (s3_perm2 f2) (s3_perm2 f3) (s3_perm1 g1) (s3_perm1 g2) (s3_perm1 g3)
  · rintro y ⟨⟨f1, f2, f3⟩, g1, g2, g3⟩
    exact s3_share hbc.ne hbd.ne hcd.ne hab.ne' hac.ne' had.ne' ds12 ds13 ds23 f1 f2 f3
      (s3_perm1 g1) (s3_perm1 g2) (s3_perm1 g3)
  · rintro y ⟨⟨f1, f2, f3⟩, g1, g2, g3⟩
    exact s3_share had.ne hac.ne hcd.ne' hab.ne hbd.ne' hbc.ne' ds12 ds13 ds23 (s3_perm2 f1)
      (s3_perm2 f2) (s3_perm2 f3) (s3_perm2 g1) (s3_perm2 g2) (s3_perm2 g3)
  · rintro y ⟨⟨f1, f2, f3⟩, g1, g2, g3⟩
    exact s3_share hac.ne had.ne hcd.ne hab.ne hbc.ne' hbd.ne' ds12 ds13 ds23 f1 f2 f3
      (s3_perm2 g1) (s3_perm2 g2) (s3_perm2 g3)
  · rintro y ⟨⟨f1, f2, f3⟩, g1, g2, g3⟩
    exact s3_share hab.ne had.ne hbd.ne hac.ne hbc.ne hcd.ne' ds12 ds13 ds23 f1 f2 f3 g1 g2 g3
  · intro y hyy
    have hyD : 2 * y + 1 ∈ D := by rcases hyy with rfl | rfl <;> assumption
    have P1 := zm_tri mb mc md hyD hbc.ne hbd.ne hcd.ne
    have P2 := zm_tri ma mc md hyD hac.ne had.ne hcd.ne
    have P3 := zm_tri ma mb md hyD hab.ne had.ne hbd.ne
    have P4 := zm_tri ma mb mc hyD hab.ne hac.ne hbc.ne
    exact ⟨per _ P1.1 P1.2.1 P1.2.2, per _ P2.1 P2.2.1 P2.2.2, per _ P3.1 P3.2.1 P3.2.2,
      per _ P4.1 P4.2.1 P4.2.2⟩
lemma sum_image_sub_left (S : Finset ℤ) (k : ℤ) :
    (S.image (fun x => k - x)).sum id = S.card * k - S.sum id := by
  rw [sum_image (fun x _ y _ h => by simpa using h)]
  simp only [id_eq]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
lemma card_le_five_of_form3_or {H V : Finset ℤ} (hH : H.card = 4) {e : ℤ}
    (hV : ∀ v ∈ V, Form H 3 (-v) ∨ v = e) : V.card ≤ 5 := by
  have h3 : ((H.card : ℤ) - 1) = 3 := by rw [hH]; norm_num
  have hsub : V ⊆ insert e (H.image (fun h => -(H.sum id - h))) := by
    intro v hv
    rcases hV v hv with h | h
    · obtain ⟨g, hg, he⟩ := form_top1 (G := H) (by rw [h3]; exact h)
      exact mem_insert_of_mem (mem_image.mpr ⟨g, hg, by linarith⟩)
    · rw [h]; exact mem_insert_self _ _
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by
    have := card_image_le (s := H) (f := fun h => -(H.sum id - h)); omega))
lemma card_le_four_of_form3_inj {H C : Finset ℤ} (hH : H.card = 4) {f : ℤ → ℤ}
    (hf : Function.Injective f) (h : ∀ u ∈ C, Form H 3 (f u)) : C.card ≤ 4 := by
  have := card_le_four_of_form3 hH (V := C.image f) (fun v hv => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv; exact h u hu)
  rwa [card_image_of_injective _ hf] at this
def TC (H : Finset ℤ) (x y ψ : ℤ) : Prop := Form H (-2) x ∨ Form H 3 y ∨ y = ψ - H.sum id
lemma tc_ee {u v w e x y ψ p : ℤ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hu : u % 2 = p % 2)
    (hv : v % 2 = p % 2) (hw : w % 2 = p % 2) (he : e % 2 ≠ p % 2) (hx : x % 2 = 0)
    (hy : y % 2 = p % 2) (h : TC {u, v, w, e} x y ψ) :
    x = -(u + v) ∨ x = -(u + w) ∨ x = -(v + w) ∨ y = u + v + w ∨ y = ψ - (u + v + w + e) := by
  have hue : u ≠ e := fun h => by omega
  have hve : v ≠ e := fun h => by omega
  have hwe : w ≠ e := fun h => by omega
  obtain ⟨q, hq0, hq1, hpq⟩ : ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ p % 2 = q := ⟨p % 2, by omega, by omega, rfl⟩
  obtain ⟨u1, rfl⟩ : ∃ u1, u = 2 * u1 + q := ⟨u / 2, by omega⟩
  obtain ⟨v1, rfl⟩ : ∃ v1, v = 2 * v1 + q := ⟨v / 2, by omega⟩
  obtain ⟨w1, rfl⟩ : ∃ w1, w = 2 * w1 + q := ⟨w / 2, by omega⟩
  obtain ⟨e1, rfl⟩ : ∃ e1, e = 2 * e1 + 1 - q := ⟨e / 2, by omega⟩
  obtain ⟨x1, rfl⟩ : ∃ x1, x = 2 * x1 := ⟨x / 2, by omega⟩
  obtain ⟨y1, rfl⟩ : ∃ y1, y = 2 * y1 + q := ⟨y / 2, by omega⟩
  clear hu hv hw he hx hy hpq
  rcases h with h | h | h
  · rcases form4_m2 huv huw hue hvw hve hwe h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inl h1))
    all_goals exfalso; omega
  · rcases form4_three huv huw hue hvw hve hwe h with h1 | h1 | h1 | h1
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · rw [sum_four huv huw hue hvw hve hwe] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr h)))
lemma tc_raw {u v w e x y ψ p : ℤ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hu : u % 2 = p % 2)
    (hv : v % 2 = p % 2) (hw : w % 2 = p % 2) (he : e % 2 ≠ p % 2) (h : TC {u, v, w, e} x y ψ) :
    (x = -(u + v) ∨ x = -(u + w) ∨ x = -(u + e) ∨ x = -(v + w) ∨ x = -(v + e) ∨ x = -(w + e) ∨
      x = u - v - w - e ∨ x = v - u - w - e ∨ x = w - u - v - e ∨ x = e - u - v - w) ∨
    (y = v + w + e ∨ y = u + w + e ∨ y = u + v + e ∨ y = u + v + w) ∨ y = ψ - (u + v + w + e) := by
  have hue : u ≠ e := fun h ↦ by omega
  have hve : v ≠ e := fun h ↦ by omega
  have hwe : w ≠ e := fun h ↦ by omega
  exact Or.imp (form4_m2 huv huw hue hvw hve hwe) (Or.imp (form4_three huv huw hue hvw hve hwe)
    fun h ↦ by rwa [sum_four huv huw hue hvw hve hwe] at h) h
lemma tc_eo {u v w e x y ψ p : ℤ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hu : u % 2 = p % 2)
    (hv : v % 2 = p % 2) (hw : w % 2 = p % 2) (he : e % 2 ≠ p % 2) (hx : x % 2 = 0)
    (hy : y % 2 ≠ p % 2) (h : TC {u, v, w, e} x y ψ) :
    x = -(u + v) ∨ x = -(u + w) ∨ x = -(v + w) ∨ y = v + w + e ∨ y = u + w + e ∨ y = u + v + e ∨
      y = ψ - (u + v + w + e) := by
  rcases tc_raw huv huw hvw hu hv hw he h with (h | h | h | h | h | h | h | h | h | h) |
    (h | h | h | h) | h <;> first | (simp only [h, true_or, or_true]; done) | (exfalso; omega)
lemma tc_oe {u v w e x y ψ p : ℤ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hu : u % 2 = p % 2)
    (hv : v % 2 = p % 2) (hw : w % 2 = p % 2) (he : e % 2 ≠ p % 2) (hx : x % 2 = 1)
    (hy : y % 2 = p % 2) (hψ : ψ % 2 = p % 2) (h : TC {u, v, w, e} x y ψ) :
    x = -(u + e) ∨ x = -(v + e) ∨ x = -(w + e) ∨ x = u - v - w - e ∨ x = v - u - w - e ∨
      x = w - u - v - e ∨ x = e - u - v - w ∨ y = u + v + w := by
  rcases tc_raw huv huw hvw hu hv hw he h with (h | h | h | h | h | h | h | h | h | h) |
    (h | h | h | h) | h <;> first | (simp only [h, true_or, or_true]; done) | (exfalso; omega)
lemma tc_oo {u v w e x y ψ p : ℤ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hu : u % 2 = p % 2)
    (hv : v % 2 = p % 2) (hw : w % 2 = p % 2) (he : e % 2 ≠ p % 2) (hx : x % 2 = 1)
    (hy : y % 2 ≠ p % 2) (hψ : ψ % 2 ≠ p % 2) (h : TC {u, v, w, e} x y ψ) :
    x = -(u + e) ∨ x = -(v + e) ∨ x = -(w + e) ∨ x = u - v - w - e ∨ x = v - u - w - e ∨
      x = w - u - v - e ∨ x = e - u - v - w ∨ y = v + w + e ∨ y = u + w + e ∨ y = u + v + e := by
  rcases tc_raw huv huw hvw hu hv hw he h with (h | h | h | h | h | h | h | h | h | h) |
    (h | h | h | h) | h <;> first | (simp only [h, true_or, or_true]; done) | (exfalso; omega)
lemma sort_ee {x y p1 p2 p3 s s1 s2 : ℤ} (k1 : x = p1 ∨ x = p2 ∨ x = p3 ∨ y = s ∨ y = s1)
    (k2 : x = p1 ∨ x = p2 ∨ x = p3 ∨ y = s ∨ y = s2) (hs : s1 ≠ s2) :
    (x = p1 ∨ x = p2 ∨ x = p3) ∨ y = s := by
  rcases k1 with h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr h))
  · exact Or.inr h
  · rcases k2 with h' | h' | h' | h' | h'
    · exact Or.inl (Or.inl h')
    · exact Or.inl (Or.inr (Or.inl h'))
    · exact Or.inl (Or.inr (Or.inr h'))
    · exact Or.inr h'
    · exact absurd (h.symm.trans h') hs
lemma sort_oe {x y q1 q2 q3 q4 q5 q6 q7 s : ℤ}
    (k : x = q1 ∨ x = q2 ∨ x = q3 ∨ x = q4 ∨ x = q5 ∨ x = q6 ∨ x = q7 ∨ y = s) :
    (x = q1 ∨ x = q2 ∨ x = q3 ∨ x = q4 ∨ x = q5 ∨ x = q6 ∨ x = q7) ∨ y = s := by
  rcases k with h | h | h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · exact Or.inr h
lemma jfacts33 {a1 a2 a3 b1 b2 b3 : ℤ} (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (g12 : b1 ≠ b2) (g13 : b1 ≠ b3) (g23 : b2 ≠ b3) (δ ψ : ℤ) (hψ : (ψ + δ) % 2 = 1) :
    ∃ Pe Se Po So : Finset ℤ, Pe.card ≤ 3 ∧ Se.card ≤ 1 ∧ Po.card ≤ 7 ∧ So.card ≤ 1 ∧
      ∀ x y : ℤ, (x + y) % 2 = δ % 2 →
        (∀ b, b = b1 ∨ b = b2 ∨ b = b3 → TC {2 * a1, 2 * a2, 2 * a3, 2 * b + 1} x y ψ) →
        (∀ a, a = a1 ∨ a = a2 ∨ a = a3 → TC {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, 2 * a} x y ψ) →
        (x % 2 = 0 → x ∈ Pe ∨ y ∈ Se) ∧ (x % 2 = 1 → x ∈ Po ∨ y ∈ So) := by
  rcases Int.emod_two_eq_zero_or_one δ with hδ | hδ
  · refine ⟨{-(2 * a1 + 2 * a2), -(2 * a1 + 2 * a3), -(2 * a2 + 2 * a3)},
      {2 * a1 + 2 * a2 + 2 * a3},
      {-((2 * b1 + 1) + 2 * a1), -((2 * b2 + 1) + 2 * a1), -((2 * b3 + 1) + 2 * a1),
        (2 * b1 + 1) - (2 * b2 + 1) - (2 * b3 + 1) - 2 * a1,
        (2 * b2 + 1) - (2 * b1 + 1) - (2 * b3 + 1) - 2 * a1,
        (2 * b3 + 1) - (2 * b1 + 1) - (2 * b2 + 1) - 2 * a1,
        2 * a1 - (2 * b1 + 1) - (2 * b2 + 1) - (2 * b3 + 1)},
      {(2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1)},
      card_le_three' _ _ _, by simp, card_le_seven' _ _ _ _ _ _ _, by simp, ?_⟩
    intro x y hxy F G
    constructor
    · intro hx
      have k1 := tc_ee (p := 0) (k1t_two_ne h12) (k1t_two_ne h13) (k1t_two_ne h23) (by omega)
        (by omega) (by omega) (by omega) hx (by omega) (F b1 (.inl rfl))
      have k2 := tc_ee (p := 0) (k1t_two_ne h12) (k1t_two_ne h13) (k1t_two_ne h23) (by omega)
        (by omega) (by omega) (by omega) hx (by omega) (F b2 (by simp))
      simp only [mem_insert, mem_singleton]
      exact sort_ee k1 k2 fun h ↦ g12 (by linarith)
    · intro hx
      have k := tc_oe (p := 1) (k1t_odd_ne g12) (k1t_odd_ne g13) (k1t_odd_ne g23) (by omega)
        (by omega) (by omega) (by omega) hx (by omega) (by omega) (G a1 (.inl rfl))
      simp only [mem_insert, mem_singleton]
      exact sort_oe k
  · refine ⟨{-((2 * b1 + 1) + (2 * b2 + 1)), -((2 * b1 + 1) + (2 * b3 + 1)),
        -((2 * b2 + 1) + (2 * b3 + 1))},
      {(2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1)},
      {-(2 * a1 + (2 * b1 + 1)), -(2 * a2 + (2 * b1 + 1)), -(2 * a3 + (2 * b1 + 1)),
        2 * a1 - 2 * a2 - 2 * a3 - (2 * b1 + 1), 2 * a2 - 2 * a1 - 2 * a3 - (2 * b1 + 1),
        2 * a3 - 2 * a1 - 2 * a2 - (2 * b1 + 1), (2 * b1 + 1) - 2 * a1 - 2 * a2 - 2 * a3},
      {2 * a1 + 2 * a2 + 2 * a3},
      card_le_three' _ _ _, by simp, card_le_seven' _ _ _ _ _ _ _, by simp, ?_⟩
    intro x y hxy F G
    constructor
    · intro hx
      have k1 := tc_ee (p := 1) (k1t_odd_ne g12) (k1t_odd_ne g13) (k1t_odd_ne g23) (by omega)
        (by omega) (by omega) (by omega) hx (by omega) (G a1 (.inl rfl))
      have k2 := tc_ee (p := 1) (k1t_odd_ne g12) (k1t_odd_ne g13) (k1t_odd_ne g23) (by omega)
        (by omega) (by omega) (by omega) hx (by omega) (G a2 (by simp))
      simp only [mem_insert, mem_singleton]
      exact sort_ee k1 k2 fun h ↦ h12 (by linarith)
    · intro hx
      have k := tc_oe (p := 0) (k1t_two_ne h12) (k1t_two_ne h13) (k1t_two_ne h23) (by omega)
        (by omega) (by omega) (by omega) hx (by omega) (by omega) (F b1 (.inl rfl))
      simp only [mem_insert, mem_singleton]
      exact sort_oe k
lemma trans_exc {T D P S : Finset ℤ} {δ : ℤ} (h : ∀ t ∈ T, ∀ d ∈ D, t + d ∈ P ∨ t - d - δ ∈ S) :
    T.card + D.card ≤ P.card + 1 + 2 * S.card ∨ T.card = 0 ∨ D.card = 0 := by
  rcases T.eq_empty_or_nonempty with hT | hT
  · right; left; rw [hT]; rfl
  rcases D.eq_empty_or_nonempty with hD | hD
  · right; right; rw [hD]; rfl
  left
  set d0 := D.min' hD with hd0
  set t1 := T.max' hT with ht1
  have hdm : d0 ∈ D := min'_mem D hD
  have htM : t1 ∈ T := max'_mem T hT
  have hX1 : (T.filter (fun t => t - d0 - δ ∈ S)).card ≤ S.card := by
    have hsub : (T.filter (fun t => t - d0 - δ ∈ S)).image (fun t => t - d0 - δ) ⊆ S := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp ht).2
    have := card_le_card hsub
    rwa [card_image_of_injective _ (fun x y hxy => by simpa using hxy)] at this
  have hX2 : (D.filter (fun d => t1 - d - δ ∈ S)).card ≤ S.card := by
    have hsub : (D.filter (fun d => t1 - d - δ ∈ S)).image (fun d => t1 - d - δ) ⊆ S := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hd).2
    have := card_le_card hsub
    rwa [card_image_of_injective _ (fun x y hxy => by simpa using hxy)] at this
  have hU1 : (T.filter (fun t => ¬ t - d0 - δ ∈ S)).image (· + d0) ⊆ P := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht1', ht2⟩ := mem_filter.mp ht
    exact (h t ht1' d0 hdm).resolve_right ht2
  have hU2 : (D.filter (fun d => ¬ t1 - d - δ ∈ S)).image (t1 + ·) ⊆ P := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    exact (h t1 htM d hd1).resolve_right hd2
  have hI : (T.filter (fun t => ¬ t - d0 - δ ∈ S)).image (· + d0) ∩
      (D.filter (fun d => ¬ t1 - d - δ ∈ S)).image (t1 + ·) ⊆ {t1 + d0} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx1
    obtain ⟨d, hd, he⟩ := mem_image.mp hx2
    have h1 : t ≤ t1 := le_max' T t (mem_filter.mp ht).1
    have h2 : d0 ≤ d := min'_le D d (mem_filter.mp hd).1
    rw [mem_singleton]
    linarith
  have c1 : ((T.filter (fun t => ¬ t - d0 - δ ∈ S)).image (· + d0)).card =
      (T.filter (fun t => ¬ t - d0 - δ ∈ S)).card :=
    card_image_of_injective _ (add_left_injective _)
  have c2 : ((D.filter (fun d => ¬ t1 - d - δ ∈ S)).image (t1 + ·)).card =
      (D.filter (fun d => ¬ t1 - d - δ ∈ S)).card :=
    card_image_of_injective _ (add_right_injective _)
  have s1 := card_filter_add_card_filter_not (s := T) (fun t => t - d0 - δ ∈ S)
  have s2 := card_filter_add_card_filter_not (s := D) (fun d => t1 - d - δ ∈ S)
  have h3 := card_union_add_card_inter ((T.filter (fun t => ¬ t - d0 - δ ∈ S)).image (· + d0))
    ((D.filter (fun d => ¬ t1 - d - δ ∈ S)).image (t1 + ·))
  have h4 := card_le_card (union_subset hU1 hU2)
  have h5 := card_le_card hI
  rw [card_singleton] at h5
  omega
lemma trans_parity_exc {T D Pe Se Po So : Finset ℤ} {δ : ℤ}
    (he : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ Pe ∨ t - d - δ ∈ Se)
    (ho : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 1 → t + d ∈ Po ∨ t - d - δ ∈ So) :
    ∃ te tod de dod : ℕ, te + tod = T.card ∧ de + dod = D.card ∧
      (te + de ≤ Pe.card + 1 + 2 * Se.card ∨ te = 0 ∨ de = 0) ∧
      (te + dod ≤ Po.card + 1 + 2 * So.card ∨ te = 0 ∨ dod = 0) ∧
      (tod + de ≤ Po.card + 1 + 2 * So.card ∨ tod = 0 ∨ de = 0) ∧
      (tod + dod ≤ Pe.card + 1 + 2 * Se.card ∨ tod = 0 ∨ dod = 0) := by
  refine ⟨(T.filter (fun t => t % 2 = 0)).card, (T.filter (fun t => ¬ t % 2 = 0)).card,
    (D.filter (fun t => t % 2 = 0)).card, (D.filter (fun t => ¬ t % 2 = 0)).card,
    card_filter_add_card_filter_not _, card_filter_add_card_filter_not _, ?_, ?_, ?_, ?_⟩
  · exact trans_exc (δ := δ) (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact he t ht1 d hd1 (by omega))
  · exact trans_exc (δ := δ) (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact ho t ht1 d hd1 (by omega))
  · exact trans_exc (δ := δ) (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact ho t ht1 d hd1 (by omega))
  · exact trans_exc (δ := δ) (fun t ht d hd => by
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact he t ht1 d hd1 (by omega))
lemma jcount33 {a1 a2 a3 b1 b2 b3 : ℤ} (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (g12 : b1 ≠ b2) (g13 : b1 ≠ b3) (g23 : b2 ≠ b3) {T D : Finset ℤ} {δ ψ : ℤ}
    (hψ : (ψ + δ) % 2 = 1)
    (hF : ∀ t ∈ T, ∀ d ∈ D, ∀ b, b = b1 ∨ b = b2 ∨ b = b3 →
      TC {2 * a1, 2 * a2, 2 * a3, 2 * b + 1} (t + d) (t - d - δ) ψ)
    (hG : ∀ t ∈ T, ∀ d ∈ D, ∀ a, a = a1 ∨ a = a2 ∨ a = a3 →
      TC {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, 2 * a} (t + d) (t - d - δ) ψ)
    (hD : D.card = 3 ∨ D.card = 4) : T.card + 2 * D.card ≤ 16 := by
  obtain ⟨Pe, Se, Po, So, c1, c2, c3, c4, key⟩ := jfacts33 h12 h13 h23 g12 g13 g23 δ ψ hψ
  have he : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ Pe ∨ t - d - δ ∈ Se :=
    fun t ht d hd hp => (key (t + d) (t - d - δ) (by omega) (hF t ht d hd) (hG t ht d hd)).1 hp
  have ho : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 1 → t + d ∈ Po ∨ t - d - δ ∈ So :=
    fun t ht d hd hp => (key (t + d) (t - d - δ) (by omega) (hF t ht d hd) (hG t ht d hd)).2 hp
  obtain ⟨te, tod, de, dod, e1, e2, k1, k2, k3, k4⟩ := trans_parity_exc he ho
  omega
lemma rigid4 {a b c d x y : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hrel : a + d = b + c)
    (f1 : (x = -(2 * b + 2 * c) ∨ x = -(2 * b + 2 * d) ∨ x = -(2 * c + 2 * d)) ∨
      y = 2 * b + 2 * c + 2 * d)
    (f2 : (x = -(2 * a + 2 * c) ∨ x = -(2 * a + 2 * d) ∨ x = -(2 * c + 2 * d)) ∨
      y = 2 * a + 2 * c + 2 * d)
    (f3 : (x = -(2 * a + 2 * b) ∨ x = -(2 * a + 2 * d) ∨ x = -(2 * b + 2 * d)) ∨
      y = 2 * a + 2 * b + 2 * d)
    (f4 : (x = -(2 * a + 2 * b) ∨ x = -(2 * a + 2 * c) ∨ x = -(2 * b + 2 * c)) ∨
      y = 2 * a + 2 * b + 2 * c) :
    x = -(2 * a + 2 * d) := by
  rcases f1 with f1 | f1 <;> rcases f2 with f2 | f2 <;> rcases f3 with f3 | f3 <;>
    rcases f4 with f4 | f4 <;> omega
lemma ymid4 {a b c d o y ψ : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hrel : a + d = b + c)
    (f1 : y = 2 * c + 2 * d + o ∨ y = 2 * b + 2 * d + o ∨ y = 2 * b + 2 * c + o ∨
      y = ψ - (2 * b + 2 * c + 2 * d + o))
    (f2 : y = 2 * c + 2 * d + o ∨ y = 2 * a + 2 * d + o ∨ y = 2 * a + 2 * c + o ∨
      y = ψ - (2 * a + 2 * c + 2 * d + o))
    (f3 : y = 2 * b + 2 * d + o ∨ y = 2 * a + 2 * d + o ∨ y = 2 * a + 2 * b + o ∨
      y = ψ - (2 * a + 2 * b + 2 * d + o))
    (f4 : y = 2 * b + 2 * c + o ∨ y = 2 * a + 2 * c + o ∨ y = 2 * a + 2 * b + o ∨
      y = ψ - (2 * a + 2 * b + 2 * c + o)) :
    y = 2 * a + 2 * d + o := by
  rcases f1 with f1 | f1 | f1 | f1 <;> rcases f2 with f2 | f2 | f2 | f2 <;>
    rcases f3 with f3 | f3 | f3 | f3 <;> rcases f4 with f4 | f4 | f4 | f4 <;> omega
lemma drop3 {x y p1 p2 p3 q1 q2 q3 q4 : ℤ}
    (k : x = p1 ∨ x = p2 ∨ x = p3 ∨ y = q1 ∨ y = q2 ∨ y = q3 ∨ y = q4) (h1 : x ≠ p1) (h2 : x ≠ p2)
    (h3 : x ≠ p3) : y = q1 ∨ y = q2 ∨ y = q3 ∨ y = q4 := by
  rcases k with h | h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact absurd h h3
  · exact h
lemma sort_oo {x y q1 q2 q3 q4 q5 q6 q7 s1 s2 s3 : ℤ}
    (k : x = q1 ∨ x = q2 ∨ x = q3 ∨ x = q4 ∨ x = q5 ∨ x = q6 ∨ x = q7 ∨ y = s1 ∨ y = s2 ∨ y = s3) :
    (x = q1 ∨ x = q2 ∨ x = q3 ∨ x = q4 ∨ x = q5 ∨ x = q6 ∨ x = q7) ∨
      (y = s1 ∨ y = s2 ∨ y = s3) := by
  rcases k with h | h | h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · exact Or.inr h
lemma card_filter_shift_lt {S : Finset ℤ} (hS : S.Nonempty) {Δ : ℤ} (hΔ : Δ ≠ 0) :
    (S.filter (fun s => s + Δ ∈ S)).card < S.card := by
  rcases lt_or_gt_of_ne hΔ with h | h
  · have hm : S.min' hS ∉ S.filter (fun s => s + Δ ∈ S) := by
      intro hm
      have := min'_le S _ (mem_filter.mp hm).2
      linarith
    calc (S.filter (fun s => s + Δ ∈ S)).card ≤ (S.erase (S.min' hS)).card :=
          card_le_card (fun x hx => mem_erase.mpr ⟨by rintro rfl; exact hm hx, (mem_filter.mp hx).1⟩)
      _ < S.card := card_erase_lt_of_mem (min'_mem S hS)
  · have hm : S.max' hS ∉ S.filter (fun s => s + Δ ∈ S) := by
      intro hm
      have := le_max' S _ (mem_filter.mp hm).2
      linarith
    calc (S.filter (fun s => s + Δ ∈ S)).card ≤ (S.erase (S.max' hS)).card :=
          card_le_card (fun x hx => mem_erase.mpr ⟨by rintro rfl; exact hm hx, (mem_filter.mp hx).1⟩)
      _ < S.card := card_erase_lt_of_mem (max'_mem S hS)
def TC42 (a b c d y1 y2 x y ψ : ℤ) : Prop :=
  ∀ yy, yy = y1 ∨ yy = y2 →
    TC {2 * b, 2 * c, 2 * d, 2 * yy + 1} x y ψ ∧ TC {2 * a, 2 * c, 2 * d, 2 * yy + 1} x y ψ ∧
      TC {2 * a, 2 * b, 2 * d, 2 * yy + 1} x y ψ ∧ TC {2 * a, 2 * b, 2 * c, 2 * yy + 1} x y ψ
lemma t42_ee {a b c d y1 y2 x y ψ : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c) (hy : y1 ≠ y2) (hx : x % 2 = 0) (hy0 : y % 2 = 0)
    (h : TC42 a b c d y1 y2 x y ψ) : x = -(2 * a + 2 * d) := by
  obtain ⟨u1, u2, u3, u4⟩ := h y1 (Or.inl rfl)
  obtain ⟨v1, v2, v3, v4⟩ := h y2 (Or.inr rfl)
  have k := fun (u v w : ℤ) (huv : u < v) (hvw : v < w) (hu : TC {2 * u, 2 * v, 2 * w, 2 * y1 + 1} x y ψ)
      (hv : TC {2 * u, 2 * v, 2 * w, 2 * y2 + 1} x y ψ) =>
    sort_ee (tc_ee (p := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) hx (by omega) hu)
      (tc_ee (p := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) hx (by omega) hv) (by omega)
  exact rigid4 hab hbc hcd hrel (k b c d hbc hcd u1 v1) (k a c d (by omega) hcd u2 v2)
    (k a b d hab (by omega) u3 v3) (k a b c hab hbc u4 v4)
lemma t42_eo {a b c d y1 y2 x y ψ : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c) (hy : y1 ≠ y2) (hx : x % 2 = 0) (hy1 : y % 2 = 1)
    (h : TC42 a b c d y1 y2 x y ψ) :
    x = -(2 * a + 2 * b) ∨ x = -(2 * a + 2 * c) ∨ x = -(2 * a + 2 * d) ∨ x = -(2 * b + 2 * d) ∨
      x = -(2 * c + 2 * d) := by
  by_contra hn
  push_neg at hn
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  have mid : ∀ yy, yy = y1 ∨ yy = y2 → y = 2 * a + 2 * d + (2 * yy + 1) := by
    intro yy hyy
    obtain ⟨u1, u2, u3, u4⟩ := h yy hyy
    have e1 := drop3 (tc_eo (p := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hx (by omega) u1) (by omega) (by omega) (by omega)
    have e2 := drop3 (tc_eo (p := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hx (by omega) u2) (by omega) (by omega) (by omega)
    have e3 := drop3 (tc_eo (p := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hx (by omega) u3) (by omega) (by omega) (by omega)
    have e4 := drop3 (tc_eo (p := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hx (by omega) u4) (by omega) (by omega) (by omega)
    exact ymid4 hab hbc hcd hrel e1 e2 e3 e4
  have m1 := mid y1 (Or.inl rfl)
  have m2 := mid y2 (Or.inr rfl)
  omega
lemma card_le_five' (a b c d e : ℤ) : ({a, b, c, d, e} : Finset ℤ).card ≤ 5 := by
  have : ({a, b, c, d, e} : Finset ℤ) = [a, b, c, d, e].toFinset := by simp
  rw [this]; exact List.toFinset_card_le _
def Po42 (b c d o : ℤ) : Finset ℤ :=
  {-(2 * b + o), -(2 * c + o), -(2 * d + o), 2 * b - 2 * c - 2 * d - o, 2 * c - 2 * b - 2 * d - o,
    2 * d - 2 * b - 2 * c - o, o - 2 * b - 2 * c - 2 * d}
lemma card_Po42 (b c d o : ℤ) : (Po42 b c d o).card ≤ 7 := card_le_seven' _ _ _ _ _ _ _
lemma t42_oo {a b c d y1 y2 x y ψ : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hx : x % 2 = 1) (hy1 : y % 2 = 1) (hψ : ψ % 2 = 1) (h : TC42 a b c d y1 y2 x y ψ) :
    x ∈ Po42 b c d (2 * y1 + 1) ∨
      y ∈ ({2 * c + 2 * d + (2 * y1 + 1), 2 * b + 2 * d + (2 * y1 + 1),
        2 * b + 2 * c + (2 * y1 + 1)} : Finset ℤ) := by
  have k := tc_oo (p := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hx (by omega) (by omega) (h y1 (Or.inl rfl)).1
  simp only [Po42, mem_insert, mem_singleton]
  exact sort_oo k
lemma t42_oe {a b c d y1 y2 x y ψ : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hx : x % 2 = 1) (hy0 : y % 2 = 0) (hψ : ψ % 2 = 0) (h : TC42 a b c d y1 y2 x y ψ) :
    x ∈ Po42 b c d (2 * y1 + 1) ∨ y ∈ ({2 * b + 2 * c + 2 * d} : Finset ℤ) := by
  have k := tc_oe (p := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hx (by omega) (by omega) (h y1 (Or.inl rfl)).1
  simp only [Po42, mem_insert, mem_singleton]
  exact sort_oe k
lemma jcount42o {a b c d y1 y2 : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c) (hy : y1 ≠ y2) {T D : Finset ℤ} {δ ψ : ℤ} (hδ : δ % 2 = 1)
    (hψ : ψ % 2 = 0) (hT : ∀ t ∈ T, ∀ d' ∈ D, TC42 a b c d y1 y2 (t + d') (t - d' - δ) ψ)
    (hD : D.card = 4) : T.card ≤ 8 := by
  have he : ∀ t ∈ T, ∀ d' ∈ D, (t + d') % 2 = 0 →
      t + d' ∈ ({-(2 * a + 2 * b), -(2 * a + 2 * c), -(2 * a + 2 * d), -(2 * b + 2 * d),
        -(2 * c + 2 * d)} : Finset ℤ) ∨ t - d' - δ ∈ (∅ : Finset ℤ) := by
    intro t ht d' hd hp
    left
    simp only [mem_insert, mem_singleton]
    exact t42_eo hab hbc hcd hrel hy hp (by omega) (hT t ht d' hd)
  have ho : ∀ t ∈ T, ∀ d' ∈ D, (t + d') % 2 = 1 →
      t + d' ∈ Po42 b c d (2 * y1 + 1) ∨ t - d' - δ ∈ ({2 * b + 2 * c + 2 * d} : Finset ℤ) :=
    fun t ht d' hd hp => t42_oe hab hbc hcd hp (by omega) hψ (hT t ht d' hd)
  obtain ⟨te, tod, de, dod, e1, e2, k1, k2, k3, k4⟩ := trans_parity_exc he ho
  have c1 : ({-(2 * a + 2 * b), -(2 * a + 2 * c), -(2 * a + 2 * d), -(2 * b + 2 * d),
      -(2 * c + 2 * d)} : Finset ℤ).card ≤ 5 := card_le_five' _ _ _ _ _
  have c2 := card_Po42 b c d (2 * y1 + 1)
  simp only [card_empty, card_singleton] at k1 k2 k3 k4
  omega
lemma jcount42e {a b c d y1 y2 : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c) (hy : y1 ≠ y2) {T D : Finset ℤ} {δ ψ : ℤ} (hδ : δ % 2 = 0)
    (hψ : ψ % 2 = 1) (hT : ∀ t ∈ T, ∀ d' ∈ D, TC42 a b c d y1 y2 (t + d') (t - d' - δ) ψ)
    (hD : D.card = 4) : T.card ≤ 10 := by
  have he : ∀ t ∈ T, ∀ d' ∈ D, (t + d') % 2 = 0 →
      t + d' ∈ ({-(2 * a + 2 * d)} : Finset ℤ) ∨ t - d' - δ ∈ (∅ : Finset ℤ) := by
    intro t ht d' hd hp
    left
    rw [mem_singleton]
    exact t42_ee hab hbc hcd hrel hy hp (by omega) (hT t ht d' hd)
  have ho : ∀ t ∈ T, ∀ d' ∈ D, (t + d') % 2 = 1 →
      t + d' ∈ Po42 b c d (2 * y1 + 1) ∨
        t - d' - δ ∈ ({2 * c + 2 * d + (2 * y1 + 1), 2 * b + 2 * d + (2 * y1 + 1),
          2 * b + 2 * c + (2 * y1 + 1)} : Finset ℤ) :=
    fun t ht d' hd hp => t42_oo hab hbc hcd hp (by omega) hψ (hT t ht d' hd)
  obtain ⟨te, tod, de, dod, e1, e2, k1, k2, k3, k4⟩ := trans_parity_exc he ho
  have c2 := card_Po42 b c d (2 * y1 + 1)
  have c3 := card_le_three' (2 * c + 2 * d + (2 * y1 + 1)) (2 * b + 2 * d + (2 * y1 + 1))
    (2 * b + 2 * c + (2 * y1 + 1))
  simp only [card_empty, card_singleton] at k1 k2 k3 k4
  omega
lemma jcount42s {a b c d y1 y2 : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hrel : a + d = b + c) (hy : y1 ≠ y2) {T D : Finset ℤ} {δ1 ψ1 δ2 ψ2 : ℤ} (hδ1 : δ1 % 2 = 0)
    (hδ2 : δ2 % 2 = 0) (hδ : δ1 ≠ δ2) (hψ1 : ψ1 % 2 = 1) (hψ2 : ψ2 % 2 = 1)
    (hT1 : ∀ t ∈ T, ∀ d' ∈ D, TC42 a b c d y1 y2 (t + d') (t - d' - δ1) ψ1)
    (hT2 : ∀ t ∈ T, ∀ d' ∈ D, TC42 a b c d y1 y2 (t + d') (t - d' - δ2) ψ2)
    (hD : D.card = 4) : T.card ≤ 8 := by
  set So : Finset ℤ := {2 * c + 2 * d + (2 * y1 + 1), 2 * b + 2 * d + (2 * y1 + 1),
    2 * b + 2 * c + (2 * y1 + 1)} with hSo
  have he : ∀ t ∈ T, ∀ d' ∈ D, (t + d') % 2 = 0 →
      t + d' ∈ ({-(2 * a + 2 * d)} : Finset ℤ) ∨ t - d' - δ1 ∈ (∅ : Finset ℤ) := by
    intro t ht d' hd hp
    left
    rw [mem_singleton]
    exact t42_ee hab hbc hcd hrel hy hp (by omega) (hT1 t ht d' hd)
  have ho : ∀ t ∈ T, ∀ d' ∈ D, (t + d') % 2 = 1 →
      t + d' ∈ Po42 b c d (2 * y1 + 1) ∨
        t - d' - δ1 ∈ So.filter (fun s => s + (δ1 - δ2) ∈ So) := by
    intro t ht d' hd hp
    rcases t42_oo hab hbc hcd hp (by omega) hψ1 (hT1 t ht d' hd) with h1 | h1
    · exact Or.inl h1
    rcases t42_oo hab hbc hcd hp (by omega) hψ2 (hT2 t ht d' hd) with h2 | h2
    · exact Or.inl h2
    right
    refine mem_filter.mpr ⟨h1, ?_⟩
    rwa [show t - d' - δ1 + (δ1 - δ2) = t - d' - δ2 by omega]
  obtain ⟨te, tod, de, dod, e1, e2, k1, k2, k3, k4⟩ := trans_parity_exc he ho
  have c2 := card_Po42 b c d (2 * y1 + 1)
  have c3 : So.card ≤ 3 := card_le_three' _ _ _
  have c4 := card_filter_shift_lt (S := So) ⟨_, mem_insert_self _ _⟩ (Δ := δ1 - δ2) (by omega)
  simp only [card_empty, card_singleton] at k1 k2 k3 k4
  omega
theorem jfull {C O T D Cs : Finset ℤ} (eC : ∀ z ∈ C, z % 2 = 0) (oO : ∀ z ∈ O, z % 2 = 1)
    (fC : Free 4 C) (hle : O.card ≤ C.card) (h6 : 6 ≤ C.card + O.card) (h7 : C.card + O.card ≤ 7)
    (cC : C.card ≤ 4) {δf ψf : ℤ → ℤ} (hψ : ∀ c ∈ Cs, (ψf c + δf c) % 2 = 1)
    (hδ : ∀ c ∈ Cs, ∀ c' ∈ Cs, δf c = δf c' → c = c')
    (hT : ∀ t ∈ T, ∀ d ∈ D, ∀ c ∈ Cs, ∀ H ⊆ C ∪ O, H.card = 4 → Aff H →
      TC H (t + d) (t - d - δf c) (ψf c))
    (hCs : Cs.Nonempty) (hk : Cs.card ≤ 4) (hD : D.card = 3 ∨ D.card = 4)
    (hD4 : C.card + O.card = 6 → D.card = 4) :
    (C.card + O.card = 6 → T.card + Cs.card ≤ 12) ∧
      (C.card + O.card = 7 → T.card + 2 * D.card ≤ 16) := by
  obtain ⟨c0, hc0⟩ := hCs
  have j33 : ∀ a1 a2 a3 b1 b2 b3 : ℤ, a1 < a2 → a2 < a3 → b1 < b2 → b2 < b3 →
      2 * a1 ∈ C → 2 * a2 ∈ C → 2 * a3 ∈ C → 2 * b1 + 1 ∈ O → 2 * b2 + 1 ∈ O →
      2 * b3 + 1 ∈ O → T.card + 2 * D.card ≤ 16 := by
    intro a1 a2 a3 b1 b2 b3 h12 h23 g12 g23 m1 m2 m3 n1 n2 n3
    refine jcount33 (a1 := a1) (a2 := a2) (a3 := a3) (b1 := b1) (b2 := b2) (b3 := b3) (T := T)
      (D := D) (δ := δf c0) (ψ := ψf c0) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (hψ c0 hc0) (fun t ht d hd b hb => ?_) (fun t ht d hd a ha => ?_) hD
    · have hbO : 2 * b + 1 ∈ O := by rcases hb with rfl | rfl | rfl <;> assumption
      refine hT t ht d hd c0 hc0 _ (fun x hx => ?_) (card_four_of (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega))
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_union_left _ m1
      · exact mem_union_left _ m2
      · exact mem_union_left _ m3
      · exact mem_union_right _ hbO
    · have haC : 2 * a ∈ C := by rcases ha with rfl | rfl | rfl <;> assumption
      refine hT t ht d hd c0 hc0 _ (fun x hx => ?_) (card_four_of (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)) (aff_oooe (by omega) (by omega) (by omega))
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_union_right _ n1
      · exact mem_union_right _ n2
      · exact mem_union_right _ n3
      · exact mem_union_left _ haC
  rcases (show (C.card = 3 ∧ O.card = 3) ∨ (C.card = 4 ∧ O.card = 2) ∨
      (C.card = 4 ∧ O.card = 3) by omega) with ⟨hC, hO⟩ | ⟨hC, hO⟩ | ⟨hC, hO⟩
  · obtain ⟨a1, a2, a3, h12, h23, rfl⟩ := even_three eC hC
    obtain ⟨b1, b2, b3, g12, g23, rfl⟩ := odd_three oO hO
    have := j33 a1 a2 a3 b1 b2 b3 h12 h23 g12 g23 (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)
    refine ⟨fun h => ?_, fun h => by omega⟩
    have := hD4 h
    omega
  · obtain ⟨e1, e2, e3, e4, h12, h23, h34, rfl⟩ := even_four eC hC
    have hrel : e1 + e4 = e2 + e3 := by
      by_contra hne
      exact fC _ (subset_refl _) hC ((aff_four_iff (by omega) (by omega) (by omega)).mpr
        (by omega))
    obtain ⟨y1, y2, hy, hy1, hy2⟩ := odd_two oO (by omega)
    have hD' := hD4 (by omega)
    have h42 : ∀ c ∈ Cs, ∀ t ∈ T, ∀ d' ∈ D,
        TC42 e1 e2 e3 e4 y1 y2 (t + d') (t - d' - δf c) (ψf c) := by
      intro c hc t ht d' hd yy hyy
      have hyO : 2 * yy + 1 ∈ O := by rcases hyy with rfl | rfl <;> assumption
      have tri : ∀ u v w : ℤ, u < v → v < w → 2 * u ∈ ({2 * e1, 2 * e2, 2 * e3, 2 * e4} : Finset ℤ) →
          2 * v ∈ ({2 * e1, 2 * e2, 2 * e3, 2 * e4} : Finset ℤ) →
          2 * w ∈ ({2 * e1, 2 * e2, 2 * e3, 2 * e4} : Finset ℤ) →
          TC {2 * u, 2 * v, 2 * w, 2 * yy + 1} (t + d') (t - d' - δf c) (ψf c) := by
        intro u v w huv hvw mu mv mw
        refine hT t ht d' hd c hc _ (fun x hx => ?_) (card_four_of (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)) (aff_eeeo (by omega) (by omega) (by omega))
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact mem_union_left _ mu
        · exact mem_union_left _ mv
        · exact mem_union_left _ mw
        · exact mem_union_right _ hyO
      exact ⟨tri e2 e3 e4 h23 h34 (by simp) (by simp) (by simp),
        tri e1 e3 e4 (by omega) h34 (by simp) (by simp) (by simp),
        tri e1 e2 e4 h12 (by omega) (by simp) (by simp) (by simp),
        tri e1 e2 e3 h12 h23 (by simp) (by simp) (by simp)⟩
    refine ⟨fun _ => ?_, fun h => by omega⟩
    by_cases hodd : ∃ c ∈ Cs, δf c % 2 = 1
    · obtain ⟨c, hc, hδc⟩ := hodd
      have := jcount42o h12 h23 h34 hrel hy hδc (by have := hψ c hc; omega) (h42 c hc) hD'
      omega
    · push_neg at hodd
      by_cases hk2 : Cs.card ≤ 2
      · have := jcount42e h12 h23 h34 hrel hy (by have := hodd c0 hc0; omega)
          (by have := hψ c0 hc0; have := hodd c0 hc0; omega) (h42 c0 hc0) hD'
        omega
      · obtain ⟨c, hc, c', hc', hne⟩ := one_lt_card.mp (by omega : 1 < Cs.card)
        have := jcount42s h12 h23 h34 hrel hy (by have := hodd c hc; omega)
          (by have := hodd c' hc'; omega) (fun he => hne (hδ c hc c' hc' he))
          (by have := hψ c hc; have := hodd c hc; omega)
          (by have := hψ c' hc'; have := hodd c' hc'; omega) (h42 c hc) (h42 c' hc') hD'
        omega
  · obtain ⟨e1, e2, e3, e4, h12, h23, h34, rfl⟩ := even_four eC hC
    obtain ⟨b1, b2, b3, g12, g23, rfl⟩ := odd_three oO hO
    have := j33 e1 e2 e3 b1 b2 b3 h12 h23 g12 g23 (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)
    exact ⟨fun h => by omega, fun _ => this⟩
set_option maxHeartbeats 1000000 in
theorem eside_t3U {A B Q Cs : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (fA : Free 5 A)
    (hA6 : 6 ≤ A.card) (oB : ∀ x ∈ B, x % 2 = 1) (hB3 : 3 ≤ B.card) (hB4 : B.card ≤ 4)
    (h10 : 10 ≤ A.card + B.card) (hCs : Cs.Nonempty) (hk : Cs.card ≤ 5)
    (hQ : ∀ w ∈ Q, ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B, ∀ c ∈ Cs,
      w - b = -H.sum id ∨ Form H (-2) (w + b) ∨ Form H 3 (w - c - b)) :
    (A.card = 6 → Q.card + Cs.card ≤ 12) ∧ (A.card = 7 → Q.card + B.card + Cs.card ≤ 17) := by
  have cA := card_le_seven_of_free5 fA
  obtain ⟨c0, hc0⟩ := hCs
  by_cases h5 : Cs.card = 5
  · have hQe : ∀ w ∈ Q, ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
        w - b = -H.sum id ∨ Form H (-2) (w + b) := by
      intro w hw H hH hHc hHa b hb
      by_contra hn
      push_neg at hn
      have := card_le_four_of_form3 hHc (V := Cs.image (fun c => w - c - b)) (fun v hv => by
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
        rcases hQ w hw H hH hHc hHa b hb c hc with h | h | h
        · exact absurd h hn.1
        · exact absurd h hn.2
        · exact h)
      rw [card_image_of_injective _ (fun x y hxy => by simpa using hxy)] at this
      omega
    have := eside eA fA (by omega) oB (by omega) (by omega) hQe
    exact ⟨fun h6 => by have := this.2 (by omega); omega, fun h7 => by omega⟩
  have hk4 : Cs.card ≤ 4 := by omega
  obtain ⟨C, O, r2, q2, hq2, eC, oO, hCne, hOne, hle, hcard, hACO, hfree⟩ :=
    normal_form (by omega : 2 ≤ A.card)
  obtain ⟨fC, fO⟩ := hfree 4 fA
  have cC := card_le_four_of_free4 fC
  have hq0 : q2 ≠ 0 := hq2.ne'
  obtain ⟨x0, hx0⟩ := hCne
  obtain ⟨y0, hy0⟩ := hOne
  have hx0A : aff r2 q2 x0 ∈ A := by
    rw [hACO]; exact mem_image_of_mem (aff r2 q2) (mem_union_left _ hx0)
  have hy0A : aff r2 q2 y0 ∈ A := by
    rw [hACO]; exact mem_image_of_mem (aff r2 q2) (mem_union_right _ hy0)
  obtain ⟨k, hk'⟩ : ∃ k, x0 = 2 * k := ⟨x0 / 2, by have := eC x0 hx0; omega⟩
  obtain ⟨j, hj⟩ : ∃ j, y0 = 2 * j + 1 := ⟨y0 / 2, by have := oO y0 hy0; omega⟩
  have e1 := eA _ hx0A
  have e2 := eA _ hy0A
  simp only [aff] at e1 e2
  rw [hk', show q2 * (2 * k) = 2 * (q2 * k) by ring] at e1
  rw [hj, show q2 * (2 * j + 1) = q2 + 2 * (q2 * j) by ring] at e2
  have hr2 : r2 % 2 = 0 := by omega
  have hq2e : q2 % 2 = 0 := by omega
  have lift : ∀ H ⊆ A, H.card = 4 → Aff H →
      ∃ H' ⊆ C ∪ O, H'.card = 4 ∧ Aff H' ∧ H = H'.image (aff r2 q2) := by
    intro H hH hHc hHa
    obtain ⟨H', hH', rfl⟩ := subset_image_aff (hACO ▸ hH)
    exact ⟨H', hH', by rwa [card_image_aff hq0] at hHc, (aff_image_aff_iff hq0).mp hHa, rfl⟩
  have dv1 : ∀ H ⊆ A, H.card = 4 → Aff H → q2 ∣ H.sum id - 4 * r2 := by
    intro H hH hHc hHa
    obtain ⟨H', -, hH'c, -, rfl⟩ := lift H hH hHc hHa
    rw [sum_image_aff hq0, hH'c]
    exact ⟨H'.sum id, by push_cast; ring⟩
  have dv2 : ∀ H ⊆ A, H.card = 4 → Aff H → ∀ v, Form H (-2) v → q2 ∣ v + 2 * r2 := by
    intro H hH hHc hHa v hv
    obtain ⟨H', -, -, -, rfl⟩ := lift H hH hHc hHa
    obtain ⟨z, hz, -⟩ := (form_image_aff hq0).mp hv
    exact ⟨z, by rw [hz]; ring⟩
  have dv3 : ∀ H ⊆ A, H.card = 4 → Aff H → ∀ v, Form H 3 v → q2 ∣ v - 3 * r2 := by
    intro H hH hHc hHa v hv
    obtain ⟨H', -, -, -, rfl⟩ := lift H hH hHc hHa
    obtain ⟨z, hz, -⟩ := (form_image_aff hq0).mp hv
    exact ⟨z, by rw [hz]; ring⟩
  have R : ∀ w ∈ Q, ∀ b ∈ B, ¬ q2 ∣ w + b + 2 * r2 →
      q2 ∣ w - b + 4 * r2 ∧ (∀ c ∈ Cs, q2 ∣ c + 7 * r2) ∧
        ∀ c ∈ Cs, ∀ H ⊆ A, H.card = 4 → Aff H → Form H 3 (w - c - b) ∨ H.sum id = b - w := by
    intro w hw b hb hn
    have alt : ∀ c ∈ Cs, ∀ H ⊆ A, H.card = 4 → Aff H →
        w - b = -H.sum id ∨ Form H 3 (w - c - b) := by
      intro c hc H hH hHc hHa
      rcases hQ w hw H hH hHc hHa b hb c hc with h | h | h
      · exact Or.inl h
      · exact absurd (dv2 H hH hHc hHa _ h) hn
      · exact Or.inr h
    have d1 : q2 ∣ w - b + 4 * r2 := by
      by_contra hd1
      refine K1 fA (by omega) (v := w - c0 - b) (fun H hH hHc hHa => ?_)
      rcases alt c0 hc0 H hH hHc hHa with h | h
      · exfalso
        apply hd1
        have := dv1 H hH hHc hHa
        rw [show w - b + 4 * r2 = -(H.sum id - 4 * r2) by linarith]
        exact (dvd_neg).mpr this
      · exact h
    refine ⟨d1, fun c hc => ?_, fun c hc H hH hHc hHa => ?_⟩
    · have d3 : q2 ∣ w - c - b - 3 * r2 := by
        by_contra hd3
        obtain ⟨H1, hH1, H2, hH2, hH1c, hH2c, hH1a, hH2a, hne⟩ :=
          exists_two_aff_four (by omega : 5 ≤ A.card)
        have f1 := (alt c hc H1 hH1 hH1c hH1a).resolve_right
          (fun h => hd3 (dv3 H1 hH1 hH1c hH1a _ h))
        have f2 := (alt c hc H2 hH2 hH2c hH2a).resolve_right
          (fun h => hd3 (dv3 H2 hH2 hH2c hH2a _ h))
        exact hne (by linarith)
      have := dvd_sub d1 d3
      rwa [show w - b + 4 * r2 - (w - c - b - 3 * r2) = c + 7 * r2 by ring] at this
    · rcases alt c hc H hH hHc hHa with h | h
      · right; linarith
      · left; exact h
  have kx : ∀ b ∈ B, (Q.filter (fun w => ¬ q2 ∣ w + b + 2 * r2)).card ≤ 2 ∧
      (A.card = 7 → (Q.filter (fun w => ¬ q2 ∣ w + b + 2 * r2)).card = 0) := by
    intro b hb
    have := K1x fA hA6 (Q := (Q.filter (fun w => ¬ q2 ∣ w + b + 2 * r2)).image
      (fun w => w - c0 - b)) (fun v hv => by
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
        obtain ⟨hwQ, hwn⟩ := mem_filter.mp hw
        exact ⟨b - w, (R w hwQ b hb hwn).2.2 c0 hc0⟩)
    rwa [card_image_of_injective _ (fun x y hxy => by simpa using hxy)] at this
  obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < B.card)
  by_cases hcls : ∀ b ∈ B, q2 ∣ b - b1
  swap
  ·
    push_neg at hcls
    obtain ⟨b2, hb2, hn12⟩ := hcls
    have hcov : Q ⊆ Q.filter (fun w => ¬ q2 ∣ w + b1 + 2 * r2) ∪
        Q.filter (fun w => ¬ q2 ∣ w + b2 + 2 * r2) := by
      intro w hw
      by_cases h1 : q2 ∣ w + b1 + 2 * r2
      · refine mem_union_right _ (mem_filter.mpr ⟨hw, fun h2 => hn12 ?_⟩)
        have := dvd_sub h2 h1
        rwa [show w + b2 + 2 * r2 - (w + b1 + 2 * r2) = b2 - b1 by ring] at this
      · exact mem_union_left _ (mem_filter.mpr ⟨hw, h1⟩)
    have c1 := (card_le_card hcov).trans (card_union_le _ _)
    obtain ⟨k1, k1'⟩ := kx b1 hb1
    obtain ⟨k2, k2'⟩ := kx b2 hb2
    exact ⟨fun _ => by omega, fun h7 => by have := k1' h7; have := k2' h7; omega⟩
  have hD2 : ∀ w, q2 ∣ w + b1 + 2 * r2 → ∀ b ∈ B, q2 ∣ w + b + 2 * r2 := by
    intro w h b hb
    have := dvd_add h (hcls b hb)
    rwa [show w + b1 + 2 * r2 + (b - b1) = w + b + 2 * r2 by ring] at this
  have hsplit := card_filter_add_card_filter_not (s := Q) (fun w => q2 ∣ w + b1 + 2 * r2)
  obtain ⟨kn, kn'⟩ := kx b1 hb1
  by_cases hP3 : ∀ c ∈ Cs, q2 ∣ 2 * b1 + c + 5 * r2
  swap
  ·
    push_neg at hP3
    obtain ⟨c1, hc1, hn3⟩ := hP3
    have hQ2e : ∀ w ∈ Q.filter (fun w => q2 ∣ w + b1 + 2 * r2), ∀ H ⊆ A, H.card = 4 → Aff H →
        ∀ b ∈ B, w - b = -H.sum id ∨ Form H (-2) (w + b) := by
      intro w hw H hH hHc hHa b hb
      obtain ⟨hwQ, hw2⟩ := mem_filter.mp hw
      rcases hQ w hwQ H hH hHc hHa b hb c1 hc1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        apply hn3
        have d3 := dv3 H hH hHc hHa _ h
        have d2 := hD2 w hw2 b hb
        have := dvd_sub (dvd_sub d2 d3) (dvd_mul_of_dvd_right (hcls b hb) 2)
        rwa [show w + b + 2 * r2 - (w - c1 - b - 3 * r2) - 2 * (b - b1) = 2 * b1 + c1 + 5 * r2 by
          ring] at this
    have := eside eA fA (by omega) oB (by omega) (by omega) hQ2e
    exact ⟨fun h6 => by have := this.2 (by omega); omega,
      fun h7 => by have := kn' h7; omega⟩
  have hQn : (Q.filter (fun w => ¬ q2 ∣ w + b1 + 2 * r2)).card = 0 := by
    rw [card_eq_zero]
    refine eq_empty_of_forall_notMem (fun w hw => ?_)
    obtain ⟨hwQ, hwn⟩ := mem_filter.mp hw
    obtain ⟨d1, d7, -⟩ := R w hwQ b1 hb1 hwn
    apply hwn
    have := dvd_add d1 (dvd_sub (hP3 c0 hc0) (d7 c0 hc0))
    rwa [show w - b1 + 4 * r2 + (2 * b1 + c0 + 5 * r2 - (c0 + 7 * r2)) = w + b1 + 2 * r2 by
      ring] at this
  classical
  set Q2 := Q.filter (fun w => q2 ∣ w + b1 + 2 * r2) with hQ2def
  let δf : ℤ → ℤ := fun c => (2 * b1 + c + 5 * r2) / q2
  let ψf : ℤ → ℤ := fun c =>
    if q2 ∣ 2 * (b1 - r2) then (-(c + 7 * r2)) / q2 else (2 * b1 + c + 5 * r2) / q2 + 1
  have hdiv : ∀ x : ℤ, q2 ∣ x → q2 * (x / q2) = x := fun x hx => Int.mul_ediv_cancel' hx
  have hδq : ∀ c ∈ Cs, q2 * δf c = 2 * b1 + c + 5 * r2 := fun c hc => hdiv _ (hP3 c hc)
  have hψq : q2 ∣ 2 * (b1 - r2) → ∀ c ∈ Cs, q2 * ψf c = -(c + 7 * r2) := by
    intro hP1 c hc
    simp only [ψf, if_pos hP1]
    apply hdiv
    have := dvd_sub (hP3 c hc) hP1
    rw [dvd_neg]
    rwa [show 2 * b1 + c + 5 * r2 - 2 * (b1 - r2) = c + 7 * r2 by ring] at this
  have hψ : ∀ c ∈ Cs, (ψf c + δf c) % 2 = 1 := by
    intro c hc
    by_cases hP1 : q2 ∣ 2 * (b1 - r2)
    · have hs : q2 * (ψf c + δf c) = 2 * (b1 - r2) := by
        rw [mul_add, hψq hP1 c hc, hδq c hc]; ring
      by_contra hpar
      obtain ⟨m, hm⟩ : ∃ m, ψf c + δf c = 2 * m := ⟨(ψf c + δf c) / 2, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, q2 = 2 * n := ⟨q2 / 2, by omega⟩
      rw [hm, hn] at hs
      have h2 : b1 - r2 = 2 * (n * m) := by linarith
      have h3 : (b1 - r2) % 2 = 0 := by rw [h2]; exact Int.mul_emod_right 2 (n * m)
      have := oB b1 hb1
      omega
    · simp only [ψf, if_neg hP1, δf]
      omega
  have hδinj : ∀ c ∈ Cs, ∀ c' ∈ Cs, δf c = δf c' → c = c' := by
    intro c hc c' hc' he
    have h1 := hδq c hc
    have h2 := hδq c' hc'
    rw [he] at h1
    linarith
  set T := Q2.image (fun w => (w + b1 + 2 * r2) / q2) with hTdef
  set D' := B.image (fun b => (b - b1) / q2) with hD'def
  have hTc : T.card = Q2.card := by
    refine card_image_of_injOn (fun w hw w' hw' he => ?_)
    have h1 := hdiv _ (mem_filter.mp hw).2
    have h2 := hdiv _ (mem_filter.mp hw').2
    rw [he] at h1
    linarith
  have hDc : D'.card = B.card := by
    refine card_image_of_injOn (fun b hb b' hb' he => ?_)
    have h1 := hdiv _ (hcls b hb)
    have h2 := hdiv _ (hcls b' hb')
    rw [he] at h1
    linarith
  have hT : ∀ t ∈ T, ∀ d ∈ D', ∀ c ∈ Cs, ∀ H ⊆ C ∪ O, H.card = 4 → Aff H →
      TC H (t + d) (t - d - δf c) (ψf c) := by
    intro t ht d hd c hc H' hH' hH'c hH'a
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    obtain ⟨hwQ, hw2⟩ := mem_filter.mp hw
    have hHA : H'.image (aff r2 q2) ⊆ A := by rw [hACO]; exact image_subset_image hH'
    have hHc : (H'.image (aff r2 q2)).card = 4 := by rw [card_image_aff hq0, hH'c]
    have hHa : Aff (H'.image (aff r2 q2)) := (aff_image_aff_iff hq0).mpr hH'a
    have ht' := hdiv _ hw2
    have hd' := hdiv _ (hcls b hb)
    have hδ' := hδq c hc
    rcases hQ w hwQ _ hHA hHc hHa b hb c hc with h | h | h
    ·
      have hs := sum_image_aff (r := r2) hq0 H'
      rw [hH'c] at hs
      push_cast at hs
      have hP1' : q2 * ((w + b1 + 2 * r2) / q2 + H'.sum id - (b - b1) / q2) = 2 * (b1 - r2) := by
        rw [mul_sub, mul_add, ht', hd']; linarith
      have hP1 : q2 ∣ 2 * (b1 - r2) := ⟨_, hP1'.symm⟩
      right; right
      apply mul_left_cancel₀ hq0
      rw [mul_sub, mul_sub, mul_sub, ht', hd', hδ', hψq hP1 c hc]
      linarith
    · left
      obtain ⟨z, hz, hf⟩ := (form_image_aff hq0).mp h
      have : z = (w + b1 + 2 * r2) / q2 + (b - b1) / q2 :=
        mul_left_cancel₀ hq0 (by rw [mul_add, ht', hd']; linarith)
      rwa [this] at hf
    · right; left
      obtain ⟨z, hz, hf⟩ := (form_image_aff hq0).mp h
      have : z = (w + b1 + 2 * r2) / q2 - (b - b1) / q2 - δf c :=
        mul_left_cancel₀ hq0 (by rw [mul_sub, mul_sub, ht', hd', hδ']; linarith)
      rwa [this] at hf
  have J := jfull eC oO fC hle (by omega) (by omega) cC hψ hδinj hT ⟨c0, hc0⟩ hk4
    (by omega) (fun h => by omega)
  rw [hTc, hDc] at J
  constructor
  · intro h6
    have := J.1 (by omega)
    omega
  · intro h7
    have := J.2 (by omega)
    omega
set_option maxHeartbeats 2000000 in
theorem omZ {A B Q Cs : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (oB : ∀ x ∈ B, x % 2 = 1)
    (fA : Free 5 A) (fB : Free 5 B) (hle : B.card ≤ A.card) (hBne : B.Nonempty)
    (h10 : 10 ≤ A.card + B.card) (hCs : Cs.Nonempty) (hk : Cs.card ≤ 5)
    (hQ' : ∀ c ∈ Cs, ∀ w ∈ Q, ∀ G ⊆ A ∪ B, G.card = 5 → Aff G →
      Form G (-3) w ∨ Form G 4 (w - c)) :
    Q.card + A.card + B.card + Cs.card ≤ 24 := by
  have cA := card_le_seven_of_free5 fA
  have cB := card_le_seven_of_free5 fB
  obtain ⟨b0, hb0⟩ := hBne
  obtain ⟨a0, ha0⟩ : A.Nonempty := card_pos.mp (by omega)
  have hparA : ∀ H ⊆ A, ∀ x ∈ H, x % 2 = 0 % 2 := fun H hH x hx => by
    have := eA x (hH hx); omega
  have hparB : ∀ H ⊆ B, ∀ x ∈ H, x % 2 = 1 % 2 := fun H hH x hx => by
    have := oB x (hH hx); omega
  obtain ⟨c, hcCs, hcpar⟩ : ∃ c ∈ Cs, c % 2 = 1 ∨ ∀ c' ∈ Cs, c' % 2 = 0 := by
    by_cases hodd : ∃ c ∈ Cs, c % 2 = 1
    · obtain ⟨c, hc, h⟩ := hodd
      exact ⟨c, hc, Or.inl h⟩
    · push_neg at hodd
      obtain ⟨c, hc⟩ := hCs
      exact ⟨c, hc, Or.inr (fun c' hc' => by have := hodd c' hc'; omega)⟩
  have hQ := hQ' c hcCs
  have treeA' : ∀ c' ∈ Cs, ∀ w ∈ Q, ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      Form H (-3) w ∨ Form H (-4) (w - b) ∨ Form H (-2) (w + b) ∨ Form H 4 (w - c') ∨
        Form H 3 (w - c' - b) := by
    intro c' hc' w hw H hH hHc hHa b hb
    obtain ⟨hbH, hGa⟩ := aff_insert_parity (a := b) (hparA H hH) (by have := oB b hb; omega) hHa
    rcases hQ' c' hc' w hw (insert b H)
      (insert_subset (mem_union_right _ hb) (hH.trans subset_union_left))
      (by rw [card_insert_of_notMem hbH, hHc]) hGa with hf | hf
    · rcases (form_insert hbH).mp hf with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
      · exact Or.inr (Or.inr (Or.inl (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h)))
    · rcases (form_insert hbH).mp hf with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [show (3 : ℤ) = 4 - 1 by norm_num]; exact h))))
      · have := form_card_le h; rw [hHc] at this; norm_num at this
  have treeA := treeA' c hcCs
  have treeB : ∀ w ∈ Q, ∀ H ⊆ B, H.card = 4 → Aff H → ∀ a ∈ A,
      Form H (-3) w ∨ Form H (-4) (w - a) ∨ Form H (-2) (w + a) ∨ Form H 4 (w - c) ∨
        Form H 3 (w - c - a) := by
    intro w hw H hH hHc hHa a ha
    obtain ⟨haH, hGa⟩ := aff_insert_parity (a := a) (hparB H hH) (by have := eA a ha; omega) hHa
    rcases hQ w hw (insert a H)
      (insert_subset (mem_union_left _ ha) (hH.trans subset_union_right))
      (by rw [card_insert_of_notMem haH, hHc]) hGa with hf | hf
    · rcases (form_insert haH).mp hf with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
      · exact Or.inr (Or.inr (Or.inl (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h)))
    · rcases (form_insert haH).mp hf with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [show (3 : ℤ) = 4 - 1 by norm_num]; exact h))))
      · have := form_card_le h; rw [hHc] at this; norm_num at this
  have hQc : (Q.filter (fun w => w % 2 = 0)).card + (Q.filter (fun w => ¬ w % 2 = 0)).card =
      Q.card := card_filter_add_card_filter_not _
  have hBaff : 5 ≤ B.card ∨ (B.card = 4 ∧ Aff B) → ∃ H ⊆ B, H.card = 4 ∧ Aff H := by
    rintro (h | ⟨h, ha⟩)
    · exact exists_aff_four h
    · exact ⟨B, subset_refl _, h, ha⟩
  have sideB3 : ∀ w ∈ Q, ∀ H ⊆ B, H.card = 4 → Aff H →
      (∀ a ∈ A, Form H 3 (-w) ∨ Form H 3 (w - c - a)) → Form H 3 (-w) := by
    intro w hw H hH hHc hHa hall
    by_contra hn
    have := card_le_four_of_form3_inj hHc (C := A) (f := fun a => w - c - a)
      (fun x y hxy => by simpa using hxy) (fun a ha => (hall a ha).resolve_left hn)
    omega
  rcases Int.emod_two_eq_zero_or_one c with hc | hc
  ·
    have hQ0 : ∀ w ∈ Q.filter (fun w => w % 2 = 0), ∀ H ⊆ A, H.card = 4 → Aff H →
        Form H 3 (-w) ∨ H.sum id = w - c := by
      intro w hw H hH hHc hHa
      obtain ⟨hwQ, hwe⟩ := mem_filter.mp hw
      rcases treeA w hwQ H hH hHc hHa b0 hb0 with h | h | h | h | h
      · left; simpa using form_neg h
      · have := form_parity (hparA H hH) h; have := oB b0 hb0; omega
      · have := form_parity (hparA H hH) h; have := oB b0 hb0; omega
      · right; have := form_top (G := H) (by rw [hHc]; exact h); linarith
      · have := form_parity (hparA H hH) h; have := oB b0 hb0; omega
    have bQ0 : (Q.filter (fun w => w % 2 = 0)).card ≤ 5 ∧
        (6 ≤ A.card → (Q.filter (fun w => w % 2 = 0)).card ≤ 2) ∧
        (A.card = 7 → (Q.filter (fun w => w % 2 = 0)).card = 0) := by
      have kx : 6 ≤ A.card → (Q.filter (fun w => w % 2 = 0)).card ≤ 2 ∧
          (A.card = 7 → (Q.filter (fun w => w % 2 = 0)).card = 0) := by
        intro h6
        have := K1x fA h6 (Q := (Q.filter (fun w => w % 2 = 0)).image Neg.neg)
          (fun v hv => by
            obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
            exact ⟨w - c, fun H hH hHc hHa => hQ0 w hw H hH hHc hHa⟩)
        rwa [card_image_of_injective _ neg_injective] at this
      refine ⟨?_, fun h6 => (kx h6).1, fun h7 => (kx (by omega)).2 h7⟩
      obtain ⟨H1, hH1, hH1c, hH1a⟩ := exists_aff_four (by omega : 5 ≤ A.card)
      exact card_le_five_of_form3_or hH1c (e := c + H1.sum id) (fun v hv => by
        rcases hQ0 v hv H1 hH1 hH1c hH1a with h | h
        · exact Or.inl h
        · right; linarith)
    have hQ1B : ∀ w ∈ Q.filter (fun w => ¬ w % 2 = 0), ∀ H ⊆ B, H.card = 4 → Aff H →
        Form H 3 (-w) := by
      intro w hw H hH hHc hHa
      obtain ⟨hwQ, hwo⟩ := mem_filter.mp hw
      refine sideB3 w hwQ H hH hHc hHa (fun a ha => ?_)
      rcases treeB w hwQ H hH hHc hHa a ha with h | h | h | h | h
      · left; simpa using form_neg h
      · have := form_parity (hparB H hH) h; have := eA a ha; omega
      · have := form_parity (hparB H hH) h; have := eA a ha; omega
      · have := form_parity (hparB H hH) h; omega
      · right; exact h
    have hev : ∀ c' ∈ Cs, c' % 2 = 0 := hcpar.resolve_left (by omega)
    have hQ1A : ∀ w ∈ Q.filter (fun w => ¬ w % 2 = 0), ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
        ∀ c' ∈ Cs, w - b = -H.sum id ∨ Form H (-2) (w + b) ∨ Form H 3 (w - c' - b) := by
      intro w hw H hH hHc hHa b hb c' hc'
      obtain ⟨hwQ, hwo⟩ := mem_filter.mp hw
      have hc'e := hev c' hc'
      rcases treeA' c' hc' w hwQ H hH hHc hHa b hb with h | h | h | h | h
      · have := form_parity (hparA H hH) h; omega
      · left
        have h' := form_neg h
        have h4 : -(-4 : ℤ) = (H.card : ℤ) := by rw [hHc]; norm_num
        rw [h4] at h'
        have := form_top h'
        linarith
      · exact Or.inr (Or.inl h)
      · have := form_parity (hparA H hH) h; omega
      · exact Or.inr (Or.inr h)
    have bQ1 : (6 ≤ B.card → (Q.filter (fun w => ¬ w % 2 = 0)).card = 0) ∧
        (B.card = 5 → (Q.filter (fun w => ¬ w % 2 = 0)).card ≤ 3) ∧
        (B.card = 4 → Aff B → (Q.filter (fun w => ¬ w % 2 = 0)).card ≤ 4) := by
      refine ⟨fun h6 => ?_, fun h5 => ?_, fun h4 hBa => ?_⟩
      · by_contra hne
        obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
        exact K1 fB h6 (v := -w) (fun H hH hHc hHa => hQ1B w hw H hH hHc hHa)
      · have := K1p fB h5 (V := (Q.filter (fun w => ¬ w % 2 = 0)).image Neg.neg)
          (fun v hv H hH hHc hHa => by
            obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
            exact hQ1B w hw H hH hHc hHa)
        rwa [card_image_of_injective _ neg_injective] at this
      · have := card_le_four_of_form3 h4 (V := (Q.filter (fun w => ¬ w % 2 = 0)).image Neg.neg)
          (fun v hv => by
            obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
            exact hQ1B w hw B (subset_refl _) h4 hBa)
        rwa [card_image_of_injective _ neg_injective] at this
    obtain ⟨e5, e6, e7⟩ := bQ0
    obtain ⟨o6, o5, o4⟩ := bQ1
    rcases (show 6 ≤ B.card ∨ B.card = 5 ∨ (B.card = 4 ∧ Aff B) ∨
        (B.card ≤ 4 ∧ (B.card = 4 → ¬ Aff B)) by
        by_cases h : B.card = 4 ∧ Aff B
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases (show 6 ≤ B.card ∨ B.card = 5 ∨ B.card ≤ 4 by omega) with h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inr ⟨h1, fun h4 ha => h ⟨h4, ha⟩⟩))) with
      h | h | ⟨h, ha⟩ | ⟨h, hna⟩
    · have := o6 h; have := e6 (by omega); omega
    · have := o5 h
      rcases (show A.card = 5 ∨ A.card = 6 ∨ A.card = 7 by omega) with ha | ha | ha
      · omega
      · have := e6 (by omega); omega
      · have := e7 ha; omega
    · have := o4 h ha
      rcases (show A.card = 6 ∨ A.card = 7 by omega) with ha' | ha'
      · have := e6 (by omega); omega
      · have := e7 ha'; omega
    · have hes := eside_t3U eA fA (by omega) oB (by omega) h h10 hCs hk hQ1A
      rcases (show A.card = 6 ∨ A.card = 7 by omega) with ha' | ha'
      · have := hes.1 ha'; have := e6 (by omega); omega
      · have := hes.2 ha'; have := e7 ha'; omega
  ·
    have hQ0 : ∀ w ∈ Q.filter (fun w => w % 2 = 0), ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
        Form H 3 (-w) ∨ Form H 3 (w - c - b) := by
      intro w hw H hH hHc hHa b hb
      obtain ⟨hwQ, hwe⟩ := mem_filter.mp hw
      rcases treeA w hwQ H hH hHc hHa b hb with h | h | h | h | h
      · left; simpa using form_neg h
      · have := form_parity (hparA H hH) h; have := oB b hb; omega
      · have := form_parity (hparA H hH) h; have := oB b hb; omega
      · have := form_parity (hparA H hH) h; omega
      · right; exact h
    have bQ0 : (5 ≤ B.card → 6 ≤ A.card → (Q.filter (fun w => w % 2 = 0)).card = 0) ∧
        (5 ≤ B.card → A.card = 5 → (Q.filter (fun w => w % 2 = 0)).card ≤ 3) ∧
        (B.card = 4 → 6 ≤ A.card → (Q.filter (fun w => w % 2 = 0)).card ≤ 2 ∧
          (A.card = 7 → (Q.filter (fun w => w % 2 = 0)).card = 0)) ∧
        (B.card = 3 → A.card = 7 → (Q.filter (fun w => w % 2 = 0)).card = 0) := by
      have big : 5 ≤ B.card → ∀ w ∈ Q.filter (fun w => w % 2 = 0), ∀ H ⊆ A, H.card = 4 →
          Aff H → Form H 3 (-w) := by
        intro h5 w hw H hH hHc hHa
        by_contra hn
        have := card_le_four_of_form3_inj hHc (C := B) (f := fun b => w - c - b)
          (fun x y hxy => by simpa using hxy) (fun b hb => (hQ0 w hw H hH hHc hHa b hb).resolve_left hn)
        omega
      refine ⟨fun h5 h6 => ?_, fun h5 ha5 => ?_, fun h4 h6 => ?_, fun h3 h7 => ?_⟩
      · by_contra hne
        obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
        exact K1 fA h6 (v := -w) (fun H hH hHc hHa => big h5 w hw H hH hHc hHa)
      · have := K1p fA ha5 (V := (Q.filter (fun w => w % 2 = 0)).image Neg.neg)
          (fun v hv H hH hHc hHa => by
            obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
            exact big h5 w hw H hH hHc hHa)
        rwa [card_image_of_injective _ neg_injective] at this
      ·
        have := K1x fA h6 (Q := (Q.filter (fun w => w % 2 = 0)).image Neg.neg) (fun v hv => by
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
          by_cases hd : (3 : ℤ) ∣ (4 * (w - c) - B.sum id)
          · obtain ⟨s, hs⟩ := hd
            refine ⟨s, fun H hH hHc hHa => ?_⟩
            by_cases hf : Form H 3 (-w)
            · exact Or.inl (by simpa using hf)
            · right
              have hsub : B.image (fun b => w - c - b) ⊆ H.image (fun h => H.sum id - h) := by
                intro v hv'
                obtain ⟨b, hb, rfl⟩ := mem_image.mp hv'
                have h3 : ((H.card : ℤ) - 1) = 3 := by rw [hHc]; norm_num
                obtain ⟨g, hg, he⟩ := form_top1 (G := H)
                  (by rw [h3]; exact (hQ0 w hw H hH hHc hHa b hb).resolve_left hf)
                exact mem_image.mpr ⟨g, hg, he.symm⟩
              have hcB : (B.image (fun b => w - c - b)).card = 4 := by
                rw [card_image_of_injective _ (fun x y hxy => by simpa using hxy), h4]
              have hcH : (H.image (fun h => H.sum id - h)).card = 4 := by
                rw [card_image_of_injective _ (fun x y hxy => by simpa using hxy), hHc]
              have heq := eq_of_subset_of_card_le hsub (by omega)
              have hs1 := congrArg (fun S => S.sum id) heq
              rw [sum_image_sub_left, sum_image_sub_left, h4, hHc] at hs1
              push_cast at hs1
              linarith
          · refine ⟨0, fun H hH hHc hHa => ?_⟩
            by_cases hf : Form H 3 (-w)
            · exact Or.inl (by simpa using hf)
            · exfalso
              apply hd
              have hsub : B.image (fun b => w - c - b) ⊆ H.image (fun h => H.sum id - h) := by
                intro v hv'
                obtain ⟨b, hb, rfl⟩ := mem_image.mp hv'
                have h3 : ((H.card : ℤ) - 1) = 3 := by rw [hHc]; norm_num
                obtain ⟨g, hg, he⟩ := form_top1 (G := H)
                  (by rw [h3]; exact (hQ0 w hw H hH hHc hHa b hb).resolve_left hf)
                exact mem_image.mpr ⟨g, hg, he.symm⟩
              have hcB : (B.image (fun b => w - c - b)).card = 4 := by
                rw [card_image_of_injective _ (fun x y hxy => by simpa using hxy), h4]
              have hcH : (H.image (fun h => H.sum id - h)).card = 4 := by
                rw [card_image_of_injective _ (fun x y hxy => by simpa using hxy), hHc]
              have heq := eq_of_subset_of_card_le hsub (by omega)
              have hs1 := congrArg (fun S => S.sum id) heq
              rw [sum_image_sub_left, sum_image_sub_left, h4, hHc] at hs1
              push_cast at hs1
              exact ⟨H.sum id, by linarith⟩)
        rwa [card_image_of_injective _ neg_injective] at this
      · exact S3p eA fA h7 oB h3 (c := c) hQ0
    have hQ1A : ∀ w ∈ Q.filter (fun w => ¬ w % 2 = 0), ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
        w - b = -H.sum id ∨ Form H (-2) (w + b) ∨ w - c = H.sum id := by
      intro w hw H hH hHc hHa b hb
      obtain ⟨hwQ, hwo⟩ := mem_filter.mp hw
      rcases treeA w hwQ H hH hHc hHa b hb with h | h | h | h | h
      · have := form_parity (hparA H hH) h; omega
      · left
        have h' := form_neg h
        have h4 : -(-4 : ℤ) = (H.card : ℤ) := by rw [hHc]; norm_num
        rw [h4] at h'
        have := form_top h'
        linarith
      · exact Or.inr (Or.inl h)
      · right; right; exact form_top (G := H) (by rw [hHc]; exact h)
      · have := form_parity (hparA H hH) h; have := oB b hb; omega
    have bQ1 : (∃ H ⊆ B, H.card = 4 ∧ Aff H) → (Q.filter (fun w => ¬ w % 2 = 0)).card ≤ 5 := by
      rintro ⟨H, hH, hHc, hHa⟩
      refine card_le_five_of_form3_or hHc (e := c + H.sum id) (fun v hv => ?_)
      obtain ⟨hwQ, hwo⟩ := mem_filter.mp hv
      rcases treeB v hwQ H hH hHc hHa a0 ha0 with h | h | h | h | h
      · left; simpa using form_neg h
      · have := form_parity (hparB H hH) h; have := eA a0 ha0; omega
      · have := form_parity (hparB H hH) h; have := eA a0 ha0; omega
      · right; have := form_top (G := H) (by rw [hHc]; exact h); linarith
      · have := form_parity (hparB H hH) h; have := eA a0 ha0; omega
    obtain ⟨p1, p2, p3, p4⟩ := bQ0
    rcases (show 5 ≤ B.card ∨ (B.card = 4 ∧ Aff B) ∨
        (B.card ≤ 4 ∧ (B.card = 4 → ¬ Aff B)) by
        by_cases h : B.card = 4 ∧ Aff B
        · exact Or.inr (Or.inl h)
        · rcases (show 5 ≤ B.card ∨ B.card ≤ 4 by omega) with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, fun h4 ha => h ⟨h4, ha⟩⟩)) with
      h | ⟨h, ha⟩ | ⟨h, hna⟩
    · have := bQ1 (hBaff (Or.inl h))
      rcases (show A.card = 5 ∨ 6 ≤ A.card by omega) with ha | ha
      · have := p2 h ha; omega
      · have := p1 h ha; omega
    · have := bQ1 (hBaff (Or.inr ⟨h, ha⟩))
      rcases (show A.card = 6 ∨ A.card = 7 by omega) with ha' | ha'
      · have := (p3 h (by omega)).1; omega
      · have := (p3 h (by omega)).2 ha'; omega
    · have hes := eside_sum eA fA (by omega) oB (by omega) h hna h10 hc hQ1A
      rcases (show A.card = 6 ∨ A.card = 7 by omega) with ha' | ha'
      ·
        have h4 : B.card = 4 := by omega
        have := hes.1 ha'
        have z : (Q.filter (fun w => w % 2 = 0)).card = 0 := by
          by_contra hne
          obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
          refine K1 fA (by omega) (v := -w) (fun H hH hHc hHa => ?_)
          by_contra hn
          apply hna h4
          have hsub : B.image (fun b => w - c - b) ⊆ H.image (fun h => H.sum id - h) := by
            intro v hv'
            obtain ⟨b, hb, rfl⟩ := mem_image.mp hv'
            have h3 : ((H.card : ℤ) - 1) = 3 := by rw [hHc]; norm_num
            obtain ⟨g, hg, he⟩ := form_top1 (G := H)
              (by rw [h3]; exact (hQ0 w hw H hH hHc hHa b hb).resolve_left hn)
            exact mem_image.mpr ⟨g, hg, he.symm⟩
          have heq := eq_of_subset_of_card_le hsub (by
            rw [card_image_of_injective _ (fun x y hxy => by simpa using hxy),
              card_image_of_injective _ (fun x y hxy => by simpa using hxy), h4, hHc])
          have hB : B = H.image (aff (w - c - H.sum id) 1) := by
            ext x
            constructor
            · intro hx
              have : w - c - x ∈ H.image (fun h => H.sum id - h) := heq ▸ mem_image_of_mem _ hx
              obtain ⟨g, hg, he⟩ := mem_image.mp this
              exact mem_image.mpr ⟨g, hg, by simp only [aff]; linarith⟩
            · intro hx
              obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
              have : H.sum id - g ∈ B.image (fun b => w - c - b) := heq.symm ▸ mem_image_of_mem _ hg
              obtain ⟨b, hb, he⟩ := mem_image.mp this
              have : aff (w - c - H.sum id) 1 g = b := by simp only [aff]; linarith
              rw [this]; exact hb
          rw [hB]
          exact (aff_image_aff_iff one_ne_zero).mpr hHa
        omega
      · have := hes.2 ha'
        rcases (show B.card = 4 ∨ B.card = 3 by omega) with h4 | h3
        · have := (p3 h4 (by omega)).2 ha'; omega
        · have := p4 h3 ha'; omega
theorem CL_omU {X P U : Finset ℤ} (hX : Free 6 X) (h10 : 10 ≤ X.card) (hU : U.Nonempty)
    (hU5 : U.card ≤ 5)
    (hP : ∀ p ∈ P, ∀ u ∈ U, ∀ G ⊆ X, G.card = 5 → Aff G → Form G (-3) p ∨ Form G 4 (p - u)) :
    P.card + X.card + U.card ≤ 24 := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨A, B, r, s, hs, eA, oB, hAne, hBne, hle, hcard, hXAB, hfree⟩ :=
    normal_form (by omega : 2 ≤ X.card)
  obtain ⟨fA, fB⟩ := hfree 5 hX
  have cA := card_le_seven_of_free5 fA
  have hs0 : s ≠ 0 := hs.ne'
  have hdAB : Disjoint A B := disjoint_left.mpr fun x hx hx' => by
    have := eA x hx; have := oB x hx'; omega
  have hABc : (A ∪ B).card = X.card := by rw [card_union_of_disjoint hdAB]; omega
  have fAB : Free 6 (A ∪ B) := (free_image_iff hs0).mp (hXAB ▸ hX)
  obtain ⟨H0, hH0, hH0c, hH0a⟩ := exists_aff_four (by omega : 5 ≤ A.card)
  obtain ⟨b0, hb0⟩ := hBne
  obtain ⟨hb0H, hG0a⟩ := aff_insert_parity (a := b0) (c := 0)
    (fun x hx => by have := eA x (hH0 hx); omega) (by have := oB b0 hb0; omega) hH0a
  have hG0 : insert b0 H0 ⊆ A ∪ B :=
    insert_subset (mem_union_right _ hb0) (hH0.trans subset_union_left)
  have hG0c : (insert b0 H0).card = 5 := by rw [card_insert_of_notMem hb0H, hH0c]
  have img : ∀ p ∈ P, ∀ u' ∈ U, ∀ G ⊆ A ∪ B, G.card = 5 → Aff G →
      (∃ w, p = -3 * r + s * w ∧ Form G (-3) w) ∨
        (∃ t, p - u' = 4 * r + s * t ∧ Form G 4 t) := by
    intro p hp u' hu' G hG hGc hGa
    have hGX : G.image (aff r s) ⊆ X := by rw [hXAB]; exact image_subset_image hG
    rcases hP p hp u' hu' _ hGX (by rw [card_image_aff hs0, hGc])
      ((aff_image_aff_iff hs0).mpr hGa) with h | h
    · left
      obtain ⟨w, hw, hf⟩ := (form_image_aff hs0).mp h
      exact ⟨w, by linarith, hf⟩
    · right
      obtain ⟨t, ht, hf⟩ := (form_image_aff hs0).mp h
      exact ⟨t, by linarith, hf⟩
  have hP1 : ∀ p ∈ P, s ∣ p + 3 * r := by
    intro p hp
    by_contra hnd
    have opt2 : ∀ G ⊆ A ∪ B, G.card = 5 → Aff G → ∃ t, p - u = 4 * r + s * t ∧ Form G 4 t := by
      intro G hG hGc hGa
      rcases img p hp u hu G hG hGc hGa with ⟨w, hw, -⟩ | h
      · exact absurd ⟨w, by linarith⟩ hnd
      · exact h
    obtain ⟨t, ht, -⟩ := opt2 _ hG0 hG0c hG0a
    refine noT4_10 fAB (by omega) (t := t) (fun G hG hGc hGa => ?_)
    obtain ⟨t', ht', hf⟩ := opt2 G hG hGc hGa
    have : t' = t := mul_left_cancel₀ hs0 (by linarith)
    rwa [this] at hf
  by_cases hc : ∀ u' ∈ U, s ∣ u' + 7 * r
  ·
    have hcu : ∀ u' ∈ U, s * ((u' + 7 * r) / s) = u' + 7 * r :=
      fun u' hu' => Int.mul_ediv_cancel' (hc u' hu')
    have key : ∀ p ∈ P, p = -3 * r + s * ((p + 3 * r) / s) ∧ ∀ u' ∈ U,
        ∀ G ⊆ A ∪ B, G.card = 5 → Aff G →
          Form G (-3) ((p + 3 * r) / s) ∨ Form G 4 ((p + 3 * r) / s - (u' + 7 * r) / s) := by
      intro p hp
      have hpw : s * ((p + 3 * r) / s) = p + 3 * r := Int.mul_ediv_cancel' (hP1 p hp)
      refine ⟨by linarith, fun u' hu' G hG hGc hGa => ?_⟩
      have hc' := hcu u' hu'
      rcases img p hp u' hu' G hG hGc hGa with ⟨w, hw, hf⟩ | ⟨t, ht, hf⟩
      · left
        have : w = (p + 3 * r) / s := mul_left_cancel₀ hs0 (by linarith)
        rwa [← this]
      · right
        have : t = (p + 3 * r) / s - (u' + 7 * r) / s :=
          mul_left_cancel₀ hs0 (by rw [mul_sub]; linarith)
        rwa [← this]
    have hQc : (P.image (fun p => (p + 3 * r) / s)).card = P.card := by
      refine card_image_of_injOn (fun p hp p' hp' he => ?_)
      have h1 := (key p hp).1
      have h2 := (key p' hp').1
      rw [he] at h1
      linarith
    have hCc : (U.image (fun u' => (u' + 7 * r) / s)).card = U.card := by
      refine card_image_of_injOn (fun u' hu' u'' hu'' he => ?_)
      have h1 := hcu u' hu'
      have h2 := hcu u'' hu''
      rw [he] at h1
      linarith
    have := omZ eA oB fA fB hle ⟨b0, hb0⟩ (by omega)
      (Cs := U.image (fun u' => (u' + 7 * r) / s)) ⟨_, mem_image_of_mem _ hu⟩ (by rw [hCc]; omega)
      (Q := P.image (fun p => (p + 3 * r) / s)) (fun c hc' w hw G hG hGc hGa => by
        obtain ⟨u', hu', rfl⟩ := mem_image.mp hc'
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
        exact (key p hp).2 u' hu' G hG hGc hGa)
    rw [hQc, hCc] at this
    omega
  ·
    push_neg at hc
    obtain ⟨u1, hu1, hn1⟩ := hc
    have htau : ∀ p ∈ P, ∀ G ⊆ X, G.card = 5 → Aff G → Form G (-3) p := by
      intro p hp G hG hGc hGa
      rcases hP p hp u1 hu1 G hG hGc hGa with h | h
      · exact h
      · exfalso
        obtain ⟨G', hG', rfl⟩ := subset_image_aff (hXAB ▸ hG)
        obtain ⟨t, ht, -⟩ := (form_image_aff hs0).mp h
        obtain ⟨k, hk⟩ := hP1 p hp
        exact hn1 ⟨k - t, by linarith⟩
    have := (CL_tau hX (by omega) htau).1
    omega
lemma sum_four_even {H : Finset ℤ} {c : ℤ} (hH : ∀ x ∈ H, x % 2 = c % 2) (hc : H.card = 4) :
    H.sum id % 2 = 0 := by
  have hf : Form H (H.card : ℤ) (H.sum id) :=
    ⟨H, subset_refl _, ∅, empty_subset _, disjoint_empty_right _, by simp, by simp⟩
  have := form_parity hH hf
  rw [hc] at this
  push_cast at this
  omega
lemma noT4x {X : Finset ℤ} (hX : Free 6 X) (h12 : 12 ≤ X.card) {v σ : ℤ}
    (h : ∀ G ⊆ X, G.card = 5 → Aff G → Form G 4 v ∨ G.sum id = σ) : False := by
  obtain ⟨A, B, r, s, hs, eA, oB, hAne, hBne, hle, hcard, hXAB, hfree⟩ :=
    normal_form (by omega : 2 ≤ X.card)
  obtain ⟨fA, fB⟩ := hfree 5 hX
  have cA := card_le_seven_of_free5 fA
  have hs0 : s ≠ 0 := hs.ne'
  have hparA : ∀ H ⊆ A, ∀ x ∈ H, x % 2 = 0 % 2 := fun H hH x hx => by
    have := eA x (hH hx); omega
  have hparB : ∀ H ⊆ B, ∀ x ∈ H, x % 2 = 1 % 2 := fun H hH x hx => by
    have := oB x (hH hx); omega
  have img : ∀ G ⊆ A ∪ B, G.card = 5 → Aff G →
      (∃ g ∈ G, v - 4 * r = s * (G.sum id - g)) ∨ 5 * r + s * G.sum id = σ := by
    intro G hG hGc hGa
    have hGX : G.image (aff r s) ⊆ X := by rw [hXAB]; exact image_subset_image hG
    rcases h _ hGX (by rw [card_image_aff hs0, hGc]) ((aff_image_aff_iff hs0).mpr hGa) with
      hf | hf
    · left
      obtain ⟨t, ht, hft⟩ := (form_image_aff hs0).mp hf
      have h4 : ((G.card : ℤ) - 1) = 4 := by rw [hGc]; norm_num
      obtain ⟨g, hg, hge⟩ := form_top1 (G := G) (by rw [h4]; exact hft)
      exact ⟨g, hg, by rw [← hge]; linarith⟩
    · right
      rw [sum_image_aff hs0, hGc] at hf
      push_cast at hf
      linarith
  have kill : ∀ Y Z : Finset ℤ, Disjoint Y Z → 5 ≤ Y.card → 5 ≤ Z.card →
      (∀ H ⊆ Y, H.card = 4 → Aff H → ∀ z ∈ Z,
        ∃ g ∈ insert z H, v - 4 * r = s * ((insert z H).sum id - g)) → False := by
    intro Y Z hYZ hY5 hZ5 hall
    have key : ∀ H ⊆ Y, H.card = 4 → Aff H → v - 4 * r = s * H.sum id := by
      intro H hH hHc hHa
      by_contra hne
      have hsub : Z ⊆ H.image (fun h => (v - 4 * r) / s - H.sum id + h) := by
        intro z hz
        have hzH : z ∉ H := fun hz' => disjoint_left.mp hYZ (hH hz') hz
        obtain ⟨g, hg, hge⟩ := hall H hH hHc hHa z hz
        rw [sum_insert hzH, id_eq] at hge
        rcases mem_insert.mp hg with rfl | hgH
        · exact absurd (by rw [hge]; ring) hne
        · have hdiv : s ∣ v - 4 * r := ⟨z + H.sum id - g, hge⟩
          have hq := Int.mul_ediv_cancel' hdiv
          have h1 : s * ((v - 4 * r) / s) = s * (z + H.sum id - g) := by rw [hq, hge]
          have h2 := mul_left_cancel₀ hs0 h1
          exact mem_image.mpr ⟨g, hgH, by linarith⟩
      have := (card_le_card hsub).trans card_image_le
      omega
    obtain ⟨H1, hH1, H2, hH2, hH1c, hH2c, hH1a, hH2a, hne⟩ := exists_two_aff_four hY5
    have k1 := key H1 hH1 hH1c hH1a
    have k2 := key H2 hH2 hH2c hH2a
    exact hne (mul_left_cancel₀ hs0 (by linarith))
  have hdAB : Disjoint A B := disjoint_left.mpr fun x hx hx' => by
    have := eA x hx; have := oB x hx'; omega
  have treeA : ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      insert b H ⊆ A ∪ B ∧ (insert b H).card = 5 ∧ Aff (insert b H) ∧ b ∉ H := by
    intro H hH hHc hHa b hb
    obtain ⟨hbH, hGa⟩ := aff_insert_parity (a := b) (hparA H hH) (by have := oB b hb; omega) hHa
    exact ⟨insert_subset (mem_union_right _ hb) (hH.trans subset_union_left),
      by rw [card_insert_of_notMem hbH, hHc], hGa, hbH⟩
  have treeB : ∀ H ⊆ B, H.card = 4 → Aff H → ∀ a ∈ A,
      insert a H ⊆ A ∪ B ∧ (insert a H).card = 5 ∧ Aff (insert a H) ∧ a ∉ H := by
    intro H hH hHc hHa a ha
    obtain ⟨haH, hGa⟩ := aff_insert_parity (a := a) (hparB H hH) (by have := eA a ha; omega) hHa
    exact ⟨insert_subset (mem_union_left _ ha) (hH.trans subset_union_right),
      by rw [card_insert_of_notMem haH, hHc], hGa, haH⟩
  by_cases hσ : ∃ H ⊆ A, H.card = 4 ∧ Aff H ∧ ∃ b ∈ B, 5 * r + s * (insert b H).sum id = σ
  ·
    obtain ⟨H0, hH0, hH0c, hH0a, b0, hb0, hs0'⟩ := hσ
    refine kill B A hdAB.symm (by omega) (by omega) (fun H hH hHc hHa a ha => ?_)
    obtain ⟨hs1, hc1, ha1, haH⟩ := treeB H hH hHc hHa a ha
    rcases img _ hs1 hc1 ha1 with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨-, -, -, hbH0⟩ := treeA H0 hH0 hH0c hH0a b0 hb0
      rw [sum_insert haH, id_eq] at h1
      rw [sum_insert hbH0, id_eq] at hs0'
      have e1 := sum_four_even (hparB H hH) hHc
      have e2 := sum_four_even (hparA H0 hH0) hH0c
      have e3 := eA a ha
      have e4 := oB b0 hb0
      have h2 : s * (a + H.sum id) = s * (b0 + H0.sum id) := by linear_combination h1 - hs0'
      have h3 := mul_left_cancel₀ hs0 h2
      omega
  · push_neg at hσ
    refine kill A B hdAB (by omega) (by omega) (fun H hH hHc hHa b hb => ?_)
    obtain ⟨hs1, hc1, ha1, -⟩ := treeA H hH hHc hHa b hb
    rcases img _ hs1 hc1 ha1 with h1 | h1
    · exact h1
    · exact absurd h1 (hσ H hH hHc hHa b hb)
lemma card_le_six' (a b c d e f : ℤ) : ({a, b, c, d, e, f} : Finset ℤ).card ≤ 6 := by
  have : ({a, b, c, d, e, f} : Finset ℤ) = [a, b, c, d, e, f].toFinset := by simp
  rw [this]; exact List.toFinset_card_le _
def oddSet (a1 a2 a3 b : ℤ) : Finset ℤ :=
  {-(2 * a1 + (2 * b + 1)), -(2 * a2 + (2 * b + 1)), -(2 * a3 + (2 * b + 1)),
    2 * a1 - 2 * a2 - 2 * a3 - (2 * b + 1), 2 * a2 - 2 * a1 - 2 * a3 - (2 * b + 1),
    2 * a3 - 2 * a1 - 2 * a2 - (2 * b + 1), (2 * b + 1) - 2 * a1 - 2 * a2 - 2 * a3}
lemma odd_pair {a1 a2 a3 b1 b2 : ℤ} (h12 : a1 < a2) (h23 : a2 < a3) (hb : b1 < b2) :
    (oddSet a1 a2 a3 b1 ∩ oddSet a1 a2 a3 b2).card ≤ 6 := by
  by_contra hc
  push_neg at hc
  have c1 : (oddSet a1 a2 a3 b1).card ≤ 7 := card_le_seven' _ _ _ _ _ _ _
  have c2 : (oddSet a1 a2 a3 b2).card ≤ 7 := card_le_seven' _ _ _ _ _ _ _
  have e1 : oddSet a1 a2 a3 b1 ∩ oddSet a1 a2 a3 b2 = oddSet a1 a2 a3 b1 :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  have e2 : oddSet a1 a2 a3 b1 ∩ oddSet a1 a2 a3 b2 = oddSet a1 a2 a3 b2 :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  have m1 : 2 * a3 - 2 * a1 - 2 * a2 - (2 * b1 + 1) ∈ oddSet a1 a2 a3 b2 := by
    rw [← e2, e1]; simp [oddSet]
  have m2 : 2 * a1 - 2 * a2 - 2 * a3 - (2 * b2 + 1) ∈ oddSet a1 a2 a3 b1 := by
    rw [← e1, e2]; simp [oddSet]
  simp only [oddSet, mem_insert, mem_singleton] at m1 m2
  have e1 : 2 * a3 = b1 + b2 + 1 := by clear m2; omega
  have e2 : 2 * a1 = b1 + b2 + 1 := by clear m1; omega
  omega
lemma tree_split {a1 a2 a3 b w : ℤ} (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (h : Form {2 * a1, 2 * a2, 2 * a3, 2 * b + 1} (-2) w) :
    (w % 2 = 0 → w = -(2 * a1 + 2 * a2) ∨ w = -(2 * a1 + 2 * a3) ∨ w = -(2 * a2 + 2 * a3)) ∧
    (w % 2 = 1 → w ∈ oddSet a1 a2 a3 b) := by
  have k := form4_m2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  constructor
  · intro he
    rcases k with k | k | k | k | k | k | k | k | k | k
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
    · exfalso; omega
    · exact Or.inr (Or.inr k)
    all_goals exfalso; omega
  · intro ho
    rcases k with k | k | k | k | k | k | k | k | k | k <;>
      first | (exfalso; omega) | (rw [k]; simp [oddSet])
lemma tree_splitO {b1 b2 b3 a w : ℤ} (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3)
    (h : Form {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, 2 * a} (-2) w) (he : w % 2 = 0) :
    w = -((2 * b1 + 1) + (2 * b2 + 1)) ∨ w = -((2 * b1 + 1) + (2 * b3 + 1)) ∨
      w = -((2 * b2 + 1) + (2 * b3 + 1)) := by
  have k := form4_m2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  rcases k with k | k | k | k | k | k | k | k | k | k
  · exact Or.inl k
  · exact Or.inr (Or.inl k)
  · exfalso; omega
  · exact Or.inr (Or.inr k)
  all_goals exfalso; omega
lemma child32 {a1 a2 a3 b1 b2 : ℤ} (h12 : a1 < a2) (h23 : a2 < a3) (hb : b1 < b2)
    {W : Finset ℤ}
    (hW : ∀ w ∈ W, Form {2 * a1, 2 * a2, 2 * a3, 2 * b1 + 1} (-2) w ∧
      Form {2 * a1, 2 * a2, 2 * a3, 2 * b2 + 1} (-2) w) : W.card ≤ 9 := by
  have hsub : W ⊆ ({-(2 * a1 + 2 * a2), -(2 * a1 + 2 * a3), -(2 * a2 + 2 * a3)} : Finset ℤ) ∪
      (oddSet a1 a2 a3 b1 ∩ oddSet a1 a2 a3 b2) := by
    intro w hw
    obtain ⟨f1, f2⟩ := hW w hw
    have s1 := tree_split (by omega) (by omega) (by omega) f1
    have s2 := tree_split (by omega) (by omega) (by omega) f2
    rcases Int.emod_two_eq_zero_or_one w with he | ho
    · refine mem_union_left _ ?_
      rcases s1.1 he with h | h | h <;> (rw [h]; simp)
    · exact mem_union_right _ (mem_inter.mpr ⟨s1.2 ho, s2.2 ho⟩)
  have := card_le_card hsub
  have := card_union_le ({-(2 * a1 + 2 * a2), -(2 * a1 + 2 * a3), -(2 * a2 + 2 * a3)} : Finset ℤ)
    (oddSet a1 a2 a3 b1 ∩ oddSet a1 a2 a3 b2)
  have := card_le_three' (-(2 * a1 + 2 * a2)) (-(2 * a1 + 2 * a3)) (-(2 * a2 + 2 * a3))
  have := odd_pair h12 h23 hb
  omega
lemma child4 {e1 e2 e3 e4 y : ℤ} (h12 : e1 < e2) (h23 : e2 < e3) (h34 : e3 < e4)
    (hrel : e1 + e4 = e2 + e3) {W : Finset ℤ}
    (hW : ∀ w ∈ W, Form {2 * e1, 2 * e2, 2 * e3, 2 * y + 1} (-2) w ∧
      Form {2 * e1, 2 * e2, 2 * e4, 2 * y + 1} (-2) w) : W.card ≤ 9 := by
  have hsub : W ⊆ ({-(2 * e1 + 2 * e2), -(2 * e2 + 2 * e3)} : Finset ℤ) ∪ oddSet e1 e2 e3 y := by
    intro w hw
    obtain ⟨f1, f2⟩ := hW w hw
    have s1 := tree_split (by omega) (by omega) (by omega) f1
    have s2 := tree_split (by omega) (by omega) (by omega) f2
    rcases Int.emod_two_eq_zero_or_one w with he | ho
    · refine mem_union_left _ ?_
      have k2 := s2.1 he
      rcases s1.1 he with h | h | h
      · rw [h]; simp
      · exfalso; omega
      · rw [h]; simp
    · exact mem_union_right _ (s1.2 ho)
  have := card_le_card hsub
  have := card_union_le ({-(2 * e1 + 2 * e2), -(2 * e2 + 2 * e3)} : Finset ℤ) (oddSet e1 e2 e3 y)
  have : ({-(2 * e1 + 2 * e2), -(2 * e2 + 2 * e3)} : Finset ℤ).card ≤ 2 := card_le_two
  have := card_le_seven' (-(2 * e1 + (2 * y + 1))) (-(2 * e2 + (2 * y + 1)))
    (-(2 * e3 + (2 * y + 1))) (2 * e1 - 2 * e2 - 2 * e3 - (2 * y + 1))
    (2 * e2 - 2 * e1 - 2 * e3 - (2 * y + 1)) (2 * e3 - 2 * e1 - 2 * e2 - (2 * y + 1))
    ((2 * y + 1) - 2 * e1 - 2 * e2 - 2 * e3)
  simp only [oddSet] at *
  omega
lemma child42 {e1 e2 e3 e4 y1 y2 : ℤ} (h12 : e1 < e2) (h23 : e2 < e3) (h34 : e3 < e4)
    (hrel : e1 + e4 = e2 + e3) (hy : y1 < y2) {W : Finset ℤ}
    (hW : ∀ w ∈ W, Form {2 * e1, 2 * e2, 2 * e3, 2 * y1 + 1} (-2) w ∧
      Form {2 * e1, 2 * e2, 2 * e3, 2 * y2 + 1} (-2) w ∧
      Form {2 * e1, 2 * e2, 2 * e4, 2 * y1 + 1} (-2) w ∧
      Form {2 * e1, 2 * e3, 2 * e4, 2 * y1 + 1} (-2) w) : W.card ≤ 7 := by
  have hsub : W ⊆ ({-(2 * e2 + 2 * e3)} : Finset ℤ) ∪
      (oddSet e1 e2 e3 y1 ∩ oddSet e1 e2 e3 y2) := by
    intro w hw
    obtain ⟨f1, f2, f3, f4⟩ := hW w hw
    have s1 := tree_split (by omega) (by omega) (by omega) f1
    have s2 := tree_split (by omega) (by omega) (by omega) f2
    have s3 := tree_split (by omega) (by omega) (by omega) f3
    have s4 := tree_split (by omega) (by omega) (by omega) f4
    rcases Int.emod_two_eq_zero_or_one w with he | ho
    · refine mem_union_left _ ?_
      have k3 := s3.1 he
      have k4 := s4.1 he
      rcases s1.1 he with h | h | h
      · exfalso; clear k3; omega
      · exfalso; clear k4; omega
      · rw [h]; simp
    · exact mem_union_right _ (mem_inter.mpr ⟨s1.2 ho, s2.2 ho⟩)
  have := card_le_card hsub
  have := card_union_le ({-(2 * e2 + 2 * e3)} : Finset ℤ) (oddSet e1 e2 e3 y1 ∩ oddSet e1 e2 e3 y2)
  rw [card_singleton] at this
  have := odd_pair h12 h23 hy
  omega
def triSet (u α β κ : ℤ) : Finset ℤ :=
  {u, u + α, u + 2 * α, u + α + β, u + 2 * α + β, u + 2 * α + 2 * β, κ - u}
lemma tri_dup_ab {u α β κ : ℤ} (h : α = β) : (triSet u α β κ).card ≤ 6 := by
  refine (card_le_card (s := triSet u α β κ)
    (t := {u, u + α, u + 2 * α, u + 2 * α + β, u + 2 * α + 2 * β, κ - u})
    (fun x hx => ?_)).trans (card_le_six' _ _ _ _ _ _)
  simp only [triSet, mem_insert, mem_singleton] at hx ⊢
  omega
lemma tri_dup_top {u α β κ : ℤ} (h : κ - u = u + 2 * α + 2 * β) : (triSet u α β κ).card ≤ 6 := by
  refine (card_le_card (s := triSet u α β κ)
    (t := {u, u + α, u + 2 * α, u + α + β, u + 2 * α + β, u + 2 * α + 2 * β})
    (fun x hx => ?_)).trans (card_le_six' _ _ _ _ _ _)
  simp only [triSet, mem_insert, mem_singleton] at hx ⊢
  omega
lemma tri_dup_bot {u α β κ : ℤ} (h : κ - u = u) : (triSet u α β κ).card ≤ 6 := by
  refine (card_le_card (s := triSet u α β κ)
    (t := {u, u + α, u + 2 * α, u + α + β, u + 2 * α + β, u + 2 * α + 2 * β})
    (fun x hx => ?_)).trans (card_le_six' _ _ _ _ _ _)
  simp only [triSet, mem_insert, mem_singleton] at hx ⊢
  omega
lemma tri_arith {u1 u3 α β κ : ℤ} (hα : 0 < α) (hβ : 0 < β) (h13 : u3 < u1) (hαβ : α ≠ β)
    (k1 : κ - u1 ≠ u3) (k3 : κ - u3 ≠ u1 + 2 * α + 2 * β)
    (F1 : u1 = u3 ∨ u1 = u3 + α ∨ u1 = u3 + 2 * α ∨ u1 = u3 + α + β ∨ u1 = u3 + 2 * α + β ∨
      u1 = u3 + 2 * α + 2 * β ∨ u1 = κ - u3)
    (F2 : u1 + α = u3 ∨ u1 + α = u3 + α ∨ u1 + α = u3 + 2 * α ∨ u1 + α = u3 + α + β ∨
      u1 + α = u3 + 2 * α + β ∨ u1 + α = u3 + 2 * α + 2 * β ∨ u1 + α = κ - u3)
    (F3 : u1 + 2 * α = u3 ∨ u1 + 2 * α = u3 + α ∨ u1 + 2 * α = u3 + 2 * α ∨
      u1 + 2 * α = u3 + α + β ∨ u1 + 2 * α = u3 + 2 * α + β ∨ u1 + 2 * α = u3 + 2 * α + 2 * β ∨
      u1 + 2 * α = κ - u3)
    (F4 : u1 + α + β = u3 ∨ u1 + α + β = u3 + α ∨ u1 + α + β = u3 + 2 * α ∨
      u1 + α + β = u3 + α + β ∨ u1 + α + β = u3 + 2 * α + β ∨
      u1 + α + β = u3 + 2 * α + 2 * β ∨ u1 + α + β = κ - u3)
    (F5 : u1 + 2 * α + β = u3 ∨ u1 + 2 * α + β = u3 + α ∨ u1 + 2 * α + β = u3 + 2 * α ∨
      u1 + 2 * α + β = u3 + α + β ∨ u1 + 2 * α + β = u3 + 2 * α + β ∨
      u1 + 2 * α + β = u3 + 2 * α + 2 * β ∨ u1 + 2 * α + β = κ - u3)
    (G1 : u3 + 2 * α + 2 * β = u1 ∨ u3 + 2 * α + 2 * β = u1 + α ∨
      u3 + 2 * α + 2 * β = u1 + 2 * α ∨ u3 + 2 * α + 2 * β = u1 + α + β ∨
      u3 + 2 * α + 2 * β = u1 + 2 * α + β ∨ u3 + 2 * α + 2 * β = u1 + 2 * α + 2 * β ∨
      u3 + 2 * α + 2 * β = κ - u1)
    (G2 : u3 + α = u1 ∨ u3 + α = u1 + α ∨ u3 + α = u1 + 2 * α ∨ u3 + α = u1 + α + β ∨
      u3 + α = u1 + 2 * α + β ∨ u3 + α = u1 + 2 * α + 2 * β ∨ u3 + α = κ - u1)
    (G4 : u3 + α + β = u1 ∨ u3 + α + β = u1 + α ∨ u3 + α + β = u1 + 2 * α ∨
      u3 + α + β = u1 + α + β ∨ u3 + α + β = u1 + 2 * α + β ∨
      u3 + α + β = u1 + 2 * α + 2 * β ∨ u3 + α + β = κ - u1) : False := by
  have hd1 : u1 - u3 = α ∨ u1 - u3 = 2 * α ∨ u1 - u3 = α + β ∨ u1 - u3 = 2 * α + β ∨
      u1 - u3 = 2 * α + 2 * β := by clear F2 F3 F4 F5 G1 G2 G4; omega
  have hd2 : u1 - u3 = 2 * α + 2 * β ∨ u1 - u3 = α + 2 * β ∨ u1 - u3 = 2 * β ∨
      u1 - u3 = α + β ∨ u1 - u3 = β := by clear F1 F2 F3 F4 F5 G2 G4; omega
  have hd : u1 - u3 = α + β ∨ u1 - u3 = 2 * α + 2 * β ∨ (u1 - u3 = α ∧ α = 2 * β) ∨
      (u1 - u3 = 2 * α ∧ (β = 2 * α ∨ α = 2 * β)) ∨ (u1 - u3 = 2 * α + β ∧ β = 2 * α) := by
    clear F1 F2 F3 F4 F5 G1 G2 G4; omega
  clear F1 G1 hd1 hd2
  rcases hd with hd | hd | ⟨hd, hr⟩ | ⟨hd, hr | hr⟩ | ⟨hd, hr⟩
  · have e3 : u1 + 2 * α = κ - u3 := by clear F2 F4 F5 G2 G4; omega
    have e5 : u1 + 2 * α + β = κ - u3 := by clear F2 F3 F4 G2 G4; omega
    omega
  · have e2 : u1 + α = κ - u3 := by clear F3 F4 F5 G2 G4; omega
    have e3 : u1 + 2 * α = κ - u3 := by clear F2 F4 F5 G2 G4; omega
    omega
  · have e5 : u1 + 2 * α + β = κ - u3 := by clear F2 F3 F4 G2 G4; omega
    have g4 : u3 + α + β = κ - u1 := by clear F2 F3 F4 F5 G2; omega
    omega
  · have e4 : u1 + α + β = κ - u3 := by clear F2 F3 F5 G2 G4; omega
    have g2 : u3 + α = κ - u1 := by clear F2 F3 F4 F5 G4; omega
    omega
  · have e3 : u1 + 2 * α = κ - u3 := by clear F2 F4 F5 G2 G4; omega
    have e4 : u1 + α + β = κ - u3 := by clear F2 F3 F5 G2 G4; omega
    omega
  · have e2 : u1 + α = κ - u3 := by clear F3 F4 F5 G2 G4; omega
    have e4 : u1 + α + β = κ - u3 := by clear F2 F3 F5 G2 G4; omega
    omega
lemma mem_triSet {u α β κ x : ℤ} (h : x = u ∨ x = u + α ∨ x = u + 2 * α ∨ x = u + α + β ∨
    x = u + 2 * α + β ∨ x = u + 2 * α + 2 * β ∨ x = κ - u) : x ∈ triSet u α β κ := by
  simp only [triSet, mem_insert, mem_singleton]; exact h
lemma oddSet_tri {a1 a2 a3 b w : ℤ} (h : w ∈ oddSet a1 a2 a3 b) :
    w - (2 * a1 - 2 * a2 - 2 * a3) ∈
      triSet (-(2 * b + 1)) (2 * a2 - 2 * a1) (2 * a3 - 2 * a2) (-(4 * a1)) := by
  apply mem_triSet
  simp only [oddSet, mem_insert, mem_singleton] at h
  rcases h with h | h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))
lemma tt_mem (u α β κ : ℤ) : u ∈ triSet u α β κ ∧ u + α ∈ triSet u α β κ ∧
    u + 2 * α ∈ triSet u α β κ ∧ u + α + β ∈ triSet u α β κ ∧ u + 2 * α + β ∈ triSet u α β κ ∧
    u + 2 * α + 2 * β ∈ triSet u α β κ ∧ κ - u ∈ triSet u α β κ := by
  simp only [triSet, mem_insert, mem_singleton, true_or, or_true, and_self]
lemma tt_out {v x α β κ : ℤ} (hα : 0 < α) (hβ : 0 < β) (h : x ∈ triSet v α β κ)
    (hx : x < v ∨ v + 2 * α + 2 * β < x) : x = κ - v := by
  simp only [triSet, mem_insert, mem_singleton] at h
  rcases h with h | h | h | h | h | h | h <;> first | exact h | omega
lemma tri_triple {u1 u2 u3 α β κ : ℤ} (hα : 0 < α) (hβ : 0 < β) (h12 : u2 < u1)
    (h23 : u3 < u2) :
    (triSet u1 α β κ ∩ triSet u2 α β κ ∩ triSet u3 α β κ).card ≤ 5 := by
  by_contra hc
  push Not at hc
  have c1 : (triSet u1 α β κ).card ≤ 7 := card_le_seven' _ _ _ _ _ _ _
  have c3 : (triSet u3 α β κ).card ≤ 7 := card_le_seven' _ _ _ _ _ _ _
  have hM : u1 + 2 * α + 2 * β ∉ triSet u1 α β κ ∩ triSet u2 α β κ ∩ triSet u3 α β κ := fun hm ↦ by
    linarith [tt_out hα hβ (mem_inter.mp (mem_inter.mp hm).1).2 (.inr (by linarith)),
      tt_out hα hβ (mem_inter.mp hm).2 (.inr (by linarith))]
  have hm : u3 ∉ triSet u1 α β κ ∩ triSet u2 α β κ ∩ triSet u3 α β κ := fun hm ↦ by
    linarith [tt_out hα hβ (mem_inter.mp (mem_inter.mp hm).1).1 (.inl (h23.trans h12)),
      tt_out hα hβ (mem_inter.mp (mem_inter.mp hm).1).2 (.inl h23)]
  obtain ⟨m1, m2, m3, m4, m5, hM1, m7⟩ := tt_mem u1 α β κ
  obtain ⟨hm3, n2, -, n4, -, n6, n7⟩ := tt_mem u3 α β κ
  have e1 : triSet u1 α β κ ∩ triSet u2 α β κ ∩ triSet u3 α β κ =
      (triSet u1 α β κ).erase (u1 + 2 * α + 2 * β) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨by rintro rfl; exact hM hx, (mem_inter.mp (mem_inter.mp hx).1).1⟩
    · rw [card_erase_of_mem hM1]; omega
  have e3 : triSet u1 α β κ ∩ triSet u2 α β κ ∩ triSet u3 α β κ =
      (triSet u3 α β κ).erase u3 := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨by rintro rfl; exact hm hx, (mem_inter.mp hx).2⟩
    · rw [card_erase_of_mem hm3]; omega
  have s1 : 7 ≤ (triSet u1 α β κ).card := by
    have := congrArg card e1; rw [card_erase_of_mem hM1] at this; omega
  have s3 : 7 ≤ (triSet u3 α β κ).card := by
    have := congrArg card e3; rw [card_erase_of_mem hm3] at this; omega
  have hαβ : α ≠ β := fun h => by have := tri_dup_ab (u := u1) (κ := κ) h; omega
  have hx1 : κ - u1 ≠ u1 + 2 * α + 2 * β := fun h => by have := tri_dup_top h; omega
  have hx3 : κ - u3 ≠ u3 := fun h => by have := tri_dup_bot (α := α) (β := β) h; omega
  have t13 : ∀ p ∈ triSet u1 α β κ, p ≠ u1 + 2 * α + 2 * β → p ∈ triSet u3 α β κ ∧ p ≠ u3 := by
    intro p hp hne
    have : p ∈ (triSet u3 α β κ).erase u3 := by rw [← e3, e1]; exact mem_erase.mpr ⟨hne, hp⟩
    exact ⟨(mem_erase.mp this).2, (mem_erase.mp this).1⟩
  have t31 : ∀ p ∈ triSet u3 α β κ, p ≠ u3 → p ∈ triSet u1 α β κ ∧ p ≠ u1 + 2 * α + 2 * β := by
    intro p hp hne
    have : p ∈ (triSet u1 α β κ).erase (u1 + 2 * α + 2 * β) := by
      rw [← e1, e3]; exact mem_erase.mpr ⟨hne, hp⟩
    exact ⟨(mem_erase.mp this).2, (mem_erase.mp this).1⟩
  have k1 := (t13 _ m7 hx1).2
  have k3 := (t31 _ n7 hx3).2
  have F1 := (t13 _ m1 (ne_of_lt (by linarith))).1
  have F2 := (t13 _ m2 (ne_of_lt (by linarith))).1
  have F3 := (t13 _ m3 (ne_of_lt (by linarith))).1
  have F4 := (t13 _ m4 (ne_of_lt (by linarith))).1
  have F5 := (t13 _ m5 (ne_of_lt (by linarith))).1
  have G1 := (t31 _ n6 (ne_of_gt (by linarith))).1
  have G2 := (t31 _ n2 (ne_of_gt (by linarith))).1
  have G4 := (t31 _ n4 (ne_of_gt (by linarith))).1
  clear t13 t31 e1 e3 s1 s3 hc c1 c3 hM hm hM1 hm3
  simp only [triSet, mem_insert, mem_singleton] at F1 F2 F3 F4 F5 G1 G2 G4
  exact tri_arith hα hβ (h23.trans h12) hαβ k1 k3 F1 F2 F3 F4 F5 G1 G2 G4
lemma child33 {a1 a2 a3 b1 b2 b3 : ℤ} (h12 : a1 < a2) (h23 : a2 < a3) (g12 : b1 < b2)
    (g23 : b2 < b3) {W : Finset ℤ}
    (hW : ∀ w ∈ W, Form {2 * a1, 2 * a2, 2 * a3, 2 * b1 + 1} (-2) w ∧
      Form {2 * a1, 2 * a2, 2 * a3, 2 * b2 + 1} (-2) w ∧
      Form {2 * a1, 2 * a2, 2 * a3, 2 * b3 + 1} (-2) w ∧
      Form {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, 2 * a1} (-2) w) : W.card ≤ 7 := by
  set EC : Finset ℤ := {-(2 * a1 + 2 * a2), -(2 * a1 + 2 * a3), -(2 * a2 + 2 * a3)} with hEC
  set EO : Finset ℤ := {-((2 * b1 + 1) + (2 * b2 + 1)), -((2 * b1 + 1) + (2 * b3 + 1)),
    -((2 * b2 + 1) + (2 * b3 + 1))} with hEO
  set m0 := 2 * a1 - 2 * a2 - 2 * a3 with hm0
  set α := 2 * a2 - 2 * a1 with hα
  set β := 2 * a3 - 2 * a2 with hβ
  set κ := -(4 * a1) with hκ
  have hE : (EC ∩ EO).card ≤ 2 := by
    by_contra hc
    push_neg at hc
    have cE : EC.card ≤ 3 := card_le_three' _ _ _
    have e : EC ∩ EO = EC := eq_of_subset_of_card_le inter_subset_left (by omega)
    have m1 : -(2 * a1 + 2 * a2) ∈ EO := by
      have : -(2 * a1 + 2 * a2) ∈ EC ∩ EO := by rw [e]; simp [hEC]
      exact (mem_inter.mp this).2
    have m2 : -(2 * a1 + 2 * a3) ∈ EO := by
      have : -(2 * a1 + 2 * a3) ∈ EC ∩ EO := by rw [e]; simp [hEC]
      exact (mem_inter.mp this).2
    have m3 : -(2 * a2 + 2 * a3) ∈ EO := by
      have : -(2 * a2 + 2 * a3) ∈ EC ∩ EO := by rw [e]; simp [hEC]
      exact (mem_inter.mp this).2
    simp only [hEO, mem_insert, mem_singleton] at m1 m2 m3
    omega
  have hO := tri_triple (u1 := -(2 * b1 + 1)) (u2 := -(2 * b2 + 1)) (u3 := -(2 * b3 + 1))
    (α := α) (β := β) (κ := κ) (by omega) (by omega) (by omega) (by omega)
  have hsub : W ⊆ (EC ∩ EO) ∪
      ((triSet (-(2 * b1 + 1)) α β κ ∩ triSet (-(2 * b2 + 1)) α β κ ∩
        triSet (-(2 * b3 + 1)) α β κ).image (· + m0)) := by
    intro w hw
    obtain ⟨f1, f2, f3, f4⟩ := hW w hw
    have s1 := tree_split (by omega) (by omega) (by omega) f1
    have s2 := tree_split (by omega) (by omega) (by omega) f2
    have s3 := tree_split (by omega) (by omega) (by omega) f3
    rcases Int.emod_two_eq_zero_or_one w with he | ho
    · refine mem_union_left _ (mem_inter.mpr ⟨?_, ?_⟩)
      · rcases s1.1 he with h | h | h <;> (rw [h]; simp [hEC])
      · rcases tree_splitO (by omega) (by omega) (by omega) f4 he with h | h | h <;>
          (rw [h]; simp [hEO])
    · exact mem_union_right _ (mem_image.mpr ⟨w - m0, mem_inter.mpr ⟨mem_inter.mpr
        ⟨oddSet_tri (s1.2 ho), oddSet_tri (s2.2 ho)⟩, oddSet_tri (s3.2 ho)⟩, by ring⟩)
  have := card_le_card hsub
  have := card_union_le (EC ∩ EO) ((triSet (-(2 * b1 + 1)) α β κ ∩
    triSet (-(2 * b2 + 1)) α β κ ∩ triSet (-(2 * b3 + 1)) α β κ).image (· + m0))
  have := card_image_le (s := triSet (-(2 * b1 + 1)) α β κ ∩ triSet (-(2 * b2 + 1)) α β κ ∩
    triSet (-(2 * b3 + 1)) α β κ) (f := (· + m0))
  omega
theorem childI {Y Z : Finset ℤ} (fY : Free 5 Y) (hY5 : 5 ≤ Y.card)
    (hZ : ∀ z ∈ Z, ∀ H ⊆ Y, H.card = 4 → Aff H → Form H (-2) z) :
    Z.card ≤ 9 ∧ (6 ≤ Y.card → Z.card ≤ 7) := by
  obtain ⟨C, O, r, q, hq, eC, oO, hCne, hOne, hle, hcard, hY, hfree⟩ :=
    normal_form (by omega : 2 ≤ Y.card)
  obtain ⟨fC, -⟩ := hfree 4 fY
  have cC := card_le_four_of_free4 fC
  have hq0 : q ≠ 0 := hq.ne'
  have hdCO : Disjoint C O := disjoint_left.mpr fun x hx hx' => by
    have := eC x hx; have := oO x hx'; omega
  have key : ∀ z ∈ Z, ∀ H ⊆ C ∪ O, H.card = 4 → Aff H →
      ∃ w, z = -2 * r + q * w ∧ Form H (-2) w := by
    intro z hz H hH hHc hHa
    have hHY : H.image (aff r q) ⊆ Y := by rw [hY]; exact image_subset_image hH
    obtain ⟨w, hw, hf⟩ := (form_image_aff hq0).mp
      (hZ z hz _ hHY (by rw [card_image_aff hq0, hHc]) ((aff_image_aff_iff hq0).mpr hHa))
    exact ⟨w, by linarith, hf⟩
  obtain ⟨H0, hH0, hH0c, hH0a⟩ := exists_aff_four (X := C ∪ O)
    (by rw [card_union_of_disjoint hdCO]; omega)
  have hdiv : ∀ z ∈ Z, q ∣ z + 2 * r := fun z hz => by
    obtain ⟨w, hw, -⟩ := key z hz H0 hH0 hH0c hH0a
    exact ⟨w, by rw [hw]; ring⟩
  set W := Z.image (fun z => (z + 2 * r) / q) with hWdef
  have hWc : W.card = Z.card := by
    refine card_image_of_injOn (fun z hz z' hz' he => ?_)
    have h1 := Int.mul_ediv_cancel' (hdiv z hz)
    have h2 := Int.mul_ediv_cancel' (hdiv z' hz')
    rw [he] at h1
    linarith
  have hW : ∀ w ∈ W, ∀ H ⊆ C ∪ O, H.card = 4 → Aff H → Form H (-2) w := by
    intro w hw H hH hHc hHa
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    obtain ⟨w', hw', hf⟩ := key z hz H hH hHc hHa
    have : (z + 2 * r) / q = w' := by
      rw [hw', show -2 * r + q * w' + 2 * r = q * w' by ring]
      exact Int.mul_ediv_cancel_left w' hq0
    rw [this]; exact hf
  rw [← hWc]
  have treeC : ∀ a1 a2 a3 b : ℤ, a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 → 2 * a1 ∈ C → 2 * a2 ∈ C →
      2 * a3 ∈ C → 2 * b + 1 ∈ O → ∀ w ∈ W, Form {2 * a1, 2 * a2, 2 * a3, 2 * b + 1} (-2) w := by
    intro a1 a2 a3 b h12 h13 h23 m1 m2 m3 mb w hw
    refine hW w hw _ (fun x hx => ?_) (card_four_of (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)) (aff_eeeo h12 h13 h23)
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_union_left _ m1
    · exact mem_union_left _ m2
    · exact mem_union_left _ m3
    · exact mem_union_right _ mb
  have treeO : ∀ b1 b2 b3 a : ℤ, b1 ≠ b2 → b1 ≠ b3 → b2 ≠ b3 → 2 * b1 + 1 ∈ O →
      2 * b2 + 1 ∈ O → 2 * b3 + 1 ∈ O → 2 * a ∈ C →
      ∀ w ∈ W, Form {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1, 2 * a} (-2) w := by
    intro b1 b2 b3 a h12 h13 h23 m1 m2 m3 ma w hw
    refine hW w hw _ (fun x hx => ?_) (card_four_of (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)) (aff_oooe h12 h13 h23)
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_union_right _ m1
    · exact mem_union_right _ m2
    · exact mem_union_right _ m3
    · exact mem_union_left _ ma
  rcases (show (C.card = 3 ∧ O.card = 2) ∨ (C.card = 3 ∧ O.card = 3) ∨ (C.card = 4 ∧ O.card = 1) ∨
      (C.card = 4 ∧ 2 ≤ O.card) by omega) with ⟨hC, hO⟩ | ⟨hC, hO⟩ | ⟨hC, hO⟩ | ⟨hC, hO⟩
  ·
    obtain ⟨a1, a2, a3, h12, h23, rfl⟩ := even_three eC hC
    obtain ⟨b, b', hbb, mb, mb'⟩ := odd_two oO (by omega)
    have m1 : 2 * a1 ∈ ({2 * a1, 2 * a2, 2 * a3} : Finset ℤ) := by simp
    have m2 : 2 * a2 ∈ ({2 * a1, 2 * a2, 2 * a3} : Finset ℤ) := by simp
    have m3 : 2 * a3 ∈ ({2 * a1, 2 * a2, 2 * a3} : Finset ℤ) := by simp
    have k : W.card ≤ 9 := by
      rcases lt_or_gt_of_ne hbb with hlt | hlt
      · exact child32 h12 h23 hlt (fun w hw =>
          ⟨treeC a1 a2 a3 b (by omega) (by omega) (by omega) m1 m2 m3 mb w hw,
            treeC a1 a2 a3 b' (by omega) (by omega) (by omega) m1 m2 m3 mb' w hw⟩)
      · exact child32 h12 h23 hlt (fun w hw =>
          ⟨treeC a1 a2 a3 b' (by omega) (by omega) (by omega) m1 m2 m3 mb' w hw,
            treeC a1 a2 a3 b (by omega) (by omega) (by omega) m1 m2 m3 mb w hw⟩)
    exact ⟨k, fun h => by omega⟩
  ·
    obtain ⟨a1, a2, a3, h12, h23, rfl⟩ := even_three eC hC
    obtain ⟨b1, b2, b3, g12, g23, rfl⟩ := odd_three oO hO
    have k := child33 h12 h23 g12 g23 (W := W) (fun w hw =>
      ⟨treeC a1 a2 a3 b1 (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
          (by simp) w hw,
        treeC a1 a2 a3 b2 (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
          (by simp) w hw,
        treeC a1 a2 a3 b3 (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
          (by simp) w hw,
        treeO b1 b2 b3 a1 (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
          (by simp) w hw⟩)
    exact ⟨by omega, fun _ => k⟩
  ·
    obtain ⟨e1, e2, e3, e4, h12, h23, h34, rfl⟩ := even_four eC hC
    have hrel : e1 + e4 = e2 + e3 := by
      by_contra hne
      exact fC _ (subset_refl _) hC ((aff_four_iff (by omega) (by omega) (by omega)).mpr
        (by omega))
    obtain ⟨y, hy⟩ := hOne
    obtain ⟨b, rfl⟩ : ∃ b, y = 2 * b + 1 := ⟨y / 2, by have := oO y hy; omega⟩
    have k := child4 h12 h23 h34 hrel (W := W) (fun w hw =>
      ⟨treeC e1 e2 e3 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp) hy w hw,
        treeC e1 e2 e4 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp) hy w hw⟩)
    exact ⟨k, fun h => by omega⟩
  ·
    obtain ⟨e1, e2, e3, e4, h12, h23, h34, rfl⟩ := even_four eC hC
    have hrel : e1 + e4 = e2 + e3 := by
      by_contra hne
      exact fC _ (subset_refl _) hC ((aff_four_iff (by omega) (by omega) (by omega)).mpr
        (by omega))
    obtain ⟨b, b', hbb, mb, mb'⟩ := odd_two oO (by omega)
    have k : W.card ≤ 7 := by
      rcases lt_or_gt_of_ne hbb with hlt | hlt
      · exact child42 h12 h23 h34 hrel hlt (fun w hw =>
          ⟨treeC e1 e2 e3 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
              mb w hw,
            treeC e1 e2 e3 b' (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
              mb' w hw,
            treeC e1 e2 e4 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
              mb w hw,
            treeC e1 e3 e4 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
              mb w hw⟩)
      · exact child42 h12 h23 h34 hrel hlt (fun w hw =>
          ⟨treeC e1 e2 e3 b' (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
              mb' w hw,
            treeC e1 e2 e3 b (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
              mb w hw,
            treeC e1 e2 e4 b' (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
              mb' w hw,
            treeC e1 e3 e4 b' (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
              mb' w hw⟩)
    exact ⟨by omega, fun _ => k⟩
lemma trans_L {T D P Bt Bd : Finset ℤ} {tr dc : ℤ}
    (hov : ∀ t ∈ T, ∀ d ∈ D, t + dc = tr + d → t = tr)
    (hc : ∀ t ∈ T, t ∉ Bt → t + dc ∈ P) (hr : ∀ d ∈ D, d ∉ Bd → tr + d ∈ P) :
    T.card + D.card ≤ P.card + 1 + Bt.card + Bd.card := by
  classical
  have h1 : (T \ Bt).image (· + dc) ⊆ P := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht1, ht2⟩ := mem_sdiff.mp ht
    exact hc t ht1 ht2
  have h2 : (D \ Bd).image (tr + ·) ⊆ P := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hd1, hd2⟩ := mem_sdiff.mp hd
    exact hr d hd1 hd2
  have h3 : (T \ Bt).image (· + dc) ∩ (D \ Bd).image (tr + ·) ⊆ {tr + dc} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx1
    obtain ⟨d, hd, he⟩ := mem_image.mp hx2
    have := hov t (mem_sdiff.mp ht).1 d (mem_sdiff.mp hd).1 he.symm
    rw [mem_singleton, this]
  have c1 : ((T \ Bt).image (· + dc)).card = (T \ Bt).card :=
    card_image_of_injective _ (add_left_injective _)
  have c2 : ((D \ Bd).image (tr + ·)).card = (D \ Bd).card :=
    card_image_of_injective _ (add_right_injective _)
  have s1 : T.card ≤ (T \ Bt).card + Bt.card := card_le_card_sdiff_add_card
  have s2 : D.card ≤ (D \ Bd).card + Bd.card := card_le_card_sdiff_add_card
  have h4 := card_union_add_card_inter ((T \ Bt).image (· + dc)) ((D \ Bd).image (tr + ·))
  have h5 := card_le_card (union_subset h1 h2)
  have h6 := card_le_card h3
  rw [card_singleton] at h6
  omega
lemma filter_split {S : Finset ℤ} {δ c : ℤ} :
    (S.filter (fun s => c ≤ s + δ)).card + (S.filter (fun s => s + δ ≤ c)).card ≤ S.card + 1 := by
  classical
  have h1 := card_union_add_card_inter (S.filter (fun s => c ≤ s + δ))
    (S.filter (fun s => s + δ ≤ c))
  have h2 : S.filter (fun s => c ≤ s + δ) ∪ S.filter (fun s => s + δ ≤ c) ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have h3 : S.filter (fun s => c ≤ s + δ) ∩ S.filter (fun s => s + δ ≤ c) ⊆ {c - δ} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    have := (mem_filter.mp hx1).2
    have := (mem_filter.mp hx2).2
    rw [mem_singleton]
    omega
  have h4 := card_le_card h2
  have h5 := card_le_card h3
  rw [card_singleton] at h5
  omega
lemma trans_exc2 {T D P S : Finset ℤ} {δ : ℤ}
    (h : ∀ t ∈ T, ∀ d ∈ D, t + d ∈ P ∨ t - d - δ ∈ S) :
    T.card + D.card ≤ P.card + S.card + 2 ∨ T.card = 0 ∨ D.card = 0 := by
  classical
  rcases T.eq_empty_or_nonempty with hT | hT
  · right; left; rw [hT]; rfl
  rcases D.eq_empty_or_nonempty with hD | hD
  · right; right; rw [hD]; rfl
  left
  set t0 := T.min' hT with ht0d
  set t1 := T.max' hT with ht1d
  set d0 := D.min' hD with hd0d
  set d1 := D.max' hD with hd1d
  have mt0 : t0 ∈ T := min'_mem T hT
  have mt1 : t1 ∈ T := max'_mem T hT
  have md0 : d0 ∈ D := min'_mem D hD
  have md1 : d1 ∈ D := max'_mem D hD
  have lt0 : ∀ t ∈ T, t0 ≤ t := fun t ht => min'_le T t ht
  have lt1 : ∀ t ∈ T, t ≤ t1 := fun t ht => le_max' T t ht
  have ld0 : ∀ d ∈ D, d0 ≤ d := fun d hd => min'_le D d hd
  have ld1 : ∀ d ∈ D, d ≤ d1 := fun d hd => le_max' D d hd
  have L1 := trans_L (P := P) (Bt := T.filter (fun t => t - d0 - δ ∈ S))
    (Bd := D.filter (fun d => t1 - d - δ ∈ S)) (tr := t1) (dc := d0)
    (fun t ht d hd he => by have := lt1 t ht; have := ld0 d hd; omega)
    (fun t ht hn => (h t ht d0 md0).resolve_right fun hs => hn (mem_filter.mpr ⟨ht, hs⟩))
    (fun d hd hn => (h t1 mt1 d hd).resolve_right fun hs => hn (mem_filter.mpr ⟨hd, hs⟩))
  have L2 := trans_L (P := P) (Bt := T.filter (fun t => t - d1 - δ ∈ S))
    (Bd := D.filter (fun d => t0 - d - δ ∈ S)) (tr := t0) (dc := d1)
    (fun t ht d hd he => by have := lt0 t ht; have := ld1 d hd; omega)
    (fun t ht hn => (h t ht d1 md1).resolve_right fun hs => hn (mem_filter.mpr ⟨ht, hs⟩))
    (fun d hd hn => (h t0 mt0 d hd).resolve_right fun hs => hn (mem_filter.mpr ⟨hd, hs⟩))
  have b1 : (T.filter (fun t => t - d0 - δ ∈ S)).card ≤
      (S.filter (fun s => t0 - d0 ≤ s + δ)).card := by
    rw [← card_image_of_injective _ (fun x y hxy => by simpa using hxy :
      Function.Injective (fun t : ℤ => t - d0 - δ))]
    refine card_le_card fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht1', hs⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hs, by have := lt0 t ht1'; omega⟩
  have b2 : (D.filter (fun d => t1 - d - δ ∈ S)).card ≤
      (S.filter (fun s => t1 - d1 ≤ s + δ)).card := by
    rw [← card_image_of_injective _ (fun x y hxy => by simpa using hxy :
      Function.Injective (fun d : ℤ => t1 - d - δ))]
    refine card_le_card fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hd1', hs⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hs, by have := ld1 d hd1'; omega⟩
  have b3 : (T.filter (fun t => t - d1 - δ ∈ S)).card ≤
      (S.filter (fun s => s + δ ≤ t1 - d1)).card := by
    rw [← card_image_of_injective _ (fun x y hxy => by simpa using hxy :
      Function.Injective (fun t : ℤ => t - d1 - δ))]
    refine card_le_card fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht1', hs⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hs, by have := lt1 t ht1'; omega⟩
  have b4 : (D.filter (fun d => t0 - d - δ ∈ S)).card ≤
      (S.filter (fun s => s + δ ≤ t0 - d0)).card := by
    rw [← card_image_of_injective _ (fun x y hxy => by simpa using hxy :
      Function.Injective (fun d : ℤ => t0 - d - δ))]
    refine card_le_card fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hd1', hs⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hs, by have := ld0 d hd1'; omega⟩
  have e1 := filter_split (S := S) (δ := δ) (c := t0 - d0)
  have e2 := filter_split (S := S) (δ := δ) (c := t1 - d1)
  omega
lemma card_add_one_of {X P : Finset ℤ} {a : ℤ} (hX : X ⊆ P) (ha : a ∈ P) (hn : a ∉ X) :
    X.card + 1 ≤ P.card := by
  have := card_le_card (insert_subset ha hX)
  rwa [card_insert_of_notMem hn] at this
lemma card_add_two_of {X P : Finset ℤ} {a b : ℤ} (hX : X ⊆ P) (ha : a ∈ P) (hb : b ∈ P)
    (hna : a ∉ X) (hnb : b ∉ X) (hab : a ≠ b) : X.card + 2 ≤ P.card := by
  have h1 : b ∉ insert a X := by
    rw [mem_insert]; push Not; exact ⟨fun h => hab h.symm, hnb⟩
  have := card_le_card (insert_subset hb (insert_subset ha hX))
  rw [card_insert_of_notMem h1, card_insert_of_notMem hna] at this
  omega
lemma sum_image_add (X : Finset ℤ) (c : ℤ) :
    ∑ x ∈ X.image (· + c), x = ∑ x ∈ X, x + X.card * c := by
  rw [sum_image (fun x _ y _ h => by simpa using h), sum_add_distrib, sum_const, nsmul_eq_mul]
lemma row3 {T P K : Finset ℤ} {d1 d2 d3 : ℤ} (h12 : d1 < d2) (h23 : d2 < d3)
    (hP6 : P.card ≤ 6) (cK : K.card ≤ 3)
    (hone : ∀ t ∈ T, ∀ d d' : ℤ, (d = d1 ∨ d = d2 ∨ d = d3) → (d' = d1 ∨ d' = d2 ∨ d' = d3) →
      t + d ∉ P → t + d' ∉ P → d = d')
    (dg : ∀ t ∈ T, ∀ d : ℤ, (d = d1 ∨ d = d2 ∨ d = d3) → t + d ∉ P → t - d ∈ K) :
    T.card ≤ P.card + 1 := by
  classical
  rcases T.eq_empty_or_nonempty with hT | hT
  · rw [hT, card_empty]; omega
  by_contra hlt
  have hlt' : P.card + 2 ≤ T.card := by omega
  set t0 := T.min' hT with ht0d
  set t1 := T.max' hT with ht1d
  have mt0 : t0 ∈ T := min'_mem T hT
  have mt1 : t1 ∈ T := max'_mem T hT
  have lt0 : ∀ t ∈ T, t0 ≤ t := fun t ht => min'_le T t ht
  have lt1 : ∀ t ∈ T, t ≤ t1 := fun t ht => le_max' T t ht
  set A := T.filter (fun t => t + d1 ∉ P) with hA
  set B := T.filter (fun t => t + d2 ∉ P) with hB
  set Cc := T.filter (fun t => t + d3 ∉ P) with hC
  have sA : A ⊆ T := filter_subset _ _
  have sB : B ⊆ T := filter_subset _ _
  have sC : Cc ⊆ T := filter_subset _ _
  have injS : ∀ c : ℤ, Function.Injective (fun t : ℤ => t - c) :=
    fun c x y hxy => by simpa using hxy
  have iA : A.image (fun t => t - d1) ⊆ K := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht', hn⟩ := mem_filter.mp ht
    exact dg t ht' d1 (Or.inl rfl) hn
  have iB : B.image (fun t => t - d2) ⊆ K := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht', hn⟩ := mem_filter.mp ht
    exact dg t ht' d2 (Or.inr (Or.inl rfl)) hn
  have iC : Cc.image (fun t => t - d3) ⊆ K := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht', hn⟩ := mem_filter.mp ht
    exact dg t ht' d3 (Or.inr (Or.inr rfl)) hn
  have ciA := card_image_of_injective A (injS d1)
  have ciB := card_image_of_injective B (injS d2)
  have ciC := card_image_of_injective Cc (injS d3)
  have cA : A.card ≤ 3 := by have := card_le_card iA; omega
  have cB : B.card ≤ 3 := by have := card_le_card iB; omega
  have cC : Cc.card ≤ 3 := by have := card_le_card iC; omega
  have b1 : ∀ t ∈ T, t + d1 ∉ P → t ∈ A := fun t ht hn => mem_filter.mpr ⟨ht, hn⟩
  have b2 : ∀ t ∈ T, t + d2 ∉ P → t ∈ B := fun t ht hn => mem_filter.mpr ⟨ht, hn⟩
  have b3 : ∀ t ∈ T, t + d3 ∉ P → t ∈ Cc := fun t ht hn => mem_filter.mpr ⟨ht, hn⟩
  have nA : ∀ t ∈ A, t + d1 ∉ P := fun t ht => (mem_filter.mp ht).2
  have nB : ∀ t ∈ B, t + d2 ∉ P := fun t ht => (mem_filter.mp ht).2
  have nC : ∀ t ∈ Cc, t + d3 ∉ P := fun t ht => (mem_filter.mp ht).2
  have dAB : Disjoint A B := disjoint_left.mpr fun t ha hb => by
    have := hone t (sA ha) d1 d2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (nA t ha) (nB t hb); omega
  have dAC : Disjoint A Cc := disjoint_left.mpr fun t ha hc => by
    have := hone t (sA ha) d1 d3 (Or.inl rfl) (Or.inr (Or.inr rfl)) (nA t ha) (nC t hc); omega
  have dBC : Disjoint B Cc := disjoint_left.mpr fun t hb hc => by
    have := hone t (sB hb) d2 d3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (nB t hb) (nC t hc)
    omega
  set X1 := (T \ A).image (· + d1) with hX1
  set X2 := (T \ Cc).image (· + d3) with hX2
  set X3 := (T \ B).image (· + d2) with hX3
  have sX1 : X1 ⊆ P := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht', hn⟩ := mem_sdiff.mp ht
    by_contra hc; exact hn (b1 t ht' hc)
  have sX2 : X2 ⊆ P := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht', hn⟩ := mem_sdiff.mp ht
    by_contra hc; exact hn (b3 t ht' hc)
  have sX3 : X3 ⊆ P := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨ht', hn⟩ := mem_sdiff.mp ht
    by_contra hc; exact hn (b2 t ht' hc)
  have cX1 : X1.card + A.card = T.card := by
    rw [hX1, card_image_of_injective _ (add_left_injective _), card_sdiff_add_card_eq_card sA]
  have cX2 : X2.card + Cc.card = T.card := by
    rw [hX2, card_image_of_injective _ (add_left_injective _), card_sdiff_add_card_eq_card sC]
  have cX3 : X3.card + B.card = T.card := by
    rw [hX3, card_image_of_injective _ (add_left_injective _), card_sdiff_add_card_eq_card sB]
  have hi1 : ∀ e, t1 + d1 < e → e ∉ X1 := by
    intro e he hm
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
    have := lt1 t (mem_sdiff.mp ht).1; omega
  have hi2 : ∀ e, e < t0 + d3 → e ∉ X2 := by
    intro e he hm
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
    have := lt0 t (mem_sdiff.mp ht).1; omega
  have r1 : t1 + d2 ∈ P ∨ t1 + d3 ∈ P := by
    by_contra hc
    push Not at hc
    have := hone t1 mt1 d2 d3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hc.1 hc.2; omega
  have r0 : t0 + d1 ∈ P ∨ t0 + d2 ∈ P := by
    by_contra hc
    push Not at hc
    have := hone t0 mt0 d1 d2 (Or.inl rfl) (Or.inr (Or.inl rfl)) hc.1 hc.2; omega
  have nb1 : ¬ (t1 + d2 ∈ P ∧ t1 + d3 ∈ P) := by
    rintro ⟨h2, h3⟩
    have := card_add_two_of sX1 h2 h3 (hi1 _ (by omega)) (hi1 _ (by omega)) (by omega)
    omega
  have nb0 : ¬ (t0 + d1 ∈ P ∧ t0 + d2 ∈ P) := by
    rintro ⟨h1, h2⟩
    have := card_add_two_of sX2 h1 h2 (hi2 _ (by omega)) (hi2 _ (by omega)) (by omega)
    omega
  have eA : A.card = 3 := by
    rcases r1 with h | h
    · have := card_add_one_of sX1 h (hi1 _ (by omega)); omega
    · have := card_add_one_of sX1 h (hi1 _ (by omega)); omega
  have eC : Cc.card = 3 := by
    rcases r0 with h | h
    · have := card_add_one_of sX2 h (hi2 _ (by omega)); omega
    · have := card_add_one_of sX2 h (hi2 _ (by omega)); omega
  have kA : A.image (fun t => t - d1) = K :=
    eq_of_subset_of_card_le iA (by omega)
  have kC : Cc.image (fun t => t - d3) = K :=
    eq_of_subset_of_card_le iC (by omega)
  have g12 : t1 + d2 ∈ P := by
    by_contra hn
    have hk := dg t1 mt1 d2 (Or.inr (Or.inl rfl)) hn
    rw [← kC] at hk
    obtain ⟨x, hx, hxe⟩ := mem_image.mp hk
    have := lt1 x (sC hx); omega
  have g02 : t0 + d2 ∈ P := by
    by_contra hn
    have hk := dg t0 mt0 d2 (Or.inr (Or.inl rfl)) hn
    rw [← kA] at hk
    obtain ⟨x, hx, hxe⟩ := mem_image.mp hk
    have := lt0 x (sA hx); omega
  have g13 : t1 + d3 ∉ P := fun h => nb1 ⟨g12, h⟩
  have g01 : t0 + d1 ∉ P := fun h => nb0 ⟨h, g02⟩
  have t1C : t1 ∈ Cc := b3 t1 mt1 g13
  have t0A : t0 ∈ A := b1 t0 mt0 g01
  have hB2 : 2 ≤ B.card := by have := card_le_card sX3; omega
  have hABC : A.card + B.card + Cc.card ≤ T.card := by
    have h1 := card_union_of_disjoint dAB
    have h2 := card_union_of_disjoint (disjoint_union_left.mpr ⟨dAC, dBC⟩)
    have h3 := card_le_card (union_subset (union_subset sA sB) sC)
    omega
  have c1' := card_add_one_of sX1 g12 (hi1 _ (by omega))
  have c2' := card_add_one_of sX2 g02 (hi2 _ (by omega))
  have hT8 : T.card = 8 := by omega
  have hP6' : P.card = 6 := by omega
  have eP1 : insert (t1 + d2) X1 = P :=
    eq_of_subset_of_card_le (insert_subset g12 sX1)
      (by rw [card_insert_of_notMem (hi1 _ (by omega))]; omega)
  have eP2 : insert (t0 + d2) X2 = P :=
    eq_of_subset_of_card_le (insert_subset g02 sX2)
      (by rw [card_insert_of_notMem (hi2 _ (by omega))]; omega)
  have tAC : ∀ a ∈ A, a + (d3 - d1) ∈ Cc := by
    intro a ha
    have hk : a - d1 ∈ K := by rw [← kA]; exact mem_image_of_mem _ ha
    rw [← kC] at hk
    obtain ⟨x, hx, hxe⟩ := mem_image.mp hk
    have hxe' : x - d3 = a - d1 := hxe
    have : x = a + (d3 - d1) := by omega
    rw [← this]; exact hx
  have eAC : A.image (· + (d3 - d1)) = Cc :=
    eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; exact tAC a ha)
      (by rw [card_image_of_injective _ (add_left_injective _)]; omega)
  have sAC : ∑ x ∈ Cc, x = ∑ x ∈ A, x + 3 * (d3 - d1) := by
    rw [← eAC, sum_image_add, eA]; push_cast; ring
  have sP1 : ∑ x ∈ P, x = t1 + d2 + (∑ x ∈ T, x - ∑ x ∈ A, x) + 5 * d1 := by
    rw [← eP1, sum_insert (hi1 _ (by omega)), hX1, sum_image_add]
    have h1 := sum_sdiff (f := fun x : ℤ => x) sA
    have h2 : (T \ A).card = 5 := by have := card_sdiff_add_card_eq_card sA; omega
    rw [h2]; push_cast; linarith
  have sP2 : ∑ x ∈ P, x = t0 + d2 + (∑ x ∈ T, x - ∑ x ∈ Cc, x) + 5 * d3 := by
    rw [← eP2, sum_insert (hi2 _ (by omega)), hX2, sum_image_add]
    have h1 := sum_sdiff (f := fun x : ℤ => x) sC
    have h2 : (T \ Cc).card = 5 := by have := card_sdiff_add_card_eq_card sC; omega
    rw [h2]; push_cast; linarith
  have key : t1 = t0 + 2 * (d3 - d1) := by linarith
  have m1 : t0 + (d3 - d1) ∈ Cc := tAC t0 t0A
  have m2 : t0 + (d3 - d1) ∈ A := by
    rw [← eAC] at t1C
    obtain ⟨a, ha, hae⟩ := mem_image.mp t1C
    have hae' : a + (d3 - d1) = t1 := hae
    have : a = t0 + (d3 - d1) := by omega
    rw [← this]; exact ha
  exact disjoint_left.mp dAC m2 m1
lemma three_sorted {D : Finset ℤ} (hD : 3 ≤ D.card) :
    ∃ d1 d2 d3 : ℤ, d1 ∈ D ∧ d2 ∈ D ∧ d3 ∈ D ∧ d1 < d2 ∧ d2 < d3 := by
  obtain ⟨E, hE, hEc⟩ := exists_subset_card_eq hD
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hEc
  have mx : x ∈ D := hE (by simp)
  have my : y ∈ D := hE (by simp)
  have mz : z ∈ D := hE (by simp)
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxz with h3 | h3
  all_goals first
    | exact ⟨x, y, z, mx, my, mz, by omega, by omega⟩
    | exact ⟨x, z, y, mx, mz, my, by omega, by omega⟩
    | exact ⟨y, x, z, my, mx, mz, by omega, by omega⟩
    | exact ⟨y, z, x, my, mz, mx, by omega, by omega⟩
    | exact ⟨z, x, y, mz, mx, my, by omega, by omega⟩
    | exact ⟨z, y, x, mz, my, mx, by omega, by omega⟩
def triG (k1 k2 k3 : ℤ) : Finset ℤ :=
  {-k1, -k2, -k3, k1 - k2 - k3, k2 - k1 - k3, k3 - k1 - k2}
def triE (k1 k2 k3 : ℤ) : Finset ℤ := {-(k1 + k2), -(k1 + k3), -(k2 + k3)}
def triX (k1 k2 k3 a b : ℤ) : Finset ℤ :=
  (triE k1 k2 k3).image (· - a) ∩ (triE k1 k2 k3).image (· - b)
lemma mem_triE {k1 k2 k3 w : ℤ} :
    w ∈ triE k1 k2 k3 ↔ w = -(k1 + k2) ∨ w = -(k1 + k3) ∨ w = -(k2 + k3) := by
  simp [triE]
lemma mem_triX {k1 k2 k3 a b w : ℤ} :
    w ∈ triX k1 k2 k3 a b ↔ w + a ∈ triE k1 k2 k3 ∧ w + b ∈ triE k1 k2 k3 := by
  simp only [triX, mem_inter, mem_image]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, ⟨f, hf, hfe⟩⟩
    refine ⟨by simpa using he, ?_⟩
    have : e - a + b = f := by linarith
    rw [this]; exact hf
  · rintro ⟨h1, h2⟩
    exact ⟨⟨w + a, h1, by ring⟩, ⟨w + b, h2, by ring⟩⟩
lemma triX_card_le_one {k1 k2 k3 a b : ℤ} (h12 : k1 < k2) (h23 : k2 < k3)
    (hna : k2 - k1 ≠ k3 - k2) (hab : a ≠ b) : (triX k1 k2 k3 a b).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  rw [mem_triX, mem_triE, mem_triE] at hx hy
  omega
lemma diffE {k1 g p p' w : ℤ} (hne : p ≠ p')
    (h1 : w + p ∈ triE k1 (k1 + g) (k1 + 2 * g)) (h2 : w + p' ∈ triE k1 (k1 + g) (k1 + 2 * g)) :
    p' = p + g ∨ p' = p - g ∨ p' = p + 2 * g ∨ p' = p - 2 * g := by
  rw [mem_triE] at h1 h2
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  all_goals first
    | (exfalso; omega)
    | (left; omega)
    | (right; left; omega)
    | (right; right; left; omega)
    | (right; right; right; omega)
lemma midE {k1 g p p' m w : ℤ} (hg : 0 < g) (hm : 2 * m = p + p')
    (hd : p' = p + 2 * g ∨ p' = p - 2 * g)
    (h1 : w + p ∈ triE k1 (k1 + g) (k1 + 2 * g)) (h2 : w + p' ∈ triE k1 (k1 + g) (k1 + 2 * g)) :
    w + m ∈ triE k1 (k1 + g) (k1 + 2 * g) := by
  rw [mem_triE] at h1 h2 ⊢
  right; left
  rcases hd with hd | hd <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    omega
lemma triX_ap {k1 k2 k3 o1 o2 o3 : ℤ} (h12 : k1 < k2) (hap : k2 - k1 = k3 - k2)
    (ho12 : o1 ≠ o2) (ho13 : o1 ≠ o3) (ho23 : o2 ≠ o3) :
    (triX k1 k2 k3 o1 o2 ∪ triX k1 k2 k3 o1 o3 ∪ triX k1 k2 k3 o2 o3).card ≤ 3 := by
  classical
  have cE : ∀ c : ℤ, ((triE k1 k2 k3).image (· - c)).card ≤ 3 := fun c =>
    card_image_le.trans card_le_three
  by_cases e23 : triX k1 k2 k3 o2 o3 = ∅
  · refine (card_le_card ?_).trans (cE o1)
    rw [e23, union_empty]
    exact union_subset inter_subset_left inter_subset_left
  by_cases e13 : triX k1 k2 k3 o1 o3 = ∅
  · refine (card_le_card ?_).trans (cE o2)
    rw [e13, union_empty]
    exact union_subset inter_subset_right inter_subset_left
  by_cases e12 : triX k1 k2 k3 o1 o2 = ∅
  · refine (card_le_card ?_).trans (cE o3)
    rw [e12, empty_union]
    exact union_subset inter_subset_right inter_subset_right
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr e12
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr e13
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr e23
  obtain ⟨g, hg, rfl⟩ : ∃ g, 0 < g ∧ k2 = k1 + g := ⟨k2 - k1, by omega, by ring⟩
  obtain rfl : k3 = k1 + 2 * g := by omega
  rw [mem_triX] at hx hy hz
  have f12 := diffE ho12 hx.1 hx.2
  have f13 := diffE ho13 hy.1 hy.2
  have f23 := diffE ho23 hz.1 hz.2
  clear hx hy hz
  have sub : ∀ c : ℤ, (∀ w, ((w + o1 ∈ triE k1 (k1 + g) (k1 + 2 * g) ∧
      w + o2 ∈ triE k1 (k1 + g) (k1 + 2 * g)) ∨
      (w + o1 ∈ triE k1 (k1 + g) (k1 + 2 * g) ∧ w + o3 ∈ triE k1 (k1 + g) (k1 + 2 * g)) ∨
      (w + o2 ∈ triE k1 (k1 + g) (k1 + 2 * g) ∧ w + o3 ∈ triE k1 (k1 + g) (k1 + 2 * g))) →
        w + c ∈ triE k1 (k1 + g) (k1 + 2 * g)) →
      (triX k1 (k1 + g) (k1 + 2 * g) o1 o2 ∪ triX k1 (k1 + g) (k1 + 2 * g) o1 o3 ∪
        triX k1 (k1 + g) (k1 + 2 * g) o2 o3).card ≤ 3 := by
    intro c hc
    refine (card_le_card fun w hw => ?_).trans (cE c)
    rw [mem_union, mem_union, mem_triX, mem_triX, mem_triX] at hw
    exact mem_image.mpr ⟨w + c, hc w (or_assoc.mp hw), by ring⟩
  rcases f12 with h1 | h1 | h1 | h1 <;> rcases f13 with h2 | h2 | h2 | h2
  all_goals first
    | (exfalso; rcases f23 with h3 | h3 | h3 | h3 <;> omega)
    | (have hm : 2 * o2 = o1 + o3 := by omega
       have hd : o3 = o1 + 2 * g ∨ o3 = o1 - 2 * g := by omega
       exact sub o2 fun w hw => by
         rcases hw with h | h | h
         · exact h.2
         · exact midE hg hm hd h.1 h.2
         · exact h.1)
    | (have hm : 2 * o1 = o2 + o3 := by omega
       have hd : o3 = o2 + 2 * g ∨ o3 = o2 - 2 * g := by omega
       exact sub o1 fun w hw => by
         rcases hw with h | h | h
         · exact h.1
         · exact h.1
         · exact midE hg hm hd h.1 h.2)
    | (have hm : 2 * o3 = o1 + o2 := by omega
       have hd : o2 = o1 + 2 * g ∨ o2 = o1 - 2 * g := by omega
       exact sub o3 fun w hw => by
         rcases hw with h | h | h
         · exact midE hg hm hd h.1 h.2
         · exact h.2
         · exact h.2)
lemma triBlock {S D : Finset ℤ} {k1 k2 k3 o1 o2 o3 : ℤ} (h12 : k1 < k2) (h23 : k2 < k3)
    (ho12 : o1 ≠ o2) (ho13 : o1 ≠ o3) (ho23 : o2 ≠ o3) (hD : 3 ≤ D.card)
    (hpar : ∀ s ∈ S, ∀ d ∈ D, (s + d) % 2 = 0)
    (h : ∀ s ∈ S, ∃ a b : ℤ, ((a = o1 ∧ b = o2) ∨ (a = o1 ∧ b = o3) ∨ (a = o2 ∧ b = o3)) ∧
      ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v →
        u ∈ triG k1 k2 k3 ∨ (v + a ∈ triE k1 k2 k3 ∧ v + b ∈ triE k1 k2 k3)) :
    S.card ≤ 7 := by
  classical
  obtain ⟨d1, d2, d3, m1, m2, m3, l12, l23⟩ := three_sorted hD
  choose a b hab hcell using h
  set P := (triG k1 k2 k3).image (2 * ·) with hP
  set X := triX k1 k2 k3 o1 o2 ∪ triX k1 k2 k3 o1 o3 ∪ triX k1 k2 k3 o2 o3 with hX
  have inj2 : Function.Injective (fun x : ℤ => 2 * x) := fun x y h => by simpa using h
  have bad : ∀ s (hs : s ∈ S), ∀ d ∈ D, s + d ∉ P →
      s - d = 2 * ((s - d) / 2) ∧ (s - d) / 2 ∈ triX k1 k2 k3 (a s hs) (b s hs) := by
    intro s hs d hd hn
    have e1 : s + d = 2 * ((s + d) / 2) := by have := hpar s hs d hd; omega
    have e2 : s - d = 2 * ((s - d) / 2) := by have := hpar s hs d hd; omega
    refine ⟨e2, ?_⟩
    rcases hcell s hs d hd _ _ e1 e2 with hu | hv
    · exact absurd (mem_image.mpr ⟨_, hu, e1.symm⟩) hn
    · exact mem_triX.mpr hv
  have subX : ∀ s (hs : s ∈ S), triX k1 k2 k3 (a s hs) (b s hs) ⊆ X := by
    intro s hs
    rcases hab s hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb, hX]
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_right
  have dgX : ∀ s ∈ S, ∀ d ∈ D, s + d ∉ P → s - d ∈ X.image (2 * ·) := by
    intro s hs d hd hn
    obtain ⟨e2, hm⟩ := bad s hs d hd hn
    exact mem_image.mpr ⟨_, subX s hs hm, e2.symm⟩
  have hD3 : (({d1, d2, d3} : Finset ℤ)).card = 3 := by
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
      card_singleton]
  have mD : ∀ d, (d = d1 ∨ d = d2 ∨ d = d3) → d ∈ D := by
    rintro d (rfl | rfl | rfl) <;> assumption
  by_cases hap : k2 - k1 = k3 - k2
  ·
    have cG : (triG k1 k2 k3).card ≤ 5 := by
      have : triG k1 k2 k3 ⊆ {-k1, -k2, -k3, k1 - k2 - k3, k3 - k1 - k2} := by
        intro x hx
        simp only [triG, mem_insert, mem_singleton] at hx ⊢
        omega
      exact (card_le_card this).trans card_le_five
    have cP : P.card ≤ 5 := card_image_le.trans cG
    have cX : (X.image (2 * ·)).card ≤ 3 :=
      card_image_le.trans (triX_ap h12 hap ho12 ho13 ho23)
    have := trans_exc2 (T := S) (D := {d1, d2, d3}) (P := P) (S := X.image (2 * ·)) (δ := 0)
      (fun s hs d hd => by
        have hd' : d ∈ D := mD d (by simpa using hd)
        by_cases hn : s + d ∈ P
        · exact Or.inl hn
        · right; rw [sub_zero]; exact dgX s hs d hd' hn)
    rw [hD3] at this
    omega
  ·
    have cG : (triG k1 k2 k3).card ≤ 6 := card_le_six
    have cP : P.card ≤ 6 := card_image_le.trans cG
    have c1 := triX_card_le_one (a := o1) (b := o2) h12 h23 hap ho12
    have c2 := triX_card_le_one (a := o1) (b := o3) h12 h23 hap ho13
    have c3 := triX_card_le_one (a := o2) (b := o3) h12 h23 hap ho23
    have cX : (X.image (2 * ·)).card ≤ 3 := by
      refine card_image_le.trans ?_
      rw [hX]
      have := card_union_le (triX k1 k2 k3 o1 o2 ∪ triX k1 k2 k3 o1 o3) (triX k1 k2 k3 o2 o3)
      have := card_union_le (triX k1 k2 k3 o1 o2) (triX k1 k2 k3 o1 o3)
      omega
    have := row3 (T := S) (P := P) (K := X.image (2 * ·)) l12 l23 cP cX
      (fun s hs d d' hd hd' hn hn' => by
        obtain ⟨e, hm⟩ := bad s hs d (mD d hd) hn
        obtain ⟨e', hm'⟩ := bad s hs d' (mD d' hd') hn'
        have hne : a s hs ≠ b s hs := by
          rcases hab s hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> assumption
        have := card_le_one.mp (triX_card_le_one h12 h23 hap hne) _ hm _ hm'
        omega)
      (fun s hs d hd hn => dgX s hs d (mD d hd) hn)
    omega
lemma form3_m1 {k1 k2 k3 w : ℤ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (h : Form {k1, k2, k3} (-1) w) : w ∈ triG k1 k2 k3 := by
  have n1 : k1 ∉ ({k2, k3} : Finset ℤ) := by simp only [mem_insert, mem_singleton]; omega
  have n2 : k2 ∉ ({k3} : Finset ℤ) := by simp only [mem_singleton]; omega
  simp only [form_insert n1, form_insert n2, form_singleton] at h
  simp only [triG, mem_insert, mem_singleton]
  omega
lemma form3_m2 {k1 k2 k3 w : ℤ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (h : Form {k1, k2, k3} (-2) w) : w ∈ triE k1 k2 k3 := by
  have n1 : k1 ∉ ({k2, k3} : Finset ℤ) := by simp only [mem_insert, mem_singleton]; omega
  have n2 : k2 ∉ ({k3} : Finset ℤ) := by simp only [mem_singleton]; omega
  simp only [form_insert n1, form_insert n2, form_singleton] at h
  simp only [triE, mem_insert, mem_singleton]
  omega
lemma tree3_u {k1 k2 k3 o u c : ℤ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (p1 : k1 % 2 = c % 2) (p2 : k2 % 2 = c % 2) (p3 : k3 % 2 = c % 2) (po : o % 2 ≠ c % 2)
    (hu : u % 2 = c % 2) (h : Form (insert o {k1, k2, k3}) (-1) u) : u ∈ triG k1 k2 k3 := by
  have no : o ∉ ({k1, k2, k3} : Finset ℤ) := by
    simp only [mem_insert, mem_singleton]; omega
  have hK : ∀ x ∈ ({k1, k2, k3} : Finset ℤ), x % 2 = c % 2 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  rcases (form_insert no).mp h with h1 | h1 | h1
  · exact form3_m1 h12 h13 h23 h1
  · have := form_parity hK h1; omega
  · have := form_parity hK h1; omega
lemma tree3_v {k1 k2 k3 o v c : ℤ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (p1 : k1 % 2 = c % 2) (p2 : k2 % 2 = c % 2) (p3 : k3 % 2 = c % 2) (po : o % 2 ≠ c % 2)
    (hv : v % 2 ≠ c % 2) (h : Form (insert o {k1, k2, k3}) (-3) v) :
    v + o ∈ triE k1 k2 k3 := by
  have no : o ∉ ({k1, k2, k3} : Finset ℤ) := by
    simp only [mem_insert, mem_singleton]; omega
  have hK : ∀ x ∈ ({k1, k2, k3} : Finset ℤ), x % 2 = c % 2 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have c3 : ({k1, k2, k3} : Finset ℤ).card ≤ 3 := card_le_three
  rcases (form_insert no).mp h with h1 | h1 | h1
  · have := form_parity hK h1; omega
  · have := form_card_le h1; norm_num at this; omega
  · exact form3_m2 h12 h13 h23 (by rw [show (-3 : ℤ) + 1 = -2 by norm_num] at h1; exact h1)
lemma tree3 {k1 k2 k3 o u v c : ℤ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (p1 : k1 % 2 = c % 2) (p2 : k2 % 2 = c % 2) (p3 : k3 % 2 = c % 2) (po : o % 2 ≠ c % 2)
    (hu : u % 2 = c % 2) (hv : v % 2 ≠ c % 2)
    (h : Form (insert o {k1, k2, k3}) (-1) u ∨ Form (insert o {k1, k2, k3}) (-3) v) :
    u ∈ triG k1 k2 k3 ∨ v + o ∈ triE k1 k2 k3 :=
  h.imp (tree3_u h12 h13 h23 p1 p2 p3 po hu) (tree3_v h12 h13 h23 p1 p2 p3 po hv)
lemma trans_par {T D Ge Go : Finset ℤ}
    (he : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ Ge)
    (ho : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 1 → t + d ∈ Go) :
    ∃ t0 t1 d0 d1 : ℕ, T.card = t0 + t1 ∧ D.card = d0 + d1 ∧
      (t0 + d0 ≤ Ge.card + 1 ∨ t0 = 0 ∨ d0 = 0) ∧ (t1 + d1 ≤ Ge.card + 1 ∨ t1 = 0 ∨ d1 = 0) ∧
      (t0 + d1 ≤ Go.card + 1 ∨ t0 = 0 ∨ d1 = 0) ∧ (t1 + d0 ≤ Go.card + 1 ∨ t1 = 0 ∨ d0 = 0) := by
  classical
  set T0 := T.filter (fun t => t % 2 = 0)
  set T1 := T.filter (fun t => ¬ t % 2 = 0)
  set D0 := D.filter (fun t => t % 2 = 0)
  set D1 := D.filter (fun t => ¬ t % 2 = 0)
  have blk : ∀ (T' D' G : Finset ℤ), (∀ t ∈ T', ∀ d ∈ D', t + d ∈ G) →
      T'.card + D'.card ≤ G.card + 1 ∨ T'.card = 0 ∨ D'.card = 0 := by
    intro T' D' G h
    rcases trans_exc (T := T') (D := D') (P := G) (S := ∅) (δ := 0)
      (fun t ht d hd => Or.inl (h t ht d hd)) with h1 | h1 | h1
    · rw [card_empty] at h1; omega
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  refine ⟨T0.card, T1.card, D0.card, D1.card, (card_filter_add_card_filter_not _).symm,
    (card_filter_add_card_filter_not _).symm, ?_, ?_, ?_, ?_⟩
  · exact blk T0 D0 Ge (fun t ht d hd => he t (mem_filter.mp ht).1 d (mem_filter.mp hd).1
      (by have := (mem_filter.mp ht).2; have := (mem_filter.mp hd).2; omega))
  · exact blk T1 D1 Ge (fun t ht d hd => he t (mem_filter.mp ht).1 d (mem_filter.mp hd).1
      (by have := (mem_filter.mp ht).2; have := (mem_filter.mp hd).2; omega))
  · exact blk T0 D1 Go (fun t ht d hd => ho t (mem_filter.mp ht).1 d (mem_filter.mp hd).1
      (by have := (mem_filter.mp ht).2; have := (mem_filter.mp hd).2; omega))
  · exact blk T1 D0 Go (fun t ht d hd => ho t (mem_filter.mp ht).1 d (mem_filter.mp hd).1
      (by have := (mem_filter.mp ht).2; have := (mem_filter.mp hd).2; omega))
lemma pairE {a b c b1 b2 b3 s σ : ℤ} {D : Finset ℤ} (hab : a < b) (hbc : b < c)
    (h12 : b1 < b2) (h23 : b2 < b3) (hs : s % 2 = 1)
    (hcell : ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v → u % 2 = 0 →
      ∀ j, (j = b1 ∨ j = b2 ∨ j = b3) → 2 * a + 2 * b + 2 * c + (2 * j + 1) ≠ σ →
        Form (insert (2 * j + 1) {2 * a, 2 * b, 2 * c}) (-1) u ∨
          Form (insert (2 * j + 1) {2 * a, 2 * b, 2 * c}) (-3) v) :
    ∃ x y : ℤ, ((x = 2 * b1 + 1 ∧ y = 2 * b2 + 1) ∨ (x = 2 * b1 + 1 ∧ y = 2 * b3 + 1) ∨
        (x = 2 * b2 + 1 ∧ y = 2 * b3 + 1)) ∧
      ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v → u % 2 = 0 →
        u ∈ triG (2 * a) (2 * b) (2 * c) ∨
          (v + x ∈ triE (2 * a) (2 * b) (2 * c) ∧ v + y ∈ triE (2 * a) (2 * b) (2 * c)) := by
  have one : ∀ j, (j = b1 ∨ j = b2 ∨ j = b3) → 2 * a + 2 * b + 2 * c + (2 * j + 1) ≠ σ →
      ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v → u % 2 = 0 →
        u ∈ triG (2 * a) (2 * b) (2 * c) ∨ v + (2 * j + 1) ∈ triE (2 * a) (2 * b) (2 * c) := by
    intro j hj hσ d hd u v e1 e2 hu
    exact tree3 (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (hcell d hd u v e1 e2 hu j hj hσ)
  have two : ∀ j j', (j = b1 ∨ j = b2 ∨ j = b3) → (j' = b1 ∨ j' = b2 ∨ j' = b3) →
      2 * a + 2 * b + 2 * c + (2 * j + 1) ≠ σ → 2 * a + 2 * b + 2 * c + (2 * j' + 1) ≠ σ →
      ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v → u % 2 = 0 →
        u ∈ triG (2 * a) (2 * b) (2 * c) ∨ (v + (2 * j + 1) ∈ triE (2 * a) (2 * b) (2 * c) ∧
          v + (2 * j' + 1) ∈ triE (2 * a) (2 * b) (2 * c)) := by
    intro j j' hj hj' hσ hσ' d hd u v e1 e2 hu
    rcases one j hj hσ d hd u v e1 e2 hu with k | k
    · exact Or.inl k
    rcases one j' hj' hσ' d hd u v e1 e2 hu with k' | k'
    · exact Or.inl k'
    exact Or.inr ⟨k, k'⟩
  by_cases e1 : 2 * a + 2 * b + 2 * c + (2 * b1 + 1) = σ
  · exact ⟨_, _, Or.inr (Or.inr ⟨rfl, rfl⟩),
      two b2 b3 (by tauto) (by tauto) (by omega) (by omega)⟩
  by_cases e2 : 2 * a + 2 * b + 2 * c + (2 * b2 + 1) = σ
  · exact ⟨_, _, Or.inr (Or.inl ⟨rfl, rfl⟩), two b1 b3 (by tauto) (by tauto) e1 (by omega)⟩
  · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, two b1 b2 (by tauto) (by tauto) e1 e2⟩
lemma pairO {a b c b1 b2 b3 s σ : ℤ} {D : Finset ℤ} (hab : a < b) (hbc : b < c)
    (h12 : b1 < b2) (h23 : b2 < b3) (hs : s % 2 = 1)
    (hcell : ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v → u % 2 = 1 →
      ∀ i, (i = a ∨ i = b ∨ i = c) → (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + 2 * i ≠ σ →
        Form (insert (2 * i) {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1}) (-1) u ∨
          Form (insert (2 * i) {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1}) (-3) v) :
    ∃ x y : ℤ, ((x = 2 * a ∧ y = 2 * b) ∨ (x = 2 * a ∧ y = 2 * c) ∨ (x = 2 * b ∧ y = 2 * c)) ∧
      ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v → u % 2 = 1 →
        u ∈ triG (2 * b1 + 1) (2 * b2 + 1) (2 * b3 + 1) ∨
          (v + x ∈ triE (2 * b1 + 1) (2 * b2 + 1) (2 * b3 + 1) ∧
            v + y ∈ triE (2 * b1 + 1) (2 * b2 + 1) (2 * b3 + 1)) := by
  have one : ∀ i, (i = a ∨ i = b ∨ i = c) →
      (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + 2 * i ≠ σ →
      ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v → u % 2 = 1 →
        u ∈ triG (2 * b1 + 1) (2 * b2 + 1) (2 * b3 + 1) ∨
          v + 2 * i ∈ triE (2 * b1 + 1) (2 * b2 + 1) (2 * b3 + 1) := by
    intro i hi hσ d hd u v e1 e2 hu
    exact tree3 (c := 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (hcell d hd u v e1 e2 hu i hi hσ)
  have two : ∀ i i', (i = a ∨ i = b ∨ i = c) → (i' = a ∨ i' = b ∨ i' = c) →
      (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + 2 * i ≠ σ →
      (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + 2 * i' ≠ σ →
      ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v → u % 2 = 1 →
        u ∈ triG (2 * b1 + 1) (2 * b2 + 1) (2 * b3 + 1) ∨
          (v + 2 * i ∈ triE (2 * b1 + 1) (2 * b2 + 1) (2 * b3 + 1) ∧
            v + 2 * i' ∈ triE (2 * b1 + 1) (2 * b2 + 1) (2 * b3 + 1)) := by
    intro i i' hi hi' hσ hσ' d hd u v e1 e2 hu
    rcases one i hi hσ d hd u v e1 e2 hu with k | k
    · exact Or.inl k
    rcases one i' hi' hσ' d hd u v e1 e2 hu with k' | k'
    · exact Or.inl k'
    exact Or.inr ⟨k, k'⟩
  by_cases e1 : (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + 2 * a = σ
  · exact ⟨_, _, Or.inr (Or.inr ⟨rfl, rfl⟩), two b c (by tauto) (by tauto) (by omega) (by omega)⟩
  by_cases e2 : (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + 2 * b = σ
  · exact ⟨_, _, Or.inr (Or.inl ⟨rfl, rfl⟩), two a c (by tauto) (by tauto) e1 (by omega)⟩
  · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, two a b (by tauto) (by tauto) e1 e2⟩
lemma coinc43 {S D : Finset ℤ} {a b c b1 b2 b3 : ℤ} (hab : a < b) (hbc : b < c)
    (h12 : b1 < b2) (h23 : b2 < b3)
    (oS : ∀ s ∈ S, s % 2 = 1) (oD : ∀ d ∈ D, d % 2 = 1) (hD5 : 5 ≤ D.card)
    (hrow : ∀ s ∈ S, ∃ σ : ℤ, ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v →
      (∀ j, (j = b1 ∨ j = b2 ∨ j = b3) → 2 * a + 2 * b + 2 * c + (2 * j + 1) ≠ σ →
        Form (insert (2 * j + 1) {2 * a, 2 * b, 2 * c}) (-1) u ∨
          Form (insert (2 * j + 1) {2 * a, 2 * b, 2 * c}) (-3) v) ∧
      (∀ i, (i = a ∨ i = b ∨ i = c) → (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + 2 * i ≠ σ →
        Form (insert (2 * i) {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1}) (-1) u ∨
          Form (insert (2 * i) {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1}) (-3) v)) :
    S.card ≤ 14 := by
  classical
  choose σ hσ using hrow
  set D1 := D.filter (fun d => d % 4 = 1) with hD1
  set D3 := D.filter (fun d => ¬ d % 4 = 1) with hD3
  set S1 := S.filter (fun s => s % 4 = 1) with hS1
  set S3 := S.filter (fun s => ¬ s % 4 = 1) with hS3
  have cD : D1.card + D3.card = D.card := card_filter_add_card_filter_not _
  have cS : S1.card + S3.card = S.card := card_filter_add_card_filter_not _
  have m4 : ∀ x : ℤ, x % 2 = 1 → ¬ x % 4 = 1 → x % 4 = 3 := fun x h1 h2 => by omega
  have blockE : ∀ (S' D' : Finset ℤ), S' ⊆ S → D' ⊆ D → 3 ≤ D'.card →
      (∀ s ∈ S', ∀ d ∈ D', (s + d) % 4 = 0) → S'.card ≤ 7 := by
    intro S' D' hS' hD' hc h4
    refine triBlock (k1 := 2 * a) (k2 := 2 * b) (k3 := 2 * c) (o1 := 2 * b1 + 1)
      (o2 := 2 * b2 + 1) (o3 := 2 * b3 + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) hc (fun s hs d hd => by have := h4 s hs d hd; omega) (fun s hs => ?_)
    obtain ⟨x, y, hxy, hcell⟩ := pairE (D := D') (σ := σ s (hS' hs)) hab hbc h12 h23
      (oS s (hS' hs)) (fun d hd u v e1 e2 _ => (hσ s (hS' hs) d (hD' hd) u v e1 e2).1)
    refine ⟨x, y, hxy, fun d hd u v e1 e2 => hcell d hd u v e1 e2 ?_⟩
    have := h4 s hs d hd; omega
  have blockO : ∀ (S' D' : Finset ℤ), S' ⊆ S → D' ⊆ D → 3 ≤ D'.card →
      (∀ s ∈ S', ∀ d ∈ D', (s + d) % 4 = 2) → S'.card ≤ 7 := by
    intro S' D' hS' hD' hc h4
    refine triBlock (k1 := 2 * b1 + 1) (k2 := 2 * b2 + 1) (k3 := 2 * b3 + 1) (o1 := 2 * a)
      (o2 := 2 * b) (o3 := 2 * c) (by omega) (by omega) (by omega) (by omega)
      (by omega) hc (fun s hs d hd => by have := h4 s hs d hd; omega) (fun s hs => ?_)
    obtain ⟨x, y, hxy, hcell⟩ := pairO (D := D') (σ := σ s (hS' hs)) hab hbc h12 h23
      (oS s (hS' hs)) (fun d hd u v e1 e2 _ => (hσ s (hS' hs) d (hD' hd) u v e1 e2).2)
    refine ⟨x, y, hxy, fun d hd u v e1 e2 => hcell d hd u v e1 e2 ?_⟩
    have := h4 s hs d hd; omega
  have mS1 : ∀ s ∈ S1, s % 4 = 1 := fun s hs => (mem_filter.mp hs).2
  have mS3 : ∀ s ∈ S3, s % 4 = 3 := fun s hs =>
    m4 s (oS s (mem_filter.mp hs).1) (mem_filter.mp hs).2
  have mD1 : ∀ d ∈ D1, d % 4 = 1 := fun d hd => (mem_filter.mp hd).2
  have mD3 : ∀ d ∈ D3, d % 4 = 3 := fun d hd =>
    m4 d (oD d (mem_filter.mp hd).1) (mem_filter.mp hd).2
  rcases (show 3 ≤ D3.card ∨ 3 ≤ D1.card by omega) with h3 | h3
  · have k1 := blockE S1 D3 (filter_subset _ _) (filter_subset _ _) h3 (fun s hs d hd => by
      have := mS1 s hs; have := mD3 d hd; omega)
    have k3 := blockO S3 D3 (filter_subset _ _) (filter_subset _ _) h3 (fun s hs d hd => by
      have := mS3 s hs; have := mD3 d hd; omega)
    omega
  · have k3 := blockE S3 D1 (filter_subset _ _) (filter_subset _ _) h3 (fun s hs d hd => by
      have := mS3 s hs; have := mD1 d hd; omega)
    have k1 := blockO S1 D1 (filter_subset _ _) (filter_subset _ _) h3 (fun s hs d hd => by
      have := mS1 s hs; have := mD1 d hd; omega)
    omega
lemma tree31 {W : Finset ℤ} {k1 k2 k3 o c : ℤ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (p1 : k1 % 2 = c % 2) (p2 : k2 % 2 = c % 2) (p3 : k3 % 2 = c % 2) (po : o % 2 ≠ c % 2)
    (hW : insert o {k1, k2, k3} ⊆ W) :
    insert o {k1, k2, k3} ⊆ W ∧ (insert o {k1, k2, k3} : Finset ℤ).card = 4 ∧
      Aff (insert o {k1, k2, k3}) ∧
      (insert o {k1, k2, k3} : Finset ℤ).sum id = k1 + k2 + k3 + o := by
  have hK : ∀ x ∈ ({k1, k2, k3} : Finset ℤ), x % 2 = c % 2 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  obtain ⟨hno, haff⟩ := aff_insert_parity hK po (aff_of_card_le_three card_le_three)
  have n1 : k1 ∉ ({k2, k3} : Finset ℤ) := by simp only [mem_insert, mem_singleton]; omega
  refine ⟨hW, by rw [card_insert_of_notMem hno, card_insert_of_notMem n1, card_pair h23], haff,
    ?_⟩
  rw [sum_insert hno, sum_insert n1, sum_pair h23]
  simp only [id]
  ring
lemma childForm {H' : Finset ℤ} {r q x z u v : ℤ} (hq : q ≠ 0) (hu : q * u = x + z + r)
    (hv : q * v = x - z + 3 * r)
    (h : Form (H'.image (aff r q)) (-1) (x + z) ∨ Form (H'.image (aff r q)) (-3) (x - z)) :
    Form H' (-1) u ∨ Form H' (-3) v := by
  rcases h with h | h
  · obtain ⟨w, hw, hf⟩ := (form_image_aff hq).mp h
    have : w = u := mul_left_cancel₀ hq (by linarith)
    rw [this] at hf; exact Or.inl hf
  · obtain ⟨w, hw, hf⟩ := (form_image_aff hq).mp h
    have : w = v := mul_left_cancel₀ hq (by linarith)
    rw [this] at hf; exact Or.inr hf
lemma coincRows {Y W Z X : Finset ℤ} {c0 r q' x0 z0 : ℤ} (hq' : q' ≠ 0)
    (hYW : Y = W.image (aff r (2 * q'))) (pr : r % 2 = c0 % 2)
    (hZ : ∀ z ∈ Z, z % 2 ≠ c0 % 2) (hx0 : x0 ∈ X) (hz0 : z0 ∈ Z)
    (F1 : ∀ x ∈ X, ∀ z ∈ Z, 2 * q' ∣ x + z + r) (hco : 2 * q' ∣ 2 * z0 - 2 * r)
    (hX : ∀ x ∈ X, ∃ σ : ℤ, ∀ H ⊆ Y, H.card = 4 → Aff H → H.sum id ≠ σ →
      ∀ z ∈ Z, Form H (-1) (x + z) ∨ Form H (-3) (x - z)) :
    ∃ S D : Finset ℤ, S.card = X.card ∧ D.card = Z.card ∧ (∀ s ∈ S, s % 2 = 1) ∧
      (∀ d ∈ D, d % 2 = 1) ∧ ∀ s ∈ S, ∃ σ : ℤ, ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u →
        s - d = 2 * v → ∀ H ⊆ W, H.card = 4 → Aff H → H.sum id ≠ σ →
          Form H (-1) u ∨ Form H (-3) v := by
  classical
  have hq : (2 * q' : ℤ) ≠ 0 := by omega
  have zz : ∀ z ∈ Z, 2 * q' ∣ z - z0 := by
    intro z hz
    have := dvd_sub (F1 x0 hx0 z hz) (F1 x0 hx0 z0 hz0)
    rwa [show x0 + z + r - (x0 + z0 + r) = z - z0 by ring] at this
  have dX : ∀ x ∈ X, 2 * q' ∣ 2 * x + 4 * r := by
    intro x hx
    have := dvd_sub (dvd_mul_of_dvd_right (F1 x hx z0 hz0) 2) hco
    rwa [show 2 * (x + z0 + r) - (2 * z0 - 2 * r) = 2 * x + 4 * r by ring] at this
  have dZ : ∀ z ∈ Z, 2 * q' ∣ 2 * z - 2 * r := by
    intro z hz
    have := dvd_add (dvd_mul_of_dvd_right (zz z hz) 2) hco
    rwa [show 2 * (z - z0) + (2 * z0 - 2 * r) = 2 * z - 2 * r by ring] at this
  have kX : ∀ x ∈ X, 2 * q' * ((2 * x + 4 * r) / (2 * q')) = 2 * x + 4 * r :=
    fun x hx => Int.mul_ediv_cancel' (dX x hx)
  have kZ : ∀ z ∈ Z, 2 * q' * ((2 * z - 2 * r) / (2 * q')) = 2 * z - 2 * r :=
    fun z hz => Int.mul_ediv_cancel' (dZ z hz)
  have oX : ∀ x ∈ X, x % 2 = 1 := by
    intro x hx
    obtain ⟨k, hk⟩ := F1 x hx z0 hz0
    have := hZ z0 hz0
    have : 2 * q' * k = 2 * (q' * k) := by ring
    omega
  refine ⟨X.image (fun x => (2 * x + 4 * r) / (2 * q')),
    Z.image (fun z => (2 * z - 2 * r) / (2 * q')), ?_, ?_, ?_, ?_, ?_⟩
  · refine card_image_of_injOn fun x hx y hy he => ?_
    have h1 := kX x hx; have h2 := kX y hy
    have he' : (2 * x + 4 * r) / (2 * q') = (2 * y + 4 * r) / (2 * q') := he
    rw [he'] at h1; linarith
  · refine card_image_of_injOn fun x hx y hy he => ?_
    have h1 := kZ x hx; have h2 := kZ y hy
    have he' : (2 * x - 2 * r) / (2 * q') = (2 * y - 2 * r) / (2 * q') := he
    rw [he'] at h1; linarith
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    have h1 := kX x hx
    have h2 := oX x hx
    set m := (2 * x + 4 * r) / (2 * q')
    have : 2 * q' * m = 2 * (q' * m) := by ring
    rcases Int.emod_two_eq_zero_or_one m with hm | hm
    · obtain ⟨m', hm'⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
      have : q' * m = 2 * (q' * m') := by rw [hm']; ring
      omega
    · exact hm
  · intro s hs
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hs
    have h1 := kZ z hz
    have h2 := hZ z hz
    set m := (2 * z - 2 * r) / (2 * q')
    rcases Int.emod_two_eq_zero_or_one m with hm | hm
    · obtain ⟨m', hm'⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
      have : 2 * q' * m = 2 * (2 * (q' * m')) := by rw [hm']; ring
      omega
    · exact hm
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨σ, hσ⟩ := hX x hx
    refine ⟨(σ - 4 * r) / (2 * q'), fun dd hdd u v hu hv H hH hHc hHa hne => ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hdd
    have k1 := kX x hx
    have k2 := kZ z hz
    have qu : 2 * q' * u = x + z + r := by
      have : 2 * q' * (2 * u) = 2 * q' * ((2 * x + 4 * r) / (2 * q')) +
        2 * q' * ((2 * z - 2 * r) / (2 * q')) := by rw [← hu]; ring
      linarith
    have qv : 2 * q' * v = x - z + 3 * r := by
      have : 2 * q' * (2 * v) = 2 * q' * ((2 * x + 4 * r) / (2 * q')) -
        2 * q' * ((2 * z - 2 * r) / (2 * q')) := by rw [← hv]; ring
      linarith
    have hsum : (H.image (aff r (2 * q'))).sum id = 4 * r + 2 * q' * H.sum id := by
      rw [sum_image_aff hq, hHc]; push_cast; ring
    have hexc : (H.image (aff r (2 * q'))).sum id ≠ σ := by
      rw [hsum]
      intro he
      apply hne
      rw [← he, show 4 * r + 2 * q' * H.sum id - 4 * r = 2 * q' * H.sum id by ring]
      exact (Int.mul_ediv_cancel_left _ hq).symm
    exact childForm hq qu qv (hσ _ (by rw [hYW]; exact image_subset_image hH)
      (by rw [card_image_aff hq, hHc]) ((aff_image_aff_iff hq).mpr hHa) hexc z hz)
lemma exclRows {Y W Z X : Finset ℤ} {r q' x0 z0 : ℤ} (hq' : q' ≠ 0)
    (hYW : Y = W.image (aff r (2 * q'))) (hx0 : x0 ∈ X) (hz0 : z0 ∈ Z)
    (F1 : ∀ x ∈ X, ∀ z ∈ Z, 2 * q' ∣ x + z + r) (hco : ¬ 2 * q' ∣ 2 * z0 - 2 * r)
    (hX : ∀ x ∈ X, ∃ σ : ℤ, ∀ H ⊆ Y, H.card = 4 → Aff H → H.sum id ≠ σ →
      ∀ z ∈ Z, Form H (-1) (x + z) ∨ Form H (-3) (x - z)) :
    ∃ T D : Finset ℤ, T.card = X.card ∧ D.card = Z.card ∧ ∀ t ∈ T, ∃ σ : ℤ, ∀ d ∈ D,
      ∀ H ⊆ W, H.card = 4 → Aff H → H.sum id ≠ σ → Form H (-1) (t + d) := by
  classical
  have hq : (2 * q' : ℤ) ≠ 0 := by omega
  have zz : ∀ z ∈ Z, 2 * q' ∣ z - z0 := by
    intro z hz
    have := dvd_sub (F1 x0 hx0 z hz) (F1 x0 hx0 z0 hz0)
    rwa [show x0 + z + r - (x0 + z0 + r) = z - z0 by ring] at this
  have kX : ∀ x ∈ X, 2 * q' * ((x + z0 + r) / (2 * q')) = x + z0 + r :=
    fun x hx => Int.mul_ediv_cancel' (F1 x hx z0 hz0)
  have kZ : ∀ z ∈ Z, 2 * q' * ((z - z0) / (2 * q')) = z - z0 :=
    fun z hz => Int.mul_ediv_cancel' (zz z hz)
  refine ⟨X.image (fun x => (x + z0 + r) / (2 * q')), Z.image (fun z => (z - z0) / (2 * q')),
    ?_, ?_, ?_⟩
  · refine card_image_of_injOn fun x hx y hy he => ?_
    have h1 := kX x hx; have h2 := kX y hy
    have he' : (x + z0 + r) / (2 * q') = (y + z0 + r) / (2 * q') := he
    rw [he'] at h1; linarith
  · refine card_image_of_injOn fun x hx y hy he => ?_
    have h1 := kZ x hx; have h2 := kZ y hy
    have he' : (x - z0) / (2 * q') = (y - z0) / (2 * q') := he
    rw [he'] at h1; linarith
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨σ, hσ⟩ := hX x hx
    refine ⟨(σ - 4 * r) / (2 * q'), fun dd hdd H hH hHc hHa hne => ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hdd
    have hsum : (H.image (aff r (2 * q'))).sum id = 4 * r + 2 * q' * H.sum id := by
      rw [sum_image_aff hq, hHc]; push_cast; ring
    have hexc : (H.image (aff r (2 * q'))).sum id ≠ σ := by
      rw [hsum]
      intro he
      apply hne
      rw [← he, show 4 * r + 2 * q' * H.sum id - 4 * r = 2 * q' * H.sum id by ring]
      exact (Int.mul_ediv_cancel_left _ hq).symm
    rcases hσ _ (by rw [hYW]; exact image_subset_image hH) (by rw [card_image_aff hq, hHc])
      ((aff_image_aff_iff hq).mpr hHa) hexc z hz with h | h
    · obtain ⟨w, hw, hf⟩ := (form_image_aff hq).mp h
      have : w = (x + z0 + r) / (2 * q') + (z - z0) / (2 * q') := by
        have k1 := kX x hx; have k2 := kZ z hz
        apply mul_left_cancel₀ hq
        rw [mul_add]; linarith
      rw [this] at hf; exact hf
    · exfalso
      obtain ⟨w, hw, -⟩ := (form_image_aff hq).mp h
      apply hco
      have h1 := F1 x hx z hz
      have h2 := F1 x hx z0 hz0
      have : 2 * q' ∣ (x - z + 3 * r) := ⟨w, by linarith⟩
      have h3 := dvd_sub (dvd_add h1 this) (dvd_mul_of_dvd_right h2 2)
      rw [show x + z + r + (x - z + 3 * r) - 2 * (x + z0 + r) = -(2 * z0 - 2 * r) by ring] at h3
      exact (dvd_neg).mp h3
lemma two_trees {W H1 H2 : Finset ℤ} {σ ξ : ℤ}
    (h : ∀ H ⊆ W, H.card = 4 → Aff H → H.sum id ≠ σ → Form H (-1) ξ)
    (s1 : H1 ⊆ W) (c1 : H1.card = 4) (a1 : Aff H1) (s2 : H2 ⊆ W) (c2 : H2.card = 4)
    (a2 : Aff H2) (hne : H1.sum id ≠ H2.sum id) : Form H1 (-1) ξ ∨ Form H2 (-1) ξ := by
  by_cases e : H1.sum id = σ
  · exact Or.inr (h H2 s2 c2 a2 fun e' => hne (e.trans e'.symm))
  · exact Or.inl (h H1 s1 c1 a1 e)
lemma coinc33 {W S D : Finset ℤ} {a b c b1 b2 b3 : ℤ} (hab : a < b) (hbc : b < c)
    (h12 : b1 < b2) (h23 : b2 < b3) (hCW : ({2 * a, 2 * b, 2 * c} : Finset ℤ) ⊆ W)
    (hOW : ({2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1} : Finset ℤ) ⊆ W)
    (oS : ∀ s ∈ S, s % 2 = 1) (oD : ∀ d ∈ D, d % 2 = 1) (hD5 : 5 ≤ D.card)
    (hrow : ∀ s ∈ S, ∃ σ : ℤ, ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v →
      ∀ H ⊆ W, H.card = 4 → Aff H → H.sum id ≠ σ → Form H (-1) u ∨ Form H (-3) v) :
    S.card ≤ 14 := by
  refine coinc43 hab hbc h12 h23 oS oD hD5 (fun s hs => ?_)
  obtain ⟨σ, hσ⟩ := hrow s hs
  refine ⟨σ, fun d hd u v hu hv => ⟨fun j hj hne => ?_, fun i hi hne => ?_⟩⟩
  · have hj' : 2 * j + 1 ∈ ({2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1} : Finset ℤ) := by
      rcases hj with rfl | rfl | rfl <;> simp
    obtain ⟨h1, h2, h3, h4⟩ := tree31 (c := 0) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (insert_subset (hOW hj') hCW)
    exact hσ d hd u v hu hv _ h1 h2 h3 (by rw [h4]; exact hne)
  · have hi' : 2 * i ∈ ({2 * a, 2 * b, 2 * c} : Finset ℤ) := by
      rcases hi with rfl | rfl | rfl <;> simp
    obtain ⟨h1, h2, h3, h4⟩ := tree31 (c := 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (insert_subset (hCW hi') hOW)
    exact hσ d hd u v hu hv _ h1 h2 h3 (by rw [h4]; exact hne)
lemma excl33 {W T D : Finset ℤ} {a b c b1 b2 b3 : ℤ} (hab : a < b) (hbc : b < c)
    (h12 : b1 < b2) (h23 : b2 < b3) (hCW : ({2 * a, 2 * b, 2 * c} : Finset ℤ) ⊆ W)
    (hOW : ({2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1} : Finset ℤ) ⊆ W) (hD5 : 5 ≤ D.card)
    (hT : ∀ t ∈ T, ∃ σ : ℤ, ∀ d ∈ D, ∀ H ⊆ W, H.card = 4 → Aff H → H.sum id ≠ σ →
      Form H (-1) (t + d)) : T.card ≤ 8 := by
  obtain ⟨s1, c1, a1, e1⟩ := tree31 (c := 0) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (insert_subset (hOW (by simp)) hCW :
      insert (2 * b1 + 1) {2 * a, 2 * b, 2 * c} ⊆ W)
  obtain ⟨s2, c2, a2, e2⟩ := tree31 (c := 0) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (insert_subset (hOW (by simp)) hCW :
      insert (2 * b2 + 1) {2 * a, 2 * b, 2 * c} ⊆ W)
  obtain ⟨s3, c3, a3, e3⟩ := tree31 (c := 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (insert_subset (hCW (by simp)) hOW :
      insert (2 * a) {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1} ⊆ W)
  obtain ⟨s4, c4, a4, e4⟩ := tree31 (c := 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (insert_subset (hCW (by simp)) hOW :
      insert (2 * b) {2 * b1 + 1, 2 * b2 + 1, 2 * b3 + 1} ⊆ W)
  obtain ⟨t0, t1, d0, d1, k1, k2, k3, k4, k5, k6⟩ := trans_par (T := T) (D := D)
    (Ge := triG (2 * a) (2 * b) (2 * c)) (Go := triG (2 * b1 + 1) (2 * b2 + 1) (2 * b3 + 1))
    (fun t ht d hd hpar => by
      obtain ⟨σ, hσ⟩ := hT t ht
      rcases two_trees (hσ d hd) s1 c1 a1 s2 c2 a2 (by rw [e1, e2]; omega) with h | h
      · exact tree3_u (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) h
      · exact tree3_u (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) h)
    (fun t ht d hd hpar => by
      obtain ⟨σ, hσ⟩ := hT t ht
      rcases two_trees (hσ d hd) s3 c3 a3 s4 c4 a4 (by rw [e3, e4]; omega) with h | h
      · exact tree3_u (c := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) h
      · exact tree3_u (c := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) h)
  have g1 : (triG (2 * a) (2 * b) (2 * c)).card ≤ 6 := card_le_six
  have g2 : (triG (2 * b1 + 1) (2 * b2 + 1) (2 * b3 + 1)).card ≤ 6 := card_le_six
  omega
def triD (k1 k2 k3 : ℤ) : Finset ℤ := {0, k1 - k2, k2 - k1, k1 - k3, k3 - k1, k2 - k3, k3 - k2}
lemma mem_triD {k1 k2 k3 w : ℤ} :
    w ∈ triD k1 k2 k3 ↔ w = 0 ∨ w = k1 - k2 ∨ w = k2 - k1 ∨ w = k1 - k3 ∨ w = k3 - k1 ∨
      w = k2 - k3 ∨ w = k3 - k2 := by
  simp only [triD, mem_insert, mem_singleton]
lemma card_triD (k1 k2 k3 : ℤ) : (triD k1 k2 k3).card ≤ 7 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ card_le_six)
lemma mem_triG {k1 k2 k3 w : ℤ} :
    w ∈ triG k1 k2 k3 ↔ w = -k1 ∨ w = -k2 ∨ w = -k3 ∨ w = k1 - k2 - k3 ∨ w = k2 - k1 - k3 ∨
      w = k3 - k1 - k2 := by
  simp only [triG, mem_insert, mem_singleton]
lemma form3_0 {k1 k2 k3 w : ℤ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (h : Form {k1, k2, k3} 0 w) : w ∈ triD k1 k2 k3 := by
  have n1 : k1 ∉ ({k2, k3} : Finset ℤ) := by simp only [mem_insert, mem_singleton]; omega
  have n2 : k2 ∉ ({k3} : Finset ℤ) := by simp only [mem_singleton]; omega
  simp only [form_insert n1, form_insert n2, form_singleton] at h
  rw [mem_triD]
  omega
lemma form3_m3 {k1 k2 k3 w : ℤ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (h : Form {k1, k2, k3} (-3) w) : w = -(k1 + k2 + k3) := by
  have n1 : k1 ∉ ({k2, k3} : Finset ℤ) := by simp only [mem_insert, mem_singleton]; omega
  have n2 : k2 ∉ ({k3} : Finset ℤ) := by simp only [mem_singleton]; omega
  simp only [form_insert n1, form_insert n2, form_singleton] at h
  omega
lemma treeO1 {k1 k2 k3 o u c : ℤ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (p1 : k1 % 2 = c % 2) (p2 : k2 % 2 = c % 2) (p3 : k3 % 2 = c % 2) (po : o % 2 ≠ c % 2)
    (hu : u % 2 ≠ c % 2) (h : Form (insert o {k1, k2, k3}) (-1) u) :
    u - o ∈ triE k1 k2 k3 ∨ u + o ∈ triD k1 k2 k3 := by
  have no : o ∉ ({k1, k2, k3} : Finset ℤ) := by
    simp only [mem_insert, mem_singleton]; omega
  have hK : ∀ x ∈ ({k1, k2, k3} : Finset ℤ), x % 2 = c % 2 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  rcases (form_insert no).mp h with h1 | h1 | h1
  · have := form_parity hK h1; omega
  · left
    exact form3_m2 h12 h13 h23 (by rw [show (-1 : ℤ) - 1 = -2 by norm_num] at h1; exact h1)
  · right
    exact form3_0 h12 h13 h23 (by rw [show (-1 : ℤ) + 1 = 0 by norm_num] at h1; exact h1)
lemma treeO3 {k1 k2 k3 o v c : ℤ} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (p1 : k1 % 2 = c % 2) (p2 : k2 % 2 = c % 2) (p3 : k3 % 2 = c % 2) (po : o % 2 ≠ c % 2)
    (hv : v % 2 = c % 2) (h : Form (insert o {k1, k2, k3}) (-3) v) :
    v = -(k1 + k2 + k3) := by
  have no : o ∉ ({k1, k2, k3} : Finset ℤ) := by
    simp only [mem_insert, mem_singleton]; omega
  have hK : ∀ x ∈ ({k1, k2, k3} : Finset ℤ), x % 2 = c % 2 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have c3 : ({k1, k2, k3} : Finset ℤ).card ≤ 3 := card_le_three
  rcases (form_insert no).mp h with h1 | h1 | h1
  · exact form3_m3 h12 h13 h23 h1
  · have := form_card_le h1; norm_num at this; omega
  · have := form_parity hK h1; omega
def Go42 (e1 e2 e3 e4 o : ℤ) : Finset ℤ :=
  {o - (e2 + e3), o - (e2 + e4), o - (e3 + e4), o - (e1 + e3), o - (e1 + e2), -o,
    -o + (e2 - e1), -o - (e2 - e1), -o + (e3 - e1), -o - (e3 - e1), -o + (e3 - e2),
    -o - (e3 - e2), -o + (e4 - e1), -o - (e4 - e1)}
lemma card_Go42 (e1 e2 e3 e4 o : ℤ) : (Go42 e1 e2 e3 e4 o).card ≤ 14 := by
  have : Go42 e1 e2 e3 e4 o = [o - (e2 + e3), o - (e2 + e4), o - (e3 + e4), o - (e1 + e3),
      o - (e1 + e2), -o, -o + (e2 - e1), -o - (e2 - e1), -o + (e3 - e1), -o - (e3 - e1),
      -o + (e3 - e2), -o - (e3 - e2), -o + (e4 - e1), -o - (e4 - e1)].toFinset := by
    simp [Go42]
  rw [this]
  exact List.toFinset_card_le _
lemma goA {e1 e2 e3 e4 o u : ℤ} (hp : e1 + e4 = e2 + e3)
    (h : u - o ∈ triE e2 e3 e4 ∨ u + o ∈ triD e2 e3 e4) : u ∈ Go42 e1 e2 e3 e4 o := by
  rw [mem_triE, mem_triD] at h
  rcases h with (h | h | h) | (h | h | h | h | h | h | h)
  · rw [show u = o - (e2 + e3) by omega]; simp [Go42]
  · rw [show u = o - (e2 + e4) by omega]; simp [Go42]
  · rw [show u = o - (e3 + e4) by omega]; simp [Go42]
  · rw [show u = -o by omega]; simp [Go42]
  · rw [show u = -o - (e3 - e2) by omega]; simp [Go42]
  · rw [show u = -o + (e3 - e2) by omega]; simp [Go42]
  · rw [show u = -o - (e3 - e1) by omega]; simp [Go42]
  · rw [show u = -o + (e3 - e1) by omega]; simp [Go42]
  · rw [show u = -o - (e2 - e1) by omega]; simp [Go42]
  · rw [show u = -o + (e2 - e1) by omega]; simp [Go42]
lemma goB {e1 e2 e3 e4 o u : ℤ} (hp : e1 + e4 = e2 + e3)
    (h : u - o ∈ triE e1 e3 e4 ∨ u + o ∈ triD e1 e3 e4) : u ∈ Go42 e1 e2 e3 e4 o := by
  rw [mem_triE, mem_triD] at h
  rcases h with (h | h | h) | (h | h | h | h | h | h | h)
  · rw [show u = o - (e1 + e3) by omega]; simp [Go42]
  · rw [show u = o - (e2 + e3) by omega]; simp [Go42]
  · rw [show u = o - (e3 + e4) by omega]; simp [Go42]
  · rw [show u = -o by omega]; simp [Go42]
  · rw [show u = -o - (e3 - e1) by omega]; simp [Go42]
  · rw [show u = -o + (e3 - e1) by omega]; simp [Go42]
  · rw [show u = -o - (e4 - e1) by omega]; simp [Go42]
  · rw [show u = -o + (e4 - e1) by omega]; simp [Go42]
  · rw [show u = -o - (e2 - e1) by omega]; simp [Go42]
  · rw [show u = -o + (e2 - e1) by omega]; simp [Go42]
lemma goD {e1 e2 e3 e4 o u : ℤ}
    (h : u - o ∈ triE e1 e2 e3 ∨ u + o ∈ triD e1 e2 e3) : u ∈ Go42 e1 e2 e3 e4 o := by
  rw [mem_triE, mem_triD] at h
  rcases h with (h | h | h) | (h | h | h | h | h | h | h)
  · rw [show u = o - (e1 + e2) by omega]; simp [Go42]
  · rw [show u = o - (e1 + e3) by omega]; simp [Go42]
  · rw [show u = o - (e2 + e3) by omega]; simp [Go42]
  · rw [show u = -o by omega]; simp [Go42]
  · rw [show u = -o - (e2 - e1) by omega]; simp [Go42]
  · rw [show u = -o + (e2 - e1) by omega]; simp [Go42]
  · rw [show u = -o - (e3 - e1) by omega]; simp [Go42]
  · rw [show u = -o + (e3 - e1) by omega]; simp [Go42]
  · rw [show u = -o - (e3 - e2) by omega]; simp [Go42]
  · rw [show u = -o + (e3 - e2) by omega]; simp [Go42]
lemma cellO42 {e1 e2 e3 e4 o σ u v : ℤ} (h12 : e1 < e2) (h23 : e2 < e3)
    (hp : e1 + e4 = e2 + e3)
    (fa : e2 + e3 + e4 + o = σ ∨ (u - o ∈ triE e2 e3 e4 ∨ u + o ∈ triD e2 e3 e4) ∨
      v = -(e2 + e3 + e4))
    (fb : e1 + e3 + e4 + o = σ ∨ (u - o ∈ triE e1 e3 e4 ∨ u + o ∈ triD e1 e3 e4) ∨
      v = -(e1 + e3 + e4))
    (fd : e1 + e2 + e3 + o = σ ∨ (u - o ∈ triE e1 e2 e3 ∨ u + o ∈ triD e1 e2 e3) ∨
      v = -(e1 + e2 + e3)) :
    u ∈ Go42 e1 e2 e3 e4 o := by
  by_contra hn
  have ga : e2 + e3 + e4 + o = σ ∨ v = -(e2 + e3 + e4) :=
    fa.imp_right fun h => h.resolve_left fun h' => hn (goA hp h')
  have gb : e1 + e3 + e4 + o = σ ∨ v = -(e1 + e3 + e4) :=
    fb.imp_right fun h => h.resolve_left fun h' => hn (goB hp h')
  have gd : e1 + e2 + e3 + o = σ ∨ v = -(e1 + e2 + e3) :=
    fd.imp_right fun h => h.resolve_left fun h' => hn (goD h')
  clear fa fb fd hn
  omega
lemma or_drop_mid {a b c : Prop} (h : a ∨ b ∨ c) (hb : ¬ b) : a ∨ c :=
  h.imp_right fun h' => h'.resolve_left hb
lemma posE5 {e1 e2 e3 e4 u : ℤ} (h12 : e1 < e2) (h23 : e2 < e3)
    (hp : e1 + e4 = e2 + e3) (hna : e3 - e1 ≠ 2 * (e2 - e1))
    (n1 : ¬ u = -e1) (n2 : ¬ u = -e2) (n3 : ¬ u = -e3) (n4 : ¬ u = -e4)
    (n5 : ¬ u = e3 - e2 - e4) :
    (u ∉ triG e1 e3 e4 ∧ u ∉ triG e1 e2 e4 ∧ u ∉ triG e1 e2 e3) ∨
      (u ∉ triG e2 e3 e4 ∧ u ∉ triG e1 e2 e4 ∧ u ∉ triG e1 e2 e3) ∨
      (u ∉ triG e2 e3 e4 ∧ u ∉ triG e1 e3 e4 ∧ u ∉ triG e1 e2 e3) ∨
      (u ∉ triG e2 e3 e4 ∧ u ∉ triG e1 e3 e4 ∧ u ∉ triG e1 e2 e4) := by
  have pa : u ∈ triG e2 e3 e4 → u = e2 - e3 - e4 := by
    intro h
    rw [mem_triG] at h
    rcases h with h | h | h | h | h | h
    · exact absurd h n2
    · exact absurd h n3
    · exact absurd h n4
    · exact h
    · exact absurd h n5
    · exact absurd (by omega : u = -e1) n1
  have pb : u ∈ triG e1 e3 e4 → u = e1 - e3 - e4 ∨ u = e4 - e1 - e3 := by
    intro h
    rw [mem_triG] at h
    rcases h with h | h | h | h | h | h
    · exact absurd h n1
    · exact absurd h n3
    · exact absurd h n4
    · exact Or.inl h
    · exact absurd (by omega : u = -e2) n2
    · exact Or.inr h
  have pc : u ∈ triG e1 e2 e4 → u = e1 - e2 - e4 ∨ u = e4 - e1 - e2 := by
    intro h
    rw [mem_triG] at h
    rcases h with h | h | h | h | h | h
    · exact absurd h n1
    · exact absurd h n2
    · exact absurd h n4
    · exact Or.inl h
    · exact absurd (by omega : u = -e3) n3
    · exact Or.inr h
  have pd : u ∈ triG e1 e2 e3 → u = e2 - e1 - e3 ∨ u = e3 - e1 - e2 := by
    intro h
    rw [mem_triG] at h
    rcases h with h | h | h | h | h | h
    · exact absurd h n1
    · exact absurd h n2
    · exact absurd h n3
    · exact absurd (by omega : u = -e4) n4
    · exact Or.inl h
    · exact Or.inr h
  clear n1 n2 n3 n4 n5
  by_cases ga : u ∈ triG e2 e3 e4
  · have ha := pa ga
    refine Or.inl ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases pb h with h' | h' <;> omega
    · rcases pc h with h' | h'
      · exact hna (by omega)
      · omega
    · rcases pd h with h' | h' <;> omega
  · by_cases gb : u ∈ triG e1 e3 e4
    · have hb := pb gb
      refine Or.inr (Or.inl ⟨ga, fun h => ?_, fun h => ?_⟩)
      · rcases hb with h1 | h1 <;> rcases pc h with h' | h' <;> omega
      · rcases hb with h1 | h1 <;> rcases pd h with h' | h'
        · omega
        · omega
        · omega
        · exact hna (by omega)
    · by_cases gc : u ∈ triG e1 e2 e4
      · have hc := pc gc
        refine Or.inr (Or.inr (Or.inl ⟨ga, gb, fun h => ?_⟩))
        rcases hc with h1 | h1 <;> rcases pd h with h' | h' <;> omega
      · exact Or.inr (Or.inr (Or.inr ⟨ga, gb, gc⟩))
lemma apexA {e1 e2 e3 e4 o σ w : ℤ} (h12 : e1 < e2) (h23 : e2 < e3)
    (hp : e1 + e4 = e2 + e3) (hw : w ≠ -(e1 + e4))
    (gb : e1 + e3 + e4 + o = σ ∨ w ∈ triE e1 e3 e4)
    (gc : e1 + e2 + e4 + o = σ ∨ w ∈ triE e1 e2 e4)
    (gd : e1 + e2 + e3 + o = σ ∨ w ∈ triE e1 e2 e3) :
    (e1 + e3 + e4 + o = σ ∧ w = -(e1 + e2)) ∨ (e1 + e2 + e4 + o = σ ∧ w = -(e1 + e3)) := by
  rw [mem_triE] at gb gc gd
  by_cases xb : e1 + e3 + e4 + o = σ
  · have tc := gc.resolve_left (by omega)
    have td := gd.resolve_left (by omega)
    clear gb gc gd
    exact Or.inl ⟨xb, by omega⟩
  · have tb := gb.resolve_left xb
    by_cases xc : e1 + e2 + e4 + o = σ
    · have td := gd.resolve_left (by omega)
      clear gb gc gd xb
      exact Or.inr ⟨xc, by omega⟩
    · have tc := gc.resolve_left xc
      clear gb gc gd xb xc
      exfalso
      omega
lemma apexB {e1 e2 e3 e4 o σ w : ℤ} (h12 : e1 < e2) (h23 : e2 < e3)
    (hp : e1 + e4 = e2 + e3) (hw : w ≠ -(e1 + e4))
    (ga : e2 + e3 + e4 + o = σ ∨ w ∈ triE e2 e3 e4)
    (gc : e1 + e2 + e4 + o = σ ∨ w ∈ triE e1 e2 e4)
    (gd : e1 + e2 + e3 + o = σ ∨ w ∈ triE e1 e2 e3) :
    (e2 + e3 + e4 + o = σ ∧ w = -(e1 + e2)) ∨ (e1 + e2 + e3 + o = σ ∧ w = -(e2 + e4)) := by
  rw [mem_triE] at ga gc gd
  by_cases xa : e2 + e3 + e4 + o = σ
  · have tc := gc.resolve_left (by omega)
    have td := gd.resolve_left (by omega)
    clear ga gc gd
    exact Or.inl ⟨xa, by omega⟩
  · have ta := ga.resolve_left xa
    by_cases xd : e1 + e2 + e3 + o = σ
    · have tc := gc.resolve_left (by omega)
      clear ga gc gd xa
      exact Or.inr ⟨xd, by omega⟩
    · have td := gd.resolve_left xd
      clear ga gc gd xa xd
      exfalso
      omega
lemma apexC {e1 e2 e3 e4 o σ w : ℤ} (h12 : e1 < e2) (h23 : e2 < e3)
    (hp : e1 + e4 = e2 + e3) (hw : w ≠ -(e1 + e4))
    (ga : e2 + e3 + e4 + o = σ ∨ w ∈ triE e2 e3 e4)
    (gb : e1 + e3 + e4 + o = σ ∨ w ∈ triE e1 e3 e4)
    (gd : e1 + e2 + e3 + o = σ ∨ w ∈ triE e1 e2 e3) :
    (e2 + e3 + e4 + o = σ ∧ w = -(e1 + e3)) ∨ (e1 + e2 + e3 + o = σ ∧ w = -(e3 + e4)) := by
  rw [mem_triE] at ga gb gd
  by_cases xa : e2 + e3 + e4 + o = σ
  · have tb := gb.resolve_left (by omega)
    have td := gd.resolve_left (by omega)
    clear ga gb gd
    exact Or.inl ⟨xa, by omega⟩
  · have ta := ga.resolve_left xa
    by_cases xd : e1 + e2 + e3 + o = σ
    · have tb := gb.resolve_left (by omega)
      clear ga gb gd xa
      exact Or.inr ⟨xd, by omega⟩
    · have td := gd.resolve_left xd
      clear ga gb gd xa xd
      exfalso
      omega
lemma apexD {e1 e2 e3 e4 o σ w : ℤ} (h12 : e1 < e2) (h23 : e2 < e3)
    (hp : e1 + e4 = e2 + e3) (hw : w ≠ -(e1 + e4))
    (ga : e2 + e3 + e4 + o = σ ∨ w ∈ triE e2 e3 e4)
    (gb : e1 + e3 + e4 + o = σ ∨ w ∈ triE e1 e3 e4)
    (gc : e1 + e2 + e4 + o = σ ∨ w ∈ triE e1 e2 e4) :
    (e1 + e3 + e4 + o = σ ∧ w = -(e2 + e4)) ∨ (e1 + e2 + e4 + o = σ ∧ w = -(e3 + e4)) := by
  rw [mem_triE] at ga gb gc
  by_cases xb : e1 + e3 + e4 + o = σ
  · have ta := ga.resolve_left (by omega)
    have tc := gc.resolve_left (by omega)
    clear ga gb gc
    exact Or.inl ⟨xb, by omega⟩
  · have tb := gb.resolve_left xb
    by_cases xc : e1 + e2 + e4 + o = σ
    · have ta := ga.resolve_left (by omega)
      clear ga gb gc xb
      exact Or.inr ⟨xc, by omega⟩
    · have tc := gc.resolve_left xc
      clear ga gb gc xb xc
      exfalso
      omega
lemma cellE42 {e1 e2 e3 e4 o1 o2 σ u v : ℤ} (h12 : e1 < e2) (h23 : e2 < e3)
    (hp : e1 + e4 = e2 + e3) (hna : e3 - e1 ≠ 2 * (e2 - e1)) (ho : o1 < o2)
    (fa1 : e2 + e3 + e4 + o1 = σ ∨ u ∈ triG e2 e3 e4 ∨ v + o1 ∈ triE e2 e3 e4)
    (fa2 : e2 + e3 + e4 + o2 = σ ∨ u ∈ triG e2 e3 e4 ∨ v + o2 ∈ triE e2 e3 e4)
    (fb1 : e1 + e3 + e4 + o1 = σ ∨ u ∈ triG e1 e3 e4 ∨ v + o1 ∈ triE e1 e3 e4)
    (fb2 : e1 + e3 + e4 + o2 = σ ∨ u ∈ triG e1 e3 e4 ∨ v + o2 ∈ triE e1 e3 e4)
    (fc1 : e1 + e2 + e4 + o1 = σ ∨ u ∈ triG e1 e2 e4 ∨ v + o1 ∈ triE e1 e2 e4)
    (fc2 : e1 + e2 + e4 + o2 = σ ∨ u ∈ triG e1 e2 e4 ∨ v + o2 ∈ triE e1 e2 e4)
    (fd1 : e1 + e2 + e3 + o1 = σ ∨ u ∈ triG e1 e2 e3 ∨ v + o1 ∈ triE e1 e2 e3)
    (fd2 : e1 + e2 + e3 + o2 = σ ∨ u ∈ triG e1 e2 e3 ∨ v + o2 ∈ triE e1 e2 e3) :
    u ∈ ({-e1, -e2, -e3, -e4, e3 - e2 - e4} : Finset ℤ) ∨ v + o1 = -(e1 + e4) ∨
      v + o2 = -(e1 + e4) := by
  by_contra hcon
  simp only [mem_insert, mem_singleton, not_or] at hcon
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, hw1, hw2⟩ := hcon
  rcases posE5 h12 h23 hp hna n1 n2 n3 n4 n5 with
    ⟨nb, nc, nd⟩ | ⟨na, nc, nd⟩ | ⟨na, nb, nd⟩ | ⟨na, nb, nc⟩
  · rcases apexA h12 h23 hp hw1 (or_drop_mid fb1 nb) (or_drop_mid fc1 nc)
        (or_drop_mid fd1 nd) with ⟨x1, y1⟩ | ⟨x1, y1⟩ <;>
      rcases apexA h12 h23 hp hw2 (or_drop_mid fb2 nb) (or_drop_mid fc2 nc)
        (or_drop_mid fd2 nd) with ⟨x2, y2⟩ | ⟨x2, y2⟩ <;>
      omega
  · rcases apexB h12 h23 hp hw1 (or_drop_mid fa1 na) (or_drop_mid fc1 nc)
        (or_drop_mid fd1 nd) with ⟨x1, y1⟩ | ⟨x1, y1⟩ <;>
      rcases apexB h12 h23 hp hw2 (or_drop_mid fa2 na) (or_drop_mid fc2 nc)
        (or_drop_mid fd2 nd) with ⟨x2, y2⟩ | ⟨x2, y2⟩ <;>
      omega
  · rcases apexC h12 h23 hp hw1 (or_drop_mid fa1 na) (or_drop_mid fb1 nb)
        (or_drop_mid fd1 nd) with ⟨x1, y1⟩ | ⟨x1, y1⟩ <;>
      rcases apexC h12 h23 hp hw2 (or_drop_mid fa2 na) (or_drop_mid fb2 nb)
        (or_drop_mid fd2 nd) with ⟨x2, y2⟩ | ⟨x2, y2⟩ <;>
      omega
  · rcases apexD h12 h23 hp hw1 (or_drop_mid fa1 na) (or_drop_mid fb1 nb)
        (or_drop_mid fc1 nc) with ⟨x1, y1⟩ | ⟨x1, y1⟩ <;>
      rcases apexD h12 h23 hp hw2 (or_drop_mid fa2 na) (or_drop_mid fb2 nb)
        (or_drop_mid fc2 nc) with ⟨x2, y2⟩ | ⟨x2, y2⟩ <;>
      omega
lemma cellE42ap {e1 e2 e3 e4 o1 o2 σ u v : ℤ} (h12 : e1 < e2) (h23 : e2 < e3)
    (hp : e1 + e4 = e2 + e3) (hap : e3 - e1 = 2 * (e2 - e1)) (ho : o1 < o2)
    (fa1 : e2 + e3 + e4 + o1 = σ ∨ u ∈ triG e2 e3 e4 ∨ v + o1 ∈ triE e2 e3 e4)
    (fa2 : e2 + e3 + e4 + o2 = σ ∨ u ∈ triG e2 e3 e4 ∨ v + o2 ∈ triE e2 e3 e4)
    (fb1 : e1 + e3 + e4 + o1 = σ ∨ u ∈ triG e1 e3 e4 ∨ v + o1 ∈ triE e1 e3 e4)
    (fb2 : e1 + e3 + e4 + o2 = σ ∨ u ∈ triG e1 e3 e4 ∨ v + o2 ∈ triE e1 e3 e4)
    (fc1 : e1 + e2 + e4 + o1 = σ ∨ u ∈ triG e1 e2 e4 ∨ v + o1 ∈ triE e1 e2 e4)
    (fc2 : e1 + e2 + e4 + o2 = σ ∨ u ∈ triG e1 e2 e4 ∨ v + o2 ∈ triE e1 e2 e4)
    (fd1 : e1 + e2 + e3 + o1 = σ ∨ u ∈ triG e1 e2 e3 ∨ v + o1 ∈ triE e1 e2 e3)
    (fd2 : e1 + e2 + e3 + o2 = σ ∨ u ∈ triG e1 e2 e3 ∨ v + o2 ∈ triE e1 e2 e3) :
    u ∈ ({-e1, -e2, -e3, -e4, e2 - e3 - e4, e4 - e1 - e3} : Finset ℤ) ∨
      v + o1 = -(e1 + e4) ∨ v + o2 = -(e1 + e4) := by
  by_contra hcon
  simp only [mem_insert, mem_singleton, not_or] at hcon
  obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, hw1, hw2⟩ := hcon
  have na : u ∉ triG e2 e3 e4 := by
    intro h
    rw [mem_triG] at h
    rcases h with h | h | h | h | h | h
    · exact n2 h
    · exact n3 h
    · exact n4 h
    · exact n5 h
    · exact n3 (by omega)
    · exact n1 (by omega)
  have nd : u ∉ triG e1 e2 e3 := by
    intro h
    rw [mem_triG] at h
    rcases h with h | h | h | h | h | h
    · exact n1 h
    · exact n2 h
    · exact n3 h
    · exact n4 (by omega)
    · exact n2 (by omega)
    · exact n6 (by omega)
  have pb : u ∈ triG e1 e3 e4 → u = e1 - e3 - e4 := by
    intro h
    rw [mem_triG] at h
    rcases h with h | h | h | h | h | h
    · exact absurd h n1
    · exact absurd h n3
    · exact absurd h n4
    · exact h
    · exact absurd (by omega : u = -e2) n2
    · exact absurd h n6
  have pc : u ∈ triG e1 e2 e4 → u = e4 - e1 - e2 := by
    intro h
    rw [mem_triG] at h
    rcases h with h | h | h | h | h | h
    · exact absurd h n1
    · exact absurd h n2
    · exact absurd h n4
    · exact absurd (by omega : u = e2 - e3 - e4) n5
    · exact absurd (by omega : u = -e3) n3
    · exact h
  by_cases gc : u ∈ triG e1 e2 e4
  · have nb : u ∉ triG e1 e3 e4 := fun h => by have := pb h; have := pc gc; omega
    rcases apexC h12 h23 hp hw1 (or_drop_mid fa1 na) (or_drop_mid fb1 nb)
        (or_drop_mid fd1 nd) with ⟨x1, y1⟩ | ⟨x1, y1⟩ <;>
      rcases apexC h12 h23 hp hw2 (or_drop_mid fa2 na) (or_drop_mid fb2 nb)
        (or_drop_mid fd2 nd) with ⟨x2, y2⟩ | ⟨x2, y2⟩ <;>
      omega
  · rcases apexB h12 h23 hp hw1 (or_drop_mid fa1 na) (or_drop_mid fc1 gc)
        (or_drop_mid fd1 nd) with ⟨x1, y1⟩ | ⟨x1, y1⟩ <;>
      rcases apexB h12 h23 hp hw2 (or_drop_mid fa2 na) (or_drop_mid fc2 gc)
        (or_drop_mid fd2 nd) with ⟨x2, y2⟩ | ⟨x2, y2⟩ <;>
      omega
lemma treeAt {W : Finset ℤ} {k1 k2 k3 o σ u v : ℤ} (h12 : k1 < k2) (h23 : k2 < k3)
    (p1 : k1 % 2 = 0) (p2 : k2 % 2 = 0) (p3 : k3 % 2 = 0) (po : o % 2 = 1)
    (hW : insert o {k1, k2, k3} ⊆ W)
    (h : ∀ H ⊆ W, H.card = 4 → Aff H → H.sum id ≠ σ → Form H (-1) u ∨ Form H (-3) v) :
    k1 + k2 + k3 + o = σ ∨
      Form (insert o {k1, k2, k3}) (-1) u ∨ Form (insert o {k1, k2, k3}) (-3) v := by
  obtain ⟨hs, hc, ha, hsum⟩ := tree31 (c := 0) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hW
  by_cases he : k1 + k2 + k3 + o = σ
  · exact Or.inl he
  · exact Or.inr (h _ hs hc ha (by rw [hsum]; exact he))
lemma treeE {W : Finset ℤ} {k1 k2 k3 o σ u v : ℤ} (h12 : k1 < k2) (h23 : k2 < k3)
    (p1 : k1 % 2 = 0) (p2 : k2 % 2 = 0) (p3 : k3 % 2 = 0) (po : o % 2 = 1)
    (pu : u % 2 = 0) (pv : v % 2 = 1) (hW : insert o {k1, k2, k3} ⊆ W)
    (h : ∀ H ⊆ W, H.card = 4 → Aff H → H.sum id ≠ σ → Form H (-1) u ∨ Form H (-3) v) :
    k1 + k2 + k3 + o = σ ∨ u ∈ triG k1 k2 k3 ∨ v + o ∈ triE k1 k2 k3 :=
  (treeAt h12 h23 p1 p2 p3 po hW h).imp_right (tree3 (c := 0) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
lemma treeO {W : Finset ℤ} {k1 k2 k3 o σ u v : ℤ} (h12 : k1 < k2) (h23 : k2 < k3)
    (p1 : k1 % 2 = 0) (p2 : k2 % 2 = 0) (p3 : k3 % 2 = 0) (po : o % 2 = 1)
    (pu : u % 2 = 1) (pv : v % 2 = 0) (hW : insert o {k1, k2, k3} ⊆ W)
    (h : ∀ H ⊆ W, H.card = 4 → Aff H → H.sum id ≠ σ → Form H (-1) u ∨ Form H (-3) v) :
    k1 + k2 + k3 + o = σ ∨ (u - o ∈ triE k1 k2 k3 ∨ u + o ∈ triD k1 k2 k3) ∨
      v = -(k1 + k2 + k3) :=
  (treeAt h12 h23 p1 p2 p3 po hW h).imp_right fun h' => h'.imp
    (treeO1 (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
    (treeO3 (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
lemma coinc42 {W S D : Finset ℤ} {e1 e2 e3 e4 o1 o2 : ℤ} (h12 : e1 < e2) (h23 : e2 < e3)
    (hp : e1 + e4 = e2 + e3) (ho : o1 < o2)
    (p1 : e1 % 2 = 0) (p2 : e2 % 2 = 0) (p3 : e3 % 2 = 0) (p4 : e4 % 2 = 0)
    (q1 : o1 % 2 = 1) (q2 : o2 % 2 = 1)
    (hCW : ({e1, e2, e3, e4} : Finset ℤ) ⊆ W) (hOW : ({o1, o2} : Finset ℤ) ⊆ W)
    (oS : ∀ s ∈ S, s % 2 = 1) (oD : ∀ d ∈ D, d % 2 = 1) (hD6 : 6 ≤ D.card)
    (hrow : ∀ s ∈ S, ∃ σ : ℤ, ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v →
      ∀ H ⊆ W, H.card = 4 → Aff H → H.sum id ≠ σ → Form H (-1) u ∨ Form H (-3) v) :
    S.card ≤ 14 := by
  classical
  have h34 : e3 < e4 := by omega
  have tA : ({e2, e3, e4} : Finset ℤ) ⊆ W := (subset_insert _ _).trans hCW
  have tB : ({e1, e3, e4} : Finset ℤ) ⊆ W :=
    (insert_subset_insert _ (subset_insert _ _)).trans hCW
  have tC : ({e1, e2, e4} : Finset ℤ) ⊆ W :=
    (insert_subset_insert _ (insert_subset_insert _ (subset_insert _ _))).trans hCW
  have tD : ({e1, e2, e3} : Finset ℤ) ⊆ W := (insert_subset_insert _ (insert_subset_insert _
    (singleton_subset_iff.mpr (mem_insert_self _ _)))).trans hCW
  have m1 : o1 ∈ W := hOW (mem_insert_self _ _)
  have m2 : o2 ∈ W := hOW (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨G, cG, hG⟩ : ∃ G : Finset ℤ, G.card ≤ 6 ∧ ∀ σ u v : ℤ,
      (e2 + e3 + e4 + o1 = σ ∨ u ∈ triG e2 e3 e4 ∨ v + o1 ∈ triE e2 e3 e4) →
      (e2 + e3 + e4 + o2 = σ ∨ u ∈ triG e2 e3 e4 ∨ v + o2 ∈ triE e2 e3 e4) →
      (e1 + e3 + e4 + o1 = σ ∨ u ∈ triG e1 e3 e4 ∨ v + o1 ∈ triE e1 e3 e4) →
      (e1 + e3 + e4 + o2 = σ ∨ u ∈ triG e1 e3 e4 ∨ v + o2 ∈ triE e1 e3 e4) →
      (e1 + e2 + e4 + o1 = σ ∨ u ∈ triG e1 e2 e4 ∨ v + o1 ∈ triE e1 e2 e4) →
      (e1 + e2 + e4 + o2 = σ ∨ u ∈ triG e1 e2 e4 ∨ v + o2 ∈ triE e1 e2 e4) →
      (e1 + e2 + e3 + o1 = σ ∨ u ∈ triG e1 e2 e3 ∨ v + o1 ∈ triE e1 e2 e3) →
      (e1 + e2 + e3 + o2 = σ ∨ u ∈ triG e1 e2 e3 ∨ v + o2 ∈ triE e1 e2 e3) →
      u ∈ G ∨ v + o1 = -(e1 + e4) ∨ v + o2 = -(e1 + e4) := by
    by_cases hap : e3 - e1 = 2 * (e2 - e1)
    · exact ⟨{-e1, -e2, -e3, -e4, e2 - e3 - e4, e4 - e1 - e3}, card_le_six,
        fun σ u v fa1 fa2 fb1 fb2 fc1 fc2 fd1 fd2 =>
          cellE42ap h12 h23 hp hap ho fa1 fa2 fb1 fb2 fc1 fc2 fd1 fd2⟩
    · exact ⟨{-e1, -e2, -e3, -e4, e3 - e2 - e4}, card_le_five.trans (by norm_num),
        fun σ u v fa1 fa2 fb1 fb2 fc1 fc2 fd1 fd2 =>
          cellE42 h12 h23 hp hap ho fa1 fa2 fb1 fb2 fc1 fc2 fd1 fd2⟩
  have even : ∀ s ∈ S, ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v → u % 2 = 0 →
      u ∈ G ∨ v ∈ ({-(e1 + e4) - o1, -(e1 + e4) - o2} : Finset ℤ) := by
    intro s hs d hd u v hu hv pu
    obtain ⟨σ, hσ⟩ := hrow s hs
    have h := hσ d hd u v hu hv
    have pv : v % 2 = 1 := by have := oS s hs; have := oD d hd; omega
    have h13 : e1 < e3 := h12.trans h23
    have h24 : e2 < e4 := h23.trans h34
    rcases hG σ u v
        (treeE h23 h34 p2 p3 p4 q1 pu pv (insert_subset m1 tA) h)
        (treeE h23 h34 p2 p3 p4 q2 pu pv (insert_subset m2 tA) h)
        (treeE h13 h34 p1 p3 p4 q1 pu pv (insert_subset m1 tB) h)
        (treeE h13 h34 p1 p3 p4 q2 pu pv (insert_subset m2 tB) h)
        (treeE h12 h24 p1 p2 p4 q1 pu pv (insert_subset m1 tC) h)
        (treeE h12 h24 p1 p2 p4 q2 pu pv (insert_subset m2 tC) h)
        (treeE h12 h23 p1 p2 p3 q1 pu pv (insert_subset m1 tD) h)
        (treeE h12 h23 p1 p2 p3 q2 pu pv (insert_subset m2 tD) h)
      with h' | h' | h'
    · exact Or.inl h'
    · right; rw [mem_insert]; left; omega
    · right; rw [mem_insert, mem_singleton]; right; omega
  have odd : ∀ s ∈ S, ∀ d ∈ D, ∀ u v : ℤ, s + d = 2 * u → s - d = 2 * v → u % 2 = 1 →
      u ∈ Go42 e1 e2 e3 e4 o1 := by
    intro s hs d hd u v hu hv pu
    obtain ⟨σ, hσ⟩ := hrow s hs
    have h := hσ d hd u v hu hv
    have pv : v % 2 = 0 := by have := oS s hs; have := oD d hd; omega
    exact cellO42 h12 h23 hp
      (treeO h23 h34 p2 p3 p4 q1 pu pv (insert_subset m1 tA) h)
      (treeO (h12.trans h23) h34 p1 p3 p4 q1 pu pv (insert_subset m1 tB) h)
      (treeO h12 h23 p1 p2 p3 q1 pu pv (insert_subset m1 tD) h)
  have blockE : ∀ S' D' : Finset ℤ, S' ⊆ S → D' ⊆ D → (∀ s ∈ S', ∀ d ∈ D', (s + d) % 4 = 0) →
      S'.card + D'.card ≤ 10 ∨ S'.card = 0 ∨ D'.card = 0 := by
    intro S' D' hS' hD' h4
    have := trans_exc2 (T := S') (D := D') (P := G.image (2 * ·))
      (S := ({-(e1 + e4) - o1, -(e1 + e4) - o2} : Finset ℤ).image (2 * ·)) (δ := 0)
      (fun s hs d hd => by
        have e1' : s + d = 2 * ((s + d) / 2) := by have := h4 s hs d hd; omega
        have e2' : s - d = 2 * ((s - d) / 2) := by have := h4 s hs d hd; omega
        rcases even s (hS' hs) d (hD' hd) _ _ e1' e2' (by have := h4 s hs d hd; omega) with h | h
        · exact Or.inl (mem_image.mpr ⟨_, h, e1'.symm⟩)
        · exact Or.inr (mem_image.mpr ⟨_, h, by rw [sub_zero]; exact e2'.symm⟩))
    have c1 : (G.image (2 * ·)).card ≤ 6 := card_image_le.trans cG
    have c2 : (({-(e1 + e4) - o1, -(e1 + e4) - o2} : Finset ℤ).image (2 * ·)).card ≤ 2 :=
      card_image_le.trans card_le_two
    omega
  have blockO : ∀ S' D' : Finset ℤ, S' ⊆ S → D' ⊆ D → (∀ s ∈ S', ∀ d ∈ D', (s + d) % 4 = 2) →
      S'.card + D'.card ≤ 15 ∨ S'.card = 0 ∨ D'.card = 0 := by
    intro S' D' hS' hD' h4
    have := trans_exc (T := S') (D := D') (P := (Go42 e1 e2 e3 e4 o1).image (2 * ·)) (S := ∅)
      (δ := 0) (fun s hs d hd => by
        have e1' : s + d = 2 * ((s + d) / 2) := by have := h4 s hs d hd; omega
        have e2' : s - d = 2 * ((s - d) / 2) := by have := h4 s hs d hd; omega
        exact Or.inl (mem_image.mpr ⟨_, odd s (hS' hs) d (hD' hd) _ _ e1' e2'
          (by have := h4 s hs d hd; omega), e1'.symm⟩))
    have c1 : ((Go42 e1 e2 e3 e4 o1).image (2 * ·)).card ≤ 14 :=
      card_image_le.trans (card_Go42 _ _ _ _ _)
    rw [card_empty] at this
    omega
  set D1 := D.filter (fun d => d % 4 = 1) with hD1
  set D3 := D.filter (fun d => ¬ d % 4 = 1) with hD3
  set S1 := S.filter (fun s => s % 4 = 1) with hS1
  set S3 := S.filter (fun s => ¬ s % 4 = 1) with hS3
  have cD : D1.card + D3.card = D.card := card_filter_add_card_filter_not _
  have cS : S1.card + S3.card = S.card := card_filter_add_card_filter_not _
  have mS1 : ∀ s ∈ S1, s % 4 = 1 := fun s hs => (mem_filter.mp hs).2
  have mS3 : ∀ s ∈ S3, s % 4 = 3 := fun s hs => by
    have := oS s (mem_filter.mp hs).1; have := (mem_filter.mp hs).2; omega
  have mD1 : ∀ d ∈ D1, d % 4 = 1 := fun d hd => (mem_filter.mp hd).2
  have mD3 : ∀ d ∈ D3, d % 4 = 3 := fun d hd => by
    have := oD d (mem_filter.mp hd).1; have := (mem_filter.mp hd).2; omega
  have k1 := blockE S1 D3 (filter_subset _ _) (filter_subset _ _) (fun s hs d hd => by
    have := mS1 s hs; have := mD3 d hd; omega)
  have k2 := blockE S3 D1 (filter_subset _ _) (filter_subset _ _) (fun s hs d hd => by
    have := mS3 s hs; have := mD1 d hd; omega)
  have k3 := blockO S1 D1 (filter_subset _ _) (filter_subset _ _) (fun s hs d hd => by
    have := mS1 s hs; have := mD1 d hd; omega)
  have k4 := blockO S3 D3 (filter_subset _ _) (filter_subset _ _) (fun s hs d hd => by
    have := mS3 s hs; have := mD3 d hd; omega)
  omega
lemma excl42 {W T D : Finset ℤ} {e1 e2 e3 e4 o1 o2 : ℤ} (h12 : e1 < e2) (h23 : e2 < e3)
    (hp : e1 + e4 = e2 + e3) (ho : o1 < o2)
    (p1 : e1 % 2 = 0) (p2 : e2 % 2 = 0) (p3 : e3 % 2 = 0) (p4 : e4 % 2 = 0)
    (q1 : o1 % 2 = 1) (q2 : o2 % 2 = 1)
    (hCW : ({e1, e2, e3, e4} : Finset ℤ) ⊆ W) (hOW : ({o1, o2} : Finset ℤ) ⊆ W)
    (hD6 : 6 ≤ D.card)
    (hT : ∀ t ∈ T, ∃ σ : ℤ, ∀ d ∈ D, ∀ H ⊆ W, H.card = 4 → Aff H → H.sum id ≠ σ →
      Form H (-1) (t + d)) : T.card ≤ 10 := by
  have tA : ({e2, e3, e4} : Finset ℤ) ⊆ W := (subset_insert _ _).trans hCW
  have sA1 : insert o1 {e2, e3, e4} ⊆ W := insert_subset (hOW (mem_insert_self _ _)) tA
  have sA2 : insert o2 {e2, e3, e4} ⊆ W :=
    insert_subset (hOW (mem_insert_of_mem (mem_singleton_self _))) tA
  have sB1 : insert o1 {e1, e3, e4} ⊆ W := insert_subset (hOW (mem_insert_self _ _))
    ((insert_subset_insert _ (subset_insert _ _)).trans hCW)
  obtain ⟨a1s, a1c, a1a, a1e⟩ := tree31 (c := 0) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) sA1
  obtain ⟨a2s, a2c, a2a, a2e⟩ := tree31 (c := 0) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) sA2
  obtain ⟨b1s, b1c, b1a, b1e⟩ := tree31 (c := 0) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) sB1
  obtain ⟨t0, t1, d0, d1, k1, k2, k3, k4, k5, k6⟩ := trans_par (T := T) (D := D)
    (Ge := triG e2 e3 e4) (Go := Go42 e1 e2 e3 e4 o1)
    (fun t ht d hd hpar => by
      obtain ⟨σ, hσ⟩ := hT t ht
      rcases two_trees (hσ d hd) a1s a1c a1a a2s a2c a2a (by rw [a1e, a2e]; omega) with h | h
      · exact tree3_u (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) h
      · exact tree3_u (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) h)
    (fun t ht d hd hpar => by
      obtain ⟨σ, hσ⟩ := hT t ht
      rcases two_trees (hσ d hd) a1s a1c a1a b1s b1c b1a (by rw [a1e, b1e]; omega) with h | h
      · exact goA hp (treeO1 (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) h)
      · exact goB hp (treeO1 (c := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) h))
  have g1 : (triG e2 e3 e4).card ≤ 6 := card_le_six
  have g2 := card_Go42 e1 e2 e3 e4 o1
  omega
theorem capTriv {H S X : Finset ℤ} (hHc : H.card = 4) (hS7 : 7 ≤ S.card)
    (hX : ∀ x ∈ X, ∀ s ∈ S, Form H (-1) (x + s) ∨ Form H (-3) (x - s)) : X.card ≤ 15 := by
  classical
  obtain ⟨h1, h2, h3, h4, l12, l23, l34, rfl⟩ := finset_card_four_sorted hHc
  have n1 : h1 ∉ ({h2, h3, h4} : Finset ℤ) := by simp only [mem_insert, mem_singleton]; omega
  have mP : ∀ v, Form (insert h1 {h2, h3, h4}) (-1) v → v ∈ triG h2 h3 h4 ∪
      (triE h2 h3 h4).image (· + h1) ∪ (triD h2 h3 h4).image (· - h1) := by
    intro v h
    rcases (form_insert n1).mp h with h' | h' | h'
    · exact mem_union_left _ (mem_union_left _ (form3_m1 (by omega) (by omega) (by omega) h'))
    · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨v - h1, form3_m2 (by omega)
        (by omega) (by omega) (by rwa [show (-1 : ℤ) - 1 = -2 by norm_num] at h'), by ring⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨v + h1, form3_0 (by omega) (by omega) (by omega)
        (by rwa [show (-1 : ℤ) + 1 = 0 by norm_num] at h'), by ring⟩)
  have mQ : ∀ v, Form (insert h1 {h2, h3, h4}) (-3) v →
      v ∈ insert (-(h2 + h3 + h4)) ((triE h2 h3 h4).image (· - h1)) := by
    intro v h
    rcases (form_insert n1).mp h with h' | h' | h'
    · exact mem_insert.mpr (Or.inl (form3_m3 (by omega) (by omega) (by omega) h'))
    · have := form_card_le h'
      have c3 : ({h2, h3, h4} : Finset ℤ).card ≤ 3 := card_le_three
      norm_num at this; omega
    · exact mem_insert_of_mem (mem_image.mpr ⟨v + h1, form3_m2 (by omega) (by omega) (by omega)
        (by rwa [show (-3 : ℤ) + 1 = -2 by norm_num] at h'), by ring⟩)
  have cP : (triG h2 h3 h4 ∪ (triE h2 h3 h4).image (· + h1) ∪
      (triD h2 h3 h4).image (· - h1)).card ≤ 16 := by
    have u1 := card_union_le (triG h2 h3 h4 ∪ (triE h2 h3 h4).image (· + h1))
      ((triD h2 h3 h4).image (· - h1))
    have u2 := card_union_le (triG h2 h3 h4) ((triE h2 h3 h4).image (· + h1))
    have g : (triG h2 h3 h4).card ≤ 6 := card_le_six
    have e : ((triE h2 h3 h4).image (· + h1)).card ≤ 3 := card_image_le.trans card_le_three
    have d : ((triD h2 h3 h4).image (· - h1)).card ≤ 7 :=
      card_image_le.trans (card_triD _ _ _)
    omega
  have cQ : (insert (-(h2 + h3 + h4)) ((triE h2 h3 h4).image (· - h1))).card ≤ 4 := by
    have e : ((triE h2 h3 h4).image (· - h1)).card ≤ 3 := card_image_le.trans card_le_three
    have := card_insert_le (-(h2 + h3 + h4)) ((triE h2 h3 h4).image (· - h1))
    omega
  rcases trans_exc2 (T := X) (D := S) (δ := 0) (fun x hx s hs => by
    rcases hX x hx s hs with h | h
    · exact Or.inl (mP _ h)
    · right; rw [sub_zero]; exact mQ _ h) with h | h | h
  · omega
  · omega
  · omega
theorem capStar {Y Z X : Finset ℤ} {c0 : ℤ} (hY : ∀ y ∈ Y, y % 2 = c0 % 2)
    (hZ : ∀ z ∈ Z, z % 2 ≠ c0 % 2) (fY : Free 5 Y) (hY6 : 6 ≤ Y.card) (hZ5 : 5 ≤ Z.card)
    (hYZ : Y.card = 6 → 6 ≤ Z.card)
    (hX : ∀ x ∈ X, ∃ σ : ℤ, ∀ H ⊆ Y, H.card = 4 → Aff H → H.sum id ≠ σ →
      ∀ z ∈ Z, Form H (-1) (x + z) ∨ Form H (-3) (x - z)) :
    X.card ≤ 14 := by
  classical
  rcases X.eq_empty_or_nonempty with hXe | ⟨x0, hx0⟩
  · rw [hXe, card_empty]; omega
  obtain ⟨z0, hz0⟩ : Z.Nonempty := card_pos.mp (by omega)
  have cY := card_le_seven_of_free5 fY
  obtain ⟨C, O, r, q, hq, eC, oO, hCne, hOne, hle, hcard, hYCO, hfree⟩ :=
    normal_form (by omega : 2 ≤ Y.card)
  obtain ⟨fC, -⟩ := hfree 4 fY
  have cC := card_le_four_of_free4 fC
  have hq0 : q ≠ 0 := hq.ne'
  obtain ⟨pq, pr⟩ : q % 2 = 0 ∧ r % 2 = c0 % 2 := by
    obtain ⟨e, he⟩ := hCne
    obtain ⟨o, ho⟩ := hOne
    have ye := hY (aff r q e) (by rw [hYCO]; exact mem_image_of_mem _ (mem_union_left _ he))
    have yo := hY (aff r q o) (by rw [hYCO]; exact mem_image_of_mem _ (mem_union_right _ ho))
    have pe := eC e he
    have po := oO o ho
    simp only [aff] at ye yo
    obtain ⟨e', rfl⟩ : ∃ e', e = 2 * e' := ⟨e / 2, by omega⟩
    obtain ⟨o', rfl⟩ : ∃ o', o = 2 * o' + 1 := ⟨o / 2, by omega⟩
    have m1 : q * (2 * e') = 2 * (q * e') := by ring
    have m2 : q * (2 * o' + 1) = 2 * (q * o') + q := by ring
    omega
  choose σf hσf using hX
  have k1 : ∀ x (hx : x ∈ X), ∀ z ∈ Z, ¬ q ∣ x + z + r →
      ∀ H ⊆ Y, H.card = 4 → Aff H → Form H 3 (z - x) ∨ H.sum id = σf x hx := by
    intro x hx z hz hn H hH hHc hHa
    by_cases hs : H.sum id = σf x hx
    · exact Or.inr hs
    · left
      rcases hσf x hx H hH hHc hHa hs z hz with h | h
      · exfalso
        obtain ⟨H', -, rfl⟩ := subset_image_aff (hYCO ▸ hH)
        obtain ⟨w', hw', -⟩ := (form_image_aff hq0).mp h
        exact hn ⟨w', by linarith⟩
      · have h' := form_neg h
        rwa [show -(x - z) = z - x by ring, neg_neg] at h'
  have bad2 : ∀ x ∈ X, (Z.filter (fun z => ¬ q ∣ x + z + r)).card ≤ 2 := by
    intro x hx
    have h := (K1x (Q := (Z.filter (fun z => ¬ q ∣ x + z + r)).image (fun z => z - x)) fY hY6
      (fun w hw => by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
        obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
        exact ⟨σf x hx, k1 x hx z hz1 hz2⟩)).1
    rwa [card_image_of_injective _ (fun a b hab => by simpa using hab)] at h
  have cong : ∀ x ∈ X, q ∣ x - x0 := by
    intro x hx
    obtain ⟨z, hz, h1, h2⟩ : ∃ z ∈ Z, q ∣ x + z + r ∧ q ∣ x0 + z + r := by
      by_contra hn
      push Not at hn
      have hsub : Z.filter (fun z => ¬ ¬ q ∣ x + z + r) ⊆
          Z.filter (fun z => ¬ q ∣ x0 + z + r) := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz1, hn z hz1 (not_not.mp hz2)⟩
      have s1 := card_filter_add_card_filter_not (s := Z) (fun z => ¬ q ∣ x + z + r)
      have := card_le_card hsub
      have := bad2 x hx
      have := bad2 x0 hx0
      omega
    have := dvd_sub h1 h2
    rwa [show x + z + r - (x0 + z + r) = x - x0 by ring] at this
  by_cases hb : ∃ z ∈ Z, ¬ q ∣ x0 + z + r
  · obtain ⟨zb, hzb, hnb⟩ := hb
    have nb : ∀ x ∈ X, ¬ q ∣ x + zb + r := by
      intro x hx hd
      apply hnb
      have := dvd_sub hd (cong x hx)
      rwa [show x + zb + r - (x - x0) = x0 + zb + r by ring] at this
    have h := (K1x (Q := X.image (fun x => zb - x)) fY hY6 (fun w hw => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      exact ⟨σf x hx, k1 x hx zb hzb (nb x hx)⟩)).1
    rw [card_image_of_injective _ (fun a b hab => by simpa using hab)] at h
    omega
  push Not at hb
  have F1 : ∀ x ∈ X, ∀ z ∈ Z, q ∣ x + z + r := by
    intro x hx z hz
    have := dvd_add (hb z hz) (cong x hx)
    rwa [show x0 + z + r + (x - x0) = x + z + r by ring] at this
  obtain ⟨q', rfl⟩ : ∃ q', q = 2 * q' := ⟨q / 2, by omega⟩
  have hq' : q' ≠ 0 := by omega
  have hX : ∀ x ∈ X, ∃ σ : ℤ, ∀ H ⊆ Y, H.card = 4 → Aff H → H.sum id ≠ σ →
      ∀ z ∈ Z, Form H (-1) (x + z) ∨ Form H (-3) (x - z) := fun x hx => ⟨σf x hx, hσf x hx⟩
  have hsh : (C.card = 4 ∧ O.card = 3) ∨ (C.card = 3 ∧ O.card = 3) ∨
      (C.card = 4 ∧ O.card = 2) := by omega
  by_cases hco : 2 * q' ∣ 2 * z0 - 2 * r
  · obtain ⟨S, D, cS, cD, oS, oD, hrow⟩ := coincRows hq' hYCO pr hZ hx0 hz0 F1 hco hX
    rw [← cS]
    rcases hsh with ⟨h4, h3⟩ | ⟨h3, h3'⟩ | ⟨h4, h2⟩
    · obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := even_four eC h4
      obtain ⟨b1, b2, b3, h12, h23, rfl⟩ := odd_three oO h3
      exact coinc33 hab hbc h12 h23 (fun x hx => mem_union_left _ (by
        simp only [mem_insert, mem_singleton] at hx ⊢; tauto)) subset_union_right oS oD
        (by omega) hrow
    · obtain ⟨a, b, c, hab, hbc, rfl⟩ := even_three eC h3
      obtain ⟨b1, b2, b3, h12, h23, rfl⟩ := odd_three oO h3'
      exact coinc33 hab hbc h12 h23 subset_union_left subset_union_right oS oD (by omega) hrow
    · obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := even_four eC h4
      obtain ⟨b1, b2, l12, m1, m2⟩ : ∃ b1 b2 : ℤ, b1 < b2 ∧ 2 * b1 + 1 ∈ O ∧ 2 * b2 + 1 ∈ O := by
        obtain ⟨a', b', hne, ma, mb⟩ := odd_two oO (by omega)
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨a', b', h, ma, mb⟩
        · exact ⟨b', a', h, mb, ma⟩
      have hp : 2 * a + 2 * d = 2 * b + 2 * c := by
        have h := fC _ (subset_refl _) h4
        rw [aff_four_iff (by omega) (by omega) (by omega)] at h
        omega
      exact coinc42 (by omega) (by omega) hp (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) subset_union_left
        (insert_subset (mem_union_right _ m1) (singleton_subset_iff.mpr (mem_union_right _ m2)))
        oS oD (by have := hYZ (by omega); omega) hrow
  · obtain ⟨T, D, cT, cD, hrow⟩ := exclRows hq' hYCO hx0 hz0 F1 hco hX
    rw [← cT]
    rcases hsh with ⟨h4, h3⟩ | ⟨h3, h3'⟩ | ⟨h4, h2⟩
    · obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := even_four eC h4
      obtain ⟨b1, b2, b3, h12, h23, rfl⟩ := odd_three oO h3
      exact (excl33 hab hbc h12 h23 (fun x hx => mem_union_left _ (by
        simp only [mem_insert, mem_singleton] at hx ⊢; tauto)) subset_union_right
        (by omega) hrow).trans (by norm_num)
    · obtain ⟨a, b, c, hab, hbc, rfl⟩ := even_three eC h3
      obtain ⟨b1, b2, b3, h12, h23, rfl⟩ := odd_three oO h3'
      exact (excl33 hab hbc h12 h23 subset_union_left subset_union_right (by omega)
        hrow).trans (by norm_num)
    · obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := even_four eC h4
      obtain ⟨b1, b2, l12, m1, m2⟩ : ∃ b1 b2 : ℤ, b1 < b2 ∧ 2 * b1 + 1 ∈ O ∧ 2 * b2 + 1 ∈ O := by
        obtain ⟨a', b', hne, ma, mb⟩ := odd_two oO (by omega)
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨a', b', h, ma, mb⟩
        · exact ⟨b', a', h, mb, ma⟩
      have hp : 2 * a + 2 * d = 2 * b + 2 * c := by
        have h := fC _ (subset_refl _) h4
        rw [aff_four_iff (by omega) (by omega) (by omega)] at h
        omega
      exact (excl42 (by omega) (by omega) hp (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) subset_union_left
        (insert_subset (mem_union_right _ m1) (singleton_subset_iff.mpr (mem_union_right _ m2)))
        (by have := hYZ (by omega); omega) hrow).trans (by norm_num)
lemma even_core {H : Finset ℤ} {z c x y : ℤ} (hH : ∀ h ∈ H, h % 2 = c % 2) (hz : z % 2 ≠ c % 2)
    (hHc : H.card = 4) (hx : x % 2 = 0) (hy : y % 2 = 1) (hn : ¬ Form H (-2) x)
    (h : Form (insert z H) (-2) x ∨ Form (insert z H) 4 y) : Form H 3 (y - z) := by
  have hzH : z ∉ H := fun hm => hz (hH z hm)
  rcases h with h | h
  · rcases (form_insert hzH).mp h with h1 | h1 | h1
    · exact absurd h1 hn
    · have := form_parity hH h1; omega
    · have := form_parity hH h1; omega
  · rcases (form_insert hzH).mp h with h1 | h1 | h1
    · have h4 : ((H.card : ℤ)) = 4 := by rw [hHc]; norm_num
      have := form_top (G := H) (by rw [h4]; exact h1)
      have := sum_four_even hH hHc
      omega
    · rwa [show (4 : ℤ) - 1 = 3 by norm_num] at h1
    · have := form_card_le h1; rw [hHc] at this; norm_num at this
lemma odd_core {H : Finset ℤ} {z c x y : ℤ} (hH : ∀ h ∈ H, h % 2 = c % 2) (hz : z % 2 ≠ c % 2)
    (hHc : H.card = 4) (hx : x % 2 = 1) (hy : y % 2 = 0)
    (h : Form (insert z H) (-2) x ∨ Form (insert z H) 4 y) :
    (Form H (-1) (x + z) ∨ Form H (-3) (x - z)) ∨ y = H.sum id := by
  have hzH : z ∉ H := fun hm => hz (hH z hm)
  rcases h with h | h
  · rcases (form_insert hzH).mp h with h1 | h1 | h1
    · have := form_parity hH h1; omega
    · left; right; rwa [show (-2 : ℤ) - 1 = -3 by norm_num] at h1
    · left; left; rwa [show (-2 : ℤ) + 1 = -1 by norm_num] at h1
  · rcases (form_insert hzH).mp h with h1 | h1 | h1
    · right
      have h4 : ((H.card : ℤ)) = 4 := by rw [hHc]; norm_num
      exact form_top (G := H) (by rw [h4]; exact h1)
    · have := form_parity hH h1; omega
    · have := form_card_le h1; rw [hHc] at this; norm_num at this
lemma evenB {A B : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (oB : ∀ x ∈ B, x % 2 = 1)
    (hA6 : 6 ≤ A.card) {x y σ : ℤ} (hx : x % 2 = 0) (hy : y % 2 = 1)
    (h : ∀ H ⊆ B, H.card = 4 → Aff H → ∀ a ∈ A,
      Form (insert a H) (-2) x ∨ Form (insert a H) 4 y ∨ (insert a H).sum id = σ) :
    ∀ H ⊆ B, H.card = 4 → Aff H → Form H (-2) x := by
  classical
  intro H hH hHc hHa
  by_contra hn
  have hpar : ∀ h ∈ H, h % 2 = 1 % 2 := fun h hh => by have := oB h (hH hh); omega
  have key : ∀ a ∈ A, Form H 3 (y - a) ∨ a = σ - H.sum id := by
    intro a ha
    have haH : a ∉ H := fun hm => by have := eA a ha; have := oB a (hH hm); omega
    have hz : a % 2 ≠ 1 % 2 := by have := eA a ha; omega
    rcases h H hH hHc hHa a ha with h1 | h1 | h1
    · exact Or.inl (even_core hpar hz hHc hx hy hn (Or.inl h1))
    · exact Or.inl (even_core hpar hz hHc hx hy hn (Or.inr h1))
    · right; rw [sum_insert haH, id_eq] at h1; linarith
  have h1 : (A.filter (fun a => Form H 3 (y - a))).card ≤ 4 :=
    card_le_four_of_form3_inj hHc (f := fun a => y - a) (fun a b hab => by simpa using hab)
      (fun u hu => (mem_filter.mp hu).2)
  have h2 : A.filter (fun a => ¬ Form H 3 (y - a)) ⊆ {σ - H.sum id} := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
    exact mem_singleton.mpr ((key a ha1).resolve_left ha2)
  have h3 := card_le_card h2
  rw [card_singleton] at h3
  have := card_filter_add_card_filter_not (s := A) (fun a => Form H 3 (y - a))
  omega
lemma evenA {A B : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (oB : ∀ x ∈ B, x % 2 = 1)
    (hB5 : 5 ≤ B.card) {x y : ℤ} (hx : x % 2 = 0) (hy : y % 2 = 1)
    (h : ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      Form (insert b H) (-2) x ∨ Form (insert b H) 4 y) :
    ∀ H ⊆ A, H.card = 4 → Aff H → Form H (-2) x := by
  intro H hH hHc hHa
  by_contra hn
  have hpar : ∀ h ∈ H, h % 2 = 0 % 2 := fun h hh => by have := eA h (hH hh); omega
  have := card_le_four_of_form3_inj hHc (C := B) (f := fun b => y - b)
    (fun a b hab => by simpa using hab)
    (fun b hb => even_core hpar (by have := oB b hb; omega) hHc hx hy hn (h H hH hHc hHa b hb))
  omega
lemma oddCapFact {H Z : Finset ℤ} {c x y : ℤ} (hH : ∀ h ∈ H, h % 2 = c % 2)
    (hZ : ∀ z ∈ Z, z % 2 ≠ c % 2) (hHc : H.card = 4) (hx : x % 2 = 1) (hy : y % 2 = 0)
    (h : ∀ z ∈ Z, Form (insert z H) (-2) x ∨ Form (insert z H) 4 y) :
    (∀ z ∈ Z, Form H (-1) (x + z) ∨ Form H (-3) (x - z)) ∨ y = H.sum id := by
  by_cases hyH : y = H.sum id
  · exact Or.inr hyH
  · left
    intro z hz
    rcases odd_core hH (hZ z hz) hHc hx hy (h z hz) with h1 | h1
    · exact h1
    · exact absurd h1 hyH
lemma oddCountT {H Z T D : Finset ℤ} {κ : ℤ} (hHc : H.card = 4) (hZ7 : 7 ≤ Z.card)
    (h : ∀ t ∈ T, ∀ d ∈ D, (∀ z ∈ Z, Form H (-1) (t + d + z) ∨ Form H (-3) (t + d - z)) ∨
      κ - t + d = H.sum id) :
    T.card + D.card ≤ 18 ∨ T.card = 0 ∨ D.card = 0 := by
  classical
  set P := ((T ×ˢ D).image (fun q => q.1 + q.2)).filter
    (fun x => ∀ z ∈ Z, Form H (-1) (x + z) ∨ Form H (-3) (x - z)) with hP
  have hPc : P.card ≤ 15 := capTriv hHc hZ7 (fun x hx => (mem_filter.mp hx).2)
  have := trans_exc (T := T) (D := D) (P := P) (S := {0}) (δ := κ - H.sum id)
    (fun t ht d hd => by
      rcases h t ht d hd with h1 | h1
      · left
        exact mem_filter.mpr ⟨mem_image.mpr ⟨(t, d), mem_product.mpr ⟨ht, hd⟩, rfl⟩, h1⟩
      · right; rw [mem_singleton]; linarith)
  rw [card_singleton] at this
  omega
lemma trans_plain {T D P : Finset ℤ} (h : ∀ t ∈ T, ∀ d ∈ D, t + d ∈ P) :
    T.card + D.card ≤ P.card + 1 ∨ T.card = 0 ∨ D.card = 0 := by
  have := trans_exc (T := T) (D := D) (P := P) (S := ∅) (δ := 0)
    (fun t ht d hd => Or.inl (h t ht d hd))
  rw [card_empty] at this
  omega
lemma oddCountY {Y Z T D : Finset ℤ} {c κ : ℤ} (hY : ∀ y ∈ Y, y % 2 = c % 2)
    (hZ : ∀ z ∈ Z, z % 2 ≠ c % 2) (fY : Free 5 Y) (hY6 : 6 ≤ Y.card) (hZ5 : 5 ≤ Z.card)
    (hYZ : Y.card = 6 → 6 ≤ Z.card)
    (h : ∀ t ∈ T, ∀ d ∈ D, ∀ H ⊆ Y, H.card = 4 → Aff H →
      (∀ z ∈ Z, Form H (-1) (t + d + z) ∨ Form H (-3) (t + d - z)) ∨ κ - t + d = H.sum id) :
    T.card + D.card ≤ 15 ∨ T.card = 0 ∨ D.card = 0 := by
  classical
  set P := ((T ×ˢ D).image (fun q => q.1 + q.2)).filter
    (fun x => ∃ σ : ℤ, ∀ H ⊆ Y, H.card = 4 → Aff H → H.sum id ≠ σ →
      ∀ z ∈ Z, Form H (-1) (x + z) ∨ Form H (-3) (x - z)) with hP
  have hPc : P.card ≤ 14 := capStar hY hZ fY hY6 hZ5 hYZ (fun x hx => (mem_filter.mp hx).2)
  have := trans_plain (T := T) (D := D) (P := P) (fun t ht d hd => by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(t, d), mem_product.mpr ⟨ht, hd⟩, rfl⟩, ?_⟩
    refine ⟨κ - t + d, fun H hH hHc hHa hne z hz => ?_⟩
    rcases h t ht d hd H hH hHc hHa with h1 | h1
    · exact h1 z hz
    · exact absurd h1.symm hne)
  omega
lemma beta_core {T D I0 I1 : Finset ℤ} {e0 : ℤ} {k0 k1 o0 o1 : ℕ} (hI0 : I0.card ≤ k0)
    (hI1 : I1.card ≤ k1)
    (he0 : ∀ t ∈ T, (t - e0) % 2 = 0 → ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ I0)
    (he1 : ∀ t ∈ T, (t - e0) % 2 = 1 → ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ I1)
    (ho0 : ∀ p : ℤ, (∀ d ∈ D, d % 2 = p % 2) → ∀ T' ⊆ T,
      (∀ t ∈ T', (t + p) % 2 = 1 ∧ (t - e0) % 2 = 0) → T'.card + D.card ≤ o0 ∨ T'.card = 0)
    (ho1 : ∀ p : ℤ, (∀ d ∈ D, d % 2 = p % 2) → ∀ T' ⊆ T,
      (∀ t ∈ T', (t + p) % 2 = 1 ∧ (t - e0) % 2 = 1) → T'.card + D.card ≤ o1 ∨ T'.card = 0)
    (hD : 0 < D.card) (hD8 : D.card ≤ 8) :
    T.card + D.card ≤ k0 + k1 + 2 ∨ T.card + D.card ≤ k0 + 8 ∨ T.card + D.card ≤ k1 + 8 ∨
      T.card + 2 * D.card ≤ o0 + k1 + 1 ∨ T.card + 2 * D.card ≤ o1 + k0 + 1 ∨
      T.card + D.card ≤ o0 ∨ T.card + D.card ≤ o1 := by
  set T0 := T.filter (fun t => t % 2 = 0) with hT0
  set T1 := T.filter (fun t => ¬ t % 2 = 0) with hT1
  set D0 := D.filter (fun d => d % 2 = 0) with hD0
  set D1 := D.filter (fun d => ¬ d % 2 = 0) with hD1
  have sT : T0.card + T1.card = T.card := card_filter_add_card_filter_not _
  have sD : D0.card + D1.card = D.card := card_filter_add_card_filter_not _
  have mT0 : ∀ t ∈ T0, t ∈ T ∧ t % 2 = 0 := fun t ht => mem_filter.mp ht
  have mT1 : ∀ t ∈ T1, t ∈ T ∧ t % 2 = 1 := fun t ht => by
    obtain ⟨h1, h2⟩ := mem_filter.mp ht; exact ⟨h1, by omega⟩
  have mD0 : ∀ d ∈ D0, d ∈ D ∧ d % 2 = 0 := fun d hd => mem_filter.mp hd
  have mD1 : ∀ d ∈ D1, d ∈ D ∧ d % 2 = 1 := fun d hd => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hd; exact ⟨h1, by omega⟩
  have all0 : D1.card = 0 → ∀ d ∈ D, d % 2 = 0 % 2 := fun h0 d hd => by
    by_contra hne
    have hm : d ∈ D1 := mem_filter.mpr ⟨hd, by omega⟩
    rw [card_eq_zero] at h0
    rw [h0] at hm
    simp at hm
  have all1 : D0.card = 0 → ∀ d ∈ D, d % 2 = 1 % 2 := fun h0 d hd => by
    by_contra hne
    have hm : d ∈ D0 := mem_filter.mpr ⟨hd, by omega⟩
    rw [card_eq_zero] at h0
    rw [h0] at hm
    simp at hm
  rcases Int.emod_two_eq_zero_or_one e0 with he | he
  ·
    have g00 : T0.card + D0.card ≤ I0.card + 1 ∨ T0.card = 0 ∨ D0.card = 0 :=
      trans_plain (fun t ht d hd => he0 t (mT0 t ht).1 (by have := (mT0 t ht).2; omega) d
        (mD0 d hd).1 (by have := (mT0 t ht).2; have := (mD0 d hd).2; omega))
    have g11 : T1.card + D1.card ≤ I1.card + 1 ∨ T1.card = 0 ∨ D1.card = 0 :=
      trans_plain (fun t ht d hd => he1 t (mT1 t ht).1 (by have := (mT1 t ht).2; omega) d
        (mD1 d hd).1 (by have := (mT1 t ht).2; have := (mD1 d hd).2; omega))
    have q1 : D1.card = 0 → T1.card + D.card ≤ o1 ∨ T1.card = 0 := fun h0 =>
      ho1 0 (all0 h0) T1 (filter_subset _ _) (fun t ht => by
        have := (mT1 t ht).2; omega)
    have q0 : D0.card = 0 → T0.card + D.card ≤ o0 ∨ T0.card = 0 := fun h0 =>
      ho0 1 (all1 h0) T0 (filter_subset _ _) (fun t ht => by
        have := (mT0 t ht).2; omega)
    omega
  ·
    have g00 : T0.card + D0.card ≤ I1.card + 1 ∨ T0.card = 0 ∨ D0.card = 0 :=
      trans_plain (fun t ht d hd => he1 t (mT0 t ht).1 (by have := (mT0 t ht).2; omega) d
        (mD0 d hd).1 (by have := (mT0 t ht).2; have := (mD0 d hd).2; omega))
    have g11 : T1.card + D1.card ≤ I0.card + 1 ∨ T1.card = 0 ∨ D1.card = 0 :=
      trans_plain (fun t ht d hd => he0 t (mT1 t ht).1 (by have := (mT1 t ht).2; omega) d
        (mD1 d hd).1 (by have := (mT1 t ht).2; have := (mD1 d hd).2; omega))
    have q1 : D1.card = 0 → T1.card + D.card ≤ o0 ∨ T1.card = 0 := fun h0 =>
      ho0 0 (all0 h0) T1 (filter_subset _ _) (fun t ht => by
        have := (mT1 t ht).2; omega)
    have q0 : D0.card = 0 → T0.card + D.card ≤ o1 ∨ T0.card = 0 := fun h0 =>
      ho1 1 (all1 h0) T0 (filter_subset _ _) (fun t ht => by
        have := (mT0 t ht).2; omega)
    omega
theorem betaCountB1 {A B T D : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (oB : ∀ x ∈ B, x % 2 = 1)
    (fAB : Free 6 (A ∪ B)) (fA : Free 5 A) (fB : Free 5 B) (hle : B.card ≤ A.card)
    (h12 : 12 ≤ A.card + B.card) (hD5 : 5 ≤ D.card) (hD8 : D.card ≤ 8)
    (hD12 : A.card + B.card = 12 → D.card = 6 ∨ D.card = 8) {κ e0 : ℤ} (hκ : κ % 2 = 1)
    (hT : ∀ t ∈ T, ∀ d ∈ D, ∀ G ⊆ A ∪ B, G.card = 5 → Aff G →
      Form G (-2) (t + d) ∨ Form G 4 (κ - t + d) ∨ G.sum id = t - e0) :
    T.card + D.card + A.card + B.card ≤ 32 := by
  classical
  have cA := card_le_seven_of_free5 fA
  have hAB : Disjoint A B := disjoint_left.mpr fun x hx hx' => by
    have := eA x hx; have := oB x hx'; omega
  have c13 : A.card + B.card ≤ 13 := by
    have := card_le_13_of_free6 fAB; rwa [card_union_of_disjoint hAB] at this
  have hparA : ∀ H ⊆ A, ∀ h ∈ H, h % 2 = 0 % 2 := fun H hH h hh => by
    have := eA h (hH hh); omega
  have hparB : ∀ H ⊆ B, ∀ h ∈ H, h % 2 = 1 % 2 := fun H hH h hh => by
    have := oB h (hH hh); omega
  have treeA : ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      insert b H ⊆ A ∪ B ∧ (insert b H).card = 5 ∧ Aff (insert b H) ∧ b ∉ H := by
    intro H hH hHc hHa b hb
    obtain ⟨hbH, hGa⟩ := aff_insert_parity (a := b) (hparA H hH) (by have := oB b hb; omega) hHa
    exact ⟨insert_subset (mem_union_right _ hb) (hH.trans subset_union_left),
      by rw [card_insert_of_notMem hbH, hHc], hGa, hbH⟩
  have treeB : ∀ H ⊆ B, H.card = 4 → Aff H → ∀ a ∈ A,
      insert a H ⊆ A ∪ B ∧ (insert a H).card = 5 ∧ Aff (insert a H) ∧ a ∉ H := by
    intro H hH hHc hHa a ha
    obtain ⟨haH, hGa⟩ := aff_insert_parity (a := a) (hparB H hH) (by have := eA a ha; omega) hHa
    exact ⟨insert_subset (mem_union_left _ ha) (hH.trans subset_union_right),
      by rw [card_insert_of_notMem haH, hHc], hGa, haH⟩
  set I0 := ((T ×ˢ D).image (fun q => q.1 + q.2)).filter
    (fun z => ∀ H ⊆ A, H.card = 4 → Aff H → Form H (-2) z) with hI0def
  have he0 : ∀ t ∈ T, (t - e0) % 2 = 0 → ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ I0 := by
    intro t ht hq d hd hx
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(t, d), mem_product.mpr ⟨ht, hd⟩, rfl⟩, ?_⟩
    refine evenA eA oB (by omega) hx (y := κ - t + d) (by omega) (fun H hH hHc hHa b hb => ?_)
    obtain ⟨hs, hc, haf, hbH⟩ := treeA H hH hHc hHa b hb
    rcases hT t ht d hd _ hs hc haf with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso
      rw [sum_insert hbH, id_eq] at h1
      have h1' : b + H.sum id = t - e0 := h1
      have := sum_four_even (hparA H hH) hHc
      have := oB b hb
      omega
  have hI0c := (childI fA (by omega) (Z := I0) (fun z hz => (mem_filter.mp hz).2)).2 (by omega)
  set I1 := ((T ×ˢ D).image (fun q => q.1 + q.2)).filter
    (fun z => ∀ H ⊆ B, H.card = 4 → Aff H → Form H (-2) z) with hI1def
  have he1 : ∀ t ∈ T, (t - e0) % 2 = 1 → ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ I1 := by
    intro t ht _ d hd hx
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(t, d), mem_product.mpr ⟨ht, hd⟩, rfl⟩, ?_⟩
    refine evenB eA oB (by omega) hx (y := κ - t + d) (by omega) (σ := t - e0)
      (fun H hH hHc hHa a ha => ?_)
    obtain ⟨hs, hc, haf, -⟩ := treeB H hH hHc hHa a ha
    exact hT t ht d hd _ hs hc haf
  have hI1c := childI fB (by omega) (Z := I1) (fun z hz => (mem_filter.mp hz).2)
  have hxy : ∀ p : ℤ, (∀ d ∈ D, d % 2 = p % 2) → ∀ t ∈ T, (t + p) % 2 = 1 → ∀ d ∈ D,
      (t + d) % 2 = 1 ∧ (κ - t + d) % 2 = 0 := fun p hp t _ htp d hd => by
    have := hp d hd; omega
  have ho0 : ∀ p : ℤ, (∀ d ∈ D, d % 2 = p % 2) → ∀ T' ⊆ T,
      (∀ t ∈ T', (t + p) % 2 = 1 ∧ (t - e0) % 2 = 0) → T'.card + D.card ≤ 15 ∨ T'.card = 0 := by
    intro p hp T' hT' hT'p
    have factA : ∀ t ∈ T', ∀ d ∈ D, ∀ H ⊆ A, H.card = 4 → Aff H →
        (∀ z ∈ B, Form H (-1) (t + d + z) ∨ Form H (-3) (t + d - z)) ∨
          κ - t + d = H.sum id := by
      intro t ht d hd H hH hHc hHa
      obtain ⟨x1, x2⟩ := hxy p hp t (hT' ht) (hT'p t ht).1 d hd
      refine oddCapFact (hparA H hH) (fun z hz => by have := oB z hz; omega) hHc x1 x2
        (fun b hb => ?_)
      obtain ⟨hs, hc, haf, hbH⟩ := treeA H hH hHc hHa b hb
      rcases hT t (hT' ht) d hd _ hs hc haf with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · exfalso
        rw [sum_insert hbH, id_eq] at h1
        have h1' : b + H.sum id = t - e0 := h1
        have := sum_four_even (hparA H hH) hHc
        have := oB b hb
        have := (hT'p t ht).2
        omega
    rcases oddCountY (c := 0) (fun y hy => by have := eA y hy; omega)
        (fun z hz => by have := oB z hz; omega) fA (by omega) (by omega) (fun _ => by omega)
        factA with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · omega
  have factB : ∀ p : ℤ, (∀ d ∈ D, d % 2 = p % 2) → ∀ T' ⊆ T,
      (∀ t ∈ T', (t + p) % 2 = 1 ∧ (t - e0) % 2 = 1) → ∀ t ∈ T', ∀ d ∈ D, ∀ H ⊆ B,
        H.card = 4 → Aff H → (∀ z ∈ A, Form H (-1) (t + d + z) ∨ Form H (-3) (t + d - z)) ∨
          κ - t + d = H.sum id := by
    intro p hp T' hT' hT'p t ht d hd H hH hHc hHa
    obtain ⟨x1, x2⟩ := hxy p hp t (hT' ht) (hT'p t ht).1 d hd
    refine oddCapFact (hparB H hH) (fun z hz => by have := eA z hz; omega) hHc x1 x2
      (fun a ha => ?_)
    obtain ⟨hs, hc, haf, haH⟩ := treeB H hH hHc hHa a ha
    rcases hT t (hT' ht) d hd _ hs hc haf with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso
      rw [sum_insert haH, id_eq] at h1
      have h1' : a + H.sum id = t - e0 := h1
      have := sum_four_even (hparB H hH) hHc
      have := eA a ha
      have := (hT'p t ht).2
      omega
  have hD0 : 0 < D.card := by omega
  rcases (show 6 ≤ B.card ∨ B.card = 5 by omega) with hB6 | hB5
  ·
    have ho1 : ∀ p : ℤ, (∀ d ∈ D, d % 2 = p % 2) → ∀ T' ⊆ T,
        (∀ t ∈ T', (t + p) % 2 = 1 ∧ (t - e0) % 2 = 1) →
          T'.card + D.card ≤ 15 ∨ T'.card = 0 := by
      intro p hp T' hT' hT'p
      rcases oddCountY (c := 1) (fun y hy => by have := oB y hy; omega)
          (fun z hz => by have := eA z hz; omega) fB hB6 (by omega) (fun _ => by omega)
          (factB p hp T' hT' hT'p) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · omega
    have := beta_core hI0c (hI1c.2 hB6) he0 he1 ho0 ho1 hD0 hD8
    rcases (show A.card + B.card = 12 ∨ A.card + B.card = 13 by omega) with hX | hX
    · have := hD12 hX; omega
    · omega
  ·
    obtain ⟨H, hH, hHc, hHa⟩ := exists_aff_four (by omega : 5 ≤ B.card)
    have ho1 : ∀ p : ℤ, (∀ d ∈ D, d % 2 = p % 2) → ∀ T' ⊆ T,
        (∀ t ∈ T', (t + p) % 2 = 1 ∧ (t - e0) % 2 = 1) →
          T'.card + D.card ≤ 18 ∨ T'.card = 0 := by
      intro p hp T' hT' hT'p
      rcases oddCountT hHc (by omega)
          (fun t ht d hd => factB p hp T' hT' hT'p t ht d hd H hH hHc hHa) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · omega
    have := beta_core hI0c hI1c.1 he0 he1 ho0 ho1 hD0 hD8
    have := hD12 (by omega)
    omega
theorem betaCount53 {A B T D : Finset ℤ} (eA : ∀ x ∈ A, x % 2 = 0) (oB : ∀ x ∈ B, x % 2 = 1)
    (fA : Free 5 A) (hle : B.card ≤ A.card)
    (h12 : 12 ≤ A.card + B.card) (hD7 : 7 ≤ D.card) (hD8 : D.card ≤ 8) {κ : ℤ} (hκ : κ % 2 = 1)
    (hT : ∀ t ∈ T, ∀ d ∈ D, ∀ G ⊆ A ∪ B, G.card = 5 → Aff G →
      Form G (-2) (t + d) ∨ Form G 4 (κ - t + d)) :
    T.card + D.card ≤ 17 := by
  classical
  have cA := card_le_seven_of_free5 fA
  have hparA : ∀ H ⊆ A, ∀ h ∈ H, h % 2 = 0 % 2 := fun H hH h hh => by
    have := eA h (hH hh); omega
  have treeA : ∀ H ⊆ A, H.card = 4 → Aff H → ∀ b ∈ B,
      insert b H ⊆ A ∪ B ∧ (insert b H).card = 5 ∧ Aff (insert b H) ∧ b ∉ H := by
    intro H hH hHc hHa b hb
    obtain ⟨hbH, hGa⟩ := aff_insert_parity (a := b) (hparA H hH) (by have := oB b hb; omega) hHa
    exact ⟨insert_subset (mem_union_right _ hb) (hH.trans subset_union_left),
      by rw [card_insert_of_notMem hbH, hHc], hGa, hbH⟩
  set Ie := ((T ×ˢ D).image (fun q => q.1 + q.2)).filter
    (fun z => ∀ H ⊆ A, H.card = 4 → Aff H → Form H (-2) z) with hIedef
  have he : ∀ t ∈ T, ∀ d ∈ D, (t + d) % 2 = 0 → t + d ∈ Ie := by
    intro t ht d hd hx
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(t, d), mem_product.mpr ⟨ht, hd⟩, rfl⟩, ?_⟩
    refine evenA eA oB (by omega) hx (y := κ - t + d) (by omega) (fun H hH hHc hHa b hb => ?_)
    obtain ⟨hs, hc, haf, -⟩ := treeA H hH hHc hHa b hb
    exact hT t ht d hd _ hs hc haf
  have hIc := (childI fA (by omega) (Z := Ie) (fun z hz => (mem_filter.mp hz).2)).2 (by omega)
  have ho : ∀ p : ℤ, (∀ d ∈ D, d % 2 = p % 2) → ∀ T' ⊆ T, (∀ t ∈ T', (t + p) % 2 = 1) →
      T'.card + D.card ≤ 15 ∨ T'.card = 0 := by
    intro p hp T' hT' hT'p
    have factAll : ∀ t ∈ T', ∀ d ∈ D, ∀ H ⊆ A, H.card = 4 → Aff H →
        (∀ z ∈ B, Form H (-1) (t + d + z) ∨ Form H (-3) (t + d - z)) ∨ κ - t + d = H.sum id := by
      intro t ht d hd H hH hHc hHa
      have hx : (t + d) % 2 = 1 := by have := hT'p t ht; have := hp d hd; omega
      refine oddCapFact (hparA H hH) (fun z hz => by have := oB z hz; omega) hHc hx
        (by omega) (fun b hb => ?_)
      obtain ⟨hs, hc, haf, -⟩ := treeA H hH hHc hHa b hb
      exact hT t (hT' ht) d hd _ hs hc haf
    rcases oddCountY (c := 0) (fun y hy => by have := eA y hy; omega)
        (fun z hz => by have := oB z hz; omega) fA (by omega) (by omega) (fun _ => by omega)
        factAll with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · omega
  have := beta_core (e0 := 0) hIc hIc (fun t ht _ d hd hx => he t ht d hd hx)
    (fun t ht _ d hd hx => he t ht d hd hx)
    (fun p hp T' hT' h => ho p hp T' hT' fun t ht => (h t ht).1)
    (fun p hp T' hT' h => ho p hp T' hT' fun t ht => (h t ht).1) (by omega) hD8
  omega
lemma kappa_odd {X U A B : Finset ℤ} {r s u0 : ℤ} (hs : 0 < s)
    (hXAB : X = (A ∪ B).image (aff r s)) (eA : ∀ z ∈ A, z % 2 = 0) (oB : ∀ z ∈ B, z % 2 = 1)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hu0 : u0 ∈ U)
    (hcls : ∀ s : ℤ, 0 < s → ∀ x ∈ X, ∀ y ∈ X, s ∣ y - x → ((y - x) / s) % 2 = 1 →
      ∀ u ∈ U, ¬ s ∣ u - x) :
    ∃ κ : ℤ, κ % 2 = 1 ∧ (s ∣ 2 * u0 - 2 * r → s * κ = 2 * u0 - 2 * r) := by
  obtain ⟨a0, ha0⟩ := hAne
  obtain ⟨b0, hb0⟩ := hBne
  have hx0 : aff r s a0 ∈ X := by rw [hXAB]; exact mem_image_of_mem _ (mem_union_left _ ha0)
  have hy0 : aff r s b0 ∈ X := by rw [hXAB]; exact mem_image_of_mem _ (mem_union_right _ hb0)
  have hq : aff r s b0 - aff r s a0 = s * (b0 - a0) := by simp only [aff]; ring
  have hnd : ¬ s ∣ u0 - aff r s a0 := by
    refine hcls s hs _ hx0 _ hy0 ⟨b0 - a0, hq⟩ ?_ u0 hu0
    rw [hq, Int.mul_ediv_cancel_left _ hs.ne']
    have := eA a0 ha0; have := oB b0 hb0; omega
  by_cases hk : s ∣ 2 * u0 - 2 * r
  · obtain ⟨m, hm⟩ := hk
    refine ⟨m, ?_, fun _ => hm.symm⟩
    by_contra hev
    apply hnd
    refine ⟨m / 2 - a0, ?_⟩
    have hm2 : m = 2 * (m / 2) := by omega
    rw [hm2] at hm
    have h2 : 2 * (u0 - aff r s a0) = 2 * (s * (m / 2 - a0)) := by
      simp only [aff]; linear_combination hm
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
  · exact ⟨1, by norm_num, fun h => absurd h hk⟩
theorem CL_betaU {X P U : Finset ℤ} (hX : Free 6 X) (h12 : 12 ≤ X.card) (hU5 : 5 ≤ U.card)
    (hU8 : U.card ≤ 8) (hU12 : X.card = 12 → U.card = 6 ∨ U.card = 8)
    (hcls : ∀ s : ℤ, 0 < s → ∀ x ∈ X, ∀ y ∈ X, s ∣ y - x → ((y - x) / s) % 2 = 1 →
      ∀ u ∈ U, ¬ s ∣ u - x)
    (hP : ∀ p ∈ P, ∀ u ∈ U, ∀ G ⊆ X, G.card = 5 → Aff G →
      Form G 5 p ∨ Form G 4 (u - p) ∨ Form G (-2) (p + u)) :
    P.card + U.card + X.card ≤ 32 := by
  have c13 := card_le_13_of_free6 hX
  rcases P.eq_empty_or_nonempty with hPe | ⟨p0, hp0⟩
  · rw [hPe, card_empty]; omega
  obtain ⟨A, B, r, s, hs, eA, oB, hAne, hBne, hle, hcard, hXAB, hfree⟩ :=
    normal_form (by omega : 2 ≤ X.card)
  obtain ⟨fA, fB⟩ := hfree 5 hX
  have hs0 : s ≠ 0 := hs.ne'
  have opt3 : ∀ G ⊆ X, G.card = 5 → Aff G → ∀ v, Form G (-2) v → s ∣ v + 2 * r := by
    intro G hG hGc hGa v hv
    obtain ⟨G', -, rfl⟩ := subset_image_aff (hXAB ▸ hG)
    obtain ⟨z, hz, -⟩ := (form_image_aff hs0).mp hv
    exact ⟨z, by rw [hz]; ring⟩
  have hD3 : ∀ p ∈ P, ∀ u ∈ U, s ∣ p + u + 2 * r := by
    intro p hp u hu
    by_contra hn
    refine noT4x hX h12 (v := u - p) (σ := p) (fun G hG hGc hGa => ?_)
    rcases hP p hp u hu G hG hGc hGa with h | h | h
    · right
      have h5 : ((G.card : ℤ)) = 5 := by rw [hGc]; norm_num
      exact (form_top (G := G) (by rw [h5]; exact h)).symm
    · exact Or.inl h
    · exact absurd (opt3 G hG hGc hGa _ h) hn
  obtain ⟨u0, hu0⟩ : U.Nonempty := card_pos.mp (by omega)
  have hsh : ∀ u ∈ U, s ∣ u - u0 := by
    intro u hu
    have := dvd_sub (hD3 p0 hp0 u hu) (hD3 p0 hp0 u0 hu0)
    rwa [show p0 + u + 2 * r - (p0 + u0 + 2 * r) = u - u0 by ring] at this
  have hdiv : ∀ x : ℤ, s ∣ x → s * (x / s) = x := fun x hx => Int.mul_ediv_cancel' hx
  set T := P.image (fun p => (p + u0 + 2 * r) / s) with hTdef
  set D := U.image (fun u => (u - u0) / s) with hDdef
  have hTc : T.card = P.card := by
    refine card_image_of_injOn (fun p hp p' hp' he => ?_)
    have h1 := hdiv _ (hD3 p hp u0 hu0)
    have h2 := hdiv _ (hD3 p' hp' u0 hu0)
    rw [he] at h1
    linarith
  have hDc : D.card = U.card := by
    refine card_image_of_injOn (fun u hu u' hu' he => ?_)
    have h1 := hdiv _ (hsh u hu)
    have h2 := hdiv _ (hsh u' hu')
    rw [he] at h1
    linarith
  obtain ⟨κ, hκ, hκk⟩ := kappa_odd hs hXAB eA oB hAne hBne hu0 hcls
  have hT : ∀ t ∈ T, ∀ d ∈ D, ∀ G ⊆ A ∪ B, G.card = 5 → Aff G →
      Form G (-2) (t + d) ∨ Form G 4 (κ - t + d) ∨ G.sum id = t - (u0 + 7 * r) / s := by
    intro t ht d hd G' hG' hG'c hG'a
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
    have hGX : G'.image (aff r s) ⊆ X := by rw [hXAB]; exact image_subset_image hG'
    have hGc : (G'.image (aff r s)).card = 5 := by rw [card_image_aff hs0, hG'c]
    have hGa : Aff (G'.image (aff r s)) := (aff_image_aff_iff hs0).mpr hG'a
    have ht' := hdiv _ (hD3 p hp u0 hu0)
    have hd' := hdiv _ (hsh u hu)
    rcases hP p hp u hu _ hGX hGc hGa with h | h | h
    ·
      have h5 : (((G'.image (aff r s)).card : ℤ)) = 5 := by rw [hGc]; norm_num
      have hp5 := form_top (G := G'.image (aff r s)) (by rw [h5]; exact h)
      rw [sum_image_aff hs0, hG'c] at hp5
      push_cast at hp5
      have he : s ∣ u0 + 7 * r :=
        ⟨(p + u0 + 2 * r) / s - G'.sum id, by rw [mul_sub, ht']; linarith⟩
      have he' := hdiv _ he
      right; right
      apply mul_left_cancel₀ hs0
      rw [mul_sub, ht', he']
      linarith
    ·
      obtain ⟨y, hy, hf⟩ := (form_image_aff hs0).mp h
      have hk : s ∣ 2 * u0 - 2 * r :=
        ⟨y + (p + u0 + 2 * r) / s - (u - u0) / s, by rw [mul_sub, mul_add, ht', hd']; linarith⟩
      have hk' := hκk hk
      right; left
      have : y = κ - (p + u0 + 2 * r) / s + (u - u0) / s :=
        mul_left_cancel₀ hs0 (by rw [mul_add, mul_sub, hk', ht', hd']; linarith)
      rwa [this] at hf
    ·
      obtain ⟨z, hz, hf⟩ := (form_image_aff hs0).mp h
      left
      have : z = (p + u0 + 2 * r) / s + (u - u0) / s :=
        mul_left_cancel₀ hs0 (by rw [mul_add, ht', hd']; linarith)
      rwa [this] at hf
  have fAB : Free 6 (A ∪ B) := (free_image_iff hs0).mp (hXAB ▸ hX)
  have := betaCountB1 eA oB fAB fA fB hle (by omega) (by omega) (by omega)
    (fun h => by rw [hDc]; exact hU12 (by omega)) hκ hT
  omega
theorem CL_beta53 {X P U : Finset ℤ} (hX : Free 6 X) (h12 : 12 ≤ X.card) (hU7 : 7 ≤ U.card)
    (hU8 : U.card ≤ 8)
    (hcls : ∀ s : ℤ, 0 < s → ∀ x ∈ X, ∀ y ∈ X, s ∣ y - x → ((y - x) / s) % 2 = 1 →
      ∀ u ∈ U, ¬ s ∣ u - x)
    (hP : ∀ p ∈ P, ∀ u ∈ U, ∀ G ⊆ X, G.card = 5 → Aff G →
      Form G 4 (u - p) ∨ Form G (-2) (p + u)) : P.card + U.card ≤ 17 := by
  rcases P.eq_empty_or_nonempty with hPe | ⟨p0, hp0⟩
  · rw [hPe, card_empty]; omega
  obtain ⟨A, B, r, s, hs, eA, oB, hAne, hBne, hle, hcard, hXAB, hfree⟩ :=
    normal_form (by omega : 2 ≤ X.card)
  obtain ⟨fA, -⟩ := hfree 5 hX
  have hs0 : s ≠ 0 := hs.ne'
  have opt3 : ∀ G ⊆ X, G.card = 5 → Aff G → ∀ v, Form G (-2) v → s ∣ v + 2 * r := by
    intro G hG hGc hGa v hv
    obtain ⟨G', -, rfl⟩ := subset_image_aff (hXAB ▸ hG)
    obtain ⟨z, hz, -⟩ := (form_image_aff hs0).mp hv
    exact ⟨z, by rw [hz]; ring⟩
  have hD3 : ∀ p ∈ P, ∀ u ∈ U, s ∣ p + u + 2 * r := by
    intro p hp u hu
    by_contra hn
    refine noT4x hX h12 (v := u - p) (σ := 0) (fun G hG hGc hGa => ?_)
    rcases hP p hp u hu G hG hGc hGa with h | h
    · exact Or.inl h
    · exact absurd (opt3 G hG hGc hGa _ h) hn
  obtain ⟨u0, hu0⟩ : U.Nonempty := card_pos.mp (by omega)
  have hsh : ∀ u ∈ U, s ∣ u - u0 := by
    intro u hu
    have := dvd_sub (hD3 p0 hp0 u hu) (hD3 p0 hp0 u0 hu0)
    rwa [show p0 + u + 2 * r - (p0 + u0 + 2 * r) = u - u0 by ring] at this
  have hdiv : ∀ x : ℤ, s ∣ x → s * (x / s) = x := fun x hx => Int.mul_ediv_cancel' hx
  set T := P.image (fun p => (p + u0 + 2 * r) / s) with hTdef
  set D := U.image (fun u => (u - u0) / s) with hDdef
  have hTc : T.card = P.card := by
    refine card_image_of_injOn (fun p hp p' hp' he => ?_)
    have h1 := hdiv _ (hD3 p hp u0 hu0)
    have h2 := hdiv _ (hD3 p' hp' u0 hu0)
    rw [he] at h1
    linarith
  have hDc : D.card = U.card := by
    refine card_image_of_injOn (fun u hu u' hu' he => ?_)
    have h1 := hdiv _ (hsh u hu)
    have h2 := hdiv _ (hsh u' hu')
    rw [he] at h1
    linarith
  obtain ⟨κ, hκ, hκk⟩ := kappa_odd hs hXAB eA oB hAne hBne hu0 hcls
  have hT : ∀ t ∈ T, ∀ d ∈ D, ∀ G ⊆ A ∪ B, G.card = 5 → Aff G →
      Form G (-2) (t + d) ∨ Form G 4 (κ - t + d) := by
    intro t ht d hd G' hG' hG'c hG'a
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
    have hGX : G'.image (aff r s) ⊆ X := by rw [hXAB]; exact image_subset_image hG'
    have hGc : (G'.image (aff r s)).card = 5 := by rw [card_image_aff hs0, hG'c]
    have hGa : Aff (G'.image (aff r s)) := (aff_image_aff_iff hs0).mpr hG'a
    have ht' := hdiv _ (hD3 p hp u0 hu0)
    have hd' := hdiv _ (hsh u hu)
    rcases hP p hp u hu _ hGX hGc hGa with h | h
    ·
      obtain ⟨y, hy, hf⟩ := (form_image_aff hs0).mp h
      have hk : s ∣ 2 * u0 - 2 * r :=
        ⟨y + (p + u0 + 2 * r) / s - (u - u0) / s, by rw [mul_sub, mul_add, ht', hd']; linarith⟩
      have hk' := hκk hk
      right
      have : y = κ - (p + u0 + 2 * r) / s + (u - u0) / s :=
        mul_left_cancel₀ hs0 (by rw [mul_add, mul_sub, hk', ht', hd']; linarith)
      rwa [this] at hf
    ·
      obtain ⟨z, hz, hf⟩ := (form_image_aff hs0).mp h
      left
      have : z = (p + u0 + 2 * r) / s + (u - u0) / s :=
        mul_left_cancel₀ hs0 (by rw [mul_add, ht', hd']; linarith)
      rwa [this] at hf
  have := betaCount53 eA oB fA hle (by omega) (by omega) (by omega) hκ hT
  omega
theorem L53 {X P : Finset ℤ} (hX : Free 7 X) (h20 : 20 ≤ X.card)
    (hP : ∀ q ∈ P, ∀ D ⊆ X, D.card = 6 → Aff D → Form D (-3) q) : P.card + X.card ≤ 32 := by
  obtain ⟨Y0, Y1, r, s, hs, e0, o1, hY0ne, hY1ne, hle, hcard, hXY, hfree⟩ :=
    normal_form (by omega : 2 ≤ X.card)
  obtain ⟨f0, f1⟩ := hfree 6 hX
  have c0 := card_le_13_of_free6 f0
  have c1 := card_le_13_of_free6 f1
  have hs0 : s ≠ 0 := hs.ne'
  obtain ⟨D0, hD0, hD0c, hD0a⟩ := exists_aff_six (by omega : 14 ≤ X.card)
  have hres : ∀ q ∈ P, s ∣ q + 3 * r := by
    intro q hq
    obtain ⟨D0', -, rfl⟩ := subset_image_aff (hXY ▸ hD0)
    obtain ⟨w, hw, -⟩ := (form_image_aff hs0).mp (hP q hq _ hD0 hD0c hD0a)
    exact ⟨w, by rw [hw]; ring⟩
  have key : ∀ q ∈ P, ∀ D ⊆ Y0 ∪ Y1, D.card = 6 → Aff D → Form D (-3) ((q + 3 * r) / s) := by
    intro q hq D hD hDc hDa
    have hDX : D.image (aff r s) ⊆ X := by rw [hXY]; exact image_subset_image hD
    obtain ⟨w, hw, hf⟩ := (form_image_aff hs0).mp
      (hP q hq _ hDX (by rw [card_image_aff hs0, hDc]) ((aff_image_aff_iff hs0).mpr hDa))
    have h1 := Int.mul_ediv_cancel' (hres q hq)
    have : w = (q + 3 * r) / s := mul_left_cancel₀ hs0 (by linarith)
    rwa [← this]
  set W := P.image (fun q => (q + 3 * r) / s) with hWdef
  have hWc : W.card = P.card := by
    refine card_image_of_injOn (fun q hq q' hq' he => ?_)
    have h1 := Int.mul_ediv_cancel' (hres q hq)
    have h2 := Int.mul_ediv_cancel' (hres q' hq')
    rw [he] at h1
    linarith
  have hW : ∀ w ∈ W, ∀ D ⊆ Y0 ∪ Y1, D.card = 6 → Aff D → Form D (-3) w := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hw
    exact key q hq
  have hpar0 : ∀ G ⊆ Y0, ∀ x ∈ G, x % 2 = 0 % 2 := fun G hG x hx => by
    have := e0 x (hG hx); omega
  have hpar1 : ∀ G ⊆ Y1, ∀ x ∈ G, x % 2 = 1 % 2 := fun G hG x hx => by
    have := o1 x (hG hx); omega
  have tree0 : ∀ w ∈ W, ∀ G ⊆ Y0, G.card = 5 → Aff G → ∀ y ∈ Y1,
      Form G (-3) w ∨ Form G (-4) (w - y) ∨ Form G (-2) (w + y) := by
    intro w hw G hG hGc hGa y hy
    obtain ⟨hyG, hDa⟩ := aff_insert_parity (a := y) (hpar0 G hG) (by have := o1 y hy; omega) hGa
    rcases (form_insert hyG).mp (hW w hw (insert y G)
      (insert_subset (mem_union_right _ hy) (hG.trans subset_union_left))
      (by rw [card_insert_of_notMem hyG, hGc]) hDa) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
    · exact Or.inr (Or.inr (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h))
  have tree1 : ∀ w ∈ W, ∀ G ⊆ Y1, G.card = 5 → Aff G → ∀ y ∈ Y0,
      Form G (-3) w ∨ Form G (-4) (w - y) ∨ Form G (-2) (w + y) := by
    intro w hw G hG hGc hGa y hy
    obtain ⟨hyG, hDa⟩ := aff_insert_parity (a := y) (hpar1 G hG) (by have := e0 y hy; omega) hGa
    rcases (form_insert hyG).mp (hW w hw (insert y G)
      (insert_subset (mem_union_left _ hy) (hG.trans subset_union_right))
      (by rw [card_insert_of_notMem hyG, hGc]) hDa) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [show (-4 : ℤ) = -3 - 1 by norm_num]; exact h))
    · exact Or.inr (Or.inr (by rw [show (-2 : ℤ) = -3 + 1 by norm_num]; exact h))
  have hWe : ∀ w ∈ W.filter (fun w => w % 2 = 0), ∀ G ⊆ Y0, G.card = 5 → Aff G →
      Form G (-3) w := by
    intro w hw G hG hGc hGa
    obtain ⟨hwW, hwe⟩ := mem_filter.mp hw
    obtain ⟨y, hy⟩ := hY1ne
    rcases tree0 w hwW G hG hGc hGa y hy with h | h | h
    · exact h
    · have := form_parity (hpar0 G hG) h; have := o1 y hy; omega
    · have := form_parity (hpar0 G hG) h; have := o1 y hy; omega
  have hWo1 : ∀ w ∈ W.filter (fun w => ¬ w % 2 = 0), ∀ G ⊆ Y1, G.card = 5 → Aff G →
      Form G (-3) w := by
    intro w hw G hG hGc hGa
    obtain ⟨hwW, hwo⟩ := mem_filter.mp hw
    obtain ⟨y, hy⟩ := hY0ne
    rcases tree1 w hwW G hG hGc hGa y hy with h | h | h
    · exact h
    · have := form_parity (hpar1 G hG) h; have := e0 y hy; omega
    · have := form_parity (hpar1 G hG) h; have := e0 y hy; omega
  have hWo0 : ∀ w ∈ W.filter (fun w => ¬ w % 2 = 0), ∀ y ∈ Y1, ∀ G ⊆ Y0, G.card = 5 → Aff G →
      Form G 4 (y - w) ∨ Form G (-2) (w + y) := by
    intro w hw y hy G hG hGc hGa
    obtain ⟨hwW, hwo⟩ := mem_filter.mp hw
    rcases tree0 w hwW G hG hGc hGa y hy with h | h | h
    · have := form_parity (hpar0 G hG) h; omega
    · left
      have h' := form_neg h
      rwa [show -(-4 : ℤ) = 4 by norm_num, show -(w - y) = y - w by ring] at h'
    · right; exact h
  have hcls : ∀ s' : ℤ, 0 < s' → ∀ x ∈ Y0, ∀ y ∈ Y0, s' ∣ y - x → ((y - x) / s') % 2 = 1 →
      ∀ u ∈ Y1, ¬ s' ∣ u - x := by
    intro s' hs' x hx y hy hxy hodd u hu hux
    obtain ⟨m, hm⟩ := hxy
    rw [hm, Int.mul_ediv_cancel_left _ hs'.ne'] at hodd
    have hev : (s' * m) % 2 = 0 := by rw [← hm]; have := e0 x hx; have := e0 y hy; omega
    have hs2 : s' % 2 = 0 := by rw [Int.mul_emod, hodd] at hev; omega
    obtain ⟨k, hk⟩ := hux
    have hk2 : (s' * k) % 2 = 0 := by rw [Int.mul_emod, hs2]; simp
    rw [← hk] at hk2
    have := e0 x hx; have := o1 u hu; omega
  have hsplit := card_filter_add_card_filter_not (s := W) (fun w => w % 2 = 0)
  have te := CL_tau f0 (by omega : 9 ≤ Y0.card) hWe
  rw [← hWc]
  rcases (show 9 ≤ Y1.card ∨ Y1.card ≤ 8 by omega) with h9 | h8
  · have tw := CL_tau f1 h9 hWo1
    have := te.1
    have := tw.1
    omega
  · have tb := CL_beta53 f0 (by omega : 12 ≤ Y0.card) (by omega : 7 ≤ Y1.card) h8 hcls hWo0
    have := te.2 (by omega)
    omega
lemma dvd16_of_odd {s m : ℤ} (hm : m % 2 = 1) (h : 16 ∣ s * m) : 16 ∣ s := by
  have h1 : s % 16 * (m % 16) % 16 = 0 := by rw [← Int.mul_emod]; exact Int.emod_eq_zero_of_dvd h
  obtain ⟨a, ha⟩ : ∃ a, a = s % 16 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = m % 16 := ⟨_, rfl⟩
  rw [← ha, ← hb] at h1
  have ha0 : 0 ≤ a := by omega
  have ha1 : a < 16 := by omega
  have hb0 : 0 ≤ b := by omega
  have hb1 : b < 16 := by omega
  have hbo : b % 2 = 1 := by omega
  have ha' : a = 0 := by
    interval_cases a <;> interval_cases b <;> omega
  exact Int.dvd_of_emod_eq_zero (by omega)
theorem rotation_facts {W : Finset ℤ}
    (hfree : ∀ D ⊆ W, D.card = 7 → ¬ AddDissociated (D : Set ℤ))
    {a b c d : ℤ} (ha : a % 2 = 1) (hb : b % 16 = (5 * a) % 16) (hc : c % 16 = (a + 8) % 16)
    (hd : d % 16 = (13 * a) % 16) :
    (0 < (W.filter (fun w => w % 16 = c % 16)).card →
        (W.filter (fun w => w % 16 = a % 16)).card ≤ 13) ∧
    (6 ≤ (W.filter (fun w => w % 16 = c % 16)).card →
        9 ≤ (W.filter (fun w => w % 16 = a % 16)).card →
        (W.filter (fun w => w % 16 = d % 16)).card +
          (W.filter (fun w => w % 16 = a % 16)).card ≤ 16) ∧
    (6 ≤ (W.filter (fun w => w % 16 = c % 16)).card →
        11 ≤ (W.filter (fun w => w % 16 = a % 16)).card →
        (W.filter (fun w => w % 16 = d % 16)).card +
          (W.filter (fun w => w % 16 = a % 16)).card ≤ 15) ∧
    (0 < (W.filter (fun w => w % 16 = c % 16)).card →
        (W.filter (fun w => w % 16 = c % 16)).card ≤ 5 →
        10 ≤ (W.filter (fun w => w % 16 = a % 16)).card →
        (W.filter (fun w => w % 16 = d % 16)).card +
          (W.filter (fun w => w % 16 = a % 16)).card +
          (W.filter (fun w => w % 16 = c % 16)).card ≤ 24) ∧
    (5 ≤ (W.filter (fun w => w % 16 = c % 16)).card →
        (W.filter (fun w => w % 16 = c % 16)).card ≤ 8 →
        12 ≤ (W.filter (fun w => w % 16 = a % 16)).card →
        ((W.filter (fun w => w % 16 = a % 16)).card = 12 →
          (W.filter (fun w => w % 16 = c % 16)).card = 6 ∨
            (W.filter (fun w => w % 16 = c % 16)).card = 8) →
        (W.filter (fun w => w % 16 = a % 16)).card + (W.filter (fun w => w % 16 = b % 16)).card +
          (W.filter (fun w => w % 16 = c % 16)).card ≤ 32) ∧
    (14 ≤ (W.filter (fun w => w % 16 = a % 16)).card →
        (W.filter (fun w => w % 16 = b % 16)).card ≤ 6) ∧
    (16 ≤ (W.filter (fun w => w % 16 = a % 16)).card →
        (W.filter (fun w => w % 16 = b % 16)).card = 0) ∧
    (20 ≤ (W.filter (fun w => w % 16 = a % 16)).card →
        (W.filter (fun w => w % 16 = d % 16)).card +
          (W.filter (fun w => w % 16 = a % 16)).card ≤ 32) := by
  set A := W.filter (fun w => w % 16 = a % 16) with hAdef
  set B := W.filter (fun w => w % 16 = b % 16) with hBdef
  set C := W.filter (fun w => w % 16 = c % 16) with hCdef
  set D := W.filter (fun w => w % 16 = d % 16) with hDdef
  have mA : ∀ y ∈ A, y ∈ W ∧ y % 16 = a % 16 := fun y hy => mem_filter.mp hy
  have mB : ∀ y ∈ B, y ∈ W ∧ y % 16 = b % 16 := fun y hy => mem_filter.mp hy
  have mC : ∀ y ∈ C, y ∈ W ∧ y % 16 = c % 16 := fun y hy => mem_filter.mp hy
  have mD : ∀ y ∈ D, y ∈ W ∧ y % 16 = d % 16 := fun y hy => mem_filter.mp hy
  have hA7 : Free 7 A := free7_of_class (r := a) ha (filter_subset _ _)
    (fun y hy => by have := (mA y hy).2; omega) hfree
  have hA6 : 0 < C.card → Free 6 A := by
    intro hC
    obtain ⟨u, hu⟩ := card_pos.mp hC
    exact free6_of_sibling ha (filter_subset _ _) (fun y hy => (mA y hy).2) (mC u hu).1
      (by have := (mC u hu).2; omega) hfree
  have hOm : ∀ u ∈ C, ∀ p ∈ D, OmC A u p := by
    intro u hu p hp G hG hGc hGa
    have hu' := mC u hu
    have hp' := mD p hp
    have hGr : ∀ y ∈ G, y % 16 = a % 16 := fun y hy => (mA y (hG hy)).2
    have huG : u ∉ G := fun h => by have := hGr u h; omega
    have hpG : p ∉ insert u G := by
      intro h
      rcases mem_insert.mp h with h | h
      · omega
      · have := hGr p h; omega
    refine cycle (c := 13 * a) (by omega) (by omega) (fun y hy => by have := hGr y hy; omega)
      (by omega) hGc hGa ?_
    refine hfree _ ?_ (by rw [card_insert_of_notMem hpG, card_insert_of_notMem huG, hGc])
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hp'.1
    rcases mem_insert.mp hy with rfl | hy
    · exact hu'.1
    · exact (mA y (hG hy)).1
  have hBe : ∀ u ∈ C, ∀ p ∈ B, BetaC A u p := by
    intro u hu p hp G hG hGc hGa
    have hu' := mC u hu
    have hp' := mB p hp
    have hGr : ∀ y ∈ G, y % 16 = a % 16 := fun y hy => (mA y (hG hy)).2
    have huG : u ∉ G := fun h => by have := hGr u h; omega
    have hpG : p ∉ insert u G := by
      intro h
      rcases mem_insert.mp h with h | h
      · omega
      · have := hGr p h; omega
    refine beta_rel (x := a) ha (by omega) hGr (by omega) hGc hGa ?_
    refine hfree _ ?_ (by rw [card_insert_of_notMem hpG, card_insert_of_notMem huG, hGc])
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hp'.1
    rcases mem_insert.mp hy with rfl | hy
    · exact hu'.1
    · exact (mA y (hG hy)).1
  have hCl : ∀ p ∈ W, ∀ E ⊆ A, E.card = 6 → Aff E →
      (p % 16 = (5 * a) % 16 → Form E 5 p) ∧ (p % 16 = (13 * a) % 16 → Form E (-3) p) := by
    intro p hp E hE hEc hEa
    have hEr : ∀ y ∈ E, y % 16 = a % 16 := fun y hy => (mA y (hE hy)).2
    by_cases hpE : p ∈ E
    · have := hEr p hpE
      constructor <;> intro h <;> omega
    refine class_rel ha hEr hEc hEa (hfree _ ?_ (by rw [card_insert_of_notMem hpE, hEc]))
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hp
    · exact (mA y (hE hy)).1
  have hclsA : ∀ s : ℤ, 0 < s → ∀ x ∈ A, ∀ y ∈ A, s ∣ y - x → ((y - x) / s) % 2 = 1 →
      ∀ u ∈ C, ¬ s ∣ u - x := by
    intro s hs x hx y hy hxy hodd u hu hux
    obtain ⟨m, hm⟩ := hxy
    rw [hm, Int.mul_ediv_cancel_left _ hs.ne'] at hodd
    have h16 : (16 : ℤ) ∣ s * m := by
      rw [← hm]; have := (mA x hx).2; have := (mA y hy).2; omega
    obtain ⟨k, hk⟩ := dvd16_of_odd hodd h16
    obtain ⟨j, hj⟩ := hux
    have h0 : (u - x) % 16 = 0 := by rw [hj, hk, mul_assoc]; exact Int.mul_emod_right _ _
    have := (mA x hx).2; have := (mC u hu).2
    omega
  refine ⟨fun hC => card_le_13_of_free6 (hA6 hC), fun hC h9 => ?_, fun hC h11 => ?_,
    fun hC hC5 h10 => ?_, fun hC5 hC8 h12 hU12 => ?_, fun h14 => ?_, fun h16 => ?_,
    fun h20 => ?_⟩
  · have hC0 : 0 < C.card := by omega
    exact (CL_tau (hA6 hC0) h9 (fun p hp => tau_of_om hC (fun u hu => hOm u hu p hp))).1
  · have hC0 : 0 < C.card := by omega
    exact (CL_tau (hA6 hC0) (by omega)
      (fun p hp => tau_of_om hC (fun u hu => hOm u hu p hp))).2 h11
  · exact CL_omU (hA6 hC) h10 (card_pos.mp hC) hC5 (fun p hp u hu => hOm u hu p hp)
  · have := CL_betaU (hA6 (by omega)) h12 hC5 hC8 hU12 hclsA (fun p hp u hu => hBe u hu p hp)
    omega
  · obtain ⟨E, hE, hEc, hEa⟩ := exists_aff_six h14
    exact card_le_six_of_t5 hEc (fun p hp =>
      (hCl p (mB p hp).1 E hE hEc hEa).1 (by have := (mB p hp).2; omega))
  · by_contra hne
    obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    exact L55 hA7 h16 p (fun E hE hEc hEa =>
      (hCl p (mB p hp).1 E hE hEc hEa).1 (by have := (mB p hp).2; omega))
  · exact L53 hA7 h20 (fun q hq E hE hEc hEa =>
      (hCl q (mD q hq).1 E hE hEc hEa).2 (by have := (mD q hq).2; omega))
def okA (n0 n1 n2 n3 : ℕ) : Bool :=
  (!decide (6 ≤ n2 ∧ 9 ≤ n0) || decide (n3 + n0 ≤ 16)) &&
  (!decide (6 ≤ n3 ∧ 9 ≤ n1) || decide (n0 + n1 ≤ 16)) &&
  (!decide (6 ≤ n0 ∧ 9 ≤ n2) || decide (n1 + n2 ≤ 16)) &&
  (!decide (6 ≤ n1 ∧ 9 ≤ n3) || decide (n2 + n3 ≤ 16)) &&
  (!decide (6 ≤ n2 ∧ 11 ≤ n0) || decide (n3 + n0 ≤ 15)) &&
  (!decide (6 ≤ n3 ∧ 11 ≤ n1) || decide (n0 + n1 ≤ 15)) &&
  (!decide (6 ≤ n0 ∧ 11 ≤ n2) || decide (n1 + n2 ≤ 15)) &&
  (!decide (6 ≤ n1 ∧ 11 ≤ n3) || decide (n2 + n3 ≤ 15)) &&
  (!decide (n2 ≤ 5 ∧ 10 ≤ n0) || decide (n3 + n0 + n2 ≤ 24)) &&
  (!decide (n3 ≤ 5 ∧ 10 ≤ n1) || decide (n0 + n1 + n3 ≤ 24)) &&
  (!decide (n0 ≤ 5 ∧ 10 ≤ n2) || decide (n1 + n2 + n0 ≤ 24)) &&
  (!decide (n1 ≤ 5 ∧ 10 ≤ n3) || decide (n2 + n3 + n1 ≤ 24))
def checkA : Bool :=
  (List.range 14).all fun n0 => (List.range 14).all fun n1 => (List.range 14).all fun n2 =>
    !decide (0 < n0 ∧ 0 < n1 ∧ 0 < n2 ∧ 0 < 33 - n0 - n1 - n2 ∧ 33 - n0 - n1 - n2 ≤ 13 ∧
      n0 + n1 + n2 ≤ 33) || !okA n0 n1 n2 (33 - n0 - n1 - n2)
theorem checkA_true : checkA = true := by decide +kernel
lemma imp_bool {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (!decide P || decide Q) = true := by
  by_cases hp : P <;> simp [hp, h]
theorem countA (n0 n1 n2 n3 : ℕ) (hsum : n0 + n1 + n2 + n3 = 33)
    (p0 : 0 < n0) (p1 : 0 < n1) (p2 : 0 < n2) (p3 : 0 < n3)
    (c0 : n0 ≤ 13) (c1 : n1 ≤ 13) (c2 : n2 ≤ 13) (c3 : n3 ≤ 13)
    (t0 : 6 ≤ n2 → 9 ≤ n0 → n3 + n0 ≤ 16) (t1 : 6 ≤ n3 → 9 ≤ n1 → n0 + n1 ≤ 16)
    (t2 : 6 ≤ n0 → 9 ≤ n2 → n1 + n2 ≤ 16) (t3 : 6 ≤ n1 → 9 ≤ n3 → n2 + n3 ≤ 16)
    (s0 : 6 ≤ n2 → 11 ≤ n0 → n3 + n0 ≤ 15) (s1 : 6 ≤ n3 → 11 ≤ n1 → n0 + n1 ≤ 15)
    (s2 : 6 ≤ n0 → 11 ≤ n2 → n1 + n2 ≤ 15) (s3 : 6 ≤ n1 → 11 ≤ n3 → n2 + n3 ≤ 15)
    (o0 : n2 ≤ 5 → 10 ≤ n0 → n3 + n0 + n2 ≤ 24) (o1 : n3 ≤ 5 → 10 ≤ n1 → n0 + n1 + n3 ≤ 24)
    (o2 : n0 ≤ 5 → 10 ≤ n2 → n1 + n2 + n0 ≤ 24) (o3 : n1 ≤ 5 → 10 ≤ n3 → n2 + n3 + n1 ≤ 24) :
    False := by
  have h3 : n3 = 33 - n0 - n1 - n2 := by omega
  have key := checkA_true
  simp only [checkA, List.all_eq_true, List.mem_range] at key
  have k := key n0 (by omega) n1 (by omega) n2 (by omega)
  rw [← h3] at k
  have hpre : decide (0 < n0 ∧ 0 < n1 ∧ 0 < n2 ∧ 0 < n3 ∧ n3 ≤ 13 ∧ n0 + n1 + n2 ≤ 33) = true :=
    decide_eq_true ⟨p0, p1, p2, p3, c3, by omega⟩
  rw [hpre] at k
  have hok : okA n0 n1 n2 n3 = true := by
    simp only [okA, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨imp_bool fun h => t0 h.1 h.2, imp_bool fun h => t1 h.1 h.2⟩,
      imp_bool fun h => t2 h.1 h.2⟩, imp_bool fun h => t3 h.1 h.2⟩,
      imp_bool fun h => s0 h.1 h.2⟩, imp_bool fun h => s1 h.1 h.2⟩,
      imp_bool fun h => s2 h.1 h.2⟩, imp_bool fun h => s3 h.1 h.2⟩,
      imp_bool fun h => o0 h.1 h.2⟩, imp_bool fun h => o1 h.1 h.2⟩,
      imp_bool fun h => o2 h.1 h.2⟩, imp_bool fun h => o3 h.1 h.2⟩
  rw [hok] at k
  exact absurd k (by decide)
theorem countB1 (n0 n1 n2 : ℕ) (hsum : n0 + n1 + n2 = 33)
    (p0 : 0 < n0) (p2 : 0 < n2) (c0 : n0 ≤ 13) (c2 : n2 ≤ 13) (d1 : n1 ≤ 26)
    (t2 : 6 ≤ n0 → 9 ≤ n2 → n1 + n2 ≤ 16)
    (b0 : 5 ≤ n2 → n2 ≤ 8 → 12 ≤ n0 → (n0 = 12 → n2 = 6 ∨ n2 = 8) → n0 + n1 + n2 ≤ 32)
    (f1 : 14 ≤ n1 → n2 ≤ 6) (g1 : 16 ≤ n1 → n2 = 0) : False := by
  omega
theorem countB2 (n0 n1 : ℕ) (hsum : n0 + n1 = 33) (d0 : n0 ≤ 26) (d1 : n1 ≤ 26)
    (f0 : 14 ≤ n0 → n1 ≤ 6) (h1 : 20 ≤ n1 → n0 + n1 ≤ 32) : False := by
  omega
theorem countAll (n0 n1 n2 n3 : ℕ) (hsum : n0 + n1 + n2 + n3 = 33)
    (e0 : n0 + n2 ≤ 26) (e1 : n1 + n3 ≤ 26)
    (c0 : 0 < n2 → n0 ≤ 13) (c1 : 0 < n3 → n1 ≤ 13) (c2 : 0 < n0 → n2 ≤ 13)
    (c3 : 0 < n1 → n3 ≤ 13)
    (t0 : 6 ≤ n2 → 9 ≤ n0 → n3 + n0 ≤ 16) (t1 : 6 ≤ n3 → 9 ≤ n1 → n0 + n1 ≤ 16)
    (t2 : 6 ≤ n0 → 9 ≤ n2 → n1 + n2 ≤ 16) (t3 : 6 ≤ n1 → 9 ≤ n3 → n2 + n3 ≤ 16)
    (s0 : 6 ≤ n2 → 11 ≤ n0 → n3 + n0 ≤ 15) (s1 : 6 ≤ n3 → 11 ≤ n1 → n0 + n1 ≤ 15)
    (s2 : 6 ≤ n0 → 11 ≤ n2 → n1 + n2 ≤ 15) (s3 : 6 ≤ n1 → 11 ≤ n3 → n2 + n3 ≤ 15)
    (o0 : 0 < n2 → n2 ≤ 5 → 10 ≤ n0 → n3 + n0 + n2 ≤ 24)
    (o1 : 0 < n3 → n3 ≤ 5 → 10 ≤ n1 → n0 + n1 + n3 ≤ 24)
    (o2 : 0 < n0 → n0 ≤ 5 → 10 ≤ n2 → n1 + n2 + n0 ≤ 24)
    (o3 : 0 < n1 → n1 ≤ 5 → 10 ≤ n3 → n2 + n3 + n1 ≤ 24)
    (b0 : 5 ≤ n2 → n2 ≤ 8 → 12 ≤ n0 → (n0 = 12 → n2 = 6 ∨ n2 = 8) → n0 + n1 + n2 ≤ 32)
    (b1 : 5 ≤ n3 → n3 ≤ 8 → 12 ≤ n1 → (n1 = 12 → n3 = 6 ∨ n3 = 8) → n1 + n2 + n3 ≤ 32)
    (b2 : 5 ≤ n0 → n0 ≤ 8 → 12 ≤ n2 → (n2 = 12 → n0 = 6 ∨ n0 = 8) → n2 + n3 + n0 ≤ 32)
    (b3 : 5 ≤ n1 → n1 ≤ 8 → 12 ≤ n3 → (n3 = 12 → n1 = 6 ∨ n1 = 8) → n3 + n0 + n1 ≤ 32)
    (f0 : 14 ≤ n0 → n1 ≤ 6) (f1 : 14 ≤ n1 → n2 ≤ 6) (f2 : 14 ≤ n2 → n3 ≤ 6)
    (f3 : 14 ≤ n3 → n0 ≤ 6)
    (g0 : 16 ≤ n0 → n1 = 0) (g1 : 16 ≤ n1 → n2 = 0) (g2 : 16 ≤ n2 → n3 = 0)
    (g3 : 16 ≤ n3 → n0 = 0)
    (h0 : 20 ≤ n0 → n3 + n0 ≤ 32) (h1 : 20 ≤ n1 → n0 + n1 ≤ 32)
    (h2 : 20 ≤ n2 → n1 + n2 ≤ 32) (h3 : 20 ≤ n3 → n2 + n3 ≤ 32) : False := by
  rcases Nat.eq_zero_or_pos n0 with z0 | p0 <;> rcases Nat.eq_zero_or_pos n1 with z1 | p1 <;>
    rcases Nat.eq_zero_or_pos n2 with z2 | p2 <;> rcases Nat.eq_zero_or_pos n3 with z3 | p3
  all_goals first
    | exact countA n0 n1 n2 n3 hsum p0 p1 p2 p3 (c0 p2) (c1 p3) (c2 p0) (c3 p1) t0 t1 t2 t3
        s0 s1 s2 s3 (o0 p2) (o1 p3) (o2 p0) (o3 p1)
    | exact countB1 n0 n1 n2 (by linarith) p0 p2 (c0 p2) (c2 p0) (by linarith) t2 b0 f1 g1
    | exact countB1 n1 n2 n3 (by linarith) p1 p3 (c1 p3) (c3 p1) (by linarith) t3 b1 f2 g2
    | exact countB1 n2 n3 n0 (by linarith) p2 p0 (c2 p0) (c0 p2) (by linarith) t0 b2 f3 g3
    | exact countB1 n3 n0 n1 (by linarith) p3 p1 (c3 p1) (c1 p3) (by linarith) t1 b3 f0 g0
    | exact countB2 n0 n1 (by linarith) (by linarith) (by linarith) f0 h1
    | exact countB2 n1 n2 (by linarith) (by linarith) (by linarith) f1 h2
    | exact countB2 n2 n3 (by linarith) (by linarith) (by linarith) f2 h3
    | exact countB2 n3 n0 (by linarith) (by linarith) (by linarith) f3 h0
theorem w33 (W : Finset ℤ) (hW : ∀ w ∈ W, w % 4 = 1)
    (hfree : ∀ D ⊆ W, D.card = 7 → ¬ AddDissociated (D : Set ℤ)) : W.card ≤ 32 := by
  by_contra hlt
  obtain ⟨W', hW', hW'c⟩ := exists_subset_card_eq (show 33 ≤ W.card by omega)
  have hW1 : ∀ w ∈ W', w % 4 = 1 := fun w hw => hW w (hW' hw)
  have hfree' : ∀ D ⊆ W', D.card = 7 → ¬ AddDissociated (D : Set ℤ) :=
    fun D hD => hfree D (hD.trans hW')
  clear hfree hW hlt hW' W
  rename' W' => W, hfree' => hfree, hW1 => hW, hW'c => hWc
  have r0 := rotation_facts hfree (a := 1) (b := 5) (c := 9) (d := 13) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have r1 := rotation_facts hfree (a := 5) (b := 9) (c := 13) (d := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have r2 := rotation_facts hfree (a := 9) (b := 13) (c := 1) (d := 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have r3 := rotation_facts hfree (a := 13) (b := 1) (c := 5) (d := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  set V0 := W.filter (fun w => w % 16 = 1 % 16) with hV0
  set V1 := W.filter (fun w => w % 16 = 5 % 16) with hV1
  set V2 := W.filter (fun w => w % 16 = 9 % 16) with hV2
  set V3 := W.filter (fun w => w % 16 = 13 % 16) with hV3
  have d02 : Disjoint V0 V2 := disjoint_filter.mpr (fun w _ h1 h2 => by omega)
  have d13 : Disjoint V1 V3 := disjoint_filter.mpr (fun w _ h1 h2 => by omega)
  have e0 : V0.card + V2.card ≤ 26 := by
    rw [← card_union_of_disjoint d02]
    refine card_le_26_of_free7 (free7_of_class (r := 1) (W := W) (by norm_num)
      (union_subset (filter_subset _ _) (filter_subset _ _)) (fun y hy => ?_) hfree)
    rcases mem_union.mp hy with h | h
    · have := (mem_filter.mp h).2; omega
    · have := (mem_filter.mp h).2; omega
  have e1 : V1.card + V3.card ≤ 26 := by
    rw [← card_union_of_disjoint d13]
    refine card_le_26_of_free7 (free7_of_class (r := 5) (W := W) (by norm_num)
      (union_subset (filter_subset _ _) (filter_subset _ _)) (fun y hy => ?_) hfree)
    rcases mem_union.mp hy with h | h
    · have := (mem_filter.mp h).2; omega
    · have := (mem_filter.mp h).2; omega
  have hsplit : V0.card + V1.card + V2.card + V3.card = 33 := by
    have hU : W = (V0 ∪ V2) ∪ (V1 ∪ V3) := by
      ext w
      simp only [hV0, hV1, hV2, hV3, mem_union, mem_filter]
      constructor
      · intro hw
        have h4 := hW w hw
        have : w % 16 = 1 % 16 ∨ w % 16 = 9 % 16 ∨ w % 16 = 5 % 16 ∨ w % 16 = 13 % 16 := by
          omega
        rcases this with h | h | h | h
        · exact Or.inl (Or.inl ⟨hw, h⟩)
        · exact Or.inl (Or.inr ⟨hw, h⟩)
        · exact Or.inr (Or.inl ⟨hw, h⟩)
        · exact Or.inr (Or.inr ⟨hw, h⟩)
      · rintro ((⟨h, -⟩ | ⟨h, -⟩) | (⟨h, -⟩ | ⟨h, -⟩)) <;> exact h
    have hd : Disjoint (V0 ∪ V2) (V1 ∪ V3) := by
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact disjoint_filter.mpr (fun w _ h1 h2 => by omega)
    rw [← hWc, hU, card_union_of_disjoint hd, card_union_of_disjoint d02,
      card_union_of_disjoint d13]
    ring
  obtain ⟨c0, t0, s0, o0, b0, f0, g0, h0⟩ := r0
  obtain ⟨c1, t1, s1, o1, b1, f1, g1, h1⟩ := r1
  obtain ⟨c2, t2, s2, o2, b2, f2, g2, h2⟩ := r2
  obtain ⟨c3, t3, s3, o3, b3, f3, g3, h3⟩ := r3
  exact countAll V0.card V1.card V2.card V3.card hsplit e0 e1 c0 c1 c2 c3 t0 t1 t2 t3
    s0 s1 s2 s3 o0 o1 o2 o3 b0 b1 b2 b3 f0 f1 f2 f3 g0 g1 g2 g3 h0 h1 h2 h3
end W33

theorem OMA.solution : OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := W33.w33
