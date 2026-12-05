import OMAStatements.S_mo_219466
import Mathlib

/-!
# Common Hamming-ball neighborhoods of families of bounded diameter

Credit: @altock (Lean formalization of MathOverflow 219466).

The final sections use complementation to translate common neighborhoods into
ordinary neighborhoods, then apply Harper's vertex-isoperimetric theorem.
The complete mathematical deduction was recorded on the public Left to Solve
desk on November 30, 2026, in note 691541 by davidNbreslauer:
https://lefttosolve.com/api/desk/board?problem=mo-219466

Harper formalization: Copyright (c) 2026 Alexey Milovanov. All rights reserved.
https://github.com/AlexeyMilovanov/BooleanIsoperimetry

Ported from the Apache-2.0 BooleanIsoperimetry modules distributed in Lean Pool
and Tengoku. Lean Pool copyright belongs to the Lean Pool contributors and the
respective project authors. Tengoku copyright 2026 Tengoku contributors.
License: Apache License, Version 2.0 (see LICENSE in this repository).

Source revisions:
* LeanPool/lean-pool: 8996c1968921644f332b6bb490efb88b21b07332
* competemath/tengoku: 4278ae6274809344af6d91485aa4ab01768b226c

Changes: combined the required declarations into one file, removed unused
declarations and translation metadata, and adapted the proofs to the project's
pinned Mathlib. The general-radius and extremal-family arguments follow the
Harper sections below.
-/

/-! ### Cube -/
open scoped BigOperators

namespace BooleanIsoperimetry


abbrev Cube (n : ℕ) := Finset (Fin n)

noncomputable def hDist {n : ℕ} (x y : Cube n) : ℕ :=
  (symmDiff x y).card

noncomputable def neighborhood {n : ℕ} (r : ℕ) (A : Finset (Cube n)) : Finset (Cube n) :=
  Finset.univ.filter (fun v => ∃ u ∈ A, hDist u v ≤ r)

@[simp]
lemma mem_neighborhood_iff {n r : ℕ} {A : Finset (Cube n)} {v : Cube n} :
  v ∈ neighborhood r A ↔ ∃ u ∈ A, hDist u v ≤ r := by
  simp [neighborhood]

noncomputable def cubeToNat {n : ℕ} (x : Cube n) : ℕ :=
  ∑ i ∈ x, 2 ^ (i : ℕ)

def simplicialLe {n : ℕ} (x y : Cube n) : Prop :=
  x.card < y.card ∨ (x.card = y.card ∧ cubeToNat y ≤ cubeToNat x)

def simplicialLt {n : ℕ} (x y : Cube n) : Prop :=
  simplicialLe x y ∧ ¬simplicialLe y x

private lemma ofDigits_map_eq_sum (n : ℕ) (S : Finset ℕ) :
    Nat.ofDigits 2 (List.map (fun i => if i ∈ S then 1 else 0) (List.range n)) =
    ∑ i ∈ Finset.range n, (if i ∈ S then 2^i else 0) := by
  induction n with
  | zero =>
      simp
  | succ m ih =>
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        Nat.ofDigits_append, List.length_map, List.length_range, Nat.ofDigits_singleton,
        mul_ite, mul_one, mul_zero, Finset.range_add_one, Finset.sum_insert,
        Finset.mem_range, lt_self_iff_false, not_false_eq_true, ih]
      by_cases hm : m ∈ S <;> simp [hm]
      ring

lemma cubeToNat_inj {n : ℕ} {x y : Cube n} (h : cubeToNat x = cubeToNat y) : x = y := by
  revert x y
  have h_unique_binary :
      ∀ {x y : Finset ℕ}, x ⊆ Finset.range n → y ⊆ Finset.range n →
        (∑ i ∈ x, 2^i) = (∑ i ∈ y, 2^i) → x = y := by
    intros x y hx hy hsum_eq
    have h_binary_eq :
        (Nat.ofDigits 2 (List.map (fun i => if i ∈ x then 1 else 0) (List.range n))) =
          (Nat.ofDigits 2 (List.map (fun i => if i ∈ y then 1 else 0) (List.range n))) := by
      have h_binary_eq :
          (∑ i ∈ Finset.range n, (if i ∈ x then 2^i else 0)) =
            (∑ i ∈ Finset.range n, (if i ∈ y then 2^i else 0)) := by
        simp_all +decide only [Finset.sum_ite_mem]
        rw [Finset.inter_eq_right.mpr hx, Finset.inter_eq_right.mpr hy, hsum_eq]
      rw [ofDigits_map_eq_sum n x, ofDigits_map_eq_sum n y]
      exact h_binary_eq
    have h_binary_eq :
        List.map (fun i => if i ∈ x then 1 else 0) (List.range n) =
          List.map (fun i => if i ∈ y then 1 else 0) (List.range n) := by

      have h_ofDigits_inj :
          ∀ {l1 l2 : List ℕ}, (∀ i ∈ l1, i = 0 ∨ i = 1) →
            (∀ i ∈ l2, i = 0 ∨ i = 1) → List.length l1 = List.length l2 →
            Nat.ofDigits 2 l1 = Nat.ofDigits 2 l2 → l1 = l2 := by
        intro l1
        induction l1 with
        | nil =>
            intro l2 hl1 hl2 hlen hsum_eq
            cases l2 with
            | nil => rfl
            | cons d2 l2 => simp at hlen
        | cons d1 l1 ih =>
            intro l2 hl1 hl2 hlen hsum_eq
            cases l2 with
            | nil => simp at hlen
            | cons d2 l2 =>
                simp only [Nat.ofDigits, List.cons.injEq] at hsum_eq ⊢
                have hd1 : d1 = 0 ∨ d1 = 1 := hl1 d1 (by simp)
                have hd2 : d2 = 0 ∨ d2 = 1 := hl2 d2 (by simp)
                have htail_len : l1.length = l2.length := by simpa using hlen
                have htail_bits1 : ∀ i ∈ l1, i = 0 ∨ i = 1 := by
                  intro i hi
                  exact hl1 i (by simp [hi])
                have htail_bits2 : ∀ i ∈ l2, i = 0 ∨ i = 1 := by
                  intro i hi
                  exact hl2 i (by simp [hi])
                rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl
                all_goals
                  have htail_sum : Nat.ofDigits 2 l1 = Nat.ofDigits 2 l2 := by omega
                  exact ⟨ by omega, ih htail_bits1 htail_bits2 htail_len htail_sum ⟩
      exact h_ofDigits_inj
        (fun i hi => by
          rw [List.mem_map] at hi
          rcases hi with ⟨i, _, rfl⟩
          by_cases hi' : i ∈ x <;> simp +decide [hi'])
        (fun i hi => by
          rw [List.mem_map] at hi
          rcases hi with ⟨i, _, rfl⟩
          by_cases hi' : i ∈ y <;> simp +decide [hi'])
        (by simp +decide) ‹_›
    simp_all +decide
    grind
  intro x y hxy
  specialize @h_unique_binary (Finset.image (fun i : Fin n => (i : ℕ)) x)
    (Finset.image (fun i : Fin n => (i : ℕ)) y)
  simp_all +decide only [Finset.subset_iff, Finset.mem_image, Finset.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Fin.is_lt, implies_true,
    forall_const]
  simp_all +decide only [Fin.val_injective.eq_iff, implies_true,
    Set.injOn_of_eq_iff_eq, Finset.sum_image]
  exact Finset.image_injective (fun a b h => by simpa [Fin.ext_iff] using h)
    (h_unique_binary hxy)

lemma simplicialLe_antisymm {n : ℕ} (a b : Cube n)
    (hab : simplicialLe a b) (hba : simplicialLe b a) : a = b := by
  unfold simplicialLe at hab hba
  rcases hab with h_a_lt_b | ⟨h_card_eq, h_nat_le⟩
  · rcases hba with h_b_lt_a | ⟨h_card_eq2, _⟩
    · omega
    · omega
  · rcases hba with h_b_lt_a | ⟨_, h_nat_le2⟩
    · omega
    · have h_nat_eq : cubeToNat a = cubeToNat b := le_antisymm h_nat_le2 h_nat_le
      exact cubeToNat_inj h_nat_eq

lemma simplicialLe_total {n : ℕ} (a b : Cube n) : simplicialLe a b ∨ simplicialLe b a := by
  unfold simplicialLe
  rcases lt_trichotomy a.card b.card with h_lt | h_eq | h_gt
  · left; left; exact h_lt
  · rcases le_total (cubeToNat a) (cubeToNat b) with h_nat_le | h_nat_ge
    · right; right; exact ⟨h_eq.symm, h_nat_le⟩
    · left; right; exact ⟨h_eq, h_nat_ge⟩
  · right; left; exact h_gt

open Classical in

noncomputable def rank {n : ℕ} (x : Cube n) : ℕ :=
  (Finset.univ.filter (fun y => simplicialLt y x)).card

open Classical in

noncomputable def simplicialInitSeg (n : ℕ) (k : ℕ) : Finset (Cube n) :=
  Finset.univ.filter (fun x => rank x < k)

lemma rank_lt_two_pow {n : ℕ} (x : Cube n) : rank x < 2 ^ n := by
  classical
  have hlt : rank x < (Finset.univ : Finset (Cube n)).card := by
    apply Finset.card_lt_card
    apply Finset.filter_ssubset.mpr
    exact ⟨x, Finset.mem_univ _, fun h => h.2 <| by tauto⟩
  exact lt_of_lt_of_le hlt (by simp +decide [Finset.card_univ])

lemma rank_strictMono {n : ℕ} {x y : Cube n} (h : simplicialLt x y) :
    rank x < rank y := by
  classical
  refine Finset.card_lt_card ?_
  simp only [Finset.ssubset_def, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  unfold simplicialLt at *
  unfold simplicialLe at *
  grind

lemma rank_lt_of_mem_simplicialInitSeg {n : ℕ} {k : ℕ} {x : Cube n}
    (hx : x ∈ simplicialInitSeg n k) :
    rank x < k := by
  classical
  unfold simplicialInitSeg at hx
  exact Finset.mem_filter.mp hx |>.2

lemma rank_injective {n : ℕ} : Function.Injective (@rank n) := by
  intros x y hxy
  by_contra h_neq

  have h_total : simplicialLt x y ∨ simplicialLt y x := by
    rcases simplicialLe_total x y with hle | hle
    · exact Or.inl ⟨hle, fun h => h_neq <| simplicialLe_antisymm _ _ hle h⟩
    · exact Or.inr ⟨hle, fun h => h_neq <| simplicialLe_antisymm _ _ h hle⟩
  obtain h | h := h_total
  · exact hxy.not_lt (rank_strictMono h)
  · exact hxy.not_gt (rank_strictMono h)

lemma rank_image_eq {n : ℕ} :
    Finset.univ.image (@rank n) = Finset.range (2 ^ n) := by
  fapply Finset.eq_of_subset_of_card_le
  · exact Finset.image_subset_iff.mpr fun x _ => Finset.mem_range.mpr (rank_lt_two_pow x)
  · rw [Finset.card_image_of_injective _ rank_injective]; simp +decide [Finset.card_univ]

lemma card_simplicialInitSeg {n k : ℕ} :
    (simplicialInitSeg n k).card = min k (2 ^ n) := by
  rw [← Finset.card_image_of_injective _ (rank_injective)]
  rw [show Finset.image rank (simplicialInitSeg n k) =
    Finset.filter (· < k) (Finset.range (2 ^ n)) from ?_]
  · rw [show { x ∈ Finset.range (2 ^ n) | x < k } =
      Finset.range (Min.min k (2 ^ n)) by ext x; aesop]
    simp +decide
  · ext
    simp only [simplicialInitSeg, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_range]
    constructor <;> intro h
    · exact ⟨ h.choose_spec.2 ▸ rank_lt_two_pow _, h.choose_spec.2 ▸ h.choose_spec.1 ⟩
    · obtain ⟨x, hx⟩ := Finset.mem_image.mp
        (rank_image_eq.symm ▸ Finset.mem_range.mpr h.1)
      use x
      aesop

noncomputable def embed0 {n : ℕ} (x : Cube n) : Cube (n + 1) :=
  x.image Fin.castSucc

noncomputable def embed1 {n : ℕ} (x : Cube n) : Cube (n + 1) :=
  insert (Fin.last n) (x.image Fin.castSucc)

noncomputable def slice0 {n : ℕ} (A : Finset (Cube (n + 1))) : Finset (Cube n) :=
  Finset.univ.filter (fun x => embed0 x ∈ A)

noncomputable def slice1 {n : ℕ} (A : Finset (Cube (n + 1))) : Finset (Cube n) :=
  Finset.univ.filter (fun x => embed1 x ∈ A)

lemma slice_card_add {n : ℕ} (A : Finset (Cube (n + 1))) :
    (slice0 A).card + (slice1 A).card = A.card := by

  have h_partition :
      A = Finset.image (fun x => x.image Fin.castSucc) (slice0 A) ∪
        Finset.image (fun x => insert (Fin.last n) (x.image Fin.castSucc)) (slice1 A) := by
    ext x
    by_cases hx : Fin.last n ∈ x <;>
      simp +decide only [slice0, slice1, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
    · constructor <;> intro h
      · refine Or.inr ⟨ Finset.univ.filter (fun i => Fin.castSucc i ∈ x), ?_, ?_ ⟩ <;>
          simp_all +decide only [Finset.ext_iff, embed1, Finset.mem_insert,
            Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        · convert h using 2; ext i; induction i using Fin.lastCases <;> aesop
        · intro a; induction a using Fin.lastCases <;> aesop
      · unfold embed0 embed1 at h; aesop
    · constructor
      · intro hx'
        refine Or.inl ⟨ Finset.univ.filter fun i => Fin.castSucc i ∈ x, ?_, ?_⟩
        · convert hx' using 1
          ext i; simp only [embed0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ fun ⟨ a, ha₁, ha₂ ⟩ => ha₂ ▸ ha₁,
            fun hi => by cases i using Fin.lastCases <;> aesop ⟩
        · ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ fun ⟨ a, ha, ha' ⟩ => ha'.symm ▸ ha,
            fun hi => by cases i using Fin.lastCases <;> aesop ⟩
      · rintro (⟨ a, ha, rfl ⟩ | ⟨ a, ha, rfl ⟩) <;>
          simp_all +decide only [embed0, embed1, Finset.mem_insert, Finset.mem_image,
            Fin.castSucc_ne_last, and_false, exists_false, not_false_eq_true, or_false,
            not_true_eq_false]
  convert congr_arg Finset.card h_partition.symm using 1
  rw [Finset.card_union_of_disjoint] <;> norm_num [Finset.disjoint_right]
  · rw [Finset.card_image_of_injective, Finset.card_image_of_injective] <;>
      norm_num [Function.Injective]
    · intro x y h
      ext i
      replace h := Finset.ext_iff.mp h (Fin.castSucc i)
      simp +decide at h
      tauto
    · exact fun x y h => Finset.image_injective (Fin.castSucc_injective _) h
  · intro a ha x hx H; replace H := Finset.ext_iff.mp H (Fin.last n) ; simp +decide at H

lemma hDist_embed0_embed0 {n : ℕ} (x y : Cube n) :
    hDist (embed0 x) (embed0 y) = hDist x y := by
  unfold hDist
  convert Finset.card_image_of_injective _ (Fin.castSucc_injective n) using 2; ext
  simp +decide only [symmDiff, Finset.sup_eq_union', Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_image]
  unfold embed0; aesop

lemma hDist_embed1_embed1 {n : ℕ} (x y : Cube n) :
    hDist (embed1 x) (embed1 y) = hDist x y := by
  unfold hDist embed1
  convert Finset.card_image_of_injective _ (Fin.castSucc_injective n) using 2
  ext
  simp +decide [symmDiff]
  aesop

lemma hDist_embed0_embed1 {n : ℕ} (x y : Cube n) :
    hDist (embed0 x) (embed1 y) = hDist x y + 1 := by
  unfold hDist

  have h_symmDiff :
      symmDiff (embed0 x) (embed1 y) =
        Finset.image Fin.castSucc (symmDiff x y) ∪ {Fin.last n} := by
    ext i
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · simp [embed0, embed1, Finset.mem_symmDiff, Finset.mem_image,
        (Fin.castSucc_injective n).eq_iff, (Fin.castSucc_lt_last j).ne]
    · simp [embed0, embed1, Finset.mem_symmDiff, Finset.mem_image,
        fun a : Fin n => (Fin.castSucc_lt_last a).ne]
  rw [h_symmDiff, Finset.card_union_of_disjoint] <;>
    norm_num [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

lemma slice0_neighborhood {n : ℕ} (A : Finset (Cube (n + 1))) :
    slice0 (neighborhood 1 A) = neighborhood 1 (slice0 A) ∪ slice1 A := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, huA, hu⟩ : ∃ u ∈ A, hDist u (embed0 x) ≤ 1 := by
      unfold slice0 at hx; unfold neighborhood at hx; aesop
    by_cases hlast : Fin.last n ∈ u
    ·
      obtain ⟨w, hw⟩ : ∃ w : Cube n, u = embed1 w := by
        use Finset.univ.filter (fun i => Fin.castSucc i ∈ u)
        ext i; simp only [embed1, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨ fun hi => or_iff_not_imp_left.mpr fun hi' =>
          ⟨ ⟨ i.val, lt_of_le_of_ne (Fin.le_last _) (by simpa [Fin.ext_iff] using hi') ⟩,
            by simpa [Fin.ext_iff] using hi, rfl ⟩,
          fun hi => hi.elim (fun hi => hi.symm ▸ hlast)
            fun ⟨ a, ha, ha' ⟩ => ha'.symm ▸ ha ⟩
      have h_dist : hDist (embed1 w) (embed0 x) = hDist w x + 1 := by
        convert hDist_embed0_embed1 x w using 1
        · exact congr_arg Finset.card (by ext; simp +decide [symmDiff_comm])
        · unfold hDist; simp +decide [symmDiff_comm]
      simp_all +decide only [hDist, Finset.mem_union, mem_neighborhood_iff,
        add_le_iff_nonpos_left, nonpos_iff_eq_zero, Finset.card_eq_zero,
        Finset.symmDiff_eq_empty, symmDiff_self, Finset.bot_eq_empty,
        Finset.card_empty, zero_add]
      exact Or.inr (Finset.mem_filter.mpr ⟨ Finset.mem_univ _, huA ⟩)
    ·
      obtain ⟨w, hw⟩ : ∃ w : Cube n, u = embed0 w := by
        use Finset.univ.filter (fun i => Fin.castSucc i ∈ u)
        ext i; simp [embed0]
        induction i using Fin.lastCases <;> aesop
      simp_all +decide only [hDist_embed0_embed0, Finset.mem_union, mem_neighborhood_iff]
      exact Or.inl ⟨ w, Finset.mem_filter.mpr ⟨ Finset.mem_univ _, huA ⟩, hu ⟩
  · simp only [neighborhood, slice0, Finset.mem_filter, Finset.mem_univ, true_and,
      slice1, Finset.mem_union]
    rintro (⟨ u, hu, hu' ⟩ | hu)
    · exact ⟨ _, hu, by rwa [hDist_embed0_embed0] ⟩
    · refine ⟨_, hu, ?_⟩
      simp +decide [hDist, embed0, embed1]
      simp +decide [symmDiff]

lemma slice1_neighborhood {n : ℕ} (A : Finset (Cube (n + 1))) :
    slice1 (neighborhood 1 A) = neighborhood 1 (slice1 A) ∪ slice0 A := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, huA, hu⟩ : ∃ u ∈ A, hDist u (embed1 v) ≤ 1 := by
      unfold slice1 at hv; aesop
    by_cases hlast : Fin.last n ∈ u
    ·
      obtain ⟨w, hw⟩ : ∃ w : Cube n, u = embed1 w := by
        use Finset.univ.filter (fun i : Fin n => Fin.castSucc i ∈ u)
        ext i
        simp only [embed1, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨ fun hi =>
          if hi' : i = Fin.last n then Or.inl hi' else
            Or.inr ⟨ ⟨ i.val,
              lt_of_le_of_ne (Fin.le_last _) (by simpa [Fin.ext_iff] using hi') ⟩,
              by simpa [Fin.ext_iff] using hi, rfl ⟩,
          fun hi => hi.elim (fun hi => hi.symm ▸ hlast)
            fun ⟨ a, ha, ha' ⟩ => ha'.symm ▸ ha ⟩
      simp_all +decide only [hDist_embed1_embed1, Finset.mem_union, mem_neighborhood_iff]
      exact Or.inl ⟨ w, Finset.mem_filter.mpr ⟨ Finset.mem_univ _, huA ⟩, hu ⟩
    ·
      obtain ⟨w, hw⟩ : ∃ w : Cube n, u = embed0 w := by
        use Finset.univ.filter (fun i => Fin.castSucc i ∈ u)
        ext i; simp only [embed0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨ fun hi => by cases i using Fin.lastCases <;> aesop,
          fun ⟨ a, ha, ha' ⟩ => ha'.symm ▸ ha ⟩
      simp_all +decide only [hDist_embed0_embed1, add_le_iff_nonpos_left,
        nonpos_iff_eq_zero, Finset.mem_union, mem_neighborhood_iff]
      simp_all +decide only [hDist, Finset.card_eq_zero, Finset.symmDiff_eq_empty]
      exact Or.inr (Finset.mem_filter.mpr ⟨ Finset.mem_univ _, huA ⟩)
  · simp +zetaDelta only [Finset.mem_union, mem_neighborhood_iff] at *
    rintro (⟨ u, hu, huv ⟩ | hv) <;>
      simp_all +decide only [slice0, slice1, Finset.mem_filter, Finset.mem_univ,
        true_and, neighborhood]
    · use embed1 u, hu; simp_all +decide [hDist_embed1_embed1]
    · use embed0 v, hv, by
        rw [hDist_embed0_embed1]; norm_num
        unfold hDist; aesop

lemma neighborhood_succ {n : ℕ} (A : Finset (Cube (n + 1))) :
    (neighborhood 1 A).card =
    (neighborhood 1 (slice0 A) ∪ slice1 A).card +
    (neighborhood 1 (slice1 A) ∪ slice0 A).card := by
  rw [← slice_card_add, slice0_neighborhood, slice1_neighborhood]

noncomputable def H (n k : ℕ) : ℕ :=
  (neighborhood 1 (simplicialInitSeg n k)).card

lemma H_zero (n : ℕ) : H n 0 = 0 := by
  simp [H, simplicialInitSeg, neighborhood]

lemma H_mono {n a b : ℕ} (h : a ≤ b) : H n a ≤ H n b := by
  unfold H
  apply Finset.card_le_card
  intro v hv
  rw [mem_neighborhood_iff] at hv ⊢
  rcases hv with ⟨u, hu, huv⟩
  refine ⟨u, ?_, huv⟩
  simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact Nat.lt_of_lt_of_le hu h

lemma H_le_cube (n k : ℕ) : H n k ≤ 2 ^ n := by
  have h : (neighborhood 1 (simplicialInitSeg n k)).card ≤ Fintype.card (Cube n) :=
    Finset.card_le_univ _
  simpa [H, Cube, Fintype.card_finset] using h

lemma H_ge_self (n k : ℕ) (hk : k ≤ 2 ^ n) : k ≤ H n k := by
  exact le_trans (by simp +decide [card_simplicialInitSeg, hk]) <|
    Finset.card_mono <| show simplicialInitSeg n k ⊆ neighborhood 1 (simplicialInitSeg n k) from
      fun x hx => by
        rw [mem_neighborhood_iff]
        exact ⟨x, hx, by simp +decide [hDist]⟩

lemma initSeg_nested {n : ℕ} {k m : ℕ} (h : k ≤ m) :
    simplicialInitSeg n k ⊆ simplicialInitSeg n m := by
  intro x hx
  simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact Nat.lt_of_lt_of_le hx h

lemma card_initSeg_union {n a b : ℕ} (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) :
    (simplicialInitSeg n a ∪ simplicialInitSeg n b).card = max a b := by
  cases le_total a b <;>
    simp_all +decide only [initSeg_nested, Finset.union_eq_right.mpr, sup_of_le_right,
      sup_of_le_left]
  · rw [card_simplicialInitSeg, min_eq_left hb]
  · rw [Finset.union_eq_left.mpr (initSeg_nested ‹_›), card_simplicialInitSeg]; aesop

lemma rank_mono {n : ℕ} {a b : Cube n} (h : simplicialLe a b) : rank a ≤ rank b := by
  by_cases hab : a = b
  · rw [hab]
  ·
    have h_lt : simplicialLt a b := by
      exact ⟨ h, fun h' => hab <| simplicialLe_antisymm _ _ h h' ⟩
    exact le_of_lt (rank_strictMono h_lt)

noncomputable def gShift {n : ℕ} (v : Cube n) : Cube n :=
  if h : v.Nonempty then v.erase (v.min' h) else v

lemma hDist_gShift_le {n : ℕ} (v : Cube n) : hDist (gShift v) v ≤ 1 := by
  unfold hDist gShift
  split_ifs
  · simp_all +decide only [symmDiff, Finset.sup_eq_union']
    simp +decide only [Finset.min'_mem, Finset.sdiff_erase, sdiff_self,
      Finset.bot_eq_empty, insert_empty_eq, Finset.union_singleton, Finset.mem_sdiff,
      Finset.mem_erase, ne_eq, not_true_eq_false, and_true, and_self,
      not_false_eq_true, Finset.card_insert_of_notMem, add_le_iff_nonpos_left, nonpos_iff_eq_zero,
      Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact Finset.erase_subset _ _
  · simp_all +decide only [Finset.not_nonempty_iff_eq_empty, symmDiff, sdiff_self,
      Finset.bot_eq_empty,
      le_refl, sup_of_le_left, Finset.card_empty, zero_le]

lemma gShift_le_ball {n : ℕ} {u v : Cube n} (h : hDist u v ≤ 1) :
    simplicialLe (gShift v) u := by
  obtain h | h := h.eq_or_lt
  · simp_all +decide only [le_refl]

    obtain ⟨c, hc⟩ : ∃ c, (u = v.erase c ∧ c ∈ v) ∨ (v = u.erase c ∧ c ∈ u) := by
      obtain ⟨ c, hc ⟩ := Finset.card_eq_one.mp h
      use c
      simp_all +decide [Finset.ext_iff, symmDiff]
      grind
    obtain hc | hc := hc
    · simp_all +decide only [simplicialLe, Finset.card_erase_of_mem]

      have h_gShift_v : gShift v = v.erase (v.min' (by
      exact ⟨ c, hc.2 ⟩)) := by
        unfold gShift; aesop
      generalize_proofs at *
      by_cases h_cases : c = v.min' ‹_›
      · simp_all +decide only [Finset.card_erase_of_mem, lt_self_iff_false, le_refl,
          and_self, or_true]
      · simp_all +decide only
        refine Or.inr ⟨ ?_, ?_ ⟩
        · exact Finset.card_erase_of_mem (Finset.min'_mem _ ‹_›)
        · unfold cubeToNat
          rw [← Finset.sum_erase_add _ _
              (Finset.mem_erase_of_ne_of_mem (Ne.symm h_cases) (Finset.min'_mem _ ‹_›) ),
            ← Finset.sum_erase_add _ _ (Finset.mem_erase_of_ne_of_mem h_cases hc.2)]
          rw [Finset.erase_right_comm]
          exact Nat.add_le_add_left
            (pow_le_pow_right₀ (by decide) (Finset.min'_le _ _ hc.2) ) _
    · simp_all +decide only [simplicialLe]
      unfold gShift
      grind +suggestions
  · simp_all +decide only [Nat.lt_one_iff, zero_le]
    simp_all +decide only [hDist, Finset.card_eq_zero, Finset.symmDiff_eq_empty]
    unfold gShift
    by_cases hv : v.Nonempty
    · simp_all +decide only [simplicialLe, ↓reduceDIte]
      exact Or.inl (Finset.card_lt_card (Finset.erase_ssubset (Finset.min'_mem _ hv) ))
    · simp_all +decide only [Finset.not_nonempty_iff_eq_empty, simplicialLe,
        Finset.not_nonempty_empty,
        ↓reduceDIte, Finset.card_empty, lt_self_iff_false, le_refl, and_self, or_true]

lemma mem_neighborhood_initSeg_iff {n k : ℕ} {v : Cube n} :
    v ∈ neighborhood 1 (simplicialInitSeg n k) ↔ rank (gShift v) < k := by
  by_contra h_neq
  contrapose! h_neq; constructor <;> intro h <;> simp_all +decide only [mem_neighborhood_iff]
  · obtain ⟨ u, hu₁, hu₂ ⟩ := h
    exact lt_of_le_of_lt (rank_mono <| gShift_le_ball hu₂) (Finset.mem_filter.mp hu₁ |>.2)
  · exact ⟨ gShift v, by unfold simplicialInitSeg; aesop, hDist_gShift_le v ⟩

lemma card_gShift {n : ℕ} (v : Cube n) : (gShift v).card = v.card - 1 := by
  rcases Finset.eq_empty_or_nonempty v with (rfl | hne) <;>
    simp_all +decide only [gShift, Finset.not_nonempty_empty, ↓reduceDIte, Finset.card_empty,
      zero_tsub]
  exact Finset.card_erase_of_mem (Finset.min'_mem _ hne)

lemma cubeToNat_erase {n : ℕ} {x : Cube n} {a : Fin n} (ha : a ∈ x) :
    cubeToNat x = cubeToNat (x.erase a) + 2 ^ (a : ℕ) := by
  unfold cubeToNat; rw [← Finset.sum_erase_add _ _ ha]

lemma cubeToNat_lt_two_pow {n M : ℕ} {x : Cube n} (h : ∀ i ∈ x, (i : ℕ) < M) :
    cubeToNat x < 2 ^ M := by

  have h_sum_bound : ∑ i ∈ x, 2 ^ (i : ℕ) ≤ ∑ j ∈ Finset.range M, 2 ^ j := by
    exact le_trans
      (by
        rw [← Finset.sum_image (by
          intros a ha b hb hab
          exact Fin.ext <| by simpa using hab)])
      (Finset.sum_le_sum_of_subset <|
        Finset.image_subset_iff.mpr fun i hi => Finset.mem_range.mpr <| h i hi)
  generalize_proofs at *; (
  exact lt_of_le_of_lt h_sum_bound (Nat.geomSum_lt (by norm_num) (by aesop) ))

lemma cubeToNat_gShift_le {n : ℕ} (x : Cube n) : cubeToNat (gShift x) ≤ cubeToNat x := by
  unfold gShift; by_cases hx : x.Nonempty <;>
    simp_all +decide only [Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_empty,
      ↓reduceDIte, le_refl]
  exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)

lemma cubeToNat_gShift_erase_max {n : ℕ} {x : Cube n} (hx : x.Nonempty) (h2 : 2 ≤ x.card) :
    cubeToNat (gShift x) =
      cubeToNat (gShift (x.erase (x.max' hx))) + 2 ^ ((x.max' hx : ℕ)) := by
  by_cases hmax : (x.max' hx) ∈ gShift x
  · rw [cubeToNat_erase]
    focus congr! 1
    · congr! 1
      unfold gShift
      grind +suggestions
    · assumption
  · exfalso
    have h_shift : gShift x = x.erase (x.min' hx) := dif_pos hx
    rw [h_shift, Finset.mem_erase] at hmax
    have h_mem : x.max' hx ∈ x := Finset.max'_mem x hx
    have h_eq : x.max' hx = x.min' hx := by tauto
    have h_card : x.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have h1 : a = x.min' hx := le_antisymm (h_eq ▸ Finset.le_max' x a ha) (Finset.min'_le x a ha)
      have h2 : b = x.min' hx := le_antisymm (h_eq ▸ Finset.le_max' x b hb) (Finset.min'_le x b hb)
      rw [h1, h2]
    omega

lemma cubeToNat_gShift_mono {n : ℕ} :
    ∀ (m : ℕ) (s t : Cube n), s.card = m → t.card = m → cubeToNat t ≤ cubeToNat s →
      cubeToNat (gShift t) ≤ cubeToNat (gShift s) := by

  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
  intro s t hs ht h
  by_cases hm : m ≤ 1
  · interval_cases m <;>
      simp_all +decide only [not_lt_zero, not_isEmpty_of_nonempty, IsEmpty.forall_iff,
        implies_true, Finset.card_eq_zero, le_refl, Nat.lt_one_iff, Finset.card_eq_one]
    unfold gShift; aesop
  ·
    obtain ⟨Ms, hMs⟩ : ∃ Ms, Ms ∈ s ∧ ∀ i ∈ s, i ≤ Ms := by
      exact ⟨ Finset.max' s (Finset.card_pos.mp (by linarith) ), Finset.max'_mem _ _,
        fun i hi => Finset.le_max' _ _ hi ⟩
    obtain ⟨Mt, hMt⟩ : ∃ Mt, Mt ∈ t ∧ ∀ i ∈ t, i ≤ Mt := by
      exact ⟨ Finset.max' t (Finset.card_pos.mp (by linarith) ), Finset.max'_mem _ _,
        fun i hi => Finset.le_max' _ _ hi ⟩
    by_cases hMtMs : Mt < Ms
    ·
      have h_cubeToNat_gShift_s : cubeToNat (gShift s) ≥ 2 ^ (Ms : ℕ) := by
        rw [cubeToNat_gShift_erase_max]
        any_goals exact Finset.card_pos.mp (by linarith)
        · exact le_add_of_nonneg_of_le (Nat.zero_le _) (by
            rw [show Finset.max' s (Finset.card_pos.mp (by linarith) ) = Ms from
              le_antisymm (hMs.2 _ (Finset.max'_mem _ _) )
                (Finset.le_max' _ _ hMs.1)])
        · linarith

      have h_cubeToNat_t : cubeToNat t < 2 ^ (Ms : ℕ) := by
        apply cubeToNat_lt_two_pow
        exact fun i hi => lt_of_le_of_lt (hMt.2 i hi) hMtMs
      exact le_trans (cubeToNat_gShift_le _) (by linarith)
    · by_cases hMsMt : Ms < Mt
      · have h_contra : cubeToNat s < 2 ^ (Mt : ℕ) := by
          apply cubeToNat_lt_two_pow
          exact fun i hi => lt_of_le_of_lt (hMs.2 i hi) hMsMt
        have h_contra : 2 ^ (Mt : ℕ) ≤ cubeToNat t := by
          have h_contra : cubeToNat t = cubeToNat (t.erase Mt) + 2 ^ (Mt : ℕ) := by
            exact cubeToNat_erase hMt.1
          exact h_contra.symm ▸ Nat.le_add_left _ _
        linarith
      ·
        obtain rfl : Ms = Mt := le_antisymm (not_lt.mp hMtMs) (not_lt.mp hMsMt)
        rw [not_le] at hm

        have h_ind : cubeToNat (gShift (t.erase Ms)) ≤ cubeToNat (gShift (s.erase Ms)) := by
          apply ih (m - 1) (by
          exact Nat.pred_lt (ne_bot_of_gt hm)) (s.erase Ms) (t.erase Ms)
          · rw [Finset.card_erase_of_mem hMs.1, hs]
          · rw [Finset.card_erase_of_mem hMt.1, ht]
          · have h_erase :
                cubeToNat t = cubeToNat (t.erase Ms) + 2 ^ (Ms : ℕ) ∧
                  cubeToNat s = cubeToNat (s.erase Ms) + 2 ^ (Ms : ℕ) := by
              exact ⟨ cubeToNat_erase hMt.1, cubeToNat_erase hMs.1 ⟩
            linarith
        convert add_le_add_right h_ind (2 ^ (Ms : ℕ) ) using 1
        · rw [add_comm, cubeToNat_gShift_erase_max]
          focus
            rw [show Finset.max' t _ = Ms from
              le_antisymm (hMt.2 _ (Finset.max'_mem _ _) ) (Finset.le_max' _ _ hMt.1)]
          · exact ⟨ Ms, hMt.1 ⟩
          · grind
        · rw [add_comm, cubeToNat_gShift_erase_max]
          focus
            rw [show Finset.max' s _ = Ms from
              le_antisymm (hMs.2 _ (Finset.max'_mem _ _) ) (Finset.le_max' _ _ hMs.1)]
          · exact ⟨ Ms, hMs.1 ⟩
          · linarith

lemma gShift_monotone {n : ℕ} {w v : Cube n} (h : simplicialLe w v) :
    simplicialLe (gShift w) (gShift v) := by
  have hwv : w.card ≤ v.card := by rcases h with hlt | ⟨heq, _⟩ <;> omega
  have hgw := card_gShift w
  have hgv := card_gShift v
  by_cases hc : (gShift w).card < (gShift v).card
  · exact Or.inl hc
  · have hcardeq : (gShift w).card = (gShift v).card := by omega
    refine Or.inr ⟨hcardeq, ?_⟩
    by_cases hwc : w.card = v.card
    · rcases h with hlt | ⟨heq, hnat⟩
      · omega
      · exact cubeToNat_gShift_mono w.card w v rfl hwc.symm hnat
    · have hlt' : w.card < v.card := lt_of_le_of_ne hwv hwc
      have hw0 : (gShift w).card = 0 := by omega
      have hv0 : (gShift v).card = 0 := by omega
      rw [Finset.card_eq_zero] at hw0 hv0
      rw [hw0, hv0]

lemma downwardClosed_eq_initSeg {n : ℕ} {S : Finset (Cube n)}
    (hS : ∀ x y, simplicialLe x y → y ∈ S → x ∈ S) :
    S = simplicialInitSeg n S.card := by

  have hS_rank : ∀ x ∈ S, rank x < S.card := by
    intro x hx
    have h_rank_lt : rank x < S.card := by
      refine Finset.card_lt_card ?_
      simp_all +decide only [Finset.ssubset_def, Finset.subset_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, not_forall]
      exact ⟨ fun y hy => hS _ _ hy.1 hx, x, hx, by unfold simplicialLt; aesop ⟩
    exact h_rank_lt
  refine Finset.eq_of_subset_of_card_le
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_rank x hx⟩)
    (by simp [card_simplicialInitSeg])

lemma neighborhood_initSeg_eq {n k : ℕ} :
    neighborhood 1 (simplicialInitSeg n k) = simplicialInitSeg n (H n k) := by
  have hdc : ∀ x y, simplicialLe x y → y ∈ neighborhood 1 (simplicialInitSeg n k) →
      x ∈ neighborhood 1 (simplicialInitSeg n k) := by
    intro x y hxy hy
    rw [mem_neighborhood_initSeg_iff] at hy ⊢
    exact lt_of_le_of_lt (rank_mono (gShift_monotone hxy)) hy
  exact downwardClosed_eq_initSeg hdc

lemma embed0_card {n : ℕ} (x : Cube n) : (embed0 x).card = x.card := by
  unfold embed0
  exact Finset.card_image_of_injective _ (Fin.castSucc_injective n)

lemma embed0_cubeToNat {n : ℕ} (x : Cube n) : cubeToNat (embed0 x) = cubeToNat x := by
  simp [cubeToNat, embed0]

lemma embed1_card {n : ℕ} (x : Cube n) : (embed1 x).card = x.card + 1 := by
  unfold embed1
  simp [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

lemma embed1_cubeToNat {n : ℕ} (x : Cube n) : cubeToNat (embed1 x) = cubeToNat x + 2 ^ n := by
  unfold cubeToNat embed1
  have hlast : Fin.last n ∉ Finset.image Fin.castSucc x := by
    intro h
    rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    have hval : (i : ℕ) = n := by simpa using congrArg Fin.val hi
    exact Nat.ne_of_lt i.isLt hval
  rw [Finset.sum_insert hlast]
  rw [Finset.sum_image]
  · simp +decide only [Fin.val_last, Fin.val_castSucc]
    exact add_comm _ _
  · intro a _ b _ h
    exact Fin.castSucc_injective n h

lemma embed0_mono {n : ℕ} {x y : Cube n} (h : simplicialLe x y) :
    simplicialLe (embed0 x) (embed0 y) := by
  unfold simplicialLe at *
  rw [embed0_card, embed0_card, embed0_cubeToNat, embed0_cubeToNat]; aesop

lemma embed1_mono {n : ℕ} {x y : Cube n} (h : simplicialLe x y) :
    simplicialLe (embed1 x) (embed1 y) := by
  unfold simplicialLe at *
  cases h <;> simp_all +decide [embed1_card, embed1_cubeToNat]

lemma slice0_initSeg_eq {n k : ℕ} :
    slice0 (simplicialInitSeg (n + 1) k) =
      simplicialInitSeg n (slice0 (simplicialInitSeg (n + 1) k)).card := by
  apply downwardClosed_eq_initSeg; intro x y h_le h_mem; exact (by
  simp_all +decide only [simplicialInitSeg]
  simp_all +decide only [slice0, Finset.mem_filter, Finset.mem_univ, true_and]
  exact lt_of_le_of_lt (rank_mono (embed0_mono h_le) ) h_mem)

lemma slice1_initSeg_eq {n k : ℕ} :
    slice1 (simplicialInitSeg (n + 1) k) =
      simplicialInitSeg n (slice1 (simplicialInitSeg (n + 1) k)).card := by
  apply downwardClosed_eq_initSeg
  intro x y hxy hy
  simp_all +decide only [slice1, simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and]
  refine lt_of_le_of_lt ?_ hy
  apply rank_mono; exact embed1_mono hxy

lemma H_succ_slice {n k : ℕ} :
    H (n + 1) k =
      max (H n (slice0 (simplicialInitSeg (n + 1) k)).card)
          (slice1 (simplicialInitSeg (n + 1) k)).card +
      max (H n (slice1 (simplicialInitSeg (n + 1) k)).card)
          (slice0 (simplicialInitSeg (n + 1) k)).card := by
  let A : Finset (Cube (n + 1)) := simplicialInitSeg (n + 1) k
  have hslice0 : slice0 A = simplicialInitSeg n (slice0 A).card := by
    simpa [A] using (slice0_initSeg_eq (n := n) (k := k))
  have hslice1 : slice1 A = simplicialInitSeg n (slice1 A).card := by
    simpa [A] using (slice1_initSeg_eq (n := n) (k := k))
  have hcard0 : (slice0 A).card ≤ 2 ^ n := by
    simpa using (Finset.card_le_univ (s := slice0 A))
  have hcard1 : (slice1 A).card ≤ 2 ^ n := by
    simpa using (Finset.card_le_univ (s := slice1 A))
  have h0 :
      (neighborhood 1 (slice0 A) ∪ slice1 A).card =
        max (H n (slice0 A).card) (slice1 A).card := by
    have hsets :
        neighborhood 1 (slice0 A) ∪ slice1 A =
          neighborhood 1 (simplicialInitSeg n (slice0 A).card) ∪
            simplicialInitSeg n (slice1 A).card :=
      congrArg₂ (· ∪ ·) (congrArg (neighborhood 1) hslice0) hslice1
    calc
      (neighborhood 1 (slice0 A) ∪ slice1 A).card =
          (neighborhood 1 (simplicialInitSeg n (slice0 A).card) ∪
            simplicialInitSeg n (slice1 A).card).card := congrArg Finset.card hsets
      _ = (simplicialInitSeg n (H n (slice0 A).card) ∪
            simplicialInitSeg n (slice1 A).card).card := by
            rw [neighborhood_initSeg_eq]
      _ = max (H n (slice0 A).card) (slice1 A).card :=
            card_initSeg_union (H_le_cube _ _) hcard1
  have h1 :
      (neighborhood 1 (slice1 A) ∪ slice0 A).card =
        max (H n (slice1 A).card) (slice0 A).card := by
    have hsets :
        neighborhood 1 (slice1 A) ∪ slice0 A =
          neighborhood 1 (simplicialInitSeg n (slice1 A).card) ∪
            simplicialInitSeg n (slice0 A).card :=
      congrArg₂ (· ∪ ·) (congrArg (neighborhood 1) hslice1) hslice0
    calc
      (neighborhood 1 (slice1 A) ∪ slice0 A).card =
          (neighborhood 1 (simplicialInitSeg n (slice1 A).card) ∪
            simplicialInitSeg n (slice0 A).card).card := congrArg Finset.card hsets
      _ = (simplicialInitSeg n (H n (slice1 A).card) ∪
            simplicialInitSeg n (slice0 A).card).card := by
            rw [neighborhood_initSeg_eq]
      _ = max (H n (slice1 A).card) (slice0 A).card :=
            card_initSeg_union (H_le_cube _ _) hcard0
  change (neighborhood 1 A).card =
    max (H n (slice0 A).card) (slice1 A).card +
      max (H n (slice1 A).card) (slice0 A).card
  rw [neighborhood_succ A, h0, h1]

def binomPrefix (n r : ℕ) : ℕ :=
  (Finset.range r).sum (fun i => Nat.choose n i)

def choosePred (n r : ℕ) : ℕ :=
  if r = 0 then 0 else Nat.choose n (r - 1)

end BooleanIsoperimetry

/-! ### Cascade -/
open scoped BigOperators

namespace BooleanIsoperimetry


def IsBinomialCascade (n k r t : ℕ) : Prop :=
  r ≤ n + 1 ∧
  t ≤ Nat.choose n r ∧
  k = binomPrefix n r + t ∧
  (t < Nat.choose n r ∨ r = n + 1)

def cascadeSlice0Value (n r t : ℕ) : ℕ :=
  binomPrefix n r + (t - choosePred n r)

def cascadeSlice1Value (n r t : ℕ) : ℕ :=
  binomPrefix n (r - 1) + min t (choosePred n r)

def CascadeSplit (n k p q : ℕ) : Prop :=
  ∃ r t, IsBinomialCascade (n + 1) k r t ∧
    p = cascadeSlice0Value n r t ∧
    q = cascadeSlice1Value n r t

lemma binomPrefix_zero (n : ℕ) : binomPrefix n 0 = 0 := by
  simp [binomPrefix]

lemma binomPrefix_succ (n r : ℕ) :
    binomPrefix n (r + 1) = binomPrefix n r + Nat.choose n r := by
  simp [binomPrefix, Finset.sum_range_succ]

lemma binomPrefix_mono (n : ℕ) {r s : ℕ} (h : r ≤ s) :
    binomPrefix n r ≤ binomPrefix n s := by
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma binomPrefix_full (n : ℕ) : binomPrefix n (n + 1) = 2 ^ n := by
  simpa [binomPrefix] using Nat.sum_range_choose n

lemma binomPrefix_le_two_pow (n r : ℕ) : binomPrefix n r ≤ 2 ^ n := by
  by_cases hr : r ≤ n + 1
  · exact le_trans (binomPrefix_mono n hr) (by rw [binomPrefix_full])
  · rw [← binomPrefix_full]
    unfold binomPrefix
    rw [← Finset.sum_range_add_sum_Ico _ (by linarith : n + 1 ≤ r)]
    simp +zetaDelta only [not_le, add_le_iff_nonpos_right, nonpos_iff_eq_zero,
      Finset.sum_eq_zero_iff, Finset.mem_Ico, Order.add_one_le_iff, and_imp] at *
    exact fun i hi₁ hi₂ => Nat.choose_eq_zero_of_lt hi₁

lemma binomPrefix_pascal (n r : ℕ) :
    binomPrefix (n + 1) r = binomPrefix n r + binomPrefix n (r - 1) := by
  simp +arith +decide only [binomPrefix]
  rcases r with (_ | r) <;> simp +arith +decide only [Finset.range_zero, Finset.sum_empty,
    zero_tsub, add_zero, Finset.sum_range_succ', Nat.choose_succ_succ, Nat.succ_eq_add_one,
    Nat.choose_zero_right, add_tsub_cancel_right]
  rw [Finset.sum_add_distrib]

lemma choose_succ_dim (n r : ℕ) :
    Nat.choose (n + 1) r = Nat.choose n r + choosePred n r := by
  rcases r with _ | r
  · simp [choosePred]
  · simp [choosePred, Nat.choose_succ_succ, Nat.add_comm]

lemma binomPrefix_pred_add_choosePred (n r : ℕ) :
    binomPrefix n (r - 1) + choosePred n r = binomPrefix n r := by
  rcases r with _ | r
  · simp [choosePred, binomPrefix_zero]
  · simp only [Nat.add_sub_cancel, choosePred, Nat.succ_ne_zero, if_false,
      Nat.add_sub_cancel]
    rw [binomPrefix_succ]

lemma exists_isBinomialCascade (n k : ℕ) (hk : k ≤ 2 ^ (n + 1)) :
    ∃ r t, IsBinomialCascade (n + 1) k r t := by
  by_contra! h_contra

  obtain ⟨r, hr⟩ : ∃ r, r ≤ n + 2 ∧ binomPrefix (n + 1) r ≤ k ∧
      ∀ s, r < s → s ≤ n + 2 → k < binomPrefix (n + 1) s := by
    have hne : (Finset.filter (fun r => binomPrefix (n + 1) r ≤ k) (Finset.Iic (n + 2))).Nonempty :=
      ⟨0, by simp [binomPrefix_zero]⟩
    obtain ⟨hle, hbk⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    exact ⟨_, Finset.mem_Iic.mp hle, hbk, fun s hs₁ hs₂ => not_le.mp fun hs₃ =>
      hs₁.not_ge (Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hs₂, hs₃⟩))⟩
  refine h_contra r (k - binomPrefix (n + 1) r) ⟨ hr.1, ?_, ?_, ?_ ⟩
  · by_cases hr' : r = n + 2
    · simp_all +decide [binomPrefix_full]
    · have := hr.2.2 (r + 1) (Nat.lt_succ_self r) (Nat.succ_le_of_lt (lt_of_le_of_ne hr.1 hr'))
      simp_all +decide [binomPrefix_succ]
      linarith
  · rw [Nat.add_sub_of_le hr.2.1]
  · by_cases hr_eq : r = n + 2
    · aesop
    · have := hr.2.2 (r + 1) (Nat.lt_succ_self r) (Nat.succ_le_of_lt (lt_of_le_of_ne hr.1 hr_eq))
      simp_all +decide [binomPrefix_succ]
      omega

lemma cascade_slice_add {n k r t : ℕ} (h : IsBinomialCascade (n + 1) k r t) :
    cascadeSlice0Value n r t + cascadeSlice1Value n r t = k := by
  obtain ⟨_, ht, hk, _⟩ := h
  have hp := binomPrefix_pascal n r
  unfold cascadeSlice0Value cascadeSlice1Value
  omega

lemma cascadeSlice0Value_le {n k r t : ℕ} (h : IsBinomialCascade (n + 1) k r t) :
    cascadeSlice0Value n r t ≤ 2 ^ n := by
  obtain ⟨_, ht, _, _⟩ := h
  have hd := choose_succ_dim n r
  have hsucc := binomPrefix_succ n r
  have hle := binomPrefix_le_two_pow n (r + 1)
  unfold cascadeSlice0Value
  omega

lemma cascadeSlice1Value_le {n k r t : ℕ} (_ : IsBinomialCascade (n + 1) k r t) :
    cascadeSlice1Value n r t ≤ 2 ^ n := by
  have hadd := binomPrefix_pred_add_choosePred n r
  have hle := binomPrefix_le_two_pow n r
  unfold cascadeSlice1Value
  omega

lemma exists_cascade_split (n k : ℕ) (hk : k ≤ 2 ^ (n + 1)) :
    ∃ p q, p ≤ 2 ^ n ∧ q ≤ 2 ^ n ∧ p + q = k ∧ CascadeSplit n k p q := by
  obtain ⟨r, t, hcasc⟩ := exists_isBinomialCascade n k hk
  refine ⟨cascadeSlice0Value n r t, cascadeSlice1Value n r t,
    cascadeSlice0Value_le hcasc, cascadeSlice1Value_le hcasc,
    cascade_slice_add hcasc, r, t, hcasc, rfl, rfl⟩

lemma isBinomialCascade_unique {m k r t r' t' : ℕ}
    (h : IsBinomialCascade m k r t) (h' : IsBinomialCascade m k r' t') :
    r = r' ∧ t = t' := by
  obtain ⟨hr, ht, hk, hdisj⟩ := h
  obtain ⟨hr', ht', hk', hdisj'⟩ := h'

  have key : ∀ a b ta tb, a < b → b ≤ m + 1 → ta ≤ Nat.choose m a →
      (ta < Nat.choose m a ∨ a = m + 1) →
      binomPrefix m a + ta = binomPrefix m b + tb → False := by
    intro a b ta tb hab hbm hta hdisj_a hsum
    have h1 : binomPrefix m (a + 1) ≤ binomPrefix m b :=
      binomPrefix_mono m (Nat.succ_le_of_lt hab)
    rw [binomPrefix_succ] at h1
    rcases hdisj_a with hlt | heq
    · omega
    · omega
  have hrr : r = r' := by
    rcases lt_trichotomy r r' with hlt | heq | hgt
    · exact (key r r' t t' hlt hr' ht hdisj (hk.symm.trans hk')).elim
    · exact heq
    · exact (key r' r t' t hgt hr ht' hdisj' (hk'.symm.trans hk)).elim
  subst hrr
  exact ⟨rfl, by omega⟩

lemma cascadeSplit_unique {n k p q p' q' : ℕ}
    (h : CascadeSplit n k p q) (h' : CascadeSplit n k p' q') :
    p = p' ∧ q = q' := by
  obtain ⟨r, t, hbc, hp, hq⟩ := h
  obtain ⟨r', t', hbc', hp', hq'⟩ := h'
  obtain ⟨hrr, htt⟩ := isBinomialCascade_unique hbc hbc'
  subst hrr; subst htt
  exact ⟨hp.trans hp'.symm, hq.trans hq'.symm⟩

lemma card_filter_card_eq (n c : ℕ) :
    (Finset.univ.filter (fun w : Cube n => w.card = c)).card = Nat.choose n c := by
  rw [show (Finset.univ.filter (fun w : Cube n => w.card = c))
        = Finset.powersetCard c (Finset.univ : Finset (Fin n)) by
      ext w; simp [Finset.mem_powersetCard]]
  rw [Finset.card_powersetCard]; simp

lemma card_filter_card_lt (n c : ℕ) :
    (Finset.univ.filter (fun w : Cube n => w.card < c)).card = binomPrefix n c := by
  induction c with
  | zero => simp [binomPrefix_zero]
  | succ c ih =>
    have hsplit : (Finset.univ.filter (fun w : Cube n => w.card < c + 1))
        = (Finset.univ.filter (fun w : Cube n => w.card < c))
          ∪ (Finset.univ.filter (fun w : Cube n => w.card = c)) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    rw [hsplit, Finset.card_union_of_disjoint, ih, card_filter_card_eq, binomPrefix_succ]
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
    omega

lemma lowCard_eq_initSeg (n c : ℕ) :
    Finset.univ.filter (fun w : Cube n => w.card < c)
      = simplicialInitSeg n (binomPrefix n c) := by
  have hdc : ∀ x y, simplicialLe x y →
      y ∈ Finset.univ.filter (fun w : Cube n => w.card < c) →
      x ∈ Finset.univ.filter (fun w : Cube n => w.card < c) := by
    intro x y hxy hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have : x.card ≤ y.card := by rcases hxy with h | ⟨h, _⟩ <;> omega
    omega
  have h := downwardClosed_eq_initSeg hdc
  rw [card_filter_card_lt] at h
  exact h

lemma rank_lt_binomPrefix_iff {n c : ℕ} (w : Cube n) :
    rank w < binomPrefix n c ↔ w.card < c := by
  have h := lowCard_eq_initSeg n c
  have hmem : w ∈ Finset.univ.filter (fun w : Cube n => w.card < c)
      ↔ w ∈ simplicialInitSeg n (binomPrefix n c) := by rw [h]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, simplicialInitSeg] at hmem
  exact hmem.symm

lemma binomPrefix_card_le_rank {n : ℕ} (w : Cube n) :
    binomPrefix n w.card ≤ rank w := by
  by_contra hlt
  push Not at hlt
  exact absurd ((rank_lt_binomPrefix_iff w).mp hlt) (lt_irrefl _)

lemma rank_lt_binomPrefix_card_succ {n : ℕ} (w : Cube n) :
    rank w < binomPrefix n (w.card + 1) := by
  exact (rank_lt_binomPrefix_iff w).mpr (Nat.lt_succ_self _)

lemma cubeToNat_lt {n : ℕ} (u : Cube n) : cubeToNat u < 2 ^ n := by
  exact cubeToNat_lt_two_pow (fun i _ => i.isLt)

lemma simplicialLt_embed1_embed1 {n : ℕ} (u w : Cube n) :
    simplicialLt (embed1 u) (embed1 w) ↔ simplicialLt u w := by
  unfold simplicialLt simplicialLe
  rw [embed1_card, embed1_card, embed1_cubeToNat, embed1_cubeToNat]
  omega

lemma simplicialLt_embed0_embed1 {n : ℕ} (u w : Cube n) :
    simplicialLt (embed0 u) (embed1 w) ↔ u.card < w.card + 1 := by
  have h0 := cubeToNat_lt u
  unfold simplicialLt simplicialLe
  rw [embed0_card, embed1_card, embed0_cubeToNat, embed1_cubeToNat]
  omega

lemma rank_embed1 {n : ℕ} (w : Cube n) :
    rank (embed1 w) = rank w + binomPrefix n (w.card + 1) := by
  classical
  unfold rank
  have h_partition : Finset.univ.filter (fun v : Cube (n + 1) => simplicialLt v (embed1 w)) =
      (Finset.univ.filter (fun u : Cube n => simplicialLt (embed0 u) (embed1 w))).image embed0 ∪
      (Finset.univ.filter (fun u : Cube n => simplicialLt (embed1 u) (embed1 w))).image embed1 := by
    ext v
    simp [Finset.mem_image, Finset.mem_union]
    by_cases hv : Fin.last n ∈ v
    ·
      obtain ⟨u, hu⟩ : ∃ u : Cube n, v = embed1 u := by
        use Finset.univ.filter (fun i => Fin.castSucc i ∈ v)
        ext i; simp [embed1]
        induction i using Fin.lastCases <;> aesop
      grind
    ·
      obtain ⟨u, hu⟩ : ∃ u : Cube n, v = embed0 u := by
        use Finset.univ.filter (fun i => Fin.castSucc i ∈ v)
        ext i; simp [embed0]
        induction i using Fin.lastCases <;> aesop
      grind
  rw [h_partition, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective, Finset.card_image_of_injective]
    · rw [show (Finset.univ.filter fun u : Cube n => simplicialLt (embed0 u) (embed1 w)) =
          Finset.univ.filter fun u : Cube n => u.card < w.card + 1 from ?_,
        show (Finset.univ.filter fun u : Cube n => simplicialLt (embed1 u) (embed1 w)) =
          Finset.univ.filter fun u : Cube n => simplicialLt u w from ?_]
      · rw [add_comm, card_filter_card_lt]
      · ext u; simp [simplicialLt_embed1_embed1]
      · ext u; simp [simplicialLt_embed0_embed1]
    · intro x y; simp +decide only [embed1]
      intro h; ext i; replace h := Finset.ext_iff.mp h (Fin.castSucc i) ; aesop
    · intro x y; simp +decide only [embed0]
      exact fun h => Finset.image_injective (Fin.castSucc_injective _) h
  · norm_num [Finset.disjoint_left, embed0, embed1]
    intro a ha x hx H; replace H := Finset.ext_iff.mp H (Fin.last n) ; aesop

lemma slice1_eq_filter {n k : ℕ} :
    slice1 (simplicialInitSeg (n + 1) k)
      = Finset.univ.filter
          (fun w : Cube n => rank w + binomPrefix n (w.card + 1) < k) := by
  ext w
  simp only [slice1, Finset.mem_filter, Finset.mem_univ, true_and, simplicialInitSeg,
    rank_embed1]

lemma cascade_pred_iff {n r t c rho : ℕ}
    (ht : t ≤ Nat.choose (n + 1) r)
    (hlo : binomPrefix n c ≤ rho)
    (hhi : rho < binomPrefix n (c + 1)) :
    rho + binomPrefix n (c + 1) < binomPrefix (n + 1) r + t
      ↔ rho < binomPrefix n (r - 1) + min t (choosePred n r) := by
  by_cases hge : r ≤ c
  · constructor <;> intro <;>
      simp_all +decide only [choose_succ_dim, binomPrefix_succ, binomPrefix_pascal]
    · have := binomPrefix_pred_add_choosePred n r
      have := binomPrefix_mono n hge
      have := binomPrefix_mono n (by omega : r + 1 ≤ c + 1)
      norm_num [binomPrefix_succ n r, binomPrefix_succ n c] at *
      omega
    · rcases r with (_ | r) <;> simp_all +decide [binomPrefix_succ, choosePred]
      · linarith [show binomPrefix n 0 = 0 from by rfl]
      · have h_mono : binomPrefix n c ≥ binomPrefix n (r + 1) := by
          exact binomPrefix_mono n (by linarith)
        simp_all +decide [binomPrefix_succ]
        grind
  · rcases Nat.lt_or_ge c (r - 1) with h2 | h2 <;>
      simp_all +decide only [not_le, ge_iff_le, tsub_le_iff_right, add_comm]
    · rw [min_def]
      split_ifs <;> constructor <;> intros <;>
        linarith [binomPrefix_mono n (by omega : c + 1 ≤ r - 1),
          binomPrefix_mono n (by omega : r - 1 ≤ r), binomPrefix_pascal n r,
          binomPrefix_pred_add_choosePred n r, choose_succ_dim n r]
    · cases h2.eq_or_lt <;> first | linarith | simp_all +decide [Nat.choose_succ_succ, add_comm]
      simp_all +decide [binomPrefix_pascal, binomPrefix_succ, choosePred]
      grind

lemma slice1_card_eq_cascade {n k r t : ℕ} (h : IsBinomialCascade (n + 1) k r t) :
    (slice1 (simplicialInitSeg (n + 1) k)).card = cascadeSlice1Value n r t := by
  have ht : t ≤ Nat.choose (n + 1) r := h.2.1
  have hkeq : k = binomPrefix (n + 1) r + t := h.2.2.1
  have hset : slice1 (simplicialInitSeg (n + 1) k)
      = simplicialInitSeg n (cascadeSlice1Value n r t) := by
    rw [slice1_eq_filter]
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, simplicialInitSeg]
    rw [hkeq]
    have hlo := binomPrefix_card_le_rank w
    have hhi := rank_lt_binomPrefix_card_succ w
    have hiff := cascade_pred_iff (n := n) (r := r) (t := t)
      (c := w.card) (rho := rank w) ht hlo hhi
    simpa [cascadeSlice1Value] using hiff
  rw [hset, card_simplicialInitSeg, min_eq_left (cascadeSlice1Value_le h)]

lemma slice_card_eq_cascade {n k p q : ℕ} (h : CascadeSplit n k p q) :
    (slice0 (simplicialInitSeg (n + 1) k)).card = p ∧
    (slice1 (simplicialInitSeg (n + 1) k)).card = q := by
  obtain ⟨r, t, hcasc, hp, hq⟩ := h
  have hq' : (slice1 (simplicialInitSeg (n + 1) k)).card = q := by
    rw [slice1_card_eq_cascade hcasc, hq]
  refine ⟨?_, hq'⟩
  have hpq : p + q = k := by rw [hp, hq]; exact cascade_slice_add hcasc

  obtain ⟨_, ht, hkeq, _⟩ := hcasc
  have hk_le : k ≤ 2 ^ (n + 1) := by
    have h2 := binomPrefix_le_two_pow (n + 1) (r + 1)
    have h3 := binomPrefix_succ (n + 1) r
    omega
  have hcard : (simplicialInitSeg (n + 1) k).card = k := by
    rw [card_simplicialInitSeg, min_eq_left hk_le]
  have hadd := slice_card_add (simplicialInitSeg (n + 1) k)
  omega

lemma cascade_split_add {n k p q : ℕ} (h : CascadeSplit n k p q) : p + q = k := by
  obtain ⟨r, t, hcasc, hp, hq⟩ := h
  rw [hp, hq]
  exact cascade_slice_add hcasc

lemma cascade_q_le_p {n k p q : ℕ} (h : CascadeSplit n k p q) : q ≤ p := by
  obtain ⟨r, t, _, hp, hq⟩ := h
  have hadd := binomPrefix_pred_add_choosePred n r
  rw [hp, hq]
  unfold cascadeSlice0Value cascadeSlice1Value
  omega

lemma simplicialLt_embed1_embed0 {n : ℕ} (u w : Cube n) :
    simplicialLt (embed1 u) (embed0 w) ↔ u.card + 1 ≤ w.card := by
  have h0 := cubeToNat_lt w
  unfold simplicialLt simplicialLe
  rw [embed1_card, embed0_card, embed1_cubeToNat, embed0_cubeToNat]
  omega

lemma empty_mem_initSeg {n k : ℕ} (hk : 1 ≤ k) :
    (∅ : Cube n) ∈ simplicialInitSeg n k := by
  simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and]
  have hb : binomPrefix n 1 = 1 := by simp [binomPrefix_succ, binomPrefix_zero]
  have hr : rank (∅ : Cube n) < 1 := by
    have h := (rank_lt_binomPrefix_iff (n := n) (c := 1) (∅ : Cube n)).mpr (by simp)
    rwa [hb] at h
  omega

lemma cascade_p_le_H_q {n k p q : ℕ} (h : CascadeSplit n k p q) (hq : 1 ≤ q) :
    p ≤ H n q := by

  obtain ⟨h_slice0, h_slice1⟩ := slice_card_eq_cascade h

  have h_subset : slice0 (simplicialInitSeg (n + 1) k) ⊆
      neighborhood 1 (slice1 (simplicialInitSeg (n + 1) k)) := by
    intro x hx; by_cases hx' : x = ∅ <;> simp_all +decide only [mem_neighborhood_iff]
    · exact ⟨_, empty_mem_initSeg (by linarith) |> fun h => slice1_initSeg_eq ▸ h,
        by simp +decide [hDist]⟩
    · refine ⟨ gShift x, ?_, ?_ ⟩ <;>
        simp_all +decide only [slice0, slice1, Finset.mem_filter, Finset.mem_univ, true_and]
      ·

        have h_gShift_mem : simplicialLt (embed1 (gShift x)) (embed0 x) := by
          rw [simplicialLt_embed1_embed0]
          rw [card_gShift]
          exact Nat.succ_le_of_lt
            (Nat.sub_lt (Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hx')) zero_lt_one)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le (rank_strictMono h_gShift_mem) (Finset.mem_filter.mp hx |>.2.le)⟩
      · exact hDist_gShift_le x
  have h_card_subset : (neighborhood 1 (slice1 (simplicialInitSeg (n + 1) k))).card ≤ H n q := by
    rw [slice1_initSeg_eq, h_slice1]
    rfl
  exact h_slice0 ▸ le_trans (Finset.card_le_card h_subset) h_card_subset

lemma H_succ_cascade {n k p q : ℕ} (h : CascadeSplit n k p q) :
    H (n + 1) k = max (H n p) q + max (H n q) p := by
  obtain ⟨h0, h1⟩ := slice_card_eq_cascade h
  rw [H_succ_slice, h0, h1]

lemma cascadeSplit_one (n : ℕ) : CascadeSplit n 1 1 0 := by
  refine ⟨1, 0, ⟨by omega, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [Nat.choose]
  · simp [binomPrefix, Nat.choose]
  · exact Or.inl (by simp [Nat.choose])
  · simp [cascadeSlice0Value, binomPrefix, choosePred]
  · simp [cascadeSlice1Value, binomPrefix, choosePred]

lemma H_one (n : ℕ) : H n 1 = n + 1 := by
  induction n with
  | zero =>
      have h1 : 1 ≤ H 0 1 := H_ge_self 0 1 (by norm_num)
      have h2 : H 0 1 ≤ 2 ^ 0 := H_le_cube 0 1
      omega
  | succ n ih =>
      rw [H_succ_cascade (cascadeSplit_one n), H_zero, ih]
      simp

end BooleanIsoperimetry

/-! ### Macaulay -/
open scoped BigOperators

namespace BooleanIsoperimetry


lemma exists_rank_eq {n j : ℕ} (hj : j < 2 ^ n) : ∃ w : Cube n, rank w = j := by
  have hmem : j ∈ Finset.image (@rank n) Finset.univ := by
    rw [rank_image_eq]; exact Finset.mem_range.mpr hj
  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
  exact ⟨w, hw⟩

lemma canonical_boundaryCost_eq_H_add
    {n k p q : ℕ} (hp : p ≤ 2 ^ n) (_hq : q ≤ 2 ^ n) (hq_pos : 1 ≤ q)
    (h_casc : CascadeSplit n k p q) :
    max (H n p) q + max (H n q) p = H n p + H n q := by
  have h1 : q ≤ p := cascade_q_le_p h_casc
  have h2 : p ≤ H n p := H_ge_self n p hp
  have h3 : q ≤ H n p := le_trans h1 h2
  have h4 : p ≤ H n q := cascade_p_le_H_q h_casc hq_pos
  have max1 : max (H n p) q = H n p := max_eq_left h3
  have max2 : max (H n q) p = H n q := max_eq_left h4
  rw [max1, max2]

lemma boundaryCost_comm (n a b : ℕ) :
    max (H n a) b + max (H n b) a =
    max (H n b) a + max (H n a) b := by
  omega

lemma boundaryCost_eq_case_le
    {n a b : ℕ} (ha : a ≤ 2 ^ n) (hb_le_a : b ≤ a) (hcase : a ≤ H n b) :
    max (H n a) b + max (H n b) a = H n a + H n b := by
  have h1 : a ≤ H n a := H_ge_self n a ha
  have h2 : b ≤ H n a := le_trans hb_le_a h1
  have max1 : max (H n a) b = H n a := max_eq_left h2
  have max2 : max (H n b) a = H n b := max_eq_left hcase
  rw [max1, max2]

lemma boundaryCost_eq_case_gt
    {n a b : ℕ} (ha : a ≤ 2 ^ n) (hb_le_a : b ≤ a) (hcase : H n b < a) :
    max (H n a) b + max (H n b) a = H n a + a := by
  have h1 : a ≤ H n a := H_ge_self n a ha
  have h2 : b ≤ H n a := le_trans hb_le_a h1
  have max1 : max (H n a) b = H n a := max_eq_left h2
  have max2 : max (H n b) a = a := max_eq_right (le_of_lt hcase)
  rw [max1, max2]

lemma harper_bc_min_q_zero_core (n : ℕ) {a b p : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hp : p ≤ 2 ^ n)
    (hb_le_a : b ≤ a)
    (hpq : p = a + b) (hcasc : CascadeSplit n (a + b) p 0) :
    H n p + p ≤ max (H n a) b + max (H n b) a := by
  rcases hcasc with ⟨ r, t, hr, rfl, ht ⟩;
  rcases r with ( _ | r ) <;>
    simp +arith +decide only [cascadeSlice1Value, zero_tsub, add_tsub_cancel_right] at ht ⊢;
  · cases hr; norm_num [ binomPrefix, choosePred ] at *;
    aesop;
  · rcases r with ( _ | r ) <;>
    simp +arith +decide only [binomPrefix_succ, choosePred, zero_add] at ht ⊢;
    · rcases t with ( _ | _ | t ) <;>
      simp +arith +decide only [binomPrefix_zero, ↓reduceIte, tsub_self,
        Nat.choose_zero_right, zero_le, inf_of_le_left, add_zero, zero_add,
        zero_ne_one, le_add_iff_nonneg_left, inf_of_le_right] at ht ⊢;
      simp +arith +decide only [cascadeSlice0Value, binomPrefix, zero_add,
        Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, zero_tsub,
        add_zero, Order.add_one_le_iff] at hpq ⊢;
      rcases a with ( _ | _ | a ) <;> rcases b with ( _ | _ | b ) <;> simp +arith +decide at *;
    · rw [ eq_comm ] at ht; simp_all +arith +decide [ binomPrefix ];
      grind +suggestions

lemma cascade_max_eq_right {n x x0 x1 : ℕ} (hx : CascadeSplit n x x0 x1) :
    max (H n x1) x0 = if 1 ≤ x1 then H n x1 else x0 := by
  split_ifs with h
  · apply max_eq_left
    exact cascade_p_le_H_q hx h
  · have h0 : x1 = 0 := by omega
    subst h0
    rw [H_zero]
    exact max_eq_right (Nat.zero_le _)

lemma H_succ_cascade_expand {n x x0 x1 : ℕ} (hx : CascadeSplit n x x0 x1) (hx0 : x0 ≤ 2 ^ n) :
    max (H n x0) x1 + max (H n x1) x0 = H n x0 + if 1 ≤ x1 then H n x1 else x0 := by
  have h1 : max (H n x0) x1 = H n x0 := by
    apply max_eq_left
    exact le_trans (cascade_q_le_p hx) (H_ge_self n x0 hx0)
  rw [h1, cascade_max_eq_right hx]

lemma cascade_p_le {n k p q : ℕ} (h : CascadeSplit n k p q) : p ≤ 2 ^ n := by
  obtain ⟨r, t, ht, h1, h2⟩ := h
  exact h1 ▸ cascadeSlice0Value_le ht

lemma cascade_q_le {n k p q : ℕ} (h : CascadeSplit n k p q) : q ≤ 2 ^ n := by
  obtain ⟨r, t, ht, h1, h2⟩ := h
  exact h2 ▸ cascadeSlice1Value_le ht

lemma harper_extremal_step_nested_q_zero (n : ℕ)
    (_ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_zero : q = 0)
    (_hp0 : p0 ≤ 2 ^ n) (_hp1 : p1 ≤ 2 ^ n)
    (_hq0 : q0 ≤ 2 ^ n) (_hq1 : q1 ≤ 2 ^ n)
    (_ha0 : a0 ≤ 2 ^ n) (_ha1 : a1 ≤ 2 ^ n)
    (_hb0 : b0 ≤ 2 ^ n) (_hb1 : b1 ≤ 2 ^ n)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    max (max (H n p0) p1 + max (H n p1) p0) q +
    max (max (H n q0) q1 + max (H n q1) q0) p ≤
    max (max (H n a0) a1 + max (H n a1) a0) b +
    max (max (H n b0) b1 + max (H n b1) b0) a := by
  subst q
  have hp : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have hpq : p = a + b := by
    have hsum := cascade_split_add hcasc
    omega
  rw [← H_succ_cascade hp_split, ← H_succ_cascade hq_split,
      ← H_succ_cascade ha_split, ← H_succ_cascade hb_split]
  simp only [H_zero, Nat.max_zero, Nat.zero_max]
  by_cases hba : b ≤ a
  · exact harper_bc_min_q_zero_core (n + 1) ha hb hp hba hpq hcasc
  · have hab : a ≤ b := le_of_not_ge hba
    have hcasc_comm : CascadeSplit (n + 1) (b + a) p 0 := by
      simpa [Nat.add_comm] using hcasc
    have hpq_comm : p = b + a := by omega
    have h := harper_bc_min_q_zero_core (n + 1) hb ha hp hab hpq_comm hcasc_comm
    rwa [boundaryCost_comm (n + 1) a b]

lemma one_le_binomPrefix_succ (n r : ℕ) : 1 ≤ binomPrefix n (r + 1) := by
  induction r with
  | zero => simp [binomPrefix_succ, binomPrefix_zero]
  | succ r ih =>
      exact le_trans ih (binomPrefix_mono n (Nat.succ_le_succ (Nat.le_succ r)))

def cappedPrefixMass (n k l : ℕ) : ℕ :=
  min k (binomPrefix n l)

def splitPrefixMass (n a b l : ℕ) : ℕ :=
  cappedPrefixMass n a (l + 1) + cappedPrefixMass n b l

def CascadeInterleaves (n p q a b : ℕ) : Prop :=
  CascadeSplit n (a + b) p q ∧
  ∀ l, splitPrefixMass n a b l ≤ splitPrefixMass n p q l

lemma splitPrefixMass_le_min (n a b l : ℕ) :
    splitPrefixMass n a b l ≤
      min (a + b) (binomPrefix n (l + 1) + binomPrefix n l) := by
  unfold splitPrefixMass cappedPrefixMass
  omega

lemma cascade_splitPrefixMass_eq {n k p q : ℕ} (h : CascadeSplit n k p q) (l : ℕ) :
    splitPrefixMass n p q l =
      min k (binomPrefix n (l + 1) + binomPrefix n l) := by
  rcases h with ⟨r, t, hCascade, hp, hq⟩
  have hBr : binomPrefix n (r - 1) + choosePred n r = binomPrefix n r :=
    binomPrefix_pred_add_choosePred n r
  have hCr1 : binomPrefix n (r + 1) = binomPrefix n r + Nat.choose n r := by
    exact binomPrefix_succ n r
  generalize_proofs at *
  obtain ⟨hr, ht, hk, h⟩ := hCascade
  generalize_proofs at *
  have htC : t ≤ Nat.choose n r + choosePred n r := by
    exact ht.trans (by rw [choose_succ_dim])
  generalize_proofs at *
  rcases lt_trichotomy l r with (hl | rfl | hr) <;>
    simp_all +decide only [splitPrefixMass, cascadeSlice0Value, cascadeSlice1Value]
  · unfold cappedPrefixMass
    simp +decide only [binomPrefix_pascal]
    rw [min_eq_right, min_eq_right, min_eq_right]
    · exact le_add_of_le_of_nonneg
        (add_le_add (binomPrefix_mono _ (by omega)) (binomPrefix_mono _ (by omega)))
        (Nat.zero_le _)
    · exact le_add_of_le_of_nonneg (binomPrefix_mono _ (Nat.le_sub_one_of_lt hl))
        (Nat.zero_le _)
    · exact le_add_right (binomPrefix_mono _ (by linarith))
  · rcases l with (_ | l)
    · unfold cappedPrefixMass
      simp only [binomPrefix_pascal]
      omega
    · unfold cappedPrefixMass
      simp only [binomPrefix_pascal]
      omega
  · have h_binomPrefix_ge :
        binomPrefix n (l + 1) ≥ binomPrefix n (r + 1) ∧
          binomPrefix n l ≥ binomPrefix n r := by
      exact ⟨binomPrefix_mono _ (by linarith), binomPrefix_mono _ (by linarith)⟩
    generalize_proofs at *
    unfold cappedPrefixMass
    simp_all +decide only [binomPrefix_pascal, ge_iff_le]
    grind

lemma canonicalSplit_interleaves
    {n a b p q : ℕ} (_ha : a ≤ 2 ^ n) (_hb : b ≤ 2 ^ n)
    (h_casc : CascadeSplit n (a + b) p q) :
    CascadeInterleaves n p q a b := by
  refine ⟨h_casc, fun l => ?_⟩
  have hub := splitPrefixMass_le_min n a b l
  have heq := cascade_splitPrefixMass_eq h_casc l
  rw [heq]
  exact hub

lemma cappedPrefixMass_succ_of_cascadeSplit
    {n k k0 k1 : ℕ} (hk : CascadeSplit n k k0 k1) (l : ℕ) :
    cappedPrefixMass (n + 1) k (l + 1)
      = cappedPrefixMass n k0 (l + 1) + cappedPrefixMass n k1 l := by
  unfold cappedPrefixMass
  have h_pascal : binomPrefix (n + 1) (l + 1) = binomPrefix n (l + 1) + binomPrefix n l := by
    have h := binomPrefix_pascal n (l + 1)
    rw [Nat.add_sub_cancel] at h
    exact h
  rw [h_pascal]
  have h_eq := cascade_splitPrefixMass_eq hk l
  unfold splitPrefixMass at h_eq
  exact h_eq.symm

lemma splitPrefixMass_succ_of_cascadeSplits
    (ha : CascadeSplit n a a0 a1) (hb : CascadeSplit n b b0 b1) (l : ℕ) :
    splitPrefixMass (n + 1) a b (l + 1)
      = splitPrefixMass n a0 b0 (l + 1) + splitPrefixMass n a1 b1 l := by
  unfold splitPrefixMass
  rw [cappedPrefixMass_succ_of_cascadeSplit ha, cappedPrefixMass_succ_of_cascadeSplit hb]
  omega

lemma CascadeInterleaves.lower_succ
    {n a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (h_inter : CascadeInterleaves (n + 1) p q a b)
    (hp : CascadeSplit n p p0 p1) (hq : CascadeSplit n q q0 q1)
    (ha : CascadeSplit n a a0 a1) (hb : CascadeSplit n b b0 b1) :
    ∀ l, splitPrefixMass n a0 b0 (l + 1) + splitPrefixMass n a1 b1 l
        ≤ splitPrefixMass n p0 q0 (l + 1) + splitPrefixMass n p1 q1 l := by
  intro l
  have h_ineq := h_inter.2 (l + 1)
  rw [splitPrefixMass_succ_of_cascadeSplits ha hb] at h_ineq
  rw [splitPrefixMass_succ_of_cascadeSplits hp hq] at h_ineq
  exact h_ineq

end BooleanIsoperimetry

/-! ### KruskalKatona -/
open scoped BigOperators
open scoped FinsetFamily
open Finset
open Finset.Colex

namespace BooleanIsoperimetry


noncomputable def layerInitSeg (N r t : ℕ) : Finset (Cube N) :=
  (simplicialInitSeg N (binomPrefix N r + t)).filter (fun x => x.card = r)

noncomputable def upperLayerShadow (N r : ℕ) (A : Finset (Cube N)) : Finset (Cube N) :=
  (Finset.upShadow A).filter (fun x => x.card = r + 1)

lemma binomPrefix_eq_card_lt (N r : ℕ) :
    binomPrefix N r = (Finset.univ.filter (fun (x : Cube N) => x.card < r)).card := by
  unfold binomPrefix
  have h_disj : (Finset.univ.filter (fun (x : Cube N) => x.card < r)) =
      Finset.biUnion (Finset.range r) (fun i => Finset.powersetCard i Finset.univ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨fun h => ⟨x.card, h, ⟨Finset.subset_univ x, rfl⟩⟩, fun ⟨i, hi, hpow⟩ => hpow.2 ▸ hi⟩
  rw [h_disj]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i hi j hj hneq
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [Finset.mem_powersetCard] at hx hy
    omega

lemma mem_layerInitSeg_iff {N r t : ℕ} {x : Cube N} :
    x ∈ layerInitSeg N r t ↔ x.card = r ∧ rank x < binomPrefix N r + t := by
  simp [layerInitSeg, simplicialInitSeg]
  tauto

lemma layerInitSeg_card {N r t : ℕ} (ht : t ≤ Nat.choose N r) :
    (layerInitSeg N r t).card = t := by
  have hmem : ∀ x : Cube N,
      x ∈ layerInitSeg N r t ↔
        binomPrefix N r ≤ rank x ∧ rank x < binomPrefix N r + t := by
    intro x
    rw [mem_layerInitSeg_iff]
    constructor
    · rintro ⟨hcard, hrank⟩
      exact ⟨by simpa [hcard] using binomPrefix_card_le_rank x, hrank⟩
    · rintro ⟨hlo, hhi⟩
      have hlt_succ : rank x < binomPrefix N (r + 1) := by
        have hs : binomPrefix N r + t ≤ binomPrefix N (r + 1) := by
          rw [binomPrefix_succ]
          exact Nat.add_le_add_left ht _
        exact lt_of_lt_of_le hhi hs
      have hcard_lt_succ : x.card < r + 1 :=
        (rank_lt_binomPrefix_iff (n := N) (c := r + 1) x).mp hlt_succ
      have hnot_lt : ¬ x.card < r := by
        intro hxlt
        have hrank_lt : rank x < binomPrefix N r :=
          (rank_lt_binomPrefix_iff (n := N) (c := r) x).mpr hxlt
        exact not_lt_of_ge hlo hrank_lt
      exact ⟨by omega, hhi⟩
  have himage : Finset.image rank (layerInitSeg N r t)
      = Finset.Ico (binomPrefix N r) (binomPrefix N r + t) := by
    ext j
    constructor
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
      exact Finset.mem_Ico.mpr ((hmem x).mp hx)
    · intro hj
      have hj' := Finset.mem_Ico.mp hj
      have hj_two : j < 2 ^ N := by
        have htop : binomPrefix N r + t ≤ binomPrefix N (r + 1) := by
          rw [binomPrefix_succ]
          exact Nat.add_le_add_left ht _
        exact lt_of_lt_of_le (lt_of_lt_of_le hj'.2 htop) (binomPrefix_le_two_pow N (r + 1))
      obtain ⟨x, hxrank⟩ := exists_rank_eq hj_two
      refine Finset.mem_image.mpr ⟨x, ?_, hxrank⟩
      exact (hmem x).mpr (by simpa [hxrank] using hj')
  rw [← Finset.card_image_of_injective _ rank_injective, himage]
  simp

lemma mem_layerInitSeg_iff_rank {N r t : ℕ} {x : Cube N} :
    x ∈ layerInitSeg N r t ↔
      x.card = r ∧ binomPrefix N r ≤ rank x ∧ rank x < binomPrefix N r + t := by
  simp only [layerInitSeg, simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hrank, hcard⟩
    exact ⟨hcard, by simpa [hcard] using binomPrefix_card_le_rank x, hrank⟩
  · rintro ⟨hcard, hrank⟩
    exact ⟨hrank.2, hcard⟩

lemma simplicialInitSeg_decomp {N r t : ℕ} (ht : t ≤ Nat.choose N r) :
    simplicialInitSeg N (binomPrefix N r + t) =
    (simplicialInitSeg N (binomPrefix N r)) ∪ layerInitSeg N r t := by
  ext x
  simp only [Finset.mem_union, mem_layerInitSeg_iff_rank, simplicialInitSeg, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hrank
    have h_card_le : x.card ≤ r := by
      by_contra! hgt
      have h_rank_ge : binomPrefix N (r + 1) ≤ rank x := by
        have h1 : ¬(x.card < r + 1) := by omega
        have h2 : ¬(rank x < binomPrefix N (r + 1)) :=
          mt (rank_lt_binomPrefix_iff (n := N) (c := r + 1) x).mp h1
        omega
      have h_rank_lt : binomPrefix N r + t ≤ binomPrefix N (r + 1) := by
        have h_eq : binomPrefix N r + Nat.choose N r = binomPrefix N (r + 1) :=
          (binomPrefix_succ N r).symm
        omega
      omega
    rcases lt_or_eq_of_le h_card_le with hlt | heq
    · left
      have h_rank_lt : rank x < binomPrefix N r :=
        (rank_lt_binomPrefix_iff (n := N) (c := r) x).mpr hlt
      exact h_rank_lt
    · right
      exact ⟨heq, by simpa [heq] using binomPrefix_card_le_rank x, hrank⟩
  · rintro (hlt | ⟨heq, _, hrank⟩)
    · omega
    · exact hrank

lemma upShadow_eq_upperLayerShadow_of_uniform {N r : ℕ} {A : Finset (Cube N)}
    (hA : ∀ x ∈ A, x.card = r) :
    Finset.upShadow A = upperLayerShadow N r A := by
  ext y
  simp only [upperLayerShadow, Finset.mem_filter]
  constructor
  · intro hy
    refine ⟨hy, ?_⟩
    rw [Finset.mem_upShadow_iff_exists_mem_card_add_one] at hy
    rcases hy with ⟨x, hxA, _hxy, hcard⟩
    rw [hA x hxA] at hcard
    exact hcard
  · exact And.left

lemma upperLayerShadow_card_eq_shadow_compls {N r : ℕ} {A : Finset (Cube N)}
    (hA : ∀ x ∈ A, x.card = r) :
    (upperLayerShadow N r A).card = (Finset.shadow Aᶜˢ).card := by
  rw [← upShadow_eq_upperLayerShadow_of_uniform hA]
  rw [Finset.shadow_compls, Finset.card_compls]

lemma layerInitSeg_uniform {N r t : ℕ} :
    ∀ x ∈ layerInitSeg N r t, x.card = r := by
  intro x hx
  simp only [layerInitSeg, Finset.mem_filter] at hx
  exact hx.2

lemma card_le_choose_of_uniform {N r : ℕ} {A : Finset (Cube N)}
    (hA : ∀ x ∈ A, x.card = r) :
    A.card ≤ Nat.choose N r := by
  have hsub : A ⊆ Finset.univ.filter (fun x : Cube N => x.card = r) := by
    intro x hx
    simp [hA x hx]
  refine (Finset.card_mono hsub).trans_eq ?_
  rw [show Finset.univ.filter (fun x : Cube N => x.card = r) =
      Finset.powersetCard r (Finset.univ : Finset (Fin N)) by
    ext x
    simp [Finset.mem_powersetCard]]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma cubeToNat_add_compl {N : ℕ} (A : Finset (Fin N)) :
    cubeToNat A + cubeToNat Aᶜ = cubeToNat (Finset.univ : Cube N) := by
  unfold cubeToNat
  exact sum_add_sum_compl A (fun (i:Fin N) => 2^(i:ℕ))

lemma cubeToNat_compl_lt_cubeToNat_compl {N : ℕ} {A B : Finset (Fin N)} :
    cubeToNat Aᶜ < cubeToNat Bᶜ ↔ cubeToNat B < cubeToNat A := by
  have hA := cubeToNat_add_compl A
  have hB := cubeToNat_add_compl B
  omega

lemma toColex_lt_iff_cubeToNat_lt {N : ℕ} {A B : Finset (Fin N)} :
    toColex A < toColex B ↔ cubeToNat A < cubeToNat B := by
  have h_image_A : cubeToNat A = ∑ i ∈ A.image (fun i : Fin N => (i:ℕ)), 2^i := by
    unfold cubeToNat
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact Fin.val_injective hxy
  have h_image_B : cubeToNat B = ∑ i ∈ B.image (fun i : Fin N => (i:ℕ)), 2^i := by
    unfold cubeToNat
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact Fin.val_injective hxy
  rw [h_image_A, h_image_B]
  rw [Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (by norm_num)]
  rw [Finset.Colex.toColex_image_lt_toColex_image]
  · intro x y hxy; exact hxy

lemma toColex_compl_lt_toColex_compl {N : ℕ} {A B : Finset (Fin N)} :
    toColex Aᶜ < toColex Bᶜ ↔ toColex B < toColex A := by
  rw [toColex_lt_iff_cubeToNat_lt, toColex_lt_iff_cubeToNat_lt]
  exact cubeToNat_compl_lt_cubeToNat_compl

lemma layerInitSeg_compls_isInitSeg {N r t : ℕ} (_ : t ≤ Nat.choose N r) :
    Finset.Colex.IsInitSeg (layerInitSeg N r t)ᶜˢ (N - r) := by
  unfold Finset.Colex.IsInitSeg
  constructor
  · intro x hx
    simp only [mem_coe, mem_compls, mem_layerInitSeg_iff] at hx
    have h_card := hx.1
    have h1 : x.card + xᶜ.card = Fintype.card (Fin N) := Finset.card_add_card_compl x
    rw [Fintype.card_fin, h_card] at h1
    have h2 := Finset.card_le_univ xᶜ
    rw [Fintype.card_fin, h_card] at h2
    omega
  · rintro s u hs ⟨hlt, hcard⟩
    simp only [mem_compls, mem_layerInitSeg_iff] at hs ⊢
    have h_s_card : sᶜ.card = r := hs.1
    have hrN : r ≤ N := by
      have := Finset.card_le_univ sᶜ
      rw [Fintype.card_fin, h_s_card] at this
      exact this
    have h1 : u.card + uᶜ.card = Fintype.card (Fin N) := Finset.card_add_card_compl u
    rw [Fintype.card_fin, hcard] at h1
    have hu_card_c : uᶜ.card = r := by omega
    refine ⟨hu_card_c, ?_⟩
    have hlt_colex : toColex u < toColex s := hlt
    have h_colex_c : toColex sᶜ < toColex uᶜ := toColex_compl_lt_toColex_compl.mpr hlt_colex
    have h_c_lt : cubeToNat sᶜ < cubeToNat uᶜ := toColex_lt_iff_cubeToNat_lt.mp h_colex_c
    have h_simp : simplicialLt uᶜ sᶜ := by
      unfold simplicialLt simplicialLe
      have hc : uᶜ.card = sᶜ.card := by omega
      refine ⟨Or.inr ⟨hc, by omega⟩, ?_⟩
      rintro (h2 | ⟨h3, h4⟩)
      · omega
      · omega
    have h_rank : rank uᶜ < rank sᶜ := rank_strictMono h_simp
    omega

theorem upperLayerShadow_min {N r : ℕ} {A : Finset (Cube N)}
    (hA : ∀ x ∈ A, x.card = r) :
    (upperLayerShadow N r (layerInitSeg N r A.card)).card ≤
      (upperLayerShadow N r A).card := by
  rw [upperLayerShadow_card_eq_shadow_compls layerInitSeg_uniform,
      upperLayerShadow_card_eq_shadow_compls hA]
  refine Finset.kruskal_katona (r := N - r) ?hA ?hcard ?hinit
  · intro x hx
    change x ∈ Aᶜˢ at hx
    rw [Finset.mem_compls] at hx
    rw [← compl_compl x, Finset.card_compl, hA xᶜ hx, Fintype.card_fin]
  · rw [Finset.card_compls, Finset.card_compls,
      layerInitSeg_card (card_le_choose_of_uniform hA)]
  · exact layerInitSeg_compls_isInitSeg (N := N) (r := r) (t := A.card)
      (card_le_choose_of_uniform hA)

end BooleanIsoperimetry

/-! ### SimplicialCompression -/
open scoped BigOperators
open Finset

namespace BooleanIsoperimetry


def IsCoordinateDown {N : ℕ} (i : Fin N) (B B' : Finset (Cube N)) : Prop :=
  B'.card = B.card ∧
  ∀ x, x ∈ B' ↔ (x ∈ B ∧ (i ∉ x ∨ x.erase i ∈ B)) ∨ (i ∉ x ∧ x ∉ B ∧ insert i x ∈ B)

noncomputable def coordinateDown {N : ℕ} (i : Fin N) (A : Finset (Cube N)) : Finset (Cube N) :=
  let A_kept := A.filter (fun x => i ∉ x ∨ erase x i ∈ A)
  let A_moved := (A.filter (fun x => i ∈ x ∧ erase x i ∉ A)).image (fun x => erase x i)
  A_kept ∪ A_moved

lemma coordinateDown_spec {N : ℕ} (i : Fin N) (A : Finset (Cube N)) :
    IsCoordinateDown i A (coordinateDown i A) := by
  unfold IsCoordinateDown coordinateDown
  constructor
  · let A_kept := A.filter (fun x => i ∉ x ∨ erase x i ∈ A)
    let A_tomove := A.filter (fun x => i ∈ x ∧ erase x i ∉ A)
    have h_disj1 : Disjoint A_kept A_tomove := by
      rw [disjoint_iff_ne]
      intro x hx y hy hxy
      rw [mem_filter] at hx hy
      subst hxy
      rcases hx.2 with h1 | h2
      · exact h1 hy.2.1
      · exact hy.2.2 h2
    have h_union : A_kept ∪ A_tomove = A := by
      ext x
      simp only [mem_union]
      by_cases h1 : i ∈ x
      · by_cases h2 : erase x i ∈ A
        · aesop
        · aesop
      · aesop
    have h_inj : Set.InjOn (fun x => erase x i) (A_tomove : Set (Cube N)) := by
      intro x hx y hy eq
      rw [mem_coe, mem_filter] at hx hy
      have eq2 := congrArg (fun z => insert i z) eq
      simp only [insert_erase hx.2.1, insert_erase hy.2.1] at eq2
      exact eq2
    have h_card1 : (A_tomove.image (fun x => erase x i)).card = A_tomove.card :=
      card_image_of_injOn h_inj
    have h_disj2 : Disjoint A_kept (A_tomove.image (fun x => erase x i)) := by
      rw [disjoint_iff_ne]
      intro x hx y hy hxy
      rw [mem_filter] at hx
      rw [mem_image] at hy
      rcases hy with ⟨z, hz, rfl⟩
      subst hxy
      rw [mem_filter] at hz
      exact hz.2.2 hx.1
    rw [card_union_of_disjoint h_disj2, h_card1, ←card_union_of_disjoint h_disj1, h_union]
  · intro x
    simp only [mem_union, mem_image, mem_filter]
    constructor
    · rintro (⟨hxA, hxcond⟩ | ⟨y, ⟨hyA, hycond1, hycond2⟩, rfl⟩)
      · left; exact ⟨hxA, hxcond⟩
      · right
        exact ⟨by simp, hycond2, by rwa [insert_erase hycond1]⟩
    · rintro (⟨hxA, hxcond⟩ | ⟨hxi, hxA, hyA⟩)
      · left; exact ⟨hxA, hxcond⟩
      · right
        refine ⟨insert i x, ⟨hyA, by simp, ?_⟩, erase_insert hxi⟩
        · rwa [erase_insert hxi]

lemma IsCoordinateDown_unique {N : ℕ} {i : Fin N} {A A' A'' : Finset (Cube N)}
    (h1 : IsCoordinateDown i A A') (h2 : IsCoordinateDown i A A'') : A' = A'' := by
  ext x
  rw [h1.2, h2.2]

lemma coordinateDown_eq {N : ℕ} {i : Fin N} {A A' : Finset (Cube N)}
    (hA : IsCoordinateDown i A A') : A' = coordinateDown i A :=
  IsCoordinateDown_unique hA (coordinateDown_spec i A)

lemma mem_coordinateDown_iff {N : ℕ} (i : Fin N) (A : Finset (Cube N)) (x : Cube N) :
    x ∈ coordinateDown i A ↔
      (x ∈ A ∧ (i ∉ x ∨ x.erase i ∈ A)) ∨ (i ∉ x ∧ x ∉ A ∧ insert i x ∈ A) :=
  (coordinateDown_spec i A).2 x

lemma coordinateDown_mem_of_mem {N : ℕ} (i : Fin N) (B : Finset (Cube N)) (x : Cube N)
    (hix : i ∈ x) : x ∈ coordinateDown i B ↔ x ∈ B ∧ x.erase i ∈ B := by
  rw [mem_coordinateDown_iff]; simp [hix]

lemma coordinateDown_mem_of_not_mem {N : ℕ} (i : Fin N) (B : Finset (Cube N)) (x : Cube N)
    (hix : i ∉ x) : x ∈ coordinateDown i B ↔ x ∈ B ∨ insert i x ∈ B := by
  rw [mem_coordinateDown_iff]; simp [hix]; tauto

lemma hDist_self_le_one {N : ℕ} (x : Cube N) : hDist x x ≤ 1 := by
  unfold hDist; simp [symmDiff_self]

lemma hDist_erase_le_hDist {N : ℕ} (i : Fin N) (x y : Cube N) (h : hDist x y ≤ 1) :
    hDist (x.erase i) (y.erase i) ≤ 1 := by
  unfold hDist at h ⊢
  have : symmDiff (x.erase i) (y.erase i) ⊆ symmDiff x y := by
    intro j hj
    simp only [mem_symmDiff, mem_erase] at hj ⊢
    tauto
  exact le_trans (card_le_card this) h

lemma hDist_insert_le_hDist {N : ℕ} (i : Fin N) (x y : Cube N) (h : hDist x y ≤ 1) :
    hDist (insert i x) (insert i y) ≤ 1 := by
  unfold hDist at h ⊢
  have : symmDiff (insert i x) (insert i y) ⊆ symmDiff x y := by
    intro j hj
    simp only [mem_symmDiff, mem_insert] at hj ⊢
    tauto
  exact le_trans (card_le_card this) h

lemma hDist_erase_self_le_one {N : ℕ} (i : Fin N) (x : Cube N) : hDist (x.erase i) x ≤ 1 := by
  unfold hDist
  have : symmDiff (x.erase i) x ⊆ {i} := by
    intro j hj
    simp only [mem_symmDiff, mem_erase] at hj
    rw [mem_singleton]; tauto
  have hcard : (symmDiff (x.erase i) x).card ≤ ({i} : Finset (Fin N)).card := card_le_card this
  rwa [card_singleton] at hcard

lemma hDist_self_erase_le_one {N : ℕ} (i : Fin N) (x : Cube N) : hDist x (x.erase i) ≤ 1 := by
  unfold hDist
  have : symmDiff x (x.erase i) ⊆ {i} := by
    intro j hj
    simp only [mem_symmDiff, mem_erase] at hj
    rw [mem_singleton]; tauto
  have hcard : (symmDiff x (x.erase i)).card ≤ ({i} : Finset (Fin N)).card := card_le_card this
  rwa [card_singleton] at hcard

lemma eq_erase_of_hDist_le_one_of_mem_of_not_mem {N : ℕ} {x y : Cube N} {i : Fin N}
    (h : hDist x y ≤ 1) (hix : i ∈ x) (hiy : i ∉ y) : y = x.erase i := by
  unfold hDist at h
  have hi : i ∈ symmDiff x y := by rw [mem_symmDiff]; tauto
  have heq : symmDiff x y = {i} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
    by_contra h_ne
    have h_sub : {i, j} ⊆ symmDiff x y := by
      intro k hk
      rw [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hi
      · exact hj
    have h_card : 2 ≤ (symmDiff x y).card := by
      have : ({i, j} : Finset (Fin N)).card = 2 := card_pair (ne_comm.mp h_ne)
      rw [← this]; exact card_le_card h_sub
    omega
  ext j
  by_cases hj : j = i
  · subst hj; simp [hix, hiy]
  · have hdiff : j ∉ symmDiff x y := by
      rw [heq]; exact fun h => hj (mem_singleton.mp h)
    simp only [mem_symmDiff] at hdiff
    have : j ∈ y ↔ j ∈ x := by tauto
    simp [hj, this]

lemma neighborhood_coordinateDown_subset {N : ℕ} {i : Fin N} {A : Finset (Cube N)} :
    neighborhood 1 (coordinateDown i A) ⊆ coordinateDown i (neighborhood 1 A) := by
  intro y hy
  rw [mem_neighborhood_iff] at hy
  rcases hy with ⟨x, hx, hdist⟩
  by_cases hiy : i ∉ y
  · rw [coordinateDown_mem_of_not_mem i _ y hiy]
    by_cases hix : i ∉ x
    · rw [coordinateDown_mem_of_not_mem i A x hix] at hx
      rcases hx with hxB | hx_insert
      · exact Or.inl (mem_neighborhood_iff.mpr ⟨x, hxB, hdist⟩)
      · exact Or.inr (mem_neighborhood_iff.mpr
          ⟨insert i x, hx_insert, hDist_insert_le_hDist i x y hdist⟩)
    · rw [coordinateDown_mem_of_mem i A x (by rwa [not_not] at hix)] at hx
      have hxy : y = x.erase i :=
        eq_erase_of_hDist_le_one_of_mem_of_not_mem hdist (by rwa [not_not] at hix) hiy
      subst hxy
      exact Or.inl (mem_neighborhood_iff.mpr ⟨x.erase i, hx.2, hDist_self_le_one (x.erase i)⟩)
  · rw [coordinateDown_mem_of_mem i _ y (by rwa [not_not] at hiy)]
    by_cases hix : i ∉ x
    · have hdist2 : hDist y x ≤ 1 := by unfold hDist at hdist ⊢; rw [symmDiff_comm]; exact hdist
      have hyx : x = y.erase i :=
        eq_erase_of_hDist_le_one_of_mem_of_not_mem hdist2 (by rwa [not_not] at hiy) hix
      subst hyx
      rw [coordinateDown_mem_of_not_mem i A _ (by simp)] at hx
      rcases hx with hxB | hx_insert
      · exact ⟨mem_neighborhood_iff.mpr ⟨y.erase i, hxB, hDist_erase_self_le_one i y⟩,
               mem_neighborhood_iff.mpr ⟨y.erase i, hxB, hDist_self_le_one (y.erase i)⟩⟩
      · rw [insert_erase (by rwa [not_not] at hiy)] at hx_insert
        exact ⟨mem_neighborhood_iff.mpr ⟨y, hx_insert, hDist_self_le_one y⟩,
               mem_neighborhood_iff.mpr ⟨y, hx_insert, hDist_self_erase_le_one i y⟩⟩
    · rw [coordinateDown_mem_of_mem i A x (by rwa [not_not] at hix)] at hx
      exact ⟨mem_neighborhood_iff.mpr ⟨x, hx.1, hdist⟩,
             mem_neighborhood_iff.mpr ⟨x.erase i, hx.2, hDist_erase_le_hDist i x y hdist⟩⟩

noncomputable def compressionPotential {N : ℕ} (A : Finset (Cube N)) : ℕ :=
  ∑ x ∈ A, rank x

def IsCoordinateDownFixed {N : ℕ} (A : Finset (Cube N)) : Prop :=
  ∀ i : Fin N, IsCoordinateDown i A A

lemma coordinateDown_card_eq {N : ℕ} {i : Fin N} {B B' : Finset (Cube N)}
    (hB : IsCoordinateDown i B B') :
    B'.card = B.card :=
  hB.1

lemma coordinateDown_neighborhood_card_le {N : ℕ} {i : Fin N} {B B' : Finset (Cube N)}
    (hB : IsCoordinateDown i B B') :
    (neighborhood 1 B').card ≤ (neighborhood 1 B).card := by
  rw [coordinateDown_eq hB]
  have h_sub := neighborhood_coordinateDown_subset (A := B) (i := i)
  have h_card := coordinateDown_card_eq (coordinateDown_spec i (neighborhood 1 B))
  exact le_trans (card_le_card h_sub) (le_of_eq h_card)

noncomputable def downMap {N : ℕ} (i : Fin N) (A : Finset (Cube N)) (x : Cube N) : Cube N :=
  if i ∈ x ∧ x.erase i ∉ A then x.erase i else x

lemma simplicialLt_erase_self {N : ℕ} {i : Fin N} {x : Cube N} (hi : i ∈ x) :
    simplicialLt (x.erase i) x := by
  have hpos : 0 < x.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hcard : (x.erase i).card = x.card - 1 := Finset.card_erase_of_mem hi
  refine ⟨Or.inl ?_, ?_⟩
  · rw [hcard]; omega
  · rintro (h | ⟨h, _⟩) <;> · rw [hcard] at h; omega

lemma downMap_rank_le {N : ℕ} (i : Fin N) (A : Finset (Cube N)) (x : Cube N) :
    rank (downMap i A x) ≤ rank x := by
  unfold downMap
  split
  · next h => exact le_of_lt (rank_strictMono (simplicialLt_erase_self h.1))
  · exact le_rfl

lemma downMap_injOn {N : ℕ} (i : Fin N) (A : Finset (Cube N)) :
    Set.InjOn (downMap i A) ↑A := by
  intro x hx y hy h
  rw [Finset.mem_coe] at hx hy
  unfold downMap at h
  by_cases hcx : i ∈ x ∧ x.erase i ∉ A
  · by_cases hcy : i ∈ y ∧ y.erase i ∉ A
    · rw [if_pos hcx, if_pos hcy] at h
      have := congrArg (insert i) h
      rwa [Finset.insert_erase hcx.1, Finset.insert_erase hcy.1] at this
    · rw [if_pos hcx, if_neg hcy] at h
      rw [← h] at hy; exact (hcx.2 hy).elim
  · by_cases hcy : i ∈ y ∧ y.erase i ∉ A
    · rw [if_neg hcx, if_pos hcy] at h
      rw [h] at hx; exact (hcy.2 hx).elim
    · rw [if_neg hcx, if_neg hcy] at h
      exact h

lemma coordinateDown_eq_image {N : ℕ} (i : Fin N) (A : Finset (Cube N)) :
    coordinateDown i A = A.image (downMap i A) := by
  unfold coordinateDown downMap
  ext y
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (⟨hyA, hcond⟩ | ⟨z, hz, rfl⟩)
    · refine ⟨y, hyA, ?_⟩
      rw [if_neg]
      rintro ⟨hiy, hey⟩
      rcases hcond with h | h
      · exact h hiy
      · exact hey h
    · exact ⟨z, hz.1, by rw [if_pos hz.2]⟩
  · rintro ⟨z, hz, rfl⟩
    by_cases hcond : i ∈ z ∧ z.erase i ∉ A
    · right
      rw [if_pos hcond]
      exact ⟨z, ⟨hz, hcond⟩, rfl⟩
    · left
      rw [if_neg hcond]
      refine ⟨hz, ?_⟩
      rw [not_and_or, not_not] at hcond
      exact hcond

lemma exists_downMap_ne_of_ne {N : ℕ} (i : Fin N) (A : Finset (Cube N))
    (hne : coordinateDown i A ≠ A) : ∃ x ∈ A, downMap i A x ≠ x := by
  by_contra hcon
  push Not at hcon
  apply hne
  rw [coordinateDown_eq_image, Finset.image_congr (g := id) (fun x hx => hcon x hx),
    Finset.image_id]

lemma coordinateDown_potential_lt_of_ne {N : ℕ} (i : Fin N) (A : Finset (Cube N))
    (hne : coordinateDown i A ≠ A) :
    compressionPotential (coordinateDown i A) < compressionPotential A := by
  unfold compressionPotential
  rw [coordinateDown_eq_image, Finset.sum_image (fun x hx y hy h => downMap_injOn i A hx hy h)]
  obtain ⟨x, hx, hxne⟩ := exists_downMap_ne_of_ne i A hne
  refine Finset.sum_lt_sum (fun x _ => downMap_rank_le i A x) ⟨x, hx, ?_⟩
  unfold downMap at hxne ⊢
  split at hxne
  · next hc => rw [if_pos hc]; exact rank_strictMono (simplicialLt_erase_self hc.1)
  · next => exact absurd rfl hxne

def IsColexShift {N : ℕ} (A A' : Finset (Cube N)) : Prop :=
  A'.card = A.card ∧
  ∃ (x y : Cube N), x ∈ A ∧ y ∉ A ∧ x.card = y.card ∧ simplicialLt y x ∧
    A' = insert y (A.erase x)

def IsColexShiftFixed {N : ℕ} (A : Finset (Cube N)) : Prop :=
  ∀ A', ¬IsColexShift A A'

def IsLowerLevelSaturated {N : ℕ} (A : Finset (Cube N)) : Prop :=
  ∀ ⦃x y : Cube N⦄, x.card < y.card → y ∈ A → x ∈ A

lemma lowerLevelSaturated_colexFixed_is_downClosed {N : ℕ} (A : Finset (Cube N))
    (hLower : IsLowerLevelSaturated A)
    (hColex : IsColexShiftFixed A) :
    ∀ x y, simplicialLe x y → y ∈ A → x ∈ A := by
  intro x y hxy hyA
  unfold simplicialLe at hxy
  rcases hxy with hcard | ⟨hcard, hnat⟩
  · exact hLower hcard hyA
  · by_cases hxA : x ∈ A
    · exact hxA
    · have hlt : simplicialLt x y := by
        refine ⟨?_, ?_⟩
        · unfold simplicialLe
          exact Or.inr ⟨hcard, hnat⟩
        · intro hyx
          exact hxA ((simplicialLe_antisymm x y
            (by unfold simplicialLe; exact Or.inr ⟨hcard, hnat⟩) hyx).symm ▸ hyA)
      have hshift : IsColexShift A (insert x (A.erase y)) := by
        refine ⟨?_, ⟨y, x, hyA, hxA, hcard.symm, hlt, rfl⟩⟩
        rw [card_insert_of_notMem]
        · rw [card_erase_of_mem hyA]
          have hpos : 0 < A.card := Finset.card_pos.mpr ⟨y, hyA⟩
          omega
        · simp [hxA]
      exact (hColex (insert x (A.erase y)) hshift).elim

lemma card_le_two_pow {N : ℕ} (S : Finset (Cube N)) : S.card ≤ 2 ^ N := by
  have h1 : S.card ≤ Fintype.card (Cube N) := Finset.card_le_univ S
  have h2 : Fintype.card (Cube N) = 2 ^ N := by
    simp [Cube, Fintype.card_finset, Fintype.card_fin]
  omega

end BooleanIsoperimetry

/-! ### Compression -/
open scoped BigOperators
open scoped FinsetFamily
open Finset

namespace BooleanIsoperimetry


noncomputable def embeddedPair (N : ℕ) (A B : Finset (Cube N)) : Finset (Cube (N + 1)) :=
  A.image embed0 ∪ B.image embed1

lemma compression_embed0_injective {N : ℕ} : Function.Injective (@embed0 N) :=
  Finset.image_injective (Fin.castSucc_injective N)

lemma compression_last_not_mem_embed0 {N : ℕ} (x : Cube N) :
    Fin.last N ∉ embed0 x := by
  simp [embed0]

lemma compression_embed1_injective {N : ℕ} : Function.Injective (@embed1 N) := by
  intro x y h
  unfold embed1 at h
  have key : x.image Fin.castSucc = y.image Fin.castSucc := by
    have := congrArg (·.erase (Fin.last N)) h
    simpa [Finset.erase_insert, compression_last_not_mem_embed0] using this
  exact Finset.image_injective (Fin.castSucc_injective N) key

lemma slice0_embeddedPair {N : ℕ} (A B : Finset (Cube N)) :
    slice0 (embeddedPair N A B) = A := by
  ext x
  simp only [slice0, embeddedPair, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨y, hy, hxy⟩ | ⟨y, _hy, hxy⟩)
    · have hyx : y = x := compression_embed0_injective hxy
      simpa [← hyx] using hy
    · have hlast : Fin.last N ∈ embed1 y := by simp [embed1]
      rw [hxy] at hlast
      exact (compression_last_not_mem_embed0 x hlast).elim
  · intro hx
    exact Or.inl ⟨x, hx, rfl⟩

lemma slice1_embeddedPair {N : ℕ} (A B : Finset (Cube N)) :
    slice1 (embeddedPair N A B) = B := by
  ext x
  simp only [slice1, embeddedPair, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨y, _hy, hxy⟩ | ⟨y, hy, hxy⟩)
    · have hlast : Fin.last N ∈ embed1 x := by simp [embed1]
      rw [← hxy] at hlast
      exact (compression_last_not_mem_embed0 y hlast).elim
    · have hyx : y = x := compression_embed1_injective hxy
      simpa [← hyx] using hy
  · intro hx
    exact Or.inr ⟨x, hx, rfl⟩

lemma neighborhood_embeddedPair_card {N : ℕ} (A B : Finset (Cube N)) :
    (neighborhood 1 (embeddedPair N A B)).card =
      (neighborhood 1 A ∪ B).card + (neighborhood 1 B ∪ A).card := by
  rw [neighborhood_succ, slice0_embeddedPair, slice1_embeddedPair]

lemma disjoint_embeddedPair {N : ℕ} (A B : Finset (Cube N)) :
    Disjoint (A.image embed0) (B.image embed1) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  rcases Finset.mem_image.mp hx0 with ⟨a, _ha, rfl⟩
  rcases Finset.mem_image.mp hx1 with ⟨b, _hb, hb⟩
  have hlast : Fin.last N ∈ embed1 b := by simp [embed1]
  rw [hb] at hlast
  exact compression_last_not_mem_embed0 a hlast

lemma embeddedPair_card {N : ℕ} (A B : Finset (Cube N)) :
    (embeddedPair N A B).card = A.card + B.card := by
  unfold embeddedPair
  rw [Finset.card_union_of_disjoint (disjoint_embeddedPair A B)]
  rw [Finset.card_image_of_injective _ compression_embed0_injective,
      Finset.card_image_of_injective _ compression_embed1_injective]

lemma embeddedPair_eq_of_slice_eq {N : ℕ} {A : Finset (Cube (N + 1))} {P Q : Finset (Cube N)}
    (h0 : slice0 A = P) (h1 : slice1 A = Q) :
    A = embeddedPair N P Q := by
  have h_sub : embeddedPair N (slice0 A) (slice1 A) ⊆ A := by
    intro x hx
    unfold embeddedPair at hx
    rw [Finset.mem_union] at hx
    cases hx with
    | inl h0 =>
      rw [Finset.mem_image] at h0
      rcases h0 with ⟨y, hy, hyx⟩
      unfold slice0 at hy
      rw [Finset.mem_filter] at hy
      rw [← hyx]
      exact hy.2
    | inr h1 =>
      rw [Finset.mem_image] at h1
      rcases h1 with ⟨y, hy, hyx⟩
      unfold slice1 at hy
      rw [Finset.mem_filter] at hy
      rw [← hyx]
      exact hy.2
  have h_card : (embeddedPair N (slice0 A) (slice1 A)).card = A.card := by
    rw [embeddedPair_card, slice_card_add]
  have hA : A = embeddedPair N (slice0 A) (slice1 A) :=
    (Finset.eq_of_subset_of_card_le h_sub (by rw [h_card])).symm
  rw [h0, h1] at hA
  exact hA

noncomputable def PairShadowCost (N : ℕ) (A B : Finset (Cube N)) : ℕ :=
  max (neighborhood 1 A).card B.card + max (neighborhood 1 B).card A.card

lemma PairShadowCost_initSeg_eq_max_H {N a b : ℕ} (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N) :
    PairShadowCost N (simplicialInitSeg N a) (simplicialInitSeg N b) =
      max (H N a) b + max (H N b) a := by
  unfold PairShadowCost H
  rw [card_simplicialInitSeg, card_simplicialInitSeg, min_eq_left ha, min_eq_left hb]

lemma neighborhood_embeddedPair_initSeg_card {N a b : ℕ}
    (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N) :
    (neighborhood 1 (embeddedPair N (simplicialInitSeg N a) (simplicialInitSeg N b))).card =
      max (H N a) b + max (H N b) a := by
  rw [neighborhood_embeddedPair_card]
  rw [neighborhood_initSeg_eq, neighborhood_initSeg_eq]
  rw [card_initSeg_union (H_le_cube N a) hb, card_initSeg_union (H_le_cube N b) ha]

def IsCanonicalCascadePair {N : ℕ} (A B : Finset (Cube N)) : Prop :=
  ∃ p q : ℕ, CascadeSplit N (A.card + B.card) p q ∧
    A = simplicialInitSeg N p ∧ B = simplicialInitSeg N q

open Classical in

noncomputable def blockReplace {N : ℕ} (U V S : Cube N) : Cube N := (S \ U) ∪ V

lemma blockReplace_recover {N : ℕ} {U V S : Cube N}
    (hUS : U ⊆ S) (hVS : Disjoint V S) :
    (blockReplace U V S \ V) ∪ U = S := by
  unfold blockReplace
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨hx, hxV⟩ | hxU)
    · rcases hx with ⟨hxS, _⟩ | hxV'
      · exact hxS
      · exact (hxV hxV').elim
    · exact hUS hxU
  · intro hxS
    by_cases hxU : x ∈ U
    · exact Or.inr hxU
    · refine Or.inl ⟨Or.inl ⟨hxS, hxU⟩, ?_⟩
      exact fun hxV => (Finset.disjoint_left.mp hVS hxV hxS)

noncomputable def familyUpMap {N : ℕ} (U V : Cube N) (𝒜 : Finset (Cube N))
    (S : Cube N) : Cube N :=
  if U ⊆ S ∧ Disjoint V S ∧ blockReplace U V S ∉ 𝒜 then blockReplace U V S else S

noncomputable def familyUp {N : ℕ} (U V : Cube N) (𝒜 : Finset (Cube N)) :
    Finset (Cube N) :=
  𝒜.image (familyUpMap U V 𝒜)

lemma familyUpMap_injOn {N : ℕ} (U V : Cube N) (𝒜 : Finset (Cube N)) :
    Set.InjOn (familyUpMap U V 𝒜) ↑𝒜 := by
  intro S hS T hT hST
  have hS' : S ∈ 𝒜 := Finset.mem_coe.mp hS
  have hT' : T ∈ 𝒜 := Finset.mem_coe.mp hT
  unfold familyUpMap at hST
  by_cases hSm : U ⊆ S ∧ Disjoint V S ∧ blockReplace U V S ∉ 𝒜
  · by_cases hTm : U ⊆ T ∧ Disjoint V T ∧ blockReplace U V T ∉ 𝒜
    · rw [if_pos hSm, if_pos hTm] at hST
      have hrec := congrArg (fun s => (s \ V) ∪ U) hST
      simpa only [blockReplace_recover hSm.1 hSm.2.1,
        blockReplace_recover hTm.1 hTm.2.1] using hrec
    · rw [if_pos hSm, if_neg hTm] at hST
      exact absurd (show blockReplace U V S ∈ 𝒜 by rw [hST]; exact hT') hSm.2.2
  · by_cases hTm : U ⊆ T ∧ Disjoint V T ∧ blockReplace U V T ∉ 𝒜
    · rw [if_neg hSm, if_pos hTm] at hST
      exact absurd (show blockReplace U V T ∈ 𝒜 by rw [← hST]; exact hS') hTm.2.2
    · rw [if_neg hSm, if_neg hTm] at hST
      exact hST

lemma familyUp_card {N : ℕ} (U V : Cube N) (𝒜 : Finset (Cube N)) :
    (familyUp U V 𝒜).card = 𝒜.card :=
  Finset.card_image_of_injOn (familyUpMap_injOn U V 𝒜)

def IsFullyCompressed {N : ℕ} (A : Finset (Cube N)) : Prop :=
  IsLowerLevelSaturated A ∧ IsColexShiftFixed A

lemma fullyCompressed_eq_initSeg {N : ℕ} (A : Finset (Cube N))
    (h : IsFullyCompressed A) : A = simplicialInitSeg N A.card :=
  downwardClosed_eq_initSeg
    (lowerLevelSaturated_colexFixed_is_downClosed A h.1 h.2)

def IsPaperColexBlockMove {N : ℕ}
    (A A' : Finset (Cube N)) (i j : Fin N) : Prop :=
  A' = familyUp {i} {j} A ∧ A' ≠ A ∧ i < j

def IsPaperColexShiftMove {N : ℕ}
    (A A' : Finset (Cube N)) : Prop :=
  IsColexShift A A' ∨ ∃ i j, IsPaperColexBlockMove A A' i j

def IsPaperLevelBlockMove {N : ℕ}
    (A A' : Finset (Cube N)) (U V : Cube N) : Prop :=
  A' = familyUp U V A ∧
  A' ≠ A ∧
  Disjoint U V ∧
  V.card < U.card ∧
  (∀ x ∈ V, ∃ y ∈ U, familyUp (U.erase y) (V.erase x) A = A) ∧
  (∀ x ∈ U, ∃ y ∈ V, familyUp (V.erase y) (U.erase x) Aᶜˢ = Aᶜˢ)

inductive IsPaperResidualStep {N : ℕ}
    (A : Finset (Cube N)) : Finset (Cube N) → Prop
  | colexShift {A'} :
      IsPaperColexShiftMove A A' →

      (neighborhood 1 A').card ≤ (neighborhood 1 A).card →
      IsCoordinateDownFixed A →
      IsLowerLevelSaturated A →
      IsPaperResidualStep A A'
  | levelBlock {A' U V} :
      IsPaperLevelBlockMove A A' U V → IsPaperResidualStep A A'

lemma blockReplace_card {N} {U V S : Cube N} (hUS : U ⊆ S) (hVS : Disjoint V S) :
    (blockReplace U V S).card = S.card - U.card + V.card := by
  unfold blockReplace
  rw [Finset.card_union_of_disjoint (Disjoint.disjoint_sdiff_left (Disjoint.symm hVS)),
    Finset.card_sdiff_of_subset hUS]

lemma blockReplace_simplicialLt_level {N} {U V S : Cube N}
    (hUS : U ⊆ S) (hVS : Disjoint V S) (hcard : V.card < U.card) :
    simplicialLt (blockReplace U V S) S := by
  have hcle : U.card ≤ S.card := Finset.card_le_card hUS
  have hbc : (blockReplace U V S).card < S.card := by
    rw [blockReplace_card hUS hVS]; omega
  refine ⟨Or.inl hbc, ?_⟩
  rintro (h | ⟨h, _⟩) <;> omega

lemma familyUp_potential_lt_of_blockLt {N : ℕ} {U V : Cube N} {A : Finset (Cube N)}
    (hne : familyUp U V A ≠ A)
    (hlt : ∀ S, U ⊆ S → Disjoint V S → simplicialLt (blockReplace U V S) S) :
    compressionPotential (familyUp U V A) < compressionPotential A := by
  have hsum : compressionPotential (familyUp U V A)
      = ∑ S ∈ A, rank (familyUpMap U V A S) := by
    unfold compressionPotential familyUp
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact familyUpMap_injOn U V A hx hy hxy
  rw [hsum]
  change ∑ S ∈ A, rank (familyUpMap U V A S) < compressionPotential A
  unfold compressionPotential
  apply Finset.sum_lt_sum
  · intro S _hS
    unfold familyUpMap
    split
    · next hc => exact le_of_lt (rank_strictMono (hlt S hc.1 hc.2.1))
    · exact le_rfl
  · have hex : ∃ S ∈ A, familyUpMap U V A S ≠ S := by
      by_contra hcon
      push Not at hcon
      apply hne
      unfold familyUp
      rw [Finset.image_congr (g := id) (fun S hS => hcon S hS), Finset.image_id]
    obtain ⟨S, hS, hSne⟩ := hex
    refine ⟨S, hS, ?_⟩
    unfold familyUpMap at hSne ⊢
    split at hSne
    · next hc =>
      rw [if_pos hc]
      exact rank_strictMono (hlt S hc.1 hc.2.1)
    · exact absurd rfl hSne

def IsUVAdmissibleForFamily {N : ℕ} (A : Finset (Cube N)) (U V : Cube N) : Prop :=
  ∀ x ∈ V, ∃ y ∈ U, familyUp (U.erase y) (V.erase x) A = A

lemma compress_VU_eq_blockReplace {N : ℕ} {U V : Cube N} (hd : Disjoint U V) (S : Cube N) :
    UV.compress V U S = (if U ⊆ S ∧ Disjoint V S then blockReplace U V S else S) := by
  unfold UV.compress blockReplace
  by_cases h : U ⊆ S ∧ Disjoint V S
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩, Finset.sup_eq_union, Finset.union_sdiff_distrib]
    have hVU : V \ U = V := (Finset.sdiff_eq_self_iff_disjoint).2 hd.symm
    rw [hVU]
  · rw [if_neg h, if_neg (by tauto)]

lemma familyUp_eq_UV_compression {N : ℕ} (A : Finset (Cube N)) {U V : Cube N}
    (hd : Disjoint U V) :
    familyUp U V A = UV.compression V U A := by
  ext a
  rw [familyUp, Finset.mem_image, UV.mem_compression]
  constructor
  · rintro ⟨S, hS, rfl⟩
    unfold familyUpMap
    by_cases hc : U ⊆ S ∧ Disjoint V S ∧ blockReplace U V S ∉ A
    · rw [if_pos hc]
      exact Or.inr ⟨hc.2.2, S, hS, by
        rw [compress_VU_eq_blockReplace hd, if_pos ⟨hc.1, hc.2.1⟩]⟩
    · rw [if_neg hc]
      refine Or.inl ⟨hS, ?_⟩
      rw [compress_VU_eq_blockReplace hd]
      by_cases hsub : U ⊆ S ∧ Disjoint V S
      · rw [if_pos hsub]
        by_contra hni
        exact hc ⟨hsub.1, hsub.2, hni⟩
      · rw [if_neg hsub]; exact hS
  · rintro (⟨haA, hca⟩ | ⟨haA, b, hb, hcb⟩)
    · refine ⟨a, haA, ?_⟩
      unfold familyUpMap
      by_cases hc : U ⊆ a ∧ Disjoint V a ∧ blockReplace U V a ∉ A
      · exfalso
        rw [compress_VU_eq_blockReplace hd, if_pos ⟨hc.1, hc.2.1⟩] at hca
        exact hc.2.2 hca
      · rw [if_neg hc]
    · refine ⟨b, hb, ?_⟩
      unfold familyUpMap
      rw [compress_VU_eq_blockReplace hd] at hcb
      by_cases hsub : U ⊆ b ∧ Disjoint V b
      · rw [if_pos hsub] at hcb
        subst hcb
        rw [if_pos ⟨hsub.1, hsub.2, haA⟩]
      · rw [if_neg hsub] at hcb
        subst hcb
        exact absurd hb haA

lemma blockReplace_compl {N : ℕ} {U V : Cube N} (hd : Disjoint U V) (S : Cube N) :
    (blockReplace U V S)ᶜ = blockReplace V U Sᶜ := by
  unfold blockReplace
  have hUV := Finset.disjoint_left.mp hd
  ext x
  simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · intro h
    by_cases hxU : x ∈ U
    · exact Or.inr hxU
    · exact Or.inl ⟨fun hxS => h (Or.inl ⟨hxS, hxU⟩), fun hxV => h (Or.inr hxV)⟩
  · rintro (⟨hxnS, hxnV⟩ | hxU)
    · rintro (⟨hxS, _⟩ | hxV)
      · exact hxnS hxS
      · exact hxnV hxV
    · rintro (⟨_, hxnU⟩ | hxV)
      · exact hxnU hxU
      · exact hUV hxU hxV

lemma familyUpMap_compl {N : ℕ} {U V : Cube N} (hd : Disjoint U V)
    (A : Finset (Cube N)) (S : Cube N) :
    (familyUpMap U V A S)ᶜ = familyUpMap V U (Aᶜˢ) Sᶜ := by
  unfold familyUpMap
  have hbr := blockReplace_compl hd S
  by_cases hc : U ⊆ S ∧ Disjoint V S ∧ blockReplace U V S ∉ A
  · obtain ⟨hUS, hVS, hnA⟩ := hc
    rw [if_pos ⟨hUS, hVS, hnA⟩]
    have hUSc : Disjoint U Sᶜ := by
      rw [← subset_compl_iff_disjoint_right, compl_compl]; exact hUS
    have hc2 : V ⊆ Sᶜ ∧ Disjoint U Sᶜ ∧ blockReplace V U Sᶜ ∉ Aᶜˢ := by
      refine ⟨subset_compl_iff_disjoint_right.mpr hVS, hUSc, ?_⟩
      rw [Finset.mem_compls, ← hbr, compl_compl]; exact hnA
    rw [if_pos hc2, hbr]
  · rw [if_neg hc]
    have hc2 : ¬ (V ⊆ Sᶜ ∧ Disjoint U Sᶜ ∧ blockReplace V U Sᶜ ∉ Aᶜˢ) := by
      rintro ⟨hVSc, hUSc, hnAc⟩
      apply hc
      refine ⟨?_, subset_compl_iff_disjoint_right.mp hVSc, ?_⟩
      · have : U ⊆ Sᶜᶜ := subset_compl_iff_disjoint_right.mpr hUSc
        rwa [compl_compl] at this
      · rw [Finset.mem_compls, ← hbr, compl_compl] at hnAc; exact hnAc
    rw [if_neg hc2]

lemma familyUp_compls {N : ℕ} {U V : Cube N} (hd : Disjoint U V) (A : Finset (Cube N)) :
    (familyUp U V A)ᶜˢ = familyUp V U (Aᶜˢ) := by
  have hL : (familyUp U V A)ᶜˢ = A.image (fun S => (familyUpMap U V A S)ᶜ) := by
    rw [familyUp, ← Finset.image_compl, Finset.image_image]; rfl
  have hR : familyUp V U (Aᶜˢ) = A.image (fun S => familyUpMap V U (Aᶜˢ) Sᶜ) := by
    rw [familyUp, ← Finset.image_compl, Finset.image_image]; rfl
  rw [hL, hR]
  exact Finset.image_congr (fun S _hS => familyUpMap_compl hd A S)

lemma neighborhood_one_eq_self_union_shadow_upShadow {N : ℕ} (A : Finset (Cube N)) :
    neighborhood 1 A = A ∪ Finset.shadow A ∪ Finset.upShadow A := by
  ext v
  simp only [Finset.mem_union, mem_neighborhood_iff]
  constructor
  · rintro ⟨u, huA, hd⟩
    have hsplit : symmDiff u v = (u \ v) ∪ (v \ u) := by
      ext y; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    have hdisj : Disjoint (u \ v) (v \ u) := disjoint_sdiff_sdiff
    have hcard : (u \ v).card + (v \ u).card ≤ 1 := by
      have : (symmDiff u v).card ≤ 1 := hd
      rwa [hsplit, Finset.card_union_of_disjoint hdisj] at this
    rcases Nat.eq_zero_or_pos (u \ v).card with huv0 | huvpos
    · rcases Nat.eq_zero_or_pos (v \ u).card with hvu0 | hvupos
      · have hsub1 : u ⊆ v := by
          rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; exact huv0
        have hsub2 : v ⊆ u := by
          rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; exact hvu0
        have huv : u = v := Finset.Subset.antisymm hsub1 hsub2
        exact Or.inl (Or.inl (huv ▸ huA))
      · have hvu1 : (v \ u).card = 1 := by omega
        have hsub : u ⊆ v := by
          rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; exact huv0
        refine Or.inr ?_
        rw [Finset.mem_upShadow_iff_exists_sdiff]
        exact ⟨u, huA, hsub, hvu1⟩
    · have huv1 : (u \ v).card = 1 := by omega
      have hvu0 : (v \ u).card = 0 := by omega
      have hsub : v ⊆ u := by
        rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; exact hvu0
      refine Or.inl (Or.inr ?_)
      rw [Finset.mem_shadow_iff_exists_sdiff]
      exact ⟨u, huA, hsub, huv1⟩
  · rintro ((hv | hv) | hv)
    · exact ⟨v, hv, by simp [hDist]⟩
    · rw [Finset.mem_shadow_iff_exists_sdiff] at hv
      obtain ⟨s, hs, hvs, hcard⟩ := hv
      refine ⟨s, hs, ?_⟩
      have hss : symmDiff s v = s \ v := by
        ext y
        simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
        constructor
        · rintro (⟨hys, hyv⟩ | ⟨hyv, hys⟩)
          · exact ⟨hys, hyv⟩
          · exact absurd (hvs hyv) hys
        · rintro ⟨hys, hyv⟩; exact Or.inl ⟨hys, hyv⟩
      have : hDist s v = 1 := by unfold hDist; rw [hss]; exact hcard
      omega
    · rw [Finset.mem_upShadow_iff_exists_sdiff] at hv
      obtain ⟨s, hs, hsv, hcard⟩ := hv
      refine ⟨s, hs, ?_⟩
      have hss : symmDiff s v = v \ s := by
        ext y
        simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
        constructor
        · rintro (⟨hys, hyv⟩ | ⟨hyv, hys⟩)
          · exact absurd (hsv hys) hyv
          · exact ⟨hyv, hys⟩
        · rintro ⟨hyv, hys⟩; exact Or.inr ⟨hyv, hys⟩
      have : hDist s v = 1 := by unfold hDist; rw [hss]; exact hcard
      omega

lemma card_eq_sum_card_filter_layer {N : ℕ} (A : Finset (Cube N)) :
    A.card = ∑ k ∈ Finset.range (N + 1), (A.filter (fun x => x.card = k)).card := by
  have H : Set.MapsTo (fun (x : Cube N) => x.card) ↑A ↑(Finset.range (N + 1)) := by
    intro x _
    simp only [mem_coe, mem_range]
    have h1 : x.card ≤ Fintype.card (Fin N) := Finset.card_le_univ x
    have h2 : Fintype.card (Fin N) = N := Fintype.card_fin N
    omega
  exact Finset.card_eq_sum_card_fiberwise H

lemma shadow_filter_layer_eq {N : ℕ} (A : Finset (Cube N)) (k : ℕ) :
    (Finset.shadow A).filter (fun x => x.card = k) =
      (Finset.shadow (A.filter (fun x => x.card = k + 1))).filter
        (fun x => x.card = k) := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hxsh, hxcard⟩
    rw [Finset.mem_shadow_iff_exists_sdiff] at hxsh ⊢
    rcases hxsh with ⟨s, hsA, hxs, hsdiff⟩
    have hscard : s.card = k + 1 := by
      have hcard_sdiff : (s \ x).card = s.card - x.card := Finset.card_sdiff_of_subset hxs
      rw [hcard_sdiff, hxcard] at hsdiff
      have hxle : k ≤ s.card := by
        rw [← hxcard]
        exact Finset.card_le_card hxs
      omega
    exact ⟨⟨s, by simp [hsA, hscard], hxs, hsdiff⟩, hxcard⟩
  · intro hx
    rw [Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hxsh, hxcard⟩
    rw [Finset.mem_shadow_iff_exists_sdiff] at hxsh ⊢
    rcases hxsh with ⟨s, hsA, hxs, hsdiff⟩
    exact ⟨⟨s, (Finset.mem_filter.mp hsA).1, hxs, hsdiff⟩, hxcard⟩

lemma upShadow_filter_layer_eq {N : ℕ} (A : Finset (Cube N)) (k : ℕ) :
    (Finset.upShadow A).filter (fun x => x.card = k) =
      (Finset.upShadow (A.filter (fun x => x.card = k - 1))).filter
        (fun x => x.card = k) := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hxup, hxcard⟩
    rw [Finset.mem_upShadow_iff_exists_sdiff] at hxup ⊢
    rcases hxup with ⟨s, hsA, hsx, hsdiff⟩
    have hscard : s.card = k - 1 := by
      have hcard_sdiff : (x \ s).card = x.card - s.card := Finset.card_sdiff_of_subset hsx
      rw [hcard_sdiff, hxcard] at hsdiff
      have hsle : s.card ≤ k := by
        rw [← hxcard]
        exact Finset.card_le_card hsx
      omega
    exact ⟨⟨s, by simp [hsA, hscard], hsx, hsdiff⟩, hxcard⟩
  · intro hx
    rw [Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hxup, hxcard⟩
    rw [Finset.mem_upShadow_iff_exists_sdiff] at hxup ⊢
    rcases hxup with ⟨s, hsA, hsx, hsdiff⟩
    exact ⟨⟨s, (Finset.mem_filter.mp hsA).1, hsx, hsdiff⟩, hxcard⟩

lemma neighborhood_one_filter_layer_eq_self_shadow_upShadow {N : ℕ}
    (A : Finset (Cube N)) (k : ℕ) :
    (neighborhood 1 A).filter (fun x => x.card = k) =
      (A.filter (fun x => x.card = k)) ∪
        ((Finset.shadow (A.filter (fun x => x.card = k + 1))).filter
          (fun x => x.card = k)) ∪
        ((Finset.upShadow (A.filter (fun x => x.card = k - 1))).filter
          (fun x => x.card = k)) := by
  rw [neighborhood_one_eq_self_union_shadow_upShadow]
  ext x
  have hshadow :
      (x ∈ Finset.shadow A ∧ x.card = k) ↔
        (x ∈ Finset.shadow (A.filter (fun x => x.card = k + 1)) ∧ x.card = k) := by
    have hmem := congrArg (fun S : Finset (Cube N) => x ∈ S) (shadow_filter_layer_eq A k)
    exact Iff.of_eq (by simpa only [Finset.mem_filter] using hmem)
  have hupShadow :
      (x ∈ Finset.upShadow A ∧ x.card = k) ↔
        (x ∈ Finset.upShadow (A.filter (fun x => x.card = k - 1)) ∧ x.card = k) := by
    have hmem := congrArg (fun S : Finset (Cube N) => x ∈ S) (upShadow_filter_layer_eq A k)
    exact Iff.of_eq (by simpa only [Finset.mem_filter] using hmem)
  simp only [Finset.mem_filter, Finset.mem_union]
  tauto

lemma familyUp_subset_familyUp {N : ℕ} {U V : Cube N} (hd : Disjoint U V)
    {A B : Finset (Cube N)} (hsub : A ⊆ B) :
    familyUp U V A ⊆ familyUp U V B := by
  rw [familyUp_eq_UV_compression A hd, familyUp_eq_UV_compression B hd]
  intro x hx
  rw [UV.mem_compression] at hx ⊢
  rcases hx with ⟨hxA, hcompA⟩ | ⟨hxniA, y, hyA, hcomp⟩
  · exact Or.inl ⟨hsub hxA, hsub hcompA⟩
  · by_cases hxB : x ∈ B
    · refine Or.inl ⟨hxB, ?_⟩
      have H : UV.compress V U x = x := by
        rw [← hcomp, UV.compress_idem]
      rwa [H]
    · exact Or.inr ⟨hxB, y, hsub hyA, hcomp⟩

lemma familyUp_shadow_subset {N : ℕ} {A : Finset (Cube N)} {U V : Cube N}
    (hd : Disjoint U V) (hUV : IsUVAdmissibleForFamily A U V) :
    shadow (familyUp U V A) ⊆ familyUp U V (shadow A) := by
  rw [familyUp_eq_UV_compression A hd, familyUp_eq_UV_compression (shadow A) hd]
  apply UV.shadow_compression_subset_compression_shadow V U
  intro x hx
  obtain ⟨y, hy, hcomp⟩ := hUV x hx
  refine ⟨y, hy, ?_⟩
  have hde : Disjoint (U.erase y) (V.erase x) := hd.mono (erase_subset _ _) (erase_subset _ _)
  change UV.compression (V.erase x) (U.erase y) A = A
  rw [← familyUp_eq_UV_compression A hde]
  exact hcomp

lemma familyUp_upShadow_subset {N : ℕ} {A : Finset (Cube N)} {U V : Cube N}
    (hd : Disjoint U V) (hUV' : IsUVAdmissibleForFamily (Aᶜˢ) V U) :
    upShadow (familyUp U V A) ⊆ familyUp U V (upShadow A) := by
  have h_shad := familyUp_shadow_subset hd.symm hUV'
  have h_shad_comp := compls_subset_compls.mpr h_shad
  have H1 : compls (shadow (familyUp V U (compls A))) = upShadow (familyUp U V A) := by
    rw [← familyUp_compls hd, Finset.shadow_compls, compls_compls]
  have H2 : compls (familyUp V U (shadow (compls A))) = familyUp U V (upShadow A) := by
    have h_comp_sh : shadow (compls A) = compls (upShadow A) := Finset.shadow_compls
    rw [h_comp_sh, familyUp_compls hd.symm, compls_compls]
  rwa [H1, H2] at h_shad_comp

lemma neighborhood_one_subset_familyUp_neighborhood_of_admissible {N : ℕ}
    {A : Finset (Cube N)} {U V : Cube N}
    (hd : Disjoint U V)
    (hadm : IsUVAdmissibleForFamily A U V)
    (hadm' : IsUVAdmissibleForFamily (Aᶜˢ) V U) :
    neighborhood 1 (familyUp U V A) ⊆ familyUp U V (neighborhood 1 A) := by
  rw [neighborhood_one_eq_self_union_shadow_upShadow,
    neighborhood_one_eq_self_union_shadow_upShadow]
  intro x hx
  simp only [Finset.mem_union] at hx ⊢
  rcases hx with (hxA | hxSh) | hxUp
  · have : x ∈ familyUp U V A := hxA
    have H_sub : A ⊆ A ∪ shadow A ∪ upShadow A := by
      intro y hy
      simp only [Finset.mem_union]
      tauto
    exact familyUp_subset_familyUp hd H_sub this
  · have : x ∈ shadow (familyUp U V A) := hxSh
    have H : x ∈ familyUp U V (shadow A) := familyUp_shadow_subset hd hadm this
    have H_sub : shadow A ⊆ A ∪ shadow A ∪ upShadow A := by
      intro y hy
      simp only [Finset.mem_union]
      tauto
    exact familyUp_subset_familyUp hd H_sub H
  · have : x ∈ upShadow (familyUp U V A) := hxUp
    have H : x ∈ familyUp U V (upShadow A) := familyUp_upShadow_subset hd hadm' this
    have H_sub : upShadow A ⊆ A ∪ shadow A ∪ upShadow A := by
      intro y hy
      simp only [Finset.mem_union]
      tauto
    exact familyUp_subset_familyUp hd H_sub H

lemma neighborhood_one_card_le_for_admissible_block {N : ℕ}
    {A : Finset (Cube N)} {U V : Cube N}
    (hd : Disjoint U V)
    (hadm : IsUVAdmissibleForFamily A U V)
    (hadm' : IsUVAdmissibleForFamily (Aᶜˢ) V U) :
    (neighborhood 1 (familyUp U V A)).card ≤ (neighborhood 1 A).card := by
  have h_sub := neighborhood_one_subset_familyUp_neighborhood_of_admissible hd hadm hadm'
  have h_le := Finset.card_le_card h_sub
  rw [familyUp_card U V (neighborhood 1 A)] at h_le
  exact h_le

theorem paperLevelBlockMove_card {N : ℕ} {A A' : Finset (Cube N)} {U V : Cube N}
    (h : IsPaperLevelBlockMove A A' U V) : A'.card = A.card := by
  rw [h.1]
  exact familyUp_card U V A

theorem paperLevelBlockMove_neighborhood_card_le {N : ℕ} {A A' : Finset (Cube N)} {U V : Cube N}
    (h : IsPaperLevelBlockMove A A' U V) : (neighborhood 1 A').card ≤ (neighborhood 1 A).card := by
  have hd : Disjoint U V := h.2.2.1
  have hadm : IsUVAdmissibleForFamily A U V := h.2.2.2.2.1
  have hadm' : IsUVAdmissibleForFamily (Aᶜˢ) V U := h.2.2.2.2.2
  rw [h.1]
  exact neighborhood_one_card_le_for_admissible_block hd hadm hadm'

theorem paperLevelBlockMove_potential_lt {N : ℕ} {A A' : Finset (Cube N)} {U V : Cube N}
    (h : IsPaperLevelBlockMove A A' U V) : compressionPotential A' < compressionPotential A := by
  obtain ⟨heq, hne, _hd, hcard, _, _⟩ := h
  rw [heq]
  refine familyUp_potential_lt_of_blockLt (heq ▸ hne) ?_
  intro S hUS hVS
  exact blockReplace_simplicialLt_level hUS hVS hcard

lemma downFixed_erase_mem {N : ℕ} {A : Finset (Cube N)}
    (hdown : IsCoordinateDownFixed A) {x : Cube N} (hx : x ∈ A) {i : Fin N} (hi : i ∈ x) :
    x.erase i ∈ A := by
  have hfix := (hdown i).2 x
  have hmem : x ∈ A := hx
  rw [hfix] at hmem
  rcases hmem with ⟨_, hcase⟩ | ⟨hi', _, _⟩
  · rcases hcase with hni | herase
    · exact absurd hi hni
    · exact herase
  · exact absurd hi hi'

lemma downFixed_sdiff_mem {N : ℕ} {A : Finset (Cube N)}
    (hdown : IsCoordinateDownFixed A) {S W : Cube N} (hS : S ∈ A) (hWS : W ⊆ S) :
    S \ W ∈ A := by
  classical
  induction W using Finset.induction generalizing S with
  | empty => simpa using hS
  | @insert i W hiW ih =>
      have hiS : i ∈ S := hWS (Finset.mem_insert_self i W)
      have hWsub : W ⊆ S := fun a ha => hWS (Finset.mem_insert_of_mem ha)
      have hSi : S.erase i ∈ A := downFixed_erase_mem hdown hS hiS
      have hWsubErase : W ⊆ S.erase i := by
        intro a ha
        rw [Finset.mem_erase]
        exact ⟨fun hai => hiW (hai ▸ ha), hWsub ha⟩
      have := ih hSi hWsubErase
      have hrw : (S.erase i) \ W = S \ insert i W := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        tauto
      rwa [hrw] at this

lemma not_lowerLevelSaturated_exists_witness {N : ℕ} {A : Finset (Cube N)}
    (h : ¬ IsLowerLevelSaturated A) :
    ∃ (T S : Cube N), T ∉ A ∧ S ∈ A ∧ T.card < S.card := by
  classical
  unfold IsLowerLevelSaturated at h
  push Not at h
  rcases h with ⟨T, S, hcard, hS, hT⟩
  exact ⟨T, S, hT, hS, hcard⟩

lemma blockReplace_sdiff_sdiff_eq_right {N : ℕ} (S T : Cube N) :
    blockReplace (S \ T) (T \ S) S = T := by
  unfold blockReplace
  ext a
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨haS, hnot⟩ | ⟨haT, _⟩)
    · by_contra haT
      exact hnot ⟨haS, haT⟩
    · exact haT
  · intro haT
    by_cases haS : a ∈ S
    · exact Or.inl ⟨haS, fun h => h.2 haT⟩
    · exact Or.inr ⟨haT, haS⟩

lemma sdiff_card_lt_sdiff_card_of_card_lt {N : ℕ} {S T : Cube N}
    (hcard : T.card < S.card) : (T \ S).card < (S \ T).card := by
  have hTsplit : (T ∩ S).card + (T \ S).card = T.card :=
    Finset.card_inter_add_card_sdiff T S
  have hSsplit : (S ∩ T).card + (S \ T).card = S.card :=
    Finset.card_inter_add_card_sdiff S T
  have hcomm : (S ∩ T).card = (T ∩ S).card := by rw [Finset.inter_comm]
  omega

lemma not_lowerSat_exists_minimalAbsent_maxPresent {N : ℕ} {A : Finset (Cube N)}
    (h : ¬ IsLowerLevelSaturated A) :
    ∃ (T S : Cube N), T ∉ A ∧ (∀ R : Cube N, R ⊂ T → R ∈ A) ∧
      S ∈ A ∧ (∀ R ∈ A, R.card ≤ S.card) ∧ T.card < S.card := by
  classical

  obtain ⟨T₀, S₀, hT₀, hS₀, hcard₀⟩ := not_lowerLevelSaturated_exists_witness h

  obtain ⟨S, hSA, hSmax⟩ :
      ∃ S ∈ A, ∀ R ∈ A, R.card ≤ S.card :=
    A.exists_max_image (fun R => R.card) ⟨S₀, hS₀⟩
  have hS0_le : S₀.card ≤ S.card := hSmax S₀ hS₀

  set B := T₀.powerset.filter (fun R => R ∉ A) with hBdef
  have hT0B : T₀ ∈ B := by
    simp only [hBdef, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.Subset.refl _, hT₀⟩
  obtain ⟨T, hTB, hTmin⟩ := B.exists_min_image (fun R => R.card) ⟨T₀, hT0B⟩
  rw [hBdef, Finset.mem_filter, Finset.mem_powerset] at hTB
  obtain ⟨hTsub, hTA⟩ := hTB
  refine ⟨T, S, hTA, ?_, hSA, hSmax, ?_⟩
  ·
    intro R hR
    by_contra hRA
    have hRB : R ∈ B := by
      simp only [hBdef, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨(hR.subset).trans hTsub, hRA⟩
    have hle := hTmin R hRB
    have hlt : R.card < T.card := Finset.card_lt_card hR
    omega
  · have hTcard : T.card ≤ T₀.card := Finset.card_le_card hTsub
    omega

lemma not_lowerSat_exists_minDelta_pair {N : ℕ} {A : Finset (Cube N)}
    (h : ¬ IsLowerLevelSaturated A) :
    ∃ (T S : Cube N), T ∉ A ∧ S ∈ A ∧ T.card < S.card ∧
      (∀ T' S' : Cube N, T' ∉ A → S' ∈ A → T'.card < S'.card →
        (S \ T).card + (T \ S).card ≤ (S' \ T').card + (T' \ S').card) := by
  classical
  set Q : Cube N × Cube N → Prop := fun p =>
    p.1 ∉ A ∧ p.2 ∈ A ∧ p.1.card < p.2.card with hQ
  set P : Finset (Cube N × Cube N) := Finset.univ.filter Q with hP
  have hPne : P.Nonempty := by
    obtain ⟨T, S, h1, h2, h3, h4, h5⟩ := not_lowerSat_exists_minimalAbsent_maxPresent h
    exact ⟨(T, S), by
      simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, hQ]
      exact ⟨h1, h3, h5⟩⟩
  obtain ⟨p, hpP, hpmin⟩ :=
    P.exists_min_image (fun p => (p.2 \ p.1).card + (p.1 \ p.2).card) hPne
  rw [hP, Finset.mem_filter] at hpP
  obtain ⟨-, hT, hS, hcard⟩ := hpP
  refine ⟨p.1, p.2, hT, hS, hcard, ?_⟩
  intro T' S' h1 h3 h5
  have hp'P : (T', S') ∈ P := by
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, hQ]
    exact ⟨h1, h3, h5⟩
  exact hpmin (T', S') hp'P

lemma familyUp_eq_self_iff {N : ℕ} (W₁ W₂ : Cube N) (A : Finset (Cube N)) :
    familyUp W₁ W₂ A = A ↔
      ∀ R ∈ A, W₁ ⊆ R → Disjoint W₂ R → blockReplace W₁ W₂ R ∈ A := by
  classical
  constructor
  · intro hEq R hR hsub hdisj
    by_contra hnot
    have hguard : W₁ ⊆ R ∧ Disjoint W₂ R ∧ blockReplace W₁ W₂ R ∉ A := ⟨hsub, hdisj, hnot⟩
    have hmap : familyUpMap W₁ W₂ A R = blockReplace W₁ W₂ R := by
      unfold familyUpMap; rw [if_pos hguard]
    have hmem : blockReplace W₁ W₂ R ∈ familyUp W₁ W₂ A := by
      rw [familyUp, Finset.mem_image]; exact ⟨R, hR, hmap⟩
    rw [hEq] at hmem; exact hnot hmem
  · intro hClosed
    have hmap : ∀ R ∈ A, familyUpMap W₁ W₂ A R = R := by
      intro R hR
      unfold familyUpMap
      by_cases hguard : W₁ ⊆ R ∧ Disjoint W₂ R ∧ blockReplace W₁ W₂ R ∉ A
      · exact absurd (hClosed R hR hguard.1 hguard.2.1) hguard.2.2
      · rw [if_neg hguard]
    unfold familyUp
    rw [Finset.image_congr (g := id) (fun R hR => hmap R hR), Finset.image_id]

lemma minDelta_pair_admissible_primal {N : ℕ} {A : Finset (Cube N)}
    {T S : Cube N}
    (_ : IsCoordinateDownFixed A)
    (_ : T ∉ A)
    (_ : S ∈ A)
    (hcard : T.card < S.card)
    (hmin : ∀ T' S' : Cube N, T' ∉ A → S' ∈ A → T'.card < S'.card →
        (S \ T).card + (T \ S).card ≤ (S' \ T').card + (T' \ S').card) :
    ∀ x ∈ T \ S, ∃ y ∈ S \ T, familyUp ((S \ T).erase y) ((T \ S).erase x) A = A := by
  intro x hx
  by_contra hcontra
  simp only [familyUp_eq_self_iff] at hcontra
  push Not at hcontra
  have hU_nonempty : (S \ T).Nonempty := by
    by_contra hE
    simp only [not_nonempty_iff_eq_empty] at hE
    have hle : S.card ≤ T.card := by
      calc
        S.card = (S \ T).card + (S ∩ T).card := by rw [card_sdiff_add_card_inter]
        _ = 0 + (S ∩ T).card := by rw [hE, card_empty]
        _ = (T ∩ S).card := by rw [zero_add, inter_comm]
        _ ≤ T.card := Finset.card_le_card Finset.inter_subset_left
    omega
  obtain ⟨y, hy⟩ := hU_nonempty
  obtain ⟨Ry, hRyA, hRy_sub, hRy_disj, hRy_notin⟩ := hcontra y hy
  let Uy := (S \ T).erase y
  let Vx := (T \ S).erase x
  let Ty := blockReplace Uy Vx Ry
  have hd : Disjoint (Ry \ Uy) Vx := Disjoint.symm (Disjoint.mono_right sdiff_subset hRy_disj)
  have hx_pos : 0 < (T \ S).card := card_pos.mpr ⟨x, hx⟩
  have hy_pos : 0 < (S \ T).card := card_pos.mpr ⟨y, hy⟩
  have hUy_card : Uy.card = (S \ T).card - 1 := card_erase_of_mem hy
  have hVx_card : Vx.card = (T \ S).card - 1 := card_erase_of_mem hx
  have hRy_eq : Ry.card = (Ry \ Uy).card + Uy.card := by
    exact (card_sdiff_add_card_eq_card hRy_sub).symm
  have hTy_eq : Ty.card = (Ry \ Uy).card + Vx.card := by
    have hd_union : Disjoint (Ry \ Uy) Vx := hd
    exact card_union_of_disjoint hd_union
  have h_diff : (T \ S).card < (S \ T).card := by
    have hS_eq := card_sdiff_add_card_inter S T
    have hT_eq := card_sdiff_add_card_inter T S
    rw [inter_comm] at hT_eq
    omega
  have hTy_card : Ty.card < Ry.card := by omega
  have h_hmin := hmin Ty Ry hRy_notin hRyA hTy_card
  have h_Ry_Ty : (Ry \ Ty).card = Uy.card := by
    have h1 : Ry \ Ty = Uy := by
      ext a
      simp only [Ty, blockReplace, mem_sdiff, mem_union]
      constructor
      · intro h
        have ha_Ry := h.1
        have ha_not_Ty := h.2
        push Not at ha_not_Ty
        have ha_not_Ry_Uy := ha_not_Ty.1
        by_contra h_not_Uy
        exact h_not_Uy (ha_not_Ry_Uy ha_Ry)
      · intro ha_Uy
        have ha_Ry : a ∈ Ry := hRy_sub ha_Uy
        have ha_not_Ry_Uy : ¬(a ∈ Ry ∧ a ∉ Uy) := by
          intro h; exact h.2 ha_Uy
        have ha_not_Vx : a ∉ Vx := by
          have hd1 : Disjoint Uy Vx :=
            Disjoint.mono (erase_subset y (S \ T)) (erase_subset x (T \ S)) disjoint_sdiff_sdiff
          exact disjoint_left.mp hd1 ha_Uy
        exact ⟨ha_Ry, fun h => h.elim ha_not_Ry_Uy ha_not_Vx⟩
    rw [h1]
  have h_Ty_Ry : (Ty \ Ry).card = Vx.card := by
    have h1 : Ty \ Ry = Vx := by
      ext a
      simp only [Ty, blockReplace, mem_sdiff, mem_union]
      constructor
      · intro h
        have ha_Ty := h.1
        have ha_not_Ry := h.2
        cases ha_Ty with
        | inl hRy_Uy => exact False.elim (ha_not_Ry hRy_Uy.1)
        | inr hVx => exact hVx
      · intro ha_Vx
        have ha_not_Ry : a ∉ Ry := by
          exact disjoint_left.mp hRy_disj ha_Vx
        exact ⟨Or.inr ha_Vx, ha_not_Ry⟩
    rw [h1]
  omega

lemma minDelta_pair_admissible_dual_A {N : ℕ} {A : Finset (Cube N)}
    {T S : Cube N}
    (hdown : IsCoordinateDownFixed A)
    (hT : T ∉ A)
    (hS : S ∈ A)
    (hcard : T.card < S.card)
    (hmin : ∀ T' S' : Cube N, T' ∉ A → S' ∈ A → T'.card < S'.card →
        (S \ T).card + (T \ S).card ≤ (S' \ T').card + (T' \ S').card) :
    ∀ x ∈ S \ T, ∃ y ∈ T \ S, familyUp ((S \ T).erase x) ((T \ S).erase y) A = A := by
  intro y hy
  by_contra hcontra
  simp only [familyUp_eq_self_iff] at hcontra
  push Not at hcontra
  have hV_nonempty : (T \ S).Nonempty := by
    by_contra hE
    simp only [not_nonempty_iff_eq_empty] at hE
    have h_sub : T ⊆ S := sdiff_eq_empty_iff_subset.mp hE
    have h_T_eq : S \ (S \ T) = T := Finset.sdiff_sdiff_eq_self h_sub
    have h_in_A : T ∈ A := by
      have h1 : S \ (S \ T) ∈ A := downFixed_sdiff_mem hdown hS sdiff_subset
      rwa [h_T_eq] at h1
    exact hT h_in_A
  obtain ⟨x, hx⟩ := hV_nonempty
  obtain ⟨Rx, hRxA, hRx_sub, hRx_disj, hRx_notin⟩ := hcontra x hx
  let Uy := (S \ T).erase y
  let Vx := (T \ S).erase x
  let Tx := blockReplace Uy Vx Rx
  have hd : Disjoint (Rx \ Uy) Vx := Disjoint.symm (Disjoint.mono_right sdiff_subset hRx_disj)
  have hx_pos : 0 < (T \ S).card := card_pos.mpr ⟨x, hx⟩
  have hy_pos : 0 < (S \ T).card := card_pos.mpr ⟨y, hy⟩
  have hUy_card : Uy.card = (S \ T).card - 1 := card_erase_of_mem hy
  have hVx_card : Vx.card = (T \ S).card - 1 := card_erase_of_mem hx
  have hRx_eq : Rx.card = (Rx \ Uy).card + Uy.card := by
    exact (card_sdiff_add_card_eq_card hRx_sub).symm
  have hTx_eq : Tx.card = (Rx \ Uy).card + Vx.card := by
    have hd_union : Disjoint (Rx \ Uy) Vx := hd
    exact card_union_of_disjoint hd_union
  have h_diff : (T \ S).card < (S \ T).card := by
    have hS_eq := card_sdiff_add_card_inter S T
    have hT_eq := card_sdiff_add_card_inter T S
    rw [inter_comm] at hT_eq
    omega
  have hTx_card : Tx.card < Rx.card := by omega
  have h_hmin := hmin Tx Rx hRx_notin hRxA hTx_card
  have h_Rx_Tx : (Rx \ Tx).card = Uy.card := by
    have h1 : Rx \ Tx = Uy := by
      ext a
      simp only [Tx, blockReplace, mem_sdiff, mem_union]
      constructor
      · intro h
        have ha_Rx := h.1
        have ha_not_Tx := h.2
        push Not at ha_not_Tx
        have ha_not_Rx_Uy := ha_not_Tx.1
        by_contra h_not_Uy
        exact h_not_Uy (ha_not_Rx_Uy ha_Rx)
      · intro ha_Uy
        have ha_Rx : a ∈ Rx := hRx_sub ha_Uy
        have ha_not_Rx_Uy : ¬(a ∈ Rx ∧ a ∉ Uy) := by
          intro h; exact h.2 ha_Uy
        have ha_not_Vx : a ∉ Vx := by
          have hd1 : Disjoint Uy Vx :=
            Disjoint.mono (erase_subset y (S \ T)) (erase_subset x (T \ S)) disjoint_sdiff_sdiff
          exact disjoint_left.mp hd1 ha_Uy
        exact ⟨ha_Rx, fun h => h.elim ha_not_Rx_Uy ha_not_Vx⟩
    rw [h1]
  have h_Tx_Rx : (Tx \ Rx).card = Vx.card := by
    have h1 : Tx \ Rx = Vx := by
      ext a
      simp only [Tx, blockReplace, mem_sdiff, mem_union]
      constructor
      · intro h
        have ha_Tx := h.1
        have ha_not_Rx := h.2
        cases ha_Tx with
        | inl hRx_Uy => exact False.elim (ha_not_Rx hRx_Uy.1)
        | inr hVx => exact hVx
      · intro ha_Vx
        have ha_not_Rx : a ∉ Rx := by
          exact disjoint_left.mp hRx_disj ha_Vx
        exact ⟨Or.inr ha_Vx, ha_not_Rx⟩
    rw [h1]
  omega

lemma minDelta_pair_admissible_dual {N : ℕ} {A : Finset (Cube N)}
    {T S : Cube N}
    (hdown : IsCoordinateDownFixed A)
    (hT : T ∉ A)
    (hS : S ∈ A)
    (hcard : T.card < S.card)
    (hmin : ∀ T' S' : Cube N, T' ∉ A → S' ∈ A → T'.card < S'.card →
        (S \ T).card + (T \ S).card ≤ (S' \ T').card + (T' \ S').card) :
    ∀ x ∈ S \ T, ∃ y ∈ T \ S, familyUp ((T \ S).erase y) ((S \ T).erase x) Aᶜˢ = Aᶜˢ := by
  intro x hx
  obtain ⟨y, hy, hAeq⟩ :=
    minDelta_pair_admissible_dual_A hdown hT hS hcard hmin x hx
  refine ⟨y, hy, ?_⟩
  have hd : Disjoint ((S \ T).erase x) ((T \ S).erase y) :=
    (disjoint_sdiff_sdiff).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hbridge := familyUp_compls hd A
  rw [hAeq] at hbridge
  exact hbridge.symm

lemma minDelta_pair_admissible {N : ℕ} {A : Finset (Cube N)} {T S : Cube N}
    (hdown : IsCoordinateDownFixed A)
    (hT : T ∉ A)
    (hS : S ∈ A)
    (hcard : T.card < S.card)
    (hmin : ∀ T' S' : Cube N, T' ∉ A → S' ∈ A → T'.card < S'.card →
        (S \ T).card + (T \ S).card ≤ (S' \ T').card + (T' \ S').card) :
    (∀ x ∈ T \ S, ∃ y ∈ S \ T, familyUp ((S \ T).erase y) ((T \ S).erase x) A = A) ∧
    (∀ x ∈ S \ T, ∃ y ∈ T \ S, familyUp ((T \ S).erase y) ((S \ T).erase x) Aᶜˢ = Aᶜˢ) :=
  ⟨minDelta_pair_admissible_primal hdown hT hS hcard hmin,
   minDelta_pair_admissible_dual hdown hT hS hcard hmin⟩

lemma downFixed_not_lowerSat_exists_admissibleBlock {N : ℕ} {A : Finset (Cube N)}
    (hdown : IsCoordinateDownFixed A) (h : ¬ IsLowerLevelSaturated A) :
    ∃ (T S : Cube N), T ∉ A ∧ S ∈ A ∧ T.card < S.card ∧
    (∀ x ∈ T \ S, ∃ y ∈ S \ T, familyUp ((S \ T).erase y) ((T \ S).erase x) A = A) ∧
    (∀ x ∈ S \ T, ∃ y ∈ T \ S, familyUp ((T \ S).erase y) ((S \ T).erase x) Aᶜˢ = Aᶜˢ) := by
  obtain ⟨T, S, hT, hS, hcard, hmin⟩ :=
    not_lowerSat_exists_minDelta_pair h
  obtain ⟨hprimal, hdual⟩ :=
    minDelta_pair_admissible hdown hT hS hcard hmin
  exact ⟨T, S, hT, hS, hcard, hprimal, hdual⟩

lemma downFixed_not_lowerSat_exists_levelBlock {N : ℕ} {A : Finset (Cube N)}
    (hdown : IsCoordinateDownFixed A) (h : ¬ IsLowerLevelSaturated A) :
    ∃ U V, IsPaperLevelBlockMove A (familyUp U V A) U V := by
  obtain ⟨T, S, hT, hS, hcard, hprimal, hdual⟩ :=
    downFixed_not_lowerSat_exists_admissibleBlock hdown h
  use S \ T, T \ S
  unfold IsPaperLevelBlockMove
  refine ⟨rfl, ?_, disjoint_sdiff_sdiff, sdiff_card_lt_sdiff_card_of_card_lt hcard, hprimal, hdual⟩
  intro heq
  have hblock : blockReplace (S \ T) (T \ S) S = T := blockReplace_sdiff_sdiff_eq_right S T
  have hT_in : T ∈ familyUp (S \ T) (T \ S) A := by
    unfold familyUp familyUpMap
    rw [Finset.mem_image]
    use S
    refine ⟨hS, ?_⟩
    split_ifs with h_if
    · exact hblock
    · push Not at h_if
      have h_subset : S \ T ⊆ S := sdiff_subset
      have h_disj : Disjoint (T \ S) S := Disjoint.symm disjoint_sdiff
      have h_not_in : blockReplace (S \ T) (T \ S) S ∉ A := by
        rw [hblock]
        exact hT
      exfalso
      exact h_not_in (h_if h_subset h_disj)
  rw [heq] at hT_in
  exact hT hT_in

theorem not_lowerLevelSaturated_exists_paperLevelBlock
    {N : ℕ} (A : Finset (Cube N))
    (hdown : IsCoordinateDownFixed A)
    (h : ¬ IsLowerLevelSaturated A) :
    ∃ A' U V, IsPaperLevelBlockMove A A' U V := by
  obtain ⟨U, V, hmove⟩ := downFixed_not_lowerSat_exists_levelBlock hdown h
  exact ⟨familyUp U V A, U, V, hmove⟩

lemma neighborhood_card_le_of_layers_upperShadow_le {N r : ℕ}
    {A A' : Finset (Cube N)} (hr : 1 ≤ r)
    (hA_le : ∀ w ∈ A, w.card ≤ r) (hA'_le : ∀ w ∈ A', w.card ≤ r)
    (hA_full : ∀ z : Cube N, z.card < r → z ∈ A)
    (hA'_full : ∀ z : Cube N, z.card < r → z ∈ A')
    (h_shadow : (upperLayerShadow N r A').card ≤ (upperLayerShadow N r A).card) :
    (neighborhood 1 A').card ≤ (neighborhood 1 A).card := by
  have hmem_gen : ∀ (B : Finset (Cube N)), (∀ z : Cube N, z.card < r → z ∈ B) →
      ∀ z : Cube N, z.card ≤ r → z ∈ neighborhood 1 B := by
    intro B hBfull z hz
    rw [mem_neighborhood_iff]
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact ⟨z, hBfull z hlt, by unfold hDist; simp⟩
    · have hzne : z.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hzne
      refine ⟨z.erase a, hBfull _ ?_, ?_⟩
      · rw [Finset.card_erase_of_mem ha]; omega
      · have hsub : symmDiff (z.erase a) z ⊆ {a} := by
          intro w hw
          rw [Finset.mem_symmDiff] at hw
          simp only [Finset.mem_singleton]
          rcases hw with ⟨hwe, hwnz⟩ | ⟨hwz, hwne⟩
          · exact absurd (Finset.mem_of_mem_erase hwe) hwnz
          · by_contra hne
            exact hwne (Finset.mem_erase.mpr ⟨hne, hwz⟩)
        unfold hDist
        calc (symmDiff (z.erase a) z).card ≤ ({a} : Finset (Fin N)).card :=
              Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton a
  have hmemA := hmem_gen A hA_full
  have hmemA' := hmem_gen A' hA'_full
  have nbhd_layer_top : ∀ (B : Finset (Cube N)), (∀ w ∈ B, w.card ≤ r) →
      (neighborhood 1 B).filter (fun z => z.card = r + 1) = upperLayerShadow N r B := by
    intro B hB
    rw [neighborhood_one_filter_layer_eq_self_shadow_upShadow]
    have e1 : B.filter (fun z => z.card = r + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w hw; have := hB w hw; omega
    have e2 : B.filter (fun z => z.card = r + 1 + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w hw; have := hB w hw; omega
    simp only [e1, e2, Finset.shadow_empty, Finset.filter_empty, Finset.empty_union]
    rw [← upShadow_filter_layer_eq B (r + 1)]
    rfl
  have nbhd_layer_high : ∀ (B : Finset (Cube N)) (k : ℕ), (∀ w ∈ B, w.card ≤ r) → r + 1 < k →
      (neighborhood 1 B).filter (fun z => z.card = k) = ∅ := by
    intro B k hB hk
    rw [neighborhood_one_filter_layer_eq_self_shadow_upShadow]
    have e0 : B.filter (fun z => z.card = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w hw; have := hB w hw; omega
    have e1 : B.filter (fun z => z.card = k + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w hw; have := hB w hw; omega
    have e2 : B.filter (fun z => z.card = k - 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w hw; have := hB w hw; omega
    simp only [e0, e1, e2, Finset.shadow_empty, Finset.upShadow_empty, Finset.filter_empty,
        Finset.union_empty]
  have key : ∀ k ∈ Finset.range (N + 1),
      ((neighborhood 1 A').filter (fun z => z.card = k)).card
        ≤ ((neighborhood 1 A).filter (fun z => z.card = k)).card := by
    intro k _
    by_cases hkr : k ≤ r
    · have eqA : (neighborhood 1 A).filter (fun z => z.card = k)
          = Finset.univ.filter (fun z : Cube N => z.card = k) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun hc => ⟨hmemA z (by omega), hc⟩⟩
      have eqA' : (neighborhood 1 A').filter (fun z => z.card = k)
          = Finset.univ.filter (fun z : Cube N => z.card = k) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun hc => ⟨hmemA' z (by omega), hc⟩⟩
      rw [eqA, eqA']
    · have hkr' : r < k := not_le.mp hkr
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkr') with hk1 | hk2
      · have hkeq : k = r + 1 := hk1.symm
        subst hkeq
        rw [nbhd_layer_top A' hA'_le, nbhd_layer_top A hA_le]
        exact h_shadow
      · rw [nbhd_layer_high A' k hA'_le hk2, nbhd_layer_high A k hA_le hk2]
  rw [card_eq_sum_card_filter_layer (neighborhood 1 A'),
      card_eq_sum_card_filter_layer (neighborhood 1 A)]
  exact Finset.sum_le_sum key

lemma upperLayerShadow_eq_filter_layer {N r : ℕ} (B : Finset (Cube N)) :
    upperLayerShadow N r B = upperLayerShadow N r (B.filter (fun z => z.card = r)) := by
  unfold upperLayerShadow
  have h := upShadow_filter_layer_eq B (r + 1)
  simpa using h

lemma simplicialInitSeg_zero {N : ℕ} : simplicialInitSeg N 0 = ∅ := by
  simp [simplicialInitSeg]

lemma rank_empty {N : ℕ} : rank (∅ : Cube N) = 0 := by
  classical
  unfold rank
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ h
  rcases h with ⟨hle, hnle⟩
  unfold simplicialLe at hle hnle
  rcases hle with h | ⟨hc, _⟩
  · simp at h
  · have hy : y = ∅ := Finset.card_eq_zero.mp hc
    subst hy
    exact hnle (Or.inr ⟨rfl, le_rfl⟩)

lemma simplicialInitSeg_one {N : ℕ} : simplicialInitSeg N 1 = {(∅ : Cube N)} := by
  have hmem : (∅ : Cube N) ∈ simplicialInitSeg N 1 := by
    simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and, rank_empty]
    norm_num
  have hcard : (simplicialInitSeg N 1).card = 1 := by
    rw [card_simplicialInitSeg]; exact min_eq_left (Nat.one_le_two_pow)
  exact (Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun x hx => by
    have := Finset.card_le_one.mp (le_of_eq hcard) x hx (∅ : Cube N) hmem
    exact this⟩)

lemma simplicialInitSeg_neighborhood_le_of_lowerSaturated {N : ℕ} {A : Finset (Cube N)}
    (hl : IsLowerLevelSaturated A) :
    (neighborhood 1 (simplicialInitSeg N A.card)).card ≤ (neighborhood 1 A).card := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [simplicialInitSeg_zero]
  · set r := (A.image Finset.card).max' (hne.image Finset.card) with hr_def

    have hrmem : r ∈ A.image Finset.card := Finset.max'_mem _ _
    obtain ⟨w0, hw0A, hw0card⟩ := Finset.mem_image.mp hrmem
    have hA_le : ∀ w ∈ A, w.card ≤ r := fun w hw =>
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ hw)
    have hA_full : ∀ z : Cube N, z.card < r → z ∈ A := by
      intro z hz; exact hl (by rw [hw0card]; exact hz) hw0A
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    ·
      have hAeq : A = {(∅ : Cube N)} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨?_, ?_⟩
        · have h0 : w0.card = 0 := by rw [hw0card, hr0]
          have : w0 = (∅ : Cube N) := Finset.card_eq_zero.mp h0
          exact this ▸ hw0A
        · intro x hx
          have : x.card ≤ 0 := by rw [← hr0]; exact hA_le x hx
          exact Finset.card_eq_zero.mp (Nat.le_zero.mp this)
      rw [hAeq]
      have : ({(∅ : Cube N)} : Finset (Cube N)).card = 1 := Finset.card_singleton _
      rw [this, simplicialInitSeg_one]
    ·
      set L := A.filter (fun z => z.card = r) with hL_def
      have hL : ∀ x ∈ L, x.card = r := fun x hx => (Finset.mem_filter.mp hx).2
      set t := L.card with ht_def
      have ht_choose : t ≤ Nat.choose N r := card_le_choose_of_uniform hL

      have hAeq : A = (Finset.univ.filter (fun z : Cube N => z.card < r)) ∪ L := by
        ext z
        simp only [hL_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hz
          rcases lt_or_eq_of_le (hA_le z hz) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hz, h⟩
        · rintro (h | ⟨hz, _⟩)
          · exact hA_full z h
          · exact hz
      have hdisj : Disjoint (Finset.univ.filter (fun z : Cube N => z.card < r)) L := by
        rw [Finset.disjoint_left]; intro z hz hzL
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have := (Finset.mem_filter.mp hzL).2; omega
      have hAcard : A.card = binomPrefix N r + t := by
        rw [hAeq, Finset.card_union_of_disjoint hdisj, ← binomPrefix_eq_card_lt, ht_def]

      set IS := simplicialInitSeg N A.card with hIS_def
      have hlow : simplicialInitSeg N (binomPrefix N r) =
          Finset.univ.filter (fun z : Cube N => z.card < r) := by
        ext z
        simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and,
          rank_lt_binomPrefix_iff]
      have hIS_eq : IS = (Finset.univ.filter (fun z : Cube N => z.card < r))
          ∪ layerInitSeg N r t := by
        rw [hIS_def, hAcard, simplicialInitSeg_decomp ht_choose, hlow]

      have hIS_le : ∀ w ∈ IS, w.card ≤ r := by
        intro w hw; rw [hIS_eq] at hw
        rcases Finset.mem_union.mp hw with h | h
        · exact le_of_lt (Finset.mem_filter.mp h).2
        · exact le_of_eq (layerInitSeg_uniform w h)
      have hIS_full : ∀ z : Cube N, z.card < r → z ∈ IS := by
        intro z hz; rw [hIS_eq]
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      have hIS_slice : IS.filter (fun z => z.card = r) = layerInitSeg N r t := by
        ext z
        constructor
        · intro hz
          rcases Finset.mem_filter.mp hz with ⟨hzIS, hzc⟩
          rw [hIS_eq] at hzIS
          rcases Finset.mem_union.mp hzIS with h | h
          · exact absurd (Finset.mem_filter.mp h).2 (by omega)
          · exact h
        · intro hz
          refine Finset.mem_filter.mpr ⟨?_, layerInitSeg_uniform z hz⟩
          rw [hIS_eq]; exact Finset.mem_union_right _ hz
      have h_shadow : (upperLayerShadow N r IS).card ≤ (upperLayerShadow N r A).card := by
        rw [upperLayerShadow_eq_filter_layer IS, upperLayerShadow_eq_filter_layer A,
          hIS_slice, ← hL_def]
        have hmin := upperLayerShadow_min hL
        rwa [← ht_def] at hmin
      have := neighborhood_card_le_of_layers_upperShadow_le hrpos hA_le hIS_le hA_full
        hIS_full h_shadow
      rw [hIS_def] at this
      exact this

lemma simplicialInitSeg_isFullyCompressed {N m : ℕ} :
    IsFullyCompressed (simplicialInitSeg N m) := by
  constructor
  ·
    intro x y hcard hy
    simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hlt : simplicialLt x y := by
      refine ⟨Or.inl hcard, ?_⟩
      simp only [simplicialLe, not_or]
      exact ⟨by omega, fun ⟨heq, _⟩ => by omega⟩
    exact lt_trans (rank_strictMono hlt) hy
  ·
    intro A' hshift
    obtain ⟨_, x, y, hx, hy, _, hlt, _⟩ := hshift
    simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hy (lt_trans (rank_strictMono hlt) hx)

theorem lowerSatDownFixed_descent_step {N : ℕ} (A : Finset (Cube N))
    (h : ¬ (IsCoordinateDownFixed A ∧ IsLowerLevelSaturated A)) :
    ∃ A' : Finset (Cube N), A'.card = A.card ∧
      (neighborhood 1 A').card ≤ (neighborhood 1 A).card ∧
      compressionPotential A' < compressionPotential A := by
  by_cases hdf : IsCoordinateDownFixed A
  · have hl : ¬ IsLowerLevelSaturated A := fun hlsat => h ⟨hdf, hlsat⟩
    obtain ⟨A', U, V, hmove⟩ := not_lowerLevelSaturated_exists_paperLevelBlock A hdf hl
    exact ⟨A', paperLevelBlockMove_card hmove,
      paperLevelBlockMove_neighborhood_card_le hmove, paperLevelBlockMove_potential_lt hmove⟩
  · unfold IsCoordinateDownFixed at hdf
    push Not at hdf
    obtain ⟨i, hi⟩ := hdf
    have hne : coordinateDown i A ≠ A := by
      intro heq
      have hspec := coordinateDown_spec i A
      rw [heq] at hspec
      exact hi hspec
    exact ⟨coordinateDown i A, coordinateDown_card_eq (coordinateDown_spec i A),
      coordinateDown_neighborhood_card_le (coordinateDown_spec i A),
      coordinateDown_potential_lt_of_ne i A hne⟩

lemma exists_lowerSatDownFixed_le_aux {N : ℕ} :
    ∀ n (A : Finset (Cube N)), compressionPotential A = n →
      ∃ A₁ : Finset (Cube N), IsCoordinateDownFixed A₁ ∧ IsLowerLevelSaturated A₁ ∧
        A₁.card = A.card ∧ (neighborhood 1 A₁).card ≤ (neighborhood 1 A).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA
    by_cases h : IsCoordinateDownFixed A ∧ IsLowerLevelSaturated A
    · exact ⟨A, h.1, h.2, rfl, le_rfl⟩
    · obtain ⟨A', hcard, hnbhd, hpot⟩ := lowerSatDownFixed_descent_step A h
      rw [hA] at hpot
      obtain ⟨A₁, hdf, hls, hc, hn⟩ := ih (compressionPotential A') hpot A' rfl
      exact ⟨A₁, hdf, hls, hc.trans hcard, hn.trans hnbhd⟩

lemma exists_fullyCompressed_le {N : ℕ} (A : Finset (Cube N)) :
    ∃ C : Finset (Cube N), IsFullyCompressed C ∧ C.card = A.card ∧
      (neighborhood 1 C).card ≤ (neighborhood 1 A).card := by
  obtain ⟨A₁, _hdf, hls, hc, hn⟩ :=
    exists_lowerSatDownFixed_le_aux (compressionPotential A) A rfl
  refine ⟨simplicialInitSeg N A₁.card, simplicialInitSeg_isFullyCompressed, ?_, ?_⟩
  · rw [card_simplicialInitSeg, min_eq_left (card_le_two_pow A₁), hc]
  · exact le_trans (simplicialInitSeg_neighborhood_le_of_lowerSaturated hls) hn

theorem simplicialInitSeg_neighborhood_card_min {N : ℕ} (A : Finset (Cube N)) :
    (neighborhood 1 (simplicialInitSeg N A.card)).card ≤ (neighborhood 1 A).card := by
  obtain ⟨C, hC, hCcard, hCnbhd⟩ := exists_fullyCompressed_le A
  have hCeq : C = simplicialInitSeg N C.card := fullyCompressed_eq_initSeg C hC
  rw [← hCcard, ← hCeq]
  exact hCnbhd

theorem compress_to_simplicial_pair {N : ℕ} (A B : Finset (Cube N)) :
    PairShadowCost N (simplicialInitSeg N A.card) (simplicialInitSeg N B.card)
      ≤ PairShadowCost N A B := by
  unfold PairShadowCost
  have hNA := simplicialInitSeg_neighborhood_card_min A
  have hNB := simplicialInitSeg_neighborhood_card_min B
  have hAcard : (simplicialInitSeg N A.card).card = A.card := by
    rw [card_simplicialInitSeg]; exact min_eq_left (card_le_two_pow A)
  have hBcard : (simplicialInitSeg N B.card).card = B.card := by
    rw [card_simplicialInitSeg]; exact min_eq_left (card_le_two_pow B)
  rw [hAcard, hBcard]
  exact Nat.add_le_add (max_le_max hNA le_rfl) (max_le_max hNB le_rfl)

theorem cascade_split_reaches_canonical {N : ℕ} (a b : ℕ)
    (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N) :
    ∃ A' B' : Finset (Cube N), IsCanonicalCascadePair A' B' ∧
      A'.card + B'.card = a + b ∧
      PairShadowCost N A' B'
        ≤ PairShadowCost N (simplicialInitSeg N a) (simplicialInitSeg N b) := by
  have htot : a + b ≤ 2 ^ (N + 1) := by
    have h2 : (2 : ℕ) ^ (N + 1) = 2 ^ N + 2 ^ N := by ring
    omega
  obtain ⟨p, q, hp, hq, hsum, hcasc⟩ := exists_cascade_split N (a + b) htot
  use simplicialInitSeg N p, simplicialInitSeg N q
  have hpcard : (simplicialInitSeg N p).card = p := by
    rw [card_simplicialInitSeg, min_eq_left hp]
  have hqcard : (simplicialInitSeg N q).card = q := by
    rw [card_simplicialInitSeg, min_eq_left hq]
  constructor
  · exact ⟨p, q, by rw [hpcard, hqcard, hsum]; exact hcasc, rfl, rfl⟩
  · constructor
    · rw [hpcard, hqcard]
      exact hsum
    · let A := simplicialInitSeg N a
      let B := simplicialInitSeg N b
      let F := embeddedPair N A B
      have hFcard : F.card = a + b := by
        rw [embeddedPair_card, card_simplicialInitSeg, card_simplicialInitSeg]
        · rw [min_eq_left ha, min_eq_left hb]
      have hF_nbhd : PairShadowCost N A B = (neighborhood 1 F).card := by
        rw [PairShadowCost_initSeg_eq_max_H ha hb]
        exact (neighborhood_embeddedPair_initSeg_card ha hb).symm
      let P := simplicialInitSeg N p
      let Q := simplicialInitSeg N q
      let C := embeddedPair N P Q
      have hC_is_init : C = simplicialInitSeg (N + 1) (a + b) := by
        symm
        apply embeddedPair_eq_of_slice_eq
        · rw [slice0_initSeg_eq]
          have h0card := (slice_card_eq_cascade hcasc).1
          rw [h0card]
        · rw [slice1_initSeg_eq]
          have h1card := (slice_card_eq_cascade hcasc).2
          rw [h1card]
      have hC_nbhd : PairShadowCost N P Q = (neighborhood 1 C).card := by
        rw [PairShadowCost_initSeg_eq_max_H hp hq]
        exact (neighborhood_embeddedPair_initSeg_card hp hq).symm
      have h_min := simplicialInitSeg_neighborhood_card_min F
      rw [hFcard] at h_min
      rw [← hC_is_init] at h_min
      rw [hF_nbhd, hC_nbhd]
      exact h_min

theorem pairedCompression_reaches_canonical {N : ℕ} (A B : Finset (Cube N)) :
    ∃ A' B' : Finset (Cube N), IsCanonicalCascadePair A' B' ∧
      A'.card + B'.card = A.card + B.card ∧
      PairShadowCost N A' B' ≤ PairShadowCost N A B := by
  have hphase1 :
      PairShadowCost N (simplicialInitSeg N A.card) (simplicialInitSeg N B.card)
        ≤ PairShadowCost N A B := compress_to_simplicial_pair A B
  obtain ⟨A', B', hcan, htot, hphase2⟩ :=
    cascade_split_reaches_canonical A.card B.card (card_le_two_pow A) (card_le_two_pow B)
  exact ⟨A', B', hcan, htot, le_trans hphase2 hphase1⟩

theorem franklFuredi_pairedCompression_exchange {N : ℕ} (A B : Finset (Cube N))
    (p q : ℕ) (hpq : CascadeSplit N (A.card + B.card) p q) :
    PairShadowCost N (simplicialInitSeg N p) (simplicialInitSeg N q) ≤
      PairShadowCost N A B := by
  obtain ⟨A', B', hcan, htot, hcost⟩ := pairedCompression_reaches_canonical A B
  obtain ⟨p', q', hpq', hA'eq, hB'eq⟩ := hcan
  rw [htot] at hpq'
  obtain ⟨hpp, hqq⟩ := cascadeSplit_unique hpq hpq'
  rw [hA'eq, hB'eq, ← hpp, ← hqq] at hcost
  exact hcost

end BooleanIsoperimetry

/-! ### Shadow -/
open scoped BigOperators

namespace BooleanIsoperimetry


theorem H_exchange_max_form_pos {N p q a b : ℕ}
    (hpq : CascadeSplit N (a + b) p q) (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N)
    (_hq_pos : 1 ≤ q) :
    max (H N p) q + max (H N q) p ≤ max (H N a) b + max (H N b) a := by
  have ha_card : (simplicialInitSeg N a).card = a := by rw [card_simplicialInitSeg, min_eq_left ha]
  have hb_card : (simplicialInitSeg N b).card = b := by rw [card_simplicialInitSeg, min_eq_left hb]
  have hpq_structural :
      CascadeSplit N ((simplicialInitSeg N a).card + (simplicialInitSeg N b).card) p q := by
    rwa [ha_card, hb_card]
  have h_FF := franklFuredi_pairedCompression_exchange (simplicialInitSeg N a)
    (simplicialInitSeg N b) p q hpq_structural
  have hp : p ≤ 2 ^ N := cascade_p_le hpq
  have hq : q ≤ 2 ^ N := cascade_q_le hpq
  rw [PairShadowCost_initSeg_eq_max_H hp hq,
      PairShadowCost_initSeg_eq_max_H ha hb] at h_FF
  exact h_FF

theorem H_shadow_LE_sum {N a b p q : ℕ}
    (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N)
    (hcasc : CascadeSplit N (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : a ≤ H N b) :
    H N p + H N q ≤ H N a + H N b := by
  have hp : p ≤ 2 ^ N := cascade_p_le hcasc
  have hq : q ≤ 2 ^ N := cascade_q_le hcasc
  have hmax := H_exchange_max_form_pos hcasc ha hb hq_pos
  rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc,
      boundaryCost_eq_case_le ha hba hcase] at hmax
  exact hmax

theorem H_shadow_GT_sum {N a b p q : ℕ}
    (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N)
    (hcasc : CascadeSplit N (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : H N b < a) :
    H N p + H N q ≤ H N a + a := by
  have hp : p ≤ 2 ^ N := cascade_p_le hcasc
  have hq : q ≤ 2 ^ N := cascade_q_le hcasc
  have hmax := H_exchange_max_form_pos hcasc ha hb hq_pos
  rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc,
      boundaryCost_eq_case_gt ha hba hcase] at hmax
  exact hmax

end BooleanIsoperimetry

/-! ### Harper -/
open scoped BigOperators

namespace BooleanIsoperimetry


noncomputable def boundaryCostH (N a b : ℕ) : ℕ :=
  max (H N a) b + max (H N b) a

lemma boundaryCostH_eq_H_add_slack (N a b : ℕ) :
    boundaryCostH N a b =
      H N a + H N b + (b - H N a) + (a - H N b) := by
  unfold boundaryCostH
  omega

lemma boundaryCostH_comm (N a b : ℕ) :
    boundaryCostH N a b = boundaryCostH N b a := by
  unfold boundaryCostH
  omega

lemma cascade_split_q_zero_total_le_one {n k p : ℕ}
    (h : CascadeSplit n k p 0) : k ≤ 1 := by
  rcases h with ⟨r, t, hc, _hp, hq⟩
  rcases hc with ⟨_hrle, ht, hk, hcanon⟩
  rcases r with _ | r
  · simp [cascadeSlice1Value, binomPrefix_zero] at hq
    simp [binomPrefix_zero] at hk
    have ht' : t ≤ 1 := by simpa using ht
    omega
  · rcases r with _ | r
    · simp [cascadeSlice1Value, binomPrefix_zero, choosePred] at hq
      simp [binomPrefix_succ, binomPrefix_zero] at hk
      omega
    · have hpos := one_le_binomPrefix_succ n r
      simp [cascadeSlice1Value, choosePred] at hq
      omega

lemma CascadeInterleaves.cascade {n p q a b : ℕ}
    (h_inter : CascadeInterleaves n p q a b) :
    CascadeSplit n (a + b) p q :=
  h_inter.1

lemma boundaryCost_le_of_lower_interleaves_step_live
    (n p q a b p0 p1 q0 q1 a0 a1 b0 b1 : ℕ)
    (_ : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    (ha_cap : a ≤ 2 ^ (n + 1)) (hb_cap : b ≤ 2 ^ (n + 1))
    (hba : b ≤ a)
    (hpq_casc : CascadeSplit (n + 1) (a + b) p q)
    (hp : CascadeSplit n p p0 p1) (hq : CascadeSplit n q q0 q1)
    (_ : CascadeSplit n a a0 a1) (hb : CascadeSplit n b b0 b1)
    (_ : ∀ l,
      splitPrefixMass n a0 b0 (l + 1) + splitPrefixMass n a1 b1 l
        ≤ splitPrefixMass n p0 q0 (l + 1) + splitPrefixMass n p1 q1 l) :
    max (H (n + 1) p) q + max (H (n + 1) q) p ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by

  have hp_cap : p ≤ 2 ^ (n + 1) := cascade_p_le hpq_casc
  have hq_cap : q ≤ 2 ^ (n + 1) := cascade_q_le hpq_casc
  by_cases hq_zero : q = 0
  · subst hq_zero
    have htot : a + b ≤ 1 := cascade_split_q_zero_total_le_one hpq_casc
    have hb0 : b = 0 := by omega
    subst hb0
    have ha_eq_p : a = p := by
      have hsum := cascade_split_add hpq_casc
      omega
    subst ha_eq_p
    exact le_rfl
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq_zero
    rw [canonical_boundaryCost_eq_H_add hp_cap hq_cap hq_pos hpq_casc]
    by_cases hcase : a ≤ H (n + 1) b
    · have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha_cap)
      rw [max_eq_left hbHa, max_eq_left hcase]
      exact BooleanIsoperimetry.H_shadow_LE_sum ha_cap hb_cap hpq_casc hq_pos hba hcase
    · push Not at hcase
      have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha_cap)
      rw [max_eq_left hbHa, max_eq_right (le_of_lt hcase)]
      exact BooleanIsoperimetry.H_shadow_GT_sum ha_cap hb_cap hpq_casc hq_pos hba hcase

lemma harper_macaulay_exchange_step (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ} (ha_cap : a ≤ 2 ^ (n + 1)) (hb_cap : b ≤ 2 ^ (n + 1))
    (hpq_casc : CascadeSplit (n + 1) (a + b) p q) :
    max (H (n + 1) p) q + max (H (n + 1) q) p ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by
  have hp_cap : p ≤ 2 ^ (n + 1) := cascade_p_le hpq_casc
  have hq_cap : q ≤ 2 ^ (n + 1) := cascade_q_le hpq_casc
  obtain ⟨p0, p1, _, _, _, hp⟩ := exists_cascade_split n p hp_cap
  obtain ⟨q0, q1, _, _, _, hq⟩ := exists_cascade_split n q hq_cap
  obtain ⟨a0, a1, _, _, _, ha⟩ := exists_cascade_split n a ha_cap
  obtain ⟨b0, b1, _, _, _, hb⟩ := exists_cascade_split n b hb_cap
  rcases le_total b a with hba | hab
  · have h_inter := canonicalSplit_interleaves ha_cap hb_cap hpq_casc
    have h_lower := CascadeInterleaves.lower_succ h_inter hp hq ha hb
    exact boundaryCost_le_of_lower_interleaves_step_live n p q a b
      p0 p1 q0 q1 a0 a1 b0 b1 ih ha_cap hb_cap hba hpq_casc hp hq ha hb h_lower
  · have hpq_casc' : CascadeSplit (n + 1) (b + a) p q := by
      rwa [Nat.add_comm a b] at hpq_casc
    have h_inter := canonicalSplit_interleaves hb_cap ha_cap hpq_casc'
    have h_lower := CascadeInterleaves.lower_succ h_inter hp hq hb ha
    have h := boundaryCost_le_of_lower_interleaves_step_live n p q b a
      p0 p1 q0 q1 b0 b1 a0 a1 ih hb_cap ha_cap hab hpq_casc' hp hq hb ha h_lower
    rw [Nat.add_comm (max (H (n + 1) a) b) (max (H (n + 1) b) a)]
    exact h

lemma harper_macaulay_LE_sum_pos (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  have hp_cap : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have hq_cap : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
  have hmax := harper_macaulay_exchange_step n ih ha hb hcasc
  have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
  rw [canonical_boundaryCost_eq_H_add hp_cap hq_cap hq_pos hcasc,
      max_eq_left hbHa, max_eq_left hcase] at hmax
  exact hmax

lemma harper_macaulay_GT_sum (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : H (n + 1) b < a) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + a := by
  have hp_cap : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have hq_cap : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
  have hmax := harper_macaulay_exchange_step n ih ha hb hcasc
  have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
  rw [canonical_boundaryCost_eq_H_add hp_cap hq_cap hq_pos hcasc,
      max_eq_left hbHa, max_eq_right (le_of_lt hcase)] at hmax
  exact hmax

lemma boundaryCost_le_of_LE_GT_sums (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ} (ha : a ≤ 2 ^ (n + 1)) (_hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q) (hba : b ≤ a) :
    max (H (n + 1) p) q + max (H (n + 1) q) p ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by
  have hp_cap : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have hq_cap : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
  by_cases hq_zero : q = 0
  · subst hq_zero
    have htot : a + b ≤ 1 := cascade_split_q_zero_total_le_one hcasc
    have hb0 : b = 0 := by omega
    subst hb0
    have ha_eq_p : a = p := by
      have hsum := cascade_split_add hcasc
      omega
    subst ha_eq_p
    exact le_rfl
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq_zero
    rw [canonical_boundaryCost_eq_H_add hp_cap hq_cap hq_pos hcasc]
    by_cases hcase : a ≤ H (n + 1) b
    · have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
      rw [max_eq_left hbHa, max_eq_left hcase]
      exact harper_macaulay_LE_sum_pos n ih ha _hb hcasc hq_pos hba hcase
    · push Not at hcase
      have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
      rw [max_eq_left hbHa, max_eq_right (le_of_lt hcase)]
      exact harper_macaulay_GT_sum n ih ha _hb hcasc hq_pos hba hcase

lemma boundaryCost_le_of_interleaves_core (n p q a b : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (h_inter : CascadeInterleaves (n + 1) p q a b) :
    max (H (n + 1) p) q + max (H (n + 1) q) p ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by
  have hpq_casc : CascadeSplit (n + 1) (a + b) p q := h_inter.cascade
  rcases le_total b a with hba | hab
  · exact boundaryCost_le_of_LE_GT_sums n ih ha hb hpq_casc hba
  · have hpq_casc' : CascadeSplit (n + 1) (b + a) p q := by
      rwa [Nat.add_comm a b] at hpq_casc
    have h := boundaryCost_le_of_LE_GT_sums n ih hb ha hpq_casc' hab
    rw [Nat.add_comm (max (H (n + 1) a) b) (max (H (n + 1) b) a)]
    exact h

lemma harper_macaulay_joint (n : ℕ) {a b p q : ℕ}
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + max (H (n + 1) b) a := by
  have h_inter := canonicalSplit_interleaves ha hb hcasc
  have h_mono := boundaryCost_le_of_interleaves_core n p q a b ih ha hb h_inter
  have h_b_le_H_a : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
  have max1 : max (H (n + 1) a) b = H (n + 1) a := max_eq_left h_b_le_H_a
  have h_p_ge_q : q ≤ p := cascade_q_le_p hcasc
  have h_p_le : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have h_q_le_H_p : q ≤ H (n + 1) p := le_trans h_p_ge_q (H_ge_self (n + 1) p h_p_le)
  have max2 : max (H (n + 1) p) q = H (n + 1) p := max_eq_left h_q_le_H_p
  have h_p_le_H_q : p ≤ H (n + 1) q := cascade_p_le_H_q hcasc hq_pos
  have max3 : max (H (n + 1) q) p = H (n + 1) q := max_eq_left h_p_le_H_q
  rw [max1, max2, max3] at h_mono
  exact h_mono

lemma harper_macaulay_window_le (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  have h := harper_macaulay_joint n ih ha hb hcasc hq_pos hba
  rwa [max_eq_left hcase] at h

lemma harper_macaulay_slack_gt (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : H (n + 1) b < a) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + a := by
  have h := harper_macaulay_joint n ih ha hb hcasc hq_pos hba
  rwa [max_eq_right hcase.le] at h

lemma harper_step_le_canonical_sum (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  by_cases hq : q = 0
  · have htotal : a + b ≤ 1 := by
      simpa [hq] using cascade_split_q_zero_total_le_one (by simpa [hq] using hcasc)
    have hb_zero : b = 0 := by omega
    subst b
    have ha_val : a = 0 ∨ a = 1 := by omega
    rcases ha_val with rfl | rfl
    · have hp_val : p = 0 := by have hsum := cascade_split_add hcasc; omega
      simp [hq, hp_val]
    · have hp_val : p = 1 := by have hsum := cascade_split_add hcasc; omega
      simp [hq, hp_val, H_zero, H_one]
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq
    exact harper_macaulay_window_le n ih ha hb hcasc hq_pos hba hcase

lemma harper_step_le_sum_form (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) :
    H (n + 2) (a + b) ≤ H (n + 1) a + H (n + 1) b := by
  obtain ⟨p, q, hp, hq, _hpq, hcasc⟩ :=
    exists_cascade_split (n + 1) (a + b) (by
      have hsum : a + b ≤ 2 ^ (n + 1) + 2 ^ (n + 1) := Nat.add_le_add ha hb
      have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
        rw [show n + 2 = n + 1 + 1 by omega, pow_succ]
        ring
      rwa [hpow])
  by_cases hq_zero : q = 0
  · have htotal : a + b ≤ 1 := by
      simpa [hq_zero] using cascade_split_q_zero_total_le_one (by simpa [hq_zero] using hcasc)
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · have hb_zero : b = 0 := by omega
      subst b
      simp [H_zero]
    · have hb_zero : b = 0 := by omega
      subst b
      simp [H_zero] at hcase
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq_zero
    have hcanon :
        H (n + 2) (a + b) = H (n + 1) p + H (n + 1) q := by
      have hsucc : H (n + 2) (a + b)
          = max (H (n + 1) p) q + max (H (n + 1) q) p := by
        rw [show n + 2 = n + 1 + 1 from rfl]
        exact H_succ_cascade hcasc
      have hcollapse :
          max (H (n + 1) p) q + max (H (n + 1) q) p =
            H (n + 1) p + H (n + 1) q :=
        canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc
      rw [hsucc, hcollapse]
    rw [hcanon]
    exact harper_step_le_canonical_sum n ih ha hb hcasc hba hcase

lemma harper_step_le (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) :
    H (n + 2) (a + b) ≤ H (n + 1) a + H (n + 1) b :=
  harper_step_le_sum_form n ih ha hb hba hcase

lemma harper_step_gt (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hba : b ≤ a) (hcase : H (n + 1) b < a) :
    H (n + 2) (a + b) ≤ H (n + 1) a + a := by
  have hab_le : a + b ≤ 2 ^ (n + 2) := by
    have h_pow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
      rw [pow_succ, Nat.mul_two]
    omega
  have ⟨p, q, hp, hq, _, hcasc⟩ := exists_cascade_split (n + 1) (a + b) hab_le
  have hH_succ := H_succ_cascade hcasc
  rw [hH_succ]
  by_cases hq_zero : q = 0
  · have htotal : a + b ≤ 1 := by
      simpa using cascade_split_q_zero_total_le_one (by simpa [hq_zero] using hcasc)
    have hb_zero : b = 0 := by omega
    subst b
    have a_pos : 0 < a := by
      have H_b_zero : H (n + 1) 0 = 0 := H_zero (n + 1)
      omega
    have ha_val : a = 1 := by omega
    subst a
    have hp_val : p = 1 := by have hsum := cascade_split_add hcasc; omega
    simp [hq_zero, hp_val, H_zero, H_one]
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq_zero
    rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc]
    exact harper_macaulay_slack_gt n ih ha hb hcasc hq_pos hba hcase

lemma harper_step_total_le_case (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hba : b ≤ a) :
    H (n + 2) (a + b) ≤ boundaryCostH (n + 1) a b := by
  rw [boundaryCostH_eq_H_add_slack]
  have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
  by_cases hcase : a ≤ H (n + 1) b
  · have h := harper_step_le n ih ha hb hba hcase
    omega
  · have hcase' : H (n + 1) b < a := Nat.lt_of_not_le hcase
    have h := harper_step_gt n ih ha hb hba hcase'
    omega

lemma harper_step_total (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1)) :
    H (n + 2) (a + b) ≤ boundaryCostH (n + 1) a b := by
  rcases le_total b a with hba | hab
  · exact harper_step_total_le_case n ih ha hb hba
  · rw [boundaryCostH_comm, Nat.add_comm a b]
    exact harper_step_total_le_case n ih hb ha hab

lemma harper_extremal_step_nested_pos (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q) :
    H (n + 1) p + H (n + 1) q ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by
  by_cases hq_zero : q = 0
  · have hp : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
    have hq : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
    obtain ⟨p0, p1, hp0, hp1, _hp_add, hp_split⟩ := exists_cascade_split n p hp
    obtain ⟨q0, q1, hq0, hq1, _hq_add, hq_split⟩ := exists_cascade_split n q hq
    obtain ⟨a0, a1, ha0, ha1, _ha_add, ha_split⟩ := exists_cascade_split n a ha
    obtain ⟨b0, b1, hb0, hb1, _hb_add, hb_split⟩ := exists_cascade_split n b hb
    have hzero :=
      harper_extremal_step_nested_q_zero n ih ha hb hcasc hq_zero
        hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1
        hp_split hq_split ha_split hb_split
    rw [H_succ_cascade hp_split, H_succ_cascade hq_split,
      H_succ_cascade ha_split, H_succ_cascade hb_split]
    exact le_trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)) hzero
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq_zero
    have hp : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
    have hq : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
    have htotal := harper_step_total n ih ha hb
    have hsucc := H_succ_cascade hcasc
    have hcanon := canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc
    rw [hsucc, hcanon] at htotal
    exact htotal

lemma harper_extremal_step_nested (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hp0 : p0 ≤ 2 ^ n) (hp1 : p1 ≤ 2 ^ n)
    (hq0 : q0 ≤ 2 ^ n) (hq1 : q1 ≤ 2 ^ n)
    (ha0 : a0 ≤ 2 ^ n) (ha1 : a1 ≤ 2 ^ n)
    (hb0 : b0 ≤ 2 ^ n) (hb1 : b1 ≤ 2 ^ n)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    max (max (H n p0) p1 + max (H n p1) p0) q +
    max (max (H n q0) q1 + max (H n q1) q0) p ≤
    max (max (H n a0) a1 + max (H n a1) a0) b +
    max (max (H n b0) b1 + max (H n b1) b0) a := by
  by_cases hq_zero : q = 0
  · exact harper_extremal_step_nested_q_zero n ih ha hb hcasc hq_zero
      hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1
      hp_split hq_split ha_split hb_split
  · have hq_pos : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq_zero)
    have hp : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
    have hq : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
    have hpos := harper_extremal_step_nested_pos n ih ha hb hcasc
    rw [← H_succ_cascade hp_split, ← H_succ_cascade hq_split,
        ← H_succ_cascade ha_split, ← H_succ_cascade hb_split]
    rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc]
    exact hpos

lemma harper_extremal_step (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q) :
    max (H (n + 1) p) q + max (H (n + 1) q) p ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by
  have hp : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have hq : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
  obtain ⟨p0, p1, hp0, hp1, _, hp_split⟩ := exists_cascade_split n p hp
  obtain ⟨q0, q1, hq0, hq1, _, hq_split⟩ := exists_cascade_split n q hq
  obtain ⟨a0, a1, ha0, ha1, _, ha_split⟩ := exists_cascade_split n a ha
  obtain ⟨b0, b1, hb0, hb1, _, hb_split⟩ := exists_cascade_split n b hb
  have h_nested := harper_extremal_step_nested n ih ha hb hcasc
    hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1
    hp_split hq_split ha_split hb_split
  rwa [← H_succ_cascade hp_split, ← H_succ_cascade hq_split,
       ← H_succ_cascade ha_split, ← H_succ_cascade hb_split] at h_nested

lemma harper_nested_g_le (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hp : p ≤ 2 ^ (n + 1)) (hq : q ≤ 2 ^ (n + 1))
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a)
    (hcase : a ≤ H (n + 1) b)
    (_ : p + q = a + b)
    (hcasc : CascadeSplit (n + 1) (a + b) p q) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  have hL := harper_extremal_step n ih ha hb hcasc
  rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc] at hL
  have hga : a ≤ H (n + 1) a := H_ge_self (n + 1) a ha
  have m1 : max (H (n + 1) a) b = H (n + 1) a := max_eq_left (le_trans hb_le_a hga)
  have m2 : max (H (n + 1) b) a = H (n + 1) b := max_eq_left hcase
  rw [m1, m2] at hL
  exact hL

lemma harper_nested_g_gt (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hp : p ≤ 2 ^ (n + 1)) (hq : q ≤ 2 ^ (n + 1))
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a)
    (hcase : H (n + 1) b < a)
    (_ : p + q = a + b)
    (hcasc : CascadeSplit (n + 1) (a + b) p q) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + a := by
  have hL := harper_extremal_step n ih ha hb hcasc
  rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc] at hL
  have hga : a ≤ H (n + 1) a := H_ge_self (n + 1) a ha
  have m1 : max (H (n + 1) a) b = H (n + 1) a := max_eq_left (le_trans hb_le_a hga)
  have m2 : max (H (n + 1) b) a = a := max_eq_right (le_of_lt hcase)
  rw [m1, m2] at hL
  exact hL

lemma harper_subadd_le_cascade_pos_succ_nested_core
    (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hp : p ≤ 2 ^ (n + 1)) (hq : q ≤ 2 ^ (n + 1))
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a)
    (hcase : a ≤ H n b0 + if 1 ≤ b1 then H n b1 else b0)
    (hpq : p + q = a + b)
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hp0 : p0 ≤ 2 ^ n) (_ : p1 ≤ 2 ^ n)
    (hq0 : q0 ≤ 2 ^ n) (_ : q1 ≤ 2 ^ n)
    (ha0 : a0 ≤ 2 ^ n) (_ : a1 ≤ 2 ^ n)
    (hb0 : b0 ≤ 2 ^ n) (_ : b1 ≤ 2 ^ n)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    H n p0 + (if 1 ≤ p1 then H n p1 else p0) +
        (H n q0 + (if 1 ≤ q1 then H n q1 else q0)) ≤
      H n a0 + (if 1 ≤ a1 then H n a1 else a0) +
        (H n b0 + (if 1 ≤ b1 then H n b1 else b0)) := by
  have ep : H n p0 + (if 1 ≤ p1 then H n p1 else p0) = H (n + 1) p := by
    rw [← H_succ_cascade_expand hp_split hp0]; exact (H_succ_cascade hp_split).symm
  have eq' : H n q0 + (if 1 ≤ q1 then H n q1 else q0) = H (n + 1) q := by
    rw [← H_succ_cascade_expand hq_split hq0]; exact (H_succ_cascade hq_split).symm
  have ea : H n a0 + (if 1 ≤ a1 then H n a1 else a0) = H (n + 1) a := by
    rw [← H_succ_cascade_expand ha_split ha0]; exact (H_succ_cascade ha_split).symm
  have eb : H n b0 + (if 1 ≤ b1 then H n b1 else b0) = H (n + 1) b := by
    rw [← H_succ_cascade_expand hb_split hb0]; exact (H_succ_cascade hb_split).symm
  rw [eb] at hcase
  rw [ep, eq', ea, eb]
  exact harper_nested_g_le n ih ha hb hp hq hq_pos hb_le_a hcase hpq hcasc

lemma harper_subadd_le_cascade_pos_succ_nested
    (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hp : p ≤ 2 ^ (n + 1)) (hq : q ≤ 2 ^ (n + 1))
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a)
    (hcase : a ≤ max (H n b0) b1 + max (H n b1) b0)
    (hpq : p + q = a + b)
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hp0 : p0 ≤ 2 ^ n) (hp1 : p1 ≤ 2 ^ n)
    (hq0 : q0 ≤ 2 ^ n) (hq1 : q1 ≤ 2 ^ n)
    (ha0 : a0 ≤ 2 ^ n) (ha1 : a1 ≤ 2 ^ n)
    (hb0 : b0 ≤ 2 ^ n) (hb1 : b1 ≤ 2 ^ n)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    max (H n p0) p1 + max (H n p1) p0 +
        (max (H n q0) q1 + max (H n q1) q0) ≤
      max (H n a0) a1 + max (H n a1) a0 +
        (max (H n b0) b1 + max (H n b1) b0) := by
  rw [H_succ_cascade_expand hp_split hp0]
  rw [H_succ_cascade_expand hq_split hq0]
  rw [H_succ_cascade_expand ha_split ha0]
  rw [H_succ_cascade_expand hb_split hb0]
  have hcase_rewritten : a ≤ H n b0 + if 1 ≤ b1 then H n b1 else b0 := by
    rwa [← H_succ_cascade_expand hb_split hb0]
  exact harper_subadd_le_cascade_pos_succ_nested_core n ih ha hb hp hq hq_pos hb_le_a
    hcase_rewritten hpq hcasc hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1 hp_split hq_split ha_split hb_split

lemma harper_subadd_gt_cascade_pos_succ_nested_core
    (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hp : p ≤ 2 ^ (n + 1)) (hq : q ≤ 2 ^ (n + 1))
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a)
    (hcase : H n b0 + (if 1 ≤ b1 then H n b1 else b0) < a)
    (hpq : p + q = a + b)
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hp0 : p0 ≤ 2 ^ n) (_ : p1 ≤ 2 ^ n)
    (hq0 : q0 ≤ 2 ^ n) (_ : q1 ≤ 2 ^ n)
    (ha0 : a0 ≤ 2 ^ n) (_ : a1 ≤ 2 ^ n)
    (hb0 : b0 ≤ 2 ^ n) (_ : b1 ≤ 2 ^ n)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    H n p0 + (if 1 ≤ p1 then H n p1 else p0) +
        (H n q0 + (if 1 ≤ q1 then H n q1 else q0)) ≤
      H n a0 + (if 1 ≤ a1 then H n a1 else a0) + a := by
  have ep : H n p0 + (if 1 ≤ p1 then H n p1 else p0) = H (n + 1) p := by
    rw [← H_succ_cascade_expand hp_split hp0]; exact (H_succ_cascade hp_split).symm
  have eq' : H n q0 + (if 1 ≤ q1 then H n q1 else q0) = H (n + 1) q := by
    rw [← H_succ_cascade_expand hq_split hq0]; exact (H_succ_cascade hq_split).symm
  have ea : H n a0 + (if 1 ≤ a1 then H n a1 else a0) = H (n + 1) a := by
    rw [← H_succ_cascade_expand ha_split ha0]; exact (H_succ_cascade ha_split).symm
  have eb : H n b0 + (if 1 ≤ b1 then H n b1 else b0) = H (n + 1) b := by
    rw [← H_succ_cascade_expand hb_split hb0]; exact (H_succ_cascade hb_split).symm
  rw [eb] at hcase
  rw [ep, eq', ea]
  exact harper_nested_g_gt n ih ha hb hp hq hq_pos hb_le_a hcase hpq hcasc

lemma harper_subadd_gt_cascade_pos_succ_nested
    (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hp : p ≤ 2 ^ (n + 1)) (hq : q ≤ 2 ^ (n + 1))
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a)
    (hcase : max (H n b0) b1 + max (H n b1) b0 < a)
    (hpq : p + q = a + b)
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hp0 : p0 ≤ 2 ^ n) (hp1 : p1 ≤ 2 ^ n)
    (hq0 : q0 ≤ 2 ^ n) (hq1 : q1 ≤ 2 ^ n)
    (ha0 : a0 ≤ 2 ^ n) (ha1 : a1 ≤ 2 ^ n)
    (hb0 : b0 ≤ 2 ^ n) (hb1 : b1 ≤ 2 ^ n)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    max (H n p0) p1 + max (H n p1) p0 +
        (max (H n q0) q1 + max (H n q1) q0) ≤
      max (H n a0) a1 + max (H n a1) a0 + a := by
  rw [H_succ_cascade_expand hp_split hp0]
  rw [H_succ_cascade_expand hq_split hq0]
  rw [H_succ_cascade_expand ha_split ha0]
  have hcase_rewritten : H n b0 + (if 1 ≤ b1 then H n b1 else b0) < a := by
    rwa [← H_succ_cascade_expand hb_split hb0]
  exact harper_subadd_gt_cascade_pos_succ_nested_core n ih ha hb hp hq hq_pos hb_le_a
    hcase_rewritten hpq hcasc hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1 hp_split hq_split ha_split hb_split

lemma harper_subadd_le_cascade_pos
    (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hp : p ≤ 2 ^ n) (hq : q ≤ 2 ^ n)
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a) (hcase : a ≤ H n b)
    (hpq : p + q = a + b) (hcasc : CascadeSplit n (a + b) p q) :
    H n p + H n q ≤ H n a + H n b := by
  rcases n with _ | n
  · have hq_eq : q = 1 := by omega
    have hp_ge : q ≤ p := cascade_q_le_p hcasc
    have hp_eq : p = 1 := by omega
    have hab : a + b = 2 := by omega
    have ha_eq : a = 1 := by omega
    have hb_eq : b = 1 := by omega
    subst q
    subst p
    subst a
    subst b
    rfl
  · obtain ⟨p0, p1, hp0, hp1, _, hp_split⟩ := exists_cascade_split n p hp
    obtain ⟨q0, q1, hq0, hq1, _, hq_split⟩ := exists_cascade_split n q hq
    obtain ⟨a0, a1, ha0, ha1, _, ha_split⟩ := exists_cascade_split n a ha
    obtain ⟨b0, b1, hb0, hb1, _, hb_split⟩ := exists_cascade_split n b hb
    have hcase' :
        a ≤ max (H n b0) b1 + max (H n b1) b0 := by
      simpa [H_succ_cascade hb_split] using hcase
    have hnested :=
      harper_subadd_le_cascade_pos_succ_nested n ih
        ha hb hp hq hq_pos hb_le_a hcase' hpq hcasc
        hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1
        hp_split hq_split ha_split hb_split
    simpa [H_succ_cascade hp_split, H_succ_cascade hq_split,
      H_succ_cascade ha_split, H_succ_cascade hb_split] using hnested

lemma harper_subadd_gt_cascade_pos
    (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hp : p ≤ 2 ^ n) (hq : q ≤ 2 ^ n)
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a) (hcase : H n b < a)
    (hpq : p + q = a + b) (hcasc : CascadeSplit n (a + b) p q) :
    H n p + H n q ≤ H n a + a := by
  rcases n with _ | n
  · have hq_eq : q = 1 := by omega
    have hp_ge : q ≤ p := cascade_q_le_p hcasc
    have hp_eq : p = 1 := by omega
    have hab : a + b = 2 := by omega
    have ha_eq : a = 1 := by omega
    have hb_eq : b = 1 := by omega
    subst q
    subst p
    subst a
    subst b
    have hge : 1 ≤ H 0 1 := H_ge_self 0 1 (by norm_num)
    omega
  · obtain ⟨p0, p1, hp0, hp1, _, hp_split⟩ := exists_cascade_split n p hp
    obtain ⟨q0, q1, hq0, hq1, _, hq_split⟩ := exists_cascade_split n q hq
    obtain ⟨a0, a1, ha0, ha1, _, ha_split⟩ := exists_cascade_split n a ha
    obtain ⟨b0, b1, hb0, hb1, _, hb_split⟩ := exists_cascade_split n b hb
    have hcase' :
        max (H n b0) b1 + max (H n b1) b0 < a := by
      simpa [H_succ_cascade hb_split] using hcase
    have hnested :=
      harper_subadd_gt_cascade_pos_succ_nested n ih
        ha hb hp hq hq_pos hb_le_a hcase' hpq hcasc
        hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1
        hp_split hq_split ha_split hb_split
    simpa [H_succ_cascade hp_split, H_succ_cascade hq_split,
      H_succ_cascade ha_split] using hnested

lemma harper_subadd_le
    (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n)
    (hb_le_a : b ≤ a) (hcase : a ≤ H n b) :
    H (n + 1) (a + b) ≤ H n a + H n b := by
  have hab : a + b ≤ 2 ^ (n + 1) := by
    calc a + b ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ha hb
      _ = 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring
  obtain ⟨p, q, hp, hq, hpq, hcasc⟩ := exists_cascade_split n (a + b) hab
  rw [H_succ_cascade hcasc]
  by_cases hq_pos : 1 ≤ q
  · rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc]
    exact harper_subadd_le_cascade_pos n ih ha hb hp hq hq_pos hb_le_a hcase hpq hcasc
  · push Not at hq_pos
    have hq0 : q = 0 := by omega
    subst hq0
    have hpq_zero : p = a + b := by omega
    have hmax1 : max (H n p) 0 = H n p := max_eq_left (Nat.zero_le _)
    have hmax2 : max (H n 0) p = p := by rw [H_zero n]; exact max_eq_right (Nat.zero_le _)
    rw [hmax1, hmax2]
    have h_q_zero := harper_bc_min_q_zero_core n ha hb hp hb_le_a hpq_zero hcasc
    have h_bc := boundaryCost_eq_case_le ha hb_le_a hcase
    omega

lemma harper_subadd_gt
    (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n)
    (hb_le_a : b ≤ a) (hcase : H n b < a) :
    H (n + 1) (a + b) ≤ H n a + a := by
  have hab : a + b ≤ 2 ^ (n + 1) := by
    calc a + b ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ha hb
      _ = 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring
  obtain ⟨p, q, hp, hq, hpq, hcasc⟩ := exists_cascade_split n (a + b) hab
  rw [H_succ_cascade hcasc]
  by_cases hq_pos : 1 ≤ q
  · rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc]
    exact harper_subadd_gt_cascade_pos n ih ha hb hp hq hq_pos hb_le_a hcase hpq hcasc
  · push Not at hq_pos
    have hq0 : q = 0 := by omega
    subst hq0
    have hpq_zero : p = a + b := by omega
    have hmax1 : max (H n p) 0 = H n p := max_eq_left (Nat.zero_le _)
    have hmax2 : max (H n 0) p = p := by rw [H_zero n]; exact max_eq_right (Nat.zero_le _)
    rw [hmax1, hmax2]
    have h_q_zero := harper_bc_min_q_zero_core n ha hb hp hb_le_a hpq_zero hcasc
    have h_bc := boundaryCost_eq_case_gt ha hb_le_a hcase
    omega

lemma harper_bc_min_case_le
    (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hp : p ≤ 2 ^ n) (hq : q ≤ 2 ^ n)
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a) (hcase : a ≤ H n b)
    (_ : p + q = a + b) (hcasc : CascadeSplit n (a + b) p q) :
    H n p + H n q ≤ H n a + H n b := by
  have hsucc := H_succ_cascade hcasc
  have hcb := canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc
  have key := harper_subadd_le n ih ha hb hb_le_a hcase
  rw [hsucc, hcb] at key
  exact key

lemma harper_bc_min_case_gt
    (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hp : p ≤ 2 ^ n) (hq : q ≤ 2 ^ n)
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a) (hcase : H n b < a)
    (_ : p + q = a + b) (hcasc : CascadeSplit n (a + b) p q) :
    H n p + H n q ≤ H n a + a := by
  have hsucc := H_succ_cascade hcasc
  have hcb := canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc
  have key := harper_subadd_gt n ih ha hb hb_le_a hcase
  rw [hsucc, hcb] at key
  exact key

lemma harper_bc_min (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hp : p ≤ 2 ^ n) (hq : q ≤ 2 ^ n)
    (hpq : p + q = a + b) (hcasc : CascadeSplit n (a + b) p q) :
    max (H n p) q + max (H n q) p ≤ max (H n a) b + max (H n b) a := by
  cases le_total b a with
  | inl hb_le_a =>
    by_cases hq_pos : 1 ≤ q
    · rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc]
      by_cases hcase : a ≤ H n b
      · rw [boundaryCost_eq_case_le ha hb_le_a hcase]
        exact harper_bc_min_case_le n ih ha hb hp hq hq_pos hb_le_a hcase hpq hcasc
      · push Not at hcase
        rw [boundaryCost_eq_case_gt ha hb_le_a hcase]
        exact harper_bc_min_case_gt n ih ha hb hp hq hq_pos hb_le_a hcase hpq hcasc
    · push Not at hq_pos
      have hq0 : q = 0 := by omega
      subst hq0
      have hpq_zero : p = a + b := by omega
      have hmax1 : max (H n p) 0 = H n p := max_eq_left (Nat.zero_le _)
      have hmax2 : max (H n 0) p = p := by rw [H_zero n]; exact max_eq_right (Nat.zero_le _)
      rw [hmax1, hmax2]
      exact harper_bc_min_q_zero_core n ha hb hp hb_le_a hpq_zero hcasc
  | inr ha_le_b =>
    rw [boundaryCost_comm n a b]
    have hpq_symm : p + q = b + a := by omega
    have hcasc_symm : CascadeSplit n (b + a) p q := by
      simpa [Nat.add_comm] using hcasc
    by_cases hq_pos : 1 ≤ q
    · rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc]
      by_cases hcase : b ≤ H n a
      · rw [boundaryCost_eq_case_le hb ha_le_b hcase]
        exact harper_bc_min_case_le n ih hb ha hp hq hq_pos ha_le_b hcase hpq_symm hcasc_symm
      · push Not at hcase
        rw [boundaryCost_eq_case_gt hb ha_le_b hcase]
        exact harper_bc_min_case_gt n ih hb ha hp hq hq_pos ha_le_b hcase hpq_symm hcasc_symm
    · push Not at hq_pos
      have hq0 : q = 0 := by omega
      subst hq0
      have hpq_zero : p = b + a := by omega
      have hmax1 : max (H n p) 0 = H n p := max_eq_left (Nat.zero_le _)
      have hmax2 : max (H n 0) p = p := by rw [H_zero n]; exact max_eq_right (Nat.zero_le _)
      rw [hmax1, hmax2]
      exact harper_bc_min_q_zero_core n hb ha hp ha_le_b hpq_zero hcasc_symm

lemma harper_core :
    ∀ (n a b : ℕ), a ≤ 2 ^ n → b ≤ 2 ^ n →
      H (n + 1) (a + b) ≤ max (H n a) b + max (H n b) a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b ha hb
    have hS : a + b ≤ 2 ^ (n + 1) := by
      have h2 : (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
      omega
    obtain ⟨p, q, hp, hq, hpq, hcasc⟩ := exists_cascade_split n (a + b) hS
    rw [H_succ_cascade hcasc]
    exact harper_bc_min n ih ha hb hp hq hpq hcasc

noncomputable def boundaryCost (n a b : ℕ) : ℕ :=
  max (H n a) b + max (H n b) a

lemma interleaving_boundaryCost_mono
    {n p q a b : ℕ} (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n)
    (h_inter : CascadeInterleaves n p q a b) :
    boundaryCost n p q ≤ boundaryCost n a b := by
  obtain ⟨h_casc, _⟩ := h_inter
  have hpq : boundaryCost n p q = H (n + 1) (a + b) := by
    rw [boundaryCost]; exact (H_succ_cascade h_casc).symm
  rw [hpq]
  exact harper_core n a b ha hb

lemma H_inequality_core :
    ∀ (n a b : ℕ), a ≤ 2 ^ n → b ≤ 2 ^ n →
      H (n + 1) (a + b) ≤ max (H n a) b + max (H n b) a := by
  intro n a b ha hb
  have hab : a + b ≤ 2 ^ (n + 1) := by
    calc a + b ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ha hb
      _ = 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring
  obtain ⟨p, q, _, _, _, h_casc⟩ := exists_cascade_split n (a + b) hab
  have h_inter := canonicalSplit_interleaves ha hb h_casc
  have h_mono := interleaving_boundaryCost_mono ha hb h_inter
  have h_succ := H_succ_cascade h_casc
  unfold boundaryCost at h_mono
  rw [h_succ]
  exact h_mono

lemma macaulay_optimization {n a b p q : ℕ} (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n)
    (h_casc : CascadeSplit n (a + b) p q) :
    max (H n p) q + max (H n q) p ≤ max (H n a) b + max (H n b) a := by
  rw [← H_succ_cascade h_casc]
  exact H_inequality_core n a b ha hb

lemma H_split_opt {n a b : ℕ} (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) :
    max (H n (slice0 (simplicialInitSeg (n + 1) (a + b))).card)
        (slice1 (simplicialInitSeg (n + 1) (a + b))).card +
    max (H n (slice1 (simplicialInitSeg (n + 1) (a + b))).card)
        (slice0 (simplicialInitSeg (n + 1) (a + b))).card
    ≤ max (H n a) b + max (H n b) a := by
  have hab : a + b ≤ 2 ^ (n + 1) := by
    calc a + b ≤ 2 ^ n + 2 ^ n := add_le_add ha hb
      _ = 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring
  obtain ⟨p, q, _, _, _, h_split⟩ := exists_cascade_split n (a + b) hab
  have ⟨h0, h1⟩ := slice_card_eq_cascade h_split
  rw [h0, h1]
  exact macaulay_optimization ha hb h_split

lemma H_inequality (n a b : ℕ) (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) :
    H (n + 1) (a + b) ≤ max (H n a) b + max (H n b) a := by
  rw [H_succ_slice]
  exact H_split_opt ha hb

lemma initial_segment_optimal {n : ℕ} (k0 k1 : ℕ) (hk0 : k0 ≤ 2 ^ n) (hk1 : k1 ≤ 2 ^ n) :
    (neighborhood 1 (simplicialInitSeg (n + 1) (k0 + k1))).card ≤
    (neighborhood 1 (simplicialInitSeg n k0) ∪ simplicialInitSeg n k1).card +
    (neighborhood 1 (simplicialInitSeg n k1) ∪ simplicialInitSeg n k0).card := by
  change H (n + 1) (k0 + k1) ≤ _
  rw [neighborhood_initSeg_eq, neighborhood_initSeg_eq]
  rw [card_initSeg_union (H_le_cube n k0) hk1, card_initSeg_union (H_le_cube n k1) hk0]
  exact H_inequality n k0 k1 hk0 hk1

lemma card_cube_le {n : ℕ} (S : Finset (Cube n)) : S.card ≤ 2 ^ n := by
  convert S.card_le_univ using 1;
  norm_num +zetaDelta at *

lemma union_initSeg_card_le {n a b : ℕ} {B C : Finset (Cube n)}
    (hHa : (neighborhood 1 (simplicialInitSeg n a)).card ≤ (neighborhood 1 B).card)
    (hb : C.card = b) (hb2 : b ≤ 2 ^ n) :
    (neighborhood 1 (simplicialInitSeg n a) ∪ simplicialInitSeg n b).card ≤
      (neighborhood 1 B ∪ C).card := by
  have h_max : (neighborhood 1 (simplicialInitSeg n a) ∪ simplicialInitSeg n b).card ≤
      max (H n a) b := by
    rw [ neighborhood_initSeg_eq ];
    convert card_initSeg_union ( show H n a ≤ 2 ^ n from ?_ ) hb2 |> le_of_eq using 1;
    exact H_le_cube n a;
  refine h_max.trans ( max_le ?_ ?_ );
  · exact le_trans hHa ( Finset.card_mono ( Finset.subset_union_left ) );
  · exact hb ▸ Finset.card_le_card ( Finset.subset_union_right )

lemma harper_base (A : Finset (Cube 0)) (k : ℕ) (hk : A.card = k) :
    (neighborhood 1 (simplicialInitSeg 0 k)).card ≤ (neighborhood 1 A).card := by
  subst hk
  fin_cases A <;>
    simp +decide [simplicialInitSeg, Finset.filter_singleton, rank, simplicialLt, simplicialLe]

theorem harper_theorem (n : ℕ) (A : Finset (Cube n)) (k : ℕ) (hk : A.card = k) :
    (neighborhood 1 (simplicialInitSeg n k)).card ≤ (neighborhood 1 A).card := by
  revert A k
  induction n with
  | zero =>

    exact harper_base
  | succ n ih =>

    intro A k hk
    let A0 := slice0 A
    let A1 := slice1 A
    let k0 := A0.card
    let k1 := A1.card

    have ih0 := ih A0 k0 rfl
    have ih1 := ih A1 k1 rfl

    calc (neighborhood 1 (simplicialInitSeg (n + 1) k)).card
      _ = (neighborhood 1 (simplicialInitSeg (n + 1) (k0 + k1))).card := by
          rw [← hk, ← slice_card_add A]
      _ ≤ (neighborhood 1 (simplicialInitSeg n k0) ∪ simplicialInitSeg n k1).card +
          (neighborhood 1 (simplicialInitSeg n k1) ∪ simplicialInitSeg n k0).card := by
          exact initial_segment_optimal k0 k1 (card_cube_le A0) (card_cube_le A1)
      _ ≤ (neighborhood 1 A0 ∪ A1).card + (neighborhood 1 A1 ∪ A0).card := by
          exact Nat.add_le_add
            (union_initSeg_card_le ih0 rfl (card_cube_le A1))
            (union_initSeg_card_le ih1 rfl (card_cube_le A0))
      _ = (neighborhood 1 A).card := by
          rw [neighborhood_succ A]

end BooleanIsoperimetry

/-! ### Neighborhoods of arbitrary radius -/

namespace BooleanIsoperimetry

private lemma moRadiusTriangle {n : ℕ} (x y z : Cube n) :
    hDist x z ≤ hDist x y + hDist y z := by
  classical
  have hs : symmDiff x z ⊆ symmDiff x y ∪ symmDiff y z := by
    intro i hi
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hi ⊢
    tauto
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

private lemma moRadiusFlip {n : ℕ} (t : Cube n) (i : Fin n) (hi : i ∈ t) :
    symmDiff t {i} = t.erase i := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [Finset.mem_symmDiff, hi]
  · simp [Finset.mem_symmDiff, hj]

private lemma moRadiusZero {n : ℕ} (A : Finset (Cube n)) : neighborhood 0 A = A := by
  classical
  ext x
  simp [mem_neighborhood_iff, hDist, Finset.symmDiff_eq_empty]

/-- One coordinate flip towards the starting vertex removes exactly one disagreement. -/
private lemma moRadiusSucc {n : ℕ} (r : ℕ) (A : Finset (Cube n)) :
    neighborhood (r + 1) A = neighborhood 1 (neighborhood r A) := by
  classical
  ext y
  simp only [mem_neighborhood_iff]
  constructor
  · rintro ⟨x, hx, hxy⟩
    by_cases h : hDist x y ≤ r
    · exact ⟨y, ⟨x, hx, h⟩, by simp [hDist]⟩
    have hpos : 0 < (symmDiff x y).card := lt_of_le_of_lt (Nat.zero_le r) (lt_of_not_ge h)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    refine ⟨symmDiff {i} y, ⟨x, hx, ?_⟩, ?_⟩
    · unfold hDist at hxy ⊢
      rw [symmDiff_comm ({i} : Cube n) y, ← symmDiff_assoc,
        moRadiusFlip _ _ hi, Finset.card_erase_of_mem hi]
      omega
    · simp [hDist, symmDiff_symmDiff_cancel_right]
  · rintro ⟨z, ⟨x, hx, hxz⟩, hzy⟩
    exact ⟨x, hx, (moRadiusTriangle x z y).trans (Nat.add_le_add hxz hzy)⟩

theorem initSegRadius (n r l : ℕ) : neighborhood r (simplicialInitSeg n l) =
    simplicialInitSeg n (neighborhood r (simplicialInitSeg n l)).card := by
  induction r with
  | zero =>
    rw [moRadiusZero, card_simplicialInitSeg]
    ext x
    simp [simplicialInitSeg, rank_lt_two_pow]
  | succ r ih =>
    rw [moRadiusSucc r (simplicialInitSeg n l)]
    let B := neighborhood r (simplicialInitSeg n l)
    have hB : neighborhood 1 B = neighborhood 1 (simplicialInitSeg n B.card) :=
      congrArg (neighborhood 1) ih
    have hI : neighborhood 1 (simplicialInitSeg n B.card) =
        simplicialInitSeg n (neighborhood 1 (simplicialInitSeg n B.card)).card :=
      neighborhood_initSeg_eq
    exact hB.trans (hI.trans (congrArg (fun s : Finset (Cube n) => simplicialInitSeg n s.card) hB.symm))

theorem harperRadius (r : ℕ) {n : ℕ} (A : Finset (Cube n)) :
    (neighborhood r (simplicialInitSeg n A.card)).card ≤ (neighborhood r A).card := by
  induction r with
  | zero =>
    rw [moRadiusZero, moRadiusZero, card_simplicialInitSeg]
    exact min_le_left _ _
  | succ r ih =>
    rw [moRadiusSucc r (simplicialInitSeg n A.card), moRadiusSucc r A]
    calc
      _ = H n (neighborhood r (simplicialInitSeg n A.card)).card :=
        congrArg (fun s : Finset (Cube n) => (neighborhood 1 s).card) (initSegRadius n r A.card)
      _ ≤ H n (neighborhood r A).card := H_mono ih
      _ ≤ _ := harper_theorem n (neighborhood r A) _ rfl

end BooleanIsoperimetry

namespace BooleanIsoperimetry

/-- Vertices that are within distance `k` of every member of the family. -/
noncomputable def moCommon {n : ℕ} (k : ℕ) (A : Finset (Cube n)) : Finset (Cube n) :=
  Finset.univ.filter fun x => ∀ y ∈ A, hDist y x ≤ k

private lemma moMemCommon {n k : ℕ} {A : Finset (Cube n)} {x : Cube n} :
    x ∈ moCommon k A ↔ ∀ y ∈ A, hDist y x ≤ k := by
  simp [moCommon]

private lemma moDistSum {n : ℕ} (x y : Cube n) : hDist x y + hDist x yᶜ = n := by
  classical
  have h : symmDiff x yᶜ = (symmDiff x y)ᶜ := by
    ext i
    simp only [Finset.mem_symmDiff, Finset.mem_compl]
    tauto
  unfold hDist
  rw [h, Finset.card_add_card_compl, Fintype.card_fin]

private lemma moOpposite {n k : ℕ} (hk : k < n) (A : Finset (Cube n)) (x : Cube n) :
    x ∈ moCommon k A ↔ xᶜ ∉ neighborhood (n - k - 1) A := by
  rw [moMemCommon, mem_neighborhood_iff]
  constructor
  · intro h ⟨y, hy, hd⟩
    have := h y hy
    have := moDistSum y x
    omega
  · intro h y hy
    by_contra! hd
    apply h
    refine ⟨y, hy, ?_⟩
    have := moDistSum y x
    omega

private lemma moCommonCard {n k : ℕ} (hk : k < n) (A : Finset (Cube n)) :
    (moCommon k A).card = Fintype.card (Cube n) - (neighborhood (n - k - 1) A).card := by
  classical
  have h : (moCommon k A).image (fun x : Cube n => xᶜ) = (neighborhood (n - k - 1) A)ᶜ := by
    ext x
    rw [Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (moOpposite hk A y).mp hy
    · intro hx
      refine ⟨xᶜ, (moOpposite hk A xᶜ).mpr ?_, compl_compl x⟩
      simpa using hx
  calc
    (moCommon k A).card = ((moCommon k A).image (fun x : Cube n => xᶜ)).card :=
      (Finset.card_image_of_injective _ compl_injective).symm
    _ = _ := by rw [h, Finset.card_compl]

private lemma moCommonFull {n k : ℕ} (hk : n ≤ k) (A : Finset (Cube n)) :
    moCommon k A = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true, moMemCommon]
  intro y _
  have := moDistSum y x
  omega

/-- Taking the antipode reverses both comparisons in the simplicial order. -/
private lemma moOppositeLe {n : ℕ} {x y : Cube n} (h : simplicialLe x y) :
    simplicialLe yᶜ xᶜ := by
  classical
  have hc (z : Cube n) : z.card + zᶜ.card = n := by
    simp
  have hv (z : Cube n) : cubeToNat z + cubeToNat zᶜ = cubeToNat (Finset.univ : Cube n) := by
    exact Finset.sum_add_sum_compl z (fun i : Fin n => 2 ^ (i : ℕ))
  have hx := hc x
  have hy := hc y
  rcases h with h | ⟨he, hvxy⟩
  · exact Or.inl (by omega)
  · have hxv := hv x
    have hyv := hv y
    exact Or.inr ⟨by omega, by omega⟩

private lemma moCommonInitial {n k l : ℕ} :
    moCommon k (simplicialInitSeg n l) =
      simplicialInitSeg n (moCommon k (simplicialInitSeg n l)).card := by
  classical
  apply downwardClosed_eq_initSeg
  intro x y hxy hy
  by_cases hk : k < n
  · rw [moOpposite hk] at hy ⊢
    intro hx
    apply hy
    have hN := initSegRadius n (n - k - 1) l
    rw [hN] at hx ⊢
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, lt_of_le_of_lt (rank_mono (moOppositeLe hxy))
      (rank_lt_of_mem_simplicialInitSeg hx)⟩
  · rw [moCommonFull (Nat.le_of_not_gt hk)]
    exact Finset.mem_univ _

/-- Replacing a family by the equally large simplicial initial segment preserves the diameter
bound and weakly increases the number of vertices outside the family close to all its members. -/
theorem moBest {n k : ℕ} (A : Finset (Cube n))
    (hA : ∀ x ∈ A, ∀ y ∈ A, hDist x y ≤ k) :
    (∀ x ∈ simplicialInitSeg n A.card, ∀ y ∈ simplicialInitSeg n A.card, hDist x y ≤ k) ∧
    (moCommon k A \ A).card ≤
      (moCommon k (simplicialInitSeg n A.card) \ simplicialInitSeg n A.card).card := by
  classical
  let I := simplicialInitSeg n A.card
  have hIc : I.card = A.card := by
    apply (card_simplicialInitSeg).trans
    apply min_eq_left
    simpa using Finset.card_le_univ A
  have hC : (moCommon k A).card ≤ (moCommon k I).card := by
    by_cases hk : k < n
    · rw [moCommonCard hk, moCommonCard hk]
      have hN := harperRadius (n - k - 1) A
      change (neighborhood (n - k - 1) I).card ≤ _ at hN
      omega
    · rw [moCommonFull (Nat.le_of_not_gt hk), moCommonFull (Nat.le_of_not_gt hk)]
  have hAS : A ⊆ moCommon k A := fun _ hx => moMemCommon.mpr (fun y hy => hA y hy _ hx)
  have hlen := (Finset.card_le_card hAS).trans hC
  have hIS : I ⊆ moCommon k I := by
    intro x hx
    have hr := rank_lt_of_mem_simplicialInitSeg hx
    rw [moCommonInitial]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hr hlen⟩
  constructor
  · intro x hx y hy
    exact moMemCommon.mp (hIS hy) x hx
  · change (moCommon k A \ A).card ≤ (moCommon k I \ I).card
    rw [Finset.card_sdiff_of_subset hAS, Finset.card_sdiff_of_subset hIS, hIc]
    omega

end BooleanIsoperimetry

open OMA.S_mo_219466

private lemma moInitial_eq (n j : ℕ) : initial n j = BooleanIsoperimetry.simplicialInitSeg n j := by
  classical
  have hr (x : Vertex n) : (Finset.univ.filter
      (fun y => comesBeforeOrEq y x ∧ ¬comesBeforeOrEq x y)).card = BooleanIsoperimetry.rank x := by
    unfold BooleanIsoperimetry.rank
    apply congrArg Finset.card
    ext y
    constructor <;> intro hy <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  ext x
  simp only [initial, BooleanIsoperimetry.simplicialInitSeg, Finset.mem_filter,
    Finset.mem_univ, true_and, hr]

private lemma moOutside_eq {n : ℕ} (k : ℕ) (F : Finset (Vertex n)) :
    commonOutside k F = BooleanIsoperimetry.moCommon k F \ F := by
  classical
  unfold commonOutside BooleanIsoperimetry.moCommon
  apply congrArg (fun s : Finset (Vertex n) => s \ F)
  ext x
  constructor <;> intro hx <;>
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩

/-- A simplicial initial segment maximizes the common outside neighborhood. -/
theorem OMA.solution : type_of% @OMA.S_mo_219466.main := by
  classical
  intro n k l _ _ F hsize hdiam
  subst l
  rw [moInitial_eq, moOutside_eq, moOutside_eq]
  have hm := BooleanIsoperimetry.moBest F (k := k) hdiam
  refine ⟨?_, hm.1, hm.2⟩
  rw [BooleanIsoperimetry.card_simplicialInitSeg, min_eq_left]
  simpa using Finset.card_le_univ F
