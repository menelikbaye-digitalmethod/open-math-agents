-- Step oeis-a373633.R1.H1
-- Credit: @filandra (clone of merged proof of oeis-a373611.R1.H1)

import OMAReductions.R_oeis_a373633_R1

-- Step H1 of reduction oeis-a373611.R1 (reductions/oeis-a373611.R1.lean)
-- Credit: @julianibarz

namespace OMA.Proof_oeis_a373611_R1_H1

open Finset

lemma subset_sum_gap_condition {S : Finset ℕ} {m : ℕ}
    (hbound : ∀ d ∈ S, d ≤ m)
    (hrepr : ∀ k ≤ m, ∃ t ⊆ S, ∑ x ∈ t, x = k) :
    ∀ d ∈ S, d ≤ (∑ x ∈ S.filter (· < d), x) + 1 := by
  intro d hd
  by_contra! hlt
  set k := (∑ x ∈ S.filter (· < d), x) + 1
  have hkm : k ≤ m := le_trans (Nat.le_of_lt hlt) (hbound d hd)
  obtain ⟨t, htS, htsum⟩ := hrepr k hkm
  have htlt : t ⊆ S.filter (· < d) := by
    intro x hx
    refine mem_filter.mpr ⟨htS hx, ?_⟩
    by_contra! hdx
    have hle : x ≤ ∑ y ∈ t, y := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
    omega
  have hsumle : ∑ x ∈ t, x ≤ ∑ x ∈ S.filter (· < d), x :=
    sum_le_sum_of_subset htlt
  omega

lemma subset_sum_of_gap_condition (S : Finset ℕ)
    (hgap : ∀ d ∈ S, d ≤ (∑ x ∈ S.filter (· < d), x) + 1) :
    ∀ k ≤ ∑ x ∈ S, x, ∃ t ⊆ S, ∑ x ∈ t, x = k := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hS : S.Nonempty
    · set d := S.max' hS
      have hdS : d ∈ S := max'_mem S hS
      set S' := S.erase d
      have hS'_eq : S' = S.filter (· < d) := by
        ext x
        simp only [S', mem_erase, mem_filter]
        constructor
        · rintro ⟨hne, hx⟩
          exact ⟨hx, lt_of_le_of_ne (le_max' S x hx) hne⟩
        · rintro ⟨hx, hlt⟩
          exact ⟨ne_of_lt hlt, hx⟩
      have hgap' : ∀ a ∈ S', a ≤ (∑ x ∈ S'.filter (· < a), x) + 1 := by
        intro a ha
        have haS : a ∈ S := mem_of_mem_erase ha
        have had : a < d := lt_of_le_of_ne (le_max' S a haS) (mem_erase.mp ha).1
        have hfilt : S'.filter (· < a) = S.filter (· < a) := by
          ext x
          simp only [hS'_eq, mem_filter]
          constructor
          · rintro ⟨⟨hx, _⟩, hxa⟩
            exact ⟨hx, hxa⟩
          · rintro ⟨hx, hxa⟩
            exact ⟨⟨hx, lt_trans hxa had⟩, hxa⟩
        rw [hfilt]
        exact hgap a haS
      have hcard' : S'.card < n := by
        rw [← hn]
        exact card_erase_lt_of_mem hdS
      have ih' := ih S'.card hcard' S' hgap' rfl
      have hsum_eq : (∑ x ∈ S', x) + d = ∑ x ∈ S, x := sum_erase_add S id hdS
      have hd_le : d ≤ (∑ x ∈ S', x) + 1 := by
        rw [hS'_eq]
        exact hgap d hdS
      intro k hk
      by_cases hkle : k ≤ ∑ x ∈ S', x
      · obtain ⟨t, ht, htsum⟩ := ih' k hkle
        exact ⟨t, ht.trans (erase_subset d S), htsum⟩
      · obtain ⟨t, ht, htsum⟩ := ih' (k - d) (by omega)
        have hdt : d ∉ t := fun h => (mem_erase.mp (ht h)).1 rfl
        refine ⟨insert d t, insert_subset hdS (ht.trans (erase_subset d S)), ?_⟩
        rw [sum_insert hdt, htsum]
        omega
    · rw [not_nonempty_iff_eq_empty] at hS
      subst hS
      intro k hk
      simp at hk
      subst hk
      exact ⟨∅, empty_subset _, by simp⟩

end OMA.Proof_oeis_a373611_R1_H1

theorem OMA.solution : OMA.R_oeis_a373633_R1.H1 := by
  intro m q hm hq hqle
  have hmgap : ∀ d ∈ m.divisors, d ≤ (∑ x ∈ m.divisors.filter (· < d), x) + 1 :=
    OMA.Proof_oeis_a373611_R1_H1.subset_sum_gap_condition
      (fun d hd => Nat.le_of_dvd hm.1 (Nat.dvd_of_mem_divisors hd))
      hm.2
  have hmq_pos : 0 < m * q := Nat.mul_pos hm.1 hq
  have hmq_gap : ∀ d ∈ (m * q).divisors,
      d ≤ (∑ x ∈ (m * q).divisors.filter (· < d), x) + 1 := by
    intro d hd
    have hdvd : d ∣ m * q := Nat.dvd_of_mem_divisors hd
    obtain ⟨a, b, ham, hbq, rfl⟩ := Nat.dvd_mul.mp hdvd
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ham hm.1
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hbq hq
    have ha_mem : a ∈ m.divisors := Nat.mem_divisors.mpr ⟨ham, ne_of_gt hm.1⟩
    have hb_le_q : b ≤ q := Nat.le_of_dvd hq hbq
    set A := m.divisors.filter (· < b)
    set B := (m.divisors.filter (· < a)).image (· * b)
    have hA_sub : A ⊆ (m * q).divisors.filter (· < a * b) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx.1) q,
        ne_of_gt hmq_pos⟩, ?_⟩
      calc x < b := hx.2
        _ = 1 * b := (one_mul b).symm
        _ ≤ a * b := Nat.mul_le_mul_right b ha_pos
    have hB_sub : B ⊆ (m * q).divisors.filter (· < a * b) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hy.1) hbq,
        ne_of_gt hmq_pos⟩, Nat.mul_lt_mul_of_pos_right hy.2 hb_pos⟩
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have hxb : x < b := (Finset.mem_filter.mp hxA).2
      rcases Finset.mem_image.mp hxB with ⟨y, hy, hyx⟩
      have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hy).1) hm.1
      have hbx : b ≤ x := by
        rw [← hyx]
        calc b = 1 * b := (one_mul b).symm
          _ ≤ y * b := Nat.mul_le_mul_right b hy_pos
      omega
    have hb_bound : b ≤ (∑ x ∈ A, x) + 1 := by
      by_cases hT : (m.divisors.filter (b ≤ ·)).Nonempty
      · set x0 := (m.divisors.filter (b ≤ ·)).min' hT
        have hx0_mem : x0 ∈ m.divisors.filter (b ≤ ·) := Finset.min'_mem _ hT
        have hx0_div : x0 ∈ m.divisors := (Finset.mem_filter.mp hx0_mem).1
        have hbx0 : b ≤ x0 := (Finset.mem_filter.mp hx0_mem).2
        have hsub : m.divisors.filter (· < x0) ⊆ A := by
          intro y hy
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨hy.1, ?_⟩
          by_contra! hby
          have hx0_le : x0 ≤ y := Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy.1, hby⟩)
          omega
        have hsum_le : ∑ y ∈ m.divisors.filter (· < x0), y ≤ ∑ x ∈ A, x :=
          Finset.sum_le_sum_of_subset hsub
        have hx0_gap := hmgap x0 hx0_div
        omega
      · have hA_eq : A = m.divisors := by
          ext x
          simp only [A, Finset.mem_filter, and_iff_left_iff_imp]
          intro hx
          by_contra! hbx
          exact hT ⟨x, Finset.mem_filter.mpr ⟨hx, hbx⟩⟩
        rw [hA_eq]
        omega
    have ha_bound : a ≤ (∑ y ∈ m.divisors.filter (· < a), y) + 1 := hmgap a ha_mem
    have hB_sum : ∑ z ∈ B, z = (∑ y ∈ m.divisors.filter (· < a), y) * b := by
      rw [Finset.sum_image (fun y1 _ y2 _ h => Nat.eq_of_mul_eq_mul_right hb_pos h),
        ← Finset.sum_mul]
    have hunion_le : ∑ x ∈ A ∪ B, x ≤ ∑ x ∈ (m * q).divisors.filter (· < a * b), x :=
      Finset.sum_le_sum_of_subset (Finset.union_subset hA_sub hB_sub)
    rw [Finset.sum_union hdisj, hB_sum] at hunion_le
    have hmul_le : a * b ≤ ((∑ y ∈ m.divisors.filter (· < a), y) + 1) * b :=
      Nat.mul_le_mul_right b ha_bound
    rw [add_mul, one_mul] at hmul_le
    omega
  refine ⟨hmq_pos, fun k hk => ?_⟩
  have hmq_le_sum : m * q ≤ ∑ x ∈ (m * q).divisors, x :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, ne_of_gt hmq_pos⟩)
  exact OMA.Proof_oeis_a373611_R1_H1.subset_sum_of_gap_condition
    (m * q).divisors hmq_gap k (le_trans hk hmq_le_sum)
