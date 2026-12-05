import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `riemannZeta.distinct_prop_one_hundred.R1.H2.R1.H1`

Partitions `Z ×ˢ Z` into same-height pairs (`p.1.im = p.2.im`), strictly ordered pairs
(`p.1.im < p.2.im`), and reverse-ordered pairs (`p.2.im < p.1.im`). By evenness of the Fejér
triangle kernel `u ↦ max 0 (1 - |u| * L / B)`, swapping coordinates identifies the third sum with
the second, while on `p.1.im < p.2.im` the kernel vanishes outside `(p.2.im - p.1.im) * L < B` and
simplifies to `1 - (p.2.im - p.1.im) * L / B` inside its support.
-/

theorem OMA.solution :
    OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H2_R1.H1 := by
  classical
  intro Z m B L hB
  let P : Finset (ℂ × ℂ) := Z ×ˢ Z
  let S_eq : Finset (ℂ × ℂ) := P.filter (fun p => p.1.im = p.2.im)
  let S_lt : Finset (ℂ × ℂ) := P.filter (fun p => p.1.im < p.2.im)
  let S_gt : Finset (ℂ × ℂ) := P.filter (fun p => p.2.im < p.1.im)
  let S_pos : Finset (ℂ × ℂ) := S_lt.filter (fun p => (p.2.im - p.1.im) * L < B)
  let S_far : Finset (ℂ × ℂ) := S_lt.filter (fun p => ¬ (p.2.im - p.1.im) * L < B)
  let F : ℂ × ℂ → ℝ := fun p => m p.1 * m p.2 * max 0 (1 - |p.2.im - p.1.im| * L / B)
  refine ⟨S_eq, S_pos, ?_, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩
  · have hP_union : P = S_eq ∪ (S_lt ∪ S_gt) := by
      ext p
      simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases lt_trichotomy p.1.im p.2.im with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨hp, hlt⟩)
        · exact Or.inl ⟨hp, heq⟩
        · exact Or.inr (Or.inr ⟨hp, hgt⟩)
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj1 : Disjoint S_eq (S_lt ∪ S_gt) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> linarith [h1.2]
    have hdisj2 : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2
      linarith [h1.2, h2.2]
    have hsum_all : (∑ z ∈ Z, ∑ w ∈ Z, m z * m w * max 0 (1 - |w.im - z.im| * L / B)) =
        (∑ p ∈ S_eq, F p) + (∑ p ∈ S_lt, F p) + (∑ p ∈ S_gt, F p) := by
      calc (∑ z ∈ Z, ∑ w ∈ Z, m z * m w * max 0 (1 - |w.im - z.im| * L / B))
          = ∑ p ∈ P, F p := (Finset.sum_product (s := Z) (t := Z) (f := F)).symm
        _ = (∑ p ∈ S_eq, F p) + ∑ p ∈ S_lt ∪ S_gt, F p := by
              rw [hP_union, Finset.sum_union hdisj1]
        _ = (∑ p ∈ S_eq, F p) + (∑ p ∈ S_lt, F p) + (∑ p ∈ S_gt, F p) := by
              rw [Finset.sum_union hdisj2, add_assoc]
    have hsum_eq : ∑ p ∈ S_eq, F p = ∑ p ∈ S_eq, m p.1 * m p.2 := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have heq : p.1.im = p.2.im := (Finset.mem_filter.mp hp).2
      dsimp only [F]
      rw [heq, sub_self, abs_zero, zero_mul, zero_div, sub_zero,
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1), mul_one]
    have hsum_gt : ∑ p ∈ S_gt, F p = ∑ p ∈ S_lt, F p := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_product] at hq
        refine ⟨(q.2, q.1), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
      · intro p _
        dsimp only [F]
        rw [mul_comm (m p.1) (m p.2), abs_sub_comm]
    have hsum_lt : ∑ p ∈ S_lt, F p =
        ∑ p ∈ S_pos, m p.1 * m p.2 * (1 - (p.2.im - p.1.im) * L / B) := by
      have hsplit : ∑ p ∈ S_lt, F p = (∑ p ∈ S_pos, F p) + ∑ p ∈ S_far, F p :=
        (Finset.sum_filter_add_sum_filter_not S_lt (fun p => (p.2.im - p.1.im) * L < B) F).symm
      have hfar0 : ∑ p ∈ S_far, F p = 0 := by
        refine Finset.sum_eq_zero (fun p hp => ?_)
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        have hpos : 0 < p.2.im - p.1.im := sub_pos.mpr hp.1.2
        have hge : B ≤ (p.2.im - p.1.im) * L := le_of_not_gt hp.2
        have hdiv : 1 ≤ (p.2.im - p.1.im) * L / B := (one_le_div hB).mpr hge
        dsimp only [F]
        rw [abs_of_pos hpos, max_eq_left (by linarith), mul_zero]
      have hpos_eq : ∑ p ∈ S_pos, F p =
          ∑ p ∈ S_pos, m p.1 * m p.2 * (1 - (p.2.im - p.1.im) * L / B) := by
        refine Finset.sum_congr rfl (fun p hp => ?_)
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        have hpos : 0 < p.2.im - p.1.im := sub_pos.mpr hp.1.2
        have hdiv : (p.2.im - p.1.im) * L / B < 1 := (div_lt_one hB).mpr hp.2
        dsimp only [F]
        rw [abs_of_pos hpos, max_eq_right (by linarith)]
      rw [hsplit, hfar0, add_zero, hpos_eq]
    rw [hsum_all, hsum_eq, hsum_gt, hsum_lt]
    ring
