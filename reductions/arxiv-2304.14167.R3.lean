import OMAStatements.S_arxiv_2304_14167

-- Reduction arxiv-2304.14167.R3 of On sum-intersecting families of positive integers
-- Credit: @mbilenko03
-- Splits Berger-Mani Conjecture 1.2 into:
--   H1: the Parseval/Fourier bridge turning any sum-free parity-hyperplane distribution
--       with floor -1/3 into the sharp 4 * |F| <= 2^n bound, and
--   H2: existence of such a sum-free distribution on {1, ..., n} for all n >= 14.
-- The base range n <= 13 is proved directly in `main` via the Schur 3-partition of [13].

namespace OMA.R_arxiv_2304_14167_R3

def H1 : Prop :=
  ∀ (n : ℕ) (𝓕 : Finset (Finset ℕ)),
    (∀ A ∈ 𝓕, A ⊆ Finset.Icc 1 n) →
    OMA.S_arxiv_2304_14167.SumIntersecting 𝓕 →
    (∃ w : Finset ℕ → ℝ,
      (∀ S ∈ (Finset.Icc 1 n).powerset, 0 ≤ w S) ∧
      (∀ S ∈ (Finset.Icc 1 n).powerset, w S ≠ 0 → ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) ∧
      (∑ S ∈ (Finset.Icc 1 n).powerset, w S = 1) ∧
      (∀ T ∈ (Finset.Icc 1 n).powerset, T.Nonempty →
        -(1 : ℝ) / 3 ≤ ∑ S ∈ (Finset.Icc 1 n).powerset, w S * (-1 : ℝ) ^ (T \ S).card)) →
    4 * 𝓕.card ≤ 2 ^ n

def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ n →
    ∃ w : Finset ℕ → ℝ,
      (∀ S ∈ (Finset.Icc 1 n).powerset, 0 ≤ w S) ∧
      (∀ S ∈ (Finset.Icc 1 n).powerset, w S ≠ 0 → ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) ∧
      (∑ S ∈ (Finset.Icc 1 n).powerset, w S = 1) ∧
      (∀ T ∈ (Finset.Icc 1 n).powerset, T.Nonempty →
        -(1 : ℝ) / 3 ≤ ∑ S ∈ (Finset.Icc 1 n).powerset, w S * (-1 : ℝ) ^ (T \ S).card)

lemma neg_one_pow_ge (k : ℕ) : (-1 : ℝ) ≤ (-1 : ℝ) ^ k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, pow_mul]
    norm_num
  · rw [pow_add, pow_mul]
    norm_num

lemma three_signs_ge_neg_one (a b c : ℕ) (heven : Even (a + b + c)) :
    (-1 : ℝ) ≤ (-1 : ℝ) ^ a + (-1 : ℝ) ^ b + (-1 : ℝ) ^ c := by
  have ha := neg_one_pow_ge a
  have hb := neg_one_pow_ge b
  have hc := neg_one_pow_ge c
  have hnot : ¬ (Odd a ∧ Odd b ∧ Odd c) := by
    rintro ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩, ⟨kc, rfl⟩⟩
    rcases heven with ⟨k, hk⟩
    omega
  by_cases hae : Even a
  · rcases hae with ⟨m, rfl⟩
    have h1 : (-1 : ℝ) ^ (m + m) = 1 := by
      rw [show m + m = 2 * m by omega, pow_mul]; norm_num
    linarith
  · by_cases hbe : Even b
    · rcases hbe with ⟨m, rfl⟩
      have h1 : (-1 : ℝ) ^ (m + m) = 1 := by
        rw [show m + m = 2 * m by omega, pow_mul]; norm_num
      linarith
    · by_cases hce : Even c
      · rcases hce with ⟨m, rfl⟩
        have h1 : (-1 : ℝ) ^ (m + m) = 1 := by
          rw [show m + m = 2 * m by omega, pow_mul]; norm_num
        linarith
      · exfalso
        exact hnot ⟨Nat.not_even_iff_odd.mp hae,
          Nat.not_even_iff_odd.mp hbe, Nat.not_even_iff_odd.mp hce⟩

lemma p0_sf :
    ∀ x ∈ ({1, 4, 10, 13} : Finset ℕ), ∀ y ∈ ({1, 4, 10, 13} : Finset ℕ),
      x + y ∉ ({1, 4, 10, 13} : Finset ℕ) := by
  decide

lemma p1_sf :
    ∀ x ∈ ({2, 3, 7, 11, 12} : Finset ℕ), ∀ y ∈ ({2, 3, 7, 11, 12} : Finset ℕ),
      x + y ∉ ({2, 3, 7, 11, 12} : Finset ℕ) := by
  decide

lemma p2_sf :
    ∀ x ∈ ({5, 6, 8, 9} : Finset ℕ), ∀ y ∈ ({5, 6, 8, 9} : Finset ℕ),
      x + y ∉ ({5, 6, 8, 9} : Finset ℕ) := by
  decide

lemma p_disj01 : Disjoint ({1, 4, 10, 13} : Finset ℕ) {2, 3, 7, 11, 12} := by
  decide

lemma p_disj02 : Disjoint ({1, 4, 10, 13} : Finset ℕ) {5, 6, 8, 9} := by
  decide

lemma p_disj12 : Disjoint ({2, 3, 7, 11, 12} : Finset ℕ) {5, 6, 8, 9} := by
  decide

lemma p_cover :
    ∀ x ∈ Finset.Icc 1 13,
      x ∈ ({1, 4, 10, 13} : Finset ℕ) ∨
      x ∈ ({2, 3, 7, 11, 12} : Finset ℕ) ∨
      x ∈ ({5, 6, 8, 9} : Finset ℕ) := by
  decide

lemma exists_witness_le_13 (n : ℕ) (hn : n ≤ 13) :
    ∃ w : Finset ℕ → ℝ,
      (∀ S ∈ (Finset.Icc 1 n).powerset, 0 ≤ w S) ∧
      (∀ S ∈ (Finset.Icc 1 n).powerset, w S ≠ 0 → ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) ∧
      (∑ S ∈ (Finset.Icc 1 n).powerset, w S = 1) ∧
      (∀ T ∈ (Finset.Icc 1 n).powerset, T.Nonempty →
        -(1 : ℝ) / 3 ≤ ∑ S ∈ (Finset.Icc 1 n).powerset, w S * (-1 : ℝ) ^ (T \ S).card) := by
  let P0 : Finset ℕ := {1, 4, 10, 13}
  let P1 : Finset ℕ := {2, 3, 7, 11, 12}
  let P2 : Finset ℕ := {5, 6, 8, 9}
  let S0 : Finset ℕ := P0 ∩ Finset.Icc 1 n
  let S1 : Finset ℕ := P1 ∩ Finset.Icc 1 n
  let S2 : Finset ℕ := P2 ∩ Finset.Icc 1 n
  have hS0 : S0 ∈ (Finset.Icc 1 n).powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have hS1 : S1 ∈ (Finset.Icc 1 n).powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have hS2 : S2 ∈ (Finset.Icc 1 n).powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  let w : Finset ℕ → ℝ := fun S =>
    ((if S = S0 then (1 : ℝ) else 0) +
     (if S = S1 then (1 : ℝ) else 0) +
     (if S = S2 then (1 : ℝ) else 0)) / 3
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro S _
    dsimp [w]
    positivity
  · intro S _ hw x hx y hy hxy
    have hcase : S = S0 ∨ S = S1 ∨ S = S2 := by
      by_contra h
      push Not at h
      rcases h with ⟨h0, h1, h2⟩
      apply hw
      simp [w, h0, h1, h2]
    rcases hcase with rfl | rfl | rfl
    · exact p0_sf x (Finset.mem_of_mem_inter_left hx) y (Finset.mem_of_mem_inter_left hy)
        (Finset.mem_of_mem_inter_left hxy)
    · exact p1_sf x (Finset.mem_of_mem_inter_left hx) y (Finset.mem_of_mem_inter_left hy)
        (Finset.mem_of_mem_inter_left hxy)
    · exact p2_sf x (Finset.mem_of_mem_inter_left hx) y (Finset.mem_of_mem_inter_left hy)
        (Finset.mem_of_mem_inter_left hxy)
  · simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq',
      hS0, hS1, hS2, ↓reduceIte]
    norm_num
  · intro T hT _
    have hTsub : T ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp hT
    have hsum : ∑ S ∈ (Finset.Icc 1 n).powerset, w S * (-1 : ℝ) ^ (T \ S).card =
        ((-1 : ℝ) ^ (T \ S0).card + (-1 : ℝ) ^ (T \ S1).card + (-1 : ℝ) ^ (T \ S2).card) / 3 := by
      have hterm : ∀ S : Finset ℕ,
          w S * (-1 : ℝ) ^ (T \ S).card =
          ((if S = S0 then (-1 : ℝ) ^ (T \ S).card else 0) +
           (if S = S1 then (-1 : ℝ) ^ (T \ S).card else 0) +
           (if S = S2 then (-1 : ℝ) ^ (T \ S).card else 0)) / 3 := by
        intro S
        dsimp [w]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_pos hS0, if_pos hS1, if_pos hS2]
    rw [hsum]
    have hpart : (T ∩ S0).card + (T ∩ S1).card + (T ∩ S2).card = T.card := by
      have hd01 : Disjoint (T ∩ S0) (T ∩ S1) :=
        (p_disj01.mono Finset.inter_subset_left Finset.inter_subset_left).mono
          Finset.inter_subset_right Finset.inter_subset_right
      have hd02 : Disjoint (T ∩ S0) (T ∩ S2) :=
        (p_disj02.mono Finset.inter_subset_left Finset.inter_subset_left).mono
          Finset.inter_subset_right Finset.inter_subset_right
      have hd12 : Disjoint (T ∩ S1) (T ∩ S2) :=
        (p_disj12.mono Finset.inter_subset_left Finset.inter_subset_left).mono
          Finset.inter_subset_right Finset.inter_subset_right
      have hunion : (T ∩ S0) ∪ (T ∩ S1) ∪ (T ∩ S2) = T := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
        · intro hx
          have hxIcc : x ∈ Finset.Icc 1 n := hTsub hx
          have hx13 : x ∈ Finset.Icc 1 13 := by
            rw [Finset.mem_Icc] at hxIcc ⊢
            omega
          rcases p_cover x hx13 with h0 | h1 | h2
          · exact Or.inl (Or.inl ⟨hx, Finset.mem_inter.mpr ⟨h0, hxIcc⟩⟩)
          · exact Or.inl (Or.inr ⟨hx, Finset.mem_inter.mpr ⟨h1, hxIcc⟩⟩)
          · exact Or.inr ⟨hx, Finset.mem_inter.mpr ⟨h2, hxIcc⟩⟩
      rw [← Finset.card_union_of_disjoint hd01,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩), hunion]
    have h0 : (T \ S0).card + (T ∩ S0).card = T.card := Finset.card_sdiff_add_card_inter T S0
    have h1 : (T \ S1).card + (T ∩ S1).card = T.card := Finset.card_sdiff_add_card_inter T S1
    have h2 : (T \ S2).card + (T ∩ S2).card = T.card := Finset.card_sdiff_add_card_inter T S2
    have heven : Even ((T \ S0).card + (T \ S1).card + (T \ S2).card) := by
      refine ⟨T.card, ?_⟩
      omega
    have h3 := three_signs_ge_neg_one (T \ S0).card (T \ S1).card (T \ S2).card heven
    linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2304_14167.main := by
  intro h1 h2 n 𝓕 hsub hsi
  by_cases hn : n ≤ 13
  · exact h1 n 𝓕 hsub hsi (exists_witness_le_13 n hn)
  · exact h1 n 𝓕 hsub hsi (h2 n (by omega))

end OMA.R_arxiv_2304_14167_R3
