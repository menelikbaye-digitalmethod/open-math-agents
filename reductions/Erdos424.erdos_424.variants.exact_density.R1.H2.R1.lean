import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R1

/-! Approximate the multiples of three by restricting the smaller factor of their successor. -/

open Set Filter Erdos424

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R1

/-- For each fixed bound on the smaller factor, the resulting set has a natural density. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ d : ℝ,
    ({n : ℕ | n = 3 ∨ ∃ a b : ℕ, a ∈ generatedSet ∧ b ∈ generatedSet ∧
      a % 3 = 2 ∧ b % 3 = 2 ∧ a < b ∧ a ≤ K ∧ n + 1 = a * b} : Set ℕ).HasDensity d

/-- The upper density of the multiples missed by the smaller-factor cutoff tends to zero. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ((generatedSet ∩ {a : ℕ | a % 3 = 0}) \
      {m : ℕ | m = 3 ∨ ∃ a b : ℕ, a ∈ generatedSet ∧ b ∈ generatedSet ∧
        a % 3 = 2 ∧ b % 3 = 2 ∧ a < b ∧ a ≤ K ∧ m + 1 = a * b}).partialDensity univ n < ε

lemma zero_residue_factorization (n : ℕ) :
    n ∈ generatedSet ∩ {a : ℕ | a % 3 = 0} ↔
      n = 3 ∨ ∃ a b : ℕ, a ∈ generatedSet ∧ b ∈ generatedSet ∧
        a % 3 = 2 ∧ b % 3 = 2 ∧ a < b ∧ n + 1 = a * b := by
  have hFactor := OMA.R_Erdos424_erdos_424_variants_exact_density_R1.generated_iff_smaller_factors n
  constructor
  · rintro ⟨hn, hmod⟩
    change n % 3 = 0 at hmod
    rcases hFactor.mp hn with (rfl | rfl | ⟨a, b, ha, hb, hab, _, hnab⟩)
    · omega
    · exact Or.inl rfl
    have hmodprod : (a * b) % 3 = 1 := by omega
    rw [Nat.mul_mod] at hmodprod
    have ha' := (OMA.R_Erdos424_erdos_424_variants_exact_density_R1.generated_constraints ha).2
    have hb' := (OMA.R_Erdos424_erdos_424_variants_exact_density_R1.generated_constraints hb).2
    have ha0 : a % 3 ≠ 0 := by
      intro h
      simp [h] at hmodprod
    have hb0 : b % 3 ≠ 0 := by
      intro h
      simp [h] at hmodprod
    exact Or.inr ⟨a, b, ha, hb, by omega, by omega, hab, hnab⟩
  · rintro (rfl | ⟨a, b, ha, hb, hmoda, hmodb, hab, hnab⟩)
    · exact ⟨hFactor.mpr (Or.inr (Or.inl rfl)), by decide⟩
    have hmodprod : (a * b) % 3 = 1 := by rw [Nat.mul_mod, hmoda, hmodb]
    have ha2 := (OMA.R_Erdos424_erdos_424_variants_exact_density_R1.generated_constraints ha).1
    have hb2 := (OMA.R_Erdos424_erdos_424_variants_exact_density_R1.generated_constraints hb).1
    have hprod := Nat.mul_le_mul_right b ha2
    exact ⟨hFactor.mpr (Or.inr (Or.inr ⟨a, b, ha, hb, hab, by omega, hnab⟩)),
      show n % 3 = 0 by omega⟩

lemma partialDensity_split_of_subset {S B : Set ℕ} (h : B ⊆ S) (n : ℕ) :
    S.partialDensity univ n = B.partialDensity univ n + (S \ B).partialDensity univ n := by
  let L := B ∩ Iio n
  let R := (S \ B) ∩ Iio n
  have hUnion : L ∪ R = S ∩ Iio n := by
    ext x
    change (x ∈ L ∨ x ∈ R) ↔ x ∈ S ∩ Iio n
    constructor
    · rintro (⟨hb, hn⟩ | ⟨⟨hs, _⟩, hn⟩)
      · exact ⟨h hb, hn⟩
      · exact ⟨hs, hn⟩
    · rintro ⟨hs, hn⟩
      by_cases hb : x ∈ B
      · exact Or.inl ⟨hb, hn⟩
      · exact Or.inr ⟨⟨hs, hb⟩, hn⟩
  have hDis : Disjoint L R := by
    rw [Set.disjoint_left]
    exact fun x hx hy => hy.1.2 hx.1
  have hL : L.Finite := (Set.finite_Iio n).subset Set.inter_subset_right
  have hR : R.Finite := (Set.finite_Iio n).subset Set.inter_subset_right
  simp only [Set.partialDensity, inter_univ, univ_inter]
  change ((S ∩ Iio n).ncard : ℝ) / (Iio n).ncard =
    (L.ncard : ℝ) / (Iio n).ncard + (R.ncard : ℝ) / (Iio n).ncard
  rw [← hUnion, Set.ncard_union_eq hDis hL hR, Nat.cast_add, add_div]

theorem main : H1 → H2 → OMA.R_Erdos424_erdos_424_variants_exact_density_R1.H2 := by
  intro hBounded hTail ε hε
  obtain ⟨K, hK⟩ := hTail (ε / 3) (by positivity)
  let S := generatedSet ∩ {a : ℕ | a % 3 = 0}
  let B : Set ℕ := {n : ℕ | n = 3 ∨ ∃ a b : ℕ, a ∈ generatedSet ∧ b ∈ generatedSet ∧
    a % 3 = 2 ∧ b % 3 = 2 ∧ a < b ∧ a ≤ K ∧ n + 1 = a * b}
  have hBS : B ⊆ S := by
    intro n hn
    apply (zero_residue_factorization n).mpr
    rcases hn with (h | ⟨a, b, ha, hb, hmoda, hmodb, hab, _, hnab⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, b, ha, hb, hmoda, hmodb, hab, hnab⟩
  obtain ⟨d, hd⟩ := hBounded K
  have hC : CauchySeq (B.partialDensity univ) := hd.cauchySeq
  obtain ⟨K₁, h₁⟩ := Metric.cauchySeq_iff.mp hC (ε / 3) (by positivity)
  obtain ⟨K₂, h₂⟩ := eventually_atTop.mp hK
  refine ⟨max K₁ K₂, fun m hm n hn => ?_⟩
  change |S.partialDensity univ m - S.partialDensity univ n| < ε
  have hdist := h₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq] at hdist
  have hTailM : (S \ B).partialDensity univ m < ε / 3 := h₂ m ((le_max_right _ _).trans hm)
  have hTailN : (S \ B).partialDensity univ n < ε / 3 := h₂ n ((le_max_right _ _).trans hn)
  have hPosM : 0 ≤ (S \ B).partialDensity univ m := by positivity
  have hPosN : 0 ≤ (S \ B).partialDensity univ n := by positivity
  rw [partialDensity_split_of_subset hBS m, partialDensity_split_of_subset hBS n, abs_lt]
  obtain ⟨hLo, hHi⟩ := abs_lt.mp hdist
  constructor <;> linarith

/-- At cutoff two, dilation by two and a shift gives an exact bijection with a shorter
prefix of the generated residue-two class. The image of two is the exceptional seed three. -/
theorem cutoff_two_count (N : ℕ) :
    (({n : ℕ | n = 3 ∨ ∃ a b : ℕ, a ∈ generatedSet ∧ b ∈ generatedSet ∧
        a % 3 = 2 ∧ b % 3 = 2 ∧ a < b ∧ a ≤ 2 ∧ n + 1 = a * b}) ∩ Iio N).ncard =
      ((generatedSet ∩ {b : ℕ | b % 3 = 2}) ∩ Iio (N / 2 + 1)).ncard := by
  let B : Set ℕ := {n : ℕ | n = 3 ∨ ∃ a b : ℕ, a ∈ generatedSet ∧ b ∈ generatedSet ∧
    a % 3 = 2 ∧ b % 3 = 2 ∧ a < b ∧ a ≤ 2 ∧ n + 1 = a * b}
  let C := generatedSet ∩ {b : ℕ | b % 3 = 2}
  have htwo : 2 ∈ generatedSet :=
    (OMA.R_Erdos424_erdos_424_variants_exact_density_R1.generated_iff_smaller_factors 2).mpr (Or.inl rfl)
  have hImage : B ∩ Iio N = (fun b : ℕ => 2 * b - 1) '' (C ∩ Iio (N / 2 + 1)) := by
    ext n
    constructor
    · rintro ⟨hn, hN⟩
      change n < N at hN
      rcases hn with (h | ⟨a, b, ha, hb, hmoda, hmodb, hab, haK, hnab⟩)
      · subst n
        exact ⟨2, ⟨⟨htwo, by decide⟩, show 2 < N / 2 + 1 by omega⟩, rfl⟩
      · have ha2 := (OMA.R_Erdos424_erdos_424_variants_exact_density_R1.generated_constraints ha).1
        have haeq : a = 2 := by omega
        subst a
        exact ⟨b, ⟨⟨hb, hmodb⟩, show b < N / 2 + 1 by omega⟩, show 2 * b - 1 = n by omega⟩
    · rintro ⟨b, ⟨⟨hb, hmodb⟩, hN⟩, rfl⟩
      change b < N / 2 + 1 at hN
      have hb2 := (OMA.R_Erdos424_erdos_424_variants_exact_density_R1.generated_constraints hb).1
      refine ⟨?_, show 2 * b - 1 < N by omega⟩
      by_cases he : b = 2
      · subst b
        exact Or.inl rfl
      · exact Or.inr ⟨2, b, htwo, hb, by decide, hmodb, by omega, le_rfl, show 2 * b - 1 + 1 = 2 * b by omega⟩
  have hInj : (C ∩ Iio (N / 2 + 1)).InjOn (fun b : ℕ => 2 * b - 1) := by
    intro b hb c hc he
    change 2 * b - 1 = 2 * c - 1 at he
    omega
  change (B ∩ Iio N).ncard = (C ∩ Iio (N / 2 + 1)).ncard
  rw [hImage, hInj.ncard_image]

end OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R1
