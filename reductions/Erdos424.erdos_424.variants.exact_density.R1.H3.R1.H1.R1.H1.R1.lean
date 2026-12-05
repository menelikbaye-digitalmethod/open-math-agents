import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R1_H3_R1_H1_R1

/-!
For each product, consider the least possible smaller factor among all valid
representations. The pieces at each fixed value of that factor are disjoint.
One hypothesis concerns each individual piece, whose membership uses only
bounded divisor tests. The other controls the count of products whose least
possible smaller factor exceeds the cutoff.
-/

open Set Erdos424
open OMA.R_Erdos424_erdos_424_variants_exact_density_R1
  (generated_constraints generated_iff_smaller_factors)

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H3_R1_H1_R1_H1_R1

/-- At a fixed least smaller factor, the density sequence is Cauchy. -/
def H1 : Prop :=
  let W := fun t k : ℕ => ∃ c b : ℕ, 3*c ∈ generatedSet ∧ b ∈ generatedSet ∧
    c % 3 = 2 ∧ b % 3 = 2 ∧ t = c*b ∧ min c b = k
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    let L := {t : ℕ | W t k ∧ ∀ j < k, ¬ W t j}
    |L.partialDensity univ m - L.partialDensity univ n| < ε

/-- The density of products that require two large factors is uniformly small
after increasing the cutoff. -/
def H2 : Prop :=
  let W := fun t k : ℕ => ∃ c b : ℕ, 3*c ∈ generatedSet ∧ b ∈ generatedSet ∧
    c % 3 = 2 ∧ b % 3 = 2 ∧ t = c*b ∧ min c b = k
  ∀ ε : ℝ, 0 < ε → ∃ K N : ℕ, ∀ n ≥ N,
    let R := {t : ℕ | (∃ k, W t k) ∧ ∀ j ≤ K, ¬ W t j}
    R.partialDensity univ n < ε

section Proof

private theorem partial_density_eq (S : Set ℕ) (n : ℕ) :
    S.partialDensity univ n = ((S ∩ Iio n).ncard : ℝ) / (n : ℝ) := by
  simp only [Set.partialDensity, inter_univ, univ_inter, Set.ncard_Iio_nat]

private theorem partial_density_union {S T : Set ℕ} (hd : Disjoint S T) (n : ℕ) :
    (S ∪ T).partialDensity univ n = S.partialDensity univ n + T.partialDensity univ n := by
  have hfS : (S ∩ Iio n).Finite := (finite_Iio n).subset inter_subset_right
  have hfT : (T ∩ Iio n).Finite := (finite_Iio n).subset inter_subset_right
  have hd' : Disjoint (S ∩ Iio n) (T ∩ Iio n) :=
    Set.disjoint_left.mpr fun _ hs ht => Set.disjoint_left.mp hd hs.1 ht.1
  simp only [partial_density_eq, union_inter_distrib_right, Set.ncard_union_eq hd' hfS hfT,
    Nat.cast_add, add_div]

private theorem partial_density_nonneg (S : Set ℕ) (n : ℕ) :
    0 ≤ S.partialDensity univ n := by
  rw [partial_density_eq]
  positivity

private theorem cauchy_union {S T : Set ℕ} (hd : Disjoint S T)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      |S.partialDensity univ m - S.partialDensity univ n| < ε)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      |T.partialDensity univ m - T.partialDensity univ n| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      |(S ∪ T).partialDensity univ m - (S ∪ T).partialDensity univ n| < ε := by
  intro ε hε
  obtain ⟨NS, hS⟩ := hs (ε/2) (by positivity)
  obtain ⟨NT, hT⟩ := ht (ε/2) (by positivity)
  refine ⟨max NS NT, fun m hm n hn => ?_⟩
  have hSm := hS m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have hTm := hT m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  rw [partial_density_union hd, partial_density_union hd]
  have eq : S.partialDensity univ m + T.partialDensity univ m -
      (S.partialDensity univ n + T.partialDensity univ n) =
      (S.partialDensity univ m - S.partialDensity univ n) +
      (T.partialDensity univ m - T.partialDensity univ n) := by ring
  rw [eq]
  exact (abs_add_le _ _).trans_lt (by linarith)

private theorem close_generated {a b : ℕ} (ha : a ∈ generatedSet)
    (hb : b ∈ generatedSet) (hne : a ≠ b) : a*b-1 ∈ generatedSet := by
  have mono : Monotone sequenceSet := by
    apply monotone_nat_of_le_succ
    intro i
    exact subset_union_left
  obtain ⟨i, hi⟩ := mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := mem_iUnion.mp hb
  exact mem_iUnion.mpr ⟨max i j+1, Or.inr
    ⟨a, b, mono (le_max_left _ _) hi, mono (le_max_right _ _) hj, hne, rfl⟩⟩

/-- At the first possible smaller factor, only the right factor can be two. -/
theorem first_layer (t : ℕ) :
    (∃ c b : ℕ, 3*c ∈ generatedSet ∧ b ∈ generatedSet ∧ c % 3 = 2 ∧
      b % 3 = 2 ∧ t = c*b ∧ min c b = 2) ↔
    ∃ c : ℕ, 3*c ∈ generatedSet ∧ c % 3 = 2 ∧ t = c*2 := by
  have h2 : 2 ∈ generatedSet := (generated_iff_smaller_factors 2).mpr (Or.inl rfl)
  have h6 : 6 ∉ generatedSet := by
    intro hg
    rcases (generated_iff_smaller_factors 6).mp hg with h | h | ⟨p, q, hp, _, hpq, _, h⟩
    · omega
    · omega
    · have hp₂ := (generated_constraints hp).1
      have hq : q ≤ 3 := by
        by_contra hq
        have hprod := Nat.mul_le_mul hp₂ (show 4 ≤ q by omega)
        omega
      have ep : p = 2 := by omega
      have eq : q = 3 := by omega
      simp [ep, eq] at h
  constructor
  · rintro ⟨c, b, hc, _, hcm, _, ht, hmin⟩
    have hc₂ : c ≠ 2 := by
      rintro rfl
      exact h6 hc
    have hcl : 2 ≤ c := by omega
    have hbl : 2 ≤ b := min_le_right c b |>.trans' (by omega : 2 ≤ min c b)
    have hb : b = 2 := by
      by_contra h
      have hbig := le_min (show 3 ≤ c by omega) (show 3 ≤ b by omega)
      omega
    exact ⟨c, hc, hcm, hb ▸ ht⟩
  · rintro ⟨c, hc, hm, ht⟩
    exact ⟨c, 2, hc, h2, hm, rfl, ht, min_eq_right (by omega)⟩

/-- The single right factor two already gives a uniform lower bound for the
fixed-factor portion of the product set. -/
theorem two_factor_lower_count (n : ℕ) :
    let P₂ := {t : ℕ | ∃ c : ℕ, 3*c ∈ generatedSet ∧ c % 3 = 2 ∧ t = c*2}
    (generatedSet ∩ Iio n).ncard ≤ (P₂ ∩ Iio (12*n)).ncard + 1 := by
  let P₂ := {t : ℕ | ∃ c : ℕ, 3*c ∈ generatedSet ∧ c % 3 = 2 ∧ t = c*2}
  let S := generatedSet ∩ Iio n
  let L := S \ {9}
  let f : ℕ → ℕ := fun a => 12*a-2
  have h2 : 2 ∈ generatedSet := (generated_iff_smaller_factors 2).mpr (Or.inl rfl)
  have h3 : 3 ∈ generatedSet := (generated_iff_smaller_factors 3).mpr (Or.inr (Or.inl rfl))
  have h5 : 5 ∈ generatedSet := close_generated h2 h3 (by decide)
  have h9 : 9 ∈ generatedSet := close_generated h2 h5 (by decide)
  have sub : f '' L ⊆ P₂ ∩ Iio (12*n) := by
    rintro _ ⟨a, ⟨⟨ha, han⟩, hne⟩, rfl⟩
    have amin := (generated_constraints ha).1
    have ha9 : 9 ≠ a := fun e => hne (Set.mem_singleton_iff.mpr e.symm)
    have ga := close_generated h9 ha ha9
    have gaa := close_generated h2 ga (by omega : 2 ≠ 9*a-1)
    refine ⟨⟨6*a-1, ?_, by omega, ?_⟩, ?_⟩
    · have eq : 3*(6*a-1) = 2*(9*a-1)-1 := by omega
      exact eq ▸ gaa
    · change 12*a-2 = (6*a-1)*2
      omega
    · change 12*a-2 < 12*n
      change a < n at han
      omega
  have inj : Function.Injective f := by
    intro a b eq
    change 12*a-2 = 12*b-2 at eq
    omega
  have bound := Set.ncard_le_ncard sub ((finite_Iio _).subset inter_subset_right)
  rw [Set.ncard_image_of_injective _ inj] at bound
  have hL : S.ncard ≤ L.ncard + 1 := by
    simpa only [L, Set.ncard_singleton] using Set.ncard_le_ncard_sdiff_add_ncard S ({9} : Set ℕ)
  exact hL.trans (Nat.add_le_add_right bound 1)

theorem main : H1 → H2 → OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H3_R1_H1_R1.H1 := by
  intro hL hR
  let W := fun t k : ℕ => ∃ c b : ℕ, 3*c ∈ generatedSet ∧ b ∈ generatedSet ∧
    c % 3 = 2 ∧ b % 3 = 2 ∧ t = c*b ∧ min c b = k
  let L (k : ℕ) := {t : ℕ | W t k ∧ ∀ j < k, ¬ W t j}
  let P (K : ℕ) := {t : ℕ | ∃ k ≤ K, W t k}
  have prefixes (K : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      |(P K).partialDensity univ m - (P K).partialDensity univ n| < ε := by
    induction K with
    | zero =>
      have h0 : P 0 = L 0 := by
        ext t
        change (∃ k ≤ 0, W t k) ↔ W t 0 ∧ ∀ j < 0, ¬ W t j
        simp
      rw [h0]
      exact hL 0
    | succ K ih =>
      have disjoint : Disjoint (P K) (L (K+1)) := by
        apply Set.disjoint_left.mpr
        rintro t ⟨k, hk, hw⟩ ⟨_, he⟩
        exact he k (by omega) hw
      have split : P (K+1) = P K ∪ L (K+1) := by
        ext t
        change (∃ k ≤ K+1, W t k) ↔ (∃ k ≤ K, W t k) ∨ (W t (K+1) ∧ ∀ j < K+1, ¬ W t j)
        constructor
        · rintro ⟨k, hk, hw⟩
          by_cases hp : ∃ j ≤ K, W t j
          · exact Or.inl hp
          · have eq : k = K+1 := by
              by_contra hn
              exact hp ⟨k, by omega, hw⟩
            subst k
            exact Or.inr ⟨hw, fun j hj hjw => hp ⟨j, by omega, hjw⟩⟩
        · rintro (⟨k, hk, hw⟩ | ⟨hw, _⟩)
          · exact ⟨k, by omega, hw⟩
          · exact ⟨K+1, le_rfl, hw⟩
      rw [split]
      exact cauchy_union disjoint ih (hL (K+1))
  intro ε hε
  obtain ⟨K, NR, ht⟩ := hR (ε/3) (by positivity)
  obtain ⟨NP, hp⟩ := prefixes K (ε/3) (by positivity)
  let U := {t : ℕ | ∃ c b : ℕ, 3*c ∈ generatedSet ∧ b ∈ generatedSet ∧
    c % 3 = 2 ∧ b % 3 = 2 ∧ t = c*b}
  let R := {t : ℕ | (∃ k, W t k) ∧ ∀ j ≤ K, ¬ W t j}
  have all (t : ℕ) : t ∈ U ↔ ∃ k, W t k := by
    constructor
    · rintro ⟨c, b, hc, hb, cm, bm, eq⟩
      exact ⟨min c b, c, b, hc, hb, cm, bm, eq, rfl⟩
    · rintro ⟨k, c, b, hc, hb, cm, bm, eq, _⟩
      exact ⟨c, b, hc, hb, cm, bm, eq⟩
  have disjoint : Disjoint (P K) R := by
    apply Set.disjoint_left.mpr
    rintro t ⟨k, hk, hw⟩ ⟨_, he⟩
    exact he k hk hw
  have split : U = P K ∪ R := by
    ext t
    rw [all]
    change (∃ k, W t k) ↔ (∃ k ≤ K, W t k) ∨ ((∃ k, W t k) ∧ ∀ j ≤ K, ¬ W t j)
    constructor
    · intro hw
      by_cases hp₀ : ∃ k ≤ K, W t k
      · exact Or.inl hp₀
      · exact Or.inr ⟨hw, fun j hj hjw => hp₀ ⟨j, hj, hjw⟩⟩
    · rintro (⟨k, _, hw⟩ | ⟨hw, _⟩)
      · exact ⟨k, hw⟩
      · exact hw
  refine ⟨max NP NR, fun m hm n hn => ?_⟩
  change |U.partialDensity univ m - U.partialDensity univ n| < ε
  rw [split, partial_density_union disjoint, partial_density_union disjoint]
  have hpm := hp m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have hrm : R.partialDensity univ m < ε/3 := ht m ((le_max_right _ _).trans hm)
  have hrn : R.partialDensity univ n < ε/3 := ht n ((le_max_right _ _).trans hn)
  have hdiff : |R.partialDensity univ m - R.partialDensity univ n| < 2*(ε/3) := by
    have hm₀ := partial_density_nonneg R m
    have hn₀ := partial_density_nonneg R n
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have eq : (P K).partialDensity univ m + R.partialDensity univ m -
      ((P K).partialDensity univ n + R.partialDensity univ n) =
      ((P K).partialDensity univ m - (P K).partialDensity univ n) +
      (R.partialDensity univ m - R.partialDensity univ n) := by ring
  rw [eq]
  exact (abs_add_le _ _).trans_lt (by linarith)

end Proof

end OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H3_R1_H1_R1_H1_R1
