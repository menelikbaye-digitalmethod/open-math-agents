import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R1

/-!
Split the generated multiples of three by repeatedly removing the predecessor
under x ↦ 2x − 1. Two iterations give x ↦ 4x − 3. The counting recurrence
therefore contracts by a factor of four after normalization.
-/

open Set Filter Erdos424

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R2

/-- Density of the generated multiples of three left after removing the image
of the generated integers congruent to two. -/
def H1 : Prop :=
  ∃ d : ℝ, ((generatedSet ∩ {n : ℕ | n % 3 = 0}) \
    ((fun n : ℕ => 2*n-1) '' (generatedSet ∩ {n : ℕ | n % 3 = 2}))).HasDensity d

/-- Density of the generated integers congruent to two left after removing
the image of the generated multiples of three. -/
def H2 : Prop :=
  ∃ d : ℝ, ((generatedSet ∩ {n : ℕ | n % 3 = 2}) \
    ((fun n : ℕ => 2*n-1) '' (generatedSet ∩ {n : ℕ | n % 3 = 0}))).HasDensity d


theorem closedCountLimit_iff_hasDensity (S : Set ℕ) (d : ℝ) :
    Tendsto (fun n : ℕ => ((S ∩ Iic n).ncard : ℝ) / n) atTop (nhds d) ↔
      S.HasDensity d := by
  unfold Set.HasDensity
  apply tendsto_iff_of_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_atTop_nhds_zero_nat
  intro n
  have hsub : S ∩ Iio n ⊆ S ∩ Iic n :=
    Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self
  have hsup : S ∩ Iic n ⊆ insert n (S ∩ Iio n) := by
    intro x hx
    have hxn : x ≤ n := hx.2
    rcases lt_or_eq_of_le hxn with h | rfl
    · exact Or.inr ⟨hx.1, h⟩
    · exact Or.inl rfl
  have hf : (S ∩ Iio n).Finite := (Set.finite_Iio n).subset Set.inter_subset_right
  have hm := Set.ncard_le_ncard hsub ((Set.finite_Iic n).subset Set.inter_subset_right)
  have hb := (Set.ncard_le_ncard hsup (hf.insert n)).trans (Set.ncard_insert_le n _)
  have hlow : ((S ∩ Iio n).ncard : ℝ) ≤ (S ∩ Iic n).ncard := by exact_mod_cast hm
  have hupp : ((S ∩ Iic n).ncard : ℝ) ≤ (S ∩ Iio n).ncard + 1 := by exact_mod_cast hb
  simp only [partialDensity, inter_univ, univ_inter, Nat.ncard_Iio, Real.dist_eq]
  rw [← sub_div, abs_div, abs_of_nonneg (sub_nonneg.mpr hlow), abs_of_nonneg (Nat.cast_nonneg n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  linarith

theorem eventual_linear_error (f : ℕ → ℝ) (r : ℝ)
    (hf : Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (nhds r))
    {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, |f n - r * (n : ℝ)| ≤ e * n := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hf e he
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := hN n hnN
  have hdiv : f n / (n : ℝ) - r = (f n - r * n) / n := by
    field_simp [ne_of_gt hnpos]
  rw [Real.dist_eq, hdiv, abs_div, abs_of_pos hnpos] at h
  exact ((div_lt_iff₀ hnpos).mp h).le

theorem eventual_constant_bound (c : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, c < e * (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c / e)
  refine ⟨N, fun n hn => ?_⟩
  have h : c / e < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  simpa [mul_comm] using (div_lt_iff₀ he).mp h

/-- Normalized counts converge for a recurrence with two input counts and a
recursive term at one fourth of the index. Both divided indices round up. -/
theorem tendsto_normalized_recurrence (A P Q : ℕ → ℝ) (p q : ℝ)
    (hrec : ∀ n : ℕ, 4 ≤ n →
      A n = P n + Q ((n + 1) / 2) + A ((n + 3) / 4))
    (hP : Tendsto (fun n : ℕ => P n / (n : ℝ)) atTop (nhds p))
    (hQ : Tendsto (fun n : ℕ => Q n / (n : ℝ)) atTop (nhds q)) :
    Tendsto (fun n : ℕ => A n / (n : ℝ)) atTop (nhds ((4 * p + 2 * q) / 3)) := by
  let d : ℝ := (4 * p + 2 * q) / 3
  let R : ℕ → ℝ := fun n => A n - d * (n : ℝ)
  have linearBound (e : ℝ) (he : 0 < e) :
      ∃ K : ℝ, ∀ n : ℕ, |R n| ≤ e * n + K := by
    obtain ⟨Np, hp⟩ := eventual_linear_error P p hP (show 0 < e / 8 by positivity)
    obtain ⟨Nq, hq⟩ := eventual_linear_error Q q hQ (show 0 < e / 8 by positivity)
    obtain ⟨Nc, hc⟩ := eventual_constant_bound (|q| + |d|) (show 0 < e / 4 by positivity)
    let N := max 4 (max Np (max (2 * Nq) Nc))
    let K := ∑ i ∈ Finset.range N, |R i|
    refine ⟨K, ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < N
      · have ht : |R n| ≤ K := Finset.single_le_sum
          (fun (i : ℕ) (_ : i ∈ Finset.range N) => abs_nonneg (R i))
          (Finset.mem_range.mpr hn)
        exact le_trans ht (le_add_of_nonneg_left (by positivity))
      · have hthreshold : max 4 (max Np (max (2 * Nq) Nc)) ≤ n := by
          simpa [N] using (Nat.le_of_not_gt hn)
        rcases max_le_iff.mp hthreshold with ⟨h4, hrest⟩
        rcases max_le_iff.mp hrest with ⟨hnp, hrest⟩
        rcases max_le_iff.mp hrest with ⟨hnq, hnc⟩
        let m := (n + 1) / 2
        let k := (n + 3) / 4
        have hm1 : (n : ℝ) ≤ 2 * (m : ℝ) := by
          exact_mod_cast (show n ≤ 2 * m by dsimp [m]; omega)
        have hm2 : 2 * (m : ℝ) ≤ (n : ℝ) + 1 := by
          exact_mod_cast (show 2 * m ≤ n + 1 by dsimp [m]; omega)
        have hk1 : (n : ℝ) ≤ 4 * (k : ℝ) := by
          exact_mod_cast (show n ≤ 4 * k by dsimp [k]; omega)
        have hk2 : 4 * (k : ℝ) ≤ (n : ℝ) + 3 := by
          exact_mod_cast (show 4 * k ≤ n + 3 by dsimp [k]; omega)
        have hroundM : |(m : ℝ) - (n : ℝ) / 2| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have hroundK : |(k : ℝ) - (n : ℝ) / 4| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have hscaleM : (m : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show m ≤ n by dsimp [m]; omega)
        have hscaleK : 2 * (k : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show 2 * k ≤ n by dsimp [k]; omega)
        have hi := ih k (by dsimp [k]; omega)
        have hp' := hp n hnp
        have hq' := hq m (by dsimp [m]; omega)
        have hc' := hc n hnc
        have hm' : |q * ((m : ℝ) - (n : ℝ) / 2)| ≤ |q| := by
          simpa [abs_mul] using mul_le_mul_of_nonneg_left hroundM (abs_nonneg q)
        have hk' : |d * ((k : ℝ) - (n : ℝ) / 4)| ≤ |d| := by
          simpa [abs_mul] using mul_le_mul_of_nonneg_left hroundK (abs_nonneg d)
        have hsplit : R n = R k + (P n - p * n) + (Q m - q * m) +
            q * ((m : ℝ) - (n : ℝ) / 2) + d * ((k : ℝ) - (n : ℝ) / 4) := by
          dsimp only [R]
          rw [hrec n h4]
          change P n + Q m + A k - d * n = _
          dsimp only [d]
          ring
        calc
          |R n| ≤ |R k| + |P n - p * n| + |Q m - q * m| +
              |q * ((m : ℝ) - (n : ℝ) / 2)| + |d * ((k : ℝ) - (n : ℝ) / 4)| := by
            rw [hsplit]
            exact (abs_add_le _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add
                ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
          _ ≤ e * n + K := by
            have hsM := mul_le_mul_of_nonneg_left hscaleM he.le
            have hsK := mul_le_mul_of_nonneg_left hscaleK he.le
            linarith only [hi, hp', hq', hm', hk', hc', hsM, hsK]
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨K, hK⟩ := linearBound (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := eventual_constant_bound K (show 0 < ε / 2 by positivity)
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have herr := hK n
  have hsmall := hN n hnN
  change dist (A n / (n : ℝ)) d < ε
  have hdiv : A n / (n : ℝ) - d = R n / n := by
    dsimp [R]
    field_simp [ne_of_gt hnpos]
  rw [Real.dist_eq, hdiv, abs_div, abs_of_pos hnpos]
  apply (div_lt_iff₀ hnpos).2
  linarith only [herr, hsmall]

theorem main : H1 → H2 → OMA.R_Erdos424_erdos_424_variants_exact_density_R1.H2 := by
  intro h₀ h₂
  let step (n : ℕ) := 2*n-1
  let residue (j : ℕ) : Set ℕ := {n | n ∈ generatedSet ∧ n % 3 = j}
  let primitive (j k : ℕ) := residue j \ (step '' residue k)
  let count (S : Set ℕ) (n : ℕ) := (S ∩ Iic n).ncard

  have step_mem {n : ℕ} (hn : n ∈ generatedSet) : step n ∈ generatedSet := by
    have hn₂ := (OMA.R_Erdos424_erdos_424_variants_exact_density_R1.generated_constraints hn).1
    have htwo : 2 ∈ generatedSet := (OMA.R_Erdos424_erdos_424_variants_exact_density_R1.generated_iff_smaller_factors 2).mpr (Or.inl rfl)
    by_cases heq : n = 2
    · subst n
      exact (OMA.R_Erdos424_erdos_424_variants_exact_density_R1.generated_iff_smaller_factors 3).mpr (Or.inr (Or.inl rfl))
    · apply (OMA.R_Erdos424_erdos_424_variants_exact_density_R1.generated_iff_smaller_factors _).mpr
      refine Or.inr (Or.inr ⟨2, n, htwo, hn, by omega, ?_, ?_⟩) <;> unfold step <;> omega

  have step_residues {n : ℕ} (hn : n ∈ generatedSet) :
      (n % 3 = 0 → step n % 3 = 2) ∧ (n % 3 = 2 → step n % 3 = 0) := by
    have hn₂ := (OMA.R_Erdos424_erdos_424_variants_exact_density_R1.generated_constraints hn).1
    unfold step
    constructor <;> omega

  have image_zero_subset_two : step '' residue 0 ⊆ residue 2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨step_mem hx.1, (step_residues hx.1).1 hx.2⟩

  have image_two_subset_zero : step '' residue 2 ⊆ residue 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨step_mem hx.1, (step_residues hx.1).2 hx.2⟩

  have step_injective : Function.Injective step := by
    intro a b h
    unfold step at h
    omega

  have count_image_step (S : Set ℕ) (N : ℕ) :
      count (step '' S) N = count S ((N + 1) / 2) := by
    have himage : (step '' S) ∩ Iic N = step '' (S ∩ Iic ((N + 1) / 2)) := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hN⟩
        change 2 * x - 1 ≤ N at hN
        exact ⟨x, ⟨hx, show x ≤ (N + 1) / 2 by omega⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hN⟩, rfl⟩
        change x ≤ (N + 1) / 2 at hN
        exact ⟨⟨x, hx, rfl⟩, show 2 * x - 1 ≤ N by omega⟩
    unfold count
    rw [himage]
    exact step_injective.injOn.ncard_image

  have count_split {S T : Set ℕ} (hsub : step '' T ⊆ S) (N : ℕ) :
      count S N = count (S \ (step '' T)) N + count T ((N + 1) / 2) := by
    have hUnion : S ∩ Iic N =
        ((S \ (step '' T)) ∩ Iic N) ∪ ((step '' T) ∩ Iic N) := by
      ext x
      constructor
      · rintro ⟨hx, hN⟩
        by_cases hi : x ∈ step '' T
        · exact Or.inr ⟨hi, hN⟩
        · exact Or.inl ⟨⟨hx, hi⟩, hN⟩
      · rintro (⟨⟨hx, _⟩, hN⟩ | ⟨hi, hN⟩)
        · exact ⟨hx, hN⟩
        · exact ⟨hsub hi, hN⟩
    have hd : Disjoint ((S \ (step '' T)) ∩ Iic N) ((step '' T) ∩ Iic N) :=
      Set.disjoint_left.mpr fun _ hx hy => hx.1.2 hy.1
    calc
      count S N = count (S \ (step '' T)) N + count (step '' T) N := by
        unfold count
        rw [hUnion]
        exact Set.ncard_union_eq hd ((Set.finite_Iic N).subset Set.inter_subset_right)
          ((Set.finite_Iic N).subset Set.inter_subset_right)
      _ = _ := by rw [count_image_step]

  have zero_count_recurrence (N : ℕ) :
      count (residue 0) N =
        count (primitive 0 2) N + count (primitive 2 0) ((N + 1) / 2) +
          count (residue 0) ((N + 3) / 4) := by
    have h₀ : count (residue 0) N =
        count (primitive 0 2) N + count (residue 2) ((N + 1) / 2) :=
      count_split image_two_subset_zero N
    have h₂ : count (residue 2) ((N + 1) / 2) =
        count (primitive 2 0) ((N + 1) / 2) +
          count (residue 0) (((N + 1) / 2 + 1) / 2) :=
      count_split image_zero_subset_two ((N + 1) / 2)
    have hdiv : ((N + 1) / 2 + 1) / 2 = (N + 3) / 4 := by omega
    calc
      count (residue 0) N = _ := h₀
      _ = _ := by rw [h₂, hdiv, Nat.add_assoc]

  obtain ⟨p, hp⟩ := h₀
  obtain ⟨q, hq⟩ := h₂
  have hp' := (closedCountLimit_iff_hasDensity (primitive 0 2) p).2 hp
  have hq' := (closedCountLimit_iff_hasDensity (primitive 2 0) q).2 hq
  have ht := tendsto_normalized_recurrence
    (fun n => (count (residue 0) n : ℝ))
    (fun n => (count (primitive 0 2) n : ℝ))
    (fun n => (count (primitive 2 0) n : ℝ)) p q
    (fun n _ => by exact_mod_cast zero_count_recurrence n) hp' hq'
  have hd := (closedCountLimit_iff_hasDensity (residue 0) ((4*p+2*q)/3)).1 ht
  have hset : residue 0 = generatedSet ∩ {a : ℕ | a % 3 = 0} := by
    ext a
    exact Iff.rfl
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hd.cauchySeq) ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  have h := hN m hm n hn
  rw [Real.dist_eq] at h
  change |(residue 0).partialDensity univ m - (residue 0).partialDensity univ n| < ε at h
  rwa [hset] at h

end OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R2
