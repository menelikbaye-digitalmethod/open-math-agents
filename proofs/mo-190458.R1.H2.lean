import OMAReductions.R_mo_190458_R1

open OMA.S_mo_190458 Filter
open scoped Topology

private theorem bin_bounds (n k : ℕ) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 ≤ binMass n p k ∧ binMass n p k ≤ 1 := by
  have pos (j : ℕ) : 0 ≤ binMass n p j := by
    unfold binMass
    positivity
  refine ⟨pos _, ?_⟩
  by_cases hk : k ≤ n
  · have probSum : ∑ j ∈ Finset.range (n+1), binMass n p j = 1 := by
      unfold binMass
      rw [← add_pow, show p + (1-p) = 1 by ring, one_pow]
    rw [← probSum]
    exact Finset.single_le_sum (fun j _ => pos j) (Finset.mem_range.mpr (by omega))
  · simp [binMass, Nat.choose_eq_zero_of_lt (by omega : n < k)]

private theorem bounds (n j k : ℕ) : 0 ≤ binMass n (prob j) k ∧ binMass n (prob j) k ≤ 1 :=
  bin_bounds n k _ (by unfold prob; positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private theorem lower (n : ℕ) (k : ℕ → ℕ) :
    BddBelow (Set.range (cylinder n prob k)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨d,rfl⟩
  exact Finset.prod_nonneg fun j _ => (bounds n j (k j)).1

private theorem cyl_lim (n : ℕ) (k : ℕ → ℕ) :
    Tendsto (cylinder n prob k) atTop (𝓝 (pointMass n prob k)) := by
  apply tendsto_atTop_ciInf _ (lower n k)
  apply antitone_nat_of_succ_le
  intro d
  simp only [cylinder, Finset.prod_range_succ]
  apply mul_le_of_le_one_right
  · exact Finset.prod_nonneg fun j _ => (bounds n j (k j)).1
  · exact (bounds n d (k d)).2

theorem OMA.solution : OMA.R_mo_190458_R1.H2 := by
  intro n d k hm tail
  have cpos : 0 < cylinder n prob (mode n) d :=
    lt_of_lt_of_le hm (ciInf_le (lower n (mode n)) d)
  apply (div_eq_div_iff hm.ne' cpos.ne').2
  have eventuallyEq : (fun D => cylinder n prob k D * cylinder n prob (mode n) d) =ᶠ[atTop]
      (fun D => cylinder n prob k d * cylinder n prob (mode n) D) := by
    filter_upwards [eventually_ge_atTop d] with D hd
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hd
    simp only [cylinder, Finset.prod_range_add]
    have eq : (∏ j ∈ Finset.range r, binMass n (prob (d+j)) (k (d+j))) =
        ∏ j ∈ Finset.range r, binMass n (prob (d+j)) (mode n (d+j)) :=
      Finset.prod_congr rfl fun j _ => by rw [tail (d+j) (by omega)]
    rw [eq]
    ring
  exact tendsto_nhds_unique_of_eventuallyEq
    ((cyl_lim n k).mul_const _) ((cyl_lim n (mode n)).const_mul _) eventuallyEq
