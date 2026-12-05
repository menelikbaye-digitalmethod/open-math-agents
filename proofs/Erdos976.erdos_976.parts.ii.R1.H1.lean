import OMAReductions.R_Erdos976_erdos_976_parts_ii_R1

/-! Proof of H1 for Erdos976.erdos_976.parts.ii.R1. -/

open Filter Polynomial

private lemma irreducible_eval_ne_zero {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (a : ℤ) : f.eval a ≠ 0 := by
  intro hroot
  have hdvd : Polynomial.X - Polynomial.C a ∣ f := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨g, hfg⟩
  have hlin_deg : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  have hlin_ne : Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, mul_zero] at hfg
    exact hf.ne_zero hfg
  have hdeg_add : f.natDegree = 1 + g.natDegree := by
    rw [hfg, Polynomial.natDegree_mul hlin_ne hg_ne, hlin_deg]
  rcases hf.isUnit_or_isUnit hfg with hu1 | hu2
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu1
    omega
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu2
    omega

theorem OMA.solution : OMA.R_Erdos976_erdos_976_parts_ii_R1.H1 := by
  intro h2 f hf hd
  obtain ⟨C, N₀, hC1, hmain⟩ := h2 f hf hd
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩⟩
  obtain ⟨m, hm1, hmn, p, hp, hpdvd, hbound⟩ := hmain n hn
  let P : ℤ := ∏ k ∈ Finset.Icc 1 n, f.eval (k : ℤ)
  have hP_ne : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact irreducible_eval_ne_zero hf hd (k : ℤ)
  have hPabs_ne : P.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hP_ne
  have hm_mem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hm1, hmn⟩
  have hdvd_P : (p : ℤ) ∣ P := dvd_trans hpdvd (Finset.dvd_prod_of_mem _ hm_mem)
  have hp_dvd_abs : p ∣ P.natAbs := Int.natCast_dvd.mp hdvd_P
  have hp_le_F : p ≤ Erdos976.F f n := by
    change p ≤ P.natAbs.maxPrimeFac
    exact Nat.le_maxPrimeFac hPabs_ne hp hp_dvd_abs
  have hnat : n ^ f.natDegree ≤ C * Erdos976.F f n :=
    le_trans hbound (Nat.mul_le_mul_left C hp_le_F)
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hnat
