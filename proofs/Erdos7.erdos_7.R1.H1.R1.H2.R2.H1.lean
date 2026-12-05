import OMAReductions.R_Erdos7_erdos_7_R1_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R1_H1_R1_H2_R2.H1 := by
  classical
  intro D r p x b hp hx hb
  have hLcop : Nat.Coprime p (∏ d ∈ D.filter (fun d => ¬ p ∣ d), d) := by
    apply Nat.Coprime.prod_right
    intro d hd
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 (Finset.mem_filter.mp hd).2
  set L : ℕ := ∏ d ∈ D.filter (fun d => ¬ p ∣ d), d with hL
  have hg : Int.gcd (p:ℤ) (L:ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hLcop
  have hab := Int.gcd_eq_gcd_ab (p:ℤ) (L:ℤ)
  rw [hg] at hab
  push_cast at hab
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (p:ℤ) ∣ x + (L:ℤ) * t - b :=
    ⟨(b - x) * Int.gcdB (p:ℤ) (L:ℤ), -(b - x) * Int.gcdA (p:ℤ) (L:ℤ), by
      linear_combination (x - b) * hab⟩
  refine ⟨x + (L:ℤ) * t, fun d hd => ?_⟩
  by_cases hpd : p ∣ d
  · intro hdvd
    apply hb d hd hpd
    have h1 : (p:ℤ) ∣ (d:ℤ) := by exact_mod_cast hpd
    have h2 : (p:ℤ) ∣ x + (L:ℤ) * t - r d := h1.trans hdvd
    have h3 := dvd_sub h2 ht
    have e : x + (L:ℤ) * t - r d - (x + (L:ℤ) * t - b) = b - r d := by ring
    rw [e] at h3
    exact h3
  · intro hdvd
    apply hx d hd hpd
    have hdL : (d:ℤ) ∣ (L:ℤ) := by
      have : d ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hd, hpd⟩)
      exact_mod_cast this
    have h3 := dvd_sub hdvd (Dvd.dvd.mul_right hdL t)
    have e : x + (L:ℤ) * t - r d - (L:ℤ) * t = x - r d := by ring
    rw [e] at h3
    exact h3
