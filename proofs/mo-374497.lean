import OMAStatements.S_mo_374497

open scoped Padic
open Function

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374497.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K : IntermediateField ℚ_[2] (PadicAlgCl 2) := ⊥
  let a : ℕ → PadicAlgCl 2 := fun i =>
    if i = 2 then (2 : PadicAlgCl 2) else if i = 4 then 1 else 0
  let f : PadicAlgCl 2 → PadicAlgCl 2 := fun x => (2 : PadicAlgCl 2) * x ^ 2 + x ^ 4
  have hnorm2 : ‖(2 : PadicAlgCl 2)‖ = (2 : ℝ)⁻¹ := by
    have hcoe : (2 : PadicAlgCl 2) = algebraMap ℚ_[2] (PadicAlgCl 2) (2 : ℚ_[2]) :=
      (map_ofNat (algebraMap ℚ_[2] (PadicAlgCl 2)) 2).symm
    rw [hcoe, PadicAlgCl.norm_extends]
    simpa using (Padic.norm_p (p := 2))
  have ha_mem : ∀ i, a i ∈ K ∧ ‖a i‖ ≤ 1 := by
    intro i
    dsimp only [a, K]
    split_ifs
    · exact ⟨by exact_mod_cast (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)).natCast_mem 2,
        by rw [hnorm2]; norm_num⟩
    · exact ⟨(⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)).one_mem, by simp⟩
    · exact ⟨(⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)).zero_mem, by simp⟩
  have ha0 : a 0 = 0 := by simp [a]
  have ha_min : ∃ i, a i ≠ 0 ∧ ‖a i‖ < 1 ∧ ∀ j < i, a j = 0 := by
    refine ⟨2, ?_, ?_, ?_⟩
    · simp only [a, ↓reduceIte]
      exact two_ne_zero
    · simp only [a, ↓reduceIte, hnorm2]
      norm_num
    · intro j hj
      have hj2 : j ≠ 2 := by omega
      have hj4 : j ≠ 4 := by omega
      simp [a, hj2, hj4]
  have ha_pr : ‖a (2 ^ 2)‖ = 1 := by
    norm_num [a]
  have ha_lt : ∀ i < 2 ^ 2, ‖a i‖ < 1 := by
    intro i hi
    have hi4 : i ≠ 4 := by omega
    dsimp only [a]
    by_cases hi2 : i = 2
    · rw [if_pos hi2, hnorm2]; norm_num
    · rw [if_neg hi2, if_neg hi4]; simp
  have hsum : ∀ x : PadicAlgCl 2, ‖x‖ < 1 → HasSum (fun i => a i * x ^ i) (f x) := by
    intro x _
    have hfin : HasSum (fun i => a i * x ^ i) (∑ i ∈ ({2, 4} : Finset ℕ), a i * x ^ i) := by
      refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [a, hi.1, hi.2]
    simpa [f, a] using hfin
  obtain ⟨e⟩ := h 2 K a f 2 ha_mem ha0 ha_min ha_pr ha_lt hsum 1 Nat.one_pos
  have hpre_sub : Subsingleton (OMA.S_mo_374497.preFixed 2 f 1) := by
    refine ⟨fun u v => Subtype.ext ?_⟩
    have hzero : ∀ x ∈ OMA.S_mo_374497.preFixed 2 f 1, x = 0 := by
      intro x hx
      obtain ⟨hx_norm, hx_fix⟩ := hx
      simp only [Function.iterate_one] at hx_fix
      by_contra hne
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
      have h1 : ‖(2 : PadicAlgCl 2) * x ^ 2‖ < ‖x‖ := by
        rw [norm_mul, norm_pow, hnorm2]
        nlinarith
      have h2 : ‖x ^ 4‖ < ‖x‖ := by
        rw [norm_pow]
        have hsq : ‖x‖ ^ 2 < ‖x‖ := by nlinarith
        have h4 : ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
        rw [h4]
        nlinarith [sq_nonneg ‖x‖]
      have hlt : ‖f x‖ < ‖x‖ := by
        dsimp only [f]
        calc ‖(2 : PadicAlgCl 2) * x ^ 2 + x ^ 4‖
            ≤ max ‖(2 : PadicAlgCl 2) * x ^ 2‖ ‖x ^ 4‖ :=
              IsUltrametricDist.norm_add_le_max _ _
          _ < ‖x‖ := max_lt h1 h2
      rw [hx_fix] at hlt
      exact lt_irrefl _ hlt
    rw [hzero u.1 u.2, hzero v.1 v.2]
  let P : Polynomial (PadicAlgCl 2) := Polynomial.X ^ 2 + Polynomial.C (2 : PadicAlgCl 2)
  have hP_deg : P.degree ≠ 0 := by
    have hnat : P.natDegree = 2 := by
      dsimp only [P]
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hnat; norm_num at hnat), hnat]
    decide
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hP_deg
  have hα_sq : α ^ 2 = -(2 : PadicAlgCl 2) := by
    have h0 : α ^ 2 + (2 : PadicAlgCl 2) = 0 := by
      simpa [P, Polynomial.IsRoot] using hα
    exact eq_neg_of_add_eq_zero_left h0
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0] at hα_sq
    norm_num at hα_sq
  have hα_neg_ne : α ≠ -α := by
    intro heq
    have h2 : (2 : PadicAlgCl 2) * α = 0 := by
      rw [two_mul]
      nth_rw 2 [heq]
      exact add_neg_cancel α
    exact hα_ne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hα_norm : ‖α‖ < 1 := by
    have hsq : ‖α‖ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [← norm_pow, hα_sq, norm_neg, hnorm2]
    nlinarith [norm_nonneg α]
  have hα_tor : α ∈ OMA.S_mo_374497.torsion 2 f 1 := by
    refine ⟨hα_norm, ?_, ?_⟩
    · simp only [Function.iterate_one, f]
      rw [show α ^ 4 = (α ^ 2) ^ 2 by ring, hα_sq]
      ring
    · simpa using hα_ne
  have hneg_tor : -α ∈ OMA.S_mo_374497.torsion 2 f 1 := by
    refine ⟨by simpa using hα_norm, ?_, ?_⟩
    · simp only [Function.iterate_one, f]
      rw [show (-α) ^ 2 = α ^ 2 by ring, show (-α) ^ 4 = (α ^ 2) ^ 2 by ring, hα_sq]
      ring
    · simpa using neg_ne_zero.mpr hα_ne
  have heq : (⟨α, hα_tor⟩ : OMA.S_mo_374497.torsion 2 f 1) = ⟨-α, hneg_tor⟩ :=
    e.injective (Subsingleton.elim _ _)
  exact hα_neg_ne (congrArg Subtype.val heq)
