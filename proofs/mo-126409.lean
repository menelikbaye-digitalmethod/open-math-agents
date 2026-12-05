import OMAStatements.S_mo_126409

open OMA.S_mo_126409
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_126409.main := by
  intro n hn r hr
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have nc : (n : ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  let χ : AddChar (ZMod n) ℂ := ZMod.stdAddChar
  have chconj (x : ZMod n) : conj (χ x) = χ (-x) := by
    apply AddChar.starComp_apply
    rw [ringChar.eq (ZMod n) n]
    exact Nat.pos_of_ne_zero (NeZero.ne n)
  have orth (x : ZMod n) : ∑ j, χ (j*x) = if x=0 then (n : ℂ) else 0 := by
    simpa [χ] using AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar n)
  obtain ⟨S, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (ZMod n))) (n := r) (by simpa using hr)
  have lower (h : ZMod n → Circle) : Real.sqrt ((r : ℝ)/n) ≤ maxSum h r hr := by
    let v := hat h
    have hf (k : ZMod n) : ∑ x, χ (k*x) * conj (v x) = conj (h k : ℂ) := by
      have H := congrArg (fun f : ZMod n → ℂ => conj (f k)) (ZMod.dft.apply_symm_apply (fun a => (h a : ℂ)))
      simpa [ZMod.dft_apply, smul_eq_mul, v, hat, χ, ← chconj, mul_comm] using H
    have hsf (k b : ZMod n) :
        ∑ j, χ (k*j) * conj (v (b+j)) = χ (-(k*b)) * conj (h k : ℂ) := by
      rw [← hf]
      have e := Equiv.sum_comp (Equiv.addLeft b) (fun x => χ (k*x) * conj (v x))
      rw [← e, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change _ = χ (-(k*b)) * (χ (k*(b+j)) * _)
      rw [← mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2 <;> ring
    have ex (a j : ZMod n) : v (a+j) = (n : ℂ)⁻¹ * ∑ k, (h k : ℂ) * χ (k*a) * χ (k*j) := by
      simp [v, hat, ZMod.invDFT_apply, smul_eq_mul, χ, mul_add,
        AddChar.map_add_eq_mul, mul_comm, mul_left_comm]
    have corr (a b : ZMod n) :
        ∑ j, v (a+j) * conj (v (b+j)) = if a=b then 1 else 0 := by
      calc
        _ = (n : ℂ)⁻¹ * ∑ k, ((h k : ℂ) * χ (k*a)) *
              ∑ j, χ (k*j) * conj (v (b+j)) := by
          simp_rw [ex a]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = (n : ℂ)⁻¹ * ∑ k, χ (k*(a-b)) := by
          simp_rw [hsf]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          have hc : (h k : ℂ) * conj (h k : ℂ) = 1 := by simp [Complex.mul_conj]
          calc
            _ = ((h k : ℂ) * conj (h k : ℂ)) * χ (k*a + -(k*b)) := by rw [AddChar.map_add_eq_mul]; ring
            _ = _ := by rw [hc, one_mul]; congr 1; ring
        _ = _ := by rw [orth]; by_cases e : a = b <;> simp [e, sub_eq_zero, nc]
    have energyC : ∑ j, (∑ a ∈ S, v (a+j)) * conj (∑ a ∈ S, v (a+j)) = (r : ℂ) := by
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ = ∑ a ∈ S, ∑ b ∈ S, ∑ j, v (b+j) * conj (v (a+j)) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
        _ = _ := by simp [corr, hs]
    have energy : ∑ j, ‖∑ a ∈ S, v (a+j)‖ ^ 2 = (r : ℝ) := by
      simp only [Complex.mul_conj'] at energyC
      exact_mod_cast energyC
    have shift (j : ZMod n) : ‖∑ a ∈ S, v (a+j)‖ ≤ maxSum h r hr := by
      let e := (Equiv.addRight j).toEmbedding
      have mem : S.map e ∈ Finset.univ.powersetCard r := by simp [hs]
      calc
        _ = ‖∑ a ∈ S.map e, hat h a‖ := by simp [e, v]
        _ ≤ _ := Finset.le_sup' (fun A : Finset (ZMod n) => ‖∑ a ∈ A, hat h a‖) mem
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact (norm_nonneg _).trans (shift 0)
    apply (div_le_iff₀ hn').mpr
    calc
      (r : ℝ) = _ := energy.symm
      _ ≤ ∑ _j : ZMod n, maxSum h r hr ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (shift j) 2
      _ = _ := by simp [mul_comm]
  have lb := le_ciInf lower
  refine ⟨lb, ?_⟩
  intro hdense
  apply le_antisymm _ lb
  let z := Real.sqrt ((r : ℝ)/n)
  have rp : 0 < (r : ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne n)
    exact_mod_cast (show 0 < r by omega)
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos rp hn')
  have hz2 : z^2 = (r : ℝ)/n := Real.sq_sqrt (div_nonneg rp.le hn'.le)
  have qtr : 1/4 ≤ (r : ℝ)/n := (le_div_iff₀ hn').mpr (by
    have : (n : ℝ) ≤ 4*r := by exact_mod_cast hdense
    linarith)
  have half : 1/2 ≤ z := by nlinarith
  let d : ℝ := 1/(2*z)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*z)).mpr (by linarith)
  have dz : (2*d)*z = 1 := by dsimp [d]; field_simp
  have sd : Real.sqrt (1-d^2) ^ 2 = 1-d^2 := Real.sq_sqrt (by nlinarith)
  let c : ℂ := ⟨-d, Real.sqrt (1-d^2)⟩
  have cn (x : ℝ) : ‖c + (x : ℂ)‖^2 = 1 + x^2 - 2*d*x := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [c, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith only [sd]
  let v (j : ZMod n) : ℂ := ((2*d : ℝ) : ℂ) / n + if j=0 then c else 0
  have dv (j : ZMod n) : ZMod.dft v j = c + (if j=0 then ((2*d : ℝ) : ℂ) else 0) := by
    rw [ZMod.dft_apply]
    change ∑ k, χ (-(k*j)) * (((2*d : ℝ) : ℂ) / n + if k=0 then c else 0) = _
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul]
    simp_rw [← mul_neg, orth]
    by_cases e : j=0 <;> simp [e, nc, add_comm] <;> field_simp
  have unit (j : ZMod n) : ‖ZMod.dft v j‖ = 1 := by
    rw [dv]
    by_cases e : j=0
    · rw [if_pos e]
      nlinarith [cn (2*d), norm_nonneg (c + ((2*d : ℝ) : ℂ))]
    · rw [if_neg e]
      rw [add_zero]
      have e0 : ‖c‖^2 = 1 := by simpa only [Complex.ofReal_zero, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] using cn 0
      nlinarith only [e0, norm_nonneg c]
  let h (j : ZMod n) : Circle := ⟨ZMod.dft v j, mem_sphere_zero_iff_norm.mpr (unit j)⟩
  have hv : hat h = v := ZMod.dft.symm_apply_apply v
  have bdd : BddBelow (Set.range (fun k : ZMod n → Circle => maxSum k r hr)) :=
    ⟨_, by rintro _ ⟨k, rfl⟩; exact lower k⟩
  refine (ciInf_le bdd h).trans ?_
  unfold maxSum
  rw [Finset.sup'_le_iff]
  intro A hA
  have ha : A.card = r := (Finset.mem_powersetCard.mp hA).2
  have avg : (r : ℝ) * (2*d/n) = z := by
    rw [← mul_div_assoc, mul_comm (r : ℝ), mul_div_assoc, ← hz2]
    nlinarith only [congrArg (fun x : ℝ => x*z) dz]
  have avgC : (r : ℂ) * (((2*d : ℝ) : ℂ)/n) = (z : ℂ) := by exact_mod_cast avg
  rw [hv]
  simp only [v, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ha, avgC,
    Finset.sum_ite_eq', Finset.mem_univ]
  by_cases h0 : (0 : ZMod n) ∈ A
  · rw [if_pos h0, add_comm]
    change ‖c + (z : ℂ)‖ ≤ z
    nlinarith [cn z, norm_nonneg (c + (z : ℂ))]
  · rw [if_neg h0, add_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz.le]
