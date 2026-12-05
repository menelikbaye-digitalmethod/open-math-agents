import OMAStatements.S_mo_332957

open Polynomial OMA.S_mo_332957

private lemma natDegree_derivative_zmod {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (h2 : 1 ≤ f.natDegree) (hp : f.natDegree < p) :
    f.derivative.natDegree = f.natDegree - 1 := by
  refine le_antisymm (natDegree_derivative_le _) (le_natDegree_of_ne_zero ?_)
  rw [coeff_derivative, Nat.sub_add_cancel h2]
  apply mul_ne_zero
  · apply leadingCoeff_ne_zero.mpr
    intro h
    simp [h] at h2
  · intro h
    have hcast : (↑(f.natDegree - 1) : ZMod p) + 1 = ↑f.natDegree := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (fun n : ℕ => (n : ZMod p)) (Nat.sub_add_cancel h2)
    rw [hcast] at h
    exact (not_le_of_gt hp) (Nat.le_of_dvd h2 ((ZMod.natCast_eq_zero_iff _ _).mp h))

private lemma compare_reduced {K : Type} [Field K] {f P S : Polynomial K}
    (hP : BezoutCofactor f P) (hS : BezoutCofactor f S)
    (hred : P.natDegree < f.derivative.natDegree) :
    P.natDegree ≤ S.natDegree ∧ (S.natDegree < f.derivative.natDegree → S = P) := by
  obtain ⟨Q, hQ⟩ := hP
  obtain ⟨T, hT⟩ := hS
  have hdiv : f.derivative ∣ S - P := by
    apply (show IsCoprime f.derivative f from ⟨Q,P,by rw [add_comm]; exact hQ⟩).dvd_of_dvd_mul_right
    refine ⟨Q-T, ?_⟩
    linear_combination hT - hQ
  have hd (hsp : S ≠ P) := natDegree_le_of_dvd hdiv (sub_ne_zero.mpr hsp)
  constructor
  · by_contra! hlt
    have hsp : S ≠ P := fun he => (not_lt_of_ge (congrArg Polynomial.natDegree he).ge) hlt
    rw [natDegree_sub_eq_right_of_natDegree_lt hlt] at hd
    exact (not_lt_of_ge (hd hsp)) hred
  · intro hSred
    by_contra hsp
    have hl := (natDegree_sub_le S P).trans_lt (max_lt hSred hred)
    exact (not_lt_of_ge (hd hsp)) hl

theorem OMA.solution : type_of% @OMA.S_mo_332957.main := by
  constructor
  · intro p _ f hf hp hcop
    obtain ⟨P,Q,h⟩ := hcop
    by_cases hdegree : 2 ≤ f.natDegree
    · have hd := natDegree_derivative_zmod (f := f) (by omega) hp
      let R := P % f.derivative
      have hR : BezoutCofactor f R := by
        use Q + (P / f.derivative) * f
        have he := EuclideanDomain.mod_add_div P f.derivative
        change P % f.derivative * f + (Q + P / f.derivative * f) * f.derivative = 1
        linear_combination h + f * he
      have hred : R.natDegree < f.derivative.natDegree :=
        Polynomial.natDegree_mod_lt _ (by omega)
      exact ⟨R,hR,by omega,fun S hS => (compare_reduced hR hS hred).1,
        fun _ S hS => (compare_reduced hR hS hred).2⟩
    · have hz : f.derivative.natDegree = 0 := by
        have hh := natDegree_derivative_le f
        omega
      by_cases hder : f.derivative = 0
      · have hprod : P * f = 1 := by simpa [hder] using h
        have hnz : P ≠ 0 := by
          intro hpz
          simp [hpz] at hprod
        have hdeg := congrArg Polynomial.natDegree hprod
        rw [natDegree_mul hnz hf, natDegree_one] at hdeg
        have hd0 : P.natDegree = 0 := by omega
        exact ⟨P,⟨Q,h⟩,by simp [hd0],fun _ _ => by simp [hd0],fun hh => (hdegree hh).elim⟩
      · have he : C (f.derivative.coeff 0) = f.derivative := (eq_C_of_natDegree_eq_zero hz).symm
        have hcoeff : f.derivative.coeff 0 ≠ 0 := by
          intro hc
          exact hder (by rw [← he, hc, map_zero])
        have hp0 : BezoutCofactor f 0 := by
          use C (f.derivative.coeff 0)⁻¹
          nth_rewrite 2 [← he]
          simp [← map_mul, inv_mul_cancel₀ hcoeff]
        exact ⟨0,hp0,by simp,fun _ _ => by simp,fun hh => (hdegree hh).elim⟩
  · intro p k _ hk
    let f : Polynomial (ZMod p) := X^(k+2)-X
    let a : ZMod p := ((k+2 : ℕ) : ZMod p)
    let b : ZMod p := (((k+1 : ℕ) : ZMod p))⁻¹
    have hn (j : ℕ) (h0 : 0 < j) (hjp : j < p) : (j : ZMod p) ≠ 0 := by
      intro h
      exact (not_le_of_gt hjp) (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff _ _).mp h))
    have ha : a ≠ 0 := hn _ (by omega) hk
    have hb0 : ((k+1 : ℕ) : ZMod p) ≠ 0 := hn _ (by omega) (by omega)
    have hb : b ≠ 0 := inv_ne_zero hb0
    let P := C (-a*a*b) * X^k
    let Q := C (a*b) * X^(k+1) - 1
    let r : Polynomial (ZMod p) := X^(k+1)
    have hab : a * b = b + 1 := by
      have he : a = ((k+1 : ℕ) : ZMod p) + 1 := by norm_num [a, Nat.cast_add, add_assoc]
      rw [he, add_mul, one_mul, show ((k+1 : ℕ) : ZMod p) * b = 1 from mul_inv_cancel₀ hb0, add_comm]
    have hpa : C a * C (a*b) = C (a*b) + C a := by
      calc
        C a * C (a*b) = C a * (C b + 1) := by rw [hab, map_add, map_one]
        _ = C (a*b) + C a := by rw [mul_add, mul_one, ← map_mul]
    have hder : f.derivative = C a * r - 1 := by
      rw [show f = _ from rfl, derivative_sub, derivative_X_pow, derivative_X]
      rfl
    have hprod : P*f = -(C a * C (a*b)) * r * (r-1) := by
      simp only [P, f, r, map_mul, map_neg, pow_succ]
      ring
    have hP : BezoutCofactor f P := by
      use Q
      rw [hprod,hder]
      change -(C a * C (a*b)) * r * (r-1) + (C (a*b) * r - 1) * (C a * r - 1) = 1
      linear_combination r * hpa
    have hde : P.natDegree = k := natDegree_C_mul_X_pow _ _ (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) ha) hb)
    have hRD : r.natDegree = k+1 := natDegree_X_pow _
    have hDR : f.derivative.natDegree = k+1 := by
      rw [hder, ← C_1, natDegree_sub_C, natDegree_C_mul ha, hRD]
    have hred : P.natDegree < f.derivative.natDegree := by omega
    refine ⟨⟨P,hP,hde⟩,fun S hS => ?_⟩
    simpa [hde] using (compare_reduced hP hS hred).1
