import OMAStatements.S_mo_126840

open PowerSeries MvPowerSeries

private lemma exp_transcendental (K : Type*) [Field K] [CharZero K] :
    ∀ (n : ℕ) (c : ℕ → Polynomial K),
      (∑ j ∈ Finset.range (n + 1), (c j : PowerSeries K) * (exp K) ^ j = 0) →
      ∀ j ≤ n, c j = 0 := by
  intro n
  induction n with
  | zero =>
    intro c hc j hj
    obtain rfl : j = 0 := by omega
    rw [Finset.sum_range_one, pow_zero, mul_one] at hc
    exact Polynomial.coe_eq_zero_iff.mp hc
  | succ n ih =>
    intro c hc
    by_cases htop : c (n + 1) = 0
    · have hc' : ∑ j ∈ Finset.range (n + 1), (c j : PowerSeries K) * (exp K) ^ j = 0 := by
        rw [Finset.sum_range_succ, htop, Polynomial.coe_zero, zero_mul, add_zero] at hc
        exact hc
      intro j hj
      rcases eq_or_lt_of_le hj with rfl | hjlt
      · exact htop
      · exact ih c hc' j (Nat.lt_succ_iff.mp hjlt)
    · let S : PowerSeries K := ∑ j ∈ Finset.range (n + 2), (c j : PowerSeries K) * (exp K) ^ j
      have hS0 : S = 0 := hc
      let d : ℕ → Polynomial K := fun j =>
        c (n + 1) * (Polynomial.derivative (c j) + (j : Polynomial K) * c j) -
          (Polynomial.derivative (c (n + 1)) + ((n + 1 : ℕ) : Polynomial K) * c (n + 1)) * c j
      have hderiv : ∀ j : ℕ,
          (PowerSeries.derivative K) ((c j : PowerSeries K) * (exp K) ^ j) =
            ((Polynomial.derivative (c j) + (j : Polynomial K) * c j : Polynomial K) :
              PowerSeries K) * (exp K) ^ j := fun j => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_coe,
          PowerSeries.derivative_pow, PowerSeries.derivative_exp]
        rcases j with _ | j
        · simp
        · rw [pow_succ']
          have hnat : ((j : Polynomial K) : PowerSeries K) = (j : PowerSeries K) :=
            map_natCast (Polynomial.coeToPowerSeries.ringHom (R := K)) j
          push_cast
          rw [hnat]
          ring
      have hS' : (PowerSeries.derivative K) S = 0 := by rw [hS0, map_zero]
      have hS'_eq : (PowerSeries.derivative K) S =
          ∑ j ∈ Finset.range (n + 2),
            ((Polynomial.derivative (c j) + (j : Polynomial K) * c j : Polynomial K) :
              PowerSeries K) * (exp K) ^ j := by
        dsimp [S]
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => hderiv j
      have hT : ∑ j ∈ Finset.range (n + 1), (d j : PowerSeries K) * (exp K) ^ j = 0 := by
        have hlin : (c (n + 1) : PowerSeries K) * (PowerSeries.derivative K) S -
            ((Polynomial.derivative (c (n + 1)) +
              ((n + 1 : ℕ) : Polynomial K) * c (n + 1) : Polynomial K) :
              PowerSeries K) * S = 0 := by
          rw [hS', hS0, mul_zero, mul_zero, sub_zero]
        rw [hS'_eq] at hlin
        dsimp [S] at hlin
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ] at hlin
        have hlast : (c (n + 1) : PowerSeries K) *
              (((Polynomial.derivative (c (n + 1)) +
                ((n + 1 : ℕ) : Polynomial K) * c (n + 1) : Polynomial K) :
                PowerSeries K) * (exp K) ^ (n + 1)) -
            ((Polynomial.derivative (c (n + 1)) +
              ((n + 1 : ℕ) : Polynomial K) * c (n + 1) : Polynomial K) :
              PowerSeries K) * ((c (n + 1) : PowerSeries K) * (exp K) ^ (n + 1)) = 0 := by ring
        rw [hlast, add_zero] at hlin
        rw [← hlin]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [d]
        push_cast
        ring
      have hd0 : ∀ j ≤ n, d j = 0 := ih d hT
      have hc0 : ∀ j ≤ n, c j = 0 := by
        intro j hj
        by_contra hcj
        have hdj := hd0 j hj
        have hode : c (n + 1) * Polynomial.derivative (c j) -
            Polynomial.derivative (c (n + 1)) * c j =
            ((n + 1 - j : ℕ) : Polynomial K) * (c (n + 1) * c j) := by
          have hsub : ((n + 1 : ℕ) : Polynomial K) - (j : Polynomial K) =
              ((n + 1 - j : ℕ) : Polynomial K) := by
            rw [Nat.cast_sub (by omega)]
          have h1 : d j = 0 := hdj
          dsimp [d] at h1
          linear_combination h1 + c (n + 1) * c j * hsub
        have hrhs_ne : ((n + 1 - j : ℕ) : Polynomial K) * (c (n + 1) * c j) ≠ 0 := by
          refine mul_ne_zero ?_ (mul_ne_zero htop hcj)
          exact_mod_cast (by omega : n + 1 - j ≠ 0)
        have hdeg_rhs :
            (((n + 1 - j : ℕ) : Polynomial K) * (c (n + 1) * c j)).natDegree =
              (c (n + 1)).natDegree + (c j).natDegree := by
          have hC : ((n + 1 - j : ℕ) : Polynomial K) = Polynomial.C ((n + 1 - j : ℕ) : K) := by
            simp
          rw [hC, Polynomial.natDegree_C_mul (by exact_mod_cast (by omega : n + 1 - j ≠ 0)),
            Polynomial.natDegree_mul htop hcj]
        have hdeg_lhs :
            (c (n + 1) * Polynomial.derivative (c j) -
              Polynomial.derivative (c (n + 1)) * c j).natDegree <
              (c (n + 1)).natDegree + (c j).natDegree ∨
            c (n + 1) * Polynomial.derivative (c j) -
              Polynomial.derivative (c (n + 1)) * c j = 0 := by
          by_cases h0 : c (n + 1) * Polynomial.derivative (c j) -
              Polynomial.derivative (c (n + 1)) * c j = 0
          · exact Or.inr h0
          · left
            refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
            · by_cases hd1 : Polynomial.derivative (c j) = 0
              · rw [hd1, mul_zero, Polynomial.natDegree_zero]
                by_cases hc0deg : (c (n + 1)).natDegree + (c j).natDegree = 0
                · exfalso
                  have h1 : (c (n + 1)).natDegree = 0 := by omega
                  have h2 : (c j).natDegree = 0 := by omega
                  rw [Polynomial.eq_C_of_natDegree_eq_zero h1,
                    Polynomial.eq_C_of_natDegree_eq_zero h2,
                    Polynomial.derivative_C, Polynomial.derivative_C] at h0
                  simp at h0
                · omega
              · rw [Polynomial.natDegree_mul htop hd1]
                have hlt1 := Polynomial.natDegree_derivative_lt (p := c j) (by
                  intro hz
                  rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.derivative_C] at hd1
                  exact hd1 rfl)
                omega
            · by_cases hd2 : Polynomial.derivative (c (n + 1)) = 0
              · rw [hd2, zero_mul, Polynomial.natDegree_zero]
                by_cases hc0deg : (c (n + 1)).natDegree + (c j).natDegree = 0
                · exfalso
                  have h1 : (c (n + 1)).natDegree = 0 := by omega
                  have h2 : (c j).natDegree = 0 := by omega
                  rw [Polynomial.eq_C_of_natDegree_eq_zero h1,
                    Polynomial.eq_C_of_natDegree_eq_zero h2,
                    Polynomial.derivative_C, Polynomial.derivative_C] at h0
                  simp at h0
                · omega
              · rw [Polynomial.natDegree_mul hd2 hcj]
                have hlt2 := Polynomial.natDegree_derivative_lt (p := c (n + 1)) (by
                  intro hz
                  rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.derivative_C] at hd2
                  exact hd2 rfl)
                omega
        rcases hdeg_lhs with hlt | heq0
        · rw [hode, hdeg_rhs] at hlt
          exact lt_irrefl _ hlt
        · rw [hode] at heq0
          exact hrhs_ne heq0
      have hrem : (c (n + 1) : PowerSeries K) * (exp K) ^ (n + 1) = 0 := by
        rw [Finset.sum_range_succ] at hc
        have hsum0 : ∑ j ∈ Finset.range (n + 1), (c j : PowerSeries K) * (exp K) ^ j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hc0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Polynomial.coe_zero, zero_mul]
        simpa [hsum0] using hc
      have hexp_ne : (exp K : PowerSeries K) ≠ 0 := by
        intro h
        have := congrArg PowerSeries.constantCoeff h
        simp [PowerSeries.constantCoeff_exp] at this
      have hcn : (c (n + 1) : PowerSeries K) = 0 :=
        (mul_eq_zero.mp hrem).resolve_right (pow_ne_zero (n + 1) hexp_ne)
      exact absurd (Polynomial.coe_eq_zero_iff.mp hcn) htop |> False.elim

private lemma coeff_X0_pow_mul_toMvPowerSeries {K : Type*} [CommRing K]
    (p : PowerSeries K) (m d k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) d + Finsupp.single 1 k)
      ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) ^ m * p.toMvPowerSeries 1) =
      if m = d then PowerSeries.coeff k p else 0 := by
  have hX : (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) ^ m =
      MvPowerSeries.monomial (Finsupp.single 0 m) (1 : K) := by
    rw [MvPowerSeries.X_pow_eq]
  rw [hX, MvPowerSeries.coeff_monomial_mul, one_mul]
  by_cases hmd : m = d
  · subst hmd
    have hle : Finsupp.single (0 : Fin 2) m ≤
        Finsupp.single (0 : Fin 2) m + Finsupp.single 1 k := le_self_add
    rw [if_pos hle, if_pos rfl]
    have hsub : Finsupp.single (0 : Fin 2) m + Finsupp.single 1 k - Finsupp.single 0 m =
        Finsupp.single 1 k := by
      ext i; fin_cases i <;> simp
    rw [hsub, PowerSeries.toMvPowerSeries_apply, MvPowerSeries.rename_eq_subst,
      MvPowerSeries.coeff_subst (MvPowerSeries.HasSubst.X_comp _)]
    rw [finsum_eq_single _ (Finsupp.single () k)]
    · have hprod : ((Finsupp.single () k).prod fun _ e =>
          (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) K) ^ e) =
          MvPowerSeries.monomial (Finsupp.single 1 k) 1 := by
        simp [Finsupp.prod_single_index, MvPowerSeries.X_pow_eq]
      dsimp only [Function.comp_apply]
      rw [hprod, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
      rfl
    · intro u hu
      have hprod : (u.prod fun _ e =>
          (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) K) ^ e) =
          MvPowerSeries.monomial (Finsupp.single 1 (u ())) 1 := by
        have hu' : u = Finsupp.single () (u ()) := by ext; simp
        conv_lhs => rw [hu']
        simp [Finsupp.prod_single_index, MvPowerSeries.X_pow_eq]
      dsimp only [Function.comp_apply]
      rw [hprod, MvPowerSeries.coeff_monomial_ne]
      · rw [smul_zero]
      · intro heq
        apply hu
        ext
        have := congrFun (congrArg DFunLike.coe heq) 1
        simpa [eq_comm] using this
  · rw [if_neg hmd]
    split_ifs with hle
    · have hpos : (Finsupp.single (0 : Fin 2) d + Finsupp.single (1 : Fin 2) k -
          Finsupp.single (0 : Fin 2) m) 0 ≠ 0 := by
        have h0 : m ≤ d := by
          have := hle 0
          simpa using this
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply,
          Finsupp.single_eq_same]
        omega
      rw [PowerSeries.toMvPowerSeries_apply, MvPowerSeries.rename_eq_subst,
        MvPowerSeries.coeff_subst (MvPowerSeries.HasSubst.X_comp _),
        finsum_eq_zero_of_forall_eq_zero]
      intro u
      have hu' : u = Finsupp.single () (u ()) := by ext; simp
      have hprod : (u.prod fun _ e =>
          (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) K) ^ e) =
          MvPowerSeries.monomial (Finsupp.single 1 (u ())) 1 := by
        conv_lhs => rw [hu']
        simp [Finsupp.prod_single_index, MvPowerSeries.X_pow_eq]
      dsimp only [Function.comp_apply]
      rw [hprod, MvPowerSeries.coeff_monomial_ne]
      · rw [smul_zero]
      · intro heq
        apply hpos
        have := congrFun (congrArg DFunLike.coe heq) 0
        simpa using this
    · rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126840.main) := by
  intro hall
  have hmain := hall ℚ 3
  let U : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let V : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let expV : MvPowerSeries (Fin 2) ℚ := (PowerSeries.exp ℚ).toMvPowerSeries 1
  let a : Fin 4 → MvPowerSeries (Fin 2) ℚ := ![U, U * V, U * V * expV, V]
  have ha0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0 := fun i => by
    fin_cases i <;> simp [a, U, V, expV]
  have ha : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  let φ : MvPowerSeries (Fin 4) ℚ →ₐ[ℚ] MvPowerSeries (Fin 2) ℚ :=
    MvPowerSeries.substAlgHom ha
  let P : Ideal (MvPowerSeries (Fin 4) ℚ) := RingHom.ker φ.toRingHom
  have : IsDomain (MvPowerSeries (Fin 2) ℚ) := NoZeroDivisors.to_isDomain _
  have : IsDomain (MvPowerSeries (Fin 4) ℚ) := NoZeroDivisors.to_isDomain _
  have hP_prime : P.IsPrime := RingHom.ker_isPrime φ.toRingHom
  let b : Fin 4 → MvPowerSeries (Fin 3) ℚ :=
    ![MvPowerSeries.X 0, MvPowerSeries.X 0 * MvPowerSeries.X 2,
      MvPowerSeries.X 1, MvPowerSeries.X 2]
  have hb0 : ∀ i, MvPowerSeries.constantCoeff (b i) = 0 := fun i => by
    fin_cases i <;> simp [b]
  have hb : MvPowerSeries.HasSubst b := MvPowerSeries.hasSubst_of_constantCoeff_zero hb0
  let ψ : MvPowerSeries (Fin 4) ℚ →ₐ[ℚ] MvPowerSeries (Fin 3) ℚ :=
    MvPowerSeries.substAlgHom hb
  let P₁ : Ideal (MvPowerSeries (Fin 4) ℚ) := RingHom.ker ψ.toRingHom
  have : IsDomain (MvPowerSeries (Fin 3) ℚ) := NoZeroDivisors.to_isDomain _
  have hP1_prime : P₁.IsPrime := RingHom.ker_isPrime ψ.toRingHom
  let c : Fin 3 → MvPowerSeries (Fin 2) ℚ := ![U, U * V * expV, V]
  have hc0 : ∀ i, MvPowerSeries.constantCoeff (c i) = 0 := fun i => by
    fin_cases i <;> simp [c, U, V, expV]
  have hc : MvPowerSeries.HasSubst c := MvPowerSeries.hasSubst_of_constantCoeff_zero hc0
  let π : MvPowerSeries (Fin 3) ℚ →ₐ[ℚ] MvPowerSeries (Fin 2) ℚ :=
    MvPowerSeries.substAlgHom hc
  have hcomp : π.comp ψ = φ := by
    ext F
    simp only [AlgHom.comp_apply, π, ψ, φ, MvPowerSeries.coe_substAlgHom]
    rw [MvPowerSeries.subst_comp_subst_apply hb hc]
    have hfun : (fun s => MvPowerSeries.subst c (b s)) = a := by
      funext i
      rw [← MvPowerSeries.coe_substAlgHom hc]
      fin_cases i <;>
        (dsimp [b]; simp only [map_mul, MvPowerSeries.substAlgHom_X]; simp [a, c, U, V, expV])
    rw [hfun]
  have hP1_le : P₁ ≤ P := by
    intro x hx
    change φ x = 0
    rw [← hcomp, AlgHom.comp_apply]
    change ψ x = 0 at hx
    rw [hx, map_zero]
  have hbot_lt_P1 : ⊥ < P₁ := by
    refine lt_of_le_of_ne bot_le fun heq => ?_
    let f₁ : MvPowerSeries (Fin 4) ℚ :=
      MvPowerSeries.X 0 * MvPowerSeries.X 3 - MvPowerSeries.X 1
    have hf1_mem : f₁ ∈ P₁ := by
      change ψ f₁ = 0
      simp only [f₁, map_sub, map_mul, ψ, MvPowerSeries.substAlgHom_X]
      simp [b]
    rw [← heq, Ideal.mem_bot] at hf1_mem
    have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 4) 1)) hf1_mem
    have hmul0 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 4) 1)
        (MvPowerSeries.X 0 * MvPowerSeries.X 3 : MvPowerSeries (Fin 4) ℚ) = 0 := by
      rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
      split_ifs with hle
      · have := hle 0
        simp at this
      · rfl
    simp [f₁, hmul0] at hcoeff
  have hP1_lt_P : P₁ < P := by
    refine lt_of_le_of_ne hP1_le fun heq => ?_
    let f₂ : MvPowerSeries (Fin 4) ℚ :=
      MvPowerSeries.X 2 - MvPowerSeries.X 1 * (PowerSeries.exp ℚ).toMvPowerSeries 3
    have hexp_phi : φ ((PowerSeries.exp ℚ).toMvPowerSeries 3) = expV := by
      dsimp [φ]
      rw [MvPowerSeries.coe_substAlgHom ha, PowerSeries.subst_toMvPowerSeries ha]
      simp [a, expV, V, PowerSeries.toMvPowerSeries_eq_subst]
    have hf2_P : f₂ ∈ P := by
      change φ f₂ = 0
      simp only [f₂, map_sub, map_mul, hexp_phi]
      have h1 : φ (MvPowerSeries.X 2) = U * V * expV := by
        dsimp [φ]; rw [MvPowerSeries.substAlgHom_X]; rfl
      have h2 : φ (MvPowerSeries.X 1) = U * V := by
        dsimp [φ]; rw [MvPowerSeries.substAlgHom_X]; rfl
      rw [h1, h2, sub_self]
    rw [← heq] at hf2_P
    change ψ f₂ = 0 at hf2_P
    have hexp_psi : ψ ((PowerSeries.exp ℚ).toMvPowerSeries 3) =
        (PowerSeries.exp ℚ).toMvPowerSeries 2 := by
      dsimp [ψ]
      rw [MvPowerSeries.coe_substAlgHom hb, PowerSeries.subst_toMvPowerSeries hb]
      simp [b, PowerSeries.toMvPowerSeries_eq_subst]
    have hψf2 : ψ f₂ = MvPowerSeries.X 1 -
        MvPowerSeries.X 0 * MvPowerSeries.X 2 * (PowerSeries.exp ℚ).toMvPowerSeries 2 := by
      simp only [f₂, map_sub, map_mul, hexp_psi]
      have h1 : ψ (MvPowerSeries.X 2) = MvPowerSeries.X 1 := by
        dsimp [ψ]; rw [MvPowerSeries.substAlgHom_X]; rfl
      have h2 : ψ (MvPowerSeries.X 1) = MvPowerSeries.X 0 * MvPowerSeries.X 2 := by
        dsimp [ψ]; rw [MvPowerSeries.substAlgHom_X]; rfl
      rw [h1, h2]
    rw [hψf2] at hf2_P
    have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 3) 1)) hf2_P
    have hmul0 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 3) 1)
        (MvPowerSeries.X 0 * MvPowerSeries.X 2 *
          (PowerSeries.exp ℚ).toMvPowerSeries 2 : MvPowerSeries (Fin 3) ℚ) = 0 := by
      rw [mul_assoc, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
      split_ifs with hle
      · have := hle 0
        simp at this
      · rfl
    simp [hmul0] at hcoeff
  have hP1_ht : 1 ≤ P₁.height := by
    have hne0 : P₁.height ≠ 0 := by
      rw [ne_eq, Ideal.height_eq_zero_iff_eq_bot]
      exact hbot_lt_P1.ne'
    exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
  have hP_ht : 2 ≤ P.height := by
    have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hP1_lt_P
    have h1 : (1 : ℕ∞) + 1 ≤ P₁.height + 1 := by gcongr
    exact h1.trans hstep
  have hQ_bot : P.comap (MvPowerSeries.rename (R := ℚ) Fin.castSucc).toRingHom = ⊥ := by
    rw [eq_bot_iff]
    intro F hF
    change φ (F.rename Fin.castSucc) = 0 at hF
    let d_sub : Fin 3 → MvPowerSeries (Fin 2) ℚ := fun i => a i.castSucc
    have hd_sub0 : ∀ i, MvPowerSeries.constantCoeff (d_sub i) = 0 :=
      fun i => ha0 i.castSucc
    have hd_sub : MvPowerSeries.HasSubst d_sub :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero hd_sub0
    have hrename : φ (F.rename Fin.castSucc) = MvPowerSeries.subst d_sub F := by
      dsimp [φ]
      rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.coe_substAlgHom ha,
        MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp Fin.castSucc) ha]
      have hfun2 : (fun s : Fin 3 =>
          MvPowerSeries.subst a ((MvPowerSeries.X (R := ℚ) ∘ Fin.castSucc) s)) = d_sub := by
        funext s
        dsimp [d_sub]
        rw [← MvPowerSeries.coe_substAlgHom ha, MvPowerSeries.substAlgHom_X]
      rw [hfun2]
    rw [hrename] at hF
    rw [Ideal.mem_bot]
    ext α
    rw [MvPowerSeries.coeff_zero]
    let d : ℕ := α 0 + α 1 + α 2
    let fMap : ℕ → ℕ → (Fin 3 →₀ ℕ) := fun j i =>
      Finsupp.ofSupportFinite (fun x : Fin 3 => match x with
        | 0 => d - i - j
        | 1 => i
        | 2 => j) (Set.toFinite _)
    let pExp : ℕ → Polynomial ℚ := fun j =>
      ∑ i ∈ Finset.range (d + 1 - j),
        Polynomial.C (MvPowerSeries.coeff (fMap j i) F) * Polynomial.X ^ (i + j)
    have hpoly_zero :
        ∑ j ∈ Finset.range (d + 1), (pExp j : PowerSeries ℚ) * (PowerSeries.exp ℚ) ^ j = 0 := by
      ext k
      rw [map_zero]
      have hFcoeff := congrArg
        (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) d + Finsupp.single 1 k)) hF
      rw [MvPowerSeries.coeff_zero, MvPowerSeries.coeff_subst hd_sub F] at hFcoeff
      let idxSet := Finset.sigma (Finset.range (d + 1)) (fun j => Finset.range (d + 1 - j))
      let S : Finset (Fin 3 →₀ ℕ) := idxSet.image (fun p => fMap p.1 p.2)
      have hfMap_sum : ∀ p ∈ idxSet,
          (fMap p.1 p.2) 0 + (fMap p.1 p.2) 1 + (fMap p.1 p.2) 2 = d := by
        intro ⟨j, i⟩ hp
        simp only [idxSet, Finset.mem_sigma, Finset.mem_range] at hp
        simp only [fMap, Finsupp.ofSupportFinite_coe]
        omega
      have hfMap_inj : Set.InjOn (fun p : (j : ℕ) × ℕ => fMap p.1 p.2) idxSet := by
        intro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ heq
        have h1 := congrFun (congrArg DFunLike.coe heq) 1
        have h2 := congrFun (congrArg DFunLike.coe heq) 2
        simp only [fMap, Finsupp.ofSupportFinite_coe] at h1 h2
        subst h1 h2
        rfl
      have hterm : ∀ β : Fin 3 →₀ ℕ,
          MvPowerSeries.coeff β F • MvPowerSeries.coeff
              (Finsupp.single (0 : Fin 2) d + Finsupp.single 1 k)
              (β.prod fun s m => d_sub s ^ m) =
            if β 0 + β 1 + β 2 = d then
              MvPowerSeries.coeff β F * PowerSeries.coeff k
                (PowerSeries.X ^ (β 1 + β 2) * (PowerSeries.exp ℚ) ^ (β 2))
            else 0 := by
        intro β
        have hprod : (β.prod fun s m => d_sub s ^ m) =
            U ^ (β 0 + β 1 + β 2) *
              (PowerSeries.X ^ (β 1 + β 2) * (PowerSeries.exp ℚ) ^ (β 2)).toMvPowerSeries 1 := by
          have hfin : (β.prod fun s m => d_sub s ^ m) =
              d_sub 0 ^ β 0 * d_sub 1 ^ β 1 * d_sub 2 ^ β 2 := by
            rw [Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
            rw [Fin.prod_univ_three]
          rw [hfin]
          have hd0 : d_sub 0 = U := rfl
          have hd1 : d_sub 1 = U * V := rfl
          have hd2 : d_sub 2 = U * V * expV := rfl
          rw [hd0, hd1, hd2]
          simp only [map_mul, map_pow, PowerSeries.toMvPowerSeries_X]
          change U ^ β 0 * (U * V) ^ β 1 * (U * V * expV) ^ β 2 =
            U ^ (β 0 + β 1 + β 2) * (V ^ (β 1 + β 2) * expV ^ β 2)
          ring
        rw [hprod, coeff_X0_pow_mul_toMvPowerSeries]
        split_ifs <;> simp [smul_eq_mul]
      have hsupp : ∀ β : Fin 3 →₀ ℕ,
          MvPowerSeries.coeff β F • MvPowerSeries.coeff
              (Finsupp.single (0 : Fin 2) d + Finsupp.single 1 k)
              (β.prod fun s m => d_sub s ^ m) ≠ 0 →
            β ∈ S := by
        intro β hne
        rw [hterm] at hne
        split_ifs at hne with hsum
        · refine Finset.mem_image.mpr ⟨⟨β 2, β 1⟩, ?_, ?_⟩
          · simp only [idxSet, Finset.mem_sigma, Finset.mem_range]
            omega
          · ext i; fin_cases i <;> simp [fMap, Finsupp.ofSupportFinite_coe]; omega
        · exact absurd rfl hne
      rw [finsum_eq_sum_of_support_subset _ (fun β hβ => hsupp β hβ)] at hFcoeff
      have hsum_eq :
          (∑ β ∈ S, MvPowerSeries.coeff β F • MvPowerSeries.coeff
              (Finsupp.single (0 : Fin 2) d + Finsupp.single 1 k)
              (β.prod fun s m => d_sub s ^ m)) =
            PowerSeries.coeff k
              (∑ j ∈ Finset.range (d + 1), (pExp j : PowerSeries ℚ) * (PowerSeries.exp ℚ) ^ j) := by
        rw [Finset.sum_image hfMap_inj]
        have hlhs : (∑ p ∈ idxSet, MvPowerSeries.coeff (fMap p.1 p.2) F • MvPowerSeries.coeff
              (Finsupp.single (0 : Fin 2) d + Finsupp.single 1 k)
              ((fMap p.1 p.2).prod fun s m => d_sub s ^ m)) =
            ∑ p ∈ idxSet, MvPowerSeries.coeff (fMap p.1 p.2) F *
              PowerSeries.coeff k (PowerSeries.X ^ (p.2 + p.1) * (PowerSeries.exp ℚ) ^ p.1) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hterm, if_pos (hfMap_sum p hp)]
          rfl
        rw [hlhs]
        dsimp [idxSet]
        rw [Finset.sum_sigma, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [pExp]
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
        simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
          Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
        rw [Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, PowerSeries.coeff_C_mul]
      rw [← hsum_eq]
      exact hFcoeff
    have hp_zero := exp_transcendental ℚ d pExp hpoly_zero (α 2) (by dsimp [d]; omega)
    have hcoeff_poly := congrArg (fun q => Polynomial.coeff q (α 1 + α 2)) hp_zero
    rw [Polynomial.coeff_zero] at hcoeff_poly
    dsimp [pExp] at hcoeff_poly
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (α 1)] at hcoeff_poly
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_true, mul_one] at hcoeff_poly
      have hα : fMap (α 2) (α 1) = α := by
        ext i; fin_cases i <;> simp [fMap, d, Finsupp.ofSupportFinite_coe]; omega
      rwa [hα] at hcoeff_poly
    · intro i _ hi
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [if_neg (by omega), mul_zero]
    · intro hi
      exfalso
      apply hi
      exact Finset.mem_range.mpr (by dsimp [d]; omega)
  have hle := hmain P hP_prime
  rw [hQ_bot, Ideal.height_bot, zero_add] at hle
  have h21 : (2 : ℕ∞) ≤ 1 := hP_ht.trans hle
  exact absurd h21 (by decide)
