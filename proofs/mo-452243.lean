import OMAStatements.S_mo_452243

namespace MO452243

open OMA.S_mo_452243
open scoped Classical

private noncomputable def phi (p : ℕ) [Fact p.Prime] : PowerSeries ℤ_[p] :=
  PowerSeries.mk fun m => if ∃ k : ℕ, 1 ≤ k ∧ m = Nat.factorial k then 1 else 0

private lemma coeff_phi (p : ℕ) [Fact p.Prime] (m : ℕ) :
    PowerSeries.coeff m (phi p) = if ∃ k : ℕ, 1 ≤ k ∧ m = Nat.factorial k then 1 else 0 := by
  simp [phi]

private lemma constantCoeff_phi (p : ℕ) [Fact p.Prime] :
    MvPowerSeries.constantCoeff (phi p) = 0 := by
  have h0 : PowerSeries.constantCoeff (phi p) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_phi, if_neg]
    rintro ⟨k, _, h0⟩
    exact (Nat.factorial_pos k).ne h0
  exact h0

private noncomputable def counterF (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    MvPowerSeries (Fin n) ℤ_[p] :=
  MvPowerSeries.X ⟨0, by omega⟩ -
    MvPowerSeries.subst (fun _ : Unit => MvPowerSeries.X ⟨1, by omega⟩) (phi p)

private lemma hasSubst_X1 (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X ⟨1, by omega⟩ :
      MvPowerSeries (Fin n) ℤ_[p])) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X _

private lemma coeff_counterF_i0 (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    MvPowerSeries.coeff (Finsupp.single ⟨0, by omega⟩ 1) (counterF p n hn) = 1 := by
  have h1 : MvPowerSeries.coeff (Finsupp.single ⟨0, by omega⟩ 1)
      (MvPowerSeries.X ⟨0, by omega⟩ : MvPowerSeries (Fin n) ℤ_[p]) = 1 := by
    rw [MvPowerSeries.coeff_X, if_pos rfl]
  have h2 : MvPowerSeries.coeff (Finsupp.single ⟨0, by omega⟩ 1)
      (MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X ⟨1, by omega⟩ :
        MvPowerSeries (Fin n) ℤ_[p])) (phi p)) = 0 := by
    rw [MvPowerSeries.coeff_subst (hasSubst_X1 p n hn)]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    have hprod : (d.prod fun _ e => (MvPowerSeries.X ⟨1, by omega⟩ :
        MvPowerSeries (Fin n) ℤ_[p]) ^ e) =
        (MvPowerSeries.X ⟨1, by omega⟩ : MvPowerSeries (Fin n) ℤ_[p]) ^ (d ()) := by
      simp [Finsupp.prod_unique]
    rw [hprod, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
    split_ifs with heq
    · have h0 := congrArg (fun (s : Fin n →₀ ℕ) => s ⟨0, by omega⟩) heq
      simp only [Finsupp.single_apply] at h0
      norm_num at h0
    · simp
  simp only [counterF, map_sub, h1, h2, sub_zero]

private lemma not_dvd_one_p (p : ℕ) [hp : Fact p.Prime] (μ : ℕ) (hμ : 1 ≤ μ)
    (z : ℤ_[p]) (hz : (1 : ℤ_[p]) = (p : ℤ_[p]) ^ μ * z) : False := by
  have hnorm : ‖(1 : ℤ_[p])‖ = ‖(p : ℤ_[p]) ^ μ * z‖ := congrArg norm hz
  rw [norm_one, norm_mul, norm_pow, PadicInt.norm_p] at hnorm
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hle1 : ((p : ℝ)⁻¹) ^ μ ≤ (p : ℝ)⁻¹ := by
    calc ((p : ℝ)⁻¹) ^ μ ≤ ((p : ℝ)⁻¹) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le) hμ
      _ = (p : ℝ)⁻¹ := pow_one _
  have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hz1 : ‖z‖ ≤ 1 := PadicInt.norm_le_one z
  have : (1 : ℝ) ≤ (p : ℝ)⁻¹ * 1 := by
    calc (1 : ℝ) = ((p : ℝ)⁻¹) ^ μ * ‖z‖ := hnorm
      _ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul hle1 hz1 (norm_nonneg z) (by positivity)
  linarith

private noncomputable def evalPhi (p n : ℕ) [Fact p.Prime] :
    Fin n → PowerSeries ℤ_[p] :=
  fun i => if i.val = 0 then phi p else if i.val = 1 then PowerSeries.X else 0

private lemma hasSubst_evalPhi (p n : ℕ) [Fact p.Prime] :
    MvPowerSeries.HasSubst (evalPhi p n) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_
  dsimp only [evalPhi]
  split_ifs
  · exact constantCoeff_phi p
  · exact MvPowerSeries.constantCoeff_X ()
  · exact MvPowerSeries.constantCoeff_zero

private noncomputable def evalX0 (p n : ℕ) [Fact p.Prime] : Fin n → PowerSeries ℤ_[p] :=
  fun i => if i.val = 0 then PowerSeries.X else 0

private lemma hasSubst_evalX0 (p n : ℕ) [Fact p.Prime] :
    MvPowerSeries.HasSubst (evalX0 p n) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_
  dsimp only [evalX0]
  split_ifs
  · exact MvPowerSeries.constantCoeff_X ()
  · exact MvPowerSeries.constantCoeff_zero

private lemma subst_evalPhi_counterF (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    MvPowerSeries.substAlgHom (hasSubst_evalPhi p n) (counterF p n hn) = 0 := by
  rw [counterF, map_sub, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_apply]
  have hcomp : MvPowerSeries.subst (evalPhi p n)
      (MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X ⟨1, by omega⟩ :
        MvPowerSeries (Fin n) ℤ_[p])) (phi p)) = phi p := by
    have h := congrFun (MvPowerSeries.subst_comp_subst (R := ℤ_[p]) (S := ℤ_[p]) (T := ℤ_[p])
      (hasSubst_X1 p n hn) (hasSubst_evalPhi p n)) (phi p)
    dsimp only [Function.comp_def] at h
    rw [h]
    have hval : (fun _ : Unit => MvPowerSeries.subst (evalPhi p n)
        (MvPowerSeries.X ⟨1, by omega⟩ : MvPowerSeries (Fin n) ℤ_[p])) =
        (MvPowerSeries.X : Unit → MvPowerSeries Unit ℤ_[p]) := by
      funext _
      rw [← MvPowerSeries.substAlgHom_apply (hasSubst_evalPhi p n),
        MvPowerSeries.substAlgHom_X]
      simp [evalPhi, PowerSeries.X]
    rw [hval, MvPowerSeries.subst_self]
    rfl
  rw [hcomp]
  simp [evalPhi]

private lemma subst_evalX0_counterF (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    MvPowerSeries.substAlgHom (hasSubst_evalX0 p n) (counterF p n hn) = PowerSeries.X := by
  rw [counterF, map_sub, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_apply]
  have hcomp : MvPowerSeries.subst (evalX0 p n)
      (MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X ⟨1, by omega⟩ :
        MvPowerSeries (Fin n) ℤ_[p])) (phi p)) = 0 := by
    have h := congrFun (MvPowerSeries.subst_comp_subst (R := ℤ_[p]) (S := ℤ_[p]) (T := ℤ_[p])
      (hasSubst_X1 p n hn) (hasSubst_evalX0 p n)) (phi p)
    dsimp only [Function.comp_def] at h
    rw [h]
    have hval : (fun _ : Unit => MvPowerSeries.subst (evalX0 p n)
        (MvPowerSeries.X ⟨1, by omega⟩ : MvPowerSeries (Fin n) ℤ_[p])) = 0 := by
      funext _
      rw [← MvPowerSeries.substAlgHom_apply (hasSubst_evalX0 p n),
        MvPowerSeries.substAlgHom_X]
      simp [evalX0]
    rw [hval]
    ext d
    change MvPowerSeries.coeff (Finsupp.single () d)
      (MvPowerSeries.subst (fun _ => (0 : PowerSeries ℤ_[p])) (phi p)) = 0
    rw [MvPowerSeries.coeff_subst MvPowerSeries.HasSubst.zero]
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    by_cases hk : k = 0
    · subst hk
      have hc0 : MvPowerSeries.coeff (0 : Unit →₀ ℕ) (phi p) = 0 := by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
        exact constantCoeff_phi p
      simp [hc0]
    · have hk0 : k () ≠ 0 := fun h0 => hk (Finsupp.ext fun _ => h0)
      have hprod : (k.prod fun _ e => (0 : PowerSeries ℤ_[p]) ^ e) = 0 := by
        simp [Finsupp.prod_unique, zero_pow hk0]
      simp [hprod]
  rw [hcomp]
  simp [evalX0]

private noncomputable def toBivar (p n : ℕ) [Fact p.Prime] :
    MvPolynomial (Fin n) ℤ_[p] →ₐ[ℤ_[p]] Polynomial (Polynomial ℤ_[p]) :=
  MvPolynomial.aeval fun i : Fin n =>
    if i.val = 0 then Polynomial.X else if i.val = 1 then Polynomial.C Polynomial.X else 0

private lemma poly_trunc_sum_ne_zero (p : ℕ) [Fact p.Prime] (N₁ N₂ : ℕ)
    (h1 : 1 ≤ N₁) (hlt : N₁ < N₂) :
    (∑ k ∈ Finset.Icc 1 N₁, (Polynomial.X : Polynomial ℤ_[p]) ^ (Nat.factorial k)) ≠
      (∑ k ∈ Finset.Icc 1 N₂, (Polynomial.X : Polynomial ℤ_[p]) ^ (Nat.factorial k)) := by
  intro heq
  have hcoef := congrArg (fun (q : Polynomial ℤ_[p]) => q.coeff (Nat.factorial N₂)) heq
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at hcoef
  have hL : ∑ k ∈ Finset.Icc 1 N₁,
      (if Nat.factorial N₂ = Nat.factorial k then (1 : ℤ_[p]) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hkN : k < N₂ := lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hlt
    have hfac : Nat.factorial k < Nat.factorial N₂ := Nat.factorial_lt_of_lt hk1 hkN
    simp [hfac.ne']
  have hR : ∑ k ∈ Finset.Icc 1 N₂,
      (if Nat.factorial N₂ = Nat.factorial k then (1 : ℤ_[p]) else 0) = 1 := by
    rw [Finset.sum_eq_single N₂]
    · simp
    · intro k hk hkN2
      have hk1 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hklt : k < N₂ := lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkN2
      have hfac : Nat.factorial k < Nat.factorial N₂ := Nat.factorial_lt_of_lt hk1 hklt
      simp [hfac.ne']
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨le_trans h1 hlt.le, le_rfl⟩) hnot
  rw [hL, hR] at hcoef
  exact zero_ne_one hcoef

private lemma liouville_contradiction (p : ℕ) [Fact p.Prime]
    (P : Polynomial (Polynomial ℤ_[p])) (hP : P ≠ 0)
    (heval : Polynomial.eval (phi p) (P.map Polynomial.coeToPowerSeries.ringHom) = 0) :
    False := by
  have hdeg : 1 ≤ P.natDegree := by
    by_contra h0
    have hdeg0 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hP heval
    have hq : P.coeff 0 ≠ 0 := by simpa using hP
    simp only [Polynomial.map_C, Polynomial.eval_C] at heval
    apply hq
    ext m
    have := congrArg (fun (s : PowerSeries ℤ_[p]) => PowerSeries.coeff m s) heval
    simpa [Polynomial.coeToPowerSeries.ringHom] using this
  let d := P.natDegree
  let M := Finset.sup (Finset.range (d + 1)) fun i => (P.coeff i).natDegree
  let phiN : ℕ → Polynomial ℤ_[p] := fun N =>
    ∑ k ∈ Finset.Icc 1 N, (Polynomial.X : Polynomial ℤ_[p]) ^ (Nat.factorial k)
  let S := Finset.Icc (M + d + 2) (M + 2 * d + 2)
  have hcard : P.roots.toFinset.card < (S.image phiN).card := by
    rw [Finset.card_image_of_injOn]
    · have hS : S.card = d + 1 := by
        simp [S]
        omega
      have hroots := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
      omega
    · intro a ha b hb hab
      have ha1 : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
      have hb1 : 1 ≤ b := by have := (Finset.mem_Icc.mp hb).1; omega
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (poly_trunc_sum_ne_zero p a b ha1 hlt)
      · rfl
      · exact absurd hab.symm (poly_trunc_sum_ne_zero p b a hb1 hgt)
  obtain ⟨q, hqS, hqnroot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨N, hNS, rfl⟩ := Finset.mem_image.mp hqS
  have hN_ge : M + d + 2 ≤ N := (Finset.mem_Icc.mp hNS).1
  let Q : Polynomial ℤ_[p] := P.eval (phiN N)
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    exact hqnroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hQ0))
  have hphiN_deg : (phiN N).natDegree ≤ Nat.factorial N := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (Polynomial.natDegree_X_pow_le _).trans ?_
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    exact Nat.factorial_le hkN
  have hQ_deg : Q.natDegree ≤ M + d * Nat.factorial N := by
    change (P.eval (phiN N)).natDegree ≤ M + d * Nat.factorial N
    rw [Polynomial.eval_eq_sum_range]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hc_le : (P.coeff i).natDegree ≤ M :=
      Finset.le_sup (f := fun j => (P.coeff j).natDegree) hi
    have hpow_le : (phiN N ^ i).natDegree ≤ d * Nat.factorial N := by
      calc (phiN N ^ i).natDegree ≤ i * (phiN N).natDegree := Polynomial.natDegree_pow_le
        _ ≤ d * Nat.factorial N := Nat.mul_le_mul hi_le hphiN_deg
    calc (P.coeff i * phiN N ^ i).natDegree
        ≤ (P.coeff i).natDegree + (phiN N ^ i).natDegree := Polynomial.natDegree_mul_le
      _ ≤ M + d * Nat.factorial N := Nat.add_le_add hc_le hpow_le
  have hQ_lt : Q.natDegree < Nat.factorial (N + 1) := by
    have hfac1 : 1 ≤ Nat.factorial N := Nat.factorial_pos N
    have hMd : M + d + 1 ≤ N := by omega
    calc Q.natDegree ≤ M + d * Nat.factorial N := hQ_deg
      _ ≤ M * Nat.factorial N + d * Nat.factorial N := by
        gcongr
        exact Nat.le_mul_of_pos_right M hfac1
      _ = (M + d) * Nat.factorial N := by ring
      _ < (N + 1) * Nat.factorial N := Nat.mul_lt_mul_of_pos_right (by omega) hfac1
      _ = Nat.factorial (N + 1) := (Nat.factorial_succ N).symm
  let ι := (Polynomial.coeToPowerSeries.ringHom : Polynomial ℤ_[p] →+* PowerSeries ℤ_[p])
  have hdvd1 : PowerSeries.X ^ (Nat.factorial (N + 1)) ∣ phi p - ι (phiN N) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, coeff_phi]
    have hι : PowerSeries.coeff m (ι (phiN N)) =
        ∑ k ∈ Finset.Icc 1 N, if m = Nat.factorial k then (1 : ℤ_[p]) else 0 := by
      rw [show PowerSeries.coeff m (ι (phiN N)) = (phiN N).coeff m by simp [ι]]
      simp only [phiN, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    rw [hι]
    by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ m = Nat.factorial k
    · rcases hex with ⟨k, hk1, rfl⟩
      rw [if_pos ⟨k, hk1, rfl⟩]
      have hkN : k ≤ N := by
        by_contra hgt
        have h1 : N + 1 ≤ k := Nat.lt_of_not_ge hgt
        have h2 : Nat.factorial (N + 1) ≤ Nat.factorial k := Nat.factorial_le h1
        omega
      have hsum : ∑ j ∈ Finset.Icc 1 N,
          (if Nat.factorial k = Nat.factorial j then (1 : ℤ_[p]) else 0) = 1 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j hj hjk
          have hj1 : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have hfac : Nat.factorial j < Nat.factorial k := Nat.factorial_lt_of_lt hj1 hlt
            simp [hfac.ne']
          · have hfac : Nat.factorial k < Nat.factorial j := Nat.factorial_lt_of_lt hk1 hgt
            simp [hfac.ne]
        · intro hnot
          exact absurd (Finset.mem_Icc.mpr ⟨hk1, hkN⟩) hnot
      rw [hsum, sub_self]
    · rw [if_neg hex]
      have hsum : ∑ j ∈ Finset.Icc 1 N,
          (if m = Nat.factorial j then (1 : ℤ_[p]) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hne : m ≠ Nat.factorial j := fun hm => hex ⟨j, hj1, hm⟩
        simp [hne]
      rw [hsum, sub_zero]
  have hdvd2 : phi p - ι (phiN N) ∣ -(ι Q) := by
    have hsub := Polynomial.sub_dvd_eval_sub (phi p) (ι (phiN N)) (P.map ι)
    have hQeq : Polynomial.eval (ι (phiN N)) (P.map ι) = ι Q := by
      rw [Polynomial.eval_map, Polynomial.eval₂_hom]
    rw [heval, hQeq, zero_sub] at hsub
    exact hsub
  have hdvdQ : PowerSeries.X ^ (Nat.factorial (N + 1)) ∣ ι Q := dvd_neg.mp (hdvd1.trans hdvd2)
  rw [PowerSeries.X_pow_dvd_iff] at hdvdQ
  have hQ_zero : Q = 0 := by
    ext m
    by_cases hm : m < Nat.factorial (N + 1)
    · have h1 := hdvdQ m hm
      simpa [ι] using h1
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hQ_lt (Nat.le_of_not_lt hm))
  exact hQ_ne hQ_zero

theorem main_proof : type_of% @OMA.S_mo_452243.main := by
  intro p n hp hn
  refine ⟨counterF p n hn, ?_, ?_⟩
  · intro hf0
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single ⟨0, by omega⟩ 1)) hf0
    rw [coeff_counterF_i0, map_zero] at hc
    exact one_ne_zero hc
  · rintro ⟨μ, u, g, hfac⟩
    have hμ0 : μ = 0 := by
      by_contra hne
      have hμ1 : 1 ≤ μ := Nat.one_le_iff_ne_zero.mpr hne
      have hc := congrArg (MvPowerSeries.coeff (Finsupp.single ⟨0, by omega⟩ 1)) hfac
      rw [coeff_counterF_i0] at hc
      have hpow : ((p : MvPowerSeries (Fin n) ℤ_[p]) ^ μ) =
          MvPowerSeries.C ((p : ℤ_[p]) ^ μ) := by
        simp [map_pow]
      rw [mul_assoc, hpow, MvPowerSeries.coeff_C_mul] at hc
      exact not_dvd_one_p p μ hμ1 _ hc
    subst hμ0
    simp only [pow_zero, one_mul] at hfac
    let P := toBivar p n g
    have hP_ne : P ≠ 0 := by
      intro hP0
      have hg_evalX0 : MvPowerSeries.substAlgHom (hasSubst_evalX0 p n) g.toMvPowerSeries = 0 := by
        rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_coe]
        let r : Polynomial (Polynomial ℤ_[p]) →ₐ[ℤ_[p]] PowerSeries ℤ_[p] :=
          { toFun := fun Q => Polynomial.eval PowerSeries.X
              (Q.map (PowerSeries.C.comp (Polynomial.evalRingHom (0 : ℤ_[p]))))
            map_one' := by simp
            map_mul' := fun A B => by simp [Polynomial.map_mul, Polynomial.eval_mul]
            map_zero' := by simp
            map_add' := fun A B => by simp [Polynomial.map_add, Polynomial.eval_add]
            commutes' := fun c => by
              dsimp
              rw [Polynomial.map_C, Polynomial.eval_C]
              simp }
        have hcomp : MvPolynomial.aeval (evalX0 p n) = r.comp (toBivar p n) := by
          refine MvPolynomial.algHom_ext fun i => ?_
          simp only [AlgHom.comp_apply, toBivar, MvPolynomial.aeval_X, r, evalX0]
          split_ifs <;> simp
        rw [AlgHom.congr_fun hcomp g]
        change r P = 0
        rw [hP0, map_zero]
      have hfX0 := congrArg (MvPowerSeries.substAlgHom (hasSubst_evalX0 p n)) hfac
      rw [subst_evalX0_counterF, map_mul, hg_evalX0, mul_zero] at hfX0
      exact PowerSeries.X_ne_zero hfX0
    have heval : Polynomial.eval (phi p) (P.map Polynomial.coeToPowerSeries.ringHom) = 0 := by
      have hfPhi := congrArg (MvPowerSeries.substAlgHom (hasSubst_evalPhi p n)) hfac
      rw [subst_evalPhi_counterF, map_mul] at hfPhi
      have hu_unit : IsUnit (MvPowerSeries.substAlgHom (hasSubst_evalPhi p n)
          (u : MvPowerSeries (Fin n) ℤ_[p])) :=
        (Units.isUnit u).map (MvPowerSeries.substAlgHom (hasSubst_evalPhi p n))
      have hg_zero : MvPowerSeries.substAlgHom (hasSubst_evalPhi p n) g.toMvPowerSeries = 0 :=
        (hu_unit.mul_right_eq_zero).mp hfPhi.symm
      rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_coe] at hg_zero
      let ι := (Polynomial.coeToPowerSeries.ringHom : Polynomial ℤ_[p] →+* PowerSeries ℤ_[p])
      let alg : Polynomial (Polynomial ℤ_[p]) →ₐ[ℤ_[p]] PowerSeries ℤ_[p] :=
        { toFun := fun Q => Polynomial.eval (phi p) (Q.map ι)
          map_one' := by simp
          map_mul' := fun A B => by simp [Polynomial.map_mul, Polynomial.eval_mul]
          map_zero' := by simp
          map_add' := fun A B => by simp [Polynomial.map_add, Polynomial.eval_add]
          commutes' := fun c => by simp [ι, Polynomial.coeToPowerSeries.ringHom] }
      have hcomp : MvPolynomial.aeval (evalPhi p n) = alg.comp (toBivar p n) := by
        refine MvPolynomial.algHom_ext fun i => ?_
        simp only [AlgHom.comp_apply, toBivar, MvPolynomial.aeval_X, alg, evalPhi]
        split_ifs <;> simp [ι, Polynomial.coeToPowerSeries.ringHom]
      change alg (toBivar p n g) = 0
      change (alg.comp (toBivar p n)) g = 0
      rw [← AlgHom.congr_fun hcomp g]
      exact hg_zero
    exact liouville_contradiction p P hP_ne heval

end MO452243

theorem OMA.solution : type_of% @OMA.S_mo_452243.main := MO452243.main_proof
