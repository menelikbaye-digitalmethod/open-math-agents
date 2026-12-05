import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1
import Mathlib

/-!
Sharp Bezout bound for real zeros of a real irreducible bivariate polynomial
that factors nontrivially over the complex numbers, via real-imaginary splitting,
generic shear, and weighted Sylvester determinant degree bounds.
-/

namespace E101P54909H1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical Polynomial

noncomputable def towerEquiv : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (finSuccEquiv ℝ 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv ℝ (Fin 1)))

lemma q23 (Q : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    ((towerEquiv Q).map (Polynomial.evalRingHom x)).eval y = eval (![y, x] : Fin 2 → ℝ) Q := by
  let lhs := (Polynomial.evalRingHom y).comp
    ((Polynomial.mapRingHom (Polynomial.evalRingHom x)).comp towerEquiv.toRingHom)
  change lhs Q = eval _ Q
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    have h : towerEquiv (C r) = Polynomial.C (Polynomial.C r) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      rfl
    change Polynomial.eval y (Polynomial.map _ (towerEquiv (C r))) = eval _ (C r)
    rw [h]
    simp
  · intro i
    change Polynomial.eval y (Polynomial.map _ (towerEquiv (X i))) = eval _ (X i)
    fin_cases i
    · simp [towerEquiv, finSuccEquiv_X_zero]
    · change Polynomial.eval y (Polynomial.map _ (towerEquiv (X (Fin.succ 0)))) =
        eval _ (X (Fin.succ 0))
      have h : towerEquiv (X (Fin.succ 0)) = Polynomial.C Polynomial.X := by
        dsimp [towerEquiv]
        rw [show (1 : Fin 2) = Fin.succ 0 by rfl, finSuccEquiv_X_succ]
        change Polynomial.map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom (Polynomial.C (X 0)) = _
        rw [Polynomial.map_C]
        congr 1
        change uniqueAlgEquiv ℝ (Fin 1) (monomial (Finsupp.single 0 1) 1) = Polynomial.X
        rw [uniqueAlgEquiv_monomial]
        ext k
        simp [Polynomial.coeff_monomial, Polynomial.coeff_X, eq_comm]
      rw [h]
      simp

lemma q11 (Q : MvPolynomial (Fin 2) ℝ) :
    (towerEquiv Q).natDegree ≤ Q.totalDegree ∧
      ∀ j, (towerEquiv Q).coeff j ≠ 0 →
        ((towerEquiv Q).coeff j).natDegree + j ≤ Q.totalDegree := by
  let V := finSuccEquiv ℝ 1 Q
  change ((V.map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom).natDegree ≤ _) ∧ _
  refine ⟨Polynomial.natDegree_map_le.trans (by
    dsimp [V]
    rw [natDegree_finSuccEquiv]
    exact degreeOf_le_totalDegree ..), ?_⟩
  intro j hj
  have hVj : V.coeff j ≠ 0 := by
    intro h0
    apply hj
    change ((V.map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom).coeff j) = 0
    rw [Polynomial.coeff_map, h0, map_zero]
  have ht := totalDegree_coeff_finSuccEquiv_add_le Q j hVj
  change (V.coeff j).totalDegree + j ≤ Q.totalDegree at ht
  have hle : ((towerEquiv Q).coeff j).natDegree ≤ (V.coeff j).totalDegree := by
    change ((V.map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom).coeff j).natDegree ≤ _
    rw [Polynomial.coeff_map]
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    change ((uniqueAlgEquiv ℝ (Fin 1)) (V.coeff j)).coeff k = 0
    rw [coeff_uniqueAlgEquiv]
    by_contra h
    have hm := le_degreeOf_of_mem_support (0 : Fin 1) (mem_support_iff.mpr h)
    have hd := degreeOf_le_totalDegree (V.coeff j) (0 : Fin 1)
    simp only [Subsingleton.elim (default : Fin 1) 0, Finsupp.single_eq_same] at hm
    omega
  omega

lemma q6 (f g : Polynomial (Polynomial ℝ)) (d₁ d₂ : ℕ)
    (hf_deg : f.natDegree ≤ d₁) (hg_deg : g.natDegree ≤ d₂)
    (hf : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ d₁)
    (hg : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ d₂) :
    (f.resultant g).natDegree ≤ d₁ * d₂ := by
  let m := f.natDegree
  let n := g.natDegree
  let M := f.sylvester g m n
  let colW : Fin (m + n) → ℕ := fun j =>
    j.addCases (fun j₁ : Fin m => d₂ + (j₁ : ℕ)) (fun j₂ : Fin n => d₁ + (j₂ : ℕ))
  have hentry (i j : Fin (m + n)) (hne : M i j ≠ 0) :
      (M i j).natDegree + (i : ℕ) ≤ colW j := by
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
      split_ifs at hne ⊢ with hi
      · obtain ⟨hlo, _⟩ := Set.mem_Icc.mp hi
        have hgi := hg ((i : ℕ) - (j₁ : ℕ)) hne
        simp only [colW, Fin.addCases_left]
        omega
      · exact (hne rfl).elim
    | right j₂ =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
      split_ifs at hne ⊢ with hi
      · obtain ⟨hlo, _⟩ := Set.mem_Icc.mp hi
        have hfi := hf ((i : ℕ) - (j₂ : ℕ)) hne
        simp only [colW, Fin.addCases_right]
        omega
      · exact (hne rfl).elim
  change M.det.natDegree ≤ d₁ * d₂
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  have hsign : (Equiv.Perm.sign σ • ∏ j : Fin (m + n), M (σ j) j).natDegree ≤
      (∏ j : Fin (m + n), M (σ j) j).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Units.neg_smul]
  refine hsign.trans ?_
  by_cases hprod0 : (∏ j : Fin (m + n), M (σ j) j) = 0
  · simp [hprod0]
  · have hfac_ne : ∀ j : Fin (m + n), M (σ j) j ≠ 0 :=
      fun j => (Finset.prod_ne_zero_iff.mp hprod0) j (Finset.mem_univ j)
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hsum_le :
        ∑ j : Fin (m + n), ((M (σ j) j).natDegree + (σ j : ℕ)) ≤ ∑ j : Fin (m + n), colW j :=
      Finset.sum_le_sum fun j _ => hentry (σ j) j (hfac_ne j)
    rw [Finset.sum_add_distrib] at hsum_le
    have hperm_sum :
        (∑ j : Fin (m + n), (σ j : ℕ)) = ∑ i : Fin (m + n), (i : ℕ) :=
      Equiv.sum_comp σ (fun i : Fin (m + n) => (i : ℕ))
    have hrow_split :
        (∑ i : Fin (m + n), (i : ℕ)) =
          (∑ j₁ : Fin m, (j₁ : ℕ)) + (m * n + ∑ j₂ : Fin n, (j₂ : ℕ)) := by
      rw [Fin.sum_univ_add]
      simp [Finset.sum_add_distrib, Nat.mul_comm]
    have hcol_split :
        (∑ j : Fin (m + n), colW j) =
          (m * d₂ + ∑ j₁ : Fin m, (j₁ : ℕ)) + (n * d₁ + ∑ j₂ : Fin n, (j₂ : ℕ)) := by
      rw [Fin.sum_univ_add]
      simp [colW, Finset.sum_add_distrib, Nat.mul_comm]
    rw [hperm_sum, hrow_split, hcol_split] at hsum_le
    have hmn : m * d₂ + n * d₁ ≤ d₁ * d₂ + m * n := by
      have hdiff : 0 ≤ (d₁ - m) * (d₂ - n) := Nat.zero_le _
      have hm : m ≤ d₁ := hf_deg
      have hn : n ≤ d₂ := hg_deg
      zify [hm, hn] at hdiff ⊢
      nlinarith
    omega

lemma q3 (u : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (hu : ∀ i, (u i).totalDegree ≤ 1) (F : MvPolynomial (Fin 2) ℝ) :
    (aeval u F).totalDegree ≤ F.totalDegree := by
  have hsum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) ℝ),
      (∀ m ∈ s, (g m).totalDegree ≤ F.totalDegree) →
      (∑ m ∈ s, g m).totalDegree ≤ F.totalDegree := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm]
      exact (totalDegree_add _ _).trans (max_le (hg m (Finset.mem_insert_self m s))
        (ih fun k hk => hg k (Finset.mem_insert_of_mem hk)))
  conv_lhs => rw [F.as_sum, map_sum]
  apply hsum
  intro m hm
  have hm_eq : monomial m (F.coeff m) = C (F.coeff m) * ∏ i : Fin 2, X i ^ m i := by
    rw [monomial_eq, Finsupp.prod_fintype m
      (fun i k => (X i : MvPolynomial (Fin 2) ℝ) ^ k) (fun _ => pow_zero _)]
  rw [hm_eq, map_mul, map_prod, aeval_C]
  have hpow : ∀ i : Fin 2, ((u i) ^ m i).totalDegree ≤ m i := by
    intro i
    exact (totalDegree_pow (u i) (m i)).trans (by simpa using Nat.mul_le_mul_left (m i) (hu i))
  have hprod :
      (∏ i : Fin 2, aeval u ((X i : MvPolynomial (Fin 2) ℝ) ^ m i)).totalDegree ≤ m 0 + m 1 := by
    have h01 : (∏ i : Fin 2, aeval u ((X i : MvPolynomial (Fin 2) ℝ) ^ m i)) =
        (u 0 ^ m 0) * (u 1 ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [h01]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hpow 0) (hpow 1))
  have hmdeg : m 0 + m 1 ≤ F.totalDegree := by
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
  exact (totalDegree_mul _ _).trans (by
    rw [algebraMap_eq, totalDegree_C, zero_add]
    exact hprod.trans hmdeg)

lemma q0 {K : Type*} [Field K] {F : MvPolynomial (Fin 2) K}
    (hu : IsUnit F) : F.totalDegree = 0 := by
  obtain ⟨Q, hFQ⟩ := hu.exists_right_inv
  have hFne : F ≠ 0 := hu.ne_zero
  have hQne : Q ≠ 0 := fun h0 => one_ne_zero (by rw [← hFQ, h0, mul_zero])
  have hmul := MvPolynomial.totalDegree_mul_of_isDomain hFne hQne
  rw [hFQ, MvPolynomial.totalDegree_one] at hmul
  omega

lemma q1 {K : Type*} [Field K] {F : MvPolynomial (Fin 2) K}
    (hF : F ≠ 0) (hdeg : F.totalDegree = 0) : IsUnit F := by
  have hFC : F = MvPolynomial.C (MvPolynomial.coeff 0 F) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hc : MvPolynomial.coeff 0 F ≠ 0 := fun h => hF (by rw [hFC, h, map_zero])
  rw [hFC]
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

lemma q4 {F : MvPolynomial (Fin 2) ℝ} (hF : Irreducible F) :
    1 ≤ F.totalDegree := by
  by_contra h0
  exact hF.not_isUnit (q1 hF.ne_zero (by omega))

lemma q18 {F Q : MvPolynomial (Fin 2) ℝ}
    (hf : Irreducible F) (hq : Irreducible Q) (hn : ¬ F ∣ Q) :
    ∃ H : Polynomial ℝ, H ≠ 0 ∧ H.natDegree ≤ F.totalDegree * Q.totalDegree ∧
      ∀ x y : ℝ, eval ![y, x] F = 0 → eval ![y, x] Q = 0 → H.eval x = 0 := by
  have hd₁_pos : 1 ≤ F.totalDegree := q4 hf
  have hd₂_pos : 1 ≤ Q.totalDegree := q4 hq
  let f := towerEquiv F
  let g := towerEquiv Q
  have hi : Irreducible f := (MulEquiv.irreducible_iff towerEquiv.toMulEquiv).mpr hf
  have hqi : Irreducible g := (MulEquiv.irreducible_iff towerEquiv.toMulEquiv).mpr hq
  by_cases hzf : f.natDegree = 0
  · have he := Polynomial.eq_C_of_natDegree_eq_zero hzf
    have h0 : f.coeff 0 ≠ 0 := fun h => hi.ne_zero (by simpa [h] using he)
    have hb0 : (f.coeff 0).natDegree ≤ F.totalDegree := by
      simpa using (q11 F).2 0 h0
    have hmul : F.totalDegree ≤ F.totalDegree * Q.totalDegree :=
      by simpa using Nat.mul_le_mul_left F.totalDegree hd₂_pos
    refine ⟨f.coeff 0, h0, hb0.trans hmul, ?_⟩
    intro x y hx _
    rw [← q23] at hx
    change (f.map (Polynomial.evalRingHom x)).eval y = 0 at hx
    rw [he] at hx
    simpa using hx
  by_cases hzg : g.natDegree = 0
  · have he := Polynomial.eq_C_of_natDegree_eq_zero hzg
    have h0 : g.coeff 0 ≠ 0 := fun h => hqi.ne_zero (by simpa [h] using he)
    have hb0 : (g.coeff 0).natDegree ≤ Q.totalDegree := by
      simpa using (q11 Q).2 0 h0
    have hmul : Q.totalDegree ≤ F.totalDegree * Q.totalDegree :=
      by simpa using Nat.mul_le_mul_right Q.totalDegree hd₁_pos
    refine ⟨g.coeff 0, h0, hb0.trans hmul, ?_⟩
    intro x y _ hy
    rw [← q23] at hy
    change (g.map (Polynomial.evalRingHom x)).eval y = 0 at hy
    rw [he] at hy
    simpa using hy
  have hprim := hi.isPrimitive hzf
  let ι : Polynomial ℝ →+* FractionRing (Polynomial ℝ) := algebraMap _ _
  have hirr : Irreducible (f.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hi
  have hn' : ¬ f.map ι ∣ g.map ι := by
    intro h
    obtain ⟨b, hb⟩ := hprim.dvd_of_fraction_map_dvd_fraction_map h
    exact hn ⟨towerEquiv.symm b, towerEquiv.injective (by simpa [map_mul] using hb)⟩
  have hc := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr).coprime_iff_not_dvd.mpr hn'
  have hR : f.resultant g ≠ 0 := by
    intro h
    apply Polynomial.resultant_ne_zero _ _ hc
    have inj := FaithfulSMul.algebraMap_injective (Polynomial ℝ) (FractionRing (Polynomial ℝ))
    change (f.map ι).resultant (g.map ι) (f.map ι).natDegree (g.map ι).natDegree = 0
    rw [Polynomial.natDegree_map_eq_of_injective inj, Polynomial.natDegree_map_eq_of_injective inj,
      Polynomial.resultant_map_map]
    exact (congrArg ι h).trans (map_zero ι)
  have hdeg := q6 f g F.totalDegree Q.totalDegree
    (q11 F).1 (q11 Q).1
    (q11 F).2 (q11 Q).2
  refine ⟨f.resultant g, hR, hdeg, ?_⟩
  obtain ⟨u, v, _, _, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hzf)
  intro x y hx hy
  rw [← q23] at hx hy
  change (f.map (Polynomial.evalRingHom x)).eval y = 0 at hx
  change (g.map (Polynomial.evalRingHom x)).eval y = 0 at hy
  have h := congrArg (fun W : Polynomial (Polynomial ℝ) => (W.map (Polynomial.evalRingHom x)).eval y) huv
  simpa [hx, hy] using h.symm

noncomputable def q25 (c : ℝ) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  aeval ![X 1 - C c * X 0, X 0]

noncomputable def q26 (c : ℝ) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  aeval ![X 1, X 0 + C c * X 1]

noncomputable def q24 (c : ℝ) : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  AlgEquiv.ofAlgHom (q25 c) (q26 c)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [q25, q26])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [q25, q26])

lemma q9 (c : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    (q24 c F).totalDegree = F.totalDegree := by
  have hu : ∀ i : Fin 2, (![X 1 - C c * X 0, X 0] i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · dsimp
      refine (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) ?_)
      exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
    · simp [totalDegree_X]
  have hv : ∀ i : Fin 2, (![X 1, X 0 + C c * X 1] i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · simp [totalDegree_X]
    · dsimp
      refine (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) ?_)
      exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  apply le_antisymm
  · exact q3 _ hu F
  · conv_lhs => rw [← (q24 c).symm_apply_apply F]
    exact q3 _ hv (q24 c F)

lemma q19 (c : ℝ) (Q : MvPolynomial (Fin 2) ℝ) (p : ℝ²) :
    eval (![p 1, p 0 + c * p 1] : Fin 2 → ℝ) (q24 c Q) = eval (fun i => p i) Q := by
  change ((eval (![p 1, p 0 + c * p 1] : Fin 2 → ℝ)).comp (q25 c).toRingHom) Q =
    eval (fun i => p i) Q
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [q25]
  · intro i
    fin_cases i <;> simp [q25]

lemma q16 {F Q : MvPolynomial (Fin 2) ℝ}
    (hf : Irreducible F) (hq : Irreducible Q) (hn : ¬ F ∣ Q) (T : Finset ℝ²)
    (hT : ∀ p ∈ T, eval (fun i => p i) F = 0 ∧ eval (fun i => p i) Q = 0) :
    T.card ≤ F.totalDegree * Q.totalDegree := by
  let Bslopes : Finset ℝ :=
    (T.offDiag.filter (fun pq => pq.1 1 ≠ pq.2 1)).image
      (fun pq => (pq.1 0 - pq.2 0) / (pq.2 1 - pq.1 1))
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset Bslopes
  let xc : ℝ² → ℝ := fun p => p 0 + c * p 1
  have hxc_inj : Set.InjOn xc (T : Set ℝ²) := by
    intro p hp q hq heq
    dsimp [xc] at heq
    by_contra hpq
    by_cases h1 : p 1 = q 1
    · rw [h1] at heq
      have h0 : p 0 = q 0 := by linarith
      apply hpq
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · have hmem : (p, q) ∈ T.offDiag.filter (fun pq => pq.1 1 ≠ pq.2 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, h1⟩
      have hsub : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hceq : c = (p 0 - q 0) / (q 1 - p 1) := by
        rw [eq_div_iff hsub]
        linarith
      exact hc (hceq ▸ Finset.mem_image_of_mem _ hmem)
  let F' := q24 c F
  let Q' := q24 c Q
  have hf' : Irreducible F' := (MulEquiv.irreducible_iff (q24 c).toMulEquiv).mpr hf
  have hq' : Irreducible Q' := (MulEquiv.irreducible_iff (q24 c).toMulEquiv).mpr hq
  have hn' : ¬ F' ∣ Q' := by
    rintro ⟨R, hR⟩
    exact hn ⟨(q24 c).symm R, (q24 c).injective (by simpa [map_mul] using hR)⟩
  obtain ⟨H, hHne, hHdeg, hHzero⟩ := q18 hf' hq' hn'
  have hmaps : Set.MapsTo xc (T : Set ℝ²) (H.roots.toFinset : Set ℝ) := by
    intro p hp
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hHne]
    apply hHzero (xc p) (p 1)
    · rw [q19]
      exact (hT p hp).1
    · rw [q19]
      exact (hT p hp).2
  calc
    T.card ≤ H.roots.toFinset.card := Finset.card_le_card_of_injOn xc hmaps hxc_inj
    _ ≤ H.roots.card := Multiset.toFinset_card_le _
    _ ≤ H.natDegree := Polynomial.card_roots' H
    _ ≤ F'.totalDegree * Q'.totalDegree := hHdeg
    _ = F.totalDegree * Q.totalDegree := by
        rw [q9, q9]

lemma q7 {α : Type*} [DecidableEq α] (L : List α) (w : α → ℕ) :
    (∑ x ∈ L.toFinset, w x) ≤ (L.map w).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      omega
    · rw [Finset.sum_insert ha]
      omega

lemma q17 :
    ∀ k : ℕ, ∀ U : MvPolynomial (Fin 2) ℝ, U ≠ 0 → U.totalDegree = k →
      ∃ C : Finset (MvPolynomial (Fin 2) ℝ),
        (∑ F ∈ C, F.totalDegree) ≤ k ∧
        (∀ F ∈ C, Irreducible F ∧ F ∣ U) ∧
        (∀ p : ℝ², eval (fun i => p i) U = 0 → ∃ F ∈ C, eval (fun i => p i) F = 0) := by
  have hlist :
      ∀ k : ℕ, ∀ U : MvPolynomial (Fin 2) ℝ, U ≠ 0 → U.totalDegree = k →
        ∃ L : List (MvPolynomial (Fin 2) ℝ),
          (L.map MvPolynomial.totalDegree).sum = k ∧
          (∀ F ∈ L, Irreducible F ∧ F ∣ U) ∧
          (∀ p : ℝ², eval (fun i => p i) U = 0 → ∃ F ∈ L, eval (fun i => p i) F = 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U hU hdeg
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨[], by simp, by simp, ?_⟩
        intro p hp
        have hu := q1 hU hdeg
        obtain ⟨W, hUW⟩ := hu.exists_right_inv
        have h1 := congrArg (eval (fun i => p i)) hUW
        rw [map_mul, map_one, hp, zero_mul] at h1
        exact (zero_ne_one h1).elim
      · by_cases hirr : Irreducible U
        · refine ⟨[U], by simp [hdeg], ?_, fun p hp => ⟨U, by simp, hp⟩⟩
          intro F hF
          simp only [List.mem_singleton] at hF
          subst hF
          exact ⟨hirr, dvd_rfl⟩
        · have hnu : ¬ IsUnit U := fun hu => hk0 (hdeg.symm.trans (q0 hu))
          rw [irreducible_iff] at hirr
          push Not at hirr
          obtain ⟨A, B, hAB, hAu, hBu⟩ := hirr hnu
          have hAne : A ≠ 0 := fun h0 => hU (by rw [hAB, h0, zero_mul])
          have hBne : B ≠ 0 := fun h0 => hU (by rw [hAB, h0, mul_zero])
          have hApos : 1 ≤ A.totalDegree := by
            by_contra h0
            exact hAu (q1 hAne (by omega))
          have hBpos : 1 ≤ B.totalDegree := by
            by_contra h0
            exact hBu (q1 hBne (by omega))
          have hsum : A.totalDegree + B.totalDegree = k := by
            rw [← hdeg, hAB]
            exact (MvPolynomial.totalDegree_mul_of_isDomain hAne hBne).symm
          obtain ⟨LA, hLAsum, hLAprop, hLAcov⟩ := ih A.totalDegree (by omega) A hAne rfl
          obtain ⟨LB, hLBsum, hLBprop, hLBcov⟩ := ih B.totalDegree (by omega) B hBne rfl
          refine ⟨LA ++ LB, ?_, ?_, ?_⟩
          · rw [List.map_append, List.sum_append, hLAsum, hLBsum, hsum]
          · intro F hF
            rcases List.mem_append.mp hF with hFA | hFB
            · obtain ⟨hi, hdvd⟩ := hLAprop F hFA
              exact ⟨hi, hAB ▸ dvd_mul_of_dvd_left hdvd B⟩
            · obtain ⟨hi, hdvd⟩ := hLBprop F hFB
              exact ⟨hi, hAB ▸ dvd_mul_of_dvd_right hdvd A⟩
          · intro p hp
            rw [hAB, map_mul, mul_eq_zero] at hp
            rcases hp with hA0 | hB0
            · obtain ⟨F, hF, hFp⟩ := hLAcov p hA0
              exact ⟨F, List.mem_append_left LB hF, hFp⟩
            · obtain ⟨F, hF, hFp⟩ := hLBcov p hB0
              exact ⟨F, List.mem_append_right LA hF, hFp⟩
  intro k U hU hdeg
  obtain ⟨L, hsum, hprop, hcov⟩ := hlist k U hU hdeg
  refine ⟨L.toFinset, (q7 L MvPolynomial.totalDegree).trans hsum.le, ?_, ?_⟩
  · intro F hF
    exact hprop F (List.mem_toFinset.mp hF)
  · intro p hp
    obtain ⟨F, hF, hFp⟩ := hcov p hp
    exact ⟨F, List.mem_toFinset.mpr hF, hFp⟩

lemma q20 {U V : MvPolynomial (Fin 2) ℝ} {k : ℕ}
    (hU : U ≠ 0) (hV : V ≠ 0) (hUd : U.totalDegree ≤ k) (hVd : V.totalDegree ≤ k)
    (hcop : ¬ ∃ H : MvPolynomial (Fin 2) ℝ, Irreducible H ∧ H ∣ U ∧ H ∣ V)
    (T : Finset ℝ²)
    (hT : ∀ p ∈ T, eval (fun i => p i) U = 0 ∧ eval (fun i => p i) V = 0) :
    T.card ≤ k ^ 2 := by
  obtain ⟨CU, hCUsum, hCUprop, hCUcov⟩ := q17 U.totalDegree U hU rfl
  obtain ⟨CV, hCVsum, hCVprop, hCVcov⟩ := q17 V.totalDegree V hV rfl
  let cell : MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℝ → Finset ℝ² := fun F Q =>
    T.filter (fun p => eval (fun i => p i) F = 0 ∧ eval (fun i => p i) Q = 0)
  have hsub : T ⊆ CU.biUnion (fun F => CV.biUnion (fun Q => cell F Q)) := by
    intro p hp
    obtain ⟨F, hF, hFp⟩ := hCUcov p (hT p hp).1
    obtain ⟨Q, hQ, hQp⟩ := hCVcov p (hT p hp).2
    exact Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_biUnion.mpr
      ⟨Q, hQ, Finset.mem_filter.mpr ⟨hp, hFp, hQp⟩⟩⟩
  have hcell_le (F Q : MvPolynomial (Fin 2) ℝ) (hF : F ∈ CU) (hQ : Q ∈ CV) :
      (cell F Q).card ≤ F.totalDegree * Q.totalDegree := by
    have hf := (hCUprop F hF).1
    have hq := (hCVprop Q hQ).1
    have hndvd : ¬ F ∣ Q := by
      intro hdvd
      exact hcop ⟨F, hf, (hCUprop F hF).2, dvd_trans hdvd (hCVprop Q hQ).2⟩
    exact q16 hf hq hndvd (cell F Q) (fun p hp => (Finset.mem_filter.mp hp).2)
  calc
    T.card ≤ (CU.biUnion (fun F => CV.biUnion (fun Q => cell F Q))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ F ∈ CU, (CV.biUnion (fun Q => cell F Q)).card := Finset.card_biUnion_le
    _ ≤ ∑ F ∈ CU, ∑ Q ∈ CV, (cell F Q).card :=
        Finset.sum_le_sum fun F _ => Finset.card_biUnion_le
    _ ≤ ∑ F ∈ CU, ∑ Q ∈ CV, F.totalDegree * Q.totalDegree :=
        Finset.sum_le_sum fun F hF => Finset.sum_le_sum fun Q hQ => hcell_le F Q hF hQ
    _ = (∑ F ∈ CU, F.totalDegree) * (∑ Q ∈ CV, Q.totalDegree) := by
        rw [Finset.sum_mul_sum]
    _ ≤ U.totalDegree * V.totalDegree := Nat.mul_le_mul hCUsum hCVsum
    _ ≤ k * k := Nat.mul_le_mul hUd hVd
    _ = k ^ 2 := ( sq k ).symm

noncomputable def q27 (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ P.support, monomial m (coeff m P).re

noncomputable def q28 (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ P.support, monomial m (coeff m P).im

lemma q21 (P : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    coeff m (q27 P) = (coeff m P).re := by
  rw [q27, coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      rw [coeff_monomial, if_neg hbm]
    · exact fun h => (h hm).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : coeff m P = 0 := notMem_support_iff.mp hm
      simp [h0]
    · intro b hb
      have hbm : b ≠ m := fun e => hm (e ▸ hb)
      rw [coeff_monomial, if_neg hbm]

lemma q22 (P : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    coeff m (q28 P) = (coeff m P).im := by
  rw [q28, coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      rw [coeff_monomial, if_neg hbm]
    · exact fun h => (h hm).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : coeff m P = 0 := notMem_support_iff.mp hm
      simp [h0]
    · intro b hb
      have hbm : b ≠ m := fun e => hm (e ▸ hb)
      rw [coeff_monomial, if_neg hbm]

lemma q12 (P : MvPolynomial (Fin 2) ℂ) :
    (q27 P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_mono
  intro m hm
  rw [mem_support_iff, q21] at hm
  exact mem_support_iff.mpr fun h0 => hm (by simp [h0])

lemma q13 (P : MvPolynomial (Fin 2) ℂ) :
    (q28 P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_mono
  intro m hm
  rw [mem_support_iff, q22] at hm
  exact mem_support_iff.mpr fun h0 => hm (by simp [h0])

lemma q15 (P : MvPolynomial (Fin 2) ℂ) :
    P = (q27 P).map (algebraMap ℝ ℂ) + C Complex.I * (q28 P).map (algebraMap ℝ ℂ) := by
  ext m
  rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, q21, q22]
  change coeff m P = ((coeff m P).re : ℂ) + Complex.I * ((coeff m P).im : ℂ)
  apply Complex.ext <;> simp

lemma q8 (Q : MvPolynomial (Fin 2) ℝ) (p : ℝ²) :
    eval (fun i => (p i : ℂ)) (Q.map (algebraMap ℝ ℂ)) = (eval (fun i => p i) Q : ℂ) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

lemma q5 (P : MvPolynomial (Fin 2) ℂ) (p : ℝ²)
    (hp : eval (fun i => (p i : ℂ)) P = 0) :
    eval (fun i => p i) (q27 P) = 0 ∧ eval (fun i => p i) (q28 P) = 0 := by
  conv_lhs at hp => rw [q15 P]
  rw [map_add, map_mul, eval_C, q8, q8] at hp
  have hre := congrArg Complex.re hp
  have him := congrArg Complex.im hp
  simp at hre him
  exact ⟨hre, him⟩

lemma q2 (Q : MvPolynomial (Fin 2) ℝ) :
    (Q.map (algebraMap ℝ ℂ)).totalDegree = Q.totalDegree := by
  have hsup : (Q.map (algebraMap ℝ ℂ)).support = Q.support := by
    ext m
    simp only [mem_support_iff, coeff_map]
    change (((coeff m Q : ℝ) : ℂ) ≠ 0) ↔ coeff m Q ≠ 0
    simp
  simp only [totalDegree, hsup]

lemma q10 {H G : MvPolynomial (Fin 2) ℝ}
    (hdvd : H.map (algebraMap ℝ ℂ) ∣ G.map (algebraMap ℝ ℂ)) : H ∣ G := by
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨q27 Q, ?_⟩
  ext m
  have hm := congrArg (fun W => (coeff m W).re) hQ
  rw [coeff_map] at hm
  change (((coeff m G : ℝ) : ℂ)).re = (coeff m (H.map (algebraMap ℝ ℂ) * Q)).re at hm
  rw [Complex.ofReal_re] at hm
  rw [hm, coeff_mul, coeff_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [coeff_map, q21]
  change (((coeff xy.1 H : ℝ) : ℂ) * coeff xy.2 Q).re = coeff xy.1 H * (coeff xy.2 Q).re
  simp

lemma q14 {G : MvPolynomial (Fin 2) ℝ} (hG : Irreducible G)
    {P : MvPolynomial (Fin 2) ℂ} (hPdvd : P ∣ G.map (algebraMap ℝ ℂ))
    (hP1 : 1 ≤ P.totalDegree) (hPlt : P.totalDegree < G.totalDegree)
    (T : Finset ℝ²) (hT : ∀ p ∈ T, eval (fun i => (p i : ℂ)) P = 0) :
    T.card ≤ P.totalDegree ^ 2 := by
  let U := q27 P
  let V := q28 P
  have hUd : U.totalDegree ≤ P.totalDegree := q12 P
  have hVd : V.totalDegree ≤ P.totalDegree := q13 P
  have no_real_div (H : MvPolynomial (Fin 2) ℝ) (hH : Irreducible H) (hHd : H.totalDegree < G.totalDegree) :
      ¬ (H.map (algebraMap ℝ ℂ) ∣ P) := by
    intro hHP
    have hHG : H ∣ G := q10 (dvd_trans hHP hPdvd)
    have hassoc : Associated H G := hH.associated_of_dvd hG hHG
    obtain ⟨u, hu⟩ := hassoc
    have hu_deg : (u : MvPolynomial (Fin 2) ℝ).totalDegree = 0 :=
      q0 u.isUnit
    have hdeg_eq : G.totalDegree = H.totalDegree := by
      rw [← hu, MvPolynomial.totalDegree_mul_of_isDomain hH.ne_zero u.ne_zero, hu_deg, add_zero]
    omega
  have hU_ne : U ≠ 0 := by
    intro hU0
    have hPeq : P = C Complex.I * V.map (algebraMap ℝ ℂ) := by
      conv_lhs => rw [q15 P]
      change U.map (algebraMap ℝ ℂ) + C Complex.I * V.map (algebraMap ℝ ℂ) = _
      rw [hU0, map_zero, zero_add]
    have hVdvdP : V.map (algebraMap ℝ ℂ) ∣ P :=
      hPeq ▸ dvd_mul_left (V.map (algebraMap ℝ ℂ)) (C Complex.I)
    have hVG : V ∣ G := q10 (dvd_trans hVdvdP hPdvd)
    have hVne : V ≠ 0 := by
      intro hV0
      rw [hV0, map_zero, mul_zero] at hPeq
      rw [hPeq, totalDegree_zero] at hP1
      omega
    have hVP_deg : P.totalDegree ≤ V.totalDegree := by
      rw [hPeq]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, q2]
    have hVnu : ¬ IsUnit V := fun hu => by
      have := q0 hu
      omega
    obtain ⟨W, hGW⟩ := hVG
    rcases hG.isUnit_or_isUnit hGW with hVu | hWu
    · exact hVnu hVu
    · have hW0 : W.totalDegree = 0 := q0 hWu
      have hWne : W ≠ 0 := hWu.ne_zero
      have hGdeg : G.totalDegree = V.totalDegree := by
        rw [hGW, MvPolynomial.totalDegree_mul_of_isDomain hVne hWne, hW0, add_zero]
      omega
  have hV_ne : V ≠ 0 := by
    intro hV0
    have hPeq : P = U.map (algebraMap ℝ ℂ) := by
      conv_lhs => rw [q15 P]
      change U.map (algebraMap ℝ ℂ) + C Complex.I * V.map (algebraMap ℝ ℂ) = _
      rw [hV0, map_zero, mul_zero, add_zero]
    have hUG : U ∣ G := q10 (hPeq ▸ hPdvd)
    have hUP_deg : P.totalDegree = U.totalDegree := by
      rw [hPeq, q2]
    have hUnu : ¬ IsUnit U := fun hu => by
      have := q0 hu
      omega
    obtain ⟨W, hGW⟩ := hUG
    rcases hG.isUnit_or_isUnit hGW with hUu | hWu
    · exact hUnu hUu
    · have hW0 : W.totalDegree = 0 := q0 hWu
      have hWne : W ≠ 0 := hWu.ne_zero
      have hGdeg : G.totalDegree = U.totalDegree := by
        rw [hGW, MvPolynomial.totalDegree_mul_of_isDomain hU_ne hWne, hW0, add_zero]
      omega
  have hcop : ¬ ∃ H : MvPolynomial (Fin 2) ℝ, Irreducible H ∧ H ∣ U ∧ H ∣ V := by
    rintro ⟨H, hH, hHU, hHV⟩
    have hHle : H.totalDegree ≤ U.totalDegree :=
      MvPolynomial.totalDegree_le_of_dvd_of_isDomain hHU hU_ne
    have hHP : H.map (algebraMap ℝ ℂ) ∣ P := by
      conv_rhs => rw [q15 P]
      change H.map (algebraMap ℝ ℂ) ∣ U.map (algebraMap ℝ ℂ) + C Complex.I * V.map (algebraMap ℝ ℂ)
      have h1 : H.map (algebraMap ℝ ℂ) ∣ U.map (algebraMap ℝ ℂ) := by
        obtain ⟨R, hUR⟩ := hHU
        exact ⟨R.map (algebraMap ℝ ℂ), by rw [hUR, map_mul]⟩
      have h2 : H.map (algebraMap ℝ ℂ) ∣ V.map (algebraMap ℝ ℂ) := by
        obtain ⟨R, hVR⟩ := hHV
        exact ⟨R.map (algebraMap ℝ ℂ), by rw [hVR, map_mul]⟩
      exact dvd_add h1 (dvd_mul_of_dvd_right h2 _)
    exact no_real_div H hH (lt_of_le_of_lt (hHle.trans hUd) hPlt) hHP
  exact q20 hU_ne hV_ne hUd hVd hcop T
    (fun p hp => q5 P p (hT p hp))

theorem h1_sol : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1.H1 := by
  intro G hG hGnot S hS
  let GC : MvPolynomial (Fin 2) ℂ := G.map (algebraMap ℝ ℂ)
  change ¬ Irreducible GC at hGnot
  have hGpos : 1 ≤ G.totalDegree := q4 hG
  have hGC_deg : GC.totalDegree = G.totalDegree := q2 G
  have hGC_nu : ¬ IsUnit GC := fun hu => by
    have := q0 hu
    omega
  rw [irreducible_iff] at hGnot
  push Not at hGnot
  obtain ⟨A, B, hAB, hAu, hBu⟩ := hGnot hGC_nu
  have hAne : A ≠ 0 := fun h0 => by
    have hAB0 : GC = 0 := by rw [hAB, h0, zero_mul]
    rw [hAB0, totalDegree_zero] at hGC_deg
    omega
  have hBne : B ≠ 0 := fun h0 => by
    have hAB0 : GC = 0 := by rw [hAB, h0, mul_zero]
    rw [hAB0, totalDegree_zero] at hGC_deg
    omega
  have hA1 : 1 ≤ A.totalDegree := by
    by_contra h0
    exact hAu (q1 hAne (by omega))
  have hB1 : 1 ≤ B.totalDegree := by
    by_contra h0
    exact hBu (q1 hBne (by omega))
  have hsum : A.totalDegree + B.totalDegree = G.totalDegree := by
    rw [← hGC_deg, hAB]
    exact (MvPolynomial.totalDegree_mul_of_isDomain hAne hBne).symm
  let SA := S.filter (fun p => eval (fun i => (p i : ℂ)) A = 0)
  let SB := S.filter (fun p => eval (fun i => (p i : ℂ)) B = 0)
  have hcov : S ⊆ SA ∪ SB := by
    intro p hp
    have h0 : eval (fun i => (p i : ℂ)) GC = 0 := by
      dsimp [GC]
      rw [q8, hS p hp, Complex.ofReal_zero]
    rw [hAB, map_mul, mul_eq_zero] at h0
    rcases h0 with hA0 | hB0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hA0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hB0⟩)
  have hAdvd : A ∣ G.map (algebraMap ℝ ℂ) := ⟨B, hAB⟩
  have hBdvd : B ∣ G.map (algebraMap ℝ ℂ) := ⟨A, by change GC = B * A; rw [hAB, mul_comm]⟩
  have hSA_le : SA.card ≤ A.totalDegree ^ 2 :=
    q14 hG hAdvd hA1 (by omega) SA
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hSB_le : SB.card ≤ B.totalDegree ^ 2 :=
    q14 hG hBdvd hB1 (by omega) SB
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hsq : A.totalDegree ^ 2 + B.totalDegree ^ 2 ≤ G.totalDegree ^ 2 := by
    rw [← hsum]
    nlinarith
  calc
    S.card ≤ (SA ∪ SB).card := Finset.card_le_card hcov
    _ ≤ SA.card + SB.card := Finset.card_union_le SA SB
    _ ≤ A.totalDegree ^ 2 + B.totalDegree ^ 2 := Nat.add_le_add hSA_le hSB_le
    _ ≤ G.totalDegree ^ 2 := hsq

end E101P54909H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1.H1 :=
  E101P54909H1.h1_sol
