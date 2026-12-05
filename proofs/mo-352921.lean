import OMAStatements.S_mo_352921

-- Crux. For every universe u, all commutative rings Q and B of type Type u,
-- every n d : ℕ, every ring homomorphism f : Q → MvPolynomial (Fin n) B,
-- and every b : Fin n → B,
-- if Tor_i^Q(MvPolynomial (Fin n) B, N) vanishes for every i > d and every
-- Q-module N (scalars via f), then Tor_i^Q(B, N) vanishes for every
-- i > d + n and every Q-module N (scalars via evaluation at b composed with f).
-- Induct by using the short exact sequence for multiplication by X - C (b 0)
-- and evaluation at b 0, treating the remaining variables as coefficients.

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

universe u

noncomputable section

private def torBound {Q : Type u} [CommRing Q] (M : ModuleCat.{u} Q) (d : ℕ) : Prop :=
  ∀ i : ℕ, d < i → ∀ N : ModuleCat.{u} Q,
    IsZero (((Tor (ModuleCat.{u} Q) i).obj M).obj N)

private theorem torBound_iso {Q : Type u} [CommRing Q]
    {M M' : ModuleCat.{u} Q} (e : M ≅ M') {d : ℕ} (h : torBound M d) :
    torBound M' d := by
  intro i hi N
  exact (h i hi N).of_iso (((Tor (ModuleCat.{u} Q) i).mapIso e).app N).symm

private theorem torBound_flat {Q : Type u} [CommRing Q] (M : ModuleCat.{u} Q)
    [Module.Flat Q M] : torBound M 0 := by
  intro i hi N
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  let P := Classical.choice (HasProjectiveResolution.out (Z := N))
  let F := tensorLeft M
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj F (j + 1))
  change IsZero (((F.mapHomologicalComplex _).obj P.complex).homology (j + 1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact (P.complex_exactAt_succ j).map F

private theorem torBound_shortExact {Q : Type u} [CommRing Q]
    {S : ShortComplex (ModuleCat.{u} Q)} (hS : S.ShortExact) {d : ℕ}
    (h₁ : torBound S.X₁ d) (h₂ : torBound S.X₂ d) : torBound S.X₃ (d + 1) := by
  intro i hi N
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  -- Resolve the second tensor factor. Its projective terms preserve short exactness.
  let P := Classical.choice (HasProjectiveResolution.out (Z := N))
  let F : ModuleCat.{u} Q ⥤ ChainComplex (ModuleCat.{u} Q) ℕ :=
    { obj M := ((tensorLeft M).mapHomologicalComplex _).obj P.complex
      map f := (((tensoringLeft _).map f).mapHomologicalComplex _).app P.complex
      map_id M := by simp
      map_comp f g := by simp }
  let : F.PreservesZeroMorphisms := ⟨by
    intro M M'
    ext k : 1
    simp [F]; rfl⟩
  let T := S.map F
  have hT : T.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro k
    have : Projective (P.complex.X k) := P.projective k
    exact hS.map_of_exact (tensorRight (P.complex.X k))
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj (tensorLeft S.X₃) (j + 1))
  have e₁ := P.isoLeftDerivedObj (tensorLeft S.X₁) j
  have e₂ := P.isoLeftDerivedObj (tensorLeft S.X₂) (j + 1)
  have h₁' : IsZero (T.X₁.homology j) := (h₁ j (by omega) N).of_iso e₁.symm
  have h₂' : IsZero (T.X₂.homology (j + 1)) := (h₂ (j + 1) (by omega) N).of_iso e₂.symm
  exact (hT.homology_exact₃ (j + 1) j (by simp)).isZero_of_both_isZero h₂' h₁'

private abbrev ringModule {Q B : Type u} [CommRing Q] [CommRing B]
    (f : Q →+* B) : ModuleCat.{u} Q :=
  letI := f.toAlgebra
  ModuleCat.of Q B

private def ringModuleIso {Q B B' : Type u} [CommRing Q] [CommRing B] [CommRing B']
    {f : Q →+* B} {g : Q →+* B'} (e : B ≃+* B')
    (h : ∀ q, e (f q) = g q) : ringModule f ≅ ringModule g := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  refine LinearEquiv.toModuleIso
    { e.toAddEquiv with map_smul' := ?_ }
  intro q x
  change e (f q * x) = g q * e x
  rw [map_mul, h]

private theorem specializeBound {Q B : Type u} [CommRing Q] [CommRing B]
    (n : ℕ) (f : Q →+* MvPolynomial (Fin n) B) (b : Fin n → B) (d : ℕ)
    (hf : torBound (ringModule f) d) :
    torBound (ringModule ((MvPolynomial.eval b).comp f)) (d + n) := by
  induction n generalizing d with
  | zero =>
    let e := MvPolynomial.isEmptyAlgEquiv B (Fin 0)
    have he : e.toRingHom = MvPolynomial.eval b := by
      apply MvPolynomial.ringHom_ext
      · intro x
        change e (MvPolynomial.C x) = _
        rw [show e (MvPolynomial.C x) = x from e.commutes x]
        simp
      · intro i
        exact Fin.elim0 i
    exact torBound_iso (ringModuleIso e.toRingEquiv fun q ↦
      DFunLike.congr_fun he (f q)) (d := d) hf
  | succ n ih =>
    let e := MvPolynomial.finSuccEquiv B n
    let c : MvPolynomial (Fin n) B := MvPolynomial.C (b 0)
    let g := (Polynomial.evalRingHom c).comp e.toRingHom
    let h := g.comp f
    let := f.toAlgebra
    let := h.toAlgebra
    let a := e.symm (Polynomial.X - Polynomial.C c)
    let l := LinearMap.mulLeft Q a
    let k : MvPolynomial (Fin (n + 1)) B →ₗ[Q] MvPolynomial (Fin n) B :=
      { toFun := g
        map_add' := g.map_add
        map_smul' := fun q p ↦ show g (f q * p) = g (f q) * g p from g.map_mul _ _ }
    have hExact : Function.Exact l k := by
      intro p
      change Polynomial.eval c (e p) = 0 ↔ ∃ t, a * t = p
      rw [← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot]
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨e.symm t, e.injective (by simpa [a, map_mul] using ht.symm)⟩
      · rintro ⟨t, ht⟩
        exact ⟨e t, by simpa [a, map_mul] using (congrArg e ht).symm⟩
    have hInj : Function.Injective l := by
      intro p q hpq
      apply e.injective
      apply (Polynomial.monic_X_sub_C c).isRegular.left
      have hh := congrArg e hpq
      simpa only [l, LinearMap.mulLeft_apply, map_mul, a, AlgEquiv.apply_symm_apply] using hh
    have hSurj : Function.Surjective k := by
      intro p
      exact ⟨e.symm (Polynomial.C p), by simp [k, g, Polynomial.evalRingHom]⟩
    let T := ModuleCat.shortComplexOfCompEqZero l k (by
      ext p : 1
      exact hExact.apply_apply_eq_zero p)
    have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T hExact hInj hSurj
    have hh : torBound (ringModule h) (d + 1) := torBound_shortExact hT hf hf
    have he : (MvPolynomial.eval (b ∘ Fin.succ)).comp g = MvPolynomial.eval b := by
      apply MvPolynomial.ringHom_ext
      · intro p
        simp [g, e, MvPolynomial.finSuccEquiv_apply, Polynomial.evalRingHom]
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [g, e, c, MvPolynomial.finSuccEquiv_X_zero, Polynomial.evalRingHom]
        · simp [g, e, MvPolynomial.finSuccEquiv_X_succ, Polynomial.evalRingHom]
    have hb := ih h (b ∘ Fin.succ) (d + 1) hh
    change torBound (ringModule (((MvPolynomial.eval (b ∘ Fin.succ)).comp g).comp f))
      (d + 1 + n) at hb
    rw [he] at hb
    simpa only [Nat.add_assoc, Nat.add_comm 1 n, Nat.succ_eq_add_one] using hb

private theorem polynomialEvalBound {A : Type u} [CommRing A] {k n : ℕ}
    (b : Fin k → MvPolynomial (Fin n) A) :
    torBound (ringModule (MvPolynomial.eval₂Hom MvPolynomial.C b)) k := by
  let Q := MvPolynomial (Fin k) A
  let B := MvPolynomial (Fin n) A
  let e : MvPolynomial (Fin n) Q ≃ₐ[A] MvPolynomial (Fin k) B :=
    (MvPolynomial.sumAlgEquiv A (Fin n) (Fin k)).symm.trans
      ((MvPolynomial.renameEquiv A (Equiv.sumComm (Fin n) (Fin k))).trans
        (MvPolynomial.sumAlgEquiv A (Fin k) (Fin n)))
  let f : Q →+* MvPolynomial (Fin k) B := MvPolynomial.map (MvPolynomial.C : A →+* B)
  have he : e.toRingHom.comp MvPolynomial.C = f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change e (MvPolynomial.C (MvPolynomial.C a)) = f (MvPolynomial.C a)
      rw [show f (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.C a) from
        MvPolynomial.map_C _ _]
      change MvPolynomial.sumAlgEquiv A (Fin k) (Fin n)
        (MvPolynomial.rename Sum.swap
          ((MvPolynomial.sumAlgEquiv A (Fin n) (Fin k)).symm
            (MvPolynomial.C (MvPolynomial.C a)))) = _
      rw [MvPolynomial.sumAlgEquiv_symm_C_C, MvPolynomial.rename_C,
        MvPolynomial.sumAlgEquiv_C_inl]
    · intro j
      change e (MvPolynomial.C (MvPolynomial.X j)) = f (MvPolynomial.X j)
      rw [show f (MvPolynomial.X j) = MvPolynomial.X j from MvPolynomial.map_X _ _]
      change MvPolynomial.sumAlgEquiv A (Fin k) (Fin n)
        (MvPolynomial.rename Sum.swap
          ((MvPolynomial.sumAlgEquiv A (Fin n) (Fin k)).symm
            (MvPolynomial.C (MvPolynomial.X j)))) = _
      rw [MvPolynomial.sumAlgEquiv_symm_C_X, MvPolynomial.rename_X]
      exact MvPolynomial.sumAlgEquiv_X_inl _ _ _ j
  let M := ModuleCat.of Q (MvPolynomial (Fin n) Q)
  let M' := ringModule (MvPolynomial.C : Q →+* MvPolynomial (Fin n) Q)
  have hM : M = M' := congrArg (fun m ↦ @ModuleCat.of Q _ (MvPolynomial (Fin n) Q) _ m)
    (Module.ext' M.isModule M'.isModule fun p x ↦ MvPolynomial.smul_eq_C_mul x p)
  have h₀ : torBound M' 0 := hM ▸ torBound_flat M
  have hf : torBound (ringModule f) 0 :=
    torBound_iso (ringModuleIso e.toRingEquiv fun p ↦ DFunLike.congr_fun he p) h₀
  have hb := specializeBound k f b 0 hf
  have ht : (MvPolynomial.eval b).comp f = MvPolynomial.eval₂Hom MvPolynomial.C b := by
    apply MvPolynomial.ringHom_ext <;> intro j <;> simp [f]
  simpa only [ht, Nat.zero_add] using hb

private def relationBaseChange {A R : Type u} [CommRing A] [CommRing R] {k n : ℕ}
    (a : A →+* R) (b : Fin k → MvPolynomial (Fin n) A) :
    letI := (MvPolynomial.eval₂Hom a (fun _ : Fin k ↦ (0 : R))).toAlgebra
    letI := (MvPolynomial.eval₂Hom MvPolynomial.C b).toAlgebra
    (R ⊗[MvPolynomial (Fin k) A] MvPolynomial (Fin n) A) ≃ₐ[R]
      (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range fun j ↦ MvPolynomial.map a (b j))) := by
  let Q := MvPolynomial (Fin k) A
  let B := MvPolynomial (Fin n) A
  let I : Ideal (MvPolynomial (Fin n) R) := Ideal.span (Set.range fun j ↦ MvPolynomial.map a (b j))
  let C := MvPolynomial (Fin n) R ⧸ I
  let r : Q →+* R := MvPolynomial.eval₂Hom a (fun _ ↦ 0)
  let t : Q →+* B := MvPolynomial.eval₂Hom MvPolynomial.C b
  letI : Algebra Q R := r.toAlgebra
  letI : Algebra Q B := t.toAlgebra
  let T := R ⊗[Q] B
  let π := Ideal.Quotient.mkₐ R I
  let g : B →+* C := π.toRingHom.comp (MvPolynomial.map a)
  have hπ (j : Fin k) : π (MvPolynomial.map a (b j)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩)
  have hagree : g.comp t = (algebraMap R C).comp r := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change g (t (MvPolynomial.C x)) = algebraMap R C (r (MvPolynomial.C x))
      rw [show t (MvPolynomial.C x) = MvPolynomial.C x from MvPolynomial.eval₂Hom_C _ _ _,
        show r (MvPolynomial.C x) = a x from MvPolynomial.eval₂Hom_C _ _ _]
      change π (MvPolynomial.map a (MvPolynomial.C x)) = _
      rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, π.commutes]
    · intro j
      simpa [g, t, r] using hπ j
  have hgcomm (q : Q) : g (algebraMap Q B q) = algebraMap Q C q := by
    rw [IsScalarTower.algebraMap_apply Q R C]
    exact DFunLike.congr_fun hagree q
  let gAlg : B →ₐ[Q] C := { g with commutes' := hgcomm }
  let forward : T →ₐ[R] C := AlgHom.liftEquiv Q R B C gAlg
  let right : B →ₐ[Q] T := Algebra.TensorProduct.includeRight
  let pInv : MvPolynomial (Fin n) R →ₐ[R] T :=
    MvPolynomial.aeval fun j ↦ right (MvPolynomial.X j)
  have balance (q : Q) : right (t q) = algebraMap R T (r q) := by
    change right (algebraMap Q B q) = _
    rw [right.commutes]
    exact IsScalarTower.algebraMap_apply Q R T q
  have heq : pInv.toRingHom.comp (MvPolynomial.map a) = right.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change pInv (MvPolynomial.map a (MvPolynomial.C x)) = right (MvPolynomial.C x)
      rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, pInv.commutes]
      have hc := (balance (MvPolynomial.C x)).symm
      rwa [show t (MvPolynomial.C x) = MvPolynomial.C x from MvPolynomial.eval₂Hom_C _ _ _,
        show r (MvPolynomial.C x) = a x from MvPolynomial.eval₂Hom_C _ _ _] at hc
    · intro j
      change pInv (MvPolynomial.map a (MvPolynomial.X j)) = right (MvPolynomial.X j)
      simp [pInv]
  have hkill : ∀ p ∈ I, pInv p = 0 := by
    have hk : I ≤ RingHom.ker pInv.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change pInv (MvPolynomial.map a (b j)) = 0
      calc
        pInv (MvPolynomial.map a (b j)) = right (b j) := DFunLike.congr_fun heq (b j)
        _ = 0 := by
          have hj := balance (MvPolynomial.X j)
          rwa [show t (MvPolynomial.X j) = b j from MvPolynomial.eval₂Hom_X' _ _ _,
            show r (MvPolynomial.X j) = 0 from MvPolynomial.eval₂Hom_X' _ _ _, map_zero] at hj
    exact fun p hp ↦ hk hp
  let inverse := Ideal.Quotient.liftₐ I pInv hkill
  have hinv : inverse.comp π = pInv := Ideal.Quotient.liftₐ_comp I pInv hkill
  have hfwd (p : B) : forward (right p) = π (MvPolynomial.map a p) := by
    change (AlgHom.liftEquiv Q R B C gAlg) ((1 : R) ⊗ₜ[Q] p) = _
    rw [AlgHom.liftEquiv_tmul, one_smul]
    rfl
  have hforward : forward.comp pInv = π := by
    apply MvPolynomial.algHom_ext
    intro j
    change forward (pInv (MvPolynomial.X j)) = π (MvPolynomial.X j)
    simp [pInv, hfwd]
  refine AlgEquiv.ofAlgHom forward inverse ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    rw [AlgHom.comp_assoc, hinv, hforward, AlgHom.id_comp]
  · apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · apply AlgHom.ext
      intro p
      change inverse (forward (right p)) = right p
      rw [hfwd]
      calc
        inverse (π (MvPolynomial.map a p)) = pInv (MvPolynomial.map a p) :=
          AlgHom.congr_fun hinv _
        _ = right p := DFunLike.congr_fun heq p

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_352921.main := by
  intro R S _ _ _ hFP _
  classical
  obtain ⟨n, I, e, hI⟩ := Algebra.FinitePresentation.iff.mp hFP
  obtain ⟨s, hs⟩ := hI
  -- Use one variable over ℤ for each coefficient in the chosen relations.
  let ι := (i : ↥s) × ↥((i : MvPolynomial (Fin n) R).support)
  let A := MvPolynomial ι ℤ
  let a : A →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (fun j : ι ↦ MvPolynomial.coeff j.2.1 j.1.1)
  let B := MvPolynomial (Fin n) A
  let liftRel (i : ↥s) : B :=
    ∑ d ∈ (i : MvPolynomial (Fin n) R).support.attach,
      MvPolynomial.monomial d.1 (MvPolynomial.X (⟨i, d⟩ : ι))
  have hlift (i : ↥s) : MvPolynomial.map a (liftRel i) = (i : MvPolynomial (Fin n) R) := by
    simp only [liftRel, map_sum, MvPolynomial.map_monomial]
    let summand (d : Fin n →₀ ℕ) : MvPolynomial (Fin n) R :=
      MvPolynomial.monomial d (MvPolynomial.coeff d i.1)
    calc
      _ = ∑ d ∈ i.1.support.attach, summand d.1 := by
        apply Finset.sum_congr rfl
        intro d _
        exact congrArg (MvPolynomial.monomial d.1) (MvPolynomial.eval₂Hom_X'
          (Int.castRingHom R) (fun j : ι ↦ MvPolynomial.coeff j.2.1 j.1.1) ⟨i, d⟩)
      _ = _ := (Finset.sum_attach i.1.support summand).trans (MvPolynomial.as_sum i.1).symm
  let k := Fintype.card ↥s
  let v : Fin k ≃ ↥s := (Fintype.equivFin ↥s).symm
  let b : Fin k → B := liftRel ∘ v
  -- Each variable in Q maps to a lifted relation in B and to zero in R.
  let Q := MvPolynomial (Fin k) A
  let r : Q →+* R := MvPolynomial.eval₂Hom a (fun _ ↦ 0)
  let t : Q →+* B := MvPolynomial.eval₂Hom MvPolynomial.C b
  let : Algebra Q R := r.toAlgebra
  let : Algebra Q B := t.toAlgebra
  let : IsScalarTower A Q B := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change MvPolynomial.C x = t (MvPolynomial.C x)
    exact (MvPolynomial.eval₂Hom_C MvPolynomial.C b x).symm
  have hA : IsNoetherianRing A := by dsimp [A]; infer_instance
  have hQ : IsNoetherianRing Q := by dsimp [Q]; infer_instance
  have hB : Algebra.FinitePresentation Q B := Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType A Q B)
  have hspan : Ideal.span (Set.range fun j ↦ MvPolynomial.map a (b j)) = I := by
    rw [← hs]
    congr 1
    ext p
    constructor
    · rintro ⟨j, rfl⟩
      change MvPolynomial.map a (b j) ∈ (s : Set _)
      rw [show MvPolynomial.map a (b j) = (v j).1 from hlift (v j)]
      exact (v j).2
    · intro hp
      obtain ⟨j, hj⟩ := v.surjective ⟨p, hp⟩
      exact ⟨j, (hlift (v j)).trans (congrArg Subtype.val hj)⟩
  let e₀ := relationBaseChange a b
  rw [hspan] at e₀
  exact ⟨Q, B, inferInstance, inferInstance, inferInstance, inferInstance,
    hQ, hB, ⟨k, polynomialEvalBound b⟩, ⟨e₀.trans e⟩⟩
