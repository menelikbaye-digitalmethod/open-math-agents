import OMAStatements.S_mo_178185

/-!
Disproof of mo-178185 as displayed (arbitrary scheme `S`).

Counterexample. `A = ℕ → ℤ`, `EC` = eventually constant integer sequences. `Spec A` and
`Spec EC` both contain the open subscheme `W = ∐ₙ Spec ℤ` (the evaluation points); `S` is
the pushout of `Spec A` and `Spec EC` along `W` (not quasi-separated), `U` is the image of
`Spec A` (compact, dense), `X = Spec A[t]/(t² - d)` with `d n = n`. A finite `Y ⟶ S` with
`Y_U ≅ X` restricts to a finite `EC`-algebra `C` over `Spec EC` with `ℤ√n`-valued points over
the `n`-th point of `W` not factoring through `ℤ`; integrality over `EC` gives one monic
integer polynomial having an irrational root in `ℤ√n` for infinitely many primes `n`,
which is impossible.
-/

namespace OMA.P_mo_178185

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

/-- eventually constant integer sequences -/
def EC : Subring (ℕ → ℤ) where
  carrier := {a | ∃ N, ∀ n, N ≤ n → a n = a N}
  mul_mem' := by
    rintro a b ⟨N, hN⟩ ⟨K, hK⟩
    refine ⟨max N K, fun n hn => ?_⟩
    simp only [Pi.mul_apply]
    rw [hN n (le_trans (le_max_left _ _) hn), hK n (le_trans (le_max_right _ _) hn),
      hN _ (le_max_left _ _), hK _ (le_max_right _ _)]
  one_mem' := ⟨0, fun n _ => rfl⟩
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨K, hK⟩
    refine ⟨max N K, fun n hn => ?_⟩
    simp only [Pi.add_apply]
    rw [hN n (le_trans (le_max_left _ _) hn), hK n (le_trans (le_max_right _ _) hn),
      hN _ (le_max_left _ _), hK _ (le_max_right _ _)]
  zero_mem' := ⟨0, fun n _ => rfl⟩
  neg_mem' := by
    rintro a ⟨N, hN⟩
    exact ⟨N, fun n hn => by simp only [Pi.neg_apply]; rw [hN n hn]⟩

/-- evaluation at `n` on eventually constant sequences -/
def ev' (n : ℕ) : EC →+* ℤ := (Pi.evalRingHom (fun _ : ℕ => ℤ) n).comp EC.subtype

theorem nt (n m : ℕ) (hn : n.Prime) (hm : m.Prime) (hnm : n ≠ m) (a b a' b' : ℤ)
    (hb : b ≠ 0) (h : (a : ℝ) + b * Real.sqrt n = a' + b' * Real.sqrt m) : False := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (b' : ℝ) * Real.sqrt m = ((a - a' : ℤ) : ℝ) + b * Real.sqrt n := by
    push_cast; linarith
  have h2 : (b' : ℝ) ^ 2 * m = ((a - a' : ℤ) : ℝ) ^ 2 + (b : ℝ) ^ 2 * n
      + 2 * ((a - a' : ℤ) : ℝ) * b * Real.sqrt n := by
    have e1 : ((b' : ℝ) * Real.sqrt m) ^ 2 = (b' : ℝ) ^ 2 * m := by
      rw [mul_pow, Real.sq_sqrt hm0]
    rw [← e1, h1]
    have := Real.sq_sqrt hn0
    nlinarith [this]
  have hirr : Irrational (Real.sqrt n) := hn.irrational_sqrt
  have hu : a - a' = 0 := by
    by_contra hu
    apply hirr
    have hne : (2 * ((a - a' : ℤ) : ℝ) * b) ≠ 0 := by
      have : ((a - a' : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hu
      have : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      positivity
    refine ⟨((b' : ℚ) ^ 2 * m - ((a - a' : ℤ) : ℚ) ^ 2 - (b : ℚ) ^ 2 * n) /
      (2 * ((a - a' : ℤ) : ℚ) * b), ?_⟩
    push_cast
    rw [div_eq_iff (by simpa using hne)]
    push_cast at h2
    linarith
  rw [hu] at h2
  have h3 : b' ^ 2 * (m : ℤ) = b ^ 2 * (n : ℤ) := by
    have : ((b' ^ 2 * (m : ℤ) : ℤ) : ℝ) = ((b ^ 2 * (n : ℤ) : ℤ) : ℝ) := by
      push_cast; simpa using h2
    exact_mod_cast this
  have h4 : b'.natAbs ^ 2 * m = b.natAbs ^ 2 * n := by
    have := congrArg Int.natAbs h3
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hb0 : b.natAbs ≠ 0 := by simpa using hb
  have hb'0 : b'.natAbs ≠ 0 := by
    intro h0
    rw [h0] at h4
    have : b.natAbs ^ 2 * n = 0 := by simpa using h4.symm
    rcases Nat.mul_eq_zero.mp this with h5 | h5
    · exact hb0 (by simpa using h5)
    · exact hn.ne_zero h5
  have := Fact.mk hn
  have := Fact.mk hm
  have h5 := congrArg (padicValNat n) h4
  rw [padicValNat.mul (pow_ne_zero 2 hb'0) hm.ne_zero, padicValNat.mul (pow_ne_zero 2 hb0) hn.ne_zero,
    padicValNat.pow, padicValNat.pow, padicValNat_self,
    padicValNat_primes hnm] at h5
  omega

theorem alg (C : Type) [CommRing C] (ψ : EC →+* C) (hψ : ψ.Finite)
    (H : ∀ n : ℕ, ∃ χ : C →+* ℤ√(n : ℤ),
      χ.comp ψ = (algebraMap ℤ (ℤ√(n : ℤ))).comp (ev' n) ∧ ∃ c, (χ c).im ≠ 0) : False := by
  choose χ hχ hc using H
  let := ψ.toAlgebra
  have : Module.Finite EC C := hψ
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule EC C).FG)
  -- some generator has nonzero imaginary part
  have hgen : ∀ n, ∃ c ∈ s, (χ n c).im ≠ 0 := by
    intro n
    by_contra hcon
    push Not at hcon
    have key : ∀ c, c ∈ Submodule.span EC (s : Set C) → (χ n c).im = 0 := by
      intro c hmem
      induction hmem using Submodule.span_induction with
      | mem x hx => exact hcon x hx
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx =>
        have h1 : χ n (a • x) = (algebraMap ℤ (ℤ√(n : ℤ)) (ev' n a)) * χ n x := by
          rw [Algebra.smul_def, map_mul]
          congr 1
          exact congrFun (congrArg DFunLike.coe (hχ n)) a
        rw [h1]
        simp [hx]
    obtain ⟨c, hc⟩ := hc n
    exact hc (key c (by rw [hs]; trivial))
  -- pigeonhole on the generator
  have hinf : ∃ c ∈ s, {n : ℕ | n.Prime ∧ (χ n c).im ≠ 0}.Infinite := by
    by_contra hcon
    push Not at hcon
    have hfin : (⋃ c ∈ s, {n : ℕ | n.Prime ∧ (χ n c).im ≠ 0}).Finite :=
      Set.Finite.biUnion s.finite_toSet (fun c hc => hcon c hc)
    apply Nat.infinite_setOfPred_prime
    refine hfin.subset fun n hn => ?_
    obtain ⟨c, hcs, hcn⟩ := hgen n
    exact Set.mem_biUnion hcs ⟨hn, hcn⟩
  obtain ⟨c, -, hcinf⟩ := hinf
  -- integrality
  obtain ⟨F, hFm, hF⟩ : IsIntegral EC c := Algebra.IsIntegral.isIntegral c
  have hN : ∀ i, ∃ N, ∀ n, N ≤ n → (F.coeff i : ℕ → ℤ) n = (F.coeff i : ℕ → ℤ) N :=
    fun i => (F.coeff i).2
  choose N hN using hN
  set M := F.support.sup N with hM
  have hconst : ∀ n, M ≤ n → F.map (ev' n) = F.map (ev' M) := by
    intro n hn
    ext i
    simp only [coeff_map]
    by_cases hi : i ∈ F.support
    · have hNi : N i ≤ M := Finset.le_sup hi
      show (F.coeff i : ℕ → ℤ) n = (F.coeff i : ℕ → ℤ) M
      rw [hN i n (le_trans hNi hn), hN i M hNi]
    · rw [notMem_support_iff.mp hi]; simp
  set f := F.map (ev' M) with hf
  have hfm : f.Monic := hFm.map _
  have hroot : ∀ (n : ℕ) (h0 : (0 : ℤ) ≤ (n : ℤ)), M ≤ n →
      (f.map (Int.castRingHom ℝ)).IsRoot (Zsqrtd.toReal h0 (χ n c)) := by
    intro n h0 hn
    have h1 : eval₂ ((algebraMap ℤ (ℤ√(n : ℤ))).comp (ev' n)) (χ n c) F = 0 := by
      rw [← hχ n, ← hom_eval₂]
      have : eval₂ ψ c F = 0 := hF
      rw [this, map_zero]
    rw [← eval₂_map, hconst n hn] at h1
    have h2 := congrArg (Zsqrtd.toReal h0) h1
    rw [hom_eval₂, map_zero] at h2
    rw [IsRoot, Polynomial.eval_map]
    have h3 : (Zsqrtd.toReal h0).comp (algebraMap ℤ (ℤ√(n : ℤ))) = Int.castRingHom ℝ :=
      RingHom.ext_int _ _
    rwa [h3] at h2
  have hT : ({n : ℕ | n.Prime ∧ (χ n c).im ≠ 0} \ {n | n < M}).Infinite :=
    hcinf.sdiff (Set.finite_lt_nat M)
  have hne : f.map (Int.castRingHom ℝ) ≠ 0 := (hfm.map _).ne_zero
  obtain ⟨n, hnT, m, hmT, hnm, hEq⟩ := hT.exists_ne_map_eq_of_mapsTo
    (f := fun n : ℕ => Zsqrtd.toReal (Int.natCast_nonneg n) (χ n c))
    (t := ((f.map (Int.castRingHom ℝ)).roots.toFinset : Set ℝ))
    (fun n hn => by
      have hMn : M ≤ n := not_lt.mp hn.2
      simpa [mem_roots hne] using hroot n (Int.natCast_nonneg n) hMn)
    (Finset.finite_toSet _)
  simp only [Zsqrtd.toReal, Zsqrtd.lift_apply_apply] at hEq
  exact nt n m hnT.1.1 hmT.1.1 hnm _ _ _ _ hnT.1.2 (by simpa using hEq)

abbrev A : Type := ℕ → ℤ

def ev (n : ℕ) : A →+* ℤ := Pi.evalRingHom (fun _ : ℕ => ℤ) n

def dseq : A := fun n => (n : ℤ)

noncomputable def P : A[X] := X ^ 2 - C dseq

abbrev B : Type := AdjoinRoot P

noncomputable def φ : A →+* B := AdjoinRoot.of P

theorem P_monic : P.Monic := monic_X_pow_sub_C _ (by norm_num)

theorem φ_finite : φ.Finite := by
  have h := RingHom.finite_algebraMap.mpr P_monic.finite_adjoinRoot
  rwa [AdjoinRoot.algebraMap_eq] at h

theorem φ_inj : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have h1 : P ∣ C x := AdjoinRoot.mk_eq_zero.mp hx
  refine P_monic.not_dvd_of_degree_lt (C_ne_zero.mpr hx0) ?_ h1
  rw [degree_C hx0, P, degree_X_pow_sub_C (by norm_num)]
  norm_num

noncomputable def β (n : ℕ) : B →+* ℤ√(n : ℤ) :=
  AdjoinRoot.lift ((algebraMap ℤ (ℤ√(n : ℤ))).comp (ev n)) Zsqrtd.sqrtd (by
    simp [P, ev, dseq, pow_two, Zsqrtd.dmuld])

theorem β_φ (n : ℕ) : (β n).comp φ = (algebraMap ℤ (ℤ√(n : ℤ))).comp (ev n) :=
  AdjoinRoot.lift_comp_of _

theorem β_root (n : ℕ) : β n (AdjoinRoot.root P) = Zsqrtd.sqrtd := AdjoinRoot.lift_root _

noncomputable abbrev SA : Scheme.{0} := Spec (.of A)
noncomputable abbrev SA' : Scheme.{0} := Spec (.of EC)
noncomputable abbrev SZ : Scheme.{0} := Spec (.of ℤ)
noncomputable abbrev W : Scheme.{0} := ∐ fun _ : ℕ => SZ

noncomputable def pt (n : ℕ) : SZ ⟶ SA := Spec.map (CommRingCat.ofHom (ev n))
noncomputable def pt' (n : ℕ) : SZ ⟶ SA' := Spec.map (CommRingCat.ofHom (ev' n))
noncomputable def a : W ⟶ SA := Sigma.desc pt
noncomputable def a' : W ⟶ SA' := Sigma.desc pt'

instance oi_a : IsOpenImmersion a :=
  inferInstanceAs (IsOpenImmersion (sigmaSpec (fun _ : ℕ => CommRingCat.of ℤ)))

/-- the indicator sequence of `n` -/
def idem (n : ℕ) : EC :=
  ⟨fun k => if k = n then 1 else 0, n + 1, fun k hk => by
    show (if k = n then (1 : ℤ) else 0) = (if n + 1 = n then 1 else 0)
    rw [if_neg (by omega), if_neg (by omega)]⟩

theorem ev'_idem (n k : ℕ) : ev' k (idem n) = if k = n then 1 else 0 := rfl

instance oi_pt' (n : ℕ) : IsOpenImmersion (pt' n) := by
  let := (ev' n).toAlgebra
  have hloc : IsLocalization.Away (idem n) ℤ := by
    apply IsLocalization.away_of_isIdempotentElem_of_mul
    · apply Subtype.ext
      funext k
      change (if k = n then (1 : ℤ) else 0) * (if k = n then (1 : ℤ) else 0) =
        if k = n then 1 else 0
      split_ifs <;> simp
    · intro x y
      change (x : ℕ → ℤ) n = (y : ℕ → ℤ) n ↔ _
      constructor
      · intro h
        apply Subtype.ext
        funext k
        change (if k = n then (1 : ℤ) else 0) * (x : ℕ → ℤ) k =
          (if k = n then (1 : ℤ) else 0) * (y : ℕ → ℤ) k
        split_ifs with hk
        · subst hk; simpa using h
        · simp
      · intro h
        have h2 := congrArg (fun t : EC => (t : ℕ → ℤ) n) h
        change (if n = n then (1 : ℤ) else 0) * (x : ℕ → ℤ) n =
          (if n = n then (1 : ℤ) else 0) * (y : ℕ → ℤ) n at h2
        simpa using h2
    · intro z
      exact ⟨⟨fun _ => z, 0, fun _ _ => rfl⟩, rfl⟩
  exact IsOpenImmersion.of_isLocalization (idem n)

instance oi_a' : IsOpenImmersion a' := by
  apply isOpenImmersion_sigmaDesc
  intro ix iy h
  refine Set.disjoint_iff_forall_ne.mpr ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
  have h1 : ev' iy (idem iy) ∈ y.asIdeal :=
    (PrimeSpectrum.ext_iff.mp e).le (x := idem iy)
      (show ev' ix (idem iy) ∈ x.asIdeal by rw [ev'_idem, if_neg h]; exact zero_mem _)
  rw [ev'_idem, if_pos rfl] at h1
  exact y.2.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

instance oi_span : ∀ {i k : WalkingSpan} (f : i ⟶ k), IsOpenImmersion ((span a a').map f) := by
  rintro i k (_ | _ | _)
  · change IsOpenImmersion ((span a a').map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]; infer_instance
  · exact oi_a
  · exact oi_a'

noncomputable def SS : Scheme.{0} := pushout a a'
noncomputable def j : SA ⟶ SS := pushout.inl a a'
noncomputable def j' : SA' ⟶ SS := pushout.inr a a'

instance oi_j : IsOpenImmersion j :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span a a') WalkingSpan.left))
instance oi_j' : IsOpenImmersion j' :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span a a') WalkingSpan.right))

theorem pt_j (n : ℕ) : pt n ≫ j = pt' n ≫ j' := by
  have h := congrArg (fun k => Sigma.ι (fun _ : ℕ => SZ) n ≫ k) (pushout.condition (f := a) (g := a'))
  change pt n ≫ pushout.inl a a' = pt' n ≫ pushout.inr a a'
  simpa [a, a'] using h

theorem compactU : IsCompact (j.opensRange : Set SS) := by
  rw [Scheme.Hom.coe_opensRange]
  exact isCompact_range j.continuous

theorem dense_pts : Dense (⋃ n, Set.range (pt' n) : Set SA') := by
  change Dense (⋃ n, Set.range (pt' n) : Set (PrimeSpectrum EC))
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.dense_iff]
  rintro _ ⟨r, rfl⟩ ⟨p, hp⟩
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨n, hn⟩ : ∃ n, (r : ℕ → ℤ) n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hr (Subtype.ext (funext hcon))
  refine ⟨pt' n (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ), ?_, Set.mem_iUnion.mpr ⟨n, _, rfl⟩⟩
  change ¬ (ev' n r ∈ (⊥ : Ideal ℤ))
  rw [Ideal.mem_bot]
  exact hn

theorem denseU : Dense (j.opensRange : Set SS) := by
  rw [Scheme.Hom.coe_opensRange]
  intro x
  obtain ⟨i, xi, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span a a') x
  rcases i with _ | _ | _
  · apply subset_closure
    refine ⟨a xi, ?_⟩
    rw [← colimit.w (span a a') WalkingSpan.Hom.fst]
    rfl
  · exact subset_closure ⟨xi, rfl⟩
  · refine map_mem_closure j'.continuous (dense_pts xi) ?_
    intro y hy
    obtain ⟨n, w, rfl⟩ := Set.mem_iUnion.mp hy
    refine ⟨pt n w, ?_⟩
    rw [← Scheme.Hom.comp_apply, pt_j, Scheme.Hom.comp_apply]
    rfl

noncomputable def fX : Spec (.of B) ⟶ (j.opensRange : Scheme.{0}) :=
  Spec.map (CommRingCat.ofHom φ) ≫ j.isoOpensRange.hom

theorem fX_finite : IsFinite fX := by
  have : IsFinite (Spec.map (CommRingCat.ofHom φ)) := (IsFinite.SpecMap_iff _).mpr φ_finite
  unfold fX
  infer_instance

theorem fX_surj : Surjective fX := by
  have : Surjective (Spec.map (CommRingCat.ofHom φ)) :=
    ⟨RingHom.IsIntegral.comap_surjective φ_finite.to_isIntegral φ_inj⟩
  unfold fX
  infer_instance

theorem point (Y : Scheme.{0}) (g : Y ⟶ SS)
    (e : Over.mk (pullback.snd g j.opensRange.ι) ≅ Over.mk fX)
    (haff : IsAffine (pullback g j')) (n : ℕ) :
    ∃ χ : Γ(pullback g j', ⊤) →+* ℤ√(n : ℤ),
      χ.comp ((Scheme.ΓSpecIso (CommRingCat.of EC)).inv ≫ (pullback.snd g j').appTop).hom =
        (algebraMap ℤ (ℤ√(n : ℤ))).comp (ev' n) ∧ ∃ c, (χ c).im ≠ 0 := by
  let L : CommRingCat := CommRingCat.of (ℤ√(n : ℤ))
  let s : Spec L ⟶ SZ := Spec.map (CommRingCat.ofHom (algebraMap ℤ (ℤ√(n : ℤ))))
  let x : Spec L ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (β n))
  have hx : x ≫ Spec.map (CommRingCat.ofHom φ) = s ≫ pt n := by
    simp only [x, s, pt, ← Spec.map_comp, ← CommRingCat.ofHom_comp, β_φ]
  have hιj : j.isoOpensRange.hom ≫ j.opensRange.ι = j := Scheme.Hom.isoOpensRange_hom_ι j
  have hxf : x ≫ fX = s ≫ pt n ≫ j.isoOpensRange.hom := by
    unfold fX
    rw [← Category.assoc, hx, Category.assoc]
  have hinv : e.inv.left ≫ pullback.snd g j.opensRange.ι = fX := Over.w e.inv
  let y : Spec L ⟶ Y := x ≫ e.inv.left ≫ pullback.fst g j.opensRange.ι
  have hy : y ≫ g = (s ≫ pt' n) ≫ j' := by
    simp only [y, Category.assoc]
    rw [pullback.condition, ← Category.assoc e.inv.left, hinv, ← Category.assoc x, hxf]
    simp only [Category.assoc]
    rw [hιj, pt_j]
  let z : Spec L ⟶ pullback g j' := pullback.lift y (s ≫ pt' n) hy
  have hz1 : z ≫ pullback.fst g j' = y := pullback.lift_fst _ _ _
  have hz2 : z ≫ pullback.snd g j' = s ≫ pt' n := pullback.lift_snd _ _ _
  let χc : Γ(pullback g j', ⊤) ⟶ L := z.appTop ≫ (Scheme.ΓSpecIso L).hom
  refine ⟨χc.hom, ?_, ?_⟩
  · have h1 : ((Scheme.ΓSpecIso (CommRingCat.of EC)).inv ≫ (pullback.snd g j').appTop) ≫ χc
        = CommRingCat.ofHom (ev' n) ≫ CommRingCat.ofHom (algebraMap ℤ (ℤ√(n : ℤ))) := by
      simp only [χc, Category.assoc]
      rw [← Category.assoc (pullback.snd g j').appTop, ← Scheme.Hom.comp_appTop, hz2]
      simp only [s, pt', ← Spec.map_comp]
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact congrArg CommRingCat.Hom.hom h1
  · by_contra hcon
    push Not at hcon
    let χ0 : Γ(pullback g j', ⊤) →+* ℤ :=
      { toFun := fun c => (χc.hom c).re
        map_one' := by simp
        map_mul' := fun u v => by rw [map_mul, Zsqrtd.re_mul, hcon u, hcon v]; simp
        map_zero' := by simp
        map_add' := fun u v => by rw [map_add, Zsqrtd.re_add] }
    have hχ0 : χc = CommRingCat.ofHom χ0 ≫ CommRingCat.ofHom (algebraMap ℤ (ℤ√(n : ℤ))) := by
      ext c
      · simp [χ0]
      · simp [hcon c]
    have hzT : z ≫ (pullback g j').toSpecΓ = Spec.map χc := by
      rw [Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
    let z0 : SZ ⟶ pullback g j' :=
      Spec.map (CommRingCat.ofHom χ0) ≫ inv (pullback g j').toSpecΓ
    have hz : z = s ≫ z0 := by
      simp only [z0, s]
      rw [← Category.assoc, ← Spec.map_comp, ← hχ0, ← hzT, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
    have hz0 : z0 ≫ pullback.snd g j' = pt' n := by
      have h2 : s ≫ (z0 ≫ pullback.snd g j') = s ≫ pt' n := by
        rw [← Category.assoc, ← hz, hz2]
      rw [← Spec.map_preimage (z0 ≫ pullback.snd g j')] at h2 ⊢
      simp only [s, pt', ← Spec.map_comp] at h2 ⊢
      have h3 := Spec.map_injective h2
      congr 1
      ext r
      have h4 := congrArg (fun k => (k.hom r).re) h3
      simpa using h4
    let y0 : SZ ⟶ Y := z0 ≫ pullback.fst g j'
    have hy0 : y0 ≫ g = (pt n ≫ j.isoOpensRange.hom) ≫ j.opensRange.ι := by
      simp only [y0, Category.assoc]
      rw [pullback.condition, ← Category.assoc, hz0, hιj, pt_j]
    let w0 : SZ ⟶ pullback g j.opensRange.ι :=
      pullback.lift y0 (pt n ≫ j.isoOpensRange.hom) hy0
    have hw : x ≫ e.inv.left = s ≫ w0 := by
      apply pullback.hom_ext
      · simp only [Category.assoc, w0, pullback.lift_fst]
        change y = s ≫ y0
        rw [← hz1, hz]
        simp [y0]
      · simp only [Category.assoc, w0, pullback.lift_snd]
        rw [hinv, hxf]
    have hx0 : x = s ≫ w0 ≫ e.hom.left := by
      rw [← Category.assoc, ← hw, Category.assoc, ← Over.comp_left, e.inv_hom_id]
      simp
    rw [← Spec.map_preimage (w0 ≫ e.hom.left)] at hx0
    simp only [x, s, ← Spec.map_comp] at hx0
    have h5 := Spec.map_injective hx0
    have h6 := congrArg (fun k => (k.hom (AdjoinRoot.root P)).im) h5
    simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.comp_apply] at h6
    rw [β_root] at h6
    simp at h6
    rw [Zsqrtd.im_intCast] at h6
    exact one_ne_zero h6

theorem contra (Y : Scheme.{0}) (g : Y ⟶ SS) (hg : IsFinite g)
    (e : Over.mk (pullback.snd g j.opensRange.ι) ≅ Over.mk fX) : False := by
  have hfin : IsFinite (pullback.snd g j') := inferInstance
  have haff : IsAffine (pullback g j') := isAffine_of_isAffineHom (pullback.snd g j')
  have hfin2 := Scheme.Hom.finite_appTop (pullback.snd g j')
  have h1 : ((Scheme.ΓSpecIso (CommRingCat.of EC)).inv).hom.Finite :=
    RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of EC)).inv).2
  have hψ :
      (((Scheme.ΓSpecIso (CommRingCat.of EC)).inv ≫ (pullback.snd g j').appTop).hom).Finite :=
    hfin2.comp h1
  exact alg _ _ hψ (fun n => point Y g e haff n)

end OMA.P_mo_178185

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178185.main) := by
  intro h
  obtain ⟨Y, g, hg, ⟨e⟩⟩ := h OMA.P_mo_178185.SS OMA.P_mo_178185.j.opensRange
    OMA.P_mo_178185.compactU OMA.P_mo_178185.denseU _ OMA.P_mo_178185.fX
    OMA.P_mo_178185.fX_finite OMA.P_mo_178185.fX_surj
  exact OMA.P_mo_178185.contra Y g hg e
