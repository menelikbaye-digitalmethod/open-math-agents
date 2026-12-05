import OMAStatements.S_mo_143048

open OMA.S_mo_143048 Function
open scoped Polynomial PowerSeries

noncomputable section

private abbrev k := ZMod 2
private abbrev A := Polynomial k
private abbrev B := Polynomial A
private abbrev S := PowerSeries k

private abbrev J (n : ℕ) : Ideal S := Ideal.span {PowerSeries.X ^ n}

private lemma residue_iff (n : ℕ) (a b : S) :
    Ideal.Quotient.mk (J n) a = Ideal.Quotient.mk (J n) b ↔
      ∀ j < n, PowerSeries.coeff j a = PowerSeries.coeff j b := by
  simp only [Ideal.Quotient.eq, J, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff,
    map_sub, sub_eq_zero]

private lemma poly_cast (p : A) : algebraMap A S p = (p : S) := by
  rw [PowerSeries.algebraMap_apply']
  exact congrFun PowerSeries.map_id _

-- Algebraic series are countable. Altering coefficient n of series n escapes the list.
private lemma exists_independent : ∃ f : S, Transcendental A f := by
  classical
  let : Module.IsTorsionFree A S := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun a b h => Polynomial.coe_injective k (by simpa only [poly_cast] using h))
  let : Countable A := Cardinal.mk_le_aleph0_iff.mp
    (Polynomial.cardinalMk_le_max.trans (max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl))
  have hc := Algebraic.countable A S
  have hne : {x : S | IsAlgebraic A x}.Nonempty := ⟨0, isAlgebraic_zero⟩
  obtain ⟨g,hg⟩ := hc.exists_eq_range hne
  refine ⟨PowerSeries.mk (fun n => PowerSeries.coeff n (g n) + 1), ?_⟩
  intro hf
  have hm : PowerSeries.mk (fun n => PowerSeries.coeff n (g n) + 1) ∈ Set.range g := hg ▸ hf
  obtain ⟨n, hn⟩ := hm
  have h := congrArg (PowerSeries.coeff (R := k) n) hn
  simp [PowerSeries.coeff_mk] at h

private abbrev residue {R : Type} [CommRing R] (f : R →+* S) (n : ℕ) :=
  (Ideal.Quotient.mk (J n)).comp f

private abbrev ideals {R : Type} [CommRing R] (f : R →+* S) (n : ℕ) :=
  RingHom.ker (residue f n)

private lemma ideals_mem {R : Type} [CommRing R] (f : R →+* S) (n : ℕ) (a : R) :
    a ∈ ideals f n ↔ ∀ j < n, PowerSeries.coeff j (f a) = 0 := by
  change Ideal.Quotient.mk _ (f a) = 0 ↔ _
  rw [← map_zero (Ideal.Quotient.mk (J n)), residue_iff]
  simp

private lemma ideals_anti {R : Type} [CommRing R] (f : R →+* S) : Antitone (ideals f) := by
  intro n m h a ha
  exact (ideals_mem f n a).mpr fun j hj => (ideals_mem f m a).mp ha j (hj.trans_le h)

private lemma ideals_sep {R : Type} [CommRing R] (f : R →+* S) (hf : Injective f) :
    (⨅ n, ideals f n) = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  change a = 0
  apply hf
  rw [map_zero]
  apply PowerSeries.ext
  intro j
  simpa using (ideals_mem f (j+1) a).mp ((iInf_le (ideals f) (j+1)) ha) j (by omega)

private lemma completion_equiv {R : Type} [CommRing R] (f : R →+* S)
    (dense : ∀ p : A, ∃ a, f a = (p : S)) : Nonempty (S ≃+* chainLimit (ideals f)) := by
  classical
  have hs (n : ℕ) : Surjective (residue f n) := by
    intro q
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a,ha⟩ := dense (s.trunc n)
    refine ⟨a, (residue_iff n _ _).mpr ?_⟩
    rw [ha]
    exact fun j hj => PowerSeries.coeff_coe_trunc_of_lt hj
  -- At each level, truncating a series supplies a representative in R.
  let e n := RingHom.quotientKerEquivOfSurjective (hs n)
  let g := RingHom.pi fun n => (e n).symm.toRingHom.comp (Ideal.Quotient.mk (J n))
  have hg (s : S) (n : ℕ) : e n (g s n) = Ideal.Quotient.mk (J n) s :=
    (e n).apply_symm_apply _
  have he (a : R) (n : ℕ) : e n (Ideal.Quotient.mk (ideals f n) a) =
      Ideal.Quotient.mk (J n) (f a) := RingHom.quotientKerEquivOfSurjective_apply_mk _ _
  have range_limit (s : S) : g s ∈ chainLimit (ideals f) := by
    intro n
    obtain ⟨a,ha⟩ := dense (s.trunc n)
    refine ⟨a,fun i hi => (e i).injective ?_⟩
    rw [he,hg,ha,residue_iff]
    exact fun j hj => PowerSeries.coeff_coe_trunc_of_lt (hj.trans_le hi)
  let G := g.codRestrict (chainLimit (ideals f)) range_limit
  refine ⟨RingEquiv.ofBijective G ⟨?_,?_⟩⟩
  · intro s t h
    apply PowerSeries.ext
    intro j
    have heq : g s (j+1) = g t (j+1) := congrArg (fun z : chainLimit (ideals f) => z.1 (j+1)) h
    have hq := congrArg (e (j+1)) heq
    rw [hg,hg] at hq
    exact (residue_iff _ _ _).mp hq j (by omega)
  · intro z
    choose a ha using z.2
    -- The coefficient at j is already determined by the residue at level j+1.
    let s : S := PowerSeries.mk (fun j => PowerSeries.coeff j (f (a (j+1))))
    refine ⟨s, Subtype.ext (funext fun n => ?_)⟩
    change g s n = z.1 n
    rw [← ha n n le_rfl]
    apply (e n).injective
    rw [hg,he,residue_iff]
    intro j hj
    change PowerSeries.coeff j (PowerSeries.mk _) = _
    rw [PowerSeries.coeff_mk]
    have hz := (ha (j+1) (j+1) le_rfl).trans (ha n (j+1) (by omega)).symm
    have hq := congrArg (e (j+1)) hz
    rw [he,he] at hq
    exact (residue_iff _ _ _).mp hq j (by omega)

private lemma forced_dimension (hall : type_of% @OMA.S_mo_143048.main) (R : Type)
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (f : R →+* S) (hf : Injective f)
    (dense : ∀ b : A, ∃ r, f r = (b : S)) : ringKrullDim R = 1 := by
  obtain ⟨e⟩ := completion_equiv (R := R) f dense
  exact (hall R (ideals f) (ideals_anti f) (ideals_sep f hf)).symm.trans
    ((ringKrullDim_eq_of_ringEquiv e).symm.trans (IsDiscreteValuationRing.ringKrullDim_eq_one S))

-- Localize the polynomial ring k[x,y] at the point (0,c). Sending y to a
-- transcendental series gives an embedding into k[[x]] with dense image.
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143048.main) := by
  classical
  intro hall
  obtain ⟨t,ht⟩ := exists_independent
  let ev : B →+* S := (Polynomial.aeval t).toRingHom
  let c : k := PowerSeries.constantCoeff t
  let d : B →+* A := Polynomial.evalRingHom (Polynomial.C c)
  let atZero : A →+* k := Polynomial.evalRingHom 0
  let q := RingHom.ker (atZero.comp d)
  let p := RingHom.ker d
  let : q.IsPrime := RingHom.ker_isPrime _
  let : p.IsPrime := RingHom.ker_isPrime _
  have hres : PowerSeries.constantCoeff.comp ev = atZero.comp d := by
    apply Polynomial.ringHom_ext
    · intro b
      change PowerSeries.constantCoeff (Polynomial.aeval t (Polynomial.C b)) =
        Polynomial.eval 0 (Polynomial.eval (Polynomial.C c) (Polynomial.C b))
      rw [Polynomial.aeval_C, poly_cast, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.eval_C]
    · change PowerSeries.constantCoeff (Polynomial.aeval t Polynomial.X) =
        Polynomial.eval 0 (Polynomial.eval (Polynomial.C c) Polynomial.X)
      simp [c]
  -- The primes (0), (y-c) and q are strictly increasing before localization.
  have hbp : (⊥ : Ideal B) < p := by
    apply lt_of_le_of_ne bot_le
    intro h
    have hx : Polynomial.X - Polynomial.C (Polynomial.C c) ∈ p := by
      change Polynomial.eval (Polynomial.C c) _ = 0
      simp
    rw [← h] at hx
    exact Polynomial.X_sub_C_ne_zero _ hx
  have hpq : p < q := by
    refine lt_of_le_of_ne (fun a ha => ?_) ?_
    · change atZero (d a) = 0
      change d a = 0 at ha
      rw [ha,map_zero]
    · intro h
      have hx : Polynomial.C (Polynomial.X : A) ∈ q := by
        change Polynomial.eval 0 (Polynomial.eval (Polynomial.C c) (Polynomial.C Polynomial.X)) = 0
        simp
      rw [← h] at hx
      change Polynomial.eval (Polynomial.C c) (Polynomial.C Polynomial.X) = 0 at hx
      exact (Polynomial.X_ne_zero (R := k)) (by simpa only [Polynomial.eval_C] using hx)
  have hp1 : 1 ≤ p.height := by simpa using Ideal.height_add_one_le_of_lt_of_isPrime hbp
  have hq2 : 2 ≤ q.height := calc
    2 = (1 : ℕ∞) + 1 := by norm_num
    _ ≤ p.height + 1 := add_le_add hp1 le_rfl
    _ ≤ q.height := Ideal.height_add_one_le_of_lt_of_isPrime hpq
  let R := Localization.AtPrime q
  have hu (b : q.primeCompl) : IsUnit (ev b.1) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    change (PowerSeries.constantCoeff.comp ev) b.1 ≠ 0
    rw [hres]
    exact b.2
  let f : R →+* S := IsLocalization.lift hu
  have hf : Injective f := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    intro a b
    rw [(IsLocalization.injective R q.primeCompl_le_nonZeroDivisors).eq_iff]
    exact (transcendental_iff_injective.mp ht).eq_iff.symm
  have dense (b : A) : ∃ r, f r = (b : S) := by
    refine ⟨algebraMap B R (Polynomial.C b), ?_⟩
    change IsLocalization.lift hu _ = _
    rw [IsLocalization.lift_eq]
    exact (Polynomial.aeval_C t b).trans (poly_cast b)
  let : IsNoetherianRing R := IsLocalization.isNoetherianRing q.primeCompl R (inferInstance : IsNoetherianRing B)
  let : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R q
  have hd := forced_dimension hall R f hf dense
  have hloc := IsLocalization.AtPrime.ringKrullDim_eq_height q R
  have heq : q.height = (1 : ℕ∞) := WithBot.coe_injective (hloc.symm.trans hd)
  rw [heq] at hq2
  norm_num at hq2
