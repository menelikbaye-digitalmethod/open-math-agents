import OMAStatements.S_mo_497448
import Mathlib

open Polynomial

namespace OMA.PolynomialImageJets

private theorem mk_eval₂ {R : Type*} [CommRing R] (f p z : R[X]) :
    AdjoinRoot.mk f (p.eval₂ C z) =
      p.eval₂ (AdjoinRoot.of f) (AdjoinRoot.mk f z) := by
  rw [hom_eval₂]
  rfl

/-- Newton lifting with the ambient polynomial itself as the uniformizer. -/
theorem approximateRoot {R : Type*} [CommRing R] (f : R[X])
    (hf : IsUnit (AdjoinRoot.mk f f.derivative)) (k : ℕ) :
    ∃ z : R[X], f ^ (k + 1) ∣ f.eval₂ C z ∧
      AdjoinRoot.mk f z = AdjoinRoot.root f := by
  obtain ⟨unit, hunit⟩ := hf
  obtain ⟨v, hv⟩ := AdjoinRoot.mk_surjective (↑unit⁻¹ : AdjoinRoot f)
  have huv : AdjoinRoot.mk f v * AdjoinRoot.mk f f.derivative = 1 := by
    rw [hv, ← hunit]
    exact Units.inv_mul unit
  induction k with
  | zero =>
    exact ⟨X, by simp [eval₂_C_X], AdjoinRoot.mk_X⟩
  | succ k ih =>
    obtain ⟨z, ⟨a, ha⟩, hz⟩ := ih
    let δ : R[X] := -(f ^ (k + 1) * v * a)
    have hδ : AdjoinRoot.mk f δ = 0 := by simp [δ]
    have hdz : AdjoinRoot.mk f (f.derivative.eval₂ C z) =
        AdjoinRoot.mk f f.derivative := by
      rw [mk_eval₂, hz, ← AdjoinRoot.algebraMap_eq, ← aeval_def]
      exact AdjoinRoot.aeval_eq f.derivative
    have hb : f ∣ 1 - v * f.derivative.eval₂ C z := by
      apply AdjoinRoot.mk_eq_zero.mp
      simp [hdz, huv]
    obtain ⟨b, hb⟩ := hb
    obtain ⟨c, hc⟩ := (f.map C).exists_mul_sq_add_linear_part_eq_eval_add z δ
    rw [derivative_map, ← eval₂_eq_eval_map, ← eval₂_eq_eval_map,
      ← eval₂_eq_eval_map] at hc
    refine ⟨z + δ, ?_, by rw [map_add, hz, hδ, add_zero]⟩
    refine ⟨c * (v * a)^2 * f^k + a * b, ?_⟩
    rw [← hc, ha]
    dsimp [δ]
    have hpow : f ^ (k + 1) = f ^ k * f := pow_succ f k
    have hpow' : f ^ (k + 1 + 1) = f ^ k * f * f := by
      rw [pow_succ, hpow]
    rw [hpow', hpow]
    linear_combination f ^ k * f * a * hb

/-- A hypersurface whose derivative is invertible has a section into every thickening. -/
theorem exists_thickening_section {R : Type*} [CommRing R] (f : R[X])
    (hf : IsUnit (AdjoinRoot.mk f f.derivative)) (k : ℕ) :
    ∃ s : AdjoinRoot f →ₐ[R] AdjoinRoot (f ^ (k + 1)),
      (AdjoinRoot.algHomOfDvd R (f ^ (k + 1)) f
        (by exact dvd_pow_self f (by omega))).comp s = AlgHom.id R _ := by
  obtain ⟨z, hz, hz'⟩ := approximateRoot f hf k
  let r : AdjoinRoot f →ₐ[R] AdjoinRoot (f ^ (k + 1)) :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId R _)
      (AdjoinRoot.mk (f ^ (k + 1)) z) (by
        change f.eval₂ (AdjoinRoot.of (f ^ (k + 1))) _ = 0
        rw [← mk_eval₂]
        exact AdjoinRoot.mk_eq_zero.mpr hz)
  refine ⟨r, ?_⟩
  ext
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  rw [show r (AdjoinRoot.root f) = AdjoinRoot.mk (f ^ (k + 1)) z by simp [r]]
  rw [AdjoinRoot.coe_algHomOfDvd]
  change z.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) = AdjoinRoot.root f
  rw [← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]
  exact hz'

/-- Realize a localized polynomial equation by shifting its variable by the inverse of `q`. -/
noncomputable def localizedEquation {R : Type*} [CommRing R] (q : R) (p : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i * q^(p.natDegree-i)) * (C q * X + 1)^i

private theorem localizedEquation_eq_one_of_map_q_eq_zero {R S : Type*} [CommRing R]
    [CommRing S] (φ : R →+* S) (q : R) (p : R[X]) (hp : p.Monic) (x : S)
    (hq : φ q = 0) : (localizedEquation q p).eval₂ φ x = 1 := by
  simp only [localizedEquation, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_add, eval₂_one,
    eval₂_X, eval₂_pow, map_mul, map_pow, hq, zero_mul, zero_add, one_pow, mul_one]
  rw [Finset.sum_eq_single p.natDegree]
  · simp [hp.coeff_natDegree]
  · intro i hi hne
    have H : p.natDegree - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow H]
  · simp

/-- The extra equation makes the base element invertible in its quotient. -/
theorem localizedEquation_isUnit {R : Type*} [CommRing R] (q : R) (p : R[X]) (hp : p.Monic) :
    IsUnit (AdjoinRoot.of (localizedEquation q p) q) := by
  let H := localizedEquation q p
  let I : Ideal (AdjoinRoot H) := Ideal.span {AdjoinRoot.of H q}
  let ψ := Ideal.Quotient.mk I
  have hq : (ψ.comp (AdjoinRoot.of H)) q = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have he := localizedEquation_eq_one_of_map_q_eq_zero (ψ.comp (AdjoinRoot.of H))
    q p hp (ψ (AdjoinRoot.root H)) hq
  change H.eval₂ (ψ.comp (AdjoinRoot.of H)) (ψ (AdjoinRoot.root H)) = 1 at he
  rw [← hom_eval₂, AdjoinRoot.eval₂_root, map_zero] at he
  have hI : I = ⊤ := I.eq_top_iff_one.mpr (Ideal.Quotient.eq_zero_iff_mem.mp he.symm)
  exact Ideal.span_singleton_eq_top.mp hI

/-- Evaluating the chart equation after inverting `q` gives the original equation at `x + 1/q`. -/
theorem localizedEquation_eval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (q : R) (p : R[X]) (x v : S) (hv : φ q * v = 1) :
    (localizedEquation q p).eval₂ φ x = φ q ^ p.natDegree * p.eval₂ φ (x + v) := by
  have he (z : S) : p.eval₂ φ z = ∑ i ∈ Finset.range (p.natDegree+1), φ (p.coeff i) * z^i := by
    rw [eval₂_eq_sum, p.sum_over_range']
    · simp
    · exact lt_add_one _
  simp only [localizedEquation, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_add, eval₂_one,
    eval₂_X, eval₂_pow, map_mul, map_pow, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hlin : φ q * x + 1 = φ q * (x+v) := by rw [mul_add, hv]
  rw [hlin, mul_pow]
  calc
    _ = φ (p.coeff i) * (φ q ^ (p.natDegree-i) * φ q^i) * (x+v)^i := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hi']; ring

/-- The derivative of the localized equation is the translated derivative times a unit. -/
theorem localizedEquation_derivative_eval {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (q : R) (p : R[X]) (x v : S) (hv : φ q * v = 1) :
    (localizedEquation q p).derivative.eval₂ φ x =
      φ q ^ p.natDegree * p.derivative.eval₂ φ (x+v) := by
  have hvC : (C.comp φ) q * C v = (1 : S[X]) := by
    change C (φ q) * C v = 1
    rw [← C_mul, hv, C_1]
  have he := localizedEquation_eval (C.comp φ) q p (X : S[X]) (C v) hvC
  rw [← eval₂_map, ← eval₂_map, eval₂_C_X] at he
  change (localizedEquation q p).map φ = C (φ q)^p.natDegree *
    (p.map φ).comp (X + C v) at he
  rw [← map_pow] at he
  have hd := congrArg derivative he
  rw [derivative_map, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_comp, derivative_add, derivative_X, derivative_C, add_zero,
    one_mul, derivative_map] at hd
  rw [eval₂_eq_eval_map, hd, eval_mul, eval_C, eval_comp, eval_add,
    eval_X, eval_C, ← eval₂_eq_eval_map]

/-- The shifted equation realizes adjoining a root over the localized base as one hypersurface. -/
theorem localizedEquation_chart {R : Type*} [CommRing R] (q : R) (p : R[X]) (hp : p.Monic)
    (hpD : IsUnit (AdjoinRoot.mk (p.map (algebraMap R (Localization.Away q)))
      (p.map (algebraMap R (Localization.Away q))).derivative)) :
    Nonempty (AdjoinRoot (localizedEquation q p) ≃ₐ[R]
      AdjoinRoot (p.map (algebraMap R (Localization.Away q)))) ∧
    IsUnit (AdjoinRoot.mk (localizedEquation q p) (localizedEquation q p).derivative) := by
  let S := Localization.Away q
  let H := localizedEquation q p
  let P := p.map (algebraMap R S)
  let A := AdjoinRoot H
  let B := AdjoinRoot P
  let v : S := IsLocalization.Away.invSelf (S := S) q
  let ι : S →ₐ[R] B := AdjoinRoot.ofAlgHom R P
  have hv : algebraMap R S q * v = 1 := IsLocalization.Away.mul_invSelf q
  have hvB : algebraMap R B q * ι v = 1 := by
    change ι (algebraMap R S q) * ι v = 1
    rw [← map_mul, hv, map_one]
  have hP : p.eval₂ (algebraMap R B) (AdjoinRoot.root P) = 0 := by
    change p.eval₂ ((AdjoinRoot.of P).comp (algebraMap R S)) (AdjoinRoot.root P) = 0
    rw [← eval₂_map, AdjoinRoot.eval₂_root]
  let g : A →ₐ[R] B := AdjoinRoot.liftAlgHom H (Algebra.ofId R B)
    (AdjoinRoot.root P - ι v) (by
      change H.eval₂ (algebraMap R B) (AdjoinRoot.root P - ι v) = 0
      rw [localizedEquation_eval _ _ _ _ _ hvB, sub_add_cancel, hP, mul_zero])
  have hu : IsUnit (algebraMap R A q) := localizedEquation_isUnit q p hp
  let j : S →ₐ[R] A := IsLocalization.Away.liftAlgHom q (f := Algebra.ofId R A) hu
  have hvA : algebraMap R A q * j v = 1 := by
    rw [← j.commutes q, ← map_mul, hv, map_one]
  have hH : p.eval₂ (algebraMap R A) (AdjoinRoot.root H + j v) = 0 := by
    have H0 := localizedEquation_eval (algebraMap R A) q p (AdjoinRoot.root H) (j v) hvA
    rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root] at H0
    apply ((hu.pow p.natDegree).smul_eq_zero).mp
    exact H0.symm
  let f : B →ₐ[R] A := AdjoinRoot.liftAlgHom P j (AdjoinRoot.root H + j v) (by
    change (p.map (algebraMap R S)).eval₂ j.toRingHom (AdjoinRoot.root H + j v) = 0
    rw [eval₂_map]
    have hj : j.toRingHom.comp (algebraMap R S) = algebraMap R A :=
      RingHom.ext fun r => j.commutes r
    erw [hj]
    exact hH)
  have hg_j : g.comp j = ι := by
    apply IsLocalization.algHom_ext (W := Submonoid.powers q)
    ext
  have hgr : g (AdjoinRoot.root H) = AdjoinRoot.root P - ι v := by
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hfr : f (AdjoinRoot.root P) = AdjoinRoot.root H + j v := by
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hfι (s : S) : f (ι s) = j s := by
    exact AdjoinRoot.liftAlgHom_of P j _ _ s
  have hgf : g.comp f = AlgHom.id R B := by
    apply AdjoinRoot.algHom_ext' (p := P)
    · have hcomp : f.comp (AdjoinRoot.ofAlgHom R P) = j := AlgHom.ext hfι
      rw [AlgHom.comp_assoc, hcomp, hg_j, AlgHom.id_comp]
    · rw [AlgHom.comp_apply, AlgHom.id_apply, hfr, map_add, hgr]
      have hg_j_v : g (j v) = ι v := AlgHom.congr_fun hg_j v
      rw [hg_j_v, sub_add_cancel]
  have hfg : f.comp g = AlgHom.id R A := by
    apply AdjoinRoot.algHom_ext (f := H)
    rw [AlgHom.comp_apply, AlgHom.id_apply, hgr, map_sub, hfr, hfι, add_sub_cancel_right]
  let e := AlgEquiv.ofAlgHom g f hgf hfg
  refine ⟨⟨e⟩, (MulEquiv.isUnit_map e).mp ?_⟩
  change IsUnit (g (AdjoinRoot.mk H H.derivative))
  have he : g (AdjoinRoot.mk H H.derivative) =
      H.derivative.eval₂ (algebraMap R B) (AdjoinRoot.root P - ι v) := by
    exact AdjoinRoot.liftAlgHom_mk _ _ _ _ _
  rw [he, localizedEquation_derivative_eval _ _ _ _ _ hvB, sub_add_cancel]
  have hd : p.derivative.eval₂ (algebraMap R B) (AdjoinRoot.root P) = AdjoinRoot.mk P P.derivative := by
    change p.derivative.eval₂ ((AdjoinRoot.of P).comp (algebraMap R S)) _ = _
    rw [← eval₂_map, ← derivative_map, ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]
  rw [hd]
  exact ((isUnit_iff_exists_inv.mpr ⟨ι v, hvB⟩).pow _).mul hpD

/-- The numerator when a polynomial is evaluated at coordinates with a common denominator. -/
noncomputable def homogeneousNumerator {σ k A : Type*} [CommSemiring k] [CommSemiring A]
    (P : MvPolynomial σ k) (D : ℕ) (φ : k →+* A) (t : A) (x : σ → A) : A :=
  ∑ e ∈ P.support,
    φ (P.coeff e) * t^(D - ∑ i ∈ e.support, e i) * ∏ i ∈ e.support, x i ^ e i

@[simp]
theorem map_homogeneousNumerator {σ k A B : Type*} [CommSemiring k] [CommSemiring A]
    [CommSemiring B] (P : MvPolynomial σ k) (D : ℕ) (φ : k →+* A) (ψ : A →+* B)
    (t : A) (x : σ → A) :
    ψ (homogeneousNumerator P D φ t x) =
      homogeneousNumerator P D (ψ.comp φ) (ψ t) (fun i => ψ (x i)) := by
  simp [homogeneousNumerator, map_sum, map_prod]

/-- Multiplying every coordinate by the denominator recovers the ordinary evaluation. -/
theorem homogeneousNumerator_scaling {σ k A : Type*} [CommSemiring k] [CommSemiring A]
    (P : MvPolynomial σ k) (D : ℕ) (φ : k →+* A) (t : A) (x : σ → A)
    (hD : ∀ e ∈ P.support, ∑ i ∈ e.support, e i ≤ D) :
    homogeneousNumerator P D φ t (fun i => t * x i) = t^D * P.eval₂ φ x := by
  unfold homogeneousNumerator
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc
    _ = φ (P.coeff e) * (t^(D - ∑ i ∈ e.support, e i) *
        t^(∑ i ∈ e.support, e i)) * ∏ i ∈ e.support, x i ^ e i := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (hD e he)]; ring

/-- A Laurent jet with no pole gives a polynomial numerator quotient on the chart. -/
theorem affineJetPatch {R k σ τ : Type*} [CommRing R] [CommRing k]
    (H : R[X]) (hH : IsUnit (AdjoinRoot.mk H H.derivative))
    (φ : k →+* R) (F : τ → MvPolynomial σ k) (D b : ℕ)
    (u : σ → (AdjoinRoot H)[X]) (p : τ → AdjoinRoot H)
    (hjet : ∀ j, (X : (AdjoinRoot H)[X])^(D*b+1) ∣
      homogeneousNumerator (F j) D (C.comp ((AdjoinRoot.of H).comp φ)) (X^b) u -
        X^(D*b) * C (p j)) :
    ∃ (x : σ → R[X]) (g : τ → R[X]),
      ∀ j, H^(D*b) * g j = homogeneousNumerator (F j) D (C.comp φ) (H^b) x ∧
        AdjoinRoot.mk H (g j) = p j := by
  let N := D*b+1
  let T := AdjoinRoot (H^N)
  let π := AdjoinRoot.mk (H^N)
  let π₁ := AdjoinRoot.mk H
  let τ : T →ₐ[R] AdjoinRoot H := AdjoinRoot.algHomOfDvd R (H^N) H
    (dvd_pow_self H (by dsimp [N]; omega))
  obtain ⟨s, hs⟩ := exists_thickening_section H hH (D*b)
  have hs' : τ.comp s = AlgHom.id R _ := hs
  let e : (AdjoinRoot H)[X] →+* T := eval₂RingHom s.toRingHom (π H)
  have eX : e X = π H := eval₂_X _ _
  have eC (c : AdjoinRoot H) : e (C c) = s c := eval₂_C _ _
  have eφ : e.comp (C.comp ((AdjoinRoot.of H).comp φ)) = π.comp (C.comp φ) := by
    ext c
    change e (C (AdjoinRoot.of H (φ c))) = π (C (φ c))
    rw [eC, AdjoinRoot.mk_C]
    exact s.commutes (φ c)
  have hπ : π H ^ N = 0 := by rw [← map_pow]; exact AdjoinRoot.mk_self
  choose x hx using fun i => AdjoinRoot.mk_surjective (e (u i))
  change ∀ i, π (x i) = e (u i) at hx
  have hex : ∀ j, ∃ gj : R[X],
      H^(D*b) * gj = homogeneousNumerator (F j) D (C.comp φ) (H^b) x ∧
        AdjoinRoot.mk H gj = p j := by
    intro j
    have hcong :
        homogeneousNumerator (F j) D (π.comp (C.comp φ)) ((π H)^b) (fun i => e (u i))
          = (π H)^(D*b) * s (p j) := by
      have H0 := map_dvd e (hjet j)
      rw [map_pow, eX, hπ, zero_dvd_iff, map_sub, map_mul, map_pow, eX, eC,
        map_homogeneousNumerator, eφ, map_pow, eX, sub_eq_zero] at H0
      exact H0
    obtain ⟨a, ha⟩ := AdjoinRoot.mk_surjective (s (p j))
    have ha₁ : π₁ a = p j := by
      have ht (z : R[X]) : τ (π z) = π₁ z := by
        change τ (AdjoinRoot.mk (H^N) z) = AdjoinRoot.mk H z
        have hd : τ (AdjoinRoot.mk (H^N) z) = z.eval₂ (AdjoinRoot.of H) (AdjoinRoot.root H) := by
          dsimp only [τ]
          rw [AdjoinRoot.coe_algHomOfDvd]
          rfl
        rw [hd, ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]
      rw [← ht, ha]
      exact AlgHom.congr_fun hs' (p j)
    let num := homogeneousNumerator (F j) D (C.comp φ) (H^b) x
    have hdiv : H^N ∣ num - H^(D*b)*a := by
      apply AdjoinRoot.mk_eq_zero.mp
      change π (num - H^(D*b)*a) = 0
      rw [map_sub, map_mul, map_pow, ha, sub_eq_zero]
      dsimp [num]
      rw [map_homogeneousNumerator, map_pow]
      simpa only [hx] using hcong
    obtain ⟨w, hw⟩ := hdiv
    refine ⟨a + H*w, ?_, ?_⟩
    · change num - H^(D*b)*a = H^N*w at hw
      rw [show H^N = H^(D*b)*H by exact pow_succ _ _] at hw
      linear_combination -hw
    · change π₁ (a + H*w) = p j
      rw [map_add, map_mul, ha₁]
      simp [π₁]
  exact ⟨x, fun j => (hex j).choose, fun j => (hex j).choose_spec⟩

/-- High-order perturbations preserve divisibility and the value on the hypersurface. -/
theorem affineJetPatch_addMultiple {k S σ : Type*} [CommRing k] [CommRing S]
    (F : MvPolynomial σ k) (φ : k →+* S) (H : S) (D b : ℕ) (x y : σ → S) (g : S)
    (hg : H^(D*b) * g = homogeneousNumerator F D φ (H^b) x) :
    ∃ w : S, H^(D*b) * (g + H*w) = homogeneousNumerator F D φ (H^b)
      (fun i => x i + H^(D*b+1)*y i) := by
  let N := D*b+1
  let I := Ideal.span {H^N}
  let ρ := Ideal.Quotient.mk I
  let num := homogeneousNumerator F D φ (H^b) x
  let num' := homogeneousNumerator F D φ (H^b) (fun i => x i + H^N*y i)
  have hρ : ρ (H^N) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hdiv : H^N ∣ num' - num := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ρ (num' - num) = 0
    rw [map_sub, sub_eq_zero]
    dsimp only [num, num']
    rw [map_homogeneousNumerator, map_homogeneousNumerator]
    simp only [map_add, map_mul, hρ, zero_mul, add_zero]
  obtain ⟨w, hw⟩ := hdiv
  refine ⟨w, ?_⟩
  change H^(D*b) * (g + H*w) = num'
  change H^(D*b) * g = num at hg
  rw [show H^N = H^(D*b)*H by exact pow_succ _ _] at hw
  linear_combination hg - hw

end OMA.PolynomialImageJets

open Polynomial

namespace OMA.PolynomialImageJets

/-- A formally smooth residue algebra has compatible constants at any fixed finite order. -/
theorem exists_power_section (K V : Type*) [CommRing K] [CommRing V] [Algebra K V]
    (I : Ideal V) [Algebra.FormallySmooth K (V ⧸ I)] (N : ℕ) (hN : N ≠ 0) :
    ∃ s : (V ⧸ I) →ₐ[K] (V ⧸ I^N),
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_self hN)).comp s = AlgHom.id K _ := by
  let q : (V ⧸ I^N) →ₐ[K] (V ⧸ I) := Ideal.Quotient.factorₐ K (Ideal.pow_le_self hN)
  have hs : Function.Surjective q := Ideal.Quotient.factor_surjective (Ideal.pow_le_self hN)
  have hnil : IsNilpotent (RingHom.ker q.toRingHom) := by
    refine ⟨N, ?_⟩
    change (RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self hN)))^N = 0
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
    rfl
  exact ⟨Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K _) q hs hnil,
    Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _⟩

private theorem eval_surjective_of_split_principal {E B : Type*} [CommRing E] [CommRing B]
    (q : B →+* E) (s : E →+* B) (hs : q.comp s = RingHom.id E) (t : B)
    (hker : RingHom.ker q = Ideal.span {t}) (N : ℕ) (hN : t^N = 0) :
    Function.Surjective (eval₂RingHom s t) := by
  intro y
  have approx (j : ℕ) : ∃ f : E[X], ∃ z : B, y = f.eval₂ s t + t^j*z := by
    induction j with
    | zero => exact ⟨0, y, by simp⟩
    | succ j ih =>
      obtain ⟨f, z, hz⟩ := ih
      have hd : t ∣ z - s (q z) := by
        apply Ideal.mem_span_singleton.mp
        rw [← hker, RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hs, RingHom.id_apply,
          sub_self]
      obtain ⟨v, hv⟩ := hd
      refine ⟨f + C (q z) * X^j, v, ?_⟩
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, pow_succ]
      linear_combination hz + t^j*hv
  obtain ⟨f, z, hz⟩ := approx N
  exact ⟨f, by simpa [hN] using hz.symm⟩

private theorem isUnit_of_image_ne_zero {E B : Type*} [Field E] [CommRing B]
    (q : B →+* E) (s : E →+* B) (hs : q.comp s = RingHom.id E)
    (hnil : IsNilpotent (RingHom.ker q)) (w : B) (hw : q w ≠ 0) : IsUnit w := by
  let v := s ((q w)⁻¹)
  have hmem : 1-w*v ∈ RingHom.ker q := by
    rw [RingHom.mem_ker, map_sub, map_one, map_mul]
    dsimp [v]
    rw [← RingHom.comp_apply, hs, RingHom.id_apply, mul_inv_cancel₀ hw, sub_self]
  have hZ : IsNilpotent (1-w*v) := by
    obtain ⟨N, hN⟩ := hnil
    refine ⟨N, ?_⟩
    have hp := Ideal.pow_mem_pow hmem N
    rwa [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at hp
  have hU : IsUnit (w*v) := by
    convert hZ.isUnit_one_sub using 1
    ring
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hU
  exact isUnit_iff_exists_inv.mpr ⟨v*u, by rw [← mul_assoc, hu]⟩

set_option maxHeartbeats 600000 in
/-- For a principal nonzero maximal ideal, the section identifies the quotient with a truncated polynomial ring. -/
theorem exists_truncatedPolynomialEquiv (K V : Type*) [CommRing K] [CommRing V]
    [IsDomain V] [Algebra K V] (t : V) (ht : t ≠ 0)
    (I : Ideal V) [hI : I.IsMaximal] (hIt : I = Ideal.span {t})
    [Algebra.FormallySmooth K (V ⧸ I)] (N : ℕ) (hN : N ≠ 0) :
    ∃ e : AdjoinRoot ((X : (V ⧸ I)[X]) ^ N) ≃ₐ[K] (V ⧸ I^N),
      e (AdjoinRoot.root ((X : (V ⧸ I)[X]) ^ N)) = Ideal.Quotient.mk (I^N) t ∧
      ∀ p : (V ⧸ I)[X], Ideal.Quotient.factor (Ideal.pow_le_self hN)
        (e (AdjoinRoot.mk ((X : (V ⧸ I)[X]) ^ N) p)) = p.coeff 0 := by
  let E := V ⧸ I
  let _ : Field E := Ideal.Quotient.field I
  let B := V ⧸ I^N
  let J := Ideal.Quotient.mk (I^N)
  let T := J t
  let P := (X : E[X])^N
  let ρ : B →ₐ[K] E := Ideal.Quotient.factorₐ K (Ideal.pow_le_self hN)
  obtain ⟨s, hs⟩ := exists_power_section K V I N hN
  have hs' : ρ.comp s = AlgHom.id K _ := hs
  have hs'' : ρ.toRingHom.comp s.toRingHom = RingHom.id E :=
    RingHom.ext fun x => AlgHom.congr_fun hs' x
  have hker : RingHom.ker ρ.toRingHom = Ideal.span {T} := by
    change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self hN)) = _
    rw [Ideal.Quotient.factor_ker]
    change Ideal.map J I = _
    rw [congrArg (Ideal.map J) hIt, Ideal.map_span, Set.image_singleton]
  have hT : T^N = 0 := by
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hIt, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  have hρt : ρ T = 0 := by
    change (Ideal.Quotient.mk I) t = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hIt]
    exact Ideal.mem_span_singleton_self _
  have hnil : IsNilpotent (RingHom.ker ρ.toRingHom) := ⟨N, by
    rw [hker, Ideal.span_singleton_pow, hT, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]⟩
  let e : AdjoinRoot P →ₐ[K] B := AdjoinRoot.liftAlgHom P s T (by simp [P, hT])
  have hsurj : Function.Surjective e := by
    intro y
    obtain ⟨p, hp⟩ := eval_surjective_of_split_principal ρ.toRingHom s.toRingHom hs'' T hker N hT y
    exact ⟨AdjoinRoot.mk P p, by simpa [e] using hp⟩
  have hinj : Function.Injective e := by
    apply (injective_iff_map_eq_zero e.toRingHom).mpr
    intro x hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    change p.eval₂ s.toRingHom T = 0 at hx
    apply AdjoinRoot.mk_eq_zero.mpr
    by_contra hd
    have hp : p ≠ 0 := by intro H; simp [H] at hd
    let j := p.natTrailingDegree
    have hj : j < N := by
      by_contra H
      apply hd
      refine (pow_dvd_pow _ (le_of_not_gt H)).trans ?_
      exact X_pow_dvd_iff.mpr (fun k hk => coeff_eq_zero_of_lt_natTrailingDegree hk)
    obtain ⟨f, hf⟩ := (X_pow_dvd_iff.mpr (fun k hk => coeff_eq_zero_of_lt_natTrailingDegree hk) :
      X^j ∣ p)
    have hfc : f.coeff 0 ≠ 0 := by
      have hc : p.coeff j ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hp
      rwa [hf, coeff_X_pow_mul', Nat.sub_self, if_pos le_rfl] at hc
    have hi : ρ (f.eval₂ s.toRingHom T) = f.coeff 0 := by
      change ρ.toRingHom (f.eval₂ s.toRingHom T) = _
      rw [hom_eval₂, hs'', show ρ.toRingHom T = 0 from hρt, eval₂_at_zero, RingHom.id_apply]
    have hn : ρ.toRingHom (f.eval₂ s.toRingHom T) ≠ 0 := by
      change ρ (f.eval₂ s.toRingHom T) ≠ 0
      rw [hi]
      exact hfc
    have hu : IsUnit (f.eval₂ s.toRingHom T) :=
      isUnit_of_image_ne_zero (E := E) ρ.toRingHom s.toRingHom hs'' hnil _ hn
    have hzero : T^j = 0 := by
      rw [hf, eval₂_mul, eval₂_pow, eval₂_X] at hx
      exact (hu.smul_eq_zero (x := T^j)).mp (by simpa [smul_eq_mul, mul_comm] using hx)
    have hz' : t^N ∣ t^j := by
      rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← hIt]
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [map_pow] using hzero
    have hnu : ¬ IsUnit t := fun htU => hI.ne_top (hIt.trans (Ideal.span_singleton_eq_top.mpr htU))
    exact (not_le_of_gt hj) ((pow_dvd_pow_iff ht hnu).mp hz')
  refine ⟨AlgEquiv.ofBijective e ⟨hinj, hsurj⟩, ?_, ?_⟩
  · change e (AdjoinRoot.root P) = T
    exact AdjoinRoot.liftAlgHom_root P s T _
  · intro p
    change ρ.toRingHom (p.eval₂ s.toRingHom T) = p.coeff 0
    rw [hom_eval₂, hs'', show ρ.toRingHom T = 0 from hρt, eval₂_at_zero, RingHom.id_apply]

end OMA.PolynomialImageJets

namespace OMA.PolynomialImageJets

open Polynomial
open scoped Polynomial

/-- A cleared polynomial identity in a ring with principal maximal ideal gives a Laurent jet. -/
theorem exists_laurent_jet_of_cleared_identity {k V σ τ : Type*} [CommRing k] [CommRing V]
    [IsDomain V] [Algebra k V] (t : V) (ht : t ≠ 0) (I : Ideal V) [I.IsMaximal]
    (hIt : I = Ideal.span {t}) [Algebra.FormallySmooth k (V ⧸ I)]
    (F : τ → MvPolynomial σ k) (D b : ℕ) (u : σ → V) (r : τ → V)
    (hF : ∀ j, homogeneousNumerator (F j) D (algebraMap k V) (t^b) u = t^(D*b)*r j) :
    ∃ a : σ → (V ⧸ I)[X], ∀ j, (X : (V ⧸ I)[X])^(D*b+1) ∣
      homogeneousNumerator (F j) D (C.comp (algebraMap k (V ⧸ I))) (X^b) a -
        X^(D*b) * C (Ideal.Quotient.mk I (r j)) := by
  let E := V ⧸ I
  let N := D*b+1
  have hN : N ≠ 0 := by simp [N]
  let B := V ⧸ I^N
  let J := Ideal.Quotient.mk (I^N)
  let T := J t
  let P := (X : E[X])^N
  let A := AdjoinRoot P
  let M := AdjoinRoot.mk P
  let ρ : B →+* E := Ideal.Quotient.factor (Ideal.pow_le_self hN)
  obtain ⟨e, hroot, heval⟩ := exists_truncatedPolynomialEquiv k V t ht I hIt N hN
  have heX : e (M X) = T := hroot
  have hker : RingHom.ker ρ = Ideal.span {T} := by
    rw [Ideal.Quotient.factor_ker]
    change Ideal.map J I = _
    rw [congrArg (Ideal.map J) hIt, Ideal.map_span, Set.image_singleton]
  have hT : T^N = 0 := by
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hIt, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  have hφ : e.toRingHom.comp (M.comp (C.comp (algebraMap k E))) = J.comp (algebraMap k V) := by
    ext c
    change e (M (C (algebraMap k E c))) = J (algebraMap k V c)
    rw [AdjoinRoot.mk_C]
    exact e.commutes c
  choose a ha using fun i => AdjoinRoot.mk_surjective (e.symm (J (u i)))
  have hau (i : σ) : e (M (a i)) = J (u i) := by rw [ha i, AlgEquiv.apply_symm_apply]
  refine ⟨a, fun j => ?_⟩
  let Δ := homogeneousNumerator (F j) D (C.comp (algebraMap k E)) (X^b) a -
    X^(D*b)*C (Ideal.Quotient.mk I (r j))
  change P ∣ Δ
  apply AdjoinRoot.mk_eq_zero.mp
  apply e.injective
  change (e.toRingHom.comp M) Δ = e 0
  rw [map_zero]
  dsimp only [Δ]
  rw [map_sub, map_mul, map_pow, map_homogeneousNumerator, map_pow]
  change homogeneousNumerator (F j) D (e.toRingHom.comp (M.comp (C.comp (algebraMap k E))))
    (e (M X)^b) (fun i => e (M (a i))) - e (M X)^(D*b)*e (M (C (Ideal.Quotient.mk I (r j)))) = 0
  rw [hφ, heX]
  simp only [hau]
  have hF' := congrArg J (hF j)
  rw [map_homogeneousNumerator, map_pow, map_mul, map_pow] at hF'
  change homogeneousNumerator (F j) D (J.comp (algebraMap k V)) (T^b) (fun i => J (u i))
    = T^(D*b) * J (r j) at hF'
  rw [hF', ← mul_sub]
  have hdiv : T ∣ J (r j) - e (M (C (Ideal.Quotient.mk I (r j)))) := by
    apply Ideal.mem_span_singleton.mp
    rw [← hker]
    change ρ (J (r j) - e (M (C (Ideal.Quotient.mk I (r j))))) = 0
    rw [map_sub, heval, coeff_C_zero]
    exact sub_self _
  obtain ⟨w, hw⟩ := hdiv
  rw [hw, ← mul_assoc, ← pow_succ, hT, zero_mul]

end OMA.PolynomialImageJets

namespace OMA.PolynomialImageJets

open Polynomial Algebra
open scoped Polynomial nonZeroDivisors IntermediateField

/-- Coefficients over a fraction field can be cleared by one nonzero scalar. -/
theorem exists_polynomial_clear_denominators {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (p : K[X]) :
    ∃ (d : R) (q : R[X]), d ≠ 0 ∧ q.map (algebraMap R K) = C (algebraMap R K d) * p := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples R⁰ p.support p.coeff
  have ha (i : ℕ) : ∃ a : R, algebraMap R K a = (d : R) • p.coeff i := by
    by_cases h : i ∈ p.support
    · exact hd i h
    · exact ⟨0, by simp [notMem_support_iff.mp h]⟩
  choose a ha using ha
  let q := ∑ i ∈ p.support, monomial i (a i)
  refine ⟨d, q, nonZeroDivisors.ne_zero d.property, ?_⟩
  ext i
  rw [coeff_map, coeff_C_mul]
  by_cases h : i ∈ p.support
  · simp [q, coeff_monomial, h, ha, Algebra.smul_def]
  · simp [q, coeff_monomial, h, notMem_support_iff.mp h]

/-- An integral primitive element exists over the domain under a finite separable extension
of its fraction field. -/
theorem exists_integral_primitiveElement (R K E : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field E] [Algebra R E] [Algebra K E]
    [IsScalarTower R K E] [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ∃ a : E, IsIntegral R a ∧ K⟮a⟯ = ⊤ := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element K E
  let p := minpoly K a
  have hp : p ≠ 0 := minpoly.ne_zero (Algebra.IsSeparable.isIntegral K a)
  obtain ⟨d, q, hd, hq⟩ := exists_polynomial_clear_denominators (R := R) p
  have hq0 : q ≠ 0 := by
    intro H
    rw [H, Polynomial.map_zero] at hq
    have hz := hq.symm
    rw [mul_eq_zero, C_eq_zero] at hz
    exact hz.elim (fun h => hd (IsFractionRing.injective R K (h.trans (map_zero _).symm))) hp
  have hRE : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective R K)
  have he : aeval a q = 0 := by
    rw [← aeval_map_algebraMap K a q, hq, map_mul,
      show aeval a p = 0 from minpoly.aeval K a, mul_zero]
  let b := algebraMap R E q.leadingCoeff * a
  refine ⟨b, ⟨q.integralNormalization, monic_integralNormalization hq0,
    integralNormalization_aeval_eq_zero he (fun r hr => hRE (hr.trans (map_zero _).symm))⟩, ?_⟩
  apply top_unique
  rw [← ha, IntermediateField.adjoin_simple_le_iff]
  have hb : b ∈ K⟮b⟯ := IntermediateField.mem_adjoin_simple_self K b
  have hc : algebraMap R E q.leadingCoeff ∈ K⟮b⟯ := by
    rw [IsScalarTower.algebraMap_apply R K E]
    exact (K⟮b⟯).algebraMap_mem _
  have hm := (K⟮b⟯).mul_mem ((K⟮b⟯).inv_mem hc) hb
  change (algebraMap R E q.leadingCoeff)⁻¹ * (algebraMap R E q.leadingCoeff * a) ∈ K⟮b⟯ at hm
  have hne : algebraMap R E q.leadingCoeff ≠ 0 :=
    fun h => (leadingCoeff_ne_zero.mpr hq0) (hRE (h.trans (map_zero _).symm))
  simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using hm

/-- A finite family of polynomials over a fraction field descends to one principal open. -/
theorem exists_localized_polynomial_family {R K ι : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Finite ι] (p : ι → K[X]) :
    ∃ (q : R) (u : Localization.Away q →+* K), q ≠ 0 ∧ Function.Injective u ∧
      (∀ a, u (algebraMap R (Localization.Away q) a) = algebraMap R K a) ∧
      ∀ i, ∃ f : (Localization.Away q)[X], f.map u = p i := by
  classical
  let _ := Fintype.ofFinite ι
  let I := Σ i : ι, Fin ((p i).natDegree + 1)
  let c (i : I) := (p i.1).coeff i.2
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples R⁰ (Finset.univ : Finset I) c
  have hq0 : (q : R) ≠ 0 := nonZeroDivisors.ne_zero q.property
  let U := Localization.Away (q : R)
  let u : U →+* K := IsLocalization.Away.lift (q : R) (g := algebraMap R K)
    (isUnit_iff_ne_zero.mpr (fun h => hq0 (IsFractionRing.injective R K
      (h.trans (map_zero _).symm))))
  have hu (a : R) : u (algebraMap R U a) = algebraMap R K a :=
    IsLocalization.Away.lift_eq _ _ _
  have hU : Function.Injective u := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (M := Submonoid.powers (q : R))]
    intro a b
    simp only [hu, (IsFractionRing.injective R K).eq_iff]
    exact ⟨fun h => IsLocalization.injective U (powers_le_nonZeroDivisors_of_noZeroDivisors hq0) h,
      fun h => congrArg (algebraMap R U) h⟩
  have hwu : algebraMap R K (q : R) * u (IsLocalization.Away.invSelf (q : R)) = 1 := by
    rw [← hu, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  refine ⟨q, u, hq0, hU, hu, fun i => ?_⟩
  have h (j : ℕ) : ∃ t : U, u t = (p i).coeff j := by
    by_cases hj : j < (p i).natDegree + 1
    · obtain ⟨a, ha⟩ := hq (⟨i, ⟨j, hj⟩⟩ : I) (Finset.mem_univ _)
      refine ⟨algebraMap R U a * IsLocalization.Away.invSelf (q : R), ?_⟩
      rw [Algebra.smul_def] at ha
      change algebraMap R K a = algebraMap R K (q : R) * (p i).coeff j at ha
      rw [map_mul, hu, ha, mul_comm (algebraMap R K (q : R)), mul_assoc, hwu, mul_one]
    · exact ⟨0, by rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]⟩
  choose a ha using h
  let f := ∑ j ∈ (p i).support, monomial j (a j)
  refine ⟨f, ?_⟩
  ext j
  rw [coeff_map]
  by_cases hj : j ∈ (p i).support
  · simp [f, coeff_monomial, hj, ha]
  · simp [f, coeff_monomial, hj, notMem_support_iff.mp hj]

/-- A finite family in a finite separable extension lies on a monogenic affine chart where
its defining polynomial has invertible derivative. -/
theorem exists_monic_etale_chart {R K E ι : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [Field E] [Algebra R E]
    [Algebra K E] [IsScalarTower R K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [Finite ι] (z : ι → E) :
    ∃ (q : R) (P : R[X]), q ≠ 0 ∧ P.Monic ∧
      ∃ (f : AdjoinRoot (P.map (algebraMap R (Localization.Away q))) →ₐ[R] E),
        Function.Injective f ∧
        IsUnit (AdjoinRoot.mk (P.map (algebraMap R (Localization.Away q)))
          ((P.map (algebraMap R (Localization.Away q))).derivative)) ∧
        ∀ i, ∃ y, f y = z i := by
  obtain ⟨a, ha, hgen⟩ := exists_integral_primitiveElement R K E
  let P := minpoly R a
  have hP : P.Monic := minpoly.monic ha
  have hmin : P.map (algebraMap R K) = minpoly K a :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' K ha).symm
  have hs : (minpoly K a).Separable := Algebra.IsSeparable.isSeparable K a
  let δ : E := aeval a (minpoly K a).derivative
  have hδ : δ ≠ 0 := hs.aeval_derivative_ne_zero (minpoly.aeval K a)
  have hsurj : Function.Surjective (aeval a : K[X] →ₐ[K] E) := by
    have H := Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic a) hgen
    rw [Algebra.adjoin_singleton_eq_range_aeval] at H
    exact (AlgHom.range_eq_top (aeval a : K[X] →ₐ[K] E)).mp H
  let family : Option ι → E := fun i => i.elim δ⁻¹ z
  choose p hp using fun i => hsurj (family i)
  obtain ⟨q, u, hq, hu, hcomm, hk⟩ := exists_localized_polynomial_family (R := R) p
  let U := Localization.Away q
  let P' := P.map (algebraMap R U)
  have hPu : P'.map u = minpoly K a := by
    rw [Polynomial.map_map]
    have he : u.comp (algebraMap R U) = algebraMap R K := RingHom.ext hcomm
    rw [he, hmin]
  let v : U →ₐ[R] E := ⟨(algebraMap K E).comp u, by
    intro r
    change algebraMap K E (u (algebraMap R U r)) = algebraMap R E r
    rw [hcomm, ← IsScalarTower.algebraMap_apply]⟩
  have heval (b : U[X]) : b.eval₂ v a = aeval a (b.map u) := by
    rw [aeval_def, eval₂_map]
    rfl
  let f : AdjoinRoot P' →ₐ[R] E := AdjoinRoot.liftAlgHom P' v a (by
    rw [heval, hPu, minpoly.aeval])
  have hf (b : U[X]) : f (AdjoinRoot.mk P' b) = aeval a (b.map u) := by
    rw [show f (AdjoinRoot.mk P' b) = b.eval₂ v a from AdjoinRoot.liftAlgHom_mk _ _ _ _ _, heval]
  have hfinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f.toRingHom).mpr
    intro x hx
    obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
    change f (AdjoinRoot.mk P' b) = 0 at hx
    rw [hf] at hx
    apply AdjoinRoot.mk_eq_zero.mpr
    apply (Polynomial.map_dvd_map u hu (hP.map (algebraMap R U))).mp
    rw [hPu]
    exact minpoly.dvd K a hx
  have hrep (i : Option ι) : ∃ y, f y = family i := by
    obtain ⟨b, hb⟩ := hk i
    exact ⟨AdjoinRoot.mk P' b, by rw [hf, hb, hp]⟩
  obtain ⟨inv, hinv⟩ := hrep none
  have hD : f (AdjoinRoot.mk P' P'.derivative) = δ := by
    rw [hf, ← derivative_map, hPu]
  refine ⟨q, P, hq, hP, f, hfinj, isUnit_iff_exists_inv.mpr ⟨inv, ?_⟩,
    fun i => hrep (some i)⟩
  apply hfinj
  change f (AdjoinRoot.mk P' P'.derivative * inv) = f 1
  rw [map_mul, hD, hinv, map_one]
  exact mul_inv_cancel₀ hδ

end OMA.PolynomialImageJets

namespace OMA.PolynomialImageJets

open Algebra Polynomial
open scoped Polynomial nonZeroDivisors

/-- Finitely many coefficients in the fraction field of a finite-type domain belong to an
étale hypersurface chart over a polynomial ring. -/
theorem exists_hypersurface_coefficient_model (k S E ι : Type*) [Field k] [CharZero k]
    [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FiniteType k S] [Field E] [Algebra S E]
    [Algebra k E] [IsScalarTower k S E] [IsFractionRing S E] [Finite ι] (z : ι → E) :
    ∃ (n : ℕ) (H : (MvPolynomial (Fin n) k)[X]), H ≠ 0 ∧
      IsUnit (AdjoinRoot.mk H H.derivative) ∧
      ∃ (f : AdjoinRoot H →ₐ[k] E), Function.Injective f ∧ ∀ i, ∃ y, f y = z i := by
  obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k S
  let R := MvPolynomial (Fin n) k
  let : Algebra R S := g.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  let : Algebra R E := ((algebraMap S E).comp g.toRingHom).toAlgebra
  have : IsScalarTower R S E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R E := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap k E r = algebraMap S E (g (algebraMap k R r))
    rw [g.commutes, IsScalarTower.algebraMap_apply k S E]
  have : Module.Finite R S := hfin
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have hRE : Function.Injective (algebraMap R E) := (IsFractionRing.injective S E).comp hg
  have : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).mpr hRE
  let K := FractionRing R
  let : Algebra K E := FractionRing.liftAlgebra R E
  have : IsScalarTower R K E := FractionRing.isScalarTower_liftAlgebra R E
  have : Algebra.EssFiniteType S E := .of_isLocalization _ (nonZeroDivisors S)
  have : Algebra.EssFiniteType R E := .comp R S E
  have : Algebra.EssFiniteType K E := .of_comp R _ E
  have : Algebra.IsAlgebraic K E := isAlgebraic_of_isFractionRing R S _ E
  have : FiniteDimensional K E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Algebra.IsSeparable K E := inferInstance
  obtain ⟨q, P, _, hP, f, hf, hP', hz⟩ := exists_monic_etale_chart (R := R) (K := K) z
  obtain ⟨⟨e⟩, hH⟩ := localizedEquation_chart q P hP hP'
  let H := localizedEquation q P
  let i : AdjoinRoot H →ₐ[R] E := f.comp e.toAlgHom
  have : Nontrivial (AdjoinRoot H) := i.toRingHom.domain_nontrivial
  have hn : H ≠ 0 := by
    intro he
    exact hH.ne_zero (by change AdjoinRoot.mk H H.derivative = 0; rw [he, derivative_zero, map_zero])
  refine ⟨n, H, hn, hH, i.restrictScalars k, hf.comp e.injective, fun a => ?_⟩
  obtain ⟨y, hy⟩ := hz a
  exact ⟨e.symm y, by change f (e (e.symm y)) = z a; rw [AlgEquiv.apply_symm_apply, hy]⟩

end OMA.PolynomialImageJets

namespace OMA.PolynomialImageJets

open Algebra Polynomial
open scoped Polynomial

/-- Descend finitely many jet coefficients and the map of a finite-type algebra to a
hypersurface chart, while preserving the kernel and polynomial congruences. -/
theorem exists_hypersurface_jet_model {k S E A σ τ : Type*} [Field k] [CharZero k]
    [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FiniteType k S] [Field E] [Algebra S E]
    [Algebra k E] [IsScalarTower k S E] [IsFractionRing S E] [Finite σ]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (ρ : A →ₐ[k] E)
    (F : τ → MvPolynomial σ k) (D b : ℕ) (u : σ → E[X]) (r : τ → A)
    (hjet : ∀ j, (X : E[X])^(D*b+1) ∣ homogeneousNumerator (F j) D
      (C.comp (algebraMap k E)) (X^b) u - X^(D*b)*C (ρ (r j))) :
    ∃ (n : ℕ) (H : (MvPolynomial (Fin n) k)[X]), H ≠ 0 ∧
      IsUnit (AdjoinRoot.mk H H.derivative) ∧
      ∃ (θ : A →ₐ[k] AdjoinRoot H), RingHom.ker θ.toRingHom = RingHom.ker ρ.toRingHom ∧
        IsDomain (AdjoinRoot H) ∧
        ∃ v : σ → (AdjoinRoot H)[X], ∀ j, (X : (AdjoinRoot H)[X])^(D*b+1) ∣
          homogeneousNumerator (F j) D (C.comp (algebraMap k (AdjoinRoot H))) (X^b) v -
            X^(D*b)*C (θ (r j)) := by
  classical
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType k A from inferInstance).out
  let I := Σ i : σ, Fin ((u i).natDegree+1)
  let z : s ⊕ I → E := Sum.elim (fun a => ρ a.1) (fun i => (u i.1).coeff i.2)
  obtain ⟨n, H, hn, hH, f, hf, hz⟩ := exists_hypersurface_coefficient_model k S E _ z
  have hA : (⊤ : Subalgebra k A) ≤ f.range.comap ρ := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro a ha
    exact hz (Sum.inl ⟨a, ha⟩)
  let φ : A →ₐ[k] f.range := ρ.codRestrict f.range (fun a => hA (Algebra.mem_top (x := a)))
  let e := AlgEquiv.ofInjective f hf
  let θ := e.symm.toAlgHom.comp φ
  have hθ (a : A) : f (θ a) = ρ a := congrArg Subtype.val (e.apply_symm_apply (φ a))
  have hker : RingHom.ker θ.toRingHom = RingHom.ker ρ.toRingHom := by
    ext a
    change θ a = 0 ↔ ρ a = 0
    rw [← hθ, ← map_zero f]
    exact ⟨congrArg f, fun h => hf h⟩
  have hdom : IsDomain (AdjoinRoot H) := Function.Injective.isDomain f.toRingHom hf
  have hU (i : σ) (j : ℕ) : ∃ a : AdjoinRoot H, f a = (u i).coeff j := by
    by_cases hj : j < (u i).natDegree+1
    · exact hz (Sum.inr ⟨i, ⟨j, hj⟩⟩)
    · exact ⟨0, by rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]⟩
  choose a ha using hU
  let v (i : σ) := ∑ j ∈ (u i).support, monomial j (a i j)
  have hv (i : σ) : (v i).map f.toRingHom = u i := by
    ext j
    rw [coeff_map]
    by_cases hj : j ∈ (u i).support
    · simp [v, coeff_monomial, hj, ha]
    · simp [v, coeff_monomial, hj, notMem_support_iff.mp hj]
  refine ⟨n, H, hn, hH, θ, hker, hdom, v, fun j => ?_⟩
  apply (Polynomial.map_dvd_map f.toRingHom hf (monic_X_pow (D*b+1))).mp
  let m := Polynomial.mapRingHom f.toRingHom
  have hC : m.comp (C.comp (algebraMap k (AdjoinRoot H))) = C.comp (algebraMap k E) := by
    apply RingHom.ext
    intro c
    change (C (algebraMap k (AdjoinRoot H) c)).map f.toRingHom = C (algebraMap k E c)
    rw [map_C]
    exact congrArg C (f.commutes c)
  change m (X^(D*b+1)) ∣ m (homogeneousNumerator (F j) D
    (C.comp (algebraMap k (AdjoinRoot H))) (X^b) v - X^(D*b)*C (θ (r j)))
  have hX : m (X : (AdjoinRoot H)[X]) = X := map_X _
  have hM (c : AdjoinRoot H) : m (C c) = C (f c) := map_C _
  have hmv (i : σ) : m (v i) = u i := hv i
  rw [map_pow, hX, map_sub, map_homogeneousNumerator, hC, map_mul, map_pow, map_pow, hX, hM, hθ]
  simpa only [hmv] using hjet j

end OMA.PolynomialImageJets

namespace OMA.PolynomialImageJets

/-- Normalization of a finite-type domain over a characteristic-zero field is finite type. -/
theorem normalization_finiteType (k A L : Type*) [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Field L] [Algebra A L] [IsFractionRing A L] [Algebra k L] [IsScalarTower k A L] :
    Algebra.FiniteType k (integralClosure A L) := by
  obtain ⟨n, f, hf, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let B := integralClosure A L
  let : Algebra R A := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let : Algebra R L := ((algebraMap A L).comp f.toRingHom).toAlgebra
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite R A := hfin
  have : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  have hRL : Function.Injective (algebraMap R L) := (IsFractionRing.injective A L).comp hf
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hRL
  let : Algebra (FractionRing R) L := FractionRing.liftAlgebra R L
  have : IsScalarTower R (FractionRing R) L := FractionRing.isScalarTower_liftAlgebra R L
  have : Algebra.EssFiniteType A L := .of_isLocalization _ (nonZeroDivisors A)
  have : Algebra.EssFiniteType R L := .comp R A L
  have : Algebra.EssFiniteType (FractionRing R) L := .of_comp R _ L
  have : Algebra.IsAlgebraic (FractionRing R) L := isAlgebraic_of_isFractionRing R A _ L
  have : Module.Finite (FractionRing R) L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let : Algebra R B := ((algebraMap A B).comp f.toRingHom).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R B L := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap A L (f r) = algebraMap B L (algebraMap A B (f r))
    rw [IsScalarTower.algebraMap_apply A B L]
  have : IsIntegralClosure B R L := by
    refine ⟨IsIntegralClosure.algebraMap_injective B A L, ?_⟩
    intro x
    constructor
    · intro h
      exact (IsIntegralClosure.isIntegral_iff (R := A) (A := B)).mp (h.tower_top (A := A))
    · intro h
      exact isIntegral_trans (R := R) x ((IsIntegralClosure.isIntegral_iff (R := A) (A := B)).mpr h)
  have : Module.Finite R B := IsIntegralClosure.finite R (FractionRing R) L B
  have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap k B r = algebraMap A B (f (algebraMap k R r))
    rw [f.commutes, IsScalarTower.algebraMap_apply k A B]
  exact Algebra.FiniteType.trans (show Algebra.FiniteType k R from inferInstance)
    (show Algebra.FiniteType R B from inferInstance)

end OMA.PolynomialImageJets

namespace OMA.PolynomialImageJets

open IsLocalRing

/-- A nonzero element in a prime of the normalization gives a DVR chart below that prime. -/
theorem exists_normalized_dvr_chart (k A L : Type*) [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Field L] [Algebra A L] [IsFractionRing A L] [Algebra k L] [IsScalarTower k A L]
    (d : A) (hd : d ≠ 0) (P : Ideal (integralClosure A L)) [P.IsPrime]
    (hP : algebraMap A (integralClosure A L) d ∈ P) :
    ∃ (Q : Ideal (integralClosure A L)) (_ : Q.IsPrime),
      algebraMap A (integralClosure A L) d ∈ Q ∧ Q ≤ P ∧
        IsDiscreteValuationRing (Localization.AtPrime Q) := by
  let B := integralClosure A L
  let b := algebraMap A B d
  let I := Ideal.span {b}
  have hB : Algebra.FiniteType k B := normalization_finiteType k A L
  have hN : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hAB : Function.Injective (algebraMap A B) := by
    intro x y he
    apply IsFractionRing.injective A L
    simpa only [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap B L) he
  have hb : b ≠ 0 := fun h => hd (hAB (h.trans (map_zero _).symm))
  have hIP : I ≤ P := by
    refine Ideal.span_le.mpr ?_
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hP
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hIP
  let _ : Q.IsPrime := hQ.isPrime
  have hbQ : b ∈ Q := hQ.1.2 (Ideal.mem_span_singleton_self b)
  have hQbot : Q ≠ ⊥ := fun h => hb (Ideal.mem_bot.mp (h ▸ hbQ))
  let V := Localization.AtPrime Q
  have hdimQ : Q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I Q hQ
  have hdim : Ring.KrullDimLE 1 V := Ring.krullDimLE_iff.mpr (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q V]
    exact_mod_cast hdimQ)
  have : Ring.DimensionLEOne V := ⟨fun hne hprime =>
    Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim _ hne hprime⟩
  have : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension (R := A) L
  have : IsIntegrallyClosed V := isIntegrallyClosed_of_isLocalization V Q.primeCompl
    (le_nonZeroDivisors_of_noZeroDivisors fun h => h (Ideal.zero_mem Q))
  have : IsNoetherianRing V := IsLocalization.isNoetherianRing Q.primeCompl V hN
  have : IsDedekindRing V := { ‹IsNoetherianRing V›, ‹Ring.DimensionLEOne V›,
    ‹IsIntegrallyClosed V› with }
  exact ⟨Q, hQ.isPrime, hbQ, hQP,
    ((IsDiscreteValuationRing.TFAE V (IsLocalization.AtPrime.not_isField B hQbot V)).out 0 2).mpr
      (show IsDedekindDomain V by infer_instance)⟩

end OMA.PolynomialImageJets

namespace OMA.PolynomialImageJets

open Algebra

/-- A finite family of elements vanishing in a valuation residue field can be made divisible
by one common nonunit in a finite-type algebra. Each input or its inverse belongs to the algebra. -/
theorem exists_finiteType_valuation_chart {K F ι κ : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype ι] [Finite κ] (W : ValuationSubring F) (A₀ : Subalgebra K F)
    [Algebra.FiniteType K A₀] (hA₀ : A₀.toSubring ≤ W.toSubring) (v : ι → F) (x : κ → F)
    (hv : ∀ i, v i ∈ W.nonunits) (hne : ∃ i, v i ≠ 0) :
    ∃ (A : Subalgebra K F) (_ : Algebra.FiniteType K A) (d : A),
      A₀ ≤ A ∧ A.toSubring ≤ W.toSubring ∧ (d : F) ≠ 0 ∧ (d : F) ∈ W.nonunits ∧
      (∀ i, ∃ q : A, v i = (d : F) * (q : F)) ∧
      (∀ j, x j ∈ A ∨ (x j)⁻¹ ∈ A) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => W.valuation (v j))
    (show (Finset.univ : Finset ι).Nonempty from ⟨i₀, Finset.mem_univ _⟩)
  have hd : v i ≠ 0 := by
    intro H
    have H' := hi i₀ (Finset.mem_univ i₀)
    rw [H, map_zero, le_zero_iff] at H'
    exact (W.valuation.ne_zero_iff.mpr hi₀) H'
  let r (j : ι) := v j / v i
  have hr (j : ι) : r j ∈ W := by
    apply (W.valuation_le_one_iff _).mp
    change W.valuation (v j / v i) ≤ 1
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (W.valuation.ne_zero_iff.mpr hd))]
    exact hi j (Finset.mem_univ j)
  let y (j : κ) := if x j ∈ W then x j else (x j)⁻¹
  have hy (j : κ) : y j ∈ W := by
    by_cases h : x j ∈ W
    · simp [y, h]
    · simpa [y, h] using (W.mem_or_inv_mem (x j)).resolve_left h
  let S := {v i} ∪ Set.range r ∪ Set.range y
  let A := Algebra.adjoin K S ⊔ A₀
  have hK (c : K) : algebraMap K F c ∈ W := hA₀ (A₀.algebraMap_mem c)
  let W' : Subalgebra K F := { W.toSubring.toSubsemiring with algebraMap_mem' := hK }
  have hAW : A ≤ W' := sup_le (Algebra.adjoin_le (by
    rintro a ((ha | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [Set.mem_singleton_iff.mp ha]
      exact W.nonunits_subset (hv i)
    · exact hr j
    · exact hy j)) hA₀
  have hS : S.Finite := ((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)
  have hAl (a : F) (ha : a ∈ S) : a ∈ A :=
    (show Algebra.adjoin K S ≤ A from le_sup_left) (Algebra.subset_adjoin ha)
  let d : A := ⟨v i, hAl _ (Or.inl (Or.inl (Set.mem_singleton _)))⟩
  have hfin : Algebra.FiniteType K A := (A.fg_iff_finiteType).mp
    (((Algebra.adjoin K S).fg_iff_finiteType.mpr (Algebra.FiniteType.adjoin_of_finite hS)).sup
      (A₀.fg_iff_finiteType.mpr inferInstance))
  refine ⟨A, hfin, d, le_sup_right, hAW, hd, hv i, ?_, ?_⟩
  · intro j
    refine ⟨⟨r j, hAl _ (Or.inl (Or.inr (Set.mem_range_self j)))⟩, ?_⟩
    change v j = v i * (v j / v i)
    rw [mul_comm, div_mul_cancel₀ _ hd]
  · intro j
    have H : y j ∈ A := hAl _ (Or.inr (Set.mem_range_self j))
    by_cases hj : x j ∈ W
    · exact Or.inl (by simpa [y, hj] using H)
    · exact Or.inr (by simpa [y, hj] using H)

end OMA.PolynomialImageJets

namespace OMA.PolynomialImageJets

open Algebra

/-- A subalgebra containing each coordinate or its inverse has the entire rational function
field as fraction field. -/
theorem isFractionRing_of_variables_or_inverses {k σ F : Type*} [Field k] [Field F]
    [Algebra (MvPolynomial σ k) F] [Algebra k F] [IsScalarTower k (MvPolynomial σ k) F]
    [IsFractionRing (MvPolynomial σ k) F] (A : Subalgebra k F)
    (hx : ∀ i : σ, let x := algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i)
      x ∈ A ∨ x⁻¹ ∈ A) : IsFractionRing A F := by
  let P := MvPolynomial σ k
  let F' := FractionRing A
  let j : F' →ₐ[A] F := IsFractionRing.liftAlgHom (R := A) (g := Algebra.ofId A F)
    (show Function.Injective (Algebra.ofId A F) from Subtype.val_injective)
  have hj (a : A) : j (algebraMap A F' a) = (a : F) := j.commutes a
  let C := j.toRingHom.fieldRange
  have hC (a : A) : (a : F) ∈ C := ⟨algebraMap A F' a, hj a⟩
  have hX (i : σ) : algebraMap P F (MvPolynomial.X i) ∈ C := by
    obtain h | h := hx i
    · exact hC ⟨_, h⟩
    · exact (inv_mem_iff (H := C)).mp (hC ⟨_, h⟩)
  have hPoly (p : P) : algebraMap P F p ∈ C := by
    let f : P →+* C := MvPolynomial.eval₂Hom
      ((algebraMap k F).codRestrict C.toSubring fun c => hC ⟨_, A.algebraMap_mem c⟩)
      (fun i => ⟨_, hX i⟩)
    have he : C.subtype.comp f = algebraMap P F := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, f, MvPolynomial.eval₂Hom_C]
        change algebraMap k F c = algebraMap P F (algebraMap k P c)
        exact IsScalarTower.algebraMap_apply k P F c
      · intro i
        simp [f]
    have h : (C.subtype.comp f) p ∈ C := (f p).property
    rwa [he] at h
  have hsurj : Function.Surjective j := by
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective P z
    exact C.div_mem (hPoly a) (hPoly b)
  exact IsFractionRing.of_algEquiv (AlgEquiv.ofBijective j ⟨j.injective, hsurj⟩)

/-- The nonunits in a dominating valuation subring contract to the given prime. -/
theorem exists_valuation_with_prime_contraction {F : Type*} [Field F] (A : Subring F)
    (P : Ideal A) [P.IsPrime] : ∃ W : ValuationSubring F, A ≤ W.toSubring ∧
      ∀ a : A, (a : F) ∈ W.nonunits ↔ a ∈ P := by
  obtain ⟨W, hW⟩ := (LocalSubring.ofPrime A P).exists_le_valuationSubring
  let S := (LocalSubring.ofPrime A P).toSubring
  let i : S →+* W := Subring.inclusion hW.1
  refine ⟨W, (LocalSubring.le_ofPrime A P).trans hW.1, fun a => ?_⟩
  have he : IsUnit (i (algebraMap A S a)) ↔ IsUnit (algebraMap A S a) :=
    ⟨hW.2.1 _, fun h => h.map i⟩
  change ((i (algebraMap A S a) : W) : F) ∈ W.nonunits ↔ a ∈ P
  rw [W.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, he]
  simpa only [Ideal.mem_primeCompl_iff, not_not] using
    (not_congr (IsLocalization.AtPrime.isUnit_to_map_iff S P a))

/-- A common power of a uniformizer clears all denominators of finitely many coordinates. -/
theorem exists_uniformizer_clear_denominators {V F σ : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field F] [Algebra V F] [IsFractionRing V F] [Finite σ]
    (t : V) (ht : Irreducible t) (x : σ → F) :
    ∃ (b : ℕ) (u : σ → V), ∀ i, algebraMap V F (u i) = (algebraMap V F t)^b * x i := by
  classical
  let _ := Fintype.ofFinite σ
  have h (z : F) : ∃ (n : ℕ) (v : V), algebraMap V F v = (algebraMap V F t)^n * z := by
    obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective V z
    obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero hd) ht
    have ht' : algebraMap V F t ≠ 0 := (map_eq_zero_iff _ (IsFractionRing.injective V F)).not.mpr ht.ne_zero
    have hw' : algebraMap V F (w : V) ≠ 0 := (w.isUnit.map (algebraMap V F)).ne_zero
    have hwi : algebraMap V F (↑(w⁻¹) : V) = (algebraMap V F (w : V))⁻¹ :=
      (Units.coe_map_inv (algebraMap V F).toMonoidHom w).symm.trans (Units.val_inv_eq_inv_val _)
    refine ⟨n, a * (↑(w⁻¹) : V), ?_⟩
    rw [hw, map_mul, map_mul, map_pow, hwi]
    field_simp [ht', hw']
  choose n v hv using fun i => h (x i)
  let b := Finset.univ.sup n
  refine ⟨b, fun i => t^(b-n i) * v i, fun i => ?_⟩
  have hle : n i ≤ b := Finset.le_sup (Finset.mem_univ i)
  rw [map_mul, map_pow, hv, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

end OMA.PolynomialImageJets

namespace OMA.PolynomialImageJets

open Algebra IsLocalRing

/-- A nonzero prime in the output coordinate ring has a DVR model in the input
rational function field whose residue map contracts exactly to that prime. -/
theorem exists_dvr_model {k σ L : Type*} [Field k] [CharZero k] [Finite σ] [Field L]
    [Algebra (MvPolynomial σ k) L] [Algebra k L] [IsScalarTower k (MvPolynomial σ k) L]
    [IsFractionRing (MvPolynomial σ k) L]
    (A₀ : Subalgebra k L) [Algebra.FiniteType k A₀]
    (P₀ : Ideal A₀) [P₀.IsPrime] (hP₀ : P₀ ≠ ⊥) :
    ∃ (A : Subalgebra k L) (_ : Algebra.FiniteType k A),
      let B := integralClosure A L
      ∃ (Q : Ideal B) (hQ : Q.IsPrime) (hle : A₀ ≤ A),
        letI : Q.IsPrime := hQ
        IsFractionRing A L ∧ IsDiscreteValuationRing (Localization Q.primeCompl) ∧
          Q.comap ((algebraMap A B).comp (Subalgebra.inclusion hle).toRingHom) = P₀ := by
  classical
  let P := MvPolynomial σ k
  let F := L
  have : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing k A₀
  obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing P₀
  obtain ⟨W, hW, hcon⟩ := exists_valuation_with_prime_contraction A₀.toSubring P₀
  let v (i : s) : F := ((i : A₀) : F)
  have hv (i : s) : v i ∈ W.nonunits := (hcon i).mpr
    (hs ▸ Ideal.subset_span i.property)
  have hv' : ∃ i : s, v i ≠ 0 := by
    by_contra h
    apply hP₀
    apply le_antisymm ?_ bot_le
    rw [← hs]
    apply Ideal.span_le.mpr
    intro a ha
    apply Ideal.mem_bot.mpr
    have H : v ⟨a, ha⟩ = 0 := by
      by_contra H
      exact h ⟨⟨a, ha⟩, H⟩
    exact Subtype.val_injective H
  let x (i : σ) : F := algebraMap P F (MvPolynomial.X i)
  obtain ⟨A, hfin, d, hle, hAW, hd, hdW, hratio, hx⟩ :=
    exists_finiteType_valuation_chart W A₀ hW v x hv hv'
  have hfrac : IsFractionRing A F := isFractionRing_of_variables_or_inverses A hx
  let B := integralClosure A F
  have : IsFractionRing W.toSubring F := inferInstanceAs (IsFractionRing W F)
  have hIW : IsIntegrallyClosedIn W.toSubring F :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn F).mp (inferInstance : IsIntegrallyClosed W.toSubring)
  have hBW : B.toSubring ≤ W.toSubring := (Subring.integralClosure_le_iff (R := A)).mpr
    (fun a => hAW a.property)
  let f : B →+* W := Subring.inclusion hBW
  let P' := (maximalIdeal W).comap f
  have : P'.IsPrime := Ideal.IsPrime.comap f
  have hdP : algebraMap A B d ∈ P' := W.coe_mem_nonunits_iff.mp hdW
  have hd' : d ≠ 0 := fun h => hd (by rw [h]; rfl)
  obtain ⟨Q, hQ, hdQ, hQP, hV⟩ := exists_normalized_dvr_chart k A F d hd' P' hdP
  let g := (algebraMap A B).comp (Subalgebra.inclusion hle).toRingHom
  refine ⟨A, hfin, Q, hQ, hle, hfrac, hV, ?_⟩
  change Q.comap g = P₀
  apply le_antisymm
  · intro a ha
    exact (hcon a).mp (W.coe_mem_nonunits_iff.mpr (hQP ha))
  · rw [← hs]
    apply Ideal.span_le.mpr
    intro a ha
    obtain ⟨b, hb⟩ := hratio (⟨a, ha⟩ : s)
    have he : Subalgebra.inclusion hle a = d * b := Subtype.val_injective hb
    change algebraMap A B (Subalgebra.inclusion hle a) ∈ Q
    rw [he, map_mul, mul_comm]
    exact Ideal.mul_mem_left Q _ hdQ

end OMA.PolynomialImageJets

namespace OMA.PolynomialImageJets

open Algebra Polynomial IsLocalRing
open scoped Polynomial nonZeroDivisors

/-- Residue fields of finite-type algebras in characteristic zero are formally smooth. -/
private theorem residue_formallySmooth {k B : Type*} [Field k] [CharZero k] [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] (Q : Ideal B) [Q.IsPrime] :
    Algebra.FormallySmooth k Q.ResidueField := by
  have : Algebra.EssFiniteType (B ⧸ Q) Q.ResidueField :=
    .of_isLocalization _ (nonZeroDivisors (B ⧸ Q))
  have : Algebra.EssFiniteType k Q.ResidueField := .comp k (B ⧸ Q) Q.ResidueField
  infer_instance

/-- Use the quotient by a prime as a finite-type model of the residue field for jet descent. -/
private theorem exists_chart_for_residue_jets {k A B σ τ : Type*} [Field k] [CharZero k]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (Q : Ideal B) [Q.IsPrime]
    [Finite σ] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (ρ : A →ₐ[k] Q.ResidueField) (F : τ → MvPolynomial σ k) (D b : ℕ)
    (u : σ → Q.ResidueField[X]) (r : τ → A)
    (hjet : ∀ j, (X : Q.ResidueField[X])^(D*b+1) ∣ homogeneousNumerator (F j) D
      (C.comp (algebraMap k Q.ResidueField)) (X^b) u - X^(D*b)*C (ρ (r j))) :
    ∃ (n : ℕ) (H : (MvPolynomial (Fin n) k)[X]), H ≠ 0 ∧
      IsUnit (AdjoinRoot.mk H H.derivative) ∧
      ∃ (θ : A →ₐ[k] AdjoinRoot H), RingHom.ker θ.toRingHom = RingHom.ker ρ.toRingHom ∧
        IsDomain (AdjoinRoot H) ∧
        ∃ v : σ → (AdjoinRoot H)[X], ∀ j, (X : (AdjoinRoot H)[X])^(D*b+1) ∣
          homogeneousNumerator (F j) D (C.comp (algebraMap k (AdjoinRoot H))) (X^b) v -
            X^(D*b)*C (θ (r j)) :=
  exists_hypersurface_jet_model (S := B ⧸ Q) ρ F D b u r hjet

set_option maxHeartbeats 600000 in
/-- Clearing a common power of a uniformizer gives simultaneous Laurent jets in a DVR. -/
private theorem exists_laurent_jet_for_DVR {k σ τ V L : Type*} [Field k] [Finite σ]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra k V]
    [Field L] [Algebra (MvPolynomial σ k) L] [Algebra k L] [IsScalarTower k (MvPolynomial σ k) L]
    [Algebra V L] [IsScalarTower k V L] [IsFractionRing V L]
    [Algebra.FormallySmooth k (V ⧸ maximalIdeal V)]
    (F : τ → MvPolynomial σ k) (D : ℕ)
    (hD : ∀ j e, e ∈ (F j).support → ∑ i ∈ e.support, e i ≤ D)
    (r : τ → V) (hr : ∀ j, algebraMap V L (r j) = algebraMap (MvPolynomial σ k) L (F j)) :
    ∃ (b : ℕ) (u : σ → (V ⧸ maximalIdeal V)[X]),
      ∀ j, (X : (V ⧸ maximalIdeal V)[X])^(D*b+1) ∣ homogeneousNumerator (F j) D
        (C.comp (algebraMap k (V ⧸ maximalIdeal V))) (X^b) u -
          X^(D*b)*C (Ideal.Quotient.mk (maximalIdeal V) (r j)) := by
  let P := MvPolynomial σ k
  let x (i : σ) : L := algebraMap P L (MvPolynomial.X i)
  have heval (q : P) : q.eval₂ (algebraMap k L) x = algebraMap P L q := by
    have H : MvPolynomial.eval₂Hom (algebraMap k L) x = algebraMap P L := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [MvPolynomial.eval₂Hom_C]
        exact IsScalarTower.algebraMap_apply k P L a
      · intro a
        simp [x]
    exact RingHom.congr_fun H q
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨b, u, hu⟩ := exists_uniformizer_clear_denominators t ht x
  have hF (a : τ) : homogeneousNumerator (F a) D (algebraMap k V) (t^b) u = t^(D*b)*r a := by
    apply IsFractionRing.injective V L
    rw [map_homogeneousNumerator, map_pow, map_mul, map_pow, hr]
    have hVL : (algebraMap V L).comp (algebraMap k V) = algebraMap k L :=
      (IsScalarTower.algebraMap_eq k V L).symm
    rw [hVL]
    simp only [hu]
    rw [homogeneousNumerator_scaling _ _ _ _ _ (hD a), heval, ← pow_mul, mul_comm b D]
  obtain ⟨v, hv⟩ := exists_laurent_jet_of_cleared_identity t ht.ne_zero (maximalIdeal V)
    ht.maximalIdeal_eq F D b u r hF
  exact ⟨b, v, hv⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1300000 in
/-- The nonzero prime of a polynomial image has a finite-type hypersurface chart supporting
simultaneous Laurent jets of all input coordinates. -/
theorem exists_generic_jet_model {k σ τ L : Type*} [Field k] [CharZero k] [Finite σ] [Field L]
    [Algebra (MvPolynomial σ k) L] [Algebra k L] [IsScalarTower k (MvPolynomial σ k) L]
    [IsFractionRing (MvPolynomial σ k) L]
    (F : τ → MvPolynomial σ k) (D : ℕ)
    (hD : ∀ j e, e ∈ (F j).support → ∑ i ∈ e.support, e i ≤ D)
    (A₀ : Subalgebra k L) [Algebra.FiniteType k A₀]
    (r : τ → A₀) (hr : ∀ j, (r j : L) =
      algebraMap (MvPolynomial σ k) _ (F j))
    (P₀ : Ideal A₀) [P₀.IsPrime] (hP₀ : P₀ ≠ ⊥) :
    ∃ (n : ℕ) (H : (MvPolynomial (Fin n) k)[X]), H ≠ 0 ∧
      IsUnit (AdjoinRoot.mk H H.derivative) ∧
      ∃ (θ : A₀ →ₐ[k] AdjoinRoot H), RingHom.ker θ.toRingHom = P₀ ∧
        IsDomain (AdjoinRoot H) ∧
        ∃ (b : ℕ) (v : σ → (AdjoinRoot H)[X]),
          ∀ j, (X : (AdjoinRoot H)[X])^(D*b+1) ∣ homogeneousNumerator (F j) D
            (C.comp (algebraMap k (AdjoinRoot H))) (X^b) v - X^(D*b)*C (θ (r j)) := by
  let P := MvPolynomial σ k
  obtain ⟨A, hA, Q, hQ, hle, hfrac, hDVR, hcontract⟩ := exists_dvr_model (σ := σ) A₀ P₀ hP₀
  let : Q.IsPrime := hQ
  let B := integralClosure A L
  let V := Localization.AtPrime Q
  let : CommRing V := inferInstanceAs (CommRing (Localization Q.primeCompl))
  let : IsDomain V := inferInstanceAs (IsDomain (Localization Q.primeCompl))
  let : IsLocalRing V := inferInstanceAs (IsLocalRing (Localization Q.primeCompl))
  let : IsDiscreteValuationRing V := hDVR
  let M := maximalIdeal V
  have hB : Algebra.FiniteType k B := normalization_finiteType k A L
  let : Algebra B V := inferInstanceAs (Algebra B (Localization Q.primeCompl))
  let : Algebra k V := inferInstanceAs (Algebra k (Localization Q.primeCompl))
  have : IsScalarTower k B V := inferInstanceAs (IsScalarTower k B (Localization Q.primeCompl))
  let i : A₀ →ₐ[k] B := (IsScalarTower.toAlgHom k A B).comp (Subalgebra.inclusion hle)
  let η : A₀ →ₐ[k] V := ⟨(algebraMap B V).comp i.toRingHom, by
    intro c
    change algebraMap B V (i (algebraMap k A₀ c)) = algebraMap k V c
    rw [i.commutes]
    exact (IsScalarTower.algebraMap_apply k B V c).symm⟩
  let res : V →ₐ[k] V ⧸ M := Ideal.Quotient.mkₐ k M
  let ρ : A₀ →ₐ[k] V ⧸ M := res.comp η
  have hρ : RingHom.ker ρ.toRingHom = P₀ := by
    rw [← hcontract]
    ext a
    change ρ a = 0 ↔ i a ∈ Q
    change IsLocalRing.residue V (algebraMap B V (i a)) = 0 ↔ i a ∈ Q
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff V Q]
  let j : V →ₐ[B] L := IsLocalization.liftAlgHom (M := Q.primeCompl) (f := Algebra.ofId B L)
    (fun s => isUnit_iff_ne_zero.mpr (by
      intro he
      have hs : (s.1 : B) = 0 := Subtype.val_injective (show (s.1 : L) = ((0 : B) : L) from he)
      exact s.2 (hs ▸ Ideal.zero_mem Q)))
  let : Algebra V L := j.toRingHom.toAlgebra
  have : IsScalarTower B V L := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  have : IsScalarTower k V L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k B V, ← IsScalarTower.algebraMap_apply B V L,
      IsScalarTower.algebraMap_apply k B L]
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension L L
  have : IsFractionRing V L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.primeCompl V L
  have hη (a : A₀) : algebraMap V L (η a) = (a : L) := by
    change algebraMap V L (algebraMap B V (i a)) = (a : L)
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  have : Algebra.FormallySmooth k (V ⧸ maximalIdeal V) := residue_formallySmooth (k := k) Q
  obtain ⟨b, a, ha⟩ := exists_laurent_jet_for_DVR F D hD (η ∘ r)
    (fun j => (hη (r j)).trans (hr j))
  obtain ⟨n, H, hn, hH, θ, hθ, hdom, v, hv⟩ :=
    exists_chart_for_residue_jets Q ρ F D b a r ha
  exact ⟨n, H, hn, hH, θ, hθ.trans hρ, hdom, b, v, hv⟩

end OMA.PolynomialImageJets

namespace OMA.PolynomialImageJets

open PrimeSpectrum Topology

/-- The generic-point component of a constructible set contains a principal open. -/
theorem exists_basicOpen_of_constructible {R : Type*} [CommRing R] [IsDomain R]
    (S : Set (PrimeSpectrum R)) (hS : IsConstructible S)
    (hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ S) :
    ∃ r : R, r ≠ 0 ∧ ∀ x : PrimeSpectrum R, r ∉ x.asIdeal → x ∈ S := by
  obtain ⟨parts, rfl⟩ := exists_constructibleSetData_iff.mpr hS
  simp only [ConstructibleSetData.toSet, Set.mem_iUnion, BasicConstructibleSetData.toSet,
    Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus] at hgen
  obtain ⟨part, hp, hV, hD⟩ := hgen
  have hzero (i : Fin part.n) : part.g i = 0 := by
    have H := hV (Set.mem_range_self i)
    exact Ideal.mem_bot.mp H
  have hnon : part.f ≠ 0 := by
    intro H
    exact hD (fun z hz => by rw [Set.mem_singleton_iff.mp hz, H]; exact Ideal.zero_mem _)
  refine ⟨part.f, hnon, fun x hx => ?_⟩
  simp only [ConstructibleSetData.toSet, Set.mem_iUnion, BasicConstructibleSetData.toSet,
    Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus]
  refine ⟨part, hp, ?_, ?_⟩
  · rintro y ⟨i, rfl⟩
    rw [hzero]
    exact Ideal.zero_mem _
  · exact fun H => hx (H (Set.mem_singleton _))

private theorem closedPoint_exists {k B : Type*} [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (Q : Ideal B) [Q.IsMaximal] :
    ∃ φ : B →ₐ[k] k, RingHom.ker φ.toRingHom = Q := by
  let E := B ⧸ Q
  let _ : Field E := Ideal.Quotient.field Q
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (show Algebra.FiniteType k B by infer_instance)
  let ψ := (Ideal.Quotient.mkₐ k Q).comp f
  have hψ : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp hf
  have hE : Algebra.IsAlgebraic k E := by
    rw [Algebra.isAlgebraic_iff_isIntegral, ← algebraMap_isIntegral_iff]
    have he : ψ.toRingHom.comp MvPolynomial.C = algebraMap k E := RingHom.ext ψ.commutes
    rw [← he]
    exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing ψ.toRingHom hψ
  let τ : E →ₐ[k] k := IsAlgClosed.lift
  refine ⟨τ.comp (Ideal.Quotient.mkₐ k Q), ?_⟩
  ext x
  change τ (Ideal.Quotient.mk Q x) = 0 ↔ x ∈ Q
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨fun h => τ.injective (h.trans (map_zero τ).symm), fun h => h ▸ map_zero τ⟩

/-- A dominant finite-presentation morphism of affine domains meets all closed points of a principal open. -/
theorem affinePoints_extension_on_principal_open {k A B : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] (θ : A →ₐ[k] B) (hθ : Function.Injective θ)
    (hfp : θ.toRingHom.FinitePresentation) :
    ∃ a : A, a ≠ 0 ∧ ∀ ψ : A →ₐ[k] k, ψ a ≠ 0 →
      ∃ Ψ : B →ₐ[k] k, Ψ.comp θ = ψ := by
  let S := Set.range (PrimeSpectrum.comap θ.toRingHom)
  have hS : IsConstructible S := by
    simpa [S, Set.image_univ] using
      PrimeSpectrum.isConstructible_comap_image hfp (s := Set.univ) IsConstructible.univ
  have hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ S := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ hθ
  obtain ⟨a, ha, hopen⟩ := exists_basicOpen_of_constructible S hS hgen
  refine ⟨a, ha, fun ψ hψ => ?_⟩
  let M := RingHom.ker ψ.toRingHom
  have hM : M.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ.toRingHom
    (fun z => ⟨algebraMap k A z, ψ.commutes z⟩)
  let m : PrimeSpectrum A := ⟨M, hM.isPrime⟩
  obtain ⟨Q, hQ⟩ : m ∈ S := hopen m hψ
  obtain ⟨Q', hQ', hle⟩ := Ideal.exists_le_maximal Q.asIdeal Q.isPrime.ne_top
  have hMQ : M = Q'.comap θ.toRingHom := by
    apply hM.eq_of_le (Ideal.comap_ne_top _ hQ'.ne_top)
    have he : Q.asIdeal.comap θ.toRingHom = M := congrArg PrimeSpectrum.asIdeal hQ
    rw [← he]
    exact Ideal.comap_mono hle
  obtain ⟨Φ, hΦ⟩ := closedPoint_exists (k := k) Q'
  have hker : RingHom.ker (Φ.comp θ).toRingHom = M := by
    rw [hMQ, ← hΦ]
    rfl
  refine ⟨Φ, AlgHom.ext fun x => ?_⟩
  have hm : x - algebraMap k A (ψ x) ∈ M := by
    change ψ.toRingHom (x - algebraMap k A (ψ x)) = 0
    simp
  rw [← hker] at hm
  change (Φ.comp θ) (x - algebraMap k A (ψ x)) = 0 at hm
  rw [map_sub, (Φ.comp θ).commutes, sub_eq_zero] at hm
  exact hm

end OMA.PolynomialImageJets

open MvPolynomial
open scoped Classical

namespace OMA.S_mo_497448

abbrev AffineMap (m : ℕ) := Σ n : ℕ, Fin m → MvPolynomial (Fin n) ℂ

def affineImage {m : ℕ} (F : AffineMap m) : Set (Fin m → ℂ) :=
  Set.range (evaluateMap F.2)

/-- The statement's pointwise closure is the zero set of its vanishing ideal. -/
theorem zariskiClosure_eq_zeroLocus {m : ℕ} (S : Set (Fin m → ℂ)) :
    zariskiClosure S = zeroLocus ℂ (vanishingIdeal ℂ S) := by
  ext x
  rfl

private theorem ideal_le_point {m : ℕ} (S : Set (Fin m → ℂ)) {x : Fin m → ℂ}
    (hx : x ∈ S) :
    vanishingIdeal ℂ S ≤ RingHom.ker (aeval x : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ℂ).toRingHom := by
  intro p hp
  exact (mem_vanishingIdeal_iff.mp hp) x hx

/-- Filling a principal open subset of any minimal component gives strict noetherian progress. -/
theorem affineImage_of_enlarge {m : ℕ} (X : Set (Fin m → ℂ)) (start : AffineMap m)
    (hstart : affineImage start ⊆ X)
    (henlarge : ∀ F : AffineMap m, affineImage start ⊆ affineImage F → affineImage F ⊆ X →
      ∀ P ∈ (vanishingIdeal ℂ (X \ affineImage F)).minimalPrimes,
      ∃ G : AffineMap m, affineImage F ⊆ affineImage G ∧ affineImage G ⊆ X ∧
        ∃ a : MvPolynomial (Fin m) ℂ, a ∉ P ∧
          ∀ x ∈ zeroLocus ℂ P, aeval x a ≠ 0 → x ∈ affineImage G) :
    ∃ G : AffineMap m, affineImage G = X := by
  let ν (F : AffineMap m) := vanishingIdeal ℂ (X \ affineImage F)
  let C : Set (Ideal (MvPolynomial (Fin m) ℂ)) :=
    {I | ∃ F : AffineMap m, affineImage start ⊆ affineImage F ∧ affineImage F ⊆ X ∧ ν F = I}
  obtain ⟨I, ⟨F, hstartF, hF, rfl⟩, hmax⟩ :=
    wellFounded_gt.has_min C ⟨ν start, start, Set.Subset.rfl, hstart, rfl⟩
  by_cases hFX : X ⊆ affineImage F
  · exact ⟨F, Set.Subset.antisymm hF hFX⟩
  obtain ⟨x, hx, hxF⟩ : ∃ x ∈ X, x ∉ affineImage F := by simpa [Set.subset_def] using hFX
  let K (y : Fin m → ℂ) := RingHom.ker (aeval y : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ℂ).toRingHom
  have hK (y : Fin m → ℂ) : (K y).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, hP, _⟩ := Ideal.exists_minimalPrimes_le (ideal_le_point (X \ affineImage F) ⟨hx, hxF⟩)
  obtain ⟨G, hFG, hG, a, ha, hopen⟩ := henlarge F hstartF hF P hP
  have hPrime : P.IsPrime := hP.isPrime
  let others := ((ν F).finite_minimalPrimes_of_isNoetherianRing.toFinset).erase P
  have hother (Q : Ideal (MvPolynomial (Fin m) ℂ)) (hQ : Q ∈ others) :
      ∃ b ∈ Q, b ∉ P := by
    have H := Finset.mem_erase.mp hQ
    have hQ' : Q ∈ (ν F).minimalPrimes := (Set.Finite.mem_toFinset _).mp H.2
    have hnle : ¬ Q ≤ P := fun Hle => H.1 (le_antisymm Hle (hP.2 hQ'.1 Hle))
    simpa [SetLike.le_def] using hnle
  let v (Q : Ideal (MvPolynomial (Fin m) ℂ)) := if hQ : Q ∈ others then (hother Q hQ).choose else 1
  have hv (Q : Ideal (MvPolynomial (Fin m) ℂ)) (hQ : Q ∈ others) : v Q ∈ Q ∧ v Q ∉ P := by
    simpa [v, hQ] using (hother Q hQ).choose_spec
  let b := ∏ Q ∈ others, v Q
  have hb : b ∉ P := by
    simp only [b, Ideal.IsPrime.prod_mem_iff, not_exists, not_and]
    exact fun Q hQ => (hv Q hQ).2
  have hbQ (Q : Ideal (MvPolynomial (Fin m) ℂ)) (hQ : Q ∈ others) : b ∈ Q := by
    unfold b
    rw [← Finset.mul_prod_erase _ _ hQ]
    exact Q.mul_mem_right _ (hv Q hQ).1
  have hnew : a*b ∈ ν G := by
    apply mem_vanishingIdeal_iff.mpr
    intro y hy
    have hyold : y ∈ X \ affineImage F := ⟨hy.1, fun h => hy.2 (hFG h)⟩
    obtain ⟨Q, hQ, hQK⟩ := Ideal.exists_minimalPrimes_le (ideal_le_point _ hyold)
    by_cases hQP : Q = P
    · subst Q
      have hyP : y ∈ zeroLocus ℂ P := hQK
      have hz : aeval y a = 0 := by
        by_contra hz
        exact hy.2 (hopen y hyP hz)
      rw [map_mul, hz, zero_mul]
    · have hQ' : Q ∈ others := Finset.mem_erase.mpr ⟨hQP, (Set.Finite.mem_toFinset _).mpr hQ⟩
      have hz : aeval y b = 0 := hQK (hbQ Q hQ')
      rw [map_mul, hz, mul_zero]
  have hold : a*b ∉ ν F := fun hab => (hPrime.mem_or_mem (hP.le hab)).elim ha hb
  have hlt : ν F < ν G := lt_of_le_not_ge
    (vanishingIdeal_anti_mono (fun _ hy => ⟨hy.1, fun h => hy.2 (hFG h)⟩))
    (fun h => hold (h hnew))
  exact (hmax _ ⟨G, hstartF.trans hFG, hG, rfl⟩ hlt).elim

end OMA.S_mo_497448

namespace OMA.S_mo_497448

open OMA.PolynomialImageJets
open scoped Polynomial

private theorem eval_substitution {α β : Type*} (u : α → ℂ)
    (F : β → MvPolynomial α ℂ) (p : MvPolynomial β ℂ) :
    MvPolynomial.eval u (MvPolynomial.aeval F p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval u (F i)) p :=
  MvPolynomial.comp_aeval_apply F (MvPolynomial.aeval u) p

private theorem affineImage_for_finite_index {σ : Type*} [Fintype σ] {m : ℕ}
    (q : Fin m → MvPolynomial σ ℂ) : ∃ G : AffineMap m,
      affineImage G = Set.range (fun u : σ → ℂ => fun j => MvPolynomial.eval u (q j)) := by
  let n := Fintype.card σ
  let e : σ ≃ Fin n := Fintype.equivFin σ
  refine ⟨⟨n, fun j => MvPolynomial.rename e (q j)⟩, ?_⟩
  change Set.range (fun u : Fin n → ℂ => fun j => MvPolynomial.eval u (MvPolynomial.rename e (q j))) = _
  ext z
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u ∘ e, ?_⟩
    rw [← hu]
    exact funext fun j => (MvPolynomial.eval_rename e u (q j)).symm
  · rintro ⟨u, hu⟩
    refine ⟨u ∘ e.symm, ?_⟩
    rw [← hu]
    funext j
    change MvPolynomial.eval (u ∘ e.symm) (MvPolynomial.rename e (q j)) = _
    rw [MvPolynomial.eval_rename]
    simp [Function.comp_def]

set_option maxHeartbeats 900000 in
/-- The patch covers the chart's points and retains the original affine image. -/
theorem exists_enlargement_from_jet {m s : ℕ} (F : AffineMap m)
    (H : (MvPolynomial (Fin s) ℂ)[X]) (hn : H ≠ 0)
    (hH : IsUnit (AdjoinRoot.mk H H.derivative)) (D b : ℕ)
    (hD : ∀ j e, e ∈ (F.2 j).support → ∑ i ∈ e.support, e i ≤ D)
    (v : Fin F.1 → (AdjoinRoot H)[X]) (p : Fin m → AdjoinRoot H)
    (hjet : ∀ j, (Polynomial.X : (AdjoinRoot H)[X])^(D*b+1) ∣ homogeneousNumerator (F.2 j) D
      (Polynomial.C.comp (algebraMap ℂ (AdjoinRoot H))) (Polynomial.X^b) v -
        Polynomial.X^(D*b)*Polynomial.C (p j)) :
    ∃ G : AffineMap m, affineImage F ⊆ affineImage G ∧
      affineImage G ⊆ zariskiClosure (affineImage F) ∧
      ∀ ψ : AdjoinRoot H →ₐ[ℂ] ℂ, (fun j => ψ (p j)) ∈ affineImage G := by
  classical
  let R := MvPolynomial (Fin s) ℂ
  let N := D*b+1
  obtain ⟨x, g, hg⟩ := affineJetPatch H hH (algebraMap ℂ R) F.2 D b v p hjet
  let β := Option (Fin s)
  let σ := β ⊕ Fin F.1
  let S := MvPolynomial σ ℂ
  let e := MvPolynomial.optionEquivLeft ℂ (Fin s)
  let i : R[X] →ₐ[ℂ] S := (MvPolynomial.rename Sum.inl).comp e.symm.toAlgHom
  let h := i H
  have h0 : h ≠ 0 := by
    have hinj : Function.Injective i := (MvPolynomial.rename_injective _ Sum.inl_injective).comp
      e.symm.injective
    exact fun hz => hn (hinj (hz.trans (map_zero i).symm))
  let y (j : Fin F.1) : S := MvPolynomial.X (Sum.inr j)
  have hi : i.toRingHom.comp (Polynomial.C.comp (algebraMap ℂ R)) = algebraMap ℂ S :=
    RingHom.ext fun c => i.commutes c
  have hg' (j : Fin m) : h^(D*b)*i (g j) = homogeneousNumerator (F.2 j) D (algebraMap ℂ S)
      (h^b) (fun a => i (x a)) := by
    have H' := congrArg i.toRingHom (hg j).1
    rwa [map_mul, map_pow, map_homogeneousNumerator, hi, map_pow] at H'
  choose w hw using fun j => affineJetPatch_addMultiple (F.2 j) (algebraMap ℂ S) h D b
    (fun a => i (x a)) y (i (g j)) (hg' j)
  let q (j : Fin m) : S := i (g j) + h*w j
  obtain ⟨G', hG'⟩ := affineImage_for_finite_index q
  have hnonzero (u : σ → ℂ) (hu : MvPolynomial.eval u h ≠ 0) :
      let c := MvPolynomial.eval u h
      let a (j : Fin F.1) := (MvPolynomial.eval u (i (x j)) + c^N * u (Sum.inr j)) / c^b
      ∀ j, MvPolynomial.eval u (q j) = MvPolynomial.eval a (F.2 j) := by
    intro c a j
    let f := MvPolynomial.eval u
    have hφ : f.comp (algebraMap ℂ S) = RingHom.id ℂ := RingHom.ext fun r => MvPolynomial.eval_C r
    have he := congrArg f (hw j)
    rw [map_mul, map_pow, map_homogeneousNumerator, hφ, map_pow] at he
    change c^(D*b) * f (q j) = homogeneousNumerator (F.2 j) D (RingHom.id ℂ) (c^b)
      (fun i₀ => f (i (x i₀) + h^N * y i₀)) at he
    have ha (j : Fin F.1) : f (i (x j) + h^N*y j) = c^b*a j := by
      change f (i (x j) + h^N*y j) = c^b * ((f (i (x j)) + c^N * u (Sum.inr j)) / c^b)
      rw [map_add, map_mul, map_pow, MvPolynomial.eval_X, mul_comm (c^b), div_mul_cancel₀ _ (pow_ne_zero _ hu)]
    simp only [ha] at he
    rw [homogeneousNumerator_scaling _ _ _ _ _ (hD j), ← pow_mul, mul_comm b D] at he
    exact (mul_left_cancel₀ (pow_ne_zero (D*b) hu) he)
  have hpoint : ∃ t : β → ℂ, MvPolynomial.eval t (e.symm H) ≠ 0 := by
    by_contra! hbad
    apply hn
    apply e.symm.injective
    rw [map_zero]
    exact MvPolynomial.funext fun t => by simpa using hbad t
  have heval (a : β → ℂ) (b' : Fin F.1 → ℂ) (z : R[X]) :
      MvPolynomial.eval (Sum.elim a b' : σ → ℂ) (i z) = MvPolynomial.eval a (e.symm z) := by
    change MvPolynomial.eval (Sum.elim a b') (MvPolynomial.rename Sum.inl (e.symm z)) = _
    rw [MvPolynomial.eval_rename]
    rfl
  refine ⟨G', ?_, ?_, ?_⟩
  · rw [hG']
    rintro z ⟨a, rfl⟩
    obtain ⟨t, ht⟩ := hpoint
    let c := MvPolynomial.eval t (e.symm H)
    let b' (j : Fin F.1) := (c^b*a j - MvPolynomial.eval t (e.symm (x j))) / c^N
    let u : σ → ℂ := Sum.elim t b'
    have hu : MvPolynomial.eval u h = c := heval t b' H
    have huc : MvPolynomial.eval u h ≠ 0 := fun hzero => ht (hu.symm.trans hzero)
    have hb (j : Fin F.1) :
        (MvPolynomial.eval u (i (x j)) + (MvPolynomial.eval u h)^N * u (Sum.inr j)) /
          (MvPolynomial.eval u h)^b = a j := by
      rw [hu, heval t b']
      change (MvPolynomial.eval t (e.symm (x j)) + c^N *
        ((c^b*a j - MvPolynomial.eval t (e.symm (x j))) / c^N)) / c^b = a j
      rw [mul_comm (c^N), div_mul_cancel₀ _ (pow_ne_zero _ ht), add_sub_cancel, mul_comm (c^b),
        mul_div_cancel_right₀ _ (pow_ne_zero _ ht)]
    refine ⟨u, funext fun j => ?_⟩
    change MvPolynomial.eval u (q j) = MvPolynomial.eval a (F.2 j)
    simpa only [hb] using hnonzero u huc j
  · rw [hG']
    rintro z ⟨u, rfl⟩ q₀ hq₀
    have he : h * MvPolynomial.aeval q q₀ = 0 := by
      apply MvPolynomial.funext
      intro a
      rw [map_mul, map_zero]
      by_cases ha : MvPolynomial.eval a h = 0
      · rw [ha, zero_mul]
      · let c := MvPolynomial.eval a h
        let t (j : Fin F.1) := (MvPolynomial.eval a (i (x j)) + c^N * a (Sum.inr j)) / c^b
        have H' (j : Fin m) : MvPolynomial.eval a (q j) = evaluateMap F.2 t j := hnonzero a ha j
        have hp : MvPolynomial.eval a (MvPolynomial.aeval q q₀) = 0 := by
          rw [eval_substitution]
          simpa only [H'] using hq₀ _ ⟨t, rfl⟩
        rw [hp, mul_zero]
    have hq : MvPolynomial.aeval q q₀ = 0 := (mul_eq_zero.mp he).resolve_left h0
    rw [← eval_substitution, hq, map_zero]
  · intro ψ
    rw [hG']
    let evalH := ψ.comp ((AdjoinRoot.mkₐ H).restrictScalars ℂ)
    let t (j : β) := evalH (e (MvPolynomial.X j))
    have ht : (MvPolynomial.aeval t).comp e.symm.toAlgHom = evalH := by
      have H' : MvPolynomial.aeval t = evalH.comp e.toAlgHom := by
        apply MvPolynomial.algHom_ext
        intro j
        simp [t]
      rw [H']
      exact AlgHom.ext fun z => congrArg evalH (e.apply_symm_apply z)
    let u : σ → ℂ := Sum.elim t (fun _ => 0)
    have hu (z : R[X]) : MvPolynomial.eval u (i z) = evalH z := by
      rw [heval t (fun _ => 0)]
      exact AlgHom.congr_fun ht z
    have hzero : MvPolynomial.eval u h = 0 := by
      rw [show MvPolynomial.eval u h = evalH H from hu H]
      change ψ (AdjoinRoot.mk H H) = 0
      rw [AdjoinRoot.mk_self, map_zero]
    refine ⟨u, funext fun j => ?_⟩
    change MvPolynomial.eval u (i (g j) + h*w j) = _
    rw [map_add, map_mul, hzero, zero_mul, add_zero, hu]
    change ψ (AdjoinRoot.mk H (g j)) = _
    rw [(hg j).2]

end OMA.S_mo_497448

namespace OMA.S_mo_497448

open OMA.PolynomialImageJets
open scoped Classical

/-- A map of coordinate rings with prime kernel gives all points of a principal open of the
associated irreducible closed subset. -/
private theorem principal_open_of_kernel {m : ℕ} {B : Type*} [CommRing B] [IsDomain B]
    [Algebra ℂ B] [Algebra.FiniteType ℂ B] (P : Ideal (MvPolynomial (Fin m) ℂ)) [P.IsPrime]
    (θ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B) (hθ : RingHom.ker θ.toRingHom = P) :
    ∃ a : MvPolynomial (Fin m) ℂ, a ∉ P ∧ ∀ x ∈ MvPolynomial.zeroLocus ℂ P,
      MvPolynomial.aeval x a ≠ 0 → ∃ ψ : B →ₐ[ℂ] ℂ,
        ∀ j, ψ (θ (MvPolynomial.X j)) = x j := by
  let A := MvPolynomial (Fin m) ℂ ⧸ P
  let h0 (a) (ha : a ∈ P) : θ a = 0 := by
    change a ∈ RingHom.ker θ.toRingHom
    rwa [hθ]
  let Φ : A →ₐ[ℂ] B := Ideal.Quotient.liftₐ P θ h0
  have hΦ : Function.Injective Φ := RingHom.lift_injective_of_ker_le_ideal _ h0 hθ.le
  have hft : Φ.FiniteType := AlgHom.FiniteType.of_comp_finiteType
    (f := Algebra.ofId ℂ A) (by
      rw [show Φ.comp (Algebra.ofId ℂ A) = Algebra.ofId ℂ B from AlgHom.ext Φ.commutes]
      change (algebraMap ℂ B).FiniteType
      exact RingHom.finiteType_algebraMap.mpr inferInstance)
  have hfp : Φ.toRingHom.FinitePresentation := AlgHom.FinitePresentation.of_finiteType.mp hft
  obtain ⟨a, ha, hlift⟩ := affinePoints_extension_on_principal_open Φ hΦ hfp
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨a₀, fun h => ha (ha₀ ▸ Ideal.Quotient.eq_zero_iff_mem.mpr h), ?_⟩
  intro x hx hxa
  let Ψ : A →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ P (MvPolynomial.aeval x) (fun p hp => hx p hp)
  have hΨ : Ψ a ≠ 0 := by
    rw [← ha₀]
    exact hxa
  obtain ⟨ψ, hψ⟩ := hlift Ψ hΨ
  refine ⟨ψ, fun j => ?_⟩
  have hg := AlgHom.congr_fun hψ (Ideal.Quotient.mk P (MvPolynomial.X j))
  change ψ (θ (MvPolynomial.X j)) = MvPolynomial.aeval x (MvPolynomial.X j) at hg
  rwa [MvPolynomial.aeval_X] at hg

set_option maxHeartbeats 900000 in
/-- Enlarge a map along a principal open of one irreducible component of its omission. -/
private theorem enlarge_affine_image {m : ℕ} (start F : AffineMap m)
    (hstartF : affineImage start ⊆ affineImage F)
    (hF : affineImage F ⊆ zariskiClosure (affineImage start))
    (P : Ideal (MvPolynomial (Fin m) ℂ))
    (hP : P ∈ (MvPolynomial.vanishingIdeal ℂ (zariskiClosure (affineImage start) \
      affineImage F)).minimalPrimes) :
    ∃ G : AffineMap m, affineImage F ⊆ affineImage G ∧
      affineImage G ⊆ zariskiClosure (affineImage start) ∧
      ∃ a : MvPolynomial (Fin m) ℂ, a ∉ P ∧ ∀ x ∈ MvPolynomial.zeroLocus ℂ P,
        MvPolynomial.aeval x a ≠ 0 → x ∈ affineImage G := by
  have : P.IsPrime := hP.isPrime
  let R := MvPolynomial (Fin F.1) ℂ
  let U := MvPolynomial (Fin m) ℂ
  let L := FractionRing R
  let f₀ : U →ₐ[ℂ] R := MvPolynomial.aeval F.2
  let f : U →ₐ[ℂ] L := (IsScalarTower.toAlgHom ℂ R L).comp f₀
  let A := f.range
  let g : U →ₐ[ℂ] A := f.rangeRestrict
  have hgs : Function.Surjective g := f.rangeRestrict_surjective
  have hA : Algebra.FiniteType ℂ A := Algebra.FiniteType.of_surjective g hgs
  have hk : RingHom.ker g.toRingHom = RingHom.ker f₀.toRingHom := by
    ext q
    change g q = 0 ↔ f₀ q = 0
    constructor
    · intro h
      apply IsFractionRing.injective R L
      change (g q : L) = algebraMap R L 0
      rw [h, map_zero]
      rfl
    · intro h
      apply Subtype.val_injective
      change algebraMap R L (f₀ q) = 0
      rw [h, map_zero]
  have hker : RingHom.ker g.toRingHom ≤ P := by
    rw [hk]
    intro q hq
    apply hP.le
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro z hz
    apply hz.1 q
    intro y hy
    obtain ⟨t, rfl⟩ := hstartF hy
    change f₀ q = 0 at hq
    have H := congrArg (MvPolynomial.eval t) hq
    rwa [map_zero, eval_substitution] at H
  let P₀ : Ideal A := P.map g.toRingHom
  have hP₀ : P₀.IsPrime := Ideal.map_isPrime_of_surjective hgs hker
  have hpcomap : P₀.comap g.toRingHom = P := by
    change (P.map g.toRingHom).comap g.toRingHom = P
    rw [Ideal.comap_map_of_surjective' g.toRingHom hgs P, sup_eq_left.mpr hker]
  by_cases hp : P₀ = ⊥
  · have H : RingHom.ker f₀.toRingHom = P := by
      rw [← hk, ← hpcomap, hp, RingHom.ker_eq_comap_bot]
    obtain ⟨a, ha, hopen⟩ := principal_open_of_kernel P f₀ H
    refine ⟨F, Set.Subset.rfl, hF, a, ha, fun z hz hza => ?_⟩
    obtain ⟨ψ, hψ⟩ := hopen z hz hza
    refine ⟨fun i => ψ (MvPolynomial.X i), funext fun j => ?_⟩
    change MvPolynomial.aeval (ψ ∘ MvPolynomial.X) (F.2 j) = z j
    rw [← MvPolynomial.aeval_unique ψ]
    simpa [f₀] using hψ j
  let D := Finset.univ.sup fun j => (F.2 j).totalDegree
  have hD (j e) (he : e ∈ (F.2 j).support) : ∑ i ∈ e.support, e i ≤ D :=
    (MvPolynomial.le_totalDegree he).trans
      (Finset.le_sup (f := fun a : Fin m => (F.2 a).totalDegree) (Finset.mem_univ j))
  let r (j : Fin m) : A := g (MvPolynomial.X j)
  have hr (j : Fin m) : (r j : L) = algebraMap R L (F.2 j) := by
    change algebraMap R L (f₀ (MvPolynomial.X j)) = _
    rw [MvPolynomial.aeval_X]
  obtain ⟨s, H, hn, hH, θ, hθ, hdom, b, v, hv⟩ :=
    exists_generic_jet_model F.2 D hD A r hr P₀ hp
  obtain ⟨G, hFG, hG, hchart⟩ := exists_enlargement_from_jet F H hn hH D b hD v (θ ∘ r) hv
  let q := θ.comp g
  have hq : RingHom.ker q.toRingHom = P := by
    rw [← hpcomap, ← hθ]
    rfl
  obtain ⟨a, ha, hopen⟩ := principal_open_of_kernel P q hq
  refine ⟨G, hFG, fun z hz p hp => hG hz p (fun y hy => hF hy p hp), a, ha, ?_⟩
  intro z hz hza
  obtain ⟨ψ, hψ⟩ := hopen z hz hza
  have hpoint : (fun j => ψ (θ (r j))) = z := funext hψ
  rw [← hpoint]
  exact hchart ψ

end OMA.S_mo_497448

open OMA.S_mo_497448

/-- The enlarged images stabilize by noetherian induction. -/
theorem OMA.solution : type_of% @OMA.S_mo_497448.main := by
  intro m n p
  let start : AffineMap m := ⟨n, p⟩
  let X := zariskiClosure (affineImage start)
  have hstart : affineImage start ⊆ X := fun y hy _ h => h y hy
  obtain ⟨G, hG⟩ := affineImage_of_enlarge X start hstart (enlarge_affine_image start)
  exact ⟨G.1, G.2, hG⟩
