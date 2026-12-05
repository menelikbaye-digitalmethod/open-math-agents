import OMAStatements.S_oeis_a375729
import Mathlib

open scoped BigOperators
open Polynomial Module Submodule LinearMap FiniteField Function OMA.S_oeis_a375729

namespace OMA.KNormal

-- Regard the vector space as a polynomial module with X acting by T.
section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

private noncomputable def orbitMap (T : Module.End F V) (x : V) : F[X] →ₗ[F] V :=
  (AEval'.of T).symm.toLinearMap ∘ₗ
    (toSpanSingleton F[X] (AEval' T) (AEval'.of T x)).restrictScalars F

private theorem orbitMap_monomial (T : Module.End F V) (x : V) (c : F) (i : ℕ) :
    orbitMap T x (C c * X ^ i) = c • (T ^ i) x := by
  rw [← smul_eq_C_mul, LinearMap.map_smul]
  congr 1
  change (AEval'.of T).symm ((X ^ i : F[X]) • AEval'.of T x) = _
  rw [AEval'.X_pow_smul_of, LinearEquiv.symm_apply_apply, Module.End.smul_def]

private theorem smul_zero_iff (T : Module.End F V) (x : V) (p : F[X]) :
    p • AEval'.of T x = 0 ↔ orbitMap T x p = 0 := by
  change _ ↔ (AEval'.of T).symm (p • AEval'.of T x) = 0
  rw [← map_zero (AEval'.of T).symm, (AEval'.of T).symm.injective.eq_iff]

private theorem orbitMap_word (T : Module.End F V) (θ : V) {n : ℕ}
    (b : Basis (Fin n) F V) (hb : ∀ i : Fin n, b i = (T ^ (i : ℕ)) θ)
    (w : Fin n → F) : orbitMap T θ (polyOfWord w) = normalElemOfWord b w := by
  simp only [polyOfWord, normalElemOfWord, map_sum, orbitMap_monomial, hb]

private theorem orbitMap_dvd (T : Module.End F V) (θ : V) {n : ℕ} (hn : 0 < n)
    (hT : T ^ n = 1) (b : Basis (Fin n) F V)
    (hb : ∀ i : Fin n, b i = (T ^ (i : ℕ)) θ) (p : F[X]) :
    p • AEval'.of T θ = 0 ↔ X ^ n - 1 ∣ p := by
  let f : F[X] := X ^ n - 1
  have hf : f.Monic := monic_X_pow_sub_C (1 : F) hn.ne'
  have hdeg : f.natDegree = n := natDegree_X_pow_sub_C
  have hfθ : f • AEval'.of T θ = 0 := by
    change ((X ^ n - 1 : F[X]) • AEval'.of T θ) = 0
    rw [sub_smul, one_smul, AEval'.X_pow_smul_of, hT, one_smul, sub_self]
  change _ ↔ f ∣ p
  constructor
  · intro hp
    -- A remainder of degree less than n gives coordinates in the basis b.
    have hr : (p %ₘ f) • AEval'.of T θ = 0 := by
      have he := congrArg (fun q : F[X] => q • AEval'.of T θ) (modByMonic_add_div p f)
      rwa [add_smul, mul_comm f, mul_smul, hfθ, smul_zero, add_zero, hp] at he
    have hlt : (p %ₘ f).natDegree < n := by
      rw [← hdeg]
      exact natDegree_modByMonic_lt p hf (fun he => by simp [he] at hdeg; omega)
    let w : Fin n → F := fun i => (p %ₘ f).coeff i
    have hword : polyOfWord w = p %ₘ f := by
      change (∑ i : Fin n, C ((p %ₘ f).coeff i) * X ^ (i : ℕ)) = p %ₘ f
      rw [Fin.sum_univ_eq_sum_range (fun i => C ((p %ₘ f).coeff i) * X ^ i)]
      exact ((p %ₘ f).as_sum_range_C_mul_X_pow' hlt).symm
    have hz : normalElemOfWord b w = 0 := by
      rw [← orbitMap_word T θ b hb, hword]
      exact (smul_zero_iff T θ _).mp hr
    have hw : w = 0 := (b.equivFun.symm.injective) (by
      rw [Basis.equivFun_symm_apply, map_zero]
      exact hz)
    exact (modByMonic_eq_zero_iff_dvd hf).mp (by rw [← hword]; simp [polyOfWord, hw])
  · rintro ⟨q, rfl⟩
    rw [mul_comm, mul_smul, hfθ, smul_zero]

variable [DecidableEq F]

private theorem cancel_gcd (a f : F[X]) (hf : f ≠ 0) :
    ∃ h : F[X], f = EuclideanDomain.gcd a f * h ∧ ∀ p, f ∣ p * a ↔ h ∣ p := by
  let g := EuclideanDomain.gcd a f
  obtain ⟨h, he : f = g * h⟩ := EuclideanDomain.gcd_dvd_right a f
  have hg : g ≠ 0 := by
    intro hg
    apply hf
    simp [he, hg]
  refine ⟨h, he, fun p => ?_⟩
  constructor
  · intro hp
    have hh : f ∣ p * g := by
      change f ∣ p * EuclideanDomain.gcd a f
      rw [EuclideanDomain.gcd_eq_gcd_ab, mul_add, ← mul_assoc, ← mul_assoc]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_left (dvd_mul_left f p) _)
    rw [he, mul_comm p g] at hh
    exact (mul_dvd_mul_iff_left hg).mp hh
  · obtain ⟨a', ha : a = g * a'⟩ := EuclideanDomain.gcd_dvd_left a f
    rintro ⟨p', rfl⟩
    rw [he, ha]
    exact ⟨p' * a', by ring⟩

private theorem orbit_dimension (T : Module.End F V) (θ : V) {n : ℕ} (hn : 0 < n)
    (hT : T ^ n = 1) (b : Basis (Fin n) F V)
    (hb : ∀ i : Fin n, b i = (T ^ (i : ℕ)) θ) (w : Fin n → F) :
    Module.finrank F (Submodule.span F (Set.range fun i : ℕ => (T ^ i) (normalElemOfWord b w))) +
        (EuclideanDomain.gcd (polyOfWord w) (X ^ n - 1)).natDegree = n := by
  let a := polyOfWord w
  let f : F[X] := X ^ n - 1
  let x := normalElemOfWord b w
  let g := EuclideanDomain.gcd a f
  have hf : f ≠ 0 := (monic_X_pow_sub_C (1 : F) hn.ne').ne_zero
  obtain ⟨h, he : f = g * h, hdvd⟩ := cancel_gcd a f hf
  have hx : AEval'.of T x = a • AEval'.of T θ := by
    apply (AEval'.of T).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (orbitMap_word T θ b hb w).symm
  let L := orbitMap T x
  have hker : LinearMap.ker L = (Ideal.span ({h} : Set F[X])).restrictScalars F := by
    ext p
    change L p = 0 ↔ p ∈ Ideal.span ({h} : Set F[X])
    rw [Ideal.mem_span_singleton, ← hdvd p, ← orbitMap_dvd T θ hn hT b hb,
      mul_smul, ← hx, smul_zero_iff]
  have hrange : LinearMap.range L = Submodule.span F (Set.range fun i : ℕ => (T ^ i) x) := by
    apply le_antisymm
    · rintro y ⟨p, rfl⟩
      rw [p.as_sum_range_C_mul_X_pow, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [orbitMap_monomial]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro y ⟨i, rfl⟩
      refine ⟨C 1 * X ^ i, ?_⟩
      rw [orbitMap_monomial, one_smul]
  have hdim : Module.finrank F (LinearMap.range L) = h.natDegree := by
    rw [← L.quotKerEquivRange.finrank_eq, hker]
    exact finrank_quotient_span_eq_natDegree
  change Module.finrank F (Submodule.span F (Set.range fun i : ℕ => (T ^ i) x)) +
      g.natDegree = n
  rw [← hrange, hdim, add_comm, ← natDegree_mul (left_ne_zero_of_mul (he ▸ hf))
    (right_ne_zero_of_mul (he ▸ hf)), ← he]
  exact natDegree_X_pow_sub_C

end

section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

private noncomputable def frob : E ≃ₐ[F] E := frobeniusAlgEquivOfAlgebraic F E

private theorem frob_period {n : ℕ} (hd : Module.finrank F E = n) (x : E) :
    IsPeriodicPt (frob (F := F) (E := E)) n x := by
  have h := pow_orderOf_eq_one (frob (F := F) (E := E))
  rw [frob, orderOf_frobeniusAlgEquivOfAlgebraic, hd] at h
  change (⇑(frob (F := F) (E := E)))^[n] x = x
  rw [← AlgEquiv.coe_pow]
  exact congrArg (fun e : E ≃ₐ[F] E => e x) h

private theorem minpoly_orbit (x : E) :
    {y : E | aeval y (minpoly F x) = 0} =
      Set.range (fun i : ℕ => (⇑(frob (F := F) (E := E)))^[i] x) := by
  ext y
  change aeval y (minpoly F x) = 0 ↔ _
  constructor
  · intro hy
    have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
    obtain ⟨σ, hσ⟩ := (isConjRoot_of_aeval_eq_zero hi hy).symm.exists_algEquiv
    obtain ⟨i, rfl⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow F E).surjective σ
    refine ⟨i, ?_⟩
    change (⇑(frob (F := F) (E := E)))^[i.1] x = y
    rw [← AlgEquiv.coe_pow]
    exact hσ
  · rintro ⟨i, rfl⟩
    change aeval ((⇑(frob (F := F) (E := E)))^[i] x) (minpoly F x) = 0
    rw [← AlgEquiv.coe_pow, aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem degree_period (x : E) :
    (minpoly F x).natDegree = minimalPeriod (frob (F := F) (E := E)) x := by
  let σ : E ≃ₐ[F] E := frob
  let d := minimalPeriod σ x
  -- The distinct iterates before the first return enumerate the roots.
  have hnd : 0 < d := (frob_period (F := F) rfl x).minimalPeriod_pos Module.finrank_pos
  have hr : (minpoly F x).rootSet E = Set.range (fun i : Fin d => (⇑σ)^[i.1] x) := by
    rw [show (minpoly F x).rootSet E = {y : E | aeval y (minpoly F x) = 0} by
      ext y
      exact mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))]
    rw [minpoly_orbit]
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i % d, Nat.mod_lt _ hnd⟩, iterate_mod_minimalPeriod_eq⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  have hinj : Injective (fun i : Fin d => (⇑σ)^[i.1] x) := fun i j hij =>
    Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij)
  have hc := Fintype.card_congr ((Equiv.ofInjective _ hinj).trans (Equiv.setCongr hr.symm))
  rw [Fintype.card_fin] at hc
  exact (card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable F x)
    (Normal.splits inferInstance x)).symm.trans hc.symm

private theorem basis_shift {n : ℕ} (hn : 0 < n) (hd : Module.finrank F E = n)
    (θ : E) (b : Basis (Fin n) F E)
    (hb : ∀ i : Fin n, b i = θ ^ (Fintype.card F ^ (i : ℕ)))
    (w : Fin n → F) (d : ℕ) :
    IsPeriodicPt (frob (F := F) (E := E)) d (normalElemOfWord b w) ↔
      ∀ i : Fin n, w ⟨(i.1 + d) % n, Nat.mod_lt _ hn⟩ = w i := by
  let σ : E ≃ₐ[F] E := frob
  let : NeZero n := ⟨hn.ne'⟩
  let j : Fin n := ⟨d % n, Nat.mod_lt _ hn⟩
  let e : Equiv.Perm (Fin n) := Equiv.addRight j
  have he (i : Fin n) : e i = ⟨(i.1 + d) % n, Nat.mod_lt _ hn⟩ := by
    apply Fin.ext
    change (i + j).val = (i.1 + d) % n
    simp only [Fin.add_def, j, Nat.add_mod_mod]
  have hb' (i : Fin n) : b i = (⇑σ)^[i.1] θ := by
    change b i = (⇑(frob (F := F) (E := E)))^[i.1] θ
    rw [hb, frob, coe_frobeniusAlgEquivOfAlgebraic_iterate]
  have hshift (i : Fin n) : (σ ^ d) (b i) = b (e i) := by
    rw [hb', hb', AlgEquiv.coe_pow, ← Function.iterate_add_apply, he, add_comm d,
      (frob_period (F := F) hd θ).iterate_mod_apply]
  change (⇑σ)^[d] (normalElemOfWord b w) = normalElemOfWord b w ↔ _
  simp_rw [← he]
  rw [← AlgEquiv.coe_pow, normalElemOfWord, map_sum]
  simp_rw [map_smul, hshift]
  have hsum : (∑ i : Fin n, w (e i) • b (e i)) = ∑ i : Fin n, w i • b i :=
    Finset.sum_equiv e (by simp) (by simp)
  rw [← hsum]
  let b' := b.reindex e.symm
  have hreindex (v : Fin n → F) :
      b'.equivFun.symm v = ∑ i : Fin n, v i • b (e i) := by
    simp only [Basis.equivFun_symm_apply, b', Basis.reindex_apply, Equiv.symm_symm]
  rw [← hreindex w, ← hreindex (fun i => w (e i)), b'.equivFun.symm.injective.eq_iff]
  exact eq_comm.trans funext_iff

private theorem degree_iff_word_period {n : ℕ} (hn : 0 < n) (hd : Module.finrank F E = n)
    (θ : E) (b : Basis (Fin n) F E)
    (hb : ∀ i : Fin n, b i = θ ^ (Fintype.card F ^ (i : ℕ))) (w : Fin n → F) :
    (minpoly F (normalElemOfWord b w)).natDegree = n ↔ HasPeriod hn w n := by
  let x := normalElemOfWord b w
  let σ : E ≃ₐ[F] E := frob
  have hper : IsPeriodicPt σ n x := frob_period hd x
  rw [degree_period]
  constructor
  · intro h
    refine ⟨⟨hn, (basis_shift hn hd θ b hb w n).mp hper⟩, ?_⟩
    intro d hdw
    exact h ▸ ((basis_shift hn hd θ b hb w d).mpr hdw.2).minimalPeriod_le hdw.1
  · intro h
    apply (hper.minimalPeriod_le hn).antisymm
    exact h.2 ⟨hper.minimalPeriod_pos hn,
      (basis_shift hn hd θ b hb w _).mp (isPeriodicPt_minimalPeriod σ x)⟩

end
end OMA.KNormal

open OMA.KNormal in
theorem OMA.solution : type_of% @OMA.S_oeis_a375729.main := by
  intro F E _ _ _ _ _ _ n hn hd θ b hb w k
  let x := normalElemOfWord b w
  let σ : E ≃ₐ[F] E := frob
  let T : Module.End F E := σ.toLinearEquiv.toLinearMap
  have hpow (i : ℕ) (y : E) : (T ^ i) y = (⇑σ)^[i] y := by
    rw [Module.End.pow_apply]
    rfl
  have hT : T ^ n = 1 := by
    ext y
    rw [hpow, Module.End.one_apply]
    exact frob_period hd y
  have hbT (i : Fin n) : b i = (T ^ (i : ℕ)) θ := by
    rw [hb, hpow]
    exact (congrFun (coe_frobeniusAlgEquivOfAlgebraic_iterate F E i) θ).symm
  have hdim := orbit_dimension T θ hn hT b hbT w
  have hspan :
      Submodule.span F {y : E | aeval y (minpoly F x) = 0} =
        Submodule.span F (Set.range fun i : ℕ => (T ^ i) x) := by
    rw [minpoly_orbit]
    simp_rw [hpow]
    rfl
  have hdeg := degree_iff_word_period hn hd θ b hb w
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  constructor
  · rintro ⟨P, ⟨hm, hirr, hnP, hkP⟩, hroot⟩
    have he := minpoly.eq_of_irreducible_of_monic hirr hroot hm
    subst P
    refine ⟨hdeg.mp hnP, ?_⟩
    rw [hspan] at hkP
    exact Nat.add_left_cancel (hdim.trans hkP.symm)
  · rintro ⟨hp, hk⟩
    refine ⟨minpoly F x, ⟨minpoly.monic hx, minpoly.irreducible hx, hdeg.mpr hp, ?_⟩,
      minpoly.aeval F x⟩
    rw [hspan, ← hk]
    exact hdim
