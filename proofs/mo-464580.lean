import OMAStatements.S_mo_464580
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Disproof of MathOverflow #464580

We disprove MathOverflow #464580 by exhibiting `p = 2`, `A = TateAlgebra 2 1`,
`B = TateAlgebra 2 2`, and the continuous injective `ℚ_[2]`-algebra homomorphism
`φ : TateAlgebra 2 2 →ₐ[ℚ_[2]] TateAlgebra 2 1` given by `X₀ ↦ 2 * T`,
`X₁ ↦ ∑_{r ≥ 1} 2^r * T^(2^(r^2))`.
-/

namespace OMA.P464580

open Filter MvPowerSeries
open scoped Topology

section BasicTate

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

open OMA.S_mo_464580

lemma hasGaussNorm' (f : TateAlgebra p n) :
    HasGaussNorm (fun x : ℚ_[p] => ‖x‖) (fun _ : Fin n => (1 : ℝ)) f.1 := by
  have hf : Tendsto (fun t : Fin n →₀ ℕ => ‖coeff t f.1‖) cofinite (𝓝 0) := by
    have h : Tendsto (fun t : Fin n →₀ ℕ => ‖coeff t f.1‖ * t.prod fun _ m => (1 : ℝ) ^ m)
        cofinite (𝓝 0) := f.2
    have hprod : ∀ t : Fin n →₀ ℕ, (t.prod fun _ m => (1 : ℝ) ^ m) = 1 := fun t => by
      simp [Finsupp.prod]
    simpa [hprod] using h
  have hfin : {t : Fin n →₀ ℕ | (1 : ℝ) ≤ ‖coeff t f.1‖}.Finite := by
    have hev : ∀ᶠ t : Fin n →₀ ℕ in cofinite, ‖coeff t f.1‖ < 1 := by
      filter_upwards [Metric.tendsto_nhds.mp hf 1 one_pos] with t ht
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using ht
    exact (Filter.eventually_cofinite.mp hev).subset fun t ht => not_lt.mpr ht
  obtain ⟨M, hM⟩ := (hfin.image (fun t : Fin n →₀ ℕ => ‖coeff t f.1‖)).bddAbove
  refine ⟨max 1 M, ?_⟩
  rintro _ ⟨t, rfl⟩
  simp only [Finsupp.prod, one_pow, Finset.prod_const_one, mul_one]
  by_cases ht : (1 : ℝ) ≤ ‖coeff t f.1‖
  · exact le_trans (hM ⟨t, ht, rfl⟩) (le_max_right _ _)
  · exact le_trans (le_of_not_ge ht) (le_max_left _ _)

lemma dist_zero_eq (f : TateAlgebra p n) :
    dist f 0 = gaussNorm (fun x : ℚ_[p] => ‖x‖) (fun _ : Fin n => (1 : ℝ)) f.1 := by
  change gaussNorm _ _ (f.1 - 0) = _
  rw [sub_zero]

lemma coeff_norm_le_dist_zero (f : TateAlgebra p n) (t : Fin n →₀ ℕ) :
    ‖coeff t f.1‖ ≤ dist f 0 := by
  rw [dist_zero_eq]
  simpa [Finsupp.prod] using le_gaussNorm _ (fun _ : Fin n => (1 : ℝ)) f.1 (hasGaussNorm' f) t

lemma dist_zero_le_of_forall {f : TateAlgebra p n} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t : Fin n →₀ ℕ, ‖coeff t f.1‖ ≤ C) : dist f 0 ≤ C := by
  rw [dist_zero_eq]
  refine Real.iSup_le (fun t => ?_) hC
  simpa [Finsupp.prod] using hf t

lemma dist_add_zero_le (f g : TateAlgebra p n) :
    dist (f + g) 0 ≤ max (dist f 0) (dist g 0) := by
  rw [dist_zero_eq, dist_zero_eq, dist_zero_eq]
  exact gaussNorm_add_le_max _ _ f.1 g.1 (fun _ => zero_le_one) (fun _ => norm_nonneg _)
    (fun a b => IsUltrametricDist.norm_add_le_max a b) (hasGaussNorm' f) (hasGaussNorm' g)

lemma dist_mul_zero_le (f g : TateAlgebra p n) :
    dist (f * g) 0 ≤ dist f 0 * dist g 0 := by
  rw [dist_zero_eq, dist_zero_eq, dist_zero_eq]
  exact gaussNorm_mul_le _ _ f.1 g.1 (fun _ => zero_le_one) (fun _ => norm_nonneg _)
    (fun a b => norm_mul_le a b) (fun a b => IsUltrametricDist.norm_add_le_max a b)
    norm_zero (hasGaussNorm' f) (hasGaussNorm' g)

lemma dist_smul_zero_le (a : ℚ_[p]) (f : TateAlgebra p n) :
    dist (a • f) 0 ≤ ‖a‖ * dist f 0 := by
  have h : a • f = (algebraMap ℚ_[p] (TateAlgebra p n) a) * f := Algebra.smul_def a f
  rw [h]
  refine (dist_mul_zero_le _ f).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  refine dist_zero_le_of_forall (norm_nonneg a) fun t => ?_
  change ‖coeff t (MvPowerSeries.C a)‖ ≤ ‖a‖
  classical
  rw [coeff_C]
  split_ifs <;> simp

lemma dist_eq_dist_sub_zero (f g : TateAlgebra p n) : dist f g = dist (f - g) 0 := by
  change gaussNorm _ _ (f.1 - g.1) = gaussNorm _ _ ((f - g).1 - 0)
  rw [Subalgebra.coe_sub, sub_zero]

lemma isTopologicalRing_tateAlgebra : IsTopologicalRing (TateAlgebra p n) where
  continuous_add := by
    rw [Metric.continuous_iff]
    rintro ⟨f, g⟩ ε hε
    refine ⟨ε / 2, half_pos hε, fun ⟨f', g'⟩ hfg => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hfg
    obtain ⟨hf, hg⟩ := hfg
    change dist (f' + g') (f + g) < ε
    have hsub : f' + g' - (f + g) = (f' - f) + (g' - g) := by abel
    rw [dist_eq_dist_sub_zero, hsub]
    calc dist ((f' - f) + (g' - g)) 0
      _ ≤ max (dist (f' - f) 0) (dist (g' - g) 0) := dist_add_zero_le _ _
      _ = max (dist f' f) (dist g' g) := by
          rw [← dist_eq_dist_sub_zero, ← dist_eq_dist_sub_zero]
      _ < ε / 2 := max_lt hf hg
      _ < ε := half_lt_self hε
  continuous_neg := by
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨ε, hε, fun f' hf' => ?_⟩
    change dist (-f') (-f) < ε
    rw [dist_eq_dist_sub_zero, show -f' - -f = -(f' - f) by abel, dist_zero_eq,
      Subalgebra.coe_neg, gaussNorm_neg _ _ norm_neg, ← dist_zero_eq, ← dist_eq_dist_sub_zero]
    exact hf'
  continuous_mul := by
    rw [Metric.continuous_iff]
    rintro ⟨f, g⟩ ε hε
    set M := max (dist f 0) (dist g 0) + 1
    have hM : 0 < M := by positivity
    set δ := min 1 (ε / (2 * M))
    have hδ : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun ⟨f', g'⟩ hfg => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hfg
    obtain ⟨hf, hg⟩ := hfg
    have hg' : dist g' 0 ≤ M := by
      calc dist g' 0 ≤ dist g' g + dist g 0 := dist_triangle g' g 0
        _ ≤ δ + dist g 0 := add_le_add hg.le (le_refl _)
        _ ≤ 1 + dist g 0 := add_le_add (min_le_left _ _) (le_refl _)
        _ ≤ M := by linarith [le_max_right (dist f 0) (dist g 0)]
    have hfM : dist f 0 ≤ M := (le_max_left _ _).trans (by linarith)
    change dist (f' * g') (f * g) < ε
    rw [dist_eq_dist_sub_zero, show f' * g' - f * g = (f' - f) * g' + f * (g' - g) by ring]
    calc dist ((f' - f) * g' + f * (g' - g)) 0
      _ ≤ max (dist ((f' - f) * g') 0) (dist (f * (g' - g)) 0) := dist_add_zero_le _ _
      _ ≤ max (dist (f' - f) 0 * dist g' 0) (dist f 0 * dist (g' - g) 0) :=
          max_le_max (dist_mul_zero_le _ _) (dist_mul_zero_le _ _)
      _ < ε := by
          rw [← dist_eq_dist_sub_zero, ← dist_eq_dist_sub_zero, max_lt_iff]
          constructor
          · calc dist f' f * dist g' 0 ≤ dist f' f * M := mul_le_mul_of_nonneg_left hg' dist_nonneg
              _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right (hf.trans_le (min_le_right _ _)) hM
              _ = ε / 2 := by field_simp
              _ < ε := half_lt_self hε
          · calc dist f 0 * dist g' g ≤ M * dist g' g := mul_le_mul_of_nonneg_right hfM dist_nonneg
              _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left (hg.trans_le (min_le_right _ _)) hM
              _ = ε / 2 := by field_simp
              _ < ε := half_lt_self hε

lemma continuousSMul_tateAlgebra : ContinuousSMul ℚ_[p] (TateAlgebra p n) where
  continuous_smul := by
    rw [Metric.continuous_iff]
    rintro ⟨a, f⟩ ε hε
    set M := max ‖a‖ (dist f 0) + 1
    have hM : 0 < M := by positivity
    set δ := min 1 (ε / (2 * M))
    have hδ : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun ⟨a', f'⟩ haf => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at haf
    obtain ⟨ha, hf⟩ := haf
    have hf' : dist f' 0 ≤ M := by
      calc dist f' 0 ≤ dist f' f + dist f 0 := dist_triangle f' f 0
        _ ≤ δ + dist f 0 := add_le_add hf.le (le_refl _)
        _ ≤ 1 + dist f 0 := add_le_add (min_le_left _ _) (le_refl _)
        _ ≤ M := by linarith [le_max_right ‖a‖ (dist f 0)]
    have haM : ‖a‖ ≤ M := (le_max_left _ _).trans (by linarith)
    change dist (a' • f') (a • f) < ε
    rw [dist_eq_dist_sub_zero, show a' • f' - a • f = (a' - a) • f' + a • (f' - f) by
      rw [sub_smul, smul_sub]; abel]
    calc dist ((a' - a) • f' + a • (f' - f)) 0
      _ ≤ max (dist ((a' - a) • f') 0) (dist (a • (f' - f)) 0) := dist_add_zero_le _ _
      _ ≤ max (‖a' - a‖ * dist f' 0) (‖a‖ * dist (f' - f) 0) :=
          max_le_max (dist_smul_zero_le _ _) (dist_smul_zero_le _ _)
      _ < ε := by
          rw [← dist_eq_dist_sub_zero, max_lt_iff]
          constructor
          · calc ‖a' - a‖ * dist f' 0 = dist a' a * dist f' 0 := by rw [dist_eq_norm]
              _ ≤ dist a' a * M := mul_le_mul_of_nonneg_left hf' dist_nonneg
              _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right (ha.trans_le (min_le_right _ _)) hM
              _ = ε / 2 := by field_simp
              _ < ε := half_lt_self hε
          · calc ‖a‖ * dist f' f ≤ M * dist f' f := mul_le_mul_of_nonneg_right haM dist_nonneg
              _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left (hf.trans_le (min_le_right _ _)) hM
              _ = ε / 2 := by field_simp
              _ < ε := half_lt_self hε

end BasicTate

section TateInt

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

open OMA.S_mo_464580

/-- The unit ball `T_n^∘ = ℤ_[p]⟨X₁, ..., Xₙ⟩` inside `TateAlgebra p n`. -/
noncomputable def tateIntSubring : Subring (TateAlgebra p n) where
  carrier := {f | ∀ t : Fin n →₀ ℕ, ‖coeff t f.1‖ ≤ 1}
  zero_mem' t := by simp
  one_mem' t := by
    classical
    change ‖coeff t 1‖ ≤ 1
    rw [coeff_one]
    split_ifs <;> simp
  add_mem' {f g} hf hg t := by
    change ‖coeff t f.1 + coeff t g.1‖ ≤ 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf t) (hg t))
  neg_mem' {f} hf t := by
    change ‖-coeff t f.1‖ ≤ 1
    simpa using hf t
  mul_mem' {f g} hf hg t := by
    classical
    change ‖coeff t (f.1 * g.1)‖ ≤ 1
    rw [coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by
      simpa [norm_mul] using mul_le_one₀ (hf x.1) (norm_nonneg _) (hg x.2)

abbrev TateInt : Type := tateIntSubring p n

variable {p n}

noncomputable def tateIntCoeff (f : TateInt p n) (t : Fin n →₀ ℕ) : ℤ_[p] :=
  ⟨coeff t f.1.1, f.2 t⟩

lemma tateInt_finite_unit_coeff (f : TateInt p n) :
    {t : Fin n →₀ ℕ | IsLocalRing.residue ℤ_[p] (tateIntCoeff f t) ≠ 0}.Finite := by
  have hf : Tendsto (fun t : Fin n →₀ ℕ => ‖coeff t f.1.1‖) cofinite (𝓝 0) := by
    have h : Tendsto (fun t : Fin n →₀ ℕ => ‖coeff t f.1.1‖ * t.prod fun _ m => (1 : ℝ) ^ m)
        cofinite (𝓝 0) := f.1.2
    have hprod : ∀ t : Fin n →₀ ℕ, (t.prod fun _ m => (1 : ℝ) ^ m) = 1 := fun t => by
      simp [Finsupp.prod]
    simpa [hprod] using h
  have hfin : {t : Fin n →₀ ℕ | (1 : ℝ) ≤ ‖coeff t f.1.1‖}.Finite := by
    have hev : ∀ᶠ t : Fin n →₀ ℕ in cofinite, ‖coeff t f.1.1‖ < 1 := by
      filter_upwards [Metric.tendsto_nhds.mp hf 1 one_pos] with t ht
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using ht
    exact (Filter.eventually_cofinite.mp hev).subset fun t ht => not_lt.mpr ht
  refine hfin.subset fun t ht => ?_
  by_contra hlt
  rw [Set.mem_ofPred_eq, not_le] at hlt
  apply ht
  rw [IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  exact (PadicInt.norm_lt_one_iff_dvd (tateIntCoeff f t)).mp hlt

noncomputable def tateIntRed (f : TateInt p n) :
    MvPolynomial (Fin n) (IsLocalRing.ResidueField ℤ_[p]) :=
  ∑ t ∈ (tateInt_finite_unit_coeff f).toFinset,
    MvPolynomial.monomial t (IsLocalRing.residue ℤ_[p] (tateIntCoeff f t))

lemma tateIntRed_coeff (f : TateInt p n) (t : Fin n →₀ ℕ) :
    MvPolynomial.coeff t (tateIntRed f) = IsLocalRing.residue ℤ_[p] (tateIntCoeff f t) := by
  classical
  change (MvPolynomial.lcoeff (IsLocalRing.ResidueField ℤ_[p]) t) (tateIntRed f) = _
  rw [tateIntRed, map_sum]
  simp only [MvPolynomial.lcoeff_apply]
  by_cases ht : IsLocalRing.residue ℤ_[p] (tateIntCoeff f t) = 0
  · rw [ht]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hst
    · subst hst; exact ht
    · rfl
  · have hmem : t ∈ (tateInt_finite_unit_coeff f).toFinset :=
      (tateInt_finite_unit_coeff f).mem_toFinset.mpr ht
    rw [Finset.sum_eq_single t]
    · simp [MvPolynomial.coeff_monomial]
    · intro s _ hst
      simp [MvPolynomial.coeff_monomial, hst]
    · intro hnot
      exact absurd hmem hnot

noncomputable def redHom :
    TateInt p n →+* MvPolynomial (Fin n) (IsLocalRing.ResidueField ℤ_[p]) where
  toFun := tateIntRed
  map_one' := by
    ext t
    rw [tateIntRed_coeff]
    classical
    rw [MvPolynomial.coeff_one]
    by_cases ht : t = 0
    · subst ht
      have h1 : tateIntCoeff (1 : TateInt p n) 0 = 1 := by
        apply Subtype.ext
        change coeff 0 (1 : MvPowerSeries (Fin n) ℚ_[p]) = 1
        simp
      rw [h1, map_one, if_pos rfl]
    · have h0 : tateIntCoeff (1 : TateInt p n) t = 0 := by
        apply Subtype.ext
        change coeff t (1 : MvPowerSeries (Fin n) ℚ_[p]) = 0
        rw [coeff_one, if_neg ht]
      rw [h0, map_zero, if_neg (Ne.symm ht)]
  map_mul' f g := by
    ext t
    rw [tateIntRed_coeff, MvPolynomial.coeff_mul]
    classical
    have hcoeff : tateIntCoeff (f * g) t =
        ∑ x ∈ Finset.antidiagonal t, tateIntCoeff f x.1 * tateIntCoeff g x.2 := by
      apply Subtype.ext
      change coeff t (f.1.1 * g.1.1) =
        ((∑ x ∈ Finset.antidiagonal t, tateIntCoeff f x.1 * tateIntCoeff g x.2 : ℤ_[p]) : ℚ_[p])
      rw [coeff_mul, PadicInt.coe_sum]
      refine Finset.sum_congr rfl fun x _ => rfl
    rw [hcoeff, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, tateIntRed_coeff, tateIntRed_coeff]
  map_zero' := by
    ext t
    rw [tateIntRed_coeff, MvPolynomial.coeff_zero]
    have h0 : tateIntCoeff (0 : TateInt p n) t = 0 := by
      apply Subtype.ext
      simp [tateIntCoeff]
    rw [h0, map_zero]
  map_add' f g := by
    ext t
    rw [tateIntRed_coeff, MvPolynomial.coeff_add]
    have hcoeff : tateIntCoeff (f + g) t = tateIntCoeff f t + tateIntCoeff g t := by
      apply Subtype.ext
      rfl
    rw [hcoeff, map_add, tateIntRed_coeff, tateIntRed_coeff]

noncomputable def liftResidue (c : IsLocalRing.ResidueField ℤ_[p]) : ℤ_[p] :=
  letI := Classical.propDecidable (c = 0)
  if c = 0 then 0 else (IsLocalRing.residue_surjective (R := ℤ_[p]) c).choose

lemma residue_liftResidue (c : IsLocalRing.ResidueField ℤ_[p]) :
    IsLocalRing.residue ℤ_[p] (liftResidue c) = c := by
  unfold liftResidue
  split_ifs with hc
  · simp [hc]
  · exact (IsLocalRing.residue_surjective (R := ℤ_[p]) c).choose_spec

lemma liftResidue_zero : liftResidue (p := p) 0 = 0 := by
  unfold liftResidue
  simp

noncomputable def liftMvPoly (P : MvPolynomial (Fin n) (IsLocalRing.ResidueField ℤ_[p])) :
    TateInt p n :=
  let s : MvPowerSeries (Fin n) ℚ_[p] := fun t => (liftResidue (MvPolynomial.coeff t P) : ℚ_[p])
  have hs_res : IsRestricted (fun _ : Fin n => (1 : ℝ)) s := by
    rw [IsRestricted]
    have hprod : ∀ t : Fin n →₀ ℕ, (t.prod fun _ m => (1 : ℝ) ^ m) = 1 := fun t => by
      simp [Finsupp.prod]
    simp_rw [hprod, mul_one]
    refine tendsto_nhds_of_eventually_eq ?_
    rw [Filter.eventually_cofinite]
    refine P.support.finite_toSet.subset fun t ht => ?_
    simp only [Set.mem_ofPred_eq] at ht
    by_contra hnot
    apply ht
    have hc0 : MvPolynomial.coeff t P = 0 := by simpa [MvPolynomial.mem_support_iff] using hnot
    rw [norm_eq_zero]
    change (liftResidue (MvPolynomial.coeff t P) : ℚ_[p]) = 0
    rw [hc0, liftResidue_zero, PadicInt.coe_zero]
  have hs_norm : ∀ t, ‖coeff t s‖ ≤ 1 := fun t => (liftResidue (MvPolynomial.coeff t P)).2
  ⟨⟨s, hs_res⟩, hs_norm⟩

lemma redHom_liftMvPoly (P : MvPolynomial (Fin n) (IsLocalRing.ResidueField ℤ_[p])) :
    redHom (liftMvPoly P) = P := by
  ext t
  rw [show redHom (liftMvPoly P) = tateIntRed (liftMvPoly P) from rfl, tateIntRed_coeff]
  have h : tateIntCoeff (liftMvPoly P) t = liftResidue (MvPolynomial.coeff t P) := by
    apply Subtype.ext
    rfl
  rw [h, residue_liftResidue]

lemma redHom_surjective :
    Function.Surjective (redHom (p := p) (n := n)) :=
  fun P => ⟨liftMvPoly P, redHom_liftMvPoly P⟩

lemma mem_ker_redHom_iff (f : TateInt p n) :
    redHom f = 0 ↔ ∃ g : TateInt p n, f = (p : TateInt p n) * g := by
  constructor
  · intro hf
    have hdvd : ∀ t : Fin n →₀ ℕ, ‖coeff t f.1.1‖ ≤ (p : ℝ)⁻¹ := by
      intro t
      have h0 : IsLocalRing.residue ℤ_[p] (tateIntCoeff f t) = 0 := by
        simpa [redHom, tateIntRed_coeff] using congr_arg (MvPolynomial.coeff t) hf
      rw [IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton] at h0
      obtain ⟨q, hq⟩ := h0
      have hq' : coeff t f.1.1 = (p : ℚ_[p]) * (q : ℚ_[p]) := by
        have := congr_arg ((↑) : ℤ_[p] → ℚ_[p]) hq
        simpa [tateIntCoeff] using this
      rw [hq', norm_mul, Padic.norm_p]
      exact mul_le_of_le_one_right (by positivity) q.2
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    let g_series : MvPowerSeries (Fin n) ℚ_[p] :=
      fun t => (p : ℚ_[p])⁻¹ * coeff t f.1.1
    have hg_res : IsRestricted (fun _ : Fin n => (1 : ℝ)) g_series := by
      have hft : Tendsto (fun t : Fin n →₀ ℕ => ‖coeff t f.1.1‖) cofinite (𝓝 0) := by
        have h : Tendsto (fun t : Fin n →₀ ℕ => ‖coeff t f.1.1‖ * t.prod fun _ m => (1 : ℝ) ^ m)
            cofinite (𝓝 0) := f.1.2
        have hprod : ∀ t : Fin n →₀ ℕ, (t.prod fun _ m => (1 : ℝ) ^ m) = 1 := fun t => by
          simp [Finsupp.prod]
        simpa [hprod] using h
      have hmul : Tendsto (fun t : Fin n →₀ ℕ => ‖(p : ℚ_[p])⁻¹‖ * ‖coeff t f.1.1‖)
          cofinite (𝓝 (‖(p : ℚ_[p])⁻¹‖ * 0)) := tendsto_const_nhds.mul hft
      rw [mul_zero] at hmul
      refine hmul.congr fun t => ?_
      change ‖(p : ℚ_[p])⁻¹‖ * ‖coeff t f.1.1‖ =
        ‖(p : ℚ_[p])⁻¹ * coeff t f.1.1‖ * t.prod fun _ m => (1 : ℝ) ^ m
      simp [Finsupp.prod, norm_mul]
    let g_ta : TateAlgebra p n := ⟨g_series, hg_res⟩
    have hg_int : g_ta ∈ tateIntSubring p n := fun t => by
      change ‖(p : ℚ_[p])⁻¹ * coeff t f.1.1‖ ≤ 1
      rw [norm_mul, norm_inv, Padic.norm_p, inv_inv]
      calc (p : ℝ) * ‖coeff t f.1.1‖ ≤ (p : ℝ) * (p : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (hdvd t) (by positivity)
        _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    refine ⟨⟨g_ta, hg_int⟩, ?_⟩
    ext1; ext1; ext t
    change coeff t f.1.1 = coeff t (((p : TateAlgebra p n) : MvPowerSeries (Fin n) ℚ_[p]) * g_series)
    have hp_coe : ((p : TateAlgebra p n) : MvPowerSeries (Fin n) ℚ_[p]) = C (p : ℚ_[p]) := by simp
    rw [hp_coe, coeff_C_mul]
    change coeff t f.1.1 = (p : ℚ_[p]) * ((p : ℚ_[p])⁻¹ * coeff t f.1.1)
    rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
  · rintro ⟨g, rfl⟩
    rw [map_mul]
    have hp : redHom (p : TateInt p n) = 0 := by
      ext t
      change MvPolynomial.coeff t (tateIntRed (p : TateInt p n)) = MvPolynomial.coeff t 0
      rw [tateIntRed_coeff, MvPolynomial.coeff_zero]
      rw [IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton]
      have hp_coe : (p : TateInt p n).1.1 = C (p : ℚ_[p]) := by
        change ((tateSubalgebra p n).val.toRingHom.comp (tateIntSubring p n).subtype)
          (p : TateInt p n) = _
        rw [map_natCast]
        simp
      by_cases ht : t = 0
      · subst ht
        refine ⟨1, Subtype.ext ?_⟩
        change coeff 0 (p : TateInt p n).1.1 = (p : ℚ_[p]) * 1
        rw [hp_coe, coeff_C, if_pos rfl, mul_one]
      · refine ⟨0, Subtype.ext ?_⟩
        change coeff t (p : TateInt p n).1.1 = (p : ℚ_[p]) * 0
        rw [hp_coe, coeff_C, if_neg ht, mul_zero]
    rw [hp, zero_mul]

lemma tateInt_tsum_summable (c : ℕ → TateInt p n) (t : Fin n →₀ ℕ) :
    Summable (fun m : ℕ => (p : ℚ_[p]) ^ m * coeff t (c m).1.1) := by
  have hp_lt : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    exact_mod_cast (Fact.out : p.Prime).one_lt
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hp_lt) fun m => ?_
  rw [norm_mul, norm_pow, Padic.norm_p]
  exact mul_le_of_le_one_right (by positivity) ((c m).2 t)

noncomputable def tateIntTsum (c : ℕ → TateInt p n) : TateInt p n :=
  let s : MvPowerSeries (Fin n) ℚ_[p] :=
    fun t => ∑' m : ℕ, (p : ℚ_[p]) ^ m * coeff t (c m).1.1
  have hs_norm : ∀ t, ‖coeff t s‖ ≤ 1 := fun t => by
    have hsum := (tateInt_tsum_summable c t).hasSum
    refine le_of_tendsto hsum.norm (Eventually.of_forall fun F => ?_)
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun m _ => by
      rw [norm_mul, norm_pow, Padic.norm_p]
      have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
      have hp_inv_le : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
      exact mul_le_one₀ (pow_le_one₀ hp_inv_nonneg hp_inv_le) (norm_nonneg _) ((c m).2 t)
  have hs_res : IsRestricted (fun _ : Fin n => (1 : ℝ)) s := by
    rw [IsRestricted]
    have hprod : ∀ t : Fin n →₀ ℕ, (t.prod fun _ m => (1 : ℝ) ^ m) = 1 := fun t => by
      simp [Finsupp.prod]
    simp_rw [hprod, mul_one]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hp_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hp_lt
    let partialSum : TateAlgebra p n := ∑ m ∈ Finset.range M, (p : TateAlgebra p n) ^ m * (c m).1
    have hpart : Tendsto (fun t : Fin n →₀ ℕ => ‖coeff t partialSum.1‖) cofinite (𝓝 0) := by
      have h : Tendsto (fun t : Fin n →₀ ℕ => ‖coeff t partialSum.1‖ * t.prod fun _ m => (1 : ℝ) ^ m)
          cofinite (𝓝 0) := partialSum.2
      simpa [hprod] using h
    filter_upwards [Metric.tendsto_nhds.mp hpart ε hε] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at ht ⊢
    have hsplit : coeff t s = coeff t partialSum.1 +
        ∑' m : ℕ, (p : ℚ_[p]) ^ (m + M) * coeff t (c (m + M)).1.1 := by
      change ∑' m : ℕ, (p : ℚ_[p]) ^ m * coeff t (c m).1.1 = _
      rw [← (tateInt_tsum_summable c t).sum_add_tsum_nat_add M]
      congr 1
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow,
        show ((p : TateAlgebra p n) : MvPowerSeries (Fin n) ℚ_[p]) = C (p : ℚ_[p]) by
          change (tateSubalgebra p n).val.toRingHom (p : TateAlgebra p n) = _
          rw [map_natCast]; simp,
        ← map_pow, coeff_C_mul]
    have htail : ‖∑' m : ℕ, (p : ℚ_[p]) ^ (m + M) * coeff t (c (m + M)).1.1‖ ≤ (p : ℝ)⁻¹ ^ M := by
      have hsum' := ((tateInt_tsum_summable c t).comp_injective (add_left_injective M)).hasSum
      refine le_of_tendsto hsum'.norm (Eventually.of_forall fun F => ?_)
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m _ => by
        dsimp only [Function.comp_apply]
        rw [norm_mul, norm_pow, Padic.norm_p]
        calc (p : ℝ)⁻¹ ^ (m + M) * ‖coeff t (c (m + M)).1.1‖
          _ ≤ (p : ℝ)⁻¹ ^ (m + M) * 1 := mul_le_mul_of_nonneg_left ((c (m + M)).2 t) (by positivity)
          _ = (p : ℝ)⁻¹ ^ M * (p : ℝ)⁻¹ ^ m := by rw [mul_one, pow_add, mul_comm]
          _ ≤ (p : ℝ)⁻¹ ^ M * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hp_lt.le) (by positivity)
          _ = (p : ℝ)⁻¹ ^ M := mul_one _
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ht (htail.trans_lt hM))
  ⟨⟨s, hs_res⟩, hs_norm⟩

lemma tateIntTsum_coeff (c : ℕ → TateInt p n) (t : Fin n →₀ ℕ) :
    coeff t (tateIntTsum c).1.1 = ∑' m : ℕ, (p : ℚ_[p]) ^ m * coeff t (c m).1.1 := by
  unfold tateIntTsum
  rfl

lemma tateIntTsum_sub_partial (c : ℕ → TateInt p n) (M : ℕ) :
    tateIntTsum c - ∑ m ∈ Finset.range M, (p : TateInt p n) ^ m * c m =
      (p : TateInt p n) ^ M * tateIntTsum (fun m => c (m + M)) := by
  ext1; ext1; ext t
  let ι : TateInt p n →+* MvPowerSeries (Fin n) ℚ_[p] :=
    (tateSubalgebra p n).val.toRingHom.comp (tateIntSubring p n).subtype
  change coeff t (ι (tateIntTsum c - ∑ m ∈ Finset.range M, (p : TateInt p n) ^ m * c m)) =
    coeff t (ι ((p : TateInt p n) ^ M * tateIntTsum (fun m => c (m + M))))
  rw [map_sub, map_sub, map_sum, map_mul, map_pow, map_natCast,
    show ι (tateIntTsum c) = (tateIntTsum c).1.1 from rfl, tateIntTsum_coeff]
  have h1 : ∑ x ∈ Finset.range M, coeff t (ι ((p : TateInt p n) ^ x * c x)) =
      ∑ m ∈ Finset.range M, (p : ℚ_[p]) ^ m * coeff t (c m).1.1 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_pow, map_natCast,
      show (p : MvPowerSeries (Fin n) ℚ_[p]) ^ m = C ((p : ℚ_[p]) ^ m) by simp, coeff_C_mul]
    rfl
  have h2 : coeff t ((p : MvPowerSeries (Fin n) ℚ_[p]) ^ M * ι (tateIntTsum (fun m => c (m + M)))) =
      (p : ℚ_[p]) ^ M * ∑' m : ℕ, (p : ℚ_[p]) ^ m * coeff t (c (m + M)).1.1 := by
    rw [show (p : MvPowerSeries (Fin n) ℚ_[p]) ^ M = C ((p : ℚ_[p]) ^ M) by simp, coeff_C_mul]
    exact congr_arg ((p : ℚ_[p]) ^ M * ·) (tateIntTsum_coeff _ t)
  rw [map_sum, h1, h2, ← (tateInt_tsum_summable c t).sum_add_tsum_nat_add M, add_sub_cancel_left,
    ← tsum_mul_left]
  congr 1; ext m
  rw [pow_add, mul_comm ((p : ℚ_[p]) ^ m), mul_assoc]

lemma eq_zero_of_forall_pow_p_dvd (f : TateInt p n)
    (hf : ∀ M : ℕ, ∃ g : TateInt p n, f = (p : TateInt p n) ^ M * g) : f = 0 := by
  ext1; ext1; ext t
  simp only [ZeroMemClass.coe_zero, map_zero]
  have hnorm : ∀ M : ℕ, ‖coeff t f.1.1‖ ≤ (p : ℝ)⁻¹ ^ M := by
    intro M
    obtain ⟨g, hg⟩ := hf M
    have hc : coeff t f.1.1 = (p : ℚ_[p]) ^ M * coeff t g.1.1 := by
      let ι : TateInt p n →+* MvPowerSeries (Fin n) ℚ_[p] :=
        (tateSubalgebra p n).val.toRingHom.comp (tateIntSubring p n).subtype
      have h1 : ι f = ι ((p : TateInt p n) ^ M * g) := congr_arg ι hg
      change coeff t (ι f) = _
      rw [h1, map_mul, map_pow, map_natCast,
        show (p : MvPowerSeries (Fin n) ℚ_[p]) ^ M = C ((p : ℚ_[p]) ^ M) by simp, coeff_C_mul]
      rfl
    rw [hc, norm_mul, norm_pow, Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity) (g.2 t)
  have hp_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  by_contra hne
  have hpos : 0 < ‖coeff t f.1.1‖ := norm_pos_iff.mpr hne
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos hp_lt
  linarith [hnorm M]

lemma isNoetherianRing_tateInt : IsNoetherianRing (TateInt p n) := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let Ik : ℕ → Ideal (TateInt p n) := fun k =>
    { carrier := {y | (p : TateInt p n) ^ k * y ∈ I}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simpa [mul_add] using I.add_mem ha hb
      smul_mem' := fun r {a} ha => by
        change (p : TateInt p n) ^ k * (r * a) ∈ I
        rw [mul_left_comm]
        exact I.mul_mem_left r ha }
  have hmono : Monotone (fun k => (Ik k).map (redHom : TateInt p n →+* _)) := by
    intro k l hkl
    refine Ideal.map_mono fun y hy => ?_
    change (p : TateInt p n) ^ l * y ∈ I
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    rw [pow_add, mul_comm ((p : TateInt p n) ^ k), mul_assoc]
    exact I.mul_mem_left _ hy
  have : IsNoetherianRing (MvPolynomial (Fin n) (IsLocalRing.ResidueField ℤ_[p])) :=
    inferInstance
  obtain ⟨K, hK⟩ := monotone_stabilizes_iff_noetherian.mpr ‹_› ⟨_, hmono⟩
  simp only [OrderHom.coe_mk] at hK
  have hfg : ∀ k : ℕ, ∃ S : Finset (TateInt p n),
      (↑S : Set (TateInt p n)) ⊆ Ik k ∧ Ideal.span (redHom '' ↑S) = (Ik k).map redHom := by
    intro k
    obtain ⟨T, hT⟩ := IsNoetherian.noetherian ((Ik k).map (redHom : TateInt p n →+* _))
    have hTsub : ∀ t ∈ T, ∃ a ∈ Ik k, redHom a = t := by
      intro t ht
      have ht' : t ∈ (Ik k).map (redHom : TateInt p n →+* _) := hT ▸ Ideal.subset_span ht
      exact (Ideal.mem_map_iff_of_surjective (redHom : TateInt p n →+* _) redHom_surjective).mp ht'
    choose a_fn ha_mem ha_eq using hTsub
    refine ⟨T.attach.image (fun t => a_fn t.1 t.2), ?_, ?_⟩
    · rw [Finset.coe_image]
      rintro _ ⟨t, _, rfl⟩
      exact ha_mem t.1 t.2
    · apply le_antisymm
      · rw [Ideal.span_le, Finset.coe_image]
        rintro _ ⟨_, ⟨t, _, rfl⟩, rfl⟩
        exact Ideal.mem_map_of_mem (redHom : TateInt p n →+* _) (ha_mem t.1 t.2)
      · rw [← hT, Ideal.span_le]
        intro t ht
        refine Ideal.subset_span ⟨a_fn t ht, ?_, ha_eq t ht⟩
        exact Finset.mem_coe.mpr
          (Finset.mem_image_of_mem (fun t : {x // x ∈ T} => a_fn t.1 t.2) (Finset.mem_attach T ⟨t, ht⟩))
  choose S hS_sub hS_span using hfg
  let G : Finset (TateInt p n) :=
    (Finset.range (K + 1)).biUnion fun k => (S k).image fun a => (p : TateInt p n) ^ k * a
  have hG_sub : (↑G : Set (TateInt p n)) ⊆ I := by
    rintro _ hmem
    rw [Finset.mem_coe, Finset.mem_biUnion] at hmem
    obtain ⟨k, _, hmem⟩ := hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨a, ha, rfl⟩ := hmem
    exact hS_sub k ha
  refine ⟨G, le_antisymm (Ideal.span_le.mpr hG_sub) ?_⟩
  intro x hx
  have hstep : ∀ (k : ℕ) (y : TateInt p n), y ∈ Ik k →
      ∃ (c : TateInt p n → TateInt p n) (y' : TateInt p n),
        y' ∈ Ik (k + 1) ∧ y - ∑ a ∈ S (min k K), c a * a = (p : TateInt p n) * y' := by
    intro k y hy
    let φ : TateInt p n →+* MvPolynomial (Fin n) (IsLocalRing.ResidueField ℤ_[p]) := redHom
    have hmem : φ y ∈ Submodule.span (MvPolynomial (Fin n) (IsLocalRing.ResidueField ℤ_[p]))
        (φ '' ↑(S (min k K))) := by
      change φ y ∈ Ideal.span (φ '' ↑(S (min k K)))
      have hsp := hS_span (min k K)
      change Ideal.span (φ '' ↑(S (min k K))) = (Ik (min k K)).map φ at hsp
      rw [hsp]
      by_cases hk : k ≤ K
      · rw [min_eq_left hk]
        exact Ideal.mem_map_of_mem _ hy
      · rw [min_eq_right (le_of_not_ge hk)]
        have hKk := hK k (le_of_not_ge hk)
        change Ideal.map φ (Ik K) = Ideal.map φ (Ik k) at hKk
        rw [hKk]
        exact Ideal.mem_map_of_mem _ hy
    rw [Submodule.mem_span_image_iff_exists_fun] at hmem
    obtain ⟨t, ht_sub, g, hg⟩ := hmem
    let g' : TateInt p n → MvPolynomial (Fin n) (IsLocalRing.ResidueField ℤ_[p]) :=
      fun a => if ha : a ∈ t then g ⟨a, ha⟩ else 0
    have hg' : ∑ a ∈ t, g' a • φ a = φ y := by
      rw [← hg]
      have hcongr : (∑ i : ↥t, g i • φ ↑i) = ∑ i : ↥t, g' ↑i • φ ↑i :=
        Fintype.sum_congr _ _ fun i => by simp [g', i.2]
      rw [hcongr]
      exact (Finset.sum_coe_sort t (fun a => g' a • φ a)).symm
    let c : TateInt p n → TateInt p n := fun a => if a ∈ t then liftMvPoly (g' a) else 0
    have hred0 : φ (y - ∑ a ∈ S (min k K), c a * a) = 0 := by
      rw [map_sub, map_sum, sub_eq_zero, ← hg']
      have htS : t ⊆ S (min k K) := fun a ha => Finset.mem_coe.mp (ht_sub ha)
      rw [← Finset.sum_subset htS (fun a _ ha => by simp [c, ha])]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [c, φ, ha, map_mul, redHom_liftMvPoly, smul_eq_mul]
    obtain ⟨y', hy'⟩ := (mem_ker_redHom_iff _).mp hred0
    refine ⟨c, y', ?_, hy'⟩
    change (p : TateInt p n) ^ (k + 1) * y' ∈ I
    have hmul : (p : TateInt p n) ^ (k + 1) * y' =
        (p : TateInt p n) ^ k * y - ∑ a ∈ S (min k K), c a * ((p : TateInt p n) ^ k * a) := by
      calc (p : TateInt p n) ^ (k + 1) * y'
        _ = (p : TateInt p n) ^ k * ((p : TateInt p n) * y') := by rw [pow_succ, mul_assoc]
        _ = (p : TateInt p n) ^ k * (y - ∑ a ∈ S (min k K), c a * a) := by rw [← hy']
        _ = (p : TateInt p n) ^ k * y - (p : TateInt p n) ^ k * ∑ a ∈ S (min k K), c a * a := by
            ring
        _ = _ := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
    rw [hmul]
    refine I.sub_mem hy (I.sum_mem fun a ha => I.mul_mem_left _ ?_)
    by_cases hk : k ≤ K
    · rw [min_eq_left hk] at ha
      exact hS_sub k ha
    · rw [min_eq_right (le_of_not_ge hk)] at ha
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hk)
      have : (p : TateInt p n) ^ k * a = (p : TateInt p n) ^ d * ((p : TateInt p n) ^ K * a) := by
        rw [hd, pow_add, mul_comm ((p : TateInt p n) ^ K), mul_assoc]
      rw [this]
      exact I.mul_mem_left _ (hS_sub K ha)
  let seq : ∀ k : ℕ, {y : TateInt p n // y ∈ Ik k} :=
    Nat.rec ⟨x, by simpa [Ik] using hx⟩ fun k s =>
      ⟨(hstep k s.1 s.2).choose_spec.choose,
        (hstep k s.1 s.2).choose_spec.choose_spec.1⟩
  let cseq : ℕ → TateInt p n → TateInt p n := fun k => (hstep k (seq k).1 (seq k).2).choose
  have hseq_eq : ∀ k : ℕ,
      (seq k).1 - ∑ a ∈ S (min k K), cseq k a * a = (p : TateInt p n) * (seq (k + 1)).1 :=
    fun k => (hstep k (seq k).1 (seq k).2).choose_spec.choose_spec.2
  have htele : ∀ M : ℕ,
      x - ∑ k ∈ Finset.range M, (p : TateInt p n) ^ k *
          (∑ a ∈ S (min k K), cseq k a * a) =
        (p : TateInt p n) ^ M * (seq M).1 := by
    intro M
    induction M with
    | zero => simp [seq]
    | succ M ih =>
      rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih, pow_succ, mul_assoc, ← hseq_eq M]
      ring
  let x_fin : TateInt p n :=
    ∑ k ∈ Finset.range K, ∑ a ∈ S k, cseq k a * ((p : TateInt p n) ^ k * a)
  let C_fn : TateInt p n → TateInt p n := fun a => tateIntTsum (fun m => cseq (K + m) a)
  let x_tail : TateInt p n := ∑ a ∈ S K, C_fn a * ((p : TateInt p n) ^ K * a)
  have hmem_span : x_fin + x_tail ∈ Ideal.span (↑G : Set (TateInt p n)) := by
    refine Ideal.add_mem _ (Ideal.sum_mem _ fun k hk => Ideal.sum_mem _ fun a ha => ?_)
        (Ideal.sum_mem _ fun a ha => ?_)
    · refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), ?_⟩
      exact Finset.mem_image_of_mem _ ha
    · refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨K, Finset.mem_range.mpr (Nat.lt_succ_self K), ?_⟩
      exact Finset.mem_image_of_mem _ ha
  suffices hxeq : x = x_fin + x_tail by rwa [hxeq]
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_pow_p_dvd _ fun M => ?_
  have hKM := htele (K + M)
  have hsplit : ∑ k ∈ Finset.range (K + M), (p : TateInt p n) ^ k *
        (∑ a ∈ S (min k K), cseq k a * a) =
      x_fin + ∑ a ∈ S K,
        (∑ m ∈ Finset.range M, (p : TateInt p n) ^ m * cseq (K + m) a) *
          ((p : TateInt p n) ^ K * a) := by
    rw [Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [min_eq_left (Finset.mem_range.mp hk).le, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    · have hmin : ∀ m : ℕ, min (K + m) K = K := fun m => min_eq_right (Nat.le_add_right K m)
      simp_rw [hmin, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by
        rw [pow_add]
        ring
  have hdiff : x - (x_fin + x_tail) =
      (p : TateInt p n) ^ (K + M) * (seq (K + M)).1 -
        (p : TateInt p n) ^ M *
          ∑ a ∈ S K, tateIntTsum (fun m => cseq (K + (m + M)) a) * ((p : TateInt p n) ^ K * a) := by
    have ht1 : x - x_fin = (p : TateInt p n) ^ (K + M) * (seq (K + M)).1 +
        ∑ a ∈ S K, (∑ m ∈ Finset.range M, (p : TateInt p n) ^ m * cseq (K + m) a) *
          ((p : TateInt p n) ^ K * a) := by
      rw [← hKM, hsplit]
      ring
    calc x - (x_fin + x_tail)
      _ = (x - x_fin) - x_tail := by ring
      _ = (p : TateInt p n) ^ (K + M) * (seq (K + M)).1 -
          ∑ a ∈ S K, (C_fn a - ∑ m ∈ Finset.range M, (p : TateInt p n) ^ m * cseq (K + m) a) *
            ((p : TateInt p n) ^ K * a) := by
          rw [ht1]
          dsimp [x_tail]
          rw [add_sub_assoc]
          have hsum_sub : (∑ a ∈ S K, (∑ m ∈ Finset.range M, (p : TateInt p n) ^ m * cseq (K + m) a) *
                ((p : TateInt p n) ^ K * a)) -
              ∑ a ∈ S K, C_fn a * ((p : TateInt p n) ^ K * a) =
              -∑ a ∈ S K, (C_fn a - ∑ m ∈ Finset.range M, (p : TateInt p n) ^ m * cseq (K + m) a) *
                ((p : TateInt p n) ^ K * a) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
          rw [hsum_sub, ← sub_eq_add_neg]
      _ = _ := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [tateIntTsum_sub_partial (fun m => cseq (K + m) a) M]
          ring
  rw [hdiff]
  refine ⟨(p : TateInt p n) ^ K * (seq (K + M)).1 -
      ∑ a ∈ S K, tateIntTsum (fun m => cseq (K + (m + M)) a) * ((p : TateInt p n) ^ K * a), ?_⟩
  rw [mul_sub, pow_add, mul_comm ((p : TateInt p n) ^ K), mul_assoc]

lemma isNoetherianRing_tateAlgebra : IsNoetherianRing (TateAlgebra p n) := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  let I : Ideal (TateInt p n) := J.comap (tateIntSubring p n).subtype
  have : IsNoetherianRing (TateInt p n) := isNoetherianRing_tateInt
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  refine ⟨S.image Subtype.val, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le, Finset.coe_image]
    rintro _ ⟨a, ha, rfl⟩
    exact (show a ∈ I from hS ▸ Ideal.subset_span ha)
  · intro f hf
    have hp_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    have hM_ex : ∃ M : ℕ, (p : ℝ)⁻¹ ^ M * (dist f 0 + 1) ≤ 1 := by
      have hpos : (0 : ℝ) < (dist f 0 + 1)⁻¹ := inv_pos.mpr (by linarith [dist_nonneg (x := f) (y := 0)])
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos hp_lt
      refine ⟨M, ?_⟩
      calc (p : ℝ)⁻¹ ^ M * (dist f 0 + 1)
        _ ≤ (dist f 0 + 1)⁻¹ * (dist f 0 + 1) := mul_le_mul_of_nonneg_right hM.le (by positivity)
        _ = 1 := inv_mul_cancel₀ (by linarith [dist_nonneg (x := f) (y := 0)])
    obtain ⟨M, hM⟩ := hM_ex
    have hpow_smul : (p : TateAlgebra p n) ^ M * f = ((p : ℚ_[p]) ^ M : ℚ_[p]) • f := by
      rw [Algebra.smul_def]
      simp
    have hf_mem : (p : TateAlgebra p n) ^ M * f ∈ tateIntSubring p n := by
      rw [hpow_smul]
      intro t
      change ‖coeff t (((p : ℚ_[p]) ^ M : ℚ_[p]) • f.1)‖ ≤ 1
      rw [map_smul, smul_eq_mul, norm_mul, norm_pow, Padic.norm_p]
      calc (p : ℝ)⁻¹ ^ M * ‖coeff t f.1‖
        _ ≤ (p : ℝ)⁻¹ ^ M * (dist f 0 + 1) :=
            mul_le_mul_of_nonneg_left ((coeff_norm_le_dist_zero f t).trans (le_add_of_nonneg_right zero_le_one))
              (by positivity)
        _ ≤ 1 := hM
    let f₀ : TateInt p n := ⟨(p : TateAlgebra p n) ^ M * f, hf_mem⟩
    have hf₀_mem : f₀ ∈ I := J.mul_mem_left ((p : TateAlgebra p n) ^ M) hf
    rw [← hS] at hf₀_mem
    have hmap := Ideal.mem_map_of_mem (tateIntSubring p n).subtype hf₀_mem
    rw [Ideal.map_span] at hmap
    have hp0 : (p : ℚ_[p]) ^ M ≠ 0 := pow_ne_zero M (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hfeq : f = (((p : ℚ_[p]) ^ M)⁻¹) • (f₀ : TateAlgebra p n) := by
      have hf₀_val : (f₀ : TateAlgebra p n) = ((p : ℚ_[p]) ^ M : ℚ_[p]) • f := hpow_smul
      rw [hf₀_val, smul_smul, inv_mul_cancel₀ hp0, one_smul]
    rw [hfeq, Algebra.smul_def]
    refine Ideal.mul_mem_left _ _ ?_
    simpa [Finset.coe_image] using hmap

end TateInt

section KrullDimOne

variable {p : ℕ} [Fact p.Prime]

open OMA.S_mo_464580

noncomputable def polyToTateInt (q : Polynomial (IsLocalRing.ResidueField ℤ_[p])) : TateInt p 1 :=
  liftMvPoly ((MvPolynomial.uniqueAlgEquiv (IsLocalRing.ResidueField ℤ_[p]) (Fin 1)).symm q)

lemma polyToTateInt_redHom (q : Polynomial (IsLocalRing.ResidueField ℤ_[p])) :
    (MvPolynomial.uniqueAlgEquiv (IsLocalRing.ResidueField ℤ_[p]) (Fin 1))
      (redHom (polyToTateInt q)) = q := by
  unfold polyToTateInt
  rw [redHom_liftMvPoly, AlgEquiv.apply_symm_apply]

lemma polyToTateInt_coeff_eq_zero {q : Polynomial (IsLocalRing.ResidueField ℤ_[p])} {d : ℕ}
    (hq : ∀ i ≥ d, q.coeff i = 0) (t : Fin 1 →₀ ℕ) (ht : d ≤ t 0) :
    coeff t (polyToTateInt q).1.1 = 0 := by
  change (liftResidue (MvPolynomial.coeff t
    ((MvPolynomial.uniqueAlgEquiv (IsLocalRing.ResidueField ℤ_[p]) (Fin 1)).symm q)) : ℚ_[p]) = 0
  have hc : MvPolynomial.coeff t
      ((MvPolynomial.uniqueAlgEquiv (IsLocalRing.ResidueField ℤ_[p]) (Fin 1)).symm q) =
      q.coeff (t 0) :=
    MvPolynomial.coeff_uniqueAlgEquiv_symm _ q t
  rw [hc, hq (t 0) ht, liftResidue_zero, PadicInt.coe_zero]

lemma tateInt_one_div_rem (f₀ : TateInt p 1) (hf₀ : redHom f₀ ≠ 0) (g : TateInt p 1) :
    ∃ (q : TateInt p 1) (r : TateInt p 1),
      (∀ t : Fin 1 →₀ ℕ,
        ((MvPolynomial.uniqueAlgEquiv (IsLocalRing.ResidueField ℤ_[p]) (Fin 1)) (redHom f₀)).natDegree
          ≤ t 0 → coeff t r.1.1 = 0) ∧
      g = q * f₀ + r := by
  classical
  let e1 := MvPolynomial.uniqueAlgEquiv (IsLocalRing.ResidueField ℤ_[p]) (Fin 1)
  let fbar : Polynomial (IsLocalRing.ResidueField ℤ_[p]) := e1 (redHom f₀)
  have hfbar : fbar ≠ 0 := by
    intro h0
    apply hf₀
    exact e1.injective (by simpa [fbar] using h0)
  let d := fbar.natDegree
  have hstep : ∀ h : TateInt p 1, ∃ q₀ r₀ h' : TateInt p 1,
      (∀ t : Fin 1 →₀ ℕ, d ≤ t 0 → coeff t r₀.1.1 = 0) ∧
      h - q₀ * f₀ - r₀ = (p : TateInt p 1) * h' := by
    intro h
    let hbar := e1 (redHom h)
    let qbar := hbar / fbar
    let rbar := hbar % fbar
    let q₀ := polyToTateInt qbar
    let r₀ := polyToTateInt rbar
    have hdiv : qbar * fbar + rbar = hbar := by
      rw [mul_comm, EuclideanDomain.div_add_mod]
    have hr_deg : ∀ i ≥ d, rbar.coeff i = 0 := by
      intro i hi
      by_cases hr0 : rbar = 0
      · simp [hr0]
      · refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le ?_ hi)
        exact (Polynomial.natDegree_lt_natDegree_iff hr0).mpr (Polynomial.degree_mod_lt hbar hfbar)
    have hred : redHom (h - q₀ * f₀ - r₀) = 0 := by
      apply e1.injective
      simp only [map_sub, map_mul, map_zero]
      rw [polyToTateInt_redHom, polyToTateInt_redHom]
      change hbar - qbar * fbar - rbar = 0
      rw [← hdiv]
      ring
    obtain ⟨h', hh'⟩ := (mem_ker_redHom_iff _).mp hred
    exact ⟨q₀, r₀, h', fun t ht => polyToTateInt_coeff_eq_zero hr_deg t ht, hh'⟩
  let seq : ℕ → TateInt p 1 :=
    Nat.rec g fun _ s => (hstep s).choose_spec.choose_spec.choose
  let qseq : ℕ → TateInt p 1 := fun k => (hstep (seq k)).choose
  let rseq : ℕ → TateInt p 1 := fun k => (hstep (seq k)).choose_spec.choose
  have hr_deg : ∀ k (t : Fin 1 →₀ ℕ), d ≤ t 0 → coeff t (rseq k).1.1 = 0 :=
    fun k => (hstep (seq k)).choose_spec.choose_spec.choose_spec.1
  have hseq_eq : ∀ k, seq k - qseq k * f₀ - rseq k = (p : TateInt p 1) * seq (k + 1) :=
    fun k => (hstep (seq k)).choose_spec.choose_spec.choose_spec.2
  let q := tateIntTsum qseq
  let r := tateIntTsum rseq
  refine ⟨q, r, fun t ht => ?_, ?_⟩
  · rw [tateIntTsum_coeff]
    simp [hr_deg _ t ht]
  · rw [← sub_eq_zero]
    refine eq_zero_of_forall_pow_p_dvd _ fun M => ?_
    have htele : ∀ k, g - (∑ m ∈ Finset.range k, (p : TateInt p 1) ^ m * qseq m) * f₀ -
        ∑ m ∈ Finset.range k, (p : TateInt p 1) ^ m * rseq m =
        (p : TateInt p 1) ^ k * seq k := by
      intro k
      induction k with
      | zero => simp [seq]
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, sub_add_eq_sub_sub,
          sub_add_eq_sub_sub]
        have : g - (∑ m ∈ Finset.range k, (p : TateInt p 1) ^ m * qseq m) * f₀ -
              (p : TateInt p 1) ^ k * qseq k * f₀ -
              ∑ m ∈ Finset.range k, (p : TateInt p 1) ^ m * rseq m -
              (p : TateInt p 1) ^ k * rseq k =
            (p : TateInt p 1) ^ k * (seq k - qseq k * f₀ - rseq k) := by
          rw [mul_sub, mul_sub, ← ih]
          ring
        rw [this, hseq_eq k, pow_succ, mul_assoc]
    have hqsub := tateIntTsum_sub_partial qseq M
    have hrsub := tateIntTsum_sub_partial rseq M
    have heq : g - (q * f₀ + r) = (p : TateInt p 1) ^ M *
        (seq M - tateIntTsum (fun m => qseq (m + M)) * f₀ -
          tateIntTsum (fun m => rseq (m + M))) := by
      calc g - (q * f₀ + r)
        _ = (g - (∑ m ∈ Finset.range M, (p : TateInt p 1) ^ m * qseq m) * f₀ -
              ∑ m ∈ Finset.range M, (p : TateInt p 1) ^ m * rseq m) -
            (q - ∑ m ∈ Finset.range M, (p : TateInt p 1) ^ m * qseq m) * f₀ -
            (r - ∑ m ∈ Finset.range M, (p : TateInt p 1) ^ m * rseq m) := by ring
        _ = (p : TateInt p 1) ^ M * seq M -
            ((p : TateInt p 1) ^ M * tateIntTsum (fun m => qseq (m + M))) * f₀ -
            (p : TateInt p 1) ^ M * tateIntTsum (fun m => rseq (m + M)) := by
            rw [htele M, hqsub, hrsub]
        _ = _ := by ring
    exact ⟨_, heq⟩

lemma exists_unit_scale {f : TateAlgebra p 1} (hf : f ≠ 0) :
    ∃ (k : ℤ) (f₀ : TateInt p 1), f₀.1 = (p : ℚ_[p]) ^ k • f ∧ redHom f₀ ≠ 0 := by
  classical
  have hf_mv : f.1 ≠ 0 := fun h => hf (Subtype.ext h)
  obtain ⟨t₀, ht₀⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero f.1).mp hf_mv
  have hpos : 0 < ‖coeff t₀ f.1‖ := norm_pos_iff.mpr ht₀
  have hf_lim : Tendsto (fun t : Fin 1 →₀ ℕ => ‖coeff t f.1‖) cofinite (𝓝 0) := by
    have h : Tendsto (fun t : Fin 1 →₀ ℕ => ‖coeff t f.1‖ * t.prod fun _ m => (1 : ℝ) ^ m)
        cofinite (𝓝 0) := f.2
    have hprod : ∀ t : Fin 1 →₀ ℕ, (t.prod fun _ m => (1 : ℝ) ^ m) = 1 := fun t => by
      simp [Finsupp.prod]
    simpa [hprod] using h
  have hfin : {t : Fin 1 →₀ ℕ | ‖coeff t₀ f.1‖ ≤ ‖coeff t f.1‖}.Finite := by
    have hev : ∀ᶠ t : Fin 1 →₀ ℕ in cofinite, ‖coeff t f.1‖ < ‖coeff t₀ f.1‖ := by
      filter_upwards [Metric.tendsto_nhds.mp hf_lim ‖coeff t₀ f.1‖ hpos] with t ht
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using ht
    exact (Filter.eventually_cofinite.mp hev).subset fun t ht => not_lt.mpr ht
  have hne : hfin.toFinset.Nonempty := ⟨t₀, hfin.mem_toFinset.mpr (Set.mem_ofPred.mpr le_rfl)⟩
  obtain ⟨t₁, ht₁, hmax⟩ := hfin.toFinset.exists_max_image (fun t => ‖coeff t f.1‖) hne
  have hnorm_max : ∀ t : Fin 1 →₀ ℕ, ‖coeff t f.1‖ ≤ ‖coeff t₁ f.1‖ := by
    intro t
    by_cases ht : ‖coeff t₀ f.1‖ ≤ ‖coeff t f.1‖
    · exact hmax t (hfin.mem_toFinset.mpr ht)
    · exact (le_of_not_ge ht).trans (hmax t₀ (hfin.mem_toFinset.mpr (Set.mem_ofPred.mpr le_rfl)))
  have hc₁ : coeff t₁ f.1 ≠ 0 := by
    intro h0
    have hle := hmax t₀ (hfin.mem_toFinset.mpr (Set.mem_ofPred.mpr le_rfl))
    rw [h0, norm_zero] at hle
    linarith
  let k : ℤ := -(coeff t₁ f.1).valuation
  have hpk_norm : ‖(p : ℚ_[p]) ^ k‖ = (p : ℝ) ^ (coeff t₁ f.1).valuation := by
    simp [k]
  have hc₁_norm : ‖coeff t₁ f.1‖ = (p : ℝ) ^ (-(coeff t₁ f.1).valuation) :=
    Padic.norm_eq_zpow_neg_valuation hc₁
  have hprod_one : ‖(p : ℚ_[p]) ^ k * coeff t₁ f.1‖ = 1 := by
    rw [norm_mul, hpk_norm, hc₁_norm, ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
    simp
  have hf₀_mem : (p : ℚ_[p]) ^ k • f ∈ tateIntSubring p 1 := by
    intro t
    change ‖coeff t (((p : ℚ_[p]) ^ k : ℚ_[p]) • f.1)‖ ≤ 1
    rw [map_smul, smul_eq_mul, norm_mul]
    calc ‖(p : ℚ_[p]) ^ k‖ * ‖coeff t f.1‖
      _ ≤ ‖(p : ℚ_[p]) ^ k‖ * ‖coeff t₁ f.1‖ := mul_le_mul_of_nonneg_left (hnorm_max t) (norm_nonneg _)
      _ = 1 := by simpa [norm_mul] using hprod_one
  refine ⟨k, ⟨(p : ℚ_[p]) ^ k • f, hf₀_mem⟩, rfl, ?_⟩
  intro hred0
  have h0 := congr_arg (MvPolynomial.coeff t₁) hred0
  rw [MvPolynomial.coeff_zero] at h0
  change MvPolynomial.coeff t₁ (tateIntRed ⟨(p : ℚ_[p]) ^ k • f, hf₀_mem⟩) = 0 at h0
  rw [tateIntRed_coeff, IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd] at h0
  change ‖(p : ℚ_[p]) ^ k * coeff t₁ f.1‖ < 1 at h0
  linarith

lemma ringKrullDim_tateAlgebra_one_le : ringKrullDim (TateAlgebra p 1) ≤ 1 := by
  classical
  have : IsDomain (TateAlgebra p 1) := NoZeroDivisors.to_isDomain _
  rw [show (1 : WithBot ℕ∞) = ((1 : ℕ) : WithBot ℕ∞) by rfl, ← Ring.krullDimLE_iff,
    Ring.krullDimLE_one_iff]
  intro P hP
  by_cases hbot : P = ⊥
  · left
    subst hbot
    exact ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ => bot_le⟩
  · right
    have hne : ∃ f ∈ P, f ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (le_antisymm (fun f hf => h f hf) bot_le)
    obtain ⟨f, hfP, hf0⟩ := hne
    obtain ⟨k, f₀, hf₀_eq, hf₀_red⟩ := exists_unit_scale hf0
    have hf₀P : f₀.1 ∈ P := by
      rw [hf₀_eq, Algebra.smul_def]
      exact P.mul_mem_left _ hfP
    let e1 := MvPolynomial.uniqueAlgEquiv (IsLocalRing.ResidueField ℤ_[p]) (Fin 1)
    let d := (e1 (redHom f₀)).natDegree
    let X₀ : TateAlgebra p 1 := ⟨MvPowerSeries.X 0, isRestricted_monomial _ _ _⟩
    let gens : Finset (TateAlgebra p 1 ⧸ P) :=
      (Finset.range d).image fun i => Ideal.Quotient.mk P (X₀ ^ i)
    have hfin : Module.Finite ℚ_[p] (TateAlgebra p 1 ⧸ P) := by
      have hfg_top : (⊤ : Submodule ℚ_[p] (TateAlgebra p 1 ⧸ P)).FG := by
        refine ⟨gens, eq_top_iff.mpr ?_⟩
        intro x _
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hp_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
        have hpos : (0 : ℝ) < (dist g 0 + 1)⁻¹ := inv_pos.mpr (by linarith [dist_nonneg (x := g) (y := 0)])
        obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos hp_lt
        have hpow_smul : (p : TateAlgebra p 1) ^ M * g = ((p : ℚ_[p]) ^ M : ℚ_[p]) • g := by
          rw [Algebra.smul_def]
          simp
        have hg_mem : (p : TateAlgebra p 1) ^ M * g ∈ tateIntSubring p 1 := by
          rw [hpow_smul]
          intro t
          change ‖coeff t (((p : ℚ_[p]) ^ M : ℚ_[p]) • g.1)‖ ≤ 1
          rw [map_smul, smul_eq_mul, norm_mul, norm_pow, Padic.norm_p]
          calc (p : ℝ)⁻¹ ^ M * ‖coeff t g.1‖
            _ ≤ (p : ℝ)⁻¹ ^ M * (dist g 0 + 1) :=
                mul_le_mul_of_nonneg_left ((coeff_norm_le_dist_zero g t).trans (le_add_of_nonneg_right zero_le_one))
                  (by positivity)
            _ ≤ (dist g 0 + 1)⁻¹ * (dist g 0 + 1) := mul_le_mul_of_nonneg_right hM.le (by positivity)
            _ = 1 := inv_mul_cancel₀ (by linarith [dist_nonneg (x := g) (y := 0)])
        let g₀ : TateInt p 1 := ⟨(p : TateAlgebra p 1) ^ M * g, hg_mem⟩
        obtain ⟨q, r, hr_deg, hqr⟩ := tateInt_one_div_rem f₀ hf₀_red g₀
        have hr_sum : r.1 = ∑ i ∈ Finset.range d, (coeff (Finsupp.single 0 i) r.1.1) • (X₀ ^ i) := by
          ext1; ext t
          rw [AddSubmonoidClass.coe_finsetSum, map_sum]
          have ht_eq : t = Finsupp.single 0 (t 0) :=
            Finsupp.ext fun idx => by fin_cases idx; simp
          by_cases htd : t 0 < d
          · rw [Finset.sum_eq_single (t 0)]
            · rw [Subalgebra.coe_smul, map_smul, smul_eq_mul]
              change coeff t r.1.1 = coeff (Finsupp.single 0 (t 0)) r.1.1 *
                coeff t ((MvPowerSeries.X (0 : Fin 1)) ^ (t 0))
              have hx : coeff t ((MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) ℚ_[p]) ^ (t 0)) = 1 := by
                rw [X_pow_eq, coeff_monomial, if_pos ht_eq]
              rw [hx, mul_one, ← ht_eq]
            · intro j _ hjt
              rw [Subalgebra.coe_smul, map_smul, smul_eq_mul, SubmonoidClass.coe_pow,
                X_pow_eq, coeff_monomial]
              have hne' : Finsupp.single (0 : Fin 1) j ≠ t := by
                intro h
                apply hjt
                simpa using congr_arg (fun z : Fin 1 →₀ ℕ => z 0) h
              rw [if_neg hne'.symm, mul_zero]
            · intro hnot
              exact absurd (Finset.mem_range.mpr htd) hnot
          · have hr0 : coeff t r.1.1 = 0 := hr_deg t (not_lt.mp htd)
            rw [hr0]
            symm
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [Subalgebra.coe_smul, map_smul, smul_eq_mul, SubmonoidClass.coe_pow,
              X_pow_eq, coeff_monomial]
            have hne' : Finsupp.single (0 : Fin 1) j ≠ t := by
              intro h
              have hjd := Finset.mem_range.mp hj
              have heq := congr_arg (fun z : Fin 1 →₀ ℕ => z 0) h
              simp at heq
              omega
            rw [if_neg hne'.symm, mul_zero]
        have hp0 : (p : ℚ_[p]) ^ M ≠ 0 := pow_ne_zero M (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        have hg_eq : g = (((p : ℚ_[p]) ^ M)⁻¹ • q.1) * f₀.1 +
            ∑ i ∈ Finset.range d, (((p : ℚ_[p]) ^ M)⁻¹ * coeff (Finsupp.single 0 i) r.1.1) • (X₀ ^ i) := by
          have hg₀ : g = (((p : ℚ_[p]) ^ M)⁻¹) • g₀.1 := by
            have hg₀_val : g₀.1 = ((p : ℚ_[p]) ^ M : ℚ_[p]) • g := hpow_smul
            rw [hg₀_val, smul_smul, inv_mul_cancel₀ hp0, one_smul]
          have hqr' : g₀.1 = q.1 * f₀.1 + r.1 := congr_arg Subtype.val hqr
          rw [hg₀, hqr', smul_add]
          nth_rw 1 [hr_sum]
          rw [smul_mul_assoc, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]
        have hmk : Ideal.Quotient.mk P g =
            ∑ i ∈ Finset.range d,
              (((p : ℚ_[p]) ^ M)⁻¹ * coeff (Finsupp.single 0 i) r.1.1) • Ideal.Quotient.mk P (X₀ ^ i) := by
          conv_lhs => rw [hg_eq]
          rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (P.mul_mem_left _ hf₀P), zero_add,
            map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rfl
        rw [hmk]
        refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)
      exact ⟨hfg_top⟩
    have : IsDomain (TateAlgebra p 1 ⧸ P) := Ideal.Quotient.isDomain P
    have : Algebra.IsIntegral ℚ_[p] (TateAlgebra p 1 ⧸ P) := Algebra.IsIntegral.of_finite _ _
    exact Ideal.Quotient.maximal_of_isField P
      (isField_of_isIntegral_of_isField' (R := ℚ_[p]) (S := TateAlgebra p 1 ⧸ P)
        (Field.toIsField ℚ_[p]))

end KrullDimOne

section KrullDimTwo

variable {p : ℕ} [Fact p.Prime]

open OMA.S_mo_464580

lemma two_le_ringKrullDim_tateAlgebra_two : (2 : WithBot ℕ∞) ≤ ringKrullDim (TateAlgebra p 2) := by
  have : IsDomain (TateAlgebra p 1) := NoZeroDivisors.to_isDomain _
  have : IsDomain (TateAlgebra p 2) := NoZeroDivisors.to_isDomain _
  let X₀ : TateAlgebra p 2 := ⟨MvPowerSeries.X 0, isRestricted_monomial _ _ _⟩
  let X₁ : TateAlgebra p 2 := ⟨MvPowerSeries.X 1, isRestricted_monomial _ _ _⟩
  let a0 : Fin 2 → MvPowerSeries (Fin 1) ℚ_[p] := ![0, MvPowerSeries.X 0]
  let ev0_mv : MvPowerSeries (Fin 2) ℚ_[p] →ₐ[ℚ_[p]] MvPowerSeries (Fin 1) ℚ_[p] :=
    MvPowerSeries.substAlgHom (a := a0)
      ⟨fun s => by fin_cases s <;> simp [a0], fun d => Set.toFinite _⟩
  have hev0_coeff : ∀ (f : TateAlgebra p 2) (e : Fin 1 →₀ ℕ),
      coeff e (ev0_mv f.1) = coeff (Finsupp.single 1 (e 0)) f.1 := by
    intro f e
    dsimp only [ev0_mv]
    rw [coe_substAlgHom, coeff_subst ⟨fun s => by fin_cases s <;> simp [a0], fun d => Set.toFinite _⟩]
    rw [finsum_eq_single _ (Finsupp.single 1 (e 0))]
    · have hprod_eq : (Finsupp.single (1 : Fin 2) (e 0)).prod
          (fun s k => (a0 s) ^ k) =
          (MvPowerSeries.X (0 : Fin 1)) ^ (e 0) := by
        rw [Finsupp.prod_single_index (h := fun s k => (a0 s) ^ k) (pow_zero _)]
        rfl
      rw [hprod_eq, X_pow_eq, coeff_monomial]
      have he : Finsupp.single (0 : Fin 1) (e 0) = e :=
        Finsupp.ext fun idx => by fin_cases idx; simp
      rw [if_pos he.symm, smul_eq_mul, mul_one]
    · intro d hd
      by_cases hd0 : d 0 = 0
      · have hd_eq : d = Finsupp.single 1 (d 1) :=
          Finsupp.ext fun idx => by fin_cases idx <;> simp [hd0]
        have hprod_eq : d.prod (fun s k => (a0 s) ^ k) =
            (MvPowerSeries.X (0 : Fin 1)) ^ (d 1) := by
          rw [hd_eq, Finsupp.prod_single_index (h := fun s k => (a0 s) ^ k) (pow_zero _)]
          simp [a0]
        rw [hprod_eq, X_pow_eq, coeff_monomial]
        have hne : Finsupp.single (0 : Fin 1) (d 1) ≠ e := by
          intro h
          apply hd
          rw [hd_eq]
          congr 1
          simpa using congr_arg (fun z : Fin 1 →₀ ℕ => z 0) h
        rw [if_neg hne.symm, smul_zero]
      · have hprod_zero : d.prod (fun s k => (a0 s) ^ k) = 0 := by
          refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hd0) ?_
          simp [a0, zero_pow hd0]
        rw [hprod_zero, map_zero, smul_zero]
  have hev0_mem : ∀ f : TateAlgebra p 2,
      IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (ev0_mv f.1) := by
    intro f
    rw [IsRestricted]
    have hprod : ∀ t : Fin 1 →₀ ℕ, (t.prod fun _ m => (1 : ℝ) ^ m) = 1 := fun t => by
      simp [Finsupp.prod]
    simp_rw [hprod, mul_one, hev0_coeff]
    have hft : Tendsto (fun t : Fin 2 →₀ ℕ => ‖coeff t f.1‖) cofinite (𝓝 0) := by
      have h : Tendsto (fun t : Fin 2 →₀ ℕ => ‖coeff t f.1‖ * t.prod fun _ m => (1 : ℝ) ^ m)
          cofinite (𝓝 0) := f.2
      have hprod2 : ∀ t : Fin 2 →₀ ℕ, (t.prod fun _ m => (1 : ℝ) ^ m) = 1 := fun t => by
        simp [Finsupp.prod]
      simpa [hprod2] using h
    refine hft.comp ?_
    refine Function.Injective.tendsto_cofinite fun a b hab => ?_
    exact Finsupp.ext fun idx => by
      fin_cases idx
      simpa using congr_arg (fun z : Fin 2 →₀ ℕ => z 1) hab
  let ev0 : TateAlgebra p 2 →ₐ[ℚ_[p]] TateAlgebra p 1 :=
    { toFun := fun f => ⟨ev0_mv f.1, hev0_mem f⟩
      map_one' := by ext1; exact map_one ev0_mv
      map_mul' := fun f g => by ext1; exact map_mul ev0_mv f.1 g.1
      map_zero' := by ext1; exact map_zero ev0_mv
      map_add' := fun f g => by ext1; exact map_add ev0_mv f.1 g.1
      commutes' := fun r => by ext1; exact ev0_mv.commutes r }
  let ev01 : TateAlgebra p 2 →ₐ[ℚ_[p]] ℚ_[p] :=
    { toFun := fun f => constantCoeff f.1
      map_one' := map_one constantCoeff
      map_mul' := fun f g => map_mul constantCoeff f.1 g.1
      map_zero' := map_zero constantCoeff
      map_add' := fun f g => map_add constantCoeff f.1 g.1
      commutes' := fun r => constantCoeff_C r }
  let P₀ : PrimeSpectrum (TateAlgebra p 2) := ⟨⊥, Ideal.isPrime_bot⟩
  let P₁ : PrimeSpectrum (TateAlgebra p 2) := ⟨RingHom.ker ev0.toRingHom, RingHom.ker_isPrime _⟩
  let P₂ : PrimeSpectrum (TateAlgebra p 2) := ⟨RingHom.ker ev01.toRingHom, RingHom.ker_isPrime _⟩
  have hP01 : P₀ < P₁ := by
    refine lt_of_le_of_ne (show P₀.asIdeal ≤ P₁.asIdeal from bot_le) fun h => ?_
    have h' : P₀.asIdeal = P₁.asIdeal := congr_arg PrimeSpectrum.asIdeal h
    have hX0 : X₀ ∈ RingHom.ker ev0.toRingHom := by
      rw [RingHom.mem_ker]
      ext1; ext e
      change coeff e (ev0_mv X₀.1) = coeff e 0
      rw [hev0_coeff, coeff_zero]
      change coeff (Finsupp.single 1 (e 0)) (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ_[p]) = 0
      have hne : Finsupp.single (1 : Fin 2) (e 0) ≠ Finsupp.single 0 1 := fun h => by
        have := congr_arg (fun z : Fin 2 →₀ ℕ => z 0) h
        simp at this
      rw [coeff_X, if_neg hne]
    have hX0_zero : X₀ = 0 := by
      have hx : X₀ ∈ P₀.asIdeal := by
        change X₀ ∈ P₁.asIdeal at hX0
        rwa [← h'] at hX0
      simpa [P₀] using hx
    have h1 : (1 : ℚ_[p]) = 0 := by
      have := congr_arg (fun z : TateAlgebra p 2 => coeff (Finsupp.single 0 1) z.1) hX0_zero
      simp [X₀, coeff_X] at this
    exact one_ne_zero h1
  have hP12 : P₁ < P₂ := by
    refine lt_of_le_of_ne ?_ ?_
    · change P₁.asIdeal ≤ P₂.asIdeal
      intro f hf
      rw [RingHom.mem_ker] at hf ⊢
      have h0 : coeff (0 : Fin 1 →₀ ℕ) (ev0 f).1 = 0 := by
        change coeff 0 (ev0.toRingHom f).1 = 0
        rw [hf]; simp
      have hc0 : coeff (0 : Fin 1 →₀ ℕ) (ev0_mv f.1) = 0 := h0
      rw [hev0_coeff] at hc0
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_zero] at hc0
      exact hc0
    · intro h
      have h' : P₁.asIdeal = P₂.asIdeal := congr_arg PrimeSpectrum.asIdeal h
      have hX1_P2 : X₁ ∈ RingHom.ker ev01.toRingHom := by
        rw [RingHom.mem_ker]
        change constantCoeff (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℚ_[p]) = 0
        exact constantCoeff_X _
      have hX1_P1 : X₁ ∈ RingHom.ker ev0.toRingHom := by
        change X₁ ∈ P₁.asIdeal
        rw [h']
        exact hX1_P2
      rw [RingHom.mem_ker] at hX1_P1
      have h1 : (1 : ℚ_[p]) = 0 := by
        have hzero := congr_arg (fun z : TateAlgebra p 1 => coeff (Finsupp.single 0 1) z.1) hX1_P1
        change coeff (Finsupp.single 0 1) (ev0_mv X₁.1) = 0 at hzero
        rw [hev0_coeff] at hzero
        simp [X₁, coeff_X] at hzero
      exact one_ne_zero h1
  let L : LTSeries (PrimeSpectrum (TateAlgebra p 2)) :=
    { length := 2
      toFun := ![P₀, P₁, P₂]
      step := fun i => by fin_cases i <;> [exact hP01; exact hP12] }
  exact (Order.LTSeries.length_le_krullDim L).trans_eq' rfl

end KrullDimTwo

section Counterexample

open OMA.S_mo_464580
open Classical

instance factPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def Bseq (r : ℕ) : ℕ := 2 ^ (r ^ 2)

lemma Bseq_strictMono : StrictMono Bseq := by
  intro a b hab
  exact Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_left hab (by norm_num))

lemma Bseq_ge_two {r : ℕ} (hr : 1 ≤ r) : 2 ≤ Bseq r := by
  calc 2 = 2 ^ (1 ^ 2) := by norm_num
    _ ≤ 2 ^ (r ^ 2) := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left hr 2)

lemma Bseq_succ (k : ℕ) : Bseq (k + 1) = 2 ^ (2 * k + 1) * Bseq k := by
  simp only [Bseq]
  rw [← pow_add]
  congr 1
  ring

noncomputable def f₀_series : MvPowerSeries (Fin 1) ℚ_[2] :=
  fun t => if h : ∃ r : ℕ, 1 ≤ r ∧ t 0 = Bseq r then (2 : ℚ_[2]) ^ h.choose else 0

lemma coeff_f₀_Bseq {r : ℕ} (hr : 1 ≤ r) :
    coeff (Finsupp.single 0 (Bseq r)) f₀_series = (2 : ℚ_[2]) ^ r := by
  have hex : ∃ s : ℕ, 1 ≤ s ∧ (Finsupp.single (0 : Fin 1) (Bseq r)) 0 = Bseq s := ⟨r, hr, by simp⟩
  change (if h : ∃ s : ℕ, 1 ≤ s ∧ (Finsupp.single (0 : Fin 1) (Bseq r)) 0 = Bseq s
    then (2 : ℚ_[2]) ^ h.choose else 0) = (2 : ℚ_[2]) ^ r
  rw [dif_pos hex]
  congr 1
  exact Bseq_strictMono.injective (by simpa using hex.choose_spec.2.symm)

lemma coeff_f₀_eq_zero_iff (t : Fin 1 →₀ ℕ) :
    coeff t f₀_series = 0 ↔ ¬ ∃ r : ℕ, 1 ≤ r ∧ t 0 = Bseq r := by
  change (if h : ∃ r : ℕ, 1 ≤ r ∧ t 0 = Bseq r then (2 : ℚ_[2]) ^ h.choose else 0) = 0 ↔ _
  split_ifs with h
  · simp [h]
  · simp [h]

lemma coeff_f₀_ne_zero {t : Fin 1 →₀ ℕ} (ht : coeff t f₀_series ≠ 0) :
    ∃ r : ℕ, 1 ≤ r ∧ t 0 = Bseq r ∧ coeff t f₀_series = (2 : ℚ_[2]) ^ r := by
  have hex : ∃ r : ℕ, 1 ≤ r ∧ t 0 = Bseq r := by
    by_contra h
    exact ht ((coeff_f₀_eq_zero_iff t).mpr h)
  have ht_eq : t = Finsupp.single 0 (Bseq hex.choose) :=
    Finsupp.ext fun idx => by fin_cases idx; simpa using hex.choose_spec.2
  refine ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, ?_⟩
  have h1 := coeff_f₀_Bseq hex.choose_spec.1
  rwa [← ht_eq] at h1

lemma f₀_isRestricted : IsRestricted (fun _ : Fin 1 => (1 : ℝ)) f₀_series := by
  rw [IsRestricted]
  have hprod : ∀ t : Fin 1 →₀ ℕ, (t.prod fun _ m => (1 : ℝ) ^ m) = 1 := fun t => by
    simp [Finsupp.prod]
  simp_rw [hprod, mul_one]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp_lt : (2 : ℝ)⁻¹ < 1 := by norm_num
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε hp_lt
  have hfin : {t : Fin 1 →₀ ℕ | t 0 < Bseq R}.Finite := by
    have hbij : {t : Fin 1 →₀ ℕ | t 0 < Bseq R} ⊆
        (Finset.range (Bseq R)).image (fun m => Finsupp.single (0 : Fin 1) m) := by
      intro t ht
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨t 0, Finset.mem_range.mpr ht, ?_⟩
      exact Finsupp.ext fun idx => by fin_cases idx; simp
    exact (Finset.finite_toSet _).subset hbij
  rw [eventually_cofinite]
  refine hfin.subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, not_lt] at ht ⊢
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at ht
  by_contra hlt
  rw [not_lt] at hlt
  apply not_lt.mpr ht
  by_cases hex : ∃ r : ℕ, 1 ≤ r ∧ t 0 = Bseq r
  · have hlt' : Bseq R ≤ t 0 := hlt
    have hr_ge : R ≤ hex.choose := by
      by_contra hnot
      have := Bseq_strictMono (lt_of_not_ge hnot)
      linarith [hex.choose_spec.2]
    change ‖if h : ∃ r : ℕ, 1 ≤ r ∧ t 0 = Bseq r then (2 : ℚ_[2]) ^ h.choose else 0‖ < ε
    rw [dif_pos hex, norm_pow, show ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ by simpa using Padic.norm_p (p := 2)]
    exact (pow_le_pow_of_le_one (by positivity) hp_lt.le hr_ge).trans_lt hR
  · change ‖if h : ∃ r : ℕ, 1 ≤ r ∧ t 0 = Bseq r then (2 : ℚ_[2]) ^ h.choose else 0‖ < ε
    rw [dif_neg hex, norm_zero]
    exact hε

noncomputable def f₀ : TateAlgebra 2 1 := ⟨f₀_series, f₀_isRestricted⟩

lemma constantCoeff_f₀ : constantCoeff f₀_series = 0 := by
  change coeff 0 f₀_series = 0
  rw [coeff_f₀_eq_zero_iff]
  rintro ⟨r, hr, h0⟩
  have := Bseq_ge_two hr
  simp at h0
  omega

noncomputable def substVec : Fin 2 → MvPowerSeries (Fin 1) ℚ_[2] :=
  ![(2 : ℚ_[2]) • MvPowerSeries.X 0, f₀_series]

lemma hasSubst_substVec : HasSubst substVec :=
  ⟨fun s => by fin_cases s <;> simp [substVec, constantCoeff_f₀], fun d => Set.toFinite _⟩

lemma substVec_prod_eq (d : Fin 2 →₀ ℕ) :
    (d.prod fun s k => (substVec s) ^ k) = (substVec 0) ^ (d 0) * (substVec 1) ^ (d 1) := by
  rw [Finsupp.prod]
  rw [Finset.prod_subset (Finset.subset_univ _) (fun s _ hs => by
    simp [Finsupp.notMem_support_iff.mp hs])]
  simp [Fin.prod_univ_two]

lemma coeff_substVec_norm_le (s : Fin 2) (e : Fin 1 →₀ ℕ) :
    ‖coeff e (substVec s)‖ ≤ (2 : ℝ)⁻¹ := by
  classical
  have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
  fin_cases s
  · change ‖coeff e ((2 : ℚ_[2]) • MvPowerSeries.X 0)‖ ≤ (2 : ℝ)⁻¹
    rw [map_smul, smul_eq_mul, coeff_X]
    split_ifs
    · rw [mul_one, hnorm2]
    · simp
  · change ‖f₀_series e‖ ≤ (2 : ℝ)⁻¹
    unfold f₀_series
    split_ifs with hex
    · rw [norm_pow, hnorm2]
      calc (2 : ℝ)⁻¹ ^ hex.choose ≤ (2 : ℝ)⁻¹ ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hex.choose_spec.1
        _ = (2 : ℝ)⁻¹ := pow_one _
    · rw [norm_zero]
      norm_num

lemma substVec_prod_norm_le (d : Fin 2 →₀ ℕ) (e : Fin 1 →₀ ℕ) :
    ‖coeff e (d.prod fun s k => (substVec s) ^ k)‖ ≤ (2 : ℝ)⁻¹ ^ (d 0 + d 1) := by
  rw [substVec_prod_eq]
  have hpow : ∀ (u : MvPowerSeries (Fin 1) ℚ_[2]) (hu : ∀ t, ‖coeff t u‖ ≤ (2 : ℝ)⁻¹)
      (k : ℕ) (t : Fin 1 →₀ ℕ), ‖coeff t (u ^ k)‖ ≤ (2 : ℝ)⁻¹ ^ k := by
    intro u hu k
    induction k with
    | zero =>
      intro t
      rw [pow_zero, coeff_one]
      split_ifs <;> simp
    | succ k ih =>
      intro t
      rw [pow_succ, coeff_mul]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ => by
        rw [norm_mul, pow_succ]
        exact mul_le_mul (ih x.1) (hu x.2) (norm_nonneg _) (by positivity)
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ => by
    rw [norm_mul, pow_add]
    exact mul_le_mul (hpow _ (coeff_substVec_norm_le 0) (d 0) x.1)
      (hpow _ (coeff_substVec_norm_le 1) (d 1) x.2) (norm_nonneg _) (by positivity)

lemma substVec_mem_tate (g : TateAlgebra 2 2) :
    IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (substAlgHom (R := ℚ_[2]) hasSubst_substVec g.1) := by
  rw [IsRestricted]
  have hprod : ∀ t : Fin 1 →₀ ℕ, (t.prod fun _ m => (1 : ℝ) ^ m) = 1 := fun t => by
    simp [Finsupp.prod]
  simp_rw [hprod, mul_one]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp_lt : (2 : ℝ)⁻¹ < 1 := by norm_num
  have hpos : (0 : ℝ) < ε / (dist g 0 + 1) := div_pos hε (by linarith [dist_nonneg (x := g) (y := 0)])
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos hp_lt
  let D_small : Finset (Fin 2 →₀ ℕ) :=
    ((Finset.range M).product (Finset.range M)).image fun p =>
      Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  have hD_res : ∀ d ∈ D_small,
      IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (d.prod fun s k => (substVec s) ^ k) := by
    intro d _
    rw [substVec_prod_eq]
    have hs0 : IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (substVec 0) := by
      change IsRestricted _ ((2 : ℚ_[2]) • MvPowerSeries.X 0)
      rw [smul_eq_C_mul]
      exact isRestricted.mul _ (isRestricted_C _ (2 : ℚ_[2])) (isRestricted_monomial _ _ _)
    have hs1 : IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (substVec 1) := f₀_isRestricted
    have hpow0 : ∀ k, IsRestricted (fun _ : Fin 1 => (1 : ℝ)) ((substVec 0) ^ k) := fun k => by
      induction k with
      | zero => simpa using isRestricted_one _
      | succ k ih => rw [pow_succ]; exact isRestricted.mul _ ih hs0
    have hpow1 : ∀ k, IsRestricted (fun _ : Fin 1 => (1 : ℝ)) ((substVec 1) ^ k) := fun k => by
      induction k with
      | zero => simpa using isRestricted_one _
      | succ k ih => rw [pow_succ]; exact isRestricted.mul _ ih hs1
    exact isRestricted.mul _ (hpow0 _) (hpow1 _)
  have hev : ∀ᶠ e : Fin 1 →₀ ℕ in cofinite,
      ∀ d ∈ D_small, ‖coeff d g.1 * coeff e (d.prod fun s k => (substVec s) ^ k)‖ < ε := by
    rw [eventually_all_finset]
    intro d hd
    have hd_lim : Tendsto (fun e : Fin 1 →₀ ℕ => ‖coeff e (d.prod fun s k => (substVec s) ^ k)‖)
        cofinite (𝓝 0) := by
      have h := hD_res d hd
      rw [IsRestricted] at h
      simpa [hprod] using h
    have hmul := tendsto_const_nhds (x := ‖coeff d g.1‖) |>.mul hd_lim
    rw [mul_zero] at hmul
    filter_upwards [Metric.tendsto_nhds.mp hmul ε hε] with e he
    simpa [Real.dist_eq, norm_mul, abs_of_nonneg (norm_nonneg _)] using he
  filter_upwards [hev] with e he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  rw [coe_substAlgHom, coeff_subst hasSubst_substVec]
  rw [finsum_eq_sum _ (coeff_subst_finite hasSubst_substVec g.1 e)]
  set supp := (coeff_subst_finite hasSubst_substVec g.1 e).toFinset
  by_cases hne : supp.Nonempty
  · refine (hne.norm_sum_le_sup'_norm _).trans_lt ?_
    rw [Finset.sup'_lt_iff]
    intro d _
    by_cases hd : d ∈ D_small
    · simpa [smul_eq_mul] using he d hd
    · have hM_le : M ≤ d 0 + d 1 := by
        by_contra hnot
        apply hd
        rw [Finset.mem_image]
        refine ⟨(d 0, d 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, ?_⟩
        ext i; fin_cases i <;> simp
      calc ‖coeff d g.1 • coeff e (d.prod fun s k => substVec s ^ k)‖
        _ = ‖coeff d g.1‖ * ‖coeff e (d.prod fun s k => substVec s ^ k)‖ := by
            rw [smul_eq_mul, norm_mul]
        _ ≤ dist g 0 * (2 : ℝ)⁻¹ ^ (d 0 + d 1) :=
            mul_le_mul (coeff_norm_le_dist_zero g d) (substVec_prod_norm_le d e)
              (norm_nonneg _) dist_nonneg
        _ ≤ (dist g 0 + 1) * (2 : ℝ)⁻¹ ^ M :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one)
              (pow_le_pow_of_le_one (by positivity) hp_lt.le hM_le) (by positivity)
              (by linarith [dist_nonneg (x := g) (y := 0)])
        _ < (dist g 0 + 1) * (ε / (dist g 0 + 1)) :=
            mul_lt_mul_of_pos_left hM (by linarith [dist_nonneg (x := g) (y := 0)])
        _ = ε := mul_div_cancel₀ _ (by linarith [dist_nonneg (x := g) (y := 0)])
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
    exact hε

noncomputable def counterexampleHom : TateAlgebra 2 2 →ₐ[ℚ_[2]] TateAlgebra 2 1 where
  toFun g := ⟨substAlgHom (R := ℚ_[2]) hasSubst_substVec g.1, substVec_mem_tate g⟩
  map_one' := by ext1; exact map_one (substAlgHom (R := ℚ_[2]) hasSubst_substVec)
  map_mul' f g := by ext1; exact map_mul (substAlgHom (R := ℚ_[2]) hasSubst_substVec) f.1 g.1
  map_zero' := by ext1; exact map_zero (substAlgHom (R := ℚ_[2]) hasSubst_substVec)
  map_add' f g := by ext1; exact map_add (substAlgHom (R := ℚ_[2]) hasSubst_substVec) f.1 g.1
  commutes' r := by ext1; exact (substAlgHom (R := ℚ_[2]) hasSubst_substVec).commutes r

lemma counterexampleHom_continuous : Continuous counterexampleHom := by
  have hnorm : ∀ g : TateAlgebra 2 2, dist (counterexampleHom g) 0 ≤ dist g 0 := by
    intro g
    refine dist_zero_le_of_forall dist_nonneg fun e => ?_
    change ‖coeff e (substAlgHom (R := ℚ_[2]) hasSubst_substVec g.1)‖ ≤ dist g 0
    rw [coe_substAlgHom, coeff_subst hasSubst_substVec,
      finsum_eq_sum _ (coeff_subst_finite hasSubst_substVec g.1 e)]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg dist_nonneg fun d _ => ?_
    rw [smul_eq_mul, norm_mul]
    calc ‖coeff d g.1‖ * ‖coeff e (d.prod fun s k => substVec s ^ k)‖
      _ ≤ dist g 0 * (2 : ℝ)⁻¹ ^ (d 0 + d 1) :=
          mul_le_mul (coeff_norm_le_dist_zero g d) (substVec_prod_norm_le d e)
            (norm_nonneg _) dist_nonneg
      _ ≤ dist g 0 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) (by norm_num)) dist_nonneg
      _ = dist g 0 := mul_one _
  rw [Metric.continuous_iff]
  intro g ε hε
  refine ⟨ε, hε, fun g' hg' => ?_⟩
  have hdist_eq : dist (counterexampleHom g') (counterexampleHom g) =
      dist (counterexampleHom (g' - g)) 0 := by
    change gaussNorm _ _ ((counterexampleHom g').1 - (counterexampleHom g).1) =
      gaussNorm _ _ ((counterexampleHom (g' - g)).1 - 0)
    rw [sub_zero, map_sub]
    rfl
  have hg'_eq : dist (g' - g) 0 = dist g' g := by
    change gaussNorm _ _ ((g' - g).1 - 0) = gaussNorm _ _ (g'.1 - g.1)
    rw [sub_zero]
    rfl
  rw [hdist_eq]
  exact (hnorm (g' - g)).trans_lt (hg'_eq.symm ▸ hg')

lemma coeff_pow_f₀_nonzero (j m : ℕ) (h : coeff (Finsupp.single 0 m) (f₀_series ^ j) ≠ 0) :
    ∃ r : Fin j → ℕ, (∀ s, 1 ≤ r s) ∧ (∑ s, Bseq (r s) = m) ∧
      ‖coeff (Finsupp.single 0 m) (f₀_series ^ j)‖ ≤ (2 : ℝ)⁻¹ ^ (∑ s, r s) := by
  induction j generalizing m with
  | zero =>
    rw [pow_zero, coeff_one] at h ⊢
    by_cases hm : m = 0
    · subst hm
      refine ⟨Fin.elim0, fun s => s.elim0, by simp, by simp⟩
    · have hne : Finsupp.single (0 : Fin 1) m ≠ 0 := by
        intro hz
        apply hm
        simpa using congr_arg (fun z : Fin 1 →₀ ℕ => z 0) hz
      exact absurd (if_neg hne) h
  | succ j ih =>
    rw [pow_succ, coeff_mul] at h ⊢
    set S := Finset.antidiagonal (Finsupp.single (0 : Fin 1) m)
    have hS : S.Nonempty := ⟨(0, Finsupp.single 0 m), Finset.mem_antidiagonal.mpr (zero_add _)⟩
    obtain ⟨p, hpS, hp_max⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hS
      (fun x => coeff x.1 (f₀_series ^ j) * coeff x.2 f₀_series)
    have hp_ne : coeff p.1 (f₀_series ^ j) * coeff p.2 f₀_series ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hp_max
      exact h (norm_eq_zero.mp (le_antisymm hp_max (norm_nonneg _)))
    have hp1_ne : coeff p.1 (f₀_series ^ j) ≠ 0 := left_ne_zero_of_mul hp_ne
    have hp2_ne : coeff p.2 f₀_series ≠ 0 := right_ne_zero_of_mul hp_ne
    have hp1_eq : p.1 = Finsupp.single 0 (p.1 0) :=
      Finsupp.ext fun idx => by fin_cases idx; simp
    have hp2_eq : p.2 = Finsupp.single 0 (p.2 0) :=
      Finsupp.ext fun idx => by fin_cases idx; simp
    have hsum_ab : p.1 0 + p.2 0 = m := by
      have := congr_arg (fun z : Fin 1 →₀ ℕ => z 0) (Finset.mem_antidiagonal.mp hpS)
      simpa using this
    obtain ⟨r, hr_ge, hr_sum, hr_norm⟩ := ih (p.1 0) (hp1_eq ▸ hp1_ne)
    obtain ⟨r', hr'_ge, hr'_eq, hr'_coeff⟩ := coeff_f₀_ne_zero hp2_ne
    let r_new : Fin (j + 1) → ℕ := Fin.snoc r r'
    refine ⟨r_new, ?_, ?_, ?_⟩
    · intro s
      refine Fin.lastCases ?_ (fun i => ?_) s
      · simpa [r_new] using hr'_ge
      · simpa [r_new] using hr_ge i
    · rw [Fin.sum_univ_castSucc]
      simpa [r_new, hr_sum, ← hr'_eq] using hsum_ab
    · refine hp_max.trans ?_
      have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
      have hsum_r : ∑ s, r_new s = (∑ s, r s) + r' := by
        rw [Fin.sum_univ_castSucc]
        simp [r_new]
      rw [norm_mul, hp1_eq, hr'_coeff, norm_pow, hnorm2, hsum_r, pow_add]
      exact mul_le_mul_of_nonneg_right hr_norm (pow_nonneg (by norm_num) r')

lemma coeff_pow_f₀_exact (k j₀ : ℕ) (hk : 1 ≤ k) (hB : j₀ * Bseq k < Bseq (k + 1)) :
    ∀ j ≤ j₀, coeff (Finsupp.single 0 (j * Bseq k)) (f₀_series ^ j) = (2 : ℚ_[2]) ^ (j * k) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, coeff_mul]
    let p₀ : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) :=
      (Finsupp.single 0 (j * Bseq k), Finsupp.single 0 (Bseq k))
    have hp₀_mem : p₀ ∈ Finset.antidiagonal (Finsupp.single (0 : Fin 1) ((j + 1) * Bseq k)) := by
      rw [Finset.mem_antidiagonal, ← Finsupp.single_add, add_mul, one_mul]
    rw [Finset.sum_eq_single p₀]
    · rw [ih (Nat.le_of_succ_le hj), coeff_f₀_Bseq hk, ← pow_add, add_mul, one_mul]
    · intro p hp hne
      have hp_sum : p.1 0 + p.2 0 = (j + 1) * Bseq k := by
        have := congr_arg (fun z : Fin 1 →₀ ℕ => z 0) (Finset.mem_antidiagonal.mp hp)
        simpa using this
      by_cases h1 : coeff p.1 (f₀_series ^ j) = 0
      · simp [h1]
      · by_cases h2 : coeff p.2 f₀_series = 0
        · simp [h2]
        · obtain ⟨r', hr'_ge, hr'_eq, _⟩ := coeff_f₀_ne_zero h2
          have hp1_eq : p.1 = Finsupp.single 0 (p.1 0) :=
            Finsupp.ext fun idx => by fin_cases idx; simp
          obtain ⟨r, hr_ge, hr_sum, _⟩ := coeff_pow_f₀_nonzero j (p.1 0) (hp1_eq ▸ h1)
          have hj1_le : (j + 1) * Bseq k ≤ j₀ * Bseq k := Nat.mul_le_mul_right _ hj
          have hr'_le : r' ≤ k := by
            by_contra hnot
            have hlt : Bseq (k + 1) ≤ Bseq r' := Bseq_strictMono.monotone (by omega)
            omega
          have hp2_le : p.2 0 ≤ Bseq k := hr'_eq ▸ Bseq_strictMono.monotone hr'_le
          have hr_le : ∀ s, r s ≤ k := by
            intro s
            by_contra hnot
            have hlt : Bseq (k + 1) ≤ Bseq (r s) := Bseq_strictMono.monotone (by omega)
            have h1' : Bseq (r s) ≤ ∑ i : Fin j, Bseq (r i) :=
              Finset.single_le_sum (fun i _ => Nat.zero_le (Bseq (r i))) (Finset.mem_univ s)
            omega
          have hp1_le : p.1 0 ≤ j * Bseq k := by
            calc p.1 0 = ∑ s : Fin j, Bseq (r s) := hr_sum.symm
              _ ≤ ∑ _s : Fin j, Bseq k := Finset.sum_le_sum fun s _ => Bseq_strictMono.monotone (hr_le s)
              _ = j * Bseq k := by simp
          have hj_mul : (j + 1) * Bseq k = j * Bseq k + Bseq k := by ring
          have hp1_val : p.1 0 = j * Bseq k := by omega
          have hp2_val : p.2 0 = Bseq k := by omega
          apply False.elim
          apply hne
          refine Prod.ext ?_ ?_
          · exact Finsupp.ext fun idx => by fin_cases idx; simpa [p₀] using hp1_val
          · exact Finsupp.ext fun idx => by fin_cases idx; simpa [p₀] using hp2_val
    · intro hnot
      exact absurd hp₀_mem hnot

lemma coeff_substVec_prod_eq {i j m : ℕ} (hi : i ≤ m) :
    coeff (Finsupp.single 0 m) ((substVec 0) ^ i * (substVec 1) ^ j) =
      (2 : ℚ_[2]) ^ i * coeff (Finsupp.single 0 (m - i)) (f₀_series ^ j) := by
  have hs0 : (substVec 0) ^ i = (2 : ℚ_[2]) ^ i • (MvPowerSeries.X (0 : Fin 1)) ^ i := by
    change ((2 : ℚ_[2]) • MvPowerSeries.X 0) ^ i = _
    rw [smul_pow]
  rw [hs0, smul_mul_assoc, map_smul, smul_eq_mul, X_pow_eq]
  congr 1
  rw [coeff_mul, Finset.sum_eq_single (Finsupp.single 0 i, Finsupp.single 0 (m - i))]
  · rw [coeff_monomial, if_pos rfl, one_mul]
    rfl
  · intro p hp hne
    rw [coeff_monomial]
    split_ifs with hpi
    · apply False.elim
      apply hne
      have hp_sum : p.1 + p.2 = Finsupp.single 0 m := Finset.mem_antidiagonal.mp hp
      refine Prod.ext ?_ ?_
      · simp [← hpi]
      · refine Finsupp.ext fun idx => ?_
        fin_cases idx
        have hsum0 := congr_arg (fun z : Fin 1 →₀ ℕ => z 0) hp_sum
        have h10 := congr_arg (fun z : Fin 1 →₀ ℕ => z 0) hpi
        simp at hsum0 h10 ⊢
        omega
    · rw [zero_mul]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_antidiagonal, ← Finsupp.single_add]
    congr 1
    omega

lemma coeff_substVec_prod_lt {i j m : ℕ} (hi : m < i) :
    coeff (Finsupp.single 0 m) ((substVec 0) ^ i * (substVec 1) ^ j) = 0 := by
  have hs0 : (substVec 0) ^ i = (2 : ℚ_[2]) ^ i • (MvPowerSeries.X (0 : Fin 1)) ^ i := by
    change ((2 : ℚ_[2]) • MvPowerSeries.X 0) ^ i = _
    rw [smul_pow]
  rw [hs0, smul_mul_assoc, map_smul, smul_eq_mul, X_pow_eq, coeff_mul]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp => ?_)
  rw [coeff_monomial]
  split_ifs with hpi
  · exfalso
    have hp_sum := congr_arg (fun z : Fin 1 →₀ ℕ => z 0) (Finset.mem_antidiagonal.mp hp)
    have h10 := congr_arg (fun z : Fin 1 →₀ ℕ => z 0) hpi
    simp at hp_sum h10
    omega
  · rw [zero_mul]

lemma counterexampleHom_ker_eq_bot : RingHom.ker counterexampleHom.toRingHom = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro g hg
  rw [RingHom.mem_ker] at hg
  by_contra hg_ne
  have hφg : counterexampleHom g = 0 := hg
  -- Scale `g` into `TateInt 2 2`
  have hp_lt : (2 : ℝ)⁻¹ < 1 := by norm_num
  have hpos : (0 : ℝ) < (dist g 0 + 1)⁻¹ := inv_pos.mpr (by linarith [dist_nonneg (x := g) (y := 0)])
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos hp_lt
  let g₀ : TateAlgebra 2 2 := ((2 : ℚ_[2]) ^ M) • g
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    apply hg_ne
    have hpow0 : (2 : ℚ_[2]) ^ M ≠ 0 := pow_ne_zero M (by norm_num)
    rw [← one_smul ℚ_[2] g, ← inv_mul_cancel₀ hpow0, mul_smul,
      show ((2 : ℚ_[2]) ^ M) • g = g₀ from rfl, h0, smul_zero]
  have hφg₀ : counterexampleHom g₀ = 0 := by
    change counterexampleHom (((2 : ℚ_[2]) ^ M) • g) = 0
    rw [map_smul, hφg, smul_zero]
  have hg₀_int : ∀ d : Fin 2 →₀ ℕ, ‖coeff d g₀.1‖ ≤ 1 := by
    intro d
    change ‖coeff d (((2 : ℚ_[2]) ^ M : ℚ_[2]) • g.1)‖ ≤ 1
    have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
    rw [map_smul, smul_eq_mul, norm_mul, norm_pow, hnorm2]
    calc (2 : ℝ)⁻¹ ^ M * ‖coeff d g.1‖
      _ ≤ (2 : ℝ)⁻¹ ^ M * (dist g 0 + 1) :=
          mul_le_mul_of_nonneg_left ((coeff_norm_le_dist_zero g d).trans (le_add_of_nonneg_right zero_le_one))
            (by positivity)
      _ ≤ (dist g 0 + 1)⁻¹ * (dist g 0 + 1) := mul_le_mul_of_nonneg_right hM.le (by positivity)
      _ = 1 := inv_mul_cancel₀ (by linarith [dist_nonneg (x := g) (y := 0)])
  let valInt : (d : Fin 2 →₀ ℕ) → ℕ := fun d =>
    PadicInt.valuation (⟨coeff d g₀.1, hg₀_int d⟩ : ℤ_[2])
  let L : (Fin 2 →₀ ℕ) → ℕ := fun d => valInt d + d 0 + d 1
  have hex_ne : ∃ d : Fin 2 →₀ ℕ, coeff d g₀.1 ≠ 0 :=
    (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero g₀.1).mp (fun h => hg₀_ne (Subtype.ext h))
  have hex_L : ∃ n : ℕ, ∃ d : Fin 2 →₀ ℕ, coeff d g₀.1 ≠ 0 ∧ L d = n :=
    let ⟨d, hd⟩ := hex_ne
    ⟨L d, d, hd, rfl⟩
  let Lmin := Nat.find hex_L
  have hLmin_spec : ∃ d : Fin 2 →₀ ℕ, coeff d g₀.1 ≠ 0 ∧ L d = Lmin := Nat.find_spec hex_L
  have hLmin_le : ∀ d : Fin 2 →₀ ℕ, coeff d g₀.1 ≠ 0 → Lmin ≤ L d := fun d hd =>
    Nat.find_min' hex_L ⟨d, hd, rfl⟩
  have hex_i0 : ∃ i : ℕ, ∃ d : Fin 2 →₀ ℕ, coeff d g₀.1 ≠ 0 ∧ L d = Lmin ∧ d 0 = i :=
    let ⟨d, hd, hLd⟩ := hLmin_spec
    ⟨d 0, d, hd, hLd, rfl⟩
  let i₀ := Nat.find hex_i0
  obtain ⟨d₀, hd₀_ne, hd₀_L, hd₀_i⟩ := Nat.find_spec hex_i0
  have hi₀_le : ∀ d : Fin 2 →₀ ℕ, coeff d g₀.1 ≠ 0 → L d = Lmin → i₀ ≤ d 0 :=
    fun d hd hLd => Nat.find_min' hex_i0 ⟨d, hd, hLd, rfl⟩
  let j₀ := d₀ 1
  -- Choose `k` large enough
  have hk_ex : ∃ k : ℕ, 2 ≤ k ∧ i₀ + j₀ * Bseq k < Bseq (k + 1) ∧
      Lmin + j₀ * (k - 1) < 2 ^ (2 * k - 1) ∧ i₀ < Bseq k := by
    have hpow_grows : ∀ C : ℕ, ∃ k : ℕ, 2 ≤ k ∧ C + k * j₀ < 2 ^ (2 * k - 1) := by
      intro C
      have h2k : ∀ k : ℕ, 2 ≤ k → 2 * k ≤ 2 ^ (2 * k - 1) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have hpow_ge : 4 ≤ 2 ^ (2 * k - 1) := le_trans (by omega) ih
          calc 2 * (k + 1) = 2 * k + 2 := by ring
            _ ≤ 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1) := by omega
            _ ≤ 4 * 2 ^ (2 * k - 1) := by omega
            _ = 2 ^ (2 * (k + 1) - 1) := by
              rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]
              ring
      -- Use `2^(2k - 1)` grows exponentially: pick `k ≥ max 2 (C + j₀ + 10)`? No, `2^(k) > C + k*j₀` via `exists_pow_lt` or induction on `2^m > ...`
      -- Even simpler: pick `k = max 2 (C + 4 * j₀ + 10)`? Wait: let's prove `n < 2^n` and `2^(2k-1) ≥ 2^k * 2^(k-1)`!
      let m := max 4 (C + 2 * j₀ + 4)
      refine ⟨m, by omega, ?_⟩
      have hm4 : 4 ≤ m := le_max_left _ _
      have hmC : C + 2 * j₀ + 4 ≤ m := le_max_right _ _
      have hlt1 : m < 2 ^ (m - 1) := by
        have hlt_all : ∀ n : ℕ, 2 ≤ n → n + 1 < 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ n _ ih =>
            rw [pow_succ]
            omega
        have := hlt_all (m - 1) (by omega)
        omega
      have hlt2 : 2 ^ m ≤ 2 ^ (2 * m - 1) / 2 ^ (m - 1) := by
        rw [show 2 * m - 1 = m + (m - 1) by omega, pow_add, Nat.mul_div_cancel _ (by positivity)]
      have hpow_m : m * (C + 2 * j₀ + 4) ≤ 2 ^ (2 * m - 1) := by
        calc m * (C + 2 * j₀ + 4) ≤ m * m := Nat.mul_le_mul_left m hmC
          _ ≤ 2 ^ (m - 1) * 2 ^ (m - 1) := Nat.mul_le_mul hlt1.le hlt1.le
          _ ≤ 2 ^ (2 * m - 1) := by
            rw [← pow_add]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul_lt : C + m * j₀ < m * (C + 2 * j₀ + 4) := by
        nlinarith [hm4]
      omega
    obtain ⟨k, hk2, hk_ineq⟩ := hpow_grows (max (i₀ + j₀) (Lmin + 1))
    refine ⟨k, hk2, ?_, ?_, ?_⟩
    · rw [Bseq_succ]
      have h1 : i₀ + j₀ < 2 ^ (2 * k - 1) := by
        calc i₀ + j₀ ≤ max (i₀ + j₀) (Lmin + 1) := le_max_left _ _
          _ ≤ max (i₀ + j₀) (Lmin + 1) + k * j₀ := Nat.le_add_right _ _
          _ < 2 ^ (2 * k - 1) := hk_ineq
      have h2 : 2 ^ (2 * k - 1) < 2 ^ (2 * k + 1) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      have h3 : i₀ + j₀ < 2 ^ (2 * k + 1) := h1.trans h2
      have hBk : 1 ≤ Bseq k := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    · have hle : Lmin + j₀ * (k - 1) ≤ max (i₀ + j₀) (Lmin + 1) + k * j₀ := by
        have h1 : j₀ * (k - 1) ≤ k * j₀ := by
          rw [mul_comm j₀]
          exact Nat.mul_le_mul_right j₀ (Nat.sub_le k 1)
        have h2 : Lmin ≤ max (i₀ + j₀) (Lmin + 1) := (Nat.le_succ Lmin).trans (le_max_right _ _)
        omega
      exact hle.trans_lt hk_ineq
    · have h1 : i₀ < 2 ^ (2 * k - 1) := by
        have h2 : i₀ ≤ max (i₀ + j₀) (Lmin + 1) :=
          (Nat.le_add_right i₀ j₀).trans (le_max_left _ _)
        omega
      have h3 : 2 ^ (2 * k - 1) ≤ Bseq k := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h2k_le : 2 * k - 1 ≤ 2 * k := Nat.sub_le _ _
        have hk_sq : 2 * k ≤ k ^ 2 := by nlinarith [hk2]
        exact h2k_le.trans hk_sq
      exact h1.trans_le h3
  obtain ⟨k, hk2, hB_succ, hB_ratio, hi₀_lt_Bk⟩ := hk_ex
  let N := i₀ + j₀ * Bseq k
  let e := Finsupp.single (0 : Fin 1) N
  have hcoeff_zero : coeff e (substAlgHom (R := ℚ_[2]) hasSubst_substVec g₀.1) = 0 := by
    simpa [counterexampleHom] using congr_arg (fun z : TateAlgebra 2 1 => coeff e z.1) hφg₀
  have hfin_supp : (Function.support fun d : Fin 2 →₀ ℕ =>
      coeff d g₀.1 • coeff e (d.prod fun s k => substVec s ^ k)).Finite :=
    coeff_subst_finite hasSubst_substVec g₀.1 e
  rw [coe_substAlgHom, coeff_subst hasSubst_substVec,
    finsum_eq_sum _ hfin_supp] at hcoeff_zero
  let supp := hfin_supp.toFinset
  have hd₀_term : coeff d₀ g₀.1 • coeff e (d₀.prod fun s k => substVec s ^ k) =
      coeff d₀ g₀.1 * (2 : ℚ_[2]) ^ (i₀ + j₀ * k) := by
    rw [smul_eq_mul, substVec_prod_eq, hd₀_i]
    rw [coeff_substVec_prod_eq (Nat.le_add_right i₀ _)]
    rw [show i₀ + j₀ * Bseq k - i₀ = j₀ * Bseq k by omega]
    rw [coeff_pow_f₀_exact k j₀ (by omega) (by omega) j₀ le_rfl, ← pow_add]
  have hd₀_norm : ‖coeff d₀ g₀.1 * (2 : ℚ_[2]) ^ (i₀ + j₀ * k)‖ =
      (2 : ℝ)⁻¹ ^ (valInt d₀ + i₀ + j₀ * k) := by
    have hval_eq : ‖coeff d₀ g₀.1‖ = (2 : ℝ)⁻¹ ^ (valInt d₀) := by
      let z₀ : ℤ_[2] := ⟨coeff d₀ g₀.1, hg₀_int d₀⟩
      have hne' : z₀ ≠ 0 := fun h0 =>
        hd₀_ne (by simpa [z₀] using congr_arg ((↑) : ℤ_[2] → ℚ_[2]) h0)
      simpa [z₀, PadicInt.norm_def, valInt, inv_zpow, zpow_neg] using
        PadicInt.norm_eq_zpow_neg_valuation hne'
    have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
    rw [norm_mul, hval_eq, norm_pow, hnorm2, ← pow_add, add_assoc]
  have htarget_eq : valInt d₀ + i₀ + j₀ * k = Lmin + j₀ * (k - 1) := by
    have hL0 : valInt d₀ + i₀ + j₀ = Lmin := by
      simpa [L, hd₀_i, j₀] using hd₀_L
    have hk1 : k = 1 + (k - 1) := by omega
    conv_lhs => rw [hk1, mul_add, mul_one, ← add_assoc]
    omega
  have hd₀_mem : d₀ ∈ supp := by
    rw [Set.Finite.mem_toFinset, Function.mem_support, hd₀_term]
    intro h0
    have hnorm0 : ‖coeff d₀ g₀.1 * (2 : ℚ_[2]) ^ (i₀ + j₀ * k)‖ = 0 := by simp [h0]
    rw [hd₀_norm] at hnorm0
    exact pow_ne_zero _ (by norm_num) hnorm0
  have hlt_other : ∀ d ∈ supp, d ≠ d₀ →
      ‖coeff d g₀.1 • coeff e (d.prod fun s k => substVec s ^ k)‖ <
        ‖coeff d₀ g₀.1 • coeff e (d₀.prod fun s k => substVec s ^ k)‖ := by
    intro d hd hne
    rw [hd₀_term, hd₀_norm, htarget_eq]
    rw [Set.Finite.mem_toFinset, Function.mem_support] at hd
    rw [smul_eq_mul, substVec_prod_eq] at hd ⊢
    have hdg_ne : coeff d g₀.1 ≠ 0 := fun h0 => hd (by simp [h0])
    have hd_prod_ne : coeff e (substVec 0 ^ d 0 * substVec 1 ^ d 1) ≠ 0 := fun h0 => hd (by simp [h0])
    have hi_le : d 0 ≤ N := by
      by_contra hnot
      exact hd_prod_ne (coeff_substVec_prod_lt (not_le.mp hnot))
    rw [coeff_substVec_prod_eq hi_le] at hd_prod_ne ⊢
    have hf_ne : coeff (Finsupp.single 0 (N - d 0)) (f₀_series ^ d 1) ≠ 0 :=
      right_ne_zero_of_mul hd_prod_ne
    obtain ⟨r, hr_ge, hr_sum, hr_norm⟩ := coeff_pow_f₀_nonzero (d 1) (N - d 0) hf_ne
    have hdg_norm : ‖coeff d g₀.1‖ = (2 : ℝ)⁻¹ ^ (valInt d) := by
      let zd : ℤ_[2] := ⟨coeff d g₀.1, hg₀_int d⟩
      have hne' : zd ≠ 0 := fun h0 =>
        hdg_ne (by simpa [zd] using congr_arg ((↑) : ℤ_[2] → ℚ_[2]) h0)
      simpa [zd, PadicInt.norm_def, valInt, inv_zpow, zpow_neg] using
        PadicInt.norm_eq_zpow_neg_valuation hne'
    have hterm_norm : ‖coeff d g₀.1 * ((2 : ℚ_[2]) ^ d 0 * coeff (Finsupp.single 0 (N - d 0)) (f₀_series ^ d 1))‖ ≤
        (2 : ℝ)⁻¹ ^ (valInt d + d 0 + ∑ s, r s) := by
      have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
      rw [norm_mul, norm_mul, hdg_norm, norm_pow, hnorm2, pow_add, pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_norm (by positivity)) (by positivity)
    suffices hexp_lt : Lmin + j₀ * (k - 1) < valInt d + d 0 + ∑ s, r s by
      refine hterm_norm.trans_lt ?_
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hexp_lt
    have hr_le_k : ∀ s, r s ≤ k := by
      intro s
      by_contra hnot
      have hlt_succ : Bseq (k + 1) ≤ Bseq (r s) := Bseq_strictMono.monotone (by omega)
      have h1' : Bseq (r s) ≤ ∑ u : Fin (d 1), Bseq (r u) :=
        Finset.single_le_sum (fun u _ => Nat.zero_le (Bseq (r u))) (Finset.mem_univ s)
      dsimp only [N] at hr_sum
      omega
    let S_k := Finset.univ.filter fun s : Fin (d 1) => r s = k
    let m := S_k.card
    have hm_le_d1 : m ≤ d 1 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hm_le_j0 : m ≤ j₀ := by
      have hmB : m * Bseq k ≤ ∑ s, Bseq (r s) := by
        calc m * Bseq k = ∑ _s ∈ S_k, Bseq k := by simp [m]
          _ = ∑ s ∈ S_k, Bseq (r s) := Finset.sum_congr rfl fun s hs => by
              rw [(Finset.mem_filter.mp hs).2]
          _ ≤ ∑ s, Bseq (r s) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => Nat.zero_le _
      have hmB_le : m * Bseq k ≤ i₀ + j₀ * Bseq k := by
        dsimp only [N] at hr_sum
        omega
      by_contra hnot
      have h1' : (j₀ + 1) * Bseq k ≤ m * Bseq k := Nat.mul_le_mul_right _ (not_le.mp hnot)
      have h2' : (j₀ + 1) * Bseq k = j₀ * Bseq k + Bseq k := by ring
      omega
    by_cases hm_lt : m < j₀
    · have hrest_sum : ∑ s ∈ Finset.univ \ S_k, Bseq (r s) ≤ (d 1 - m) * Bseq (k - 1) := by
        calc ∑ s ∈ Finset.univ \ S_k, Bseq (r s)
          _ ≤ ∑ _s ∈ Finset.univ \ S_k, Bseq (k - 1) := by
              refine Finset.sum_le_sum fun s hs => Bseq_strictMono.monotone ?_
              have hnotk : r s ≠ k := fun heq =>
                (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
              have := hr_le_k s
              omega
          _ = (Finset.univ \ S_k).card * Bseq (k - 1) := by simp
          _ = (d 1 - m) * Bseq (k - 1) := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hsum_split : ∑ s, Bseq (r s) = m * Bseq k + ∑ s ∈ Finset.univ \ S_k, Bseq (r s) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ S_k), add_comm]
        congr 1
        calc ∑ s ∈ S_k, Bseq (r s) = ∑ _s ∈ S_k, Bseq k :=
              Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
          _ = m * Bseq k := by simp [m]
      have hBk_le : Bseq k ≤ d 0 + (d 1 - m) * Bseq (k - 1) := by
        have h1 : (j₀ - m) * Bseq k + i₀ ≤ d 0 + (d 1 - m) * Bseq (k - 1) := by
          have hsum_eq : d 0 + m * Bseq k + ∑ s ∈ Finset.univ \ S_k, Bseq (r s) = i₀ + j₀ * Bseq k := by
            rw [add_assoc, ← hsum_split, hr_sum]
            exact Nat.add_sub_cancel' hi_le
          have hsub : (j₀ - m) * Bseq k = j₀ * Bseq k - m * Bseq k := Nat.sub_mul _ _ _
          have hmB_le : m * Bseq k ≤ j₀ * Bseq k := Nat.mul_le_mul_right _ hm_le_j0
          omega
        have h2 : 1 ≤ j₀ - m := by omega
        calc Bseq k = 1 * Bseq k := (one_mul _).symm
          _ ≤ (j₀ - m) * Bseq k := Nat.mul_le_mul_right _ h2
          _ ≤ (j₀ - m) * Bseq k + i₀ := Nat.le_add_right _ _
          _ ≤ d 0 + (d 1 - m) * Bseq (k - 1) := h1
      have hBk_div : Bseq k = 2 ^ (2 * k - 1) * Bseq (k - 1) := by
        simpa [show k - 1 + 1 = k by omega, show 2 * (k - 1) + 1 = 2 * k - 1 by omega] using
          Bseq_succ (k - 1)
      have hBk1_pos : 0 < Bseq (k - 1) := Nat.pow_pos (by norm_num)
      have h_ge_ratio : 2 ^ (2 * k - 1) ≤ d 0 + (d 1 - m) := by
        have hmul : 2 ^ (2 * k - 1) * Bseq (k - 1) ≤ (d 0 + (d 1 - m)) * Bseq (k - 1) := by
          calc 2 ^ (2 * k - 1) * Bseq (k - 1) = Bseq k := hBk_div.symm
            _ ≤ d 0 + (d 1 - m) * Bseq (k - 1) := hBk_le
            _ ≤ d 0 * Bseq (k - 1) + (d 1 - m) * Bseq (k - 1) :=
                Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hBk1_pos) _
            _ = (d 0 + (d 1 - m)) * Bseq (k - 1) := (Nat.add_mul _ _ _).symm
        exact Nat.le_of_mul_le_mul_right hmul hBk1_pos
      have hr_lb : m * k + (d 1 - m) ≤ ∑ s, r s := by
        rw [← Finset.sum_sdiff (Finset.subset_univ S_k), add_comm]
        have h1 : ∑ s ∈ S_k, r s = m * k := by
          calc ∑ s ∈ S_k, r s = ∑ _s ∈ S_k, k :=
                Finset.sum_congr rfl fun s hs => (Finset.mem_filter.mp hs).2
            _ = m * k := by simp [m]
        have h2 : d 1 - m ≤ ∑ s ∈ Finset.univ \ S_k, r s := by
          calc d 1 - m = (Finset.univ \ S_k).card * 1 := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                  mul_one]
            _ = ∑ _s ∈ Finset.univ \ S_k, 1 := by simp
            _ ≤ ∑ s ∈ Finset.univ \ S_k, r s := Finset.sum_le_sum fun s _ => hr_ge s
        omega
      calc Lmin + j₀ * (k - 1) < 2 ^ (2 * k - 1) := hB_ratio
        _ ≤ d 0 + (d 1 - m) := h_ge_ratio
        _ ≤ valInt d + d 0 + ∑ s, r s := by omega
    · have hm_eq : m = j₀ := by omega
      have hj0_le_d1 : j₀ ≤ d 1 := hm_eq ▸ hm_le_d1
      have hsum_split : ∑ s, Bseq (r s) = j₀ * Bseq k + ∑ s ∈ Finset.univ \ S_k, Bseq (r s) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ S_k), add_comm]
        congr 1
        calc ∑ s ∈ S_k, Bseq (r s) = ∑ _s ∈ S_k, Bseq k :=
              Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
          _ = j₀ * Bseq k := by simp [m, hm_eq]
      have hd0_rest : d 0 + ∑ s ∈ Finset.univ \ S_k, Bseq (r s) = i₀ := by
        have := hr_sum
        rw [hsum_split] at this
        omega
      have hrest_ge : 2 * (d 1 - j₀) ≤ ∑ s ∈ Finset.univ \ S_k, Bseq (r s) := by
        calc 2 * (d 1 - j₀) = (Finset.univ \ S_k).card * 2 := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                show S_k.card = j₀ from hm_eq, mul_comm]
          _ = ∑ _s ∈ Finset.univ \ S_k, 2 := by simp
          _ ≤ ∑ s ∈ Finset.univ \ S_k, Bseq (r s) :=
              Finset.sum_le_sum fun s _ => Bseq_ge_two (hr_ge s)
      have hj0_ne_d1 : j₀ < d 1 := by
        by_contra hnot
        have hd1_eq : d 1 = j₀ := by omega
        have hSk_eq : S_k = Finset.univ := Finset.eq_univ_of_card S_k (by simp [m, hm_eq, hd1_eq])
        have hd0_eq : d 0 = i₀ := by simpa [hSk_eq] using hd0_rest
        apply hne
        exact Finsupp.ext fun idx => by
          fin_cases idx
          · exact hd0_eq.trans hd₀_i.symm
          · exact hd1_eq
      have hd0_lt_i0 : d 0 < i₀ := by omega
      have hL_strict : Lmin < L d := by
        have hle := hLmin_le d hdg_ne
        refine lt_of_le_of_ne hle fun heq => ?_
        have := hi₀_le d hdg_ne heq.symm
        omega
      have hr_lb : j₀ * k + (d 1 - j₀) ≤ ∑ s, r s := by
        rw [← Finset.sum_sdiff (Finset.subset_univ S_k), add_comm]
        have h1 : ∑ s ∈ S_k, r s = j₀ * k := by
          calc ∑ s ∈ S_k, r s = ∑ _s ∈ S_k, k :=
                Finset.sum_congr rfl fun s hs => (Finset.mem_filter.mp hs).2
            _ = j₀ * k := by simp [m, hm_eq]
        have h2 : d 1 - j₀ ≤ ∑ s ∈ Finset.univ \ S_k, r s := by
          calc d 1 - j₀ = (Finset.univ \ S_k).card * 1 := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                  show S_k.card = j₀ from hm_eq, mul_one]
            _ = ∑ _s ∈ Finset.univ \ S_k, 1 := by simp
            _ ≤ ∑ s ∈ Finset.univ \ S_k, r s := Finset.sum_le_sum fun s _ => hr_ge s
        omega
      have hj0_k : j₀ * k = j₀ * (k - 1) + j₀ := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk1, mul_add, mul_one]
      have hL_def : L d = valInt d + d 0 + d 1 := rfl
      omega
  have hsum_norm := IsNonarchimedean.apply_sum_eq_of_lt
    (fun a b => IsUltrametricDist.norm_add_le_max a b) (fun a => (norm_neg a).symm)
    hd₀_mem hlt_other
  rw [hcoeff_zero, norm_zero, hd₀_term, hd₀_norm] at hsum_norm
  exact absurd hsum_norm.symm (pow_ne_zero _ (by norm_num))

end Counterexample

end OMA.P464580

open OMA.S_mo_464580 OMA.P464580 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464580.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA : IsAffinoidAlgebra 2 (TateAlgebra 2 1) :=
    ⟨isNoetherianRing_tateAlgebra, isTopologicalRing_tateAlgebra, continuousSMul_tateAlgebra,
      1, AlgHom.id ℚ_[2] (TateAlgebra 2 1), Function.surjective_id, Topology.IsQuotientMap.id⟩
  have hB : IsAffinoidAlgebra 2 (TateAlgebra 2 2) :=
    ⟨isNoetherianRing_tateAlgebra, isTopologicalRing_tateAlgebra, continuousSMul_tateAlgebra,
      2, AlgHom.id ℚ_[2] (TateAlgebra 2 2), Function.surjective_id, Topology.IsQuotientMap.id⟩
  have hdim : ringKrullDim (TateAlgebra 2 1) < ringKrullDim (TateAlgebra 2 2) := by
    calc ringKrullDim (TateAlgebra 2 1) ≤ 1 := ringKrullDim_tateAlgebra_one_le
      _ < 2 := by norm_cast
      _ ≤ ringKrullDim (TateAlgebra 2 2) := two_le_ringKrullDim_tateAlgebra_two
  exact hmain 2 (TateAlgebra 2 1) (TateAlgebra 2 2) hA hB hdim
    counterexampleHom counterexampleHom_continuous counterexampleHom_ker_eq_bot
