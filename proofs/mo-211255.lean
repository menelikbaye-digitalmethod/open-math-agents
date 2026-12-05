import OMAStatements.S_mo_211255
import Mathlib

namespace OMA_mo_211255_proof

open OMA.S_mo_211255

private lemma valued_toCompletion {k : Type} [Field k] (v : Place k) (f : RatFunc k) :
    Valued.v (toCompletion v f) = placeValuation v f := by
  change Valued.v ((WithVal.toVal (placeValuation v) f : WithVal (placeValuation v)) :
    (placeValuation v).Completion) = placeValuation v f
  rw [Valued.valuedCompletion_apply, WithVal.valued_toVal]

private lemma exists_ratFunc_sub_mem_localIntegers {k : Type} [Field k] (v : Place k)
    (x : CompletionAt v) :
    ∃ f : RatFunc k, x - toCompletion v f ∈ localIntegers v := by
  let x' : (placeValuation v).Completion := x
  have hopen : { y : (placeValuation v).Completion | Valued.v (y - x') < 1 } ∈ nhds x' := by
    rw [Valued.mem_nhds]
    refine ⟨1, fun y hy => ?_⟩
    simpa [Valuation.restrict_lt_one_iff] using hy
  have hdense : DenseRange ((↑) : WithVal (placeValuation v) → (placeValuation v).Completion) :=
    UniformSpace.Completion.denseRange_coe
  obtain ⟨y, hy⟩ := hdense.exists_mem_open isOpen_interior
    ⟨x', mem_interior_iff_mem_nhds.mpr hopen⟩
  have hy' : (y : (placeValuation v).Completion) ∈
      { z : (placeValuation v).Completion | Valued.v (z - x') < 1 } := interior_subset hy
  refine ⟨y.ofVal, ?_⟩
  let fy : (placeValuation v).Completion := toCompletion v y.ofVal
  change Valued.v (x' - fy) ≤ 1
  have hEq : fy = (y : (placeValuation v).Completion) := by
    change UniformSpace.Completion.coe' (WithVal.toVal (placeValuation v) y.ofVal) =
      UniformSpace.Completion.coe' y
    rw [WithVal.toVal_ofVal]
  rw [hEq, Valuation.map_sub_swap]
  exact le_of_lt hy'

private lemma placeValuation_sum_le_one {k : Type} [Field k] {ι : Type*}
    (s : Finset ι) (g : ι → RatFunc k) (v : Place k)
    (h : ∀ i ∈ s, placeValuation v (g i) ≤ 1) :
    placeValuation v (∑ i ∈ s, g i) ≤ 1 := by
  let _ := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine ((placeValuation v).map_add _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a t)
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma placeValuation_infty_div_le_one {k : Type} [Field k]
    {r d : Polynomial k} (hd : d ≠ 0) (hdeg : r ≠ 0 → r.natDegree ≤ d.natDegree) :
    placeValuation .infty
      (algebraMap (Polynomial k) (RatFunc k) r / algebraMap (Polynomial k) (RatFunc k) d) ≤ 1 := by
  by_cases hr : r = 0
  · simp [hr]
  · have hr' : algebraMap (Polynomial k) (RatFunc k) r ≠ 0 := by
      simpa using hr
    have hd' : algebraMap (Polynomial k) (RatFunc k) d ≠ 0 := by
      simpa using hd
    have hdiv : algebraMap (Polynomial k) (RatFunc k) r / algebraMap (Polynomial k) (RatFunc k) d ≠ 0 :=
      div_ne_zero hr' hd'
    let _ : DecidableEq (RatFunc k) := Classical.decEq (RatFunc k)
    change RatFunc.inftyValuation k _ ≤ 1
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero _ hdiv]
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    rw [RatFunc.intDegree_div hr' hd', RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    have hle := hdeg hr
    omega

private lemma exists_principalPart_finite {k : Type} [Field k]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial k)) (f : RatFunc k) :
    ∃ g : RatFunc k,
      placeValuation (.finite p) (f - g) ≤ 1 ∧
      (∀ q : IsDedekindDomain.HeightOneSpectrum (Polynomial k), q ≠ p →
        placeValuation (.finite q) g ≤ 1) ∧
      placeValuation .infty g ≤ 1 := by
  let π : Polynomial k := Submodule.IsPrincipal.generator p.asIdeal
  have hspan : p.asIdeal = Ideal.span {π} :=
    (Ideal.span_singleton_generator p.asIdeal).symm
  have hπ0 : π ≠ 0 := by
    intro h0
    apply p.ne_bot
    rw [hspan, h0, Ideal.span_singleton_eq_bot]
  have hπ_prime : Prime π := by
    rw [← Ideal.span_singleton_prime hπ0, ← hspan]
    exact p.isPrime
  let a : Polynomial k := f.num
  let b : Polynomial k := f.denom
  have hb0 : b ≠ 0 := f.denom_ne_zero
  have hf_eq : f = algebraMap (Polynomial k) (RatFunc k) a /
      algebraMap (Polynomial k) (RatFunc k) b := (RatFunc.num_div_denom f).symm
  have hfin : FiniteMultiplicity π b := FiniteMultiplicity.of_prime_left hπ_prime hb0
  let M : ℕ := multiplicity π b
  obtain ⟨q, hbq⟩ := pow_multiplicity_dvd π b
  have hq0 : q ≠ 0 := by
    intro h0
    apply hb0
    rw [hbq, h0, mul_zero]
  have hπ_not_dvd_q : ¬ (π ∣ q) := by
    intro hdvd
    have hpow : π ^ (M + 1) ∣ b := by
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, ?_⟩
      rw [hbq, hc, pow_succ]
      ring
    exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self M) hpow
  have hcop : IsCoprime (π ^ M) q :=
    (hπ_prime.irreducible.coprime_iff_not_dvd.mpr hπ_not_dvd_q).pow_left
  obtain ⟨u, w, huw⟩ := hcop
  let s : Polynomial k := (a * w) / (π ^ M)
  let r : Polynomial k := (a * w) % (π ^ M)
  have hπM0 : π ^ M ≠ 0 := pow_ne_zero M hπ0
  have hdivmod : π ^ M * s + r = a * w := EuclideanDomain.div_add_mod (a * w) (π ^ M)
  let g : RatFunc k :=
    algebraMap (Polynomial k) (RatFunc k) r / algebraMap (Polynomial k) (RatFunc k) (π ^ M)
  refine ⟨g, ?_, ?_, ?_⟩
  · -- At place `p`: `f - g = (a * u + s * q) / q`, and `q ∉ p.asIdeal`
    have hsub : f - g = algebraMap (Polynomial k) (RatFunc k) (a * u + s * q) /
        algebraMap (Polynomial k) (RatFunc k) q := by
      have hπM_ne : algebraMap (Polynomial k) (RatFunc k) (π ^ M) ≠ 0 := by simpa using hπM0
      have hq_ne : algebraMap (Polynomial k) (RatFunc k) q ≠ 0 := by simpa using hq0
      rw [hf_eq, hbq, map_mul]
      change algebraMap (Polynomial k) (RatFunc k) a /
          (algebraMap (Polynomial k) (RatFunc k) (π ^ M) *
            algebraMap (Polynomial k) (RatFunc k) q) -
          algebraMap (Polynomial k) (RatFunc k) r /
            algebraMap (Polynomial k) (RatFunc k) (π ^ M) =
        algebraMap (Polynomial k) (RatFunc k) (a * u + s * q) /
          algebraMap (Polynomial k) (RatFunc k) q
      rw [div_sub_div _ _ (mul_ne_zero hπM_ne hq_ne) hπM_ne, div_eq_div_iff
        (mul_ne_zero (mul_ne_zero hπM_ne hq_ne) hπM_ne) hq_ne]
      have hpoly : (a * π ^ M - (π ^ M * q) * r) * q =
          (a * u + s * q) * ((π ^ M * q) * π ^ M) := by
        have h1 : a = a * (u * π ^ M + w * q) := by rw [huw, mul_one]
        have h2 : a * w = π ^ M * s + r := hdivmod.symm
        linear_combination (q * π ^ M) * h1 + (q ^ 2 * π ^ M) * h2
      have hmap := congrArg (algebraMap (Polynomial k) (RatFunc k)) hpoly
      simpa only [map_mul, map_sub, map_add] using hmap
    change p.valuation (RatFunc k) (f - g) ≤ 1
    rw [hsub, map_div₀, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    have hq_not_mem : q ∉ p.asIdeal := by
      rw [hspan, Ideal.mem_span_singleton]
      exact hπ_not_dvd_q
    have hq_val : p.intValuation q = 1 :=
      (p.intValuation_eq_one_iff_mem_primeCompl q).mpr hq_not_mem
    rw [hq_val, div_one]
    exact p.intValuation_le_one _
  · -- At every other finite place `q' ≠ p`: `π ^ M ∉ q'.asIdeal`
    intro q' hqp
    change q'.valuation (RatFunc k) g ≤ 1
    rw [map_div₀, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    have hπ_not_mem_q' : π ∉ q'.asIdeal := by
      intro hmem
      have hle : p.asIdeal ≤ q'.asIdeal := by
        rw [hspan, Ideal.span_singleton_le_iff_mem]
        exact hmem
      have heq : p.asIdeal = q'.asIdeal :=
        p.isMaximal.eq_of_le q'.isPrime.ne_top hle
      exact hqp (IsDedekindDomain.HeightOneSpectrum.ext heq.symm)
    have hπM_not_mem_q' : π ^ M ∉ q'.asIdeal := by
      intro hmem
      exact hπ_not_mem_q' (q'.isPrime.mem_of_pow_mem M hmem)
    have hπM_val : q'.intValuation (π ^ M) = 1 :=
      (q'.intValuation_eq_one_iff_mem_primeCompl (π ^ M)).mpr hπM_not_mem_q'
    rw [hπM_val, div_one]
    exact q'.intValuation_le_one _
  · -- At `.infty`: `deg(r) < deg(π ^ M)` when `r ≠ 0`
    refine placeValuation_infty_div_le_one hπM0 (fun hr0 => ?_)
    have hlt : r.degree < (π ^ M).degree := Polynomial.degree_mod_lt (a * w) hπM0
    exact le_of_lt (Polynomial.natDegree_lt_natDegree hr0 hlt)

private lemma exists_principalPart_infty {k : Type} [Field k] (f : RatFunc k) :
    ∃ g : RatFunc k,
      placeValuation .infty (f - g) ≤ 1 ∧
      (∀ p : IsDedekindDomain.HeightOneSpectrum (Polynomial k),
        placeValuation (.finite p) g ≤ 1) := by
  let a : Polynomial k := f.num
  let b : Polynomial k := f.denom
  have hb0 : b ≠ 0 := f.denom_ne_zero
  have hf_eq : f = algebraMap (Polynomial k) (RatFunc k) a /
      algebraMap (Polynomial k) (RatFunc k) b := (RatFunc.num_div_denom f).symm
  let P : Polynomial k := a / b
  let r : Polynomial k := a % b
  have hdivmod : b * P + r = a := EuclideanDomain.div_add_mod a b
  let g : RatFunc k := algebraMap (Polynomial k) (RatFunc k) P
  refine ⟨g, ?_, ?_⟩
  · have hsub : f - g = algebraMap (Polynomial k) (RatFunc k) r /
        algebraMap (Polynomial k) (RatFunc k) b := by
      have hb_ne : algebraMap (Polynomial k) (RatFunc k) b ≠ 0 := by simpa using hb0
      rw [hf_eq]
      change algebraMap (Polynomial k) (RatFunc k) a /
          algebraMap (Polynomial k) (RatFunc k) b -
          algebraMap (Polynomial k) (RatFunc k) P =
        algebraMap (Polynomial k) (RatFunc k) r /
          algebraMap (Polynomial k) (RatFunc k) b
      rw [sub_eq_iff_eq_add, div_eq_iff hb_ne, add_mul, div_mul_cancel₀ _ hb_ne]
      have hpoly : a = r + P * b := by
        rw [← hdivmod]
        ring
      have hmap := congrArg (algebraMap (Polynomial k) (RatFunc k)) hpoly
      simpa only [map_add, map_mul] using hmap
    rw [hsub]
    refine placeValuation_infty_div_le_one hb0 (fun hr0 => ?_)
    have hlt : r.degree < b.degree := Polynomial.degree_mod_lt a hb0
    exact le_of_lt (Polynomial.natDegree_lt_natDegree hr0 hlt)
  · intro p
    exact p.valuation_le_one P

private lemma exists_local_principalPart {k : Type} [Field k]
    (v : Place k) (x : CompletionAt v) :
    ∃ g : RatFunc k,
      (localIntegers v).mkQ (toCompletion v g) = (localIntegers v).mkQ x ∧
      (∀ w : Place k, w ≠ v → placeValuation w g ≤ 1) := by
  obtain ⟨f, hfx⟩ := exists_ratFunc_sub_mem_localIntegers v x
  cases v with
  | finite p =>
    obtain ⟨g, hgp, hgq, hginf⟩ := exists_principalPart_finite p f
    refine ⟨g, ?_, ?_⟩
    · rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hfg : toCompletion (.finite p) (f - g) ∈ localIntegers (.finite p) := by
        change Valued.v (toCompletion (.finite p) (f - g)) ≤ 1
        rw [valued_toCompletion]
        exact hgp
      have h1 : toCompletion (.finite p) g - x =
          -(toCompletion (.finite p) (f - g)) - (x - toCompletion (.finite p) f) := by
        rw [map_sub]
        ring
      rw [h1]
      exact (localIntegers (.finite p)).sub_mem ((localIntegers (.finite p)).neg_mem hfg) hfx
    · intro w hw
      cases w with
      | finite q =>
        exact hgq q (fun h => hw (congrArg Place.finite h))
      | infty => exact hginf
  | infty =>
    obtain ⟨g, hginf, hgp⟩ := exists_principalPart_infty f
    refine ⟨g, ?_, ?_⟩
    · rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hfg : toCompletion .infty (f - g) ∈ localIntegers .infty := by
        change Valued.v (toCompletion .infty (f - g)) ≤ 1
        rw [valued_toCompletion]
        exact hginf
      have h1 : toCompletion .infty g - x =
          -(toCompletion .infty (f - g)) - (x - toCompletion .infty f) := by
        rw [map_sub]
        ring
      rw [h1]
      exact (localIntegers .infty).sub_mem ((localIntegers .infty).neg_mem hfg) hfx
    · intro w hw
      cases w with
      | finite p => exact hgp p
      | infty => exact absurd rfl hw

private lemma principalPartMap_surjective {k : Type} [Field k] (S : Finset (Place k)) :
    Function.Surjective (principalPartMap S) := by
  let _ := Classical.decEq (Place k)
  intro y
  have hex : ∀ v : S, ∃ g : RatFunc k,
      (localIntegers v.1).mkQ (toCompletion v.1 g) = y v ∧
      (∀ w : Place k, w ≠ v.1 → placeValuation w g ≤ 1) := by
    intro v
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (localIntegers v.1) (y v)
    obtain ⟨g, hgx, hgw⟩ := exists_local_principalPart v.1 x
    exact ⟨g, hgx.trans hx, hgw⟩
  choose g hg_eq hg_other using hex
  let F : RatFunc k := ∑ v : S, g v
  have hF : F ∈ ringOfSIntegers S := by
    intro w hw
    refine placeValuation_sum_le_one Finset.univ g w (fun v _ => ?_)
    exact hg_other v w (fun h => hw (h ▸ v.2))
  refine ⟨⟨F, hF⟩, ?_⟩
  funext u
  change (localIntegers u.1).mkQ (toCompletion u.1 (∑ v : S, g v)) = y u
  rw [map_sum, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  have hzero : ∑ v ∈ Finset.univ.erase u, (localIntegers u.1).mkQ (toCompletion u.1 (g v)) = 0 := by
    refine Finset.sum_eq_zero (fun v hv => ?_)
    have huv : u.1 ≠ v.1 := by
      intro h
      exact (Finset.ne_of_mem_erase hv).symm (Subtype.ext h)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change Valued.v (toCompletion u.1 (g v)) ≤ 1
    rw [valued_toCompletion]
    exact hg_other v u.1 huv
  rw [hzero, add_zero, hg_eq u]

end OMA_mo_211255_proof

theorem OMA.solution : type_of% @OMA.S_mo_211255.main := by
  intro k _ S _
  have htop : LinearMap.range (OMA.S_mo_211255.principalPartMap S) = ⊤ :=
    LinearMap.range_eq_top.mpr (OMA_mo_211255_proof.principalPartMap_surjective S)
  have : Subsingleton
      ((∀ v : S, OMA.S_mo_211255.CompletionAt v.1 ⧸ OMA.S_mo_211255.localIntegers v.1) ⧸
        LinearMap.range (OMA.S_mo_211255.principalPartMap S)) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  exact rank_subsingleton' _ _
