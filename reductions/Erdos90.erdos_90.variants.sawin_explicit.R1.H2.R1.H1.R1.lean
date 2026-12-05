import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R1

/-!
# The number fields in Sawin's unit-distance construction

The two residual tasks are finite arithmetic for a specified multiquadratic
field and the existence of its unbounded totally real class field tower with
specified splitting. We construct the quadratic complex extension, compute
its discriminant, and prove the splitting assertions at all 22 rational primes.
The dyadic calculation uses distinct roots of X²−X+1.

Source: Will Sawin, Lemmas 11 and 12 and equation (11), arXiv:2605.20579.
Credit: @rautej1
-/

namespace SawinPrimeData

/-- Three base-field radicands suffice at odd primes congruent to 3 modulo 4.
At primes congruent to 1, minus one already has a square root modulo p. -/
theorem three_radicals {p : ℕ} (hp : p ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ)) (h3 : p%4=3) :
    ∃ q ∈ ([3,5,7] : List ℕ), ∀ x : ℕ, (x*x)%p ≠ q%p := by
  have cert : ∀ r ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ), r%4=3 →
      ([3,5,7] : List ℕ).any (fun q => (List.range r).all
        (fun x => decide ((x*x)%r ≠ q%r))) = true := by decide +kernel
  obtain ⟨q,hq,hr⟩ := List.any_eq_true.mp (cert p hp h3)
  refine ⟨q,hq,fun x => ?_⟩
  have pp := ((show ∀ r ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ), r.Prime by decide +kernel) p hp).pos
  have h := List.all_eq_true.mp hr (x%p) (List.mem_range.mpr (Nat.mod_lt _ pp))
  have hne : ((x%p)*(x%p))%p ≠ q%p := of_decide_eq_true h
  simpa only [Nat.mod_mul_mod,Nat.mul_mod_mod] using hne

end SawinPrimeData

/- A root obstruction over ZMod p excludes all residue-degree-one primes over p. -/

namespace OMA.SawinLocal
open NumberField Polynomial
open scoped NumberField

theorem inertia_ge_two_of_no_hom {F : Type*} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (h : ¬ Nonempty (𝓞 F →+* ZMod p))
    (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    2 ≤ P.inertiaDeg ℤ := by
  classical
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have pprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let : pI.IsPrime := (Ideal.span_singleton_prime pprime.ne_zero).mpr pprime
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal (by simp [pI,hp.ne_zero])
  let : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R:=ℤ) P (by
    change (P.under ℤ).IsMaximal
    rw [← Ideal.over_def P pI]
    infer_instance)
  have pos := Ideal.inertiaDeg_pos P ℤ
  by_contra! hl
  have one : P.inertiaDeg ℤ = 1 := by omega
  have card := Ideal.absNorm_eq_pow_inertiaDeg' P hp
  change Nat.card (𝓞 F ⧸ P) = p ^ pI.inertiaDeg' P at card
  rw [Ideal.inertiaDeg'_eq_inertiaDeg pI P,one,pow_one] at card
  let := Nat.finite_of_card_ne_zero (card ▸ hp.ne_zero)
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let e := ZMod.ringEquivOfPrime (𝓞 F ⧸ P) hp (by rwa [← Nat.card_eq_fintype_card])
  exact h ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk P)⟩

theorem odd_radical_inertia {F : Type*} [Field F] [NumberField F]
    {p q : ℕ} (hp : p.Prime) (h : ∀ a : ZMod p, a^2 ≠ (q : ZMod p))
    (t : F) (ht : t^2 = q) (P : Ideal (𝓞 F)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] : 2 ≤ P.inertiaDeg ℤ := by
  apply inertia_ge_two_of_no_hom hp _ P
  rintro ⟨g⟩
  have hi : IsIntegral ℤ t := by
    refine ⟨(X^2-C (q : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [ht]
  let y : 𝓞 F := ⟨t,hi⟩
  have hy : y^2 = (q : 𝓞 F) := by ext; exact ht
  exact h (g y) (by simpa using congrArg g hy)

theorem goldenIntegral {F : Type*} [Field F] [NumberField F] (t : F) (ht : t^2=5) :
    ∃ y : 𝓞 F, y^2=y+1 := by
  let u := (1+t)/2
  have h : u^2=u+1 := by dsimp [u]; linear_combination ht / 4
  have hi : IsIntegral ℤ u := by
    refine ⟨(X^2-(X+C 1) : ℤ[X]), monic_X_pow_sub (by rw [degree_X_add_C]; norm_num), ?_⟩
    simp [h]
  refine ⟨⟨u,hi⟩,?_⟩
  exact Subtype.ext h

end OMA.SawinLocal

/- Dyadic splitting witnesses for the multiquadratic field in Sawin's Lemma 12.
The integral polynomial X²−X+1 has two distinct roots modulo the dyadic prime
in the real field, coming from (1+√5)/2. In the complex extension
the integral element (1+i√3)/2 and its conjugate satisfy the same polynomial.
-/

namespace OMA.SawinLocal
open NumberField Polynomial
open scoped NumberField

theorem dyadicSplitWitness {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    (a b : F) (ha : a^2=3) (hb : b^2=5)
    (i : K) (hi : i^2 = -1) (σ : K ≃ₐ[F] K) (hσ : σ i = -i)
    (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver (Ideal.span {(2:ℤ)})] :
    ∃ (y : 𝓞 F) (w : 𝓞 K),
      y^2-y-1=0 ∧ w^2-w+1=0 ∧ RingOfIntegers.mapAlgEquiv (k:=F) σ w=1-w ∧
      y^2-y+1 ∈ P ∧ 2*y-1 ∉ P := by
  obtain ⟨y,hy⟩ := goldenIntegral b hb
  let t := algebraMap F K a
  have ht : t^2=3 := by simpa only [t,map_pow,map_ofNat] using congrArg (algebraMap F K) ha
  have hr : (i*t)^2 = -3 := by rw [mul_pow,hi,ht]; norm_num
  let u := (1+i*t)/2
  have hu : u^2=u-1 := by dsimp [u]; linear_combination hr / 4
  have huInt : IsIntegral ℤ u := by
    refine ⟨(X^2-(X-C 1) : ℤ[X]), monic_X_pow_sub (by rw [degree_X_sub_C]; norm_num), ?_⟩
    simp [hu]
  let w : 𝓞 K := ⟨u,huInt⟩
  have hw : w^2=w-1 := Subtype.ext hu
  have hwσ : RingOfIntegers.mapAlgEquiv (k:=F) σ w=1-w := by
    apply Subtype.ext
    change σ ((1+i*algebraMap F K a)/2) = 1-(1+i*algebraMap F K a)/2
    simp only [map_div₀, map_add, map_one, map_mul, hσ, AlgEquiv.commutes, map_ofNat]
    ring
  have two_mem : (2:𝓞 F) ∈ P := by
    have hmem : (2:ℤ) ∈ Ideal.span {(2:ℤ)} := Ideal.subset_span (by simp)
    simpa using (Ideal.mem_of_liesOver P (Ideal.span {(2:ℤ)}) 2).mp hmem
  refine ⟨y,w,by linear_combination hy,by linear_combination hw,hwσ,?_,?_⟩
  · have htwo : y^2-y+1=2 := by linear_combination hy
    rwa [htwo]
  · intro hmem
    apply P.one_notMem
    have hdiff := P.sub_mem (P.mul_mem_right y two_mem) hmem
    simpa only [sub_sub_cancel] using hdiff

end OMA.SawinLocal

open NumberField

namespace OMA.SawinLocal

/-- In relative degree two, two distinct primes above a base prime exhaust its fiber. -/
theorem two_primes_over_card {F K : Type*} [Field F] [Field K]
    [NumberField F] [NumberField K] [Algebra F K] (hdeg : Module.finrank F K = 2)
    (P : Ideal (𝓞 F)) [P.IsPrime] (Q R : P.primesOver (𝓞 K)) (hQR : Q ≠ R) :
    Nat.card (P.primesOver (𝓞 K)) = 2 := by
  classical
  let : Fintype (P.primesOver (𝓞 K)) := (Algebra.QuasiFinite.finite_primesOver P).fintype
  have total := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, hdeg] at total
  have upper : Fintype.card (P.primesOver (𝓞 K)) ≤ 2 := calc
    _ = ∑ _ : P.primesOver (𝓞 K), 1 := by simp
    _ ≤ ∑ q : P.primesOver (𝓞 K), q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) :=
      Finset.sum_le_sum fun q _ => Nat.mul_pos (Ideal.ramificationIdx_pos q.1 (𝓞 F))
        (Ideal.inertiaDeg_pos q.1 (𝓞 F))
    _ = 2 := total
  have lower : 1 < Fintype.card (P.primesOver (𝓞 K)) := Fintype.one_lt_card_iff.mpr ⟨Q, R, hQR⟩
  rw [Nat.card_eq_fintype_card]
  omega

end OMA.SawinLocal

/- A separable residue root separates two primes by the quadratic involution.
This argument does not require the integral order to be monogenic. -/
namespace SawinSplitting

theorem distinct_primes_of_quadratic_root
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [Nonempty (p.primesOver B)] (σ : B ≃ₐ[A] B)
    (s t a : A) (w : B)
    (hw : w^2 - algebraMap A B s*w + algebraMap A B t = 0)
    (hs : σ w = algebraMap A B s-w)
    (ha : a^2-s*a+t ∈ p) (hsep : 2*a-s ∉ p) :
    ∃ P Q : p.primesOver B, P ≠ Q := by
  classical
  let P := Classical.choice (inferInstance : Nonempty (p.primesOver B))
  let Q : p.primesOver B := ⟨P.val.comap σ.toAlgHom, Ideal.IsPrime.comap _,
    Ideal.comap_liesOver (p := p) (Q := P.val) σ.toAlgHom⟩
  refine ⟨P,Q,fun eqn => ?_⟩
  have fixed (x : B) (hx : x ∈ P.val) : σ x ∈ P.val := by
    change x ∈ Q.val
    rwa [← eqn]
  let S := algebraMap A B s
  let D := algebraMap A B a
  have prod : (w-D)*(w-(S-D)) ∈ P.val := by
    have h := (Ideal.mem_of_liesOver P.val p _).mp ha
    apply (P.val.neg_mem_iff).mp
    convert h using 1
    dsimp [S,D]
    simp only [map_add,map_sub,map_mul,map_pow]
    linear_combination -hw
  have both : w-D ∈ P.val ∧ w-(S-D) ∈ P.val := by
    rcases P.property.1.mem_or_mem prod with h | h
    · refine ⟨h,?_⟩
      have hh := P.val.neg_mem (fixed _ h)
      rw [map_sub,hs,show σ D = D from σ.commutes a] at hh
      convert hh using 1
      dsimp [S,D]
      ring
    · refine ⟨?_,h⟩
      have hh := P.val.neg_mem (fixed _ h)
      rw [map_sub,map_sub,hs,show σ S = S from σ.commutes s,show σ D = D from σ.commutes a] at hh
      convert hh using 1
      dsimp [S,D]
      ring
  apply hsep
  apply (Ideal.mem_of_liesOver P.val p _).mpr
  convert P.val.sub_mem both.2 both.1 using 1
  dsimp [S,D]
  simp only [map_sub,map_mul,map_ofNat]
  ring

end SawinSplitting

namespace SawinSplitting
open NumberField
open scoped NumberField

/-- At each odd prime in the list the residue field contains distinct roots
of X²+1. When p is 3 modulo 4, its order is p². -/
theorem odd_root {F : Type*} [Field F] [NumberField F] {p : ℕ}
    (hp : p ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ)) (hodd : p ≠ 2)
    (radicals : ∀ q ∈ ([3,5,7] : List ℕ), ∃ t : F, t^2 = q)
    (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    (bound : P.inertiaDeg ℤ ≤ 2) :
    ∃ a : 𝓞 F, a^2+1 ∈ P ∧ 2*a ∉ P := by
  classical
  have pr : p.Prime := (show ∀ r ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ), r.Prime by decide +kernel) p hp
  let : NeZero p := ⟨pr.ne_zero⟩
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have pprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp pr
  let : pI.IsPrime := (Ideal.span_singleton_prime pprime.ne_zero).mpr pprime
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal (by simp [pI,pr.ne_zero])
  let : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R:=ℤ) P (by
    change (P.under ℤ).IsMaximal
    rw [← Ideal.over_def P pI]
    infer_instance)
  let := Ideal.Quotient.field P
  have card := Ideal.absNorm_eq_pow_inertiaDeg' P pr
  change Nat.card (𝓞 F ⧸ P) = p ^ pI.inertiaDeg' P at card
  rw [Ideal.inertiaDeg'_eq_inertiaDeg pI P] at card
  let := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ pr.ne_zero)
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  have oddp : p%2=1 := Nat.odd_iff.mp (pr.odd_of_ne_two hodd)
  have mod4 : (p^(P.inertiaDeg ℤ))%4 ≠ 3 := by
    have cases : p%4=1 ∨ p%4=3 := by omega
    rcases cases with h | h
    · rw [Nat.pow_mod,h,one_pow]
      decide
    · obtain ⟨q,hq,nonsq⟩ := SawinPrimeData.three_radicals hp h
      obtain ⟨t,ht⟩ := radicals q hq
      have ns (x : ZMod p) : x^2 ≠ (q : ZMod p) := by
        intro e
        apply nonsq x.val
        simpa [pow_two,ZMod.val_mul,ZMod.val_natCast] using congrArg ZMod.val e
      have degree := (OMA.SawinLocal.odd_radical_inertia pr ns t ht P).antisymm' bound
      rw [degree,sq,Nat.mul_mod p p,h]
      decide
  have fieldCard : Fintype.card (𝓞 F ⧸ P) = p^(P.inertiaDeg ℤ) := Nat.card_eq_fintype_card.symm.trans card
  have can : IsSquare (-1 : 𝓞 F ⧸ P) := FiniteField.isSquare_neg_one_iff.mpr (by
    rwa [fieldCard])
  obtain ⟨x,hx⟩ := can
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : a^2+1 ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_add,map_pow,map_one,pow_two,← hx,neg_add_cancel]
  have a_unit : a ∉ P := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h,zero_mul] at hx
    exact one_ne_zero (neg_eq_zero.mp hx)
  have two_unit : (2:𝓞 F) ∉ P := by
    intro h
    have z : (2:ℤ) ∈ pI := (Ideal.mem_of_liesOver P pI (2:ℤ)).mpr (by simpa using h)
    have div : p ∣ 2 := by exact_mod_cast (Ideal.mem_span_singleton.mp z)
    exact ((Nat.dvd_prime Nat.prime_two).mp div).elim pr.ne_one hodd
  exact ⟨a,ha,fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim two_unit a_unit⟩

end SawinSplitting

namespace SawinSplitting
open NumberField Polynomial OMA.SawinLocal
open scoped NumberField

/-- Every prime in Sawin's prescribed list splits in the quadratic extension
obtained by adjoining a square root of minus one. The real field's small
inertia degrees and the specified square roots are the only local inputs. -/
theorem all_primes_split {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (deg : Module.finrank F K=2)
    (radicals : ∀ q ∈ ([3,5,7] : List ℕ), ∃ t : F, t^2=q)
    (i : K) (hi : i^2 = -1) (σ : K ≃ₐ[F] K) (hs : σ i = -i)
    {p : ℕ} (hp : p ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ)) (P : Ideal (𝓞 F)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] (bound : P.inertiaDeg ℤ ≤ 2) :
    Nat.card (P.primesOver (𝓞 K))=2 := by
  let τ := RingOfIntegers.mapAlgEquiv (k:=F) σ
  suffices h : ∃ P₁ P₂ : P.primesOver (𝓞 K), P₁ ≠ P₂ by
    obtain ⟨P₁,P₂,hne⟩ := h
    exact two_primes_over_card deg P P₁ P₂ hne
  by_cases dyadic : p=2
  · subst p
    obtain ⟨a,ha⟩ := radicals 3 (by decide)
    obtain ⟨b,hb⟩ := radicals 5 (by decide)
    obtain ⟨y,w,_,hw,hτ,hy,hn⟩ := dyadicSplitWitness a b ha hb i hi σ hs P
    apply distinct_primes_of_quadratic_root P τ 1 1 y w
    · simpa using hw
    · simpa [τ] using hτ
    · simpa using hy
    · exact hn
  · obtain ⟨a,ha,hn⟩ := odd_root hp dyadic radicals P bound
    have intI : IsIntegral ℤ i := by
      refine ⟨(X^2+C 1 : ℤ[X]), monic_X_pow_add_C _ (by decide), ?_⟩
      simp [hi]
    let j : 𝓞 K := ⟨i,intI⟩
    have hj : j^2+1=0 := by
      apply Subtype.ext
      change i^2+1=0
      rw [hi,neg_add_cancel]
    have hτ : τ j = -j := Subtype.ext hs
    apply distinct_primes_of_quadratic_root P τ 0 1 a j
    · simpa using hj
    · simpa using hτ
    · simpa using ha
    · simpa using hn

end SawinSplitting

namespace OMA.SawinAdjoinI

open NumberField Polynomial

universe u

/-- A totally real number field has a totally complex quadratic extension generated by
an algebraic integer with square minus one. Its nontrivial involution negates that integer. -/
theorem exists_quadratic_i (F : Type u) [Field F] [NumberField F] [IsTotallyReal F] :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : NumberField K) (_ : Algebra F K)
        (_ : Algebra.IsQuadraticExtension F K) (_ : IsTotallyComplex K)
        (i : K) (σ : K ≃ₐ[F] K),
      i^2 = -1 ∧ IsIntegral ℤ i ∧ Algebra.adjoin F {i} = ⊤ ∧
      σ i = -i ∧ ∀ z, σ (σ z) = z := by
  classical
  let w := Classical.arbitrary (InfinitePlace F)
  let e : F →+* ℝ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  have hnr : Fact (∀ x : F, x ^ 2 ≠ (-1 : F) + 0 * x) := ⟨by
    intro x hx
    have h := congrArg e hx
    simp at h
    nlinarith [sq_nonneg (e x)]⟩
  let K := QuadraticAlgebra F (-1) 0
  let : Field K := inferInstanceAs (Field (QuadraticAlgebra F (-1) 0))
  let : NumberField K := NumberField.of_module_finite F K
  have hdeg : Algebra.IsQuadraticExtension F K :=
    { finrank_eq_two' := QuadraticAlgebra.finrank_eq_two (-1 : F) 0 }
  let i : K := QuadraticAlgebra.omega
  have hi : i^2 = -1 := by
    change QuadraticAlgebra.omega ^ 2 = (-1 : QuadraticAlgebra F (-1) 0)
    simp [pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have hcomplex : IsTotallyComplex K := ⟨fun place => by
    apply InfinitePlace.not_isReal_iff_isComplex.mp
    intro hreal
    let emb := InfinitePlace.embedding_of_isReal hreal
    have bad := congrArg emb hi
    simp at bad
    nlinarith [sq_nonneg (emb i)]⟩
  let σ : K ≃ₐ[F] K :=
    { toFun := star
      invFun := star
      left_inv := star_involutive
      right_inv := star_involutive
      map_mul' := fun x y => by rw [star_mul,mul_comm]
      map_add' := star_add
      commutes' := fun t => by
        change star (⟨t,0⟩ : QuadraticAlgebra F (-1) 0) = ⟨t,0⟩
        simp }
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hdeg, hcomplex,
    i, σ, hi, ?_, ?_, ?_, star_involutive⟩
  · refine ⟨(X^2+C 1 : ℤ[X]),monic_X_pow_add_C _ (by decide),?_⟩
    simp [hi]
  · apply top_unique
    rintro ⟨x,y⟩ _
    rw [QuadraticAlgebra.mk_eq_add_smul_omega]
    exact (Algebra.adjoin F {i}).add_mem ((Algebra.adjoin F {i}).algebraMap_mem _)
      ((Algebra.adjoin F {i}).smul_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  · change star (QuadraticAlgebra.omega : QuadraticAlgebra F (-1) 0) = -QuadraticAlgebra.omega
    apply QuadraticAlgebra.ext <;> simp

end OMA.SawinAdjoinI

/- A quadratic extension obtained by adjoining i to a number field containing
√3 has trivial relative different. Derivatives at two primitive integral roots
put 2 and 3 in the different, and the absolute discriminant follows. -/
namespace OMA.SawinLocal
open NumberField Polynomial
open scoped NumberField

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

omit [NumberField F] [NumberField K] in
private theorem adjoin_of_not_fixed (deg : Module.finrank F K = 2) (σ : K ≃ₐ[F] K)
    (x : K) (hx : σ x ≠ x) : Algebra.adjoin F {x} = ⊤ := by
  have prime : (Module.finrank F K).Prime := by rw [deg]; decide
  apply ((Subalgebra.isSimpleOrder_of_finrank_prime F K prime).eq_bot_or_eq_top
    (Algebra.adjoin F {x})).resolve_left
  intro h
  have hmem : x ∈ Algebra.adjoin F ({x} : Set K) := Algebra.subset_adjoin (by simp)
  rw [h] at hmem
  obtain ⟨y,rfl⟩ := Algebra.mem_bot.mp hmem
  exact hx (σ.commutes y)

private theorem derivative_mem (x : 𝓞 K) (primitive : Algebra.adjoin F {(x : K)} = ⊤)
    (f : (𝓞 F)[X]) (ann : aeval x f = 0) :
    aeval x (derivative f) ∈ differentIdeal (𝓞 F) (𝓞 K) := by
  have h := aeval_derivative_mem_differentIdeal (𝓞 F) F K x primitive
  obtain ⟨g,rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) ann
  rw [derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
  exact Ideal.mul_mem_right _ _ h

theorem cm_different_eq_top (deg : Module.finrank F K = 2)
    (a : F) (ha : a^2=3) (i : K) (hi : i^2 = -1)
    (σ : K ≃ₐ[F] K) (hσ : σ i = -i) : differentIdeal (𝓞 F) (𝓞 K) = ⊤ := by
  let t := algebraMap F K a
  have ht : t^2=3 := by simpa only [t,map_pow,map_ofNat] using congrArg (algebraMap F K) ha
  have ti : t ≠ 0 := by intro hz; rw [hz] at ht; norm_num at ht
  have ii : i ≠ 0 := by intro hz; rw [hz] at hi; norm_num at hi
  have iprim := adjoin_of_not_fixed deg σ i (by
    intro h
    apply ii
    rw [hσ] at h
    linear_combination -h / 2)
  have iint : IsIntegral ℤ i := by
    refine ⟨(X^2 - C (-1) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hi]
  let j : 𝓞 K := ⟨i,iint⟩
  have hj : j^2 = -1 := Subtype.ext hi
  have hderj : 2*j ∈ differentIdeal (𝓞 F) (𝓞 K) := by
    have h := derivative_mem (F:=F) j iprim (X^2+1) (by simp [hj])
    simpa [derivative_pow,map_ofNat] using h
  let D := differentIdeal (𝓞 F) (𝓞 K)
  have two : (2 : 𝓞 K) ∈ D := by
    convert D.mul_mem_right (-j) hderj using 1
    linear_combination 2*hj
  have hr : (i*t)^2 = -3 := by rw [mul_pow,hi,ht]; norm_num
  let u := (1+i*t)/2
  have hu : u^2 = u-1 := by dsimp [u]; linear_combination hr / 4
  have huInt : IsIntegral ℤ u := by
    refine ⟨(X^2-(X-C 1) : ℤ[X]), monic_X_pow_sub (by rw [degree_X_sub_C]; norm_num), ?_⟩
    simp [hu]
  let w : 𝓞 K := ⟨u,huInt⟩
  have hw : w^2=w-1 := Subtype.ext hu
  have uprim := adjoin_of_not_fixed deg σ u (by
    intro h
    apply mul_ne_zero ii ti
    dsimp [u,t] at h ⊢
    simp only [map_div₀,map_add,map_one,map_mul,hσ,AlgEquiv.commutes,map_ofNat] at h
    linear_combination -h)
  have hderw : 2*w-1 ∈ D := by
    have h := derivative_mem (F:=F) w uprim (X^2-X+1) (by simp [hw])
    simpa [derivative_pow,map_ofNat] using h
  have three : (3 : 𝓞 K) ∈ D := by
    convert D.mul_mem_right (-(2*w-1)) hderw using 1
    linear_combination 4*hw
  apply D.eq_top_iff_one.mpr
  convert D.sub_mem three two using 1
  norm_num

theorem cm_discriminant (deg : Module.finrank F K = 2)
    (a : F) (ha : a^2=3) (i : K) (hi : i^2 = -1)
    (σ : K ≃ₐ[F] K) (hσ : σ i = -i) :
    (discr K).natAbs = (discr F).natAbs^2 := by
  simpa [cm_different_eq_top deg a ha i hi σ hσ,deg] using
    natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)

end OMA.SawinLocal

namespace SawinSplitting
open NumberField
open scoped NumberField
universe u

/-- The complex extension and all 22 splitting conditions follow from a real
field containing just √3, √5 and √7 and the upper inertia-degree bound. -/
theorem cm_for_real_field (F : Type u) [Field F] [NumberField F] [IsTotallyReal F]
    (radicals : ∀ q ∈ ([3,5,7] : List ℕ), ∃ t : F, t^2=q)
    (inertia : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ), ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F),
      P.inertiaDeg ℤ ≤ 2) :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : NumberField K) (_ : IsTotallyComplex K)
      (_ : Algebra F K) (_ : Algebra.IsQuadraticExtension F K),
      |(discr K : ℝ)| / |(discr F : ℝ)| = |(discr F : ℝ)| ∧
      ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ), ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F),
        Nat.card (P.primesOver (𝓞 K))=2 := by
  classical
  obtain ⟨K, fld, ch, nf, alg, quad, cm, i, σ, hi, _, _, hs, _⟩ :=
    OMA.SawinAdjoinI.exists_quadratic_i F
  obtain ⟨a,ha⟩ := radicals 3 (by decide)
  have d := Algebra.IsQuadraticExtension.finrank_eq_two F K
  have disc := OMA.SawinLocal.cm_discriminant d a ha i hi σ hs
  have eqr : |(discr K : ℝ)| = |(discr F : ℝ)|^2 := by
    simpa only [Nat.cast_pow, Nat.cast_natAbs,Int.cast_abs] using congrArg (fun n : ℕ => (n:ℝ)) disc
  have pos : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
  refine ⟨K,fld,ch,nf,cm,alg,quad,?_,?_⟩
  · rw [eqr, sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr pos)]
  · intro p hp P hP
    let : P.IsPrime := hP.1
    let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
    exact all_primes_split d radicals i hi σ hs hp P (inertia p hp P hP)

end SawinSplitting

/- Transfer of the absolute discriminant bound and local data from a
fixed base field to its unramified extensions with specified splitting. -/
namespace OMA.SawinLocal
open NumberField
open scoped NumberField

variable {M F : Type*} [Field M] [NumberField M] [Field F] [NumberField F] [Algebra M F]

theorem different_eq_top_of_unramified
    (unram : ∀ (P : Ideal (𝓞 F)) [P.IsMaximal], Algebra.IsUnramifiedAt (𝓞 M) P) :
    differentIdeal (𝓞 M) (𝓞 F) = ⊤ := by
  by_contra h
  obtain ⟨P,hP,hDP⟩ := Ideal.exists_le_maximal _ h
  let : P.IsPrime := hP.isPrime
  exact (not_dvd_differentIdeal_iff.mpr (@unram P hP)) (Ideal.dvd_iff_le.mpr hDP)

theorem ef_eq_one_of_split_count (p : Ideal (𝓞 M)) [p.IsPrime]
    (split : Nat.card (p.primesOver (𝓞 F)) = Module.finrank M F)
    (Q : p.primesOver (𝓞 F)) :
    Q.1.ramificationIdx (𝓞 M) = 1 ∧ Q.1.inertiaDeg (𝓞 M) = 1 := by
  classical
  let : Fintype (p.primesOver (𝓞 F)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  let mass := fun q : p.primesOver (𝓞 F) => q.1.ramificationIdx (𝓞 M) * q.1.inertiaDeg (𝓞 M)
  have total : ∑ q : p.primesOver (𝓞 F), mass q = Module.finrank M F := by
    rw [IsFractionRing.finrank_eq (𝓞 M) M (𝓞 F) F]
    exact Ideal.sum_ramification_inertia_eq_finrank p (𝓞 F)
  have ge (q : p.primesOver (𝓞 F)) : 1 ≤ mass q :=
    Nat.mul_pos (Ideal.ramificationIdx_pos q.1 _) (Ideal.inertiaDeg_pos q.1 _)
  have one : mass Q = 1 := by
    by_contra h
    have lt : (∑ _ : p.primesOver (𝓞 F), 1) < ∑ q : p.primesOver (𝓞 F), mass q :=
      Finset.sum_lt_sum (fun q _ => ge q) ⟨Q,Finset.mem_univ _, Nat.lt_of_le_of_ne (ge Q) (Ne.symm h)⟩
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
      ← Nat.card_eq_fintype_card,split,total,lt_self_iff_false] at lt
  exact (mul_eq_one_iff_of_one_le (Ideal.ramificationIdx_pos Q.1 _) (Ideal.inertiaDeg_pos Q.1 _)).mp one

private theorem abs_discr_natAbs (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]

theorem baseTower_transfer {S T : List ℕ} {e : ℕ → ℕ} {R : ℝ}
    (root : |(discr M : ℝ)| ≤ R ^ Module.finrank ℚ M)
    (radicals : ∀ q ∈ T, ∃ x : M, x^2=q)
    (base : ∀ p ∈ S, ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
      P.1.ramificationIdx ℤ = e p ∧ P.1.inertiaDeg ℤ ≤ 2)
    (unram : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    (split : ∀ p ∈ S, ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      Q.1.ramificationIdx (𝓞 M) = 1 ∧ Q.1.inertiaDeg (𝓞 M) = 1) :
    |(discr F : ℝ)| ≤ R ^ Module.finrank ℚ F ∧
      (∀ q ∈ T, ∃ x : F, x^2=q) ∧
      (∀ p ∈ S, ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        Q.1.ramificationIdx ℤ = e p ∧ Q.1.inertiaDeg ℤ ≤ 2) := by
  refine ⟨?_,?_,?_⟩
  · have d : (discr F).natAbs = (discr M).natAbs ^ Module.finrank M F := by
      simpa [unram] using natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        M (𝓞 M) F (𝓞 F)
    calc
      |(discr F : ℝ)| = |(discr M : ℝ)| ^ Module.finrank M F := by
        simpa only [abs_discr_natAbs, Nat.cast_pow] using congrArg (Nat.cast (R:=ℝ)) d
      _ ≤ (R ^ Module.finrank ℚ M) ^ Module.finrank M F :=
        pow_le_pow_left₀ (abs_nonneg _) root _
      _ = _ := by rw [← pow_mul,Module.finrank_mul_finrank]
  · intro q hq
    obtain ⟨x,hx⟩ := radicals q hq
    exact ⟨algebraMap M F x, by simpa using congrArg (algebraMap M F) hx⟩
  · intro p hp Q
    let B := Q.1.under (𝓞 M)
    let P := Ideal.primesOver.mk (Ideal.span {(p : ℤ)}) B
    obtain ⟨he,hf⟩ := base p hp P
    obtain ⟨heQ,hfQ⟩ := split p hp Q
    simpa only [Ideal.ramificationIdx_tower (R:=ℤ) B Q.1,Ideal.inertiaDeg_tower (R:=ℤ) B Q.1,
      heQ,hfQ,mul_one] using And.intro he hf

theorem baseTower_of_split_count {S T : List ℕ} {e : ℕ → ℕ} {R : ℝ}
    (root : |(discr M : ℝ)| ≤ R ^ Module.finrank ℚ M)
    (radicals : ∀ q ∈ T, ∃ x : M, x^2=q)
    (base : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
      P.ramificationIdx ℤ = e p ∧ P.inertiaDeg ℤ ≤ 2)
    (unram : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    (split : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
      Nat.card (P.primesOver (𝓞 F)) = Module.finrank M F) :
    |(discr F : ℝ)| ≤ R ^ Module.finrank ℚ F ∧
      (∀ q ∈ T, ∃ x : F, x^2=q) ∧
      (∀ p ∈ S, ∀ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        Q.ramificationIdx ℤ = e p ∧ Q.inertiaDeg ℤ ≤ 2) := by
  obtain ⟨d,r,localData⟩ := baseTower_transfer root radicals
    (fun p hp P => base p hp P.1 P.2) unram (fun p hp Q => by
      let P := Q.1.under (𝓞 M)
      let basePrime := Ideal.primesOver.mk (Ideal.span {(p:ℤ)}) P
      exact ef_eq_one_of_split_count P (split p hp P basePrime.2)
        (Ideal.primesOver.mk P Q.1))
  exact ⟨d,r,fun p hp Q hQ => localData p hp ⟨Q,hQ⟩⟩

end OMA.SawinLocal

/- Residue degrees in a multiquadratic Galois extension of the rationals
divide two, including primes ramified in that extension. -/
namespace OMA.SawinLocal
open NumberField
open scoped NumberField

theorem exponent_two_of_quadratic_generators {A K : Type*} [Field A] [Field K] [Algebra A K]
    (s : Set K) (gen : Algebra.adjoin A s = ⊤)
    (quadratic : ∀ x ∈ s, ∃ b : A, x^2=algebraMap A K b) (σ : K ≃ₐ[A] K) : σ^2=1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top gen
  intro x hx
  obtain ⟨b,hb⟩ := quadratic x hx
  have h2 : (σ x)^2=x^2 := by rw [← map_pow,hb,σ.commutes]
  change σ (σ x) = x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
  · rw [h,h]
  · rw [h,map_neg,h,neg_neg]

theorem inertia_dvd_exponent {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    {n : ℕ} (expo : ∀ σ : Gal(M/ℚ), σ^n=1)
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] : P.inertiaDeg ℤ ∣ n := by
  classical
  let pI : Ideal ℤ := Ideal.span {(p:ℤ)}
  have ip : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let : pI.IsPrime := (Ideal.span_singleton_prime ip.ne_zero).mpr ip
  have nonzero : pI ≠ ⊥ := by simp [pI,hp.ne_zero]
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal nonzero
  let : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R:=ℤ) P (by
    change (P.under ℤ).IsMaximal
    rw [← Ideal.over_def P pI]
    infer_instance)
  let := Ring.HasFiniteQuotients.finiteQuotient nonzero
  let := Ring.HasFiniteQuotients.finiteQuotient <|
    Ideal.ne_bot_of_mem_primesOver nonzero (Ideal.primesOver.mk pI P).2
  let := Fintype.ofFinite (ℤ ⧸ pI)
  let := Fintype.ofFinite (𝓞 M ⧸ P)
  let := Ideal.Quotient.field pI
  let := Ideal.Quotient.field P
  let : MulSemiringAction Gal(M/ℚ) (𝓞 M) := IsIntegralClosure.MulSemiringAction ℤ ℚ M (𝓞 M)
  have := IsGaloisGroup.of_isFractionRing Gal(M/ℚ) ℤ (𝓞 M) ℚ M
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ pI) (𝓞 M ⧸ P)
  obtain ⟨τ,hτ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(M/ℚ) pI P frob
  have localExp : τ^n=1 := Subtype.ext (expo τ.1)
  have lifted : frob^n=1 := by rw [← hτ,← map_pow,localExp,map_one]
  have deg := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ℤ ⧸ pI) (𝓞 M ⧸ P)
  rw [Ideal.inertiaDeg_eq_of_isMaximal pI P,← deg]
  exact orderOf_dvd_of_pow_eq_one lifted

open Polynomial in
theorem galois_of_quadratic_generators {M : Type*} [Field M] [NumberField M]
    (s : Set M) (gen : Algebra.adjoin ℚ s = ⊤)
    (quadratic : ∀ x ∈ s, ∃ b : ℚ, x^2=algebraMap ℚ M b) : IsGalois ℚ M := by
  refine isGalois_iff.mpr ⟨inferInstance,normal_iff.mpr fun z => ⟨.of_finite _ _,?_⟩⟩
  apply IntermediateField.splits_of_mem_adjoin (F:=ℚ) (K:=M) (L:=M) (S:=s) (x:=z)
  · intro x hx
    obtain ⟨b,hb⟩ := quadratic x hx
    let f : ℚ[X] := X^2-C b
    have factor : f.map (algebraMap ℚ M) = (X-C x)*(X-C (-x)) := by
      simp only [f,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,← hb,map_pow,map_neg]
      ring
    have root : aeval x f=0 := by simp [f,hb]
    have div := Polynomial.map_dvd (algebraMap ℚ M) (minpoly.dvd ℚ x root)
    rw [factor] at div
    exact ⟨.of_finite _ _,((Splits.X_sub_C x).mul (Splits.X_sub_C (-x))).of_dvd
      (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) div⟩
  · rw [IntermediateField.adjoin_eq_top_of_algebra (F:=ℚ) (S:=s) gen]
    trivial

theorem multiquadratic_inertia_le_two {M : Type*} [Field M] [NumberField M]
    (s : Set M) (gen : Algebra.adjoin ℚ s = ⊤)
    (quadratic : ∀ x ∈ s, ∃ b : ℚ, x^2=algebraMap ℚ M b)
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] : P.inertiaDeg ℤ ≤ 2 := by
  have := galois_of_quadratic_generators s gen quadratic
  exact Nat.le_of_dvd (by decide)
    (inertia_dvd_exponent (exponent_two_of_quadratic_generators s gen quadratic) hp P)

theorem radical_generated_inertia {M : Type*} [Field M] [NumberField M]
    {T : List ℕ} (r : {q : ℕ // q ∈ T} → M) (sq : ∀ q, (r q)^2=(q.val : M))
    (gen : Algebra.adjoin ℚ (Set.range r)=⊤)
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] : P.inertiaDeg ℤ ≤ 2 := by
  apply multiquadratic_inertia_le_two (Set.range r) gen _ hp P
  rintro x ⟨q,rfl⟩
  exact ⟨q.val,by simpa using sq q⟩

end OMA.SawinLocal

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R1_H1_R1
open NumberField
open scoped NumberField

/-- The fixed totally real multiquadratic field and its finite arithmetic data.
The images of the thirteen square roots generate the entire base over Q. -/
def H1 : Prop :=
  let T : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43]
  let S : List ℕ := [2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179]
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsTotallyReal M)
    (r : {q : ℕ // q ∈ T} → M),
    (∀ q, (r q)^2 = (q.val : M)) ∧ Algebra.adjoin ℚ (Set.range r) = ⊤ ∧
    |(discr M : ℝ)| ≤ (Real.sqrt 26165522663340060)^Module.finrank ℚ M ∧
    ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M),
      P.ramificationIdx ℤ = (if p ≤ 29 then 2 else 1)

/-- Arbitrarily large totally real extensions of that fixed field, unramified
at finite primes and split completely above each rational prime on the list. -/
def H2 : Prop :=
  let T : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43]
  let S : List ℕ := [2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179]
  ∀ (M : Type) [Field M] [NumberField M] [IsTotallyReal M] (r : {q : ℕ // q ∈ T} → M),
    (∀ q, (r q)^2 = (q.val : M)) → Algebra.adjoin ℚ (Set.range r) = ⊤ →
    ∀ N : ℕ, ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsTotallyReal F) (_ : Algebra M F),
      N ≤ Module.finrank ℚ F ∧ differentIdeal (𝓞 M) (𝓞 F) = ⊤ ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M),
        Nat.card (P.primesOver (𝓞 F)) = Module.finrank M F

theorem main : H1 → H2 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R1.H1 := by
  classical
  intro finiteBase tower
  obtain ⟨M,fM,nM,rM,r,hr,hgen,root,localM⟩ := finiteBase
  intro N
  obtain ⟨F,fF,nF,rF,aMF,large,unram,split⟩ := tower M r hr hgen N
  have radicals : ∀ q ∈ ([3,5,7]:List ℕ), ∃ x : M, x^2=q := by
    intro q hq
    have sub : ∀ q ∈ ([3,5,7]:List ℕ), q ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ) := by decide
    exact ⟨r ⟨q,sub q hq⟩,hr ⟨q,sub q hq⟩⟩
  have localBounds : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ),
      ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M),
        P.ramificationIdx ℤ = (if p≤29 then 2 else 1) ∧ P.inertiaDeg ℤ ≤ 2 := by
    intro p hp P hP
    let : P.IsPrime := hP.1
    let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
    exact ⟨localM p hp P hP, OMA.SawinLocal.radical_generated_inertia r hr hgen
      ((show ∀ r ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ), r.Prime by decide +kernel) p hp) P⟩
  obtain ⟨rootF,radF,localF⟩ := OMA.SawinLocal.baseTower_of_split_count
    (S:=([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ)) (e:=fun p => if p≤29 then 2 else 1) root radicals localBounds unram split
  obtain ⟨K,fK,cK,nK,rK,aFK,qFK,disc,primes⟩ := SawinSplitting.cm_for_real_field F radF
    (fun p hp P hP => (localF p hp P hP).2)
  refine ⟨F,K,fF,inferInstance,nF,rF,fK,cK,nK,rK,aFK,qFK,large,disc.le.trans rootF,?_⟩
  intro p hp P hP
  have hp' : p ∈ ([2,3,5,7,11,13,17,19,23,29,47,71,79,97,101,107,109,139,151,163,167,179] : List ℕ) := by simpa using hp
  exact ⟨(localF p hp' P hP).1,(localF p hp' P hP).2,primes p hp' P hP⟩

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R1_H1_R1
