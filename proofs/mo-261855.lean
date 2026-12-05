import OMAStatements.S_mo_261855

/-!
# The hull of a prime ideal in a commutative complex Banach algebra

The closure of the ideal yields a quotient with no nontrivial idempotents.
To turn this into connectedness, we prove the clopen interpolation form of
the Šilov idempotent theorem for complex Banach algebras. The Laurent cut
argument follows the idea in P. Scholze, *Berkovich Motives*, Theorem 2.18.

Original question: https://mathoverflow.net/questions/261855/hulls-of-non-closed-prime-ideals
Reference for the Laurent cuts: https://people.mpim-bonn.mpg.de/scholze/BerkovichMotives.pdf#page=11
-/

section
/-! A prime ideal of a complex Banach algebra has an indecomposable Banach quotient by its closure. -/

open Set Filter Topology
namespace PrimeHull

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Small elements are of the form `b²+b` with `1+b` invertible. -/
private theorem small_roots :
    (fun b : A => b * b + b) '' Metric.ball 0 1 ∈ 𝓝 (0 : A) := by
  have hi := hasStrictFDerivAt_id (𝕜 := ℂ) (0 : A)
  have hd : HasStrictFDerivAt (fun b : A => b * b + b) (ContinuousLinearMap.id ℂ A) 0 := by
    simpa [Pi.mul_def, Pi.add_def, id_def] using (hi.mul hi).add hi
  have hm := hd.map_nhds_eq_of_surj (by simp)
  have hb := Filter.image_mem_map (m := fun b : A => b * b + b)
    (Metric.ball_mem_nhds (0 : A) (by norm_num : 0 < (1 : ℝ)))
  rw [hm] at hb
  simpa using hb

/-- If `x²-x` belongs to the closure of the prime ideal, one of `x` and `x-1` does as well. -/
theorem trivial_mod_closure (P : Ideal A) (hp : P.IsPrime) (x : A)
    (hx : x * x - x ∈ P.closure) : x ∈ P.closure ∨ x - 1 ∈ P.closure := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (small_roots (A := A))
  obtain ⟨p, hpP, hnear⟩ := Metric.mem_closure_iff.mp
    (show x*x-x ∈ closure (P : Set A) from hx) ε hε
  obtain ⟨b, hb, he⟩ := hball (show x*x-x-p ∈ Metric.ball (0 : A) ε by
    simpa [Metric.mem_ball, dist_eq_norm] using hnear)
  change b*b+b = x*x-x-p at he
  have hnorm : ‖b‖ < 1 := by simpa [Metric.mem_ball] using hb
  have hu : IsUnit (b + 1) := by
    rw [add_comm, ← sub_neg_eq_add]
    exact (Units.oneSub (-b) (by simpa using hnorm)).isUnit
  have inJ : ∀ {a : A}, a ∈ P → a ∈ P.closure := fun h => subset_closure h
  have hbJ : b ∈ P.closure := (P.closure.mul_unit_mem_iff_mem hu).mp (by
    rw [mul_add, mul_one, he]
    exact P.closure.sub_mem hx (inJ hpP))
  have hfac : (x+b) * (x-b-1) = p := by linear_combination -he
  rcases hp.mem_or_mem (hfac ▸ hpP) with h | h
  · exact Or.inl (by simpa using P.closure.sub_mem (inJ h) hbJ)
  · right
    convert P.closure.add_mem (inJ h) hbJ using 1
    ring

/-- The complete quotient has only its two scalar idempotents. -/
theorem quotient_idempotents (P : Ideal A) (hp : P.IsPrime) (e : A ⧸ P.closure)
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e
  have hx : x*x-x ∈ P.closure := Ideal.Quotient.eq.mp (by simpa using he.eq)
  rcases trivial_mod_closure P hp x hx with h | h
  · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  · exact Or.inr (Ideal.Quotient.eq.mpr h)

end PrimeHull
end

section
open Set Topology WeakDual
namespace PrimeHull

universe u
variable {A : Type u} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private noncomputable def pull (I : Ideal A) [IsClosed (I : Set A)]
    (φ : characterSpace ℂ (A ⧸ I)) : characterSpace ℂ A :=
  CharacterSpace.equivAlgHom.symm
    ((CharacterSpace.equivAlgHom φ).comp (Ideal.Quotient.mkₐ ℂ I))

private theorem continuous_pull (I : Ideal A) [IsClosed (I : Set A)] : Continuous (pull I) := by
  apply Continuous.subtype_mk
  apply WeakDual.continuous_of_continuous_eval
  intro a
  exact (WeakDual.eval_continuous (𝕜 := ℂ) (Ideal.Quotient.mk I a)).comp continuous_subtype_val

private theorem hull_image (P : Ideal A) [IsClosed (P.closure : Set A)] :
    pull P.closure '' univ = {φ : characterSpace ℂ A | ∀ a ∈ P, φ a = 0} := by
  ext φ
  constructor
  · rintro ⟨ψ, -, rfl⟩ a ha
    change (CharacterSpace.equivAlgHom ψ) (Ideal.Quotient.mk P.closure a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show a ∈ P.closure from subset_closure ha), map_zero]
  · intro h
    have hz : ∀ a ∈ P.closure, φ a = 0 :=
      fun _ ha => closure_minimal (fun a ha => h a ha)
        (isClosed_eq (CharacterSpace.toCLM φ).continuous continuous_const) ha
    let ψ := CharacterSpace.equivAlgHom.symm (Ideal.Quotient.liftₐ P.closure
      (CharacterSpace.equivAlgHom φ) hz)
    exact ⟨ψ, mem_univ _, CharacterSpace.equivAlgHom.injective (by
      simp only [pull, ψ, Equiv.apply_symm_apply]
      rfl)⟩

/-- The clopen interpolation statement of the classical Šilov idempotent theorem. -/
def ClopenInterpolation (B : Type u) [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] : Prop :=
  ∀ U : Set (characterSpace ℂ B), IsClopen U → ∃ e : B,
    IsIdempotentElem e ∧ (∀ φ ∈ U, φ e = 1) ∧ (∀ φ ∉ U, φ e = 0)

/-- Reduction of the original hull question to Šilov interpolation for its complete quotient. -/
theorem hull_connected_from_interpolation (P : Ideal A) (hp : P.IsPrime)
    [IsClosed (P.closure : Set A)] (hŠ : ClopenInterpolation (A ⧸ P.closure)) :
    IsConnected {φ : characterSpace ℂ A | ∀ x ∈ P, φ x = 0} := by
  let : Nontrivial (A ⧸ P.closure) := Ideal.Quotient.nontrivial_iff.mpr (P.closure_ne_top hp.ne_top)
  have : ConnectedSpace (characterSpace ℂ (A ⧸ P.closure)) := by
    apply connectedSpace_iff_clopen.mpr
    refine ⟨inferInstance, fun U hU => ?_⟩
    obtain ⟨e, he, h₁, h₀⟩ := hŠ U hU
    rcases quotient_idempotents P hp e he with rfl | rfl
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (by
        intro φ hφ
        simpa using h₁ φ hφ))
    · exact Or.inr (Set.eq_univ_iff_forall.mpr (by
        intro φ
        by_contra h
        simpa using h₀ φ h))
  rw [← hull_image P]
  exact isConnected_univ.image _ (continuous_pull P.closure).continuousOn

end PrimeHull
end

/-! The coefficient norm on finite polynomials and Laurent polynomials. -/

noncomputable section
namespace PrimeHull.Wiener
open Finset
variable {A G : Type*} [NormedCommRing A]

noncomputable def mass (x : AddMonoidAlgebra A G) : ℝ :=
  x.coeff.sum (fun _ a => ‖a‖)

private lemma mass_on (x : AddMonoidAlgebra A G) (s : Finset G) (h : x.coeff.support ⊆ s) :
    mass x = ∑ i ∈ s, ‖x.coeff i‖ :=
  Finsupp.sum_of_support_subset _ h _ (by simp)

@[simp] lemma mass_zero : mass (0 : AddMonoidAlgebra A G) = 0 := by simp [mass]

@[simp] lemma mass_single (g : G) (a : A) : mass (AddMonoidAlgebra.single g a) = ‖a‖ := by
  simp [mass, Finsupp.sum_single_index]

lemma mass_add (x y : AddMonoidAlgebra A G) : mass (x+y) ≤ mass x + mass y := by
  classical
  let s := x.coeff.support ∪ y.coeff.support
  have hx : x.coeff.support ⊆ s := Finset.subset_union_left
  have hy : y.coeff.support ⊆ s := Finset.subset_union_right
  rw [mass_on x s hx, mass_on y s hy, mass_on (x+y) s (by
    simpa [s] using Finsupp.support_add (g₁ := x.coeff) (g₂ := y.coeff)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => norm_add_le _ _

@[simp] lemma mass_neg (x : AddMonoidAlgebra A G) : mass (-x) = mass x := by
  simp [mass, Finsupp.sum, Finsupp.support_neg]

lemma mass_eq_zero {x : AddMonoidAlgebra A G} (h : mass x = 0) : x = 0 := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext i
  by_cases hi : i ∈ x.coeff.support
  · exact norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ x.coeff.support) => norm_nonneg (x.coeff j))).mp h i hi)
  · simpa using (Finsupp.notMem_support_iff.mp hi)

lemma mass_sum {ι : Type*} (s : Finset ι) (v : ι → AddMonoidAlgebra A G) :
    mass (∑ i ∈ s, v i) ≤ ∑ i ∈ s, mass (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (mass_add _ _).trans (add_le_add_right ih _)

variable [AddCommMonoid G]

lemma mass_mul (x y : AddMonoidAlgebra A G) : mass (x*y) ≤ mass x * mass y := by
  classical
  rw [AddMonoidAlgebra.mul_def]
  unfold Finsupp.sum
  apply (mass_sum _ _).trans
  unfold mass Finsupp.sum
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply (mass_sum _ _).trans
  apply Finset.sum_le_sum
  intro j _
  simpa only [mass_single] using norm_mul_le (x.coeff i) (y.coeff j)

noncomputable def coeffNorm : RingNorm (AddMonoidAlgebra A G) where
  toFun := mass
  map_zero' := mass_zero
  add_le' := mass_add
  neg' := mass_neg
  mul_le' := mass_mul
  eq_zero_of_map_eq_zero' := fun _ h => mass_eq_zero h

scoped instance polynomialNormedRing : NormedCommRing (AddMonoidAlgebra A G) where
  __ := (coeffNorm (A := A) (G := G)).toNormedRing
  mul_comm := mul_comm

variable [NormedAlgebra ℂ A]

scoped instance polynomialNormedAlgebra : NormedAlgebra ℂ (AddMonoidAlgebra A G) where
  norm_smul_le z p := by
    change mass (z • p) ≤ ‖z‖ * mass p
    classical
    rw [mass_on (z • p) p.coeff.support (by
      change (z • p.coeff).support ⊆ p.coeff.support
      exact Finsupp.support_smul), mass, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => norm_smul_le z (p.coeff i)

abbrev Series (A G : Type*) [NormedCommRing A] [AddCommMonoid G] :=
  UniformSpace.Completion (AddMonoidAlgebra A G)


end PrimeHull.Wiener
end

noncomputable section
open UniformSpace
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener
variable {A B G : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [AddCommMonoid G]
  [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def polynomialInclusion : AddMonoidAlgebra A G →ₐ[ℂ] Series A G where
  __ := Completion.coeRingHom
  commutes' _ := rfl

def extend (f : AddMonoidAlgebra A G →ₐ[ℂ] B) (h : Continuous f) : Series A G →ₐ[ℂ] B where
  __ := Completion.extensionHom f.toRingHom h
  commutes' z := by
    change Completion.extensionHom f.toRingHom h (algebraMap ℂ (AddMonoidAlgebra A G) z) = _
    rw [Completion.extensionHom_coe]
    exact f.commutes _

theorem extend_continuous (f : AddMonoidAlgebra A G →ₐ[ℂ] B) (h : Continuous f) :
    Continuous (extend f h) :=
  Completion.continuous_extension

@[simp] theorem extend_inclusion (f : AddMonoidAlgebra A G →ₐ[ℂ] B) (h : Continuous f)
    (p : AddMonoidAlgebra A G) : extend f h (polynomialInclusion p) = f p :=
  Completion.extensionHom_coe f.toRingHom h p

def coefficientMap : A →ₐ[ℂ] Series A G :=
  polynomialInclusion.comp AddMonoidAlgebra.singleZeroAlgHom

@[simp] theorem norm_coefficientMap (a : A) : ‖coefficientMap (G := G) a‖ = ‖a‖ := by
  change ‖((AddMonoidAlgebra.single (0:G) a : AddMonoidAlgebra A G) : Completion (AddMonoidAlgebra A G))‖ = _
  rw [Completion.norm_coe]
  exact mass_single _ _

omit [CompleteSpace B] in
def substitute (f : A →ₐ[ℂ] B) (g : Multiplicative G →* B) : AddMonoidAlgebra A G →ₐ[ℂ] B :=
  AddMonoidAlgebra.liftNCAlgHom f g (fun _ _ => Commute.all _ _)

omit [CompleteSpace B] in
theorem substitute_apply (f : A →ₐ[ℂ] B) (g : Multiplicative G →* B) (p : AddMonoidAlgebra A G) :
    substitute f g p = p.coeff.sum (fun i a => f a * g (.ofAdd i)) := rfl

omit [CompleteSpace B] in
theorem substitute_continuous (f : A →ₐ[ℂ] B) (g : Multiplicative G →* B)
    {K C : ℝ} (hK : 0 ≤ K) (hf : ∀ a, ‖f a‖ ≤ K * ‖a‖)
    (hg : ∀ i, ‖g i‖ ≤ C) : Continuous (substitute f g) := by
  apply (fun h => ((substitute f g).toLinearMap.mkContinuous (K*C) h).continuous)
  intro p
  change ‖substitute f g p‖ ≤ K*C*‖p‖
  rw [substitute_apply]
  change ‖∑ i ∈ p.coeff.support, _‖ ≤ K * C * (∑ i ∈ p.coeff.support, ‖p.coeff i‖)
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ‖f (p.coeff i)‖ * ‖g (.ofAdd i)‖ := norm_mul_le _ _
    _ ≤ (K * ‖p.coeff i‖) * C := mul_le_mul (hf _) (hg _) (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
    _ = _ := by ring

omit [CompleteSpace B] in
@[simp] theorem substitute_single (f : A →ₐ[ℂ] B) (g : Multiplicative G →* B) (i : G) (a : A) :
    substitute f g (AddMonoidAlgebra.single i a) = f a * g (.ofAdd i) := by
  simp [substitute_apply, Finsupp.sum_single_index]

end PrimeHull.Wiener
end

noncomputable section
open UniformSpace Finset
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener
variable {A G H : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [AddCommMonoid G] [AddCommMonoid H]

abbrev pushPolynomial (k : G →+ H) := AddMonoidAlgebra.mapDomainAlgHom ℂ A k

theorem mass_pushPolynomial (k : G →+ H) (p : AddMonoidAlgebra A G) :
    mass (pushPolynomial (A := A) k p) ≤ mass p := by
  have h : pushPolynomial (A := A) k p =
      ∑ i ∈ p.coeff.support, AddMonoidAlgebra.single (k i) (p.coeff i) := by
    calc
      _ = pushPolynomial (A := A) k (p.coeff.sum AddMonoidAlgebra.single) := by
        rw [AddMonoidAlgebra.sum_coeff_single]
      _ = _ := by
        unfold Finsupp.sum
        simp [pushPolynomial]
  rw [h]
  change mass _ ≤ ∑ i ∈ p.coeff.support, ‖p.coeff i‖
  simpa only [mass_single] using
    mass_sum p.coeff.support (fun i => AddMonoidAlgebra.single (k i) (p.coeff i))

def pushSeries (k : G →+ H) : Series A G →ₐ[ℂ] Series A H :=
  extend (polynomialInclusion.comp (pushPolynomial (A := A) k)) (by
    apply (fun h => (((polynomialInclusion (A := A) (G := H)).comp
      (pushPolynomial (A := A) k)).toLinearMap.mkContinuous 1 h).continuous)
    intro p
    change ‖(pushPolynomial (A := A) k p : UniformSpace.Completion (AddMonoidAlgebra A H))‖ ≤ 1 * ‖p‖
    rw [Completion.norm_coe, one_mul]
    exact mass_pushPolynomial k p)

@[simp] theorem pushSeries_inclusion (k : G →+ H) (p : AddMonoidAlgebra A G) :
    pushSeries k (polynomialInclusion p) = polynomialInclusion (pushPolynomial (A := A) k p) :=
  extend_inclusion _ _ _

def monomial (i : G) : Series A G :=
  polynomialInclusion (AddMonoidAlgebra.single i 1)

@[simp] theorem monomial_zero : monomial (A := A) (0 : G) = 1 := by
  change polynomialInclusion (1 : AddMonoidAlgebra A G) = _
  exact map_one _

theorem monomial_add (i j : G) :
    monomial (A := A) (i+j) = monomial (A := A) i * monomial (A := A) j := by
  simp [monomial, ← map_mul]

@[simp] theorem norm_monomial (i : G) : ‖monomial (A := A) i‖ = ‖(1:A)‖ := by
  change ‖((AddMonoidAlgebra.single i (1:A) : AddMonoidAlgebra A G) : Completion (AddMonoidAlgebra A G))‖ = _
  rw [Completion.norm_coe]
  exact mass_single _ _

@[simp] theorem pushSeries_monomial (k : G →+ H) (i : G) :
    pushSeries k (monomial (A := A) i) = monomial (A := A) (k i) := by
  simp [monomial, pushPolynomial]

@[simp] theorem pushSeries_coefficients (k : G →+ H) (a : A) :
    pushSeries k (coefficientMap (G := G) a) = coefficientMap (G := H) a := by
  change pushSeries k (polynomialInclusion (AddMonoidAlgebra.single (0:G) a)) =
    polynomialInclusion (AddMonoidAlgebra.single (0:H) a)
  simp [pushPolynomial]

end PrimeHull.Wiener
end

noncomputable section
open Set Topology WeakDual
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener

variable {A E B : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
  [NormedCommRing E] [NormedAlgebra ℂ E]
  [NormedCommRing B] [NormedAlgebra ℂ B]

def relationIdeal (b : E) : Ideal E := (Ideal.span {b}).closure

scoped instance relationClosed (b : E) : IsClosed (relationIdeal b : Set E) := isClosed_closure

abbrev Quot (b : E) := E ⧸ relationIdeal b

def quotient (b : E) : E →ₐ[ℂ] Quot b := Ideal.Quotient.mkₐ ℂ (relationIdeal b)

theorem quotient_continuous (b : E) : Continuous (quotient b) := by
  apply (fun h => ((quotient b).toLinearMap.mkContinuous 1 h).continuous)
  intro x
  rw [one_mul]
  exact Ideal.Quotient.norm_mk_le (relationIdeal b) x

@[simp] theorem quotient_relation (b : E) : quotient b b = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (subset_closure (Ideal.subset_span (mem_singleton b)))

def induce (b : E) (F : E →ₐ[ℂ] B) (hF : Continuous F) (hb : F b = 0) : Quot b →ₐ[ℂ] B :=
  Ideal.Quotient.liftₐ (relationIdeal b) F (by
    have hspan : Ideal.span {b} ≤ RingHom.ker F.toRingHom := Ideal.span_le.mpr (by
      rintro x (rfl : x = b)
      exact hb)
    intro x hx
    exact closure_minimal hspan (isClosed_eq hF continuous_const) hx)

@[simp] theorem induce_quotient (b : E) (F : E →ₐ[ℂ] B) (hF : Continuous F) (hb : F b = 0) (x : E) :
    induce b F hF hb (quotient b x) = F x := rfl

def innerRelation (a : A) : Series A ℕ := monomial 1 - coefficientMap a
def outerRelation (a : A) : Series A ℕ := 1 - coefficientMap a * monomial 1
def overlapRelation (a : A) : Series A ℤ := monomial 1 - coefficientMap a

abbrev Inner (a : A) := Quot (innerRelation a)
abbrev Outer (a : A) := Quot (outerRelation a)
abbrev Overlap (a : A) := Quot (overlapRelation a)

abbrev pos : ℕ →+ ℤ := Int.ofNatHom.toAddMonoidHom
abbrev neg : ℕ →+ ℤ := -pos

def toInner (a : A) : A →ₐ[ℂ] Inner a := (quotient (innerRelation a)).comp coefficientMap
def toOuter (a : A) : A →ₐ[ℂ] Outer a := (quotient (outerRelation a)).comp coefficientMap
def toOverlap (a : A) : A →ₐ[ℂ] Overlap a := (quotient (overlapRelation a)).comp coefficientMap

private theorem push_cont (k : ℕ →+ ℤ) : Continuous (pushSeries (A := A) k) :=
  extend_continuous _ _

def innerOverlap (a : A) : Inner a →ₐ[ℂ] Overlap a :=
  induce (innerRelation a) ((quotient (overlapRelation a)).comp (pushSeries pos))
    ((quotient_continuous _).comp (push_cont _)) (by
      change quotient (overlapRelation a) (pushSeries pos (monomial 1 - coefficientMap a)) = 0
      rw [map_sub, pushSeries_monomial, pushSeries_coefficients]
      exact quotient_relation (overlapRelation a))

private theorem pos_neg_mul : monomial (A := A) (1 : ℤ) * monomial (-1) = 1 := by
  rw [← monomial_add]
  norm_num

def outerOverlap (a : A) : Outer a →ₐ[ℂ] Overlap a :=
  induce (outerRelation a) ((quotient (overlapRelation a)).comp (pushSeries neg))
    ((quotient_continuous _).comp (push_cont _)) (by
      have hh : pushSeries neg (outerRelation a) = overlapRelation a * monomial (-1) := by
        unfold outerRelation overlapRelation
        rw [map_sub, map_one, map_mul, pushSeries_coefficients, pushSeries_monomial, sub_mul, pos_neg_mul]
        rfl
      change quotient (overlapRelation a) (pushSeries neg (outerRelation a)) = 0
      rw [hh, map_mul, quotient_relation, zero_mul])

@[simp] theorem innerOverlap_coeff (a x : A) : innerOverlap a (toInner a x) = toOverlap a x := by
  change quotient _ (pushSeries pos (coefficientMap x)) = _
  rw [pushSeries_coefficients]
  rfl

@[simp] theorem outerOverlap_coeff (a x : A) : outerOverlap a (toOuter a x) = toOverlap a x := by
  change quotient _ (pushSeries neg (coefficientMap x)) = _
  rw [pushSeries_coefficients]
  rfl

end PrimeHull.Wiener
end

noncomputable section
open Set WeakDual
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener

variable {A B : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def restrict (F : A →ₐ[ℂ] B) (φ : characterSpace ℂ B) : characterSpace ℂ A :=
  CharacterSpace.equivAlgHom.symm ((CharacterSpace.equivAlgHom φ).comp F)

@[simp] lemma restrict_apply (F : A →ₐ[ℂ] B) (φ : characterSpace ℂ B) (a : A) :
    restrict F φ a = φ (F a) := rfl

omit [CompleteSpace A] in
private lemma monomial_pow (n : ℕ) :
    (monomial (A := A) (1:ℕ))^n = monomial n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← monomial_add]

omit [CompleteSpace A] in
private lemma generator_bound (F : Series A ℕ →ₐ[ℂ] ℂ) : ‖F (monomial 1)‖ ≤ 1 := by
  by_contra! hn
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (‖(1:A)‖ * ‖(1:Series A ℕ)‖) hn
  have hf := AlgHom.norm_apply_le_self_mul_norm_one F (monomial (A := A) n)
  rw [norm_monomial] at hf
  rw [← monomial_pow, map_pow, norm_pow] at hf
  exact (not_lt_of_ge hf) h

theorem inner_bound (a : A) (φ : characterSpace ℂ (Inner a)) : ‖restrict (toInner a) φ a‖ ≤ 1 := by
  let F := (CharacterSpace.equivAlgHom φ).comp (quotient (innerRelation a))
  have hf : F (monomial 1) = F (coefficientMap a) := sub_eq_zero.mp (by
    rw [← map_sub]
    change φ (quotient (innerRelation a) (innerRelation a)) = 0
    rw [quotient_relation, map_zero])
  change ‖F (coefficientMap a)‖ ≤ 1
  rw [← hf]
  exact generator_bound F

theorem outer_bound (a : A) (φ : characterSpace ℂ (Outer a)) : 1 ≤ ‖restrict (toOuter a) φ a‖ := by
  let F := (CharacterSpace.equivAlgHom φ).comp (quotient (outerRelation a))
  have hzero : F (outerRelation a) = 0 := by
    change φ (quotient (outerRelation a) (outerRelation a)) = 0
    rw [quotient_relation, map_zero]
  have hf : F (coefficientMap a) * F (monomial 1) = 1 := by
    simp only [outerRelation, map_sub, map_mul, map_one, sub_eq_zero] at hzero
    exact hzero.symm
  change 1 ≤ ‖F (coefficientMap a)‖
  have h := congrArg norm hf
  rw [norm_one, norm_mul] at h
  simpa only [h, mul_one] using mul_le_mul_of_nonneg_left (generator_bound F)
    (norm_nonneg (F (coefficientMap a)))

private def diskEval (φ : characterSpace ℂ A) (z : ℂ) (hz : ‖z‖ ≤ 1) : Series A ℕ →ₐ[ℂ] ℂ :=
  extend (substitute (CharacterSpace.equivAlgHom φ) (powersHom ℂ z))
    (substitute_continuous _ _ (norm_nonneg (1:A))
      (fun a => by simpa [mul_comm] using AlgHom.norm_apply_le_self_mul_norm_one φ a)
      (fun i => (by simpa [powersHom] using (pow_le_one₀ (norm_nonneg z) hz : ‖z‖^(Multiplicative.toAdd i) ≤ 1))))

private theorem diskEval_cont (φ : characterSpace ℂ A) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Continuous (diskEval φ z hz) := extend_continuous _ _

@[simp] private theorem diskEval_monomial (φ : characterSpace ℂ A) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    diskEval φ z hz (monomial 1) = z := by
  simp [diskEval, monomial, powersHom]

@[simp] private theorem diskEval_coeff (φ : characterSpace ℂ A) (z : ℂ) (hz : ‖z‖ ≤ 1) (x : A) :
    diskEval φ z hz (coefficientMap x) = φ x := by
  change diskEval φ z hz (polynomialInclusion (AddMonoidAlgebra.single (0:ℕ) x)) = _
  simp [diskEval, powersHom, CharacterSpace.equivAlgHom_coe]

theorem lift_inner (a : A) (φ : characterSpace ℂ A) (ha : ‖φ a‖ ≤ 1) :
    ∃ ψ : characterSpace ℂ (Inner a), restrict (toInner a) ψ = φ := by
  let F := diskEval φ (φ a) ha
  have hF : F (innerRelation a) = 0 := by simp [F, innerRelation]
  let ψ := CharacterSpace.equivAlgHom.symm (induce _ F (diskEval_cont _ _ _) hF)
  refine ⟨ψ, ?_⟩
  apply CharacterSpace.equivAlgHom.injective
  ext x
  change F (coefficientMap x) = φ x
  exact diskEval_coeff _ _ _ _

theorem lift_outer (a : A) (φ : characterSpace ℂ A) (ha : 1 ≤ ‖φ a‖) :
    ∃ ψ : characterSpace ℂ (Outer a), restrict (toOuter a) ψ = φ := by
  have hne : φ a ≠ 0 := fun h => by rw [h,norm_zero] at ha; norm_num at ha
  have hInv : ‖(φ a)⁻¹‖ ≤ 1 := by simpa using (inv_le_one_of_one_le₀ ha)
  let F := diskEval φ (φ a)⁻¹ hInv
  have hF : F (outerRelation a) = 0 := by simp [F, outerRelation, hne]
  let ψ := CharacterSpace.equivAlgHom.symm (induce _ F (diskEval_cont _ _ _) hF)
  refine ⟨ψ, ?_⟩
  apply CharacterSpace.equivAlgHom.injective
  ext x
  change F (coefficientMap x) = φ x
  exact diskEval_coeff _ _ _ _

end PrimeHull.Wiener
end

noncomputable section
open Finset
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]

abbrev Poly (A : Type*) [Semiring A] := AddMonoidAlgebra A ℕ
abbrev Laurent (A : Type*) [Semiring A] := AddMonoidAlgebra A ℤ
abbrev basis {G : Type*} (i : G) (a : A) := AddMonoidAlgebra.single i a

@[simp] theorem push_basis (k : ℕ →+ ℤ) (n : ℕ) (a : A) :
    pushPolynomial k (basis n a) = basis (k n) a := by simp [pushPolynomial, basis]

private def upperTerm (j : ℤ) (a : A) : Poly A :=
  match j with
  | .ofNat n => basis n a
  | .negSucc _ => 0

private def lowerTerm (j : ℤ) (a : A) : Poly A :=
  match j with
  | .ofNat _ => 0
  | .negSucc n => basis n a

def upper (w : Laurent A) : Poly A := ∑ i ∈ w.coeff.support, upperTerm i (w.coeff i)
def lower (w : Laurent A) : Poly A := ∑ i ∈ w.coeff.support, lowerTerm i (w.coeff i)

theorem decompose (w : Laurent A) :
    pushPolynomial pos (upper w) + basis (-1:ℤ) 1 * pushPolynomial neg (lower w) = w := by
  classical
  unfold upper lower
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ w.coeff.support, basis i (w.coeff i) := by
      apply Finset.sum_congr rfl
      intro i _
      cases i with
      | ofNat n => simp [upperTerm, lowerTerm, pushPolynomial, basis, pos]
      | negSucc n =>
        simp only [upperTerm, lowerTerm, map_zero, zero_add, push_basis, basis,
          AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1
        change (-1 : ℤ) + -(n:ℤ) = Int.negSucc n
        omega
    _ = w := AddMonoidAlgebra.sum_coeff_single w

omit [NormedAlgebra ℂ A] in
theorem mass_upper (w : Laurent A) : mass (upper w) ≤ mass w := by
  apply (mass_sum _ _).trans
  apply Finset.sum_le_sum
  intro i _
  cases i <;> simp [upperTerm, basis]

omit [NormedAlgebra ℂ A] in
theorem mass_lower (w : Laurent A) : mass (lower w) ≤ mass w := by
  apply (mass_sum _ _).trans
  apply Finset.sum_le_sum
  intro i _
  cases i <;> simp [lowerTerm, basis]

private theorem pos_inj : Function.Injective pos := by
  intro m n h
  exact_mod_cast (show (m:ℤ) = n from h)

private theorem neg_inj : Function.Injective neg := by
  intro m n h
  have hh : -(m:ℤ) = -(n:ℤ) := h
  omega

private theorem pushed_at (f : ℕ →+ ℤ) (hf : Function.Injective f) (p : Poly A) (n : ℕ) :
    (pushPolynomial f p).coeff (f n) = p.coeff n := Finsupp.mapDomain_apply hf _ _

private theorem pushed_zero (f : ℕ →+ ℤ) (p : Poly A) {z : ℤ} (hz : z ∉ Set.range f) :
    (pushPolynomial f p).coeff z = 0 := Finsupp.mapDomain_of_notMem_range _ _ hz

theorem common_constant (p q : Poly A) (he : pushPolynomial pos p = pushPolynomial neg q) :
    ∃ a : A, p = basis 0 a ∧ q = basis 0 a := by
  have heq (z : ℤ) := congrArg (fun w : Laurent A => w.coeff z) he
  have h0 : p.coeff 0 = q.coeff 0 := by
    calc
      _ = (pushPolynomial pos p).coeff (pos 0) := (pushed_at _ pos_inj _ _).symm
      _ = (pushPolynomial neg q).coeff (neg 0) := heq 0
      _ = _ := pushed_at _ neg_inj _ _
  refine ⟨p.coeff 0, ?_, ?_⟩
  · apply AddMonoidAlgebra.coeff_injective
    ext n
    cases n with
    | zero => simp [basis]
    | succ n =>
      have hz : pos (n+1) ∉ Set.range neg := by
        rintro ⟨m, hm⟩
        change -(m:ℤ) = (n:ℤ)+1 at hm
        omega
      simpa [basis] using ((pushed_at _ pos_inj p (n+1)).symm.trans
        ((heq _).trans (pushed_zero neg q hz)))
  · apply AddMonoidAlgebra.coeff_injective
    ext n
    cases n with
    | zero => simpa [basis] using h0.symm
    | succ n =>
      have hz : neg (n+1) ∉ Set.range pos := by
        rintro ⟨m, hm⟩
        change (m:ℤ) = -((n:ℤ)+1) at hm
        omega
      simpa [basis] using ((pushed_at _ neg_inj q (n+1)).symm.trans
        ((heq _).symm.trans (pushed_zero pos p hz)))

end PrimeHull.Wiener
end

noncomputable section
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]

abbrev innerPolynomial (a : A) : Poly A →ₐ[ℂ] Inner a :=
  (quotient (innerRelation a)).comp polynomialInclusion
abbrev outerPolynomial (a : A) : Poly A →ₐ[ℂ] Outer a :=
  (quotient (outerRelation a)).comp polynomialInclusion

abbrev Xp : Poly A := basis 1 (1:A)
abbrev Zp : Laurent A := basis (1:ℤ) (1:A)
abbrev Yp : Laurent A := basis (-1:ℤ) (1:A)
abbrev Cn (a : A) : Poly A := basis 0 a
abbrev Cz (a : A) : Laurent A := basis 0 a

omit [NormedAlgebra ℂ A] in
private theorem ZY : Zp * Yp = (1 : Laurent A) := by
  change AddMonoidAlgebra.single (1:ℤ) (1:A) * AddMonoidAlgebra.single (-1:ℤ) 1 = AddMonoidAlgebra.single (0:ℤ) 1
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]

@[simp] theorem inner_x (a : A) : innerPolynomial a (Xp - Cn a) = 0 := by
  change quotient _ (polynomialInclusion (Xp - Cn a)) = 0
  rw [map_sub]
  exact quotient_relation (innerRelation a)

@[simp] theorem outer_y (a : A) : outerPolynomial a (1-Cn a*Xp) = 0 := by
  change quotient _ (polynomialInclusion (1-Cn a*Xp)) = 0
  rw [map_sub, map_mul, map_one]
  exact quotient_relation (outerRelation a)

theorem inner_norm_le (a : A) (p : Poly A) : ‖innerPolynomial a p‖ ≤ mass p := by
  exact (Ideal.Quotient.norm_mk_le (relationIdeal (innerRelation a)) (polynomialInclusion p)).trans_eq
    (UniformSpace.Completion.norm_coe p)

theorem outer_norm_le (a : A) (p : Poly A) : ‖outerPolynomial a p‖ ≤ mass p := by
  exact (Ideal.Quotient.norm_mk_le (relationIdeal (outerRelation a)) (polynomialInclusion p)).trans_eq
    (UniformSpace.Completion.norm_coe p)

/-- Split a Laurent polynomial identity into one polynomial on either side of zero.
Both sides have the same constant term. -/
theorem finite_glue (a : A) (p q : Poly A) (v : Laurent A) :
    let U := pushPolynomial pos p - pushPolynomial neg q - (Zp - Cz a)*v
    ∃ c : A, ‖innerPolynomial a p - toInner a c‖ ≤ mass U ∧
      ‖outerPolynomial a q - toOuter a c‖ ≤ ‖(1:A)‖ * mass U := by
  let U := pushPolynomial pos p - pushPolynomial neg q - (Zp - Cz a)*v
  let x := p - (Xp-Cn a)*upper v - upper U
  let y := q + (1-Cn a*Xp)*lower v + Xp*lower U
  have hfac : 1-Cz a*Yp = (Zp-Cz a)*Yp := by rw [sub_mul, ZY]
  have hmatch : pushPolynomial pos x = pushPolynomial neg y := by
    dsimp only [x,y]
    simp only [map_sub, map_mul, map_add, map_one, Xp, Cn, push_basis]
    change pushPolynomial pos p - (Zp-Cz a)*pushPolynomial pos (upper v) -
      pushPolynomial pos (upper U) = pushPolynomial neg q +
      (1-Cz a*Yp)*pushPolynomial neg (lower v) + Yp*pushPolynomial neg (lower U)
    rw [hfac]
    have hid : pushPolynomial pos p - pushPolynomial neg q = (Zp-Cz a)*v+U := by dsimp [U]; ring
    linear_combination hid - (Zp-Cz a)*decompose v - decompose U
  obtain ⟨c, hxc, hyc⟩ := common_constant x y hmatch
  refine ⟨c, ?_, ?_⟩
  · have hh := congrArg (innerPolynomial a) hxc
    change innerPolynomial a (p-(Xp-Cn a)*upper v-upper U) = toInner a c at hh
    rw [map_sub, map_sub, map_mul (innerPolynomial a) (Xp-Cn a), inner_x, zero_mul, sub_zero] at hh
    have he : innerPolynomial a p-toInner a c = innerPolynomial a (upper U) := by
      linear_combination hh
    rw [he]
    exact (inner_norm_le _ _).trans (mass_upper _)
  · have hh := congrArg (outerPolynomial a) hyc
    change outerPolynomial a (q+(1-Cn a*Xp)*lower v+Xp*lower U) = toOuter a c at hh
    rw [map_add, map_add, map_mul (outerPolynomial a) (1-Cn a*Xp), outer_y, zero_mul, add_zero] at hh
    have he : outerPolynomial a q-toOuter a c = -(outerPolynomial a (Xp*lower U)) := by
      linear_combination hh
    rw [he, norm_neg]
    apply (outer_norm_le _ _).trans
    apply (mass_mul _ _).trans
    rw [show mass (Xp : Poly A) = ‖(1:A)‖ from mass_single _ _]
    exact mul_le_mul_of_nonneg_left (mass_lower _) (norm_nonneg _)

end PrimeHull.Wiener
end

noncomputable section
open Set Topology UniformSpace
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener
variable {A G H T : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
  [AddCommMonoid G] [AddCommMonoid H]

theorem polynomial_near (v : Series A G) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : AddMonoidAlgebra A G, ‖v - polynomialInclusion p‖ < ε := by
  obtain ⟨p, hp⟩ := Completion.denseRange_coe.exists_dist_lt v hε
  refine ⟨p, ?_⟩
  change ‖v - (p : Completion (AddMonoidAlgebra A G))‖ < ε
  simpa only [dist_eq_norm] using hp

theorem polynomial_image_near [PseudoMetricSpace T] (f : Series A G → T)
    (hf : Continuous f) (v : Series A G) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : AddMonoidAlgebra A G, dist (f v) (f (polynomialInclusion p)) < ε := by
  have hx : f v ∈ closure (range (fun p : AddMonoidAlgebra A G => f (polynomialInclusion p))) :=
    map_mem_closure hf (Completion.denseRange_coe v) (by rintro _ ⟨p,rfl⟩; exact ⟨p,rfl⟩)
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨p, hp⟩

theorem norm_pushSeries_le (k : G →+ H) (v : Series A G) : ‖pushSeries k v‖ ≤ ‖v‖ := by
  refine Completion.induction_on (p := fun w : Series A G => ‖pushSeries k w‖ ≤ ‖w‖) v ?_ ?_
  · exact isClosed_le (continuous_norm.comp (extend_continuous _ _)) continuous_norm
  · intro p
    change ‖pushSeries k (polynomialInclusion p)‖ ≤ ‖(p : Completion (AddMonoidAlgebra A G))‖
    rw [pushSeries_inclusion, Completion.norm_coe]
    change ‖(pushPolynomial k p : Completion (AddMonoidAlgebra A H))‖ ≤ _
    rw [Completion.norm_coe]
    exact mass_pushPolynomial k p

private lemma norm_three {D : Type*} [NormedAddCommGroup D] (x y z : D) :
    ‖x+y+z‖ ≤ (‖x‖+‖y‖)+‖z‖ :=
  (norm_add_le (x+y) z).trans (add_le_add (norm_add_le x y) (le_refl ‖z‖))

/-- Small quotient norm gives a finite polynomial multiple with small remainder. -/
theorem approximate_multiple (g d : AddMonoidAlgebra A G) {ε : ℝ} (hε : 0 < ε)
    (hq : ‖quotient (polynomialInclusion g) (polynomialInclusion d)‖ < ε) :
    ∃ v : AddMonoidAlgebra A G, mass (d-g*v) < 4*ε := by
  let Gs := polynomialInclusion g
  let l := polynomialInclusion d
  change ‖quotient Gs l‖ < ε at hq
  obtain ⟨b, hb, hbsmall⟩ := Ideal.Quotient.norm_mk_lt (quotient Gs l) hε
  have hj : l-b ∈ relationIdeal Gs := Ideal.Quotient.eq.mp hb.symm
  obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.mp
    (show l-b ∈ closure (Ideal.span {Gs} : Set (Series A G)) from hj) ε hε
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hy
  obtain ⟨v, hv⟩ := polynomial_image_near (fun x => Gs*x) (continuous_const_mul Gs) w hε
  rw [dist_eq_norm] at hv hyd
  refine ⟨v, ?_⟩
  have bound : ‖l-Gs*polynomialInclusion v‖ < 4*ε := by
    calc
      _ = ‖(b + ((l-b)-Gs*w)) + (Gs*w-Gs*polynomialInclusion v)‖ := congrArg norm (by ring)
      _ ≤ (‖b‖ + ‖(l-b)-Gs*w‖) + ‖Gs*w-Gs*polynomialInclusion v‖ :=
        norm_three b ((l-b)-Gs*w) (Gs*w-Gs*polynomialInclusion v)
      _ < _ := by linarith
  have he : polynomialInclusion (d-g*v) = l-Gs*polynomialInclusion v := by
    simp only [l, Gs, map_sub, map_mul]
  rw [← he] at bound
  change ‖((d-g*v : AddMonoidAlgebra A G) : Completion (AddMonoidAlgebra A G))‖ < 4*ε at bound
  rw [Completion.norm_coe] at bound
  exact bound

end PrimeHull.Wiener
end

/-! Square roots and spectral projections from the binomial series. -/
noncomputable section
open Set Filter Topology WeakDual Finset
namespace PrimeHull
namespace Spectral

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem unit_of_char_ne_zero (a : A) (h : ∀ φ : characterSpace ℂ A, φ a ≠ 0) : IsUnit a := by
  by_contra hn
  obtain ⟨φ, hφ⟩ := CharacterSpace.exists_apply_eq_zero hn
  exact h φ hφ

theorem idem_zero (a : A) (ha : IsIdempotentElem a)
    (h : ∀ φ : characterSpace ℂ A, φ a = 0) : a = 0 := by
  have hu : IsUnit (1-a) := unit_of_char_ne_zero _ (by
    intro φ
    simp [h φ])
  apply hu.mul_left_cancel
  simp [ha.one_sub_mul_self]

theorem idem_ext {a b : A} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : ∀ φ : characterSpace ℂ A, φ a = φ b) : a = b := by
  have h₁ : a*(1-b) = 0 := idem_zero _ (ha.mul hb.one_sub) (by
    intro φ
    rw [map_mul, map_sub, map_one, h]
    exact (hb.map φ).mul_one_sub_self)
  have h₂ : b*(1-a) = 0 := idem_zero _ (hb.mul ha.one_sub) (by
    intro φ
    rw [map_mul, map_sub, map_one, ← h]
    exact (ha.map φ).mul_one_sub_self)
  linear_combination h₁ - h₂

def coeff (n : ℕ) : ℂ := Ring.choose (1/2:ℂ) n

lemma coeff_bound (n : ℕ) : ‖coeff n‖ ≤ 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    have h := Ring.choose_smul_choose (1/2:ℂ) (Nat.le_succ n)
    simp only [Nat.choose_succ_self_right, show n.succ - n = 1 by omega, Ring.choose_one_right,
      nsmul_eq_mul, Nat.cast_succ] at h
    change ((n:ℂ)+1) * coeff (n+1) = coeff n * ((1/2:ℂ)-n) at h
    have hnn : ‖(n:ℂ) + 1‖ = (n:ℝ)+1 := by
      norm_cast
    have hab : ‖(1/2:ℂ) - n‖ ≤ (n:ℝ)+1 := by
      calc
        _ ≤ ‖(1/2:ℂ)‖ + ‖(n:ℂ)‖ := norm_sub_le _ _
        _ ≤ _ := by norm_num; linarith
    have hn := congrArg norm h
    simp only [norm_mul, hnn] at hn
    have hab' := mul_le_mul ih hab (norm_nonneg _) (by norm_num)
    nlinarith [show 0 ≤ (n:ℝ) by positivity]

def rootSeries (r : A) : A := ∑' n, coeff n • r ^ n

theorem rootSeries_sq (r : A) (hs : Summable (fun n : ℕ => ‖r ^ n‖)) :
    rootSeries r * rootSeries r = 1 + r := by
  have habs : Summable (fun n : ℕ => ‖coeff n • r ^ n‖) := by
    apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [norm_smul]
    simpa using mul_le_mul_of_nonneg_right (coeff_bound n) (norm_nonneg (r^n))
  rw [rootSeries, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm habs habs]
  have hterm (n : ℕ) :
      ∑ kl ∈ antidiagonal n, (coeff kl.1 • r^kl.1) * (coeff kl.2 • r^kl.2) =
        (Nat.choose 1 n : ℂ) • r^n := by
    have hv := Ring.add_choose_eq n (Commute.all (1/2:ℂ) (1/2:ℂ))
    norm_num only [show (1/2:ℂ)+1/2 = (1:ℕ) by norm_num, Ring.choose_natCast] at hv
    rw [← Ring.choose_natCast (R := ℂ) 1 n]
    simp only [Nat.cast_one]
    rw [hv, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro kl hkl
    have hh : kl.1 + kl.2 = n := by simpa using hkl
    rw [← hh, pow_add]
    simp only [coeff, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (Ring.choose _ kl.2)]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := {0,1})]
  · simp
  · intro n hn
    have h : 1 < n := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      omega
    simp [Nat.choose_eq_zero_of_lt h]

theorem summable_powers (r : A) (hr : ∀ φ : characterSpace ℂ A, ‖φ r‖ ≤ 1/4) :
    Summable (fun n : ℕ => ‖r ^ n‖) := by
  have hrad : spectralRadius ℂ r ≤ ENNReal.ofReal (1/4) := by
    apply iSup_le
    intro z
    apply iSup_le
    intro hz
    obtain ⟨φ, rfl⟩ := CharacterSpace.mem_spectrum_iff_exists.mp hz
    simpa only [ofReal_norm, enorm_eq_nnnorm] using ENNReal.ofReal_le_ofReal (hr φ)
  have hhalf : spectralRadius ℂ r < ENNReal.ofReal (1/2) :=
    lt_of_le_of_lt hrad (by norm_num)
  have hev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius r).eventually
    (gt_mem_nhds hhalf)
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ => (1/2 : ℝ)^n) (summable_geometric_of_norm_lt_one (by norm_num))
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have hn1 : ‖r^n‖ ^ (1/(n:ℝ)) ≤ 1/2 :=
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hn).le
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hn1 n
  rw [← Real.rpow_mul_natCast (norm_nonneg _), one_div, inv_mul_cancel₀ hnR, Real.rpow_one] at hpow
  simpa using hpow

theorem rootSeries_near_one (r : A) (hr : ∀ φ : characterSpace ℂ A, ‖φ r‖ ≤ 1/4)
    (φ : characterSpace ℂ A) : ‖φ (rootSeries r) - 1‖ ≤ 1/3 := by
  have hs := summable_powers r hr
  have habs : Summable (fun n : ℕ => ‖coeff n • r ^ n‖) := by
    apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [norm_smul]
    simpa using mul_le_mul_of_nonneg_right (coeff_bound n) (norm_nonneg (r^n))
  have hz (n : ℕ) : ‖coeff n * (φ r)^n‖ ≤ (1/4:ℝ)^n := by
    rw [norm_mul, norm_pow]
    simpa using mul_le_mul (coeff_bound n) (pow_le_pow_left₀ (norm_nonneg _) (hr φ) n)
      (pow_nonneg (norm_nonneg _) n) zero_le_one
  have hgeom : Summable (fun n : ℕ => (1/4:ℝ)^n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hzsum := hgeom.of_nonneg_of_le (fun n => norm_nonneg (coeff n*(φ r)^n)) hz
  have heval : φ (rootSeries r) = ∑' n, coeff n * (φ r)^n := by
    change (CharacterSpace.toCLM φ) (∑' n, coeff n • r ^ n) = _
    rw [(CharacterSpace.toCLM φ).map_tsum habs.of_norm]
    apply tsum_congr
    intro n
    rw [map_smul]
    change coeff n * φ (r^n) = _
    rw [map_pow]
  rw [heval, hzsum.of_norm.tsum_eq_zero_add]
  simp only [coeff, Ring.choose_zero_right, pow_zero, mul_one, add_sub_cancel_left]
  have htail := (summable_nat_add_iff 1).mpr hzsum
  calc
    _ ≤ ∑' n : ℕ, ‖coeff (n+1) * (φ r)^(n+1)‖ := norm_tsum_le_tsum_norm htail
    _ ≤ ∑' n : ℕ, (1/4:ℝ)^(n+1) :=
      htail.tsum_le_tsum (fun n => hz (n+1)) ((summable_nat_add_iff 1).mpr hgeom)
    _ = _ := by
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

end Spectral
end PrimeHull
end

noncomputable section
open WeakDual
namespace PrimeHull.Spectral
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem norm_other_factor {x : ℂ} (h : ‖x‖ ≤ 1/100) : ‖x-1‖ ≤ 101/100 := by
  calc
    _ ≤ ‖x‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by rw [norm_one]; linarith

private theorem norm_first_factor {x : ℂ} (h : ‖x-1‖ ≤ 1/100) : ‖x‖ ≤ 101/100 := by
  have hh := norm_add_le (x-1) (1:ℂ)
  simp only [sub_add_cancel, norm_one] at hh
  linarith

private theorem scalar_error {x : ℂ} (h : ‖x‖ ≤ 1/100 ∨ ‖x-1‖ ≤ 1/100) :
    ‖(2*x-1)^2-1‖ ≤ 1/4 := by
  rw [show (2*x-1)^2-1 = 4*x*(x-1) by ring, norm_mul, norm_mul]
  norm_num only [Complex.norm_ofNat]
  rcases h with h | h
  · nlinarith [mul_le_mul h (norm_other_factor h) (norm_nonneg _) (by norm_num)]
  · nlinarith [mul_le_mul (norm_first_factor h) h (norm_nonneg _) (by norm_num)]

private theorem sign_left {x y : ℂ} (hy : ‖y-1‖ ≤ 1/3) (hx : ‖x‖ ≤ 1/100)
    (hs : (2*x-1)^2 = y^2) : 2*x-1 = -y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · exfalso
    have hh := norm_sub_le (2*x) (y-1)
    have hd : 2*x-(y-1) = 2 := by linear_combination he
    rw [hd, norm_mul] at hh
    norm_num only [Complex.norm_ofNat] at hh
    linarith
  · exact he

private theorem sign_right {x y : ℂ} (hy : ‖y-1‖ ≤ 1/3) (hx : ‖x-1‖ ≤ 1/100)
    (hs : (2*x-1)^2 = y^2) : 2*x-1 = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · exact he
  · exfalso
    have hh := norm_add_le (2*(x-1)) (y-1)
    have hd : 2*(x-1)+(y-1) = -2 := by linear_combination he
    rw [hd, norm_neg, norm_mul] at hh
    norm_num only [Complex.norm_ofNat] at hh
    linarith

/-- Separate the two spectral disks by an actual idempotent. -/
theorem sharpen (c : A) (hc : ∀ φ : characterSpace ℂ A, ‖φ c‖ ≤ 1/100 ∨ ‖φ c-1‖ ≤ 1/100) :
    ∃ e : A, IsIdempotentElem e ∧ ∀ φ : characterSpace ℂ A,
      (‖φ c‖ ≤ 1/100 → φ e = 0) ∧ (‖φ c-1‖ ≤ 1/100 → φ e = 1) := by
  have htwo (φ : characterSpace ℂ A) : φ (2:A) = 2 := by
    rw [show (2:A) = 1+1 by norm_num, map_add, map_one]
    norm_num
  have hscalar (φ : characterSpace ℂ A) (z : ℂ) : φ (algebraMap ℂ A z) = z :=
    (CharacterSpace.equivAlgHom φ).commutes z
  let s : A := 2*c-1
  let r := s^2-1
  have hr (φ : characterSpace ℂ A) : ‖φ r‖ ≤ 1/4 := by
    simpa [r, s, htwo] using scalar_error (hc φ)
  let w := rootSeries r
  have hnear (φ : characterSpace ℂ A) : ‖φ w-1‖ ≤ 1/3 := rootSeries_near_one r hr φ
  have hw : w*w = s^2 := by simpa [w, r] using rootSeries_sq r (summable_powers r hr)
  have hu : IsUnit w := unit_of_char_ne_zero _ (by
    intro φ hz
    have ht := hnear φ
    norm_num [hz] at ht)
  let v : A := ↑hu.unit⁻¹
  have hunit : w*v = 1 := hu.unit.mul_inv
  have hv (φ : characterSpace ℂ A) : φ w * φ v = 1 := by rw [← map_mul, hunit, map_one]
  have hs (φ : characterSpace ℂ A) : (2*φ c-1)^2 = (φ w)^2 := by
    simpa [s, sq, htwo] using (congrArg φ hw).symm
  let u := s*v
  have hu₂ : u*u = 1 := calc
    u*u = (w*w)*(v*v) := by rw [hw]; dsimp [u]; ring
    _ = (w*v)^2 := by ring
    _ = 1 := by rw [hunit, one_pow]
  let e := (1/2:ℂ) • (1+u)
  have he : IsIdempotentElem e := by
    change ((1/2:ℂ) • (1+u))*((1/2:ℂ) • (1+u)) = _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hx : (1+u)*(1+u) = (2:ℂ) • (1+u) := by
      rw [two_smul]
      linear_combination hu₂
    rw [hx, smul_smul]
    norm_num [e]
  refine ⟨e, he, fun φ => ?_⟩
  have form : φ e = (1/2:ℂ)*(1+(2*φ c-1)*φ v) := by simp [e,u,s,Algebra.smul_def,htwo,hscalar]
  constructor
  · intro h
    rw [form, sign_left (hnear φ) h (hs φ), neg_mul, hv]
    norm_num
  · intro h
    rw [form, sign_right (hnear φ) h (hs φ), hv]
    norm_num

end PrimeHull.Spectral
end

noncomputable section
open Set WeakDual Topology
namespace PrimeHull

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def Distinguishes (l : List A) (U : Set (characterSpace ℂ A)) : Prop :=
  ∀ φ ∈ U, ∀ ψ ∉ U, ∃ a ∈ l, ‖φ a‖ < 1 ∧ 1 < ‖ψ a‖

private theorem one_cut (φ ψ : characterSpace ℂ A) (h : φ ≠ ψ) :
    ∃ b : A, ‖φ b‖ < 1 ∧ 1 < ‖ψ b‖ := by
  obtain ⟨a, ha⟩ : ∃ a : A, φ a ≠ ψ a := by
    by_contra! H
    apply h
    apply CharacterSpace.equivAlgHom.injective
    ext a
    exact H a
  let z := 2 / (ψ a - φ a)
  let b := z • (a - algebraMap ℂ A (φ a))
  have hv (χ : characterSpace ℂ A) : χ b = z * (χ a - φ a) := by
    change (CharacterSpace.equivAlgHom χ) (z • (a - algebraMap ℂ A (φ a))) = _
    rw [map_smul, map_sub, AlgHom.commutes]
    rfl
  refine ⟨b, ?_, ?_⟩
  · rw [hv, sub_self, mul_zero, norm_zero]
    norm_num
  · rw [hv]
    have hne : ψ a - φ a ≠ 0 := sub_ne_zero.mpr ha.symm
    have ht : z*(ψ a-φ a) = 2 := div_mul_cancel₀ _ hne
    rw [ht]
    norm_num

theorem finite_cuts (U : Set (characterSpace ℂ A)) (hU : IsClopen U) :
    ∃ l : List A, Distinguishes l U := by
  classical
  let X := characterSpace ℂ A
  let V (a : A) := {p : X × X | ‖p.1 a‖ < 1 ∧ 1 < ‖p.2 a‖}
  have heval (a : A) : Continuous (fun φ : X => φ a) :=
    (WeakDual.eval_continuous a).comp continuous_subtype_val
  have ho (a : A) : IsOpen (V a) :=
    (isOpen_lt ((heval a).comp continuous_fst).norm continuous_const).inter
      (isOpen_lt continuous_const ((heval a).comp continuous_snd).norm)
  have hcov : U ×ˢ Uᶜ ⊆ ⋃ a, V a := by
    rintro ⟨φ, ψ⟩ ⟨hφ, hψ⟩
    obtain ⟨a, ha⟩ := one_cut φ ψ (fun h => hψ (h ▸ hφ))
    exact mem_iUnion.mpr ⟨a, ha⟩
  have hcomp : IsCompact (U ×ˢ Uᶜ) := hU.isClosed.isCompact.prod hU.compl.isClosed.isCompact
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover V ho hcov
  refine ⟨s.toList, fun φ hφ ψ hψ => ?_⟩
  obtain ⟨a, ha, h⟩ := mem_iUnion₂.mp (hs (show (φ,ψ) ∈ U ×ˢ Uᶜ from ⟨hφ,hψ⟩))
  exact ⟨a, Finset.mem_toList.mpr ha, h⟩

end PrimeHull
end

noncomputable section
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener

variable {A E : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
  [NormedCommRing E] [NormedAlgebra ℂ E]

private theorem quotient_dist_bound (r x y : E) :
    ‖quotient r x - quotient r y‖ ≤ ‖x-y‖ := by
  rw [← map_sub]
  exact Ideal.Quotient.norm_mk_le (relationIdeal r) _

private abbrev overlapPush (a : A) (k : ℕ →+ ℤ) : Series A ℕ →ₐ[ℂ] Overlap a :=
  (quotient (overlapRelation a)).comp (pushSeries k)

private theorem overlap_dist_bound (a : A) (k : ℕ →+ ℤ) (x y : Series A ℕ) :
    ‖overlapPush a k x - overlapPush a k y‖ ≤ ‖x-y‖ := by
  apply (quotient_dist_bound _ _ _).trans
  rw [← map_sub]
  exact norm_pushSeries_le k _

private lemma triangle_sub {D : Type*} [NormedAddCommGroup D] (x y z : D) :
    ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

/-- Compatible elements on the two closed cuts are in the closure of the diagonal image. -/
theorem approximate_pair (a : A) (e : Inner a) (f : Outer a)
    (hmatch : innerOverlap a e = outerOverlap a f) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : A, ‖toInner a c - e‖ < ε ∧ ‖toOuter a c - f‖ < ε := by
  let δ := ε / (32 * (‖(1:A)‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hscale : δ * (32 * (‖(1:A)‖ + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨vp, hvp⟩ := Ideal.Quotient.mk_surjective e
  obtain ⟨vq, hvq⟩ := Ideal.Quotient.mk_surjective f
  change quotient (innerRelation a) vp = e at hvp
  change quotient (outerRelation a) vq = f at hvq
  obtain ⟨p, hp⟩ := polynomial_near vp hδ
  obtain ⟨q, hq⟩ := polynomial_near vq hδ
  have hp' : ‖polynomialInclusion p-vp‖ < δ := by rwa [norm_sub_rev]
  have hq' : ‖polynomialInclusion q-vq‖ < δ := by rwa [norm_sub_rev]
  have hc : overlapPush a pos vp = overlapPush a neg vq := by
    change innerOverlap a (quotient _ vp) = outerOverlap a (quotient _ vq)
    rw [hvp, hvq, hmatch]
  let d := pushPolynomial pos p - pushPolynomial neg q
  let g := (Zp - Cz a : Laurent A)
  have hg : polynomialInclusion g = overlapRelation a := by
    rw [show g = Zp-Cz a by rfl, map_sub]
    rfl
  have hdiff : quotient (overlapRelation a) (polynomialInclusion d) =
      overlapPush a pos (polynomialInclusion p) - overlapPush a neg (polynomialInclusion q) := by
    simp only [d, map_sub, overlapPush, AlgHom.comp_apply, pushSeries_inclusion]
  have hd : ‖quotient (polynomialInclusion g) (polynomialInclusion d)‖ < 3*δ := by
    rw [hg, hdiff]
    apply lt_of_le_of_lt (triangle_sub _ (overlapPush a pos vp) _)
    have h₁ := (overlap_dist_bound a pos (polynomialInclusion p) vp).trans_lt hp'
    have h₂ := (overlap_dist_bound a neg vq (polynomialInclusion q)).trans_lt hq
    rw [hc]
    rw [hc] at h₁
    linarith
  obtain ⟨v, hv⟩ := approximate_multiple g d (by positivity : 0 < 3*δ) hd
  obtain ⟨c, hin, hout⟩ := finite_glue a p q v
  change ‖innerPolynomial a p - toInner a c‖ ≤ mass (d-g*v) at hin
  change ‖outerPolynomial a q - toOuter a c‖ ≤ ‖(1:A)‖ * mass (d-g*v) at hout
  have he : ‖innerPolynomial a p - e‖ < δ := by
    rw [← hvp]
    exact (quotient_dist_bound _ _ _).trans_lt hp'
  have hf : ‖outerPolynomial a q - f‖ < δ := by
    rw [← hvq]
    exact (quotient_dist_bound _ _ _).trans_lt hq'
  refine ⟨c, ?_, ?_⟩
  · apply lt_of_le_of_lt (triangle_sub _ (innerPolynomial a p) _)
    rw [norm_sub_rev (toInner a c)]
    nlinarith [mul_nonneg (norm_nonneg (1:A)) hδ.le]
  · apply lt_of_le_of_lt (triangle_sub _ (outerPolynomial a q) _)
    rw [norm_sub_rev (toOuter a c)]
    nlinarith [mul_nonneg (norm_nonneg (1:A)) hδ.le,
      mul_le_mul_of_nonneg_left hv.le (norm_nonneg (1:A))]

end PrimeHull.Wiener
end

noncomputable section
open Set WeakDual
namespace PrimeHull
open Wiener
open scoped PrimeHull.Wiener

universe u
variable {A B : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private def Realizes (U : Set (characterSpace ℂ A)) (e : A) : Prop :=
  IsIdempotentElem e ∧ (∀ φ ∈ U, φ e = 1) ∧ (∀ φ ∉ U, φ e = 0)

private theorem inner_restrict (a : A) (ρ : characterSpace ℂ (Overlap a)) :
    restrict (toInner a) (restrict (innerOverlap a) ρ) = restrict (toOverlap a) ρ := by
  apply CharacterSpace.equivAlgHom.injective
  ext x
  change ρ (innerOverlap a (toInner a x)) = ρ (toOverlap a x)
  rw [innerOverlap_coeff]

private theorem outer_restrict (a : A) (ρ : characterSpace ℂ (Overlap a)) :
    restrict (toOuter a) (restrict (outerOverlap a) ρ) = restrict (toOverlap a) ρ := by
  apply CharacterSpace.equivAlgHom.injective
  ext x
  change ρ (outerOverlap a (toOuter a x)) = ρ (toOverlap a x)
  rw [outerOverlap_coeff]

private theorem eval_close (ψ : characterSpace ℂ B) (x e : B) (b : ℂ) (he : ψ e = b)
    {ε : ℝ} (hxe : ‖x-e‖ < ε) (hε : ε * ‖(1:B)‖ ≤ 1/100) : ‖ψ x-b‖ ≤ 1/100 := by
  rw [← he, ← map_sub]
  exact (AlgHom.norm_apply_le_self_mul_norm_one ψ _).trans
    ((mul_le_mul_of_nonneg_right hxe.le (norm_nonneg _)).trans hε)

set_option maxHeartbeats 1600000 in
private theorem glue_realizations (a : A) (U : Set (characterSpace ℂ A))
    (e : Inner a) (f : Outer a)
    (he : Realizes (restrict (toInner a) ⁻¹' U) e)
    (hf : Realizes (restrict (toOuter a) ⁻¹' U) f) : ∃ c : A, Realizes U c := by
  classical
  have hmatch : innerOverlap a e = outerOverlap a f := by
    apply Spectral.idem_ext (he.1.map _) (hf.1.map _)
    intro ρ
    by_cases h : restrict (toOverlap a) ρ ∈ U
    · have h₁ := he.2.1 (restrict (innerOverlap a) ρ) (by
        change restrict (toInner a) (restrict (innerOverlap a) ρ) ∈ U; rwa [inner_restrict])
      have h₂ := hf.2.1 (restrict (outerOverlap a) ρ) (by
        change restrict (toOuter a) (restrict (outerOverlap a) ρ) ∈ U; rwa [outer_restrict])
      exact h₁.trans h₂.symm
    · have h₁ := he.2.2 (restrict (innerOverlap a) ρ) (by
        change restrict (toInner a) (restrict (innerOverlap a) ρ) ∉ U; rwa [inner_restrict])
      have h₂ := hf.2.2 (restrict (outerOverlap a) ρ) (by
        change restrict (toOuter a) (restrict (outerOverlap a) ρ) ∉ U; rwa [outer_restrict])
      exact h₁.trans h₂.symm
  let ε : ℝ := (1/100) / (‖(1:Inner a)‖ + ‖(1:Outer a)‖ + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hscale : ε * (‖(1:Inner a)‖ + ‖(1:Outer a)‖ + 1) = 1/100 := div_mul_cancel₀ _ (by positivity)
  have hi : ε * ‖(1:Inner a)‖ ≤ 1/100 := by
    rw [← hscale]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (1:Outer a)]) hε.le
  have ho : ε * ‖(1:Outer a)‖ ≤ 1/100 := by
    rw [← hscale]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (1:Inner a)]) hε.le
  obtain ⟨c, hci, hco⟩ := approximate_pair a e f hmatch hε
  have hclose (φ : characterSpace ℂ A) : ‖φ c - (if φ ∈ U then 1 else 0)‖ ≤ 1/100 := by
    rcases le_total ‖φ a‖ 1 with ha | ha
    · obtain ⟨ψ, hψ⟩ := lift_inner a φ ha
      rw [← hψ]
      refine eval_close ψ (toInner a c) e _ ?_ hci hi
      split_ifs with h
      · exact he.2.1 ψ h
      · exact he.2.2 ψ h
    · obtain ⟨ψ, hψ⟩ := lift_outer a φ ha
      rw [← hψ]
      refine eval_close ψ (toOuter a c) f _ ?_ hco ho
      split_ifs with h
      · exact hf.2.1 ψ h
      · exact hf.2.2 ψ h
  obtain ⟨g, hg, hval⟩ := Spectral.sharpen c (fun φ => by
    by_cases h : φ ∈ U
    · exact Or.inr (by simpa only [if_pos h] using hclose φ)
    · exact Or.inl (by simpa only [if_neg h, sub_zero] using hclose φ))
  exact ⟨g, hg, fun φ h => (hval φ).2 (by simpa only [if_pos h] using hclose φ),
    fun φ h => (hval φ).1 (by simpa only [if_neg h, sub_zero] using hclose φ)⟩

private theorem inner_distinguishes (a : A) (l : List A) (U : Set (characterSpace ℂ A))
    (h : Distinguishes (a :: l) U) :
    Distinguishes (l.map (toInner a)) (restrict (toInner a) ⁻¹' U) := by
  intro φ hφ ψ hψ
  obtain ⟨b, hb, h₁, h₂⟩ := h _ hφ _ hψ
  rcases List.mem_cons.mp hb with rfl | hb
  · exact False.elim ((not_lt_of_ge (inner_bound b ψ)) h₂)
  · exact ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, h₁, h₂⟩

private theorem outer_distinguishes (a : A) (l : List A) (U : Set (characterSpace ℂ A))
    (h : Distinguishes (a :: l) U) :
    Distinguishes (l.map (toOuter a)) (restrict (toOuter a) ⁻¹' U) := by
  intro φ hφ ψ hψ
  obtain ⟨b, hb, h₁, h₂⟩ := h _ hφ _ hψ
  rcases List.mem_cons.mp hb with rfl | hb
  · exact False.elim ((not_lt_of_ge (outer_bound b φ)) h₁)
  · exact ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, h₁, h₂⟩

/-- Each cut removes one separating test. The terminal pieces are monochromatic. -/
private theorem interpolate_n (n : ℕ) : ∀ (B : Type u) [NormedCommRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (l : List B), l.length ≤ n →
    ∀ U : Set (characterSpace ℂ B), Distinguishes l U → ∃ e : B, Realizes U e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B _ _ _ l hlen U hd
    cases l with
    | nil =>
      by_cases h : U.Nonempty
      · obtain ⟨φ, hφ⟩ := h
        have hU (ψ : characterSpace ℂ B) : ψ ∈ U := by
          by_contra hψ
          obtain ⟨_, hx, _⟩ := hd _ hφ _ hψ
          exact List.not_mem_nil hx
        exact ⟨1, IsIdempotentElem.one, fun _ _ => map_one _, fun ψ hψ => (hψ (hU ψ)).elim⟩
      · exact ⟨0, IsIdempotentElem.zero, fun φ hφ => (h ⟨φ,hφ⟩).elim, fun _ _ => map_zero _⟩
    | cons a l =>
      have hn : l.length < n := by simpa only [List.length_cons, Nat.succ_le_iff] using hlen
      obtain ⟨e, he⟩ := ih l.length hn (Inner a) (l.map (toInner a)) (by simp) _
        (inner_distinguishes a l U hd)
      obtain ⟨f, hf⟩ := ih l.length hn (Outer a) (l.map (toOuter a)) (by simp) _
        (outer_distinguishes a l U hd)
      exact glue_realizations a U e f he hf

/-- Šilov's idempotent theorem for unital commutative complex Banach algebras.
The proof uses the two closed Laurent cuts for each of finitely many separating functions. -/
theorem shilov : ClopenInterpolation A := by
  intro U hU
  obtain ⟨l, hl⟩ := finite_cuts U hU
  exact interpolate_n l.length A l le_rfl U hl

end PrimeHull
end

theorem OMA.solution : type_of% @OMA.S_mo_261855.main := by
  intro A _ _ _ P hp _
  let : IsClosed (P.closure : Set A) := isClosed_closure
  exact PrimeHull.hull_connected_from_interpolation P hp (PrimeHull.shilov (A := A ⧸ P.closure))
