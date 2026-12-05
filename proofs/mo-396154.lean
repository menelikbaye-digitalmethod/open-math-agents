import OMAStatements.S_mo_396154
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FinCases

/-!
The counterexample is the sequential colimit of bounded complexes of finite free
modules over a local ring of independent square-zero variables in characteristic two.
The factor for variable `i` occupies degrees zero through `i + 1`. The transition
inserts the new factor in degree zero and multiplies by the new variable.

The coordinate homotopies below give cycle representatives supported at the endpoints
of the factors. In each fixed degree, all endpoint configurations come from one finite
stage. The degree-zero representative survives every transition. The mapping telescope
gives a K-projective replacement, and its defining morphism becomes the identity
over the residue field.
-/

noncomputable section

universe u

open scoped BigOperators

namespace OMA.S_mo_396154

/- The exterior algebra is commutative in characteristic two. Its square-free monomials
   form a basis, and squaring an element retains only its constant coefficient. -/
private abbrev F := ZMod 2
private abbrev V := ULift.{u} ℕ →₀ F
private abbrev A := ExteriorAlgebra F (V.{u})

private instance : CharP (A.{u}) 2 :=
  charP_of_injective_algebraMap ((ExteriorAlgebra.algebraMap_leftInverse (R := F) (V.{u})).injective) 2

private def variableBasis : Module.Basis ℕ F (V.{u}) :=
  (Finsupp.basisSingleOne (R := F) (ι := ULift.{u} ℕ)).reindex Equiv.ulift

private def b : Module.Basis (Finset ℕ) F (A.{u}) :=
  (variableBasis.{u}).ExteriorAlgebra

private lemma sign_smul (s : ℤˣ) (a : (A.{u})) : s • a = a := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simpa only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] using
      CharTwo.neg_eq a

private lemma b_mul (S T : Finset ℕ) :
    b.{u} S * b.{u} T = if Disjoint S T then b.{u} (S ∪ T) else 0 := by
  let s : Set.powersetCard ℕ S.card := ⟨S, rfl⟩
  let t : Set.powersetCard ℕ T.card := ⟨T, rfl⟩
  by_cases h : Disjoint S T
  · rw [if_pos h]
    have e := ExteriorAlgebra.basis_mul_of_disjoint
      variableBasis.{u} s t h
    change b.{u} S * b.{u} T = _ at e
    rw [e, sign_smul.{u}]
    congr 1
    exact Finset.disjUnion_eq_union S T h
  · rw [if_neg h]
    exact ExteriorAlgebra.basis_mul_of_not_disjoint
      variableBasis.{u} s t h

private instance : CommRing (A.{u}) where
  __ := (inferInstance : Ring (A.{u}))
  mul_comm a c := by
    have h (S : Finset ℕ) : LinearMap.mulLeft F (b.{u} S) = LinearMap.mulRight F (b.{u} S) := by
      apply (b.{u}).ext
      intro T
      change b.{u} S * b.{u} T = b.{u} T * b.{u} S
      by_cases h : Disjoint S T
      · simp [b_mul.{u}, h, h.symm, Finset.union_comm]
      · have h' : ¬ Disjoint T S := fun e => h e.symm
        simp [b_mul.{u}, h, h']
    have e : LinearMap.mulLeft F a = LinearMap.mulRight F a := by
      apply (b.{u}).ext
      intro T
      exact (DFunLike.congr_fun (h T) a).symm
    exact DFunLike.congr_fun e c

private def variableMonomial (i : ℕ) : (A.{u}) := b.{u} {i}

private lemma var_mul_b (i : ℕ) (S : Finset ℕ) :
    variableMonomial.{u} i * b.{u} S = if i ∈ S then 0 else b.{u} (insert i S) := by
  simp [variableMonomial, b_mul.{u}, Finset.singleton_union]

private lemma var_square (i : ℕ) : variableMonomial.{u} i * variableMonomial.{u} i = 0 := by
  rw [variableMonomial, b_mul.{u}]
  simp

private def augmentation : (A.{u}) →ₐ[F] F :=
  ExteriorAlgebra.algebraMapInv

private lemma sq_eq_aug (r : (A.{u})) : r ^ 2 = algebraMap F (A.{u}) (augmentation.{u} r) := by
  refine ExteriorAlgebra.induction (R := F) (M := V.{u}) ?_ ?_ ?_ ?_ r
  · intro c
    rw [← map_pow, AlgHom.commutes]
    congr 1
    fin_cases c <;> decide
  · intro x
    simp [pow_two, augmentation, ExteriorAlgebra.algebraMapInv]
  · intro x y hx hy
    rw [mul_pow, hx, hy, ← map_mul]
    congr 1
    exact (map_mul augmentation.{u} x y).symm
  · intro x y hx hy
    have ht : (2 : (A.{u})) = 0 := CharP.cast_eq_zero (A.{u}) 2
    rw [add_sq, ht, zero_mul, zero_mul, add_zero, hx, hy, ← map_add]
    congr 1
    exact (map_add augmentation.{u} x y).symm

private instance : IsLocalRing (A.{u}) where
  isUnit_or_isUnit_of_add_one {a c} he := by
    have hu (x : (A.{u})) (hx : augmentation.{u} x ≠ 0) : IsUnit x := by
      have hx' : augmentation.{u} x = 1 := by
        have hval := ZMod.val_lt (augmentation.{u} x)
        have hr := ZMod.natCast_zmod_val (augmentation.{u} x)
        have hh : (augmentation.{u} x).val = 0 ∨ (augmentation.{u} x).val = 1 := by omega
        rcases hh with h | h
        · exact (hx (by simpa [h] using hr.symm)).elim
        · simpa [h] using hr.symm
      exact isUnit_iff_exists_inv.mpr ⟨x, by simpa [pow_two, hx'] using sq_eq_aug.{u} x⟩
    by_cases ha : augmentation.{u} a = 0
    · right
      apply hu
      have he' := congrArg augmentation.{u} he
      have hh : augmentation.{u} c = 1 := by simpa [ha] using he'
      simp [hh]
    · exact Or.inl (hu a ha)

private lemma residue_var (i : ℕ) : IsLocalRing.residue (A.{u}) (variableMonomial.{u} i) = 0 := by
  have h := congrArg (IsLocalRing.residue (A.{u})) (var_square.{u} i)
  simpa using h

open CategoryTheory Limits

/- Each stage uses the first `n` variables. Configurations enumerate the terms in the
   tensor product of the first `n` finite complexes. -/
private structure Configuration (n : ℕ) (q : ℤ) where
  value : ℕ → ℕ
  outside : ∀ i, n ≤ i → value i = 0
  bounded : ∀ i, value i ≤ i + 1
  degree : ((∑ i ∈ Finset.range n, value i : ℕ) : ℤ) = q

private lemma Configuration.ext' {n q} {a c : Configuration n q}
    (h : ∀ i, a.value i = c.value i) : a = c := by
  cases a
  cases c
  congr
  funext i
  exact h i

private def changeAt {n p q} (a : Configuration n p) (i : ℕ) (v : ℕ)
    (hi : i < n) (hv : v ≤ i + 1)
    (hdegree : p + (v : ℤ) - (a.value i : ℤ) = q) : Configuration n q where
  value := Function.update a.value i v
  outside j hj := by
    have hji : j ≠ i := by omega
    simpa [Function.update_of_ne hji] using a.outside j hj
  bounded j := by
    by_cases h : j = i
    · subst j
      simpa using hv
    · simpa [Function.update_of_ne h] using a.bounded j
  degree := by
    have hi' : i ∈ Finset.range n := Finset.mem_range.mpr hi
    have he : (∑ j ∈ (Finset.range n).erase i, Function.update a.value i v j) =
        ∑ j ∈ (Finset.range n).erase i, a.value j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hs := Finset.sum_erase_add (Finset.range n) a.value hi'
    rw [← Finset.sum_erase_add (Finset.range n) (Function.update a.value i v) hi',
      he, Function.update_self]
    have ha := a.degree
    rw [← hs, Nat.cast_add] at ha
    rw [Nat.cast_add]
    omega

private def upAt {n p q} (a : Configuration n p) (i : ℕ) (hi : i < n)
    (ha : a.value i < i + 1) (h : p + 1 = q) : Configuration n q :=
  changeAt a i (a.value i + 1) hi (by omega) (by omega)

private def downAt {n p q} (a : Configuration n q) (i : ℕ) (hi : i < n)
    (ha : 0 < a.value i) (h : p + 1 = q) : Configuration n p :=
  changeAt a i (a.value i - 1) hi (by have := a.bounded i; omega) (by omega)

@[simp] private lemma upAt_value_self {n p q} (a : Configuration n p) (i hi ha)
    (h : p + 1 = q) : (upAt a i hi ha h).value i = a.value i + 1 := by
  simp [upAt, changeAt]

@[simp] private lemma upAt_value_ne {n p q} (a : Configuration n p) (i hi ha)
    (h : p + 1 = q) {j : ℕ} (hne : j ≠ i) :
    (upAt a i hi ha h).value j = a.value j := by
  simp [upAt, changeAt, Function.update_of_ne hne]

@[simp] private lemma downAt_value_self {n p q} (a : Configuration n q) (i hi ha)
    (h : p + 1 = q) : (downAt a i hi ha h).value i = a.value i - 1 := by
  simp [downAt, changeAt]

@[simp] private lemma downAt_value_ne {n p q} (a : Configuration n q) (i hi ha)
    (h : p + 1 = q) {j : ℕ} (hne : j ≠ i) :
    (downAt a i hi ha h).value j = a.value j := by
  simp [downAt, changeAt, Function.update_of_ne hne]

private def includeConfiguration {n q} (a : Configuration n q) : Configuration (n + 1) q where
  value := a.value
  outside i hi := a.outside i (by omega)
  bounded := a.bounded
  degree := by simpa [Finset.sum_range_succ, a.outside n le_rfl] using a.degree

private abbrev Term (n : ℕ) (q : ℤ) := Configuration n q →₀ (A.{u})

private def monomial {n q} (a : Configuration n q) (S : Finset ℕ) : Term.{u} n q :=
  Finsupp.single a (b.{u} S)

private lemma term_ext {n q} {M : Type*} [AddCommMonoid M] [Module F M]
    (f g : Term.{u} n q →ₗ[F] M) (h : ∀ a S, f (monomial.{u} a S) = g (monomial.{u} a S)) : f = g := by
  apply Finsupp.lhom_ext'
  intro a
  apply (b.{u}).ext
  exact h a

private def dAxis (n : ℕ) {p q : ℤ} (h : p + 1 = q) (i : ℕ) :
    Term.{u} n p →ₗ[(A.{u})] Term.{u} n q :=
  Finsupp.lsum (A.{u}) fun a =>
    if hi : i < n ∧ a.value i < i + 1 then
      (Finsupp.lsingle (upAt a i hi.1 hi.2 h)).comp
        (LinearMap.mulLeft (A.{u}) (variableMonomial.{u} i))
    else 0

private lemma dAxis_single (n : ℕ) {p q : ℤ} (h : p + 1 = q) (i : ℕ)
    (a : Configuration n p) (c : (A.{u})) :
    dAxis.{u} n h i (Finsupp.single a c) =
      if hi : i < n ∧ a.value i < i + 1 then
        Finsupp.single (upAt a i hi.1 hi.2 h) (variableMonomial.{u} i * c)
      else 0 := by
  rw [dAxis, Finsupp.lsum_single]
  split <;> rfl

private lemma dAxis_monomial (n : ℕ) {p q : ℤ} (h : p + 1 = q) (i : ℕ)
    (a : Configuration n p) (S : Finset ℕ) :
    dAxis.{u} n h i (monomial.{u} a S) =
      if hi : i < n ∧ a.value i < i + 1 ∧ i ∉ S then
        monomial.{u} (upAt a i hi.1 hi.2.1 h) (insert i S)
      else 0 := by
  rw [monomial, dAxis_single.{u}, var_mul_b.{u}]
  split <;> rename_i he
  · by_cases hm : i ∈ S
    · rw [if_pos hm, Finsupp.single_zero, dif_neg (fun hh => hh.2.2 hm)]
    · simp only [he.1, he.2, hm, not_false_eq_true, and_self, dite_true, if_false, monomial]
  · rw [dif_neg (fun hh => he ⟨hh.1, hh.2.1⟩)]

private lemma dAxis_sq (n : ℕ) {p q r : ℤ} (h : p + 1 = q) (h' : q + 1 = r) (i : ℕ) :
    (dAxis.{u} n h' i).comp (dAxis.{u} n h i) = 0 := by
  apply Finsupp.lhom_ext
  intro a c
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, dAxis_single.{u}]
  split
  · rw [dAxis_single.{u}]
    split
    · simp [← mul_assoc, var_square.{u}]
    · rfl
  · exact map_zero _

private lemma dAxis_comm (n : ℕ) {p q r : ℤ} (h : p + 1 = q) (h' : q + 1 = r)
    (i j : ℕ) (hij : i ≠ j) :
    (dAxis.{u} n h' j).comp (dAxis.{u} n h i) = (dAxis.{u} n h' i).comp (dAxis.{u} n h j) := by
  apply Finsupp.lhom_ext
  intro a c
  have hji := Ne.symm hij
  simp only [LinearMap.comp_apply]
  rw [dAxis_single.{u} n h i, dAxis_single.{u} n h j]
  by_cases hi : i < n ∧ a.value i < i + 1
  · rw [dif_pos hi, dAxis_single.{u}]
    by_cases hj : j < n ∧ a.value j < j + 1
    · rw [dif_pos hj, dAxis_single.{u},
        dif_pos (show j < n ∧ (upAt a i hi.1 hi.2 h).value j < j + 1 by simpa only [upAt_value_ne _ _ _ _ _ hji] using hj),
        dif_pos (show i < n ∧ (upAt a j hj.1 hj.2 h).value i < i + 1 by simpa only [upAt_value_ne _ _ _ _ _ hij] using hi)]
      congr 1
      · apply Configuration.ext'
        intro k
        by_cases hki : k = i
        · subst k
          simp [hij]
        by_cases hkj : k = j
        · subst k
          simp [hji]
        simp [hki, hkj]
      · ac_rfl
    · rw [dif_neg hj, map_zero,
        dif_neg (show ¬(j < n ∧ (upAt a i hi.1 hi.2 h).value j < j + 1) by simpa only [upAt_value_ne _ _ _ _ _ hji] using hj)]
  · rw [dif_neg hi, map_zero]
    by_cases hj : j < n ∧ a.value j < j + 1
    · rw [dif_pos hj, dAxis_single.{u},
        dif_neg (show ¬(i < n ∧ (upAt a j hj.1 hj.2 h).value i < i + 1) by simpa only [upAt_value_ne _ _ _ _ _ hij] using hi)]
    · rw [dif_neg hj, map_zero]

private lemma comp_sum_aux {K M N P ι : Type*} [Semiring K]
    [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]
    [AddCommMonoid P] [Module K P] (s : Finset ι) (f : N →ₗ[K] P) (g : ι → M →ₗ[K] N) :
    f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) := by
  ext x
  simp

private lemma sum_comp_aux {K M N P ι : Type*} [Semiring K]
    [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]
    [AddCommMonoid P] [Module K P] (s : Finset ι) (f : ι → N →ₗ[K] P) (g : M →ₗ[K] N) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by
  ext x
  simp

private def differential (n : ℕ) {p q : ℤ} (h : p + 1 = q) :
    Term.{u} n p →ₗ[(A.{u})] Term.{u} n q :=
  ∑ i ∈ Finset.range n, dAxis.{u} n h i

private lemma term_add_self {n q} (x : Term.{u} n q) : x + x = 0 := by
  ext a
  exact CharTwo.add_self_eq_zero (x a)

private lemma differential_sq (n : ℕ) {p q r : ℤ} (h : p + 1 = q) (h' : q + 1 = r) :
    (differential.{u} n h').comp (differential.{u} n h) = 0 := by
  unfold differential
  generalize Finset.range n = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : (∑ j ∈ s, dAxis.{u} n h' j).comp (dAxis.{u} n h i) =
        (dAxis.{u} n h' i).comp (∑ j ∈ s, dAxis.{u} n h j) := by
      rw [sum_comp_aux, comp_sum_aux]
      apply Finset.sum_congr rfl
      intro j hj
      exact dAxis_comm.{u} n h h' i j (fun e => hi (e ▸ hj))
    simp only [Finset.sum_insert hi, LinearMap.add_comp, LinearMap.comp_add, dAxis_sq.{u},
      ih, zero_add, add_zero, hc]
    apply LinearMap.ext
    intro x
    exact term_add_self.{u} _

private abbrev stage (n : ℕ) : CochainComplex (ModuleCat.{u} (A.{u})) ℤ :=
  CochainComplex.of (fun q => ModuleCat.of (A.{u}) (Term.{u} n q))
    (fun _ => ModuleCat.ofHom (differential.{u} n rfl))
    (fun _ => ModuleCat.hom_ext (differential_sq.{u} n rfl rfl))

private lemma stage_d (n : ℕ) {p q : ℤ} (h : p + 1 = q) :
    (stage.{u} n).d p q = ModuleCat.ofHom (differential.{u} n h) := by
  subst q
  exact CochainComplex.of_d (fun j : ℤ => ModuleCat.of (A.{u}) (Term.{u} n j))
    (fun j => ModuleCat.ofHom (differential.{u} n (p := j) rfl)) p

private def transitionTerm (n : ℕ) (q : ℤ) : Term.{u} n q →ₗ[(A.{u})] Term.{u} (n + 1) q :=
  Finsupp.lsum (A.{u}) fun a =>
    (Finsupp.lsingle (includeConfiguration a)).comp (LinearMap.mulLeft (A.{u}) (variableMonomial.{u} n))

@[simp] private lemma transitionTerm_single (n : ℕ) {q : ℤ} (a : Configuration n q) (c : (A.{u})) :
    transitionTerm.{u} n q (Finsupp.single a c) =
      Finsupp.single (includeConfiguration a) (variableMonomial.{u} n * c) := by
  rw [transitionTerm, Finsupp.lsum_single]
  rfl

private lemma transitionTerm_monomial (n : ℕ) {q : ℤ} (a : Configuration n q) (S : Finset ℕ) :
    transitionTerm.{u} n q (monomial.{u} a S) =
      if n ∈ S then 0 else monomial.{u} (includeConfiguration a) (insert n S) := by
  by_cases hh : n ∈ S <;> simp [monomial, var_mul_b.{u}, hh]

private lemma transition_comm (n : ℕ) {p q : ℤ} (h : p + 1 = q) :
    (differential.{u} (n + 1) h).comp (transitionTerm.{u} n p) =
      (transitionTerm.{u} n q).comp (differential.{u} n h) := by
  unfold differential
  rw [Finset.sum_range_succ, LinearMap.add_comp, sum_comp_aux, comp_sum_aux]
  have hz : (dAxis.{u} (n + 1) h n).comp (transitionTerm.{u} n p) = 0 := by
    apply Finsupp.lhom_ext
    intro a c
    simp only [LinearMap.comp_apply, transitionTerm_single.{u}, dAxis_single.{u}, LinearMap.zero_apply]
    split <;> simp [← mul_assoc, var_square.{u}]
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hin := Finset.mem_range.mp hi
  apply Finsupp.lhom_ext
  intro a c
  simp only [LinearMap.comp_apply, transitionTerm_single.{u}, dAxis_single.{u}]
  by_cases ha : a.value i < i + 1
  · have hin' : i < n + 1 := by omega
    rw [dif_pos (show i < n + 1 ∧ (includeConfiguration a).value i < i + 1 from ⟨hin', ha⟩),
      dif_pos ⟨hin, ha⟩, transitionTerm_single.{u}]
    congr 1
    ac_rfl
  · have hz : ¬ (i < n + 1 ∧ (includeConfiguration a).value i < i + 1) := by
      simpa only [includeConfiguration] using fun hh : i < n + 1 ∧ a.value i < i + 1 => ha hh.2
    rw [dif_neg hz, dif_neg (fun hh => ha hh.2), map_zero]

private def transition (n : ℕ) : stage.{u} n ⟶ stage.{u} (n + 1) where
  f q := ModuleCat.ofHom (transitionTerm.{u} n q)
  comm' p q hpq := by
    change p + 1 = q at hpq
    rw [stage_d.{u} _ hpq, stage_d.{u} _ hpq]
    exact ModuleCat.hom_ext (transition_comm.{u} n hpq)

private lemma term_induction {n q} {P : Term.{u} n q → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (k : F) x, P x → P (k • x))
    (basis : ∀ a S, P (monomial.{u} a S)) (z : Term.{u} n q) : P z := by
  induction z using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add _ _ hx hy
  | single a c =>
    rw [← (b).repr.symm_apply_apply c]
    induction (b.{u}).repr c using Finsupp.induction_linear with
    | zero => simpa using zero
    | add x y hx hy => simpa only [map_add, Finsupp.single_add] using add _ _ hx hy
    | single S k =>
      rw [Module.Basis.repr_symm_single]
      simpa only [monomial, Finsupp.smul_single] using smul k _ (basis a S)

/- In the vector-space basis, multiplication by a variable inserts it into the
   coefficient monomial. The reverse step in that coordinate gives a homotopy.
   The only surviving configurations are the endpoint monomials. -/
private def downAxis (n : ℕ) {p q : ℤ} (h : p + 1 = q) (i : ℕ) :
    Term.{u} n q →ₗ[F] Term.{u} n p :=
  Finsupp.lsum F fun a =>
    (b.{u}).constr F fun S =>
      if hi : i < n ∧ 0 < a.value i ∧ i ∈ S then
        monomial.{u} (downAt a i hi.1 hi.2.1 h) (S.erase i)
      else 0

private lemma downAxis_monomial (n : ℕ) {p q : ℤ} (h : p + 1 = q) (i : ℕ)
    (a : Configuration n q) (S : Finset ℕ) :
    downAxis.{u} n h i (monomial.{u} a S) =
      if hi : i < n ∧ 0 < a.value i ∧ i ∈ S then
        monomial.{u} (downAt a i hi.1 hi.2.1 h) (S.erase i)
      else 0 := by
  rw [downAxis, monomial, Finsupp.lsum_single, Module.Basis.constr_basis]

private def goodAt {n q} (a : Configuration n q) (S : Finset ℕ) (i : ℕ) : Prop :=
  (a.value i = 0 ∧ i ∈ S) ∨ (a.value i = i + 1 ∧ i ∉ S)

open scoped Classical in
private def projection (n : ℕ) (q : ℤ) (s : Finset ℕ) :
    Term.{u} n q →ₗ[F] Term.{u} n q := by
  classical
  exact Finsupp.lsum F fun a =>
    (b.{u}).constr F fun S => if ∀ i ∈ s, goodAt a S i then monomial.{u} a S else 0

open scoped Classical in
private lemma projection_monomial (n : ℕ) {q : ℤ} (s : Finset ℕ)
    (a : Configuration n q) (S : Finset ℕ) :
    projection.{u} n q s (monomial.{u} a S) =
      if ∀ i ∈ s, goodAt a S i then monomial.{u} a S else 0 := by
  classical
  rw [projection, monomial, Finsupp.lsum_single, Module.Basis.constr_basis]
  rfl

private lemma projection_empty (n : ℕ) (q : ℤ) : projection.{u} n q ∅ = LinearMap.id := by
  apply term_ext
  simp [projection_monomial.{u}]

private lemma projection_insert (n : ℕ) (q : ℤ) (s : Finset ℕ) (i : ℕ) :
    (projection.{u} n q {i}).comp (projection.{u} n q s) = projection.{u} n q (insert i s) := by
  apply term_ext
  intro a S
  classical
  rw [LinearMap.comp_apply, projection_monomial.{u}, projection_monomial.{u} n (insert i s)]
  by_cases hs : ∀ j ∈ s, goodAt a S j
  · rw [if_pos hs, projection_monomial.{u}]
    have he : (∀ j ∈ insert i s, goodAt a S j) ↔ (∀ j ∈ ({i} : Finset ℕ), goodAt a S j) := by
      constructor
      · intro h j hj
        have hj' : j = i := Finset.mem_singleton.mp hj
        subst j
        exact h i (Finset.mem_insert_self _ _)
      · intro ht j hj
        rcases Finset.mem_insert.mp hj with h | h
        · subst j
          exact ht i (Finset.mem_singleton_self _)
        · exact hs j h
    simp only [he]
  · rw [if_neg hs, map_zero, if_neg]
    exact fun h => hs (fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma axis_contract (n : ℕ) {p q r : ℤ} (h : p + 1 = q) (h' : q + 1 = r)
    (i : ℕ) (hin : i < n) (z : Term.{u} n q) :
    dAxis.{u} n h i (downAxis.{u} n h i z) + downAxis.{u} n h' i (dAxis.{u} n h' i z) +
      projection.{u} n q {i} z = z := by
  have he : ((dAxis.{u} n h i).restrictScalars F).comp (downAxis.{u} n h i) +
      (downAxis.{u} n h' i).comp ((dAxis.{u} n h' i).restrictScalars F) +
      projection.{u} n q {i} = LinearMap.id := by
    apply term_ext
    intro a S
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.id_apply, projection_monomial.{u}, Finset.mem_singleton, forall_eq]
    rw [downAxis_monomial.{u}, dAxis_monomial.{u} n h' i]
    by_cases hm : i ∈ S
    · rw [dif_neg (show ¬ (i < n ∧ a.value i < i + 1 ∧ i ∉ S) from fun hh => hh.2.2 hm),
        map_zero, add_zero]
      by_cases hv : 0 < a.value i
      · rw [dif_pos (show i < n ∧ 0 < a.value i ∧ i ∈ S from ⟨hin, hv, hm⟩),
          dAxis_monomial.{u}]
        have hdown : (downAt a i hin hv h).value i < i + 1 := by
          have := a.bounded i
          simp only [downAt_value_self]
          omega
        have hh : i < n ∧ (downAt a i hin hv h).value i < i + 1 ∧ i ∉ S.erase i :=
          ⟨hin, hdown, Finset.notMem_erase _ _⟩
        rw [dif_pos hh]
        have ha : upAt (downAt a i hin hv h) i hin hdown h = a := by
          apply Configuration.ext'
          intro j
          by_cases hji : j = i
          · subst j
            simp only [upAt_value_self, downAt_value_self]
            omega
          · simp [hji]
        rw [ha, Finset.insert_erase hm, if_neg]
        · exact add_zero _
        · simp [goodAt, hm, Nat.ne_of_gt hv]
      · rw [dif_neg (fun hh => hv hh.2.1), map_zero, zero_add, if_pos]
        have ht : goodAt a S i := Or.inl ⟨by omega, hm⟩
        simpa using ht
    · rw [dif_neg (show ¬ (i < n ∧ 0 < a.value i ∧ i ∈ S) from fun hh => hm hh.2.2),
        map_zero, zero_add]
      by_cases hv : a.value i < i + 1
      · rw [dif_pos (show i < n ∧ a.value i < i + 1 ∧ i ∉ S from ⟨hin, hv, hm⟩),
          downAxis_monomial.{u}]
        have hup : 0 < (upAt a i hin hv h').value i := by simp
        have hh : i < n ∧ 0 < (upAt a i hin hv h').value i ∧ i ∈ insert i S :=
          ⟨hin, hup, Finset.mem_insert_self _ _⟩
        rw [dif_pos hh]
        have ha : downAt (upAt a i hin hv h') i hin hup h' = a := by
          apply Configuration.ext'
          intro j
          by_cases hji : j = i
          · subst j
            simp
          · simp [hji]
        rw [ha, Finset.erase_insert hm, if_neg]
        · exact add_zero _
        · simp [goodAt, hm, Nat.ne_of_lt hv]
      · rw [dif_neg (fun hh => hv hh.2.1), map_zero, zero_add, if_pos]
        have ht : goodAt a S i := Or.inr ⟨by have := a.bounded i; omega, hm⟩
        simpa using ht
  exact DFunLike.congr_fun he z

private lemma axis_cross (n : ℕ) {p q r : ℤ} (h : p + 1 = q) (h' : q + 1 = r)
    (i j : ℕ) (hij : i ≠ j) (z : Term.{u} n q) :
    dAxis.{u} n h j (downAxis.{u} n h i z) = downAxis.{u} n h' i (dAxis.{u} n h' j z) := by
  have he : ((dAxis.{u} n h j).restrictScalars F).comp (downAxis.{u} n h i) =
      (downAxis.{u} n h' i).comp ((dAxis.{u} n h' j).restrictScalars F) := by
    apply term_ext
    intro a S
    have hji := Ne.symm hij
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    rw [downAxis_monomial.{u} n h i, dAxis_monomial.{u} n h' j]
    by_cases hlow : i < n ∧ 0 < a.value i ∧ i ∈ S
    · rw [dif_pos hlow, dAxis_monomial.{u}]
      have he₁ : (j < n ∧ (downAt a i hlow.1 hlow.2.1 h).value j < j + 1 ∧
          j ∉ S.erase i) ↔ j < n ∧ a.value j < j + 1 ∧ j ∉ S := by
        simp [hji]
      by_cases hup : j < n ∧ a.value j < j + 1 ∧ j ∉ S
      · rw [dif_pos hup, downAxis_monomial.{u}, dif_pos (he₁.mpr hup)]
        have he₂ : i < n ∧ 0 < (upAt a j hup.1 hup.2.1 h').value i ∧
            i ∈ insert j S := by simpa [hij] using hlow
        rw [dif_pos he₂, Finset.erase_insert_of_ne hji]
        congr 1
        apply Configuration.ext'
        intro k
        by_cases hki : k = i
        · subst k
          simp [hij]
        by_cases hkj : k = j
        · subst k
          simp [hji]
        simp [hki, hkj]
      · rw [dif_neg hup, map_zero, dif_neg (fun hh => hup (he₁.mp hh))]
    · rw [dif_neg hlow, map_zero]
      by_cases hup : j < n ∧ a.value j < j + 1 ∧ j ∉ S
      · rw [dif_pos hup, downAxis_monomial.{u},
          dif_neg (show ¬(i < n ∧ 0 < (upAt a j hup.1 hup.2.1 h').value i ∧
            i ∈ insert j S) by simpa only [upAt_value_ne _ _ _ _ _ hij,
              Finset.mem_insert, hij, false_or] using hlow)]
      · rw [dif_neg hup, map_zero]
  exact DFunLike.congr_fun he z

private lemma differential_contract (n : ℕ) {p q r : ℤ}
    (h : p + 1 = q) (h' : q + 1 = r) (i : ℕ) (hi : i ∈ Finset.range n) (z : Term.{u} n q) :
    differential.{u} n h (downAxis.{u} n h i z) + downAxis.{u} n h' i (differential.{u} n h' z) +
      projection.{u} n q {i} z = z := by
  unfold differential
  simp only [LinearMap.sum_apply, map_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_erase_add _ _ hi]
  have hz : (∑ j ∈ (Finset.range n).erase i,
      (dAxis.{u} n h j (downAxis.{u} n h i z) + downAxis.{u} n h' i (dAxis.{u} n h' j z))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [axis_cross.{u} n h h' i j (Ne.symm (Finset.ne_of_mem_erase hj))]
    apply term_add_self.{u}
  rw [hz, zero_add]
  exact axis_contract.{u} n h h' i (Finset.mem_range.mp hi) z

private lemma project_cycle (n : ℕ) {p q r : ℤ} (h : p + 1 = q) (h' : q + 1 = r)
    (s : Finset ℕ) (hs : s ⊆ Finset.range n) (z : Term.{u} n q) (hz : differential.{u} n h' z = 0) :
    ∃ w, differential.{u} n h w + projection.{u} n q s z = z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [projection_empty.{u}]⟩
  | @insert i s hi ih =>
    obtain ⟨w, hw⟩ := ih (fun j hj => hs (Finset.mem_insert_of_mem hj))
    have hcycle : differential.{u} n h' (projection.{u} n q s z) = 0 := by
      have he := congrArg (differential.{u} n h') hw
      have hh := DFunLike.congr_fun (differential_sq.{u} n h h') w
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hh
      simpa [map_add, hh, hz] using he
    have hc := differential_contract.{u} n h h' i (hs (Finset.mem_insert_self _ _))
      (projection.{u} n q s z)
    rw [hcycle, map_zero, add_zero] at hc
    refine ⟨w + downAxis.{u} n h i (projection.{u} n q s z), ?_⟩
    rw [map_add, add_assoc, ← projection_insert.{u}]
    rw [LinearMap.comp_apply, hc, hw]

/- A cycle in the sequential colimit can be lifted to a cycle at a sufficiently
   large finite stage, since filtered colimits of modules are computed on elements. -/
private abbrev Complex := CochainComplex (ModuleCat.{u} (A.{u})) ℤ

private abbrev stages : ℕ ⥤ Complex.{u} := Functor.ofSequence transition.{u}

private def limitCocone : Cocone stages.{u} :=
  HomologicalComplex.coconeOfHasColimitEval stages.{u}

private def limitCoconeIsColimit : IsColimit limitCocone.{u} :=
  HomologicalComplex.isColimitCoconeOfHasColimitEval stages.{u}

private abbrev X : Complex.{u} := (limitCocone.{u}).pt

private abbrev into (n : ℕ) : stage.{u} n ⟶ X.{u} := (limitCocone.{u}).ι.app n

private def evalCocone (q : ℤ) :=
  ((HomologicalComplex.eval (ModuleCat.{u} (A.{u})) (ComplexShape.up ℤ) q ⋙
    forget (ModuleCat.{u} (A.{u}))).mapCocone limitCocone.{u})

private def evalIsColimit (q : ℤ) : IsColimit (evalCocone.{u} q) := by
  let G := forget (ModuleCat.{u} (A.{u}))
  letI : PreservesFilteredColimitsOfSize.{0, 0} G :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits G
  exact isColimitOfPreserves _ limitCoconeIsColimit.{u}

private lemma into_represent (q : ℤ) (x : (X.{u}).X q) :
    ∃ (n : ℕ) (z : Term.{u} n q), (into.{u} n).f q z = x :=
  Types.jointly_surjective_of_isColimit (evalIsColimit.{u} q) x

private lemma into_eventually_zero {n : ℕ} {q : ℤ} (z : Term.{u} n q)
    (hz : (into.{u} n).f q z = 0) :
    ∃ (m : ℕ) (f : n ⟶ m), ((stages.{u}).map f).f q z = 0 := by
  have he : (evalCocone.{u} q).ι.app n z = (evalCocone.{u} q).ι.app n (0 : Term.{u} n q) := by
    change (into.{u} n).f q z = (into.{u} n).f q 0
    simpa using hz
  obtain ⟨m, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' (evalIsColimit.{u} q) z (0 : Term.{u} n q)).mp he
  change ((stages.{u}).map f).f q z = ((stages.{u}).map f).f q 0 at hf
  exact ⟨m, f, by simpa using hf⟩

private lemma into_w {n m : ℕ} (f : n ⟶ m) (q : ℤ) (z : Term.{u} n q) :
    (into.{u} m).f q (((stages.{u}).map f).f q z) = (into.{u} n).f q z := by
  have h := (limitCocone.{u}).w f
  exact DFunLike.congr_fun (congrArg (fun g => (g.f q).hom) h) z

private lemma into_comm (n : ℕ) (p q : ℤ) (z : Term.{u} n p) :
    (X.{u}).d p q ((into.{u} n).f p z) = (into.{u} n).f q ((stage.{u} n).d p q z) := by
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((into.{u} n).comm p q)) z

private lemma cyclic_represent (q : ℤ) (N : ℕ) (x : (X.{u}).X q) (hx : (X.{u}).d q (q + 1) x = 0) :
    ∃ (n : ℕ) (_ : N ≤ n) (z : Term.{u} n q), (into.{u} n).f q z = x ∧
      differential.{u} n (p := q) rfl z = 0 := by
  obtain ⟨n, z, hz⟩ := into_represent.{u} q x
  have he : (into.{u} n).f (q + 1) ((stage.{u} n).d q (q + 1) z) = 0 := by
    rw [← into_comm.{u}, hz, hx]
  obtain ⟨m, f, hf⟩ := into_eventually_zero.{u} _ he
  let z' : Term.{u} m q := ((stages.{u}).map f).f q z
  have hz' : (stage.{u} m).d q (q + 1) z' = 0 := by
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (((stages.{u}).map f).comm q (q + 1))) z).trans hf
  let l := max m N
  let g : m ⟶ l := homOfLE (le_max_left _ _)
  let z'' : Term.{u} l q := ((stages.{u}).map g).f q z'
  refine ⟨l, le_max_right _ _, z'', (into_w.{u} g q z').trans ((into_w.{u} f q z).trans hz), ?_⟩
  change (ModuleCat.ofHom (differential.{u} l (p := q) rfl)) z'' = 0
  rw [← stage_d.{u}]
  have h : (stage.{u} l).d q (q + 1) z'' =
      ((stages.{u}).map g).f (q + 1) ((stage.{u} m).d q (q + 1) z') :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (((stages.{u}).map g).comm q (q + 1))) z'
  rw [h, hz']
  exact ((stages.{u}).map g).f (q + 1) |>.hom.map_zero

private def Ends (n : ℕ) (q : ℤ) :=
  { a : Configuration n q // ∀ i < n, a.value i = 0 ∨ a.value i = i + 1 }

private def seed {n q} (a : Ends n q) : Term.{u} n q :=
  monomial.{u} a.val ((Finset.range n).filter fun i => a.val.value i = 0)

private lemma seed_cycle {n q} (a : Ends n q) :
    differential.{u} n (p := q) rfl (seed.{u} a) = 0 := by
  simp only [differential, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [seed, dAxis_monomial.{u}, dif_neg]
  intro hc
  rcases a.property i hc.1 with h | h
  · exact hc.2.2 (Finset.mem_filter.mpr ⟨hi, h⟩)
  · omega

private def includeEnds {n q} (a : Ends n q) : Ends (n + 1) q :=
  ⟨includeConfiguration a.val, fun i hi => by
    change a.val.value i = 0 ∨ a.val.value i = i + 1
    by_cases h : i < n
    · exact a.property i h
    · exact Or.inl (a.val.outside i (Nat.le_of_not_gt h))⟩

private lemma transition_seed {n q} (a : Ends n q) :
    transitionTerm.{u} n q (seed.{u} a) = seed.{u} (includeEnds a) := by
  rw [seed, transitionTerm_monomial.{u}, if_neg]
  · unfold seed
    simp [includeEnds, includeConfiguration, Finset.range_add_one,
      Finset.filter_insert, a.val.outside n le_rfl]
  · simp

private lemma finite_configuration (n : ℕ) (q : ℤ) : Finite (Configuration n q) := by
  let f (a : Configuration n q) (i : Fin n) : Fin (i.val + 2) :=
    ⟨a.value i, by have := a.bounded i; omega⟩
  apply Finite.of_injective f
  intro a c he
  apply Configuration.ext'
  intro i
  by_cases hi : i < n
  · exact congrArg Fin.val (congrFun he ⟨i, hi⟩)
  · rw [a.outside _ (Nat.le_of_not_gt hi), c.outside _ (Nat.le_of_not_gt hi)]

private def restrictEnds {n m q} (a : Ends m q) (hnm : n ≤ m) (hq : q < (n : ℤ)) :
    Ends n q := by
  have hout (i : ℕ) (hi : n ≤ i) : a.val.value i = 0 := by
    by_cases hm : i < m
    · rcases a.property i hm with h | h
      · exact h
      · have hb := Finset.single_le_sum (f := a.val.value) (fun j _ => Nat.zero_le _)
          (Finset.mem_range.mpr hm)
        have hd := a.val.degree
        omega
    · exact a.val.outside i (Nat.le_of_not_gt hm)
  have hsum : (∑ i ∈ Finset.range n, a.val.value i) = ∑ i ∈ Finset.range m, a.val.value i := by
    apply Finset.sum_subset (Finset.range_mono hnm)
    intro i _ hi
    exact hout i (by simpa only [Finset.mem_range, not_lt] using hi)
  exact ⟨⟨a.val.value, hout, a.val.bounded, by rw [hsum, a.val.degree]⟩,
    fun i hi => a.property i (hi.trans_le hnm)⟩

private def pushEnds {n q} (a : Ends n q) (m : ℕ) (h : n ≤ m) : Ends m q :=
  ⟨⟨a.val.value, fun i hi => a.val.outside i (h.trans hi), a.val.bounded, by
      have he : (∑ i ∈ Finset.range n, a.val.value i) =
          ∑ i ∈ Finset.range m, a.val.value i := by
        apply Finset.sum_subset (Finset.range_mono h)
        intro i _ hi
        exact a.val.outside i (by simpa only [Finset.mem_range, not_lt] using hi)
      rw [← he, a.val.degree]⟩,
    fun i _ => by
      by_cases hi : i < n
      · exact a.property i hi
      · exact Or.inl (a.val.outside i (Nat.le_of_not_gt hi))⟩

private abbrev between {n m : ℕ} (h : n ≤ m) : stage.{u} n ⟶ stage.{u} m :=
  (stages.{u}).map (homOfLE h)

private lemma stages_seed {n m q} (a : Ends n q) (h : n ≤ m) :
    (between.{u} h).f q (seed.{u} a) = seed.{u} (pushEnds a m h) := by
  induction m, h using Nat.le_induction with
  | base =>
    have he : between.{u} (le_refl n) = 𝟙 (stage.{u} n) := by
      exact (stages.{u}).map_id n
    have ha : pushEnds a n (le_refl n) = a := by
      apply Subtype.ext
      exact Configuration.ext' (fun _ => rfl)
    rw [he, ha]
    rfl
  | succ m hm ih =>
    have he : between.{u} (Nat.le.step hm) = between.{u} hm ≫ transition.{u} m := by
      have hh : homOfLE (Nat.le.step hm) = homOfLE hm ≫ homOfLE (Nat.le_succ m) :=
        Subsingleton.elim _ _
      exact (congrArg (stages.{u}).map hh).trans
        (((stages.{u}).map_comp _ _).trans
          (congrArg (fun g => between.{u} hm ≫ g) (Functor.ofSequence_map_homOfLE_succ transition.{u} m)))
    have hval : (between.{u} (Nat.le.step hm)).f q (seed.{u} a) =
        (transition.{u} m).f q ((between.{u} hm).f q (seed.{u} a)) :=
      DFunLike.congr_fun (congrArg (fun f => (f.f q).hom) he) (seed.{u} a)
    rw [hval, ih]
    have ha : includeEnds (pushEnds a m hm) = pushEnds a (m + 1) (Nat.le.step hm) := by
      apply Subtype.ext
      exact Configuration.ext' (fun _ => rfl)
    exact (transition_seed.{u} _).trans (congrArg seed.{u} ha)

private lemma seed_origin {n m q} (a : Ends m q) (h : n ≤ m) (hq : q < (n : ℤ)) :
    (into.{u} m).f q (seed.{u} a) = (into.{u} n).f q (seed.{u} (restrictEnds a h hq)) := by
  let a' := restrictEnds a h hq
  have he : pushEnds a' m h = a := by
    apply Subtype.ext
    apply Configuration.ext'
    intro i
    rfl
  have hh := into_w.{u} (homOfLE h) q (seed.{u} a')
  change (into.{u} m).f q ((between.{u} h).f q (seed.{u} a')) = _ at hh
  rw [stages_seed.{u}, he] at hh
  exact hh

private lemma norm_monomial {n q} (a : Configuration n q) (S : Finset ℕ)
    (hg : ∀ i ∈ Finset.range n, goodAt a S i) :
    ∃ (c : (A.{u})) (a' : Ends n q), monomial.{u} a S = c • seed.{u} a' := by
  let a' : Ends n q := ⟨a, fun i hi => by
    rcases hg i (Finset.mem_range.mpr hi) with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1⟩
  let T := (Finset.range n).filter fun i => a.value i = 0
  let U := S \ Finset.range n
  have hTS : T ⊆ S := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hr, hz⟩
    rcases hg i hr with h | h
    · exact h.2
    · omega
  have hST : U ∪ T = S := by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_union.mp hi with h | h
      · exact (Finset.mem_sdiff.mp h).1
      · exact hTS h
    · intro hi
      by_cases hr : i ∈ Finset.range n
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hr, ?_⟩
        rcases hg i hr with h | h
        · exact h.1
        · exact (h.2 hi).elim
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hr⟩)
  have hUT : Disjoint U T := Finset.disjoint_left.mpr fun _ hU hT =>
    (Finset.mem_sdiff.mp hU).2 (Finset.mem_filter.mp hT).1
  refine ⟨b.{u} U, a', ?_⟩
  rw [seed, monomial, monomial, Finsupp.smul_single]
  change Finsupp.single a (b.{u} S) = Finsupp.single a (b.{u} U * b.{u} T)
  rw [b_mul.{u}, if_pos hUT, hST]

/- For each degree, take the endpoint representatives from stage `q.toNat + 1`.
   Every homology class is in the span of their images. -/
private abbrev shortAt (q : ℤ) : ShortComplex (ModuleCat.{u} (A.{u})) := (X.{u}).sc' (q - 1) q (q + 1)

private abbrev Cycle (q : ℤ) := LinearMap.ker (shortAt.{u} q).g.hom

private def homologyClass (q : ℤ) : Cycle.{u} q →ₗ[(A.{u})] (shortAt.{u} q).homology :=
  ((shortAt.{u} q).moduleCatCyclesIso.inv ≫ (shortAt.{u} q).homologyπ).hom

private lemma class_surj (q : ℤ) : Function.Surjective (homologyClass.{u} q) :=
  (ModuleCat.epi_iff_surjective _).mp (inferInstanceAs
    (Epi ((shortAt.{u} q).moduleCatCyclesIso.inv ≫ (shortAt.{u} q).homologyπ)))

private lemma class_boundary (q : ℤ) (y : (X.{u}).X (q - 1)) :
    homologyClass.{u} q ((shortAt.{u} q).moduleCatToCycles y) = 0 := by
  let S := shortAt.{u} q
  have he : S.moduleCatLeftHomologyData.f' ≫
      (S.moduleCatCyclesIso.inv ≫ S.homologyπ) = 0 := by
    rw [← S.toCycles_moduleCatCyclesIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
      S.toCycles_comp_homologyπ]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) y

private def seedCycle {n : ℕ} {q : ℤ} (a : Ends n q) : Cycle.{u} q :=
  ⟨(into.{u} n).f q (seed.{u} a), by
    change (X.{u}).d q (q + 1) ((into.{u} n).f q (seed.{u} a)) = 0
    rw [into_comm.{u}, stage_d.{u} _ (rfl : q + 1 = q + 1)]
    change (into.{u} n).f (q + 1) (differential.{u} n rfl (seed.{u} a)) = 0
    rw [seed_cycle.{u}, map_zero]⟩

private lemma shortAt_finite (q : ℤ) : Module.Finite (A.{u}) (shortAt.{u} q).homology := by
  let N := q.toNat + 1
  have hq : q < (N : ℤ) := by dsimp [N]; omega
  let _ : Finite (Configuration N q) := finite_configuration N q
  let gens : Ends N q → (shortAt.{u} q).homology := fun a => homologyClass.{u} q (seedCycle.{u} a)
  have : Finite (Ends N q) := inferInstanceAs
    (Finite { a : Configuration N q // ∀ i < N, a.value i = 0 ∨ a.value i = i + 1 })
  let H := Submodule.span (A.{u}) (Set.range gens)
  let W : Submodule (A.{u}) ((X.{u}).X q) :=
    ((Submodule.comap (homologyClass.{u} q) H).map (LinearMap.ker (shortAt.{u} q).g.hom).subtype)
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨Set.range gens, Set.finite_range _, ?_⟩)
  change H = ⊤
  apply top_unique
  intro c _
  obtain ⟨z, rfl⟩ := class_surj.{u} q c
  obtain ⟨n, hn, v, hv, hcycle⟩ := cyclic_represent.{u} q N z.val z.property
  let hp : q - 1 + 1 = q := by omega
  obtain ⟨w, hw⟩ := project_cycle.{u} n hp rfl (Finset.range n) (fun _ h => h) v hcycle
  have hbd : (into.{u} n).f q (differential.{u} n hp w) ∈ W := by
    let y := (into.{u} n).f (q - 1) w
    refine ⟨(shortAt.{u} q).moduleCatToCycles y, ?_, ?_⟩
    · change homologyClass.{u} q ((shortAt.{u} q).moduleCatToCycles y) ∈ H
      rw [class_boundary.{u}]
      exact H.zero_mem
    · change (X.{u}).d (q - 1) q ((into.{u} n).f (q - 1) w) = _
      rw [into_comm.{u}, stage_d.{u} _ hp]
      rfl
  have hgood : (into.{u} n).f q (projection.{u} n q (Finset.range n) v) ∈ W := by
    apply term_induction.{u} (P := fun t =>
      (into.{u} n).f q (projection.{u} n q (Finset.range n) t) ∈ W) _ _ _ _ v
    · simp
    · intro x y hx hy
      simp only [map_add]
      exact W.add_mem hx hy
    · intro k x hx
      rw [map_smul, ← algebraMap_smul (A) k, map_smul]
      exact W.smul_mem _ hx
    · intro a S
      classical
      rw [projection_monomial.{u}]
      split
      · rename_i hS
        obtain ⟨r, a', ha'⟩ := norm_monomial.{u} a S hS
        rw [ha', map_smul, seed_origin.{u} a' hn hq]
        apply W.smul_mem
        exact ⟨seedCycle.{u} (restrictEnds a' hn hq),
          Submodule.subset_span ⟨_, rfl⟩, rfl⟩
      · simp
  have hval : z.val ∈ W := by
    rw [← hv, ← hw, map_add]
    exact W.add_mem hbd hgood
  obtain ⟨z', hz', he⟩ := hval
  have e : z' = z := Subtype.ext he
  exact e ▸ hz'

private lemma X_finite (q : ℤ) : Module.Finite (A.{u}) ((X.{u}).homology q) := by
  let _ : Module.Finite (A.{u}) (shortAt.{u} q).homology := shortAt_finite.{u} q
  have hp : (ComplexShape.up ℤ).prev q = q - 1 := by simp
  have hn : (ComplexShape.up ℤ).next q = q + 1 := by simp
  let e : (X.{u}).homology q ≅ (shortAt.{u} q).homology := (ShortComplex.homologyFunctor (ModuleCat.{u} (A.{u}))).mapIso
    ((X.{u}).isoSc' (q - 1) q (q + 1) hp hn)
  exact Module.Finite.of_surjective e.inv.hom ((ModuleCat.epi_iff_surjective _).mp
    (inferInstanceAs (Epi e.inv)))

private lemma seed_nonzero {n q} (a : Ends n q) : seed.{u} a ≠ 0 := by
  intro h
  have he : b.{u} ((Finset.range n).filter fun i => a.val.value i = 0) = 0 := by
    simpa [seed, monomial] using congrArg (fun f : Term.{u} n q => f a.val) h
  exact (b.{u}).ne_zero _ he

private lemma X_not_acyclic : ¬ (X.{u}).Acyclic := by
  intro hx
  let a : Ends 0 0 := ⟨⟨fun _ => 0, by simp, by simp, by simp⟩, by simp⟩
  have hnz : (into.{u} 0).f 0 (seed.{u} a) ≠ 0 := by
    intro h
    obtain ⟨n, f, hf⟩ := into_eventually_zero.{u} (seed.{u} a) h
    have he : f = homOfLE (Nat.zero_le n) := Subsingleton.elim _ _
    rw [he] at hf
    change (between.{u} (Nat.zero_le n)).f 0 (seed.{u} a) = 0 at hf
    rw [stages_seed.{u}] at hf
    exact seed_nonzero.{u} _ hf
  have hex : (shortAt.{u} 0).Exact :=
    ((X.{u}).exactAt_iff' ((0 : ℤ) - 1) 0 ((0 : ℤ) + 1) (by simp) (by simp)).mp (hx 0)
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex
    (seedCycle.{u} a).val (seedCycle.{u} a).property
  obtain ⟨n, z, hz⟩ := into_represent.{u} _ y
  have hzero : z = 0 := by
    ext c
    have h := c.degree
    omega
  rw [hzero, map_zero] at hz
  change (X.{u}).d ((0 : ℤ) - 1) 0 y = (into.{u} 0).f 0 (seed.{u} a) at hy
  rw [← hz, map_zero] at hy
  exact hnz hy.symm

/- The telescope is the cone of identity minus the forward shift on the direct sum.
   That map is monic and its cokernel is the sequential colimit. -/
private lemma stage_Kprojective (n : ℕ) : (stage.{u} n).IsKProjective := by
  let bound : ℤ := ((∑ i ∈ Finset.range n, (i + 1) : ℕ) : ℤ)
  let _ : (stage.{u} n).IsStrictlyLE bound := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro q hq
    apply ModuleCat.isZero_iff_subsingleton.mpr
    refine ⟨fun x y => ?_⟩
    ext a
    have bnd : (∑ i ∈ Finset.range n, a.value i) ≤ ∑ i ∈ Finset.range n, (i + 1) :=
      Finset.sum_le_sum fun i _ => a.bounded i
    have hd := a.degree
    dsimp [bound] at hq
    omega
  let _ (q : ℤ) : CategoryTheory.Projective ((stage.{u} n).X q) :=
    ModuleCat.projective_of_free Finsupp.basisSingleOne
  exact CochainComplex.isKProjective_of_projective _ bound

private abbrev SumTerm (q : ℤ) := DirectSum ℕ (fun n => Term.{u} n q)

private abbrev lof (q : ℤ) (n : ℕ) : Term.{u} n q →ₗ[(A.{u})] SumTerm.{u} q :=
  DirectSum.lof (A.{u}) ℕ (fun m => Term.{u} m q) n

private def sumD (p q : ℤ) : SumTerm.{u} p →ₗ[(A.{u})] SumTerm.{u} q :=
  DirectSum.toModule (A.{u}) ℕ _ fun n => (lof.{u} q n).comp ((stage.{u} n).d p q).hom

@[simp] private lemma sumD_lof (p q : ℤ) (n : ℕ) (x : Term.{u} n p) :
    sumD.{u} p q (lof.{u} p n x) = lof.{u} q n ((stage.{u} n).d p q x) := by
  simp [sumD]

private abbrev sumStages : Complex.{u} where
  X q := ModuleCat.of (A.{u}) (SumTerm.{u} q)
  d p q := ModuleCat.ofHom (sumD.{u} p q)
  shape p q h := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext (A.{u})
    intro n
    apply LinearMap.ext
    intro x
    change sumD.{u} p q (lof.{u} p n x) = 0
    rw [sumD_lof.{u}, (stage n).shape _ _ h]
    simp
  d_comp_d' p q r _ _ := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext (A.{u})
    intro n
    apply LinearMap.ext
    intro x
    change sumD.{u} q r (sumD.{u} p q (lof.{u} p n x)) = 0
    rw [sumD_lof.{u}, sumD_lof.{u}]
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((stage.{u} n).d_comp_d p q r)) x
    change (stage.{u} n).d q r ((stage.{u} n).d p q x) = 0 at h
    rw [h, map_zero]

private def sumInto (n : ℕ) : stage.{u} n ⟶ sumStages.{u} where
  f q := ModuleCat.ofHom (lof.{u} q n)
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact sumD_lof.{u} p q n x

private def sumCocone : Cofan stage.{u} := Cofan.mk sumStages.{u} sumInto.{u}

private def sumCoconeIsColimit : IsColimit sumCocone.{u} := by
  apply HomologicalComplex.isColimitOfEval
  intro q
  let hc := ModuleCat.coproductCoconeIsColimit (fun n => (stage.{u} n).X q)
  let convert (s : Cocone (Discrete.functor stage.{u} ⋙
      HomologicalComplex.eval (ModuleCat.{u} (A.{u})) (ComplexShape.up ℤ) q)) :
      Cofan (fun n => (stage.{u} n).X q) :=
    Cofan.mk s.pt (fun n => s.ι.app ⟨n⟩)
  exact
    { desc := fun s => hc.desc (convert s)
      fac := fun s j => hc.fac (convert s) j
      uniq := fun s m hm => hc.uniq (convert s) m hm }

private lemma sum_hom_ext {Y : Complex.{u}} {f g : sumStages.{u} ⟶ Y}
    (h : ∀ n, sumInto.{u} n ≫ f = sumInto.{u} n ≫ g) : f = g :=
  (sumCoconeIsColimit.{u}).hom_ext fun ⟨n⟩ => h n

private lemma sum_Kprojective : (sumStages.{u}).IsKProjective where
  nonempty_homotopy_zero {L} f hL := by
    let h (n : ℕ) : Homotopy (sumInto.{u} n ≫ f) (0 : stage.{u} n ⟶ L) :=
      (@CochainComplex.IsKProjective.nonempty_homotopy_zero _ _ _ _
        (stage_Kprojective.{u} n) L (sumInto.{u} n ≫ f) hL).some
    let H (p q : ℤ) : (sumStages.{u}).X p ⟶ L.X q :=
      ModuleCat.ofHom (DirectSum.toModule (A.{u}) ℕ _ fun n => ((h n).hom p q).hom)
    have hf (p q : ℤ) (n : ℕ) (x : Term.{u} n p) :
        H p q (lof.{u} p n x) = (h n).hom p q x := by
      simp [H]
    refine ⟨{ hom := H, zero := ?_, comm := ?_ }⟩
    · intro p q hpq
      apply ModuleCat.hom_ext
      apply DirectSum.linearMap_ext (A.{u})
      intro n
      apply LinearMap.ext
      intro x
      change H p q (lof.{u} p n x) = 0
      rw [hf, (h n).zero _ _ hpq]
      rfl
    · intro p
      have w : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
      have w' : (ComplexShape.up ℤ).Rel (p - 1) p := by change p - 1 + 1 = p; omega
      rw [dNext_eq H w, prevD_eq H w']
      apply ModuleCat.hom_ext
      apply DirectSum.linearMap_ext (A.{u})
      intro n
      apply LinearMap.ext
      intro x
      have he := (h n).comm p
      rw [dNext_eq _ w, prevD_eq _ w'] at he
      have eh := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x
      change f.f p (lof.{u} p n x) = _ at eh
      change f.f p (lof.{u} p n x) =
        H (p + 1) p (sumD.{u} p (p + 1) (lof.{u} p n x)) +
        L.d (p - 1) p (H p (p - 1) (lof.{u} p n x)) + 0
      rw [sumD_lof.{u}, hf, hf]
      exact eh

private def shiftStages : sumStages.{u} ⟶ sumStages.{u} :=
  (sumCoconeIsColimit.{u}).desc (Cofan.mk sumStages.{u} fun n => transition.{u} n ≫ sumInto.{u} (n + 1))

private lemma sumInto_shift (n : ℕ) :
    sumInto.{u} n ≫ shiftStages.{u} = transition.{u} n ≫ sumInto.{u} (n + 1) :=
  (sumCoconeIsColimit.{u}).fac _ ⟨n⟩

private lemma sumInto_shift_assoc (n : ℕ) {Y : Complex.{u}} (g : sumStages.{u} ⟶ Y) :
    sumInto.{u} n ≫ shiftStages.{u} ≫ g =
      transition.{u} n ≫ sumInto.{u} (n + 1) ≫ g := by
  rw [← Category.assoc, sumInto_shift.{u}, Category.assoc]

private lemma shift_lof (q : ℤ) (n : ℕ) (x : Term.{u} n q) :
    (shiftStages.{u}).f q (lof.{u} q n x) = lof.{u} q (n + 1) (transitionTerm.{u} n q x) :=
  DFunLike.congr_fun (congrArg (fun f => (f.f q).hom) (sumInto_shift.{u} n)) x

private def subtraction : sumStages.{u} ⟶ sumStages.{u} := 𝟙 _ - shiftStages.{u}

private abbrev component (q : ℤ) (n : ℕ) : SumTerm.{u} q →ₗ[(A.{u})] Term.{u} n q :=
  DirectSum.component (A.{u}) ℕ (fun m => Term.{u} m q) n

private lemma shift_coordinate_zero (q : ℤ) (x : SumTerm.{u} q) :
    component.{u} q 0 ((shiftStages.{u}).f q x) = 0 := by
  have h : (component.{u} q 0).comp ((shiftStages.{u}).f q).hom = 0 := by
    apply DirectSum.linearMap_ext (A.{u})
    intro n
    apply LinearMap.ext
    intro y
    change component.{u} q 0 ((shiftStages.{u}).f q (lof.{u} q n y)) = 0
    rw [shift_lof.{u}]
    simp [DirectSum.component.of]
  exact DFunLike.congr_fun h x

private lemma shift_coordinate_succ (q : ℤ) (n : ℕ) (x : SumTerm.{u} q) :
    component.{u} q (n + 1) ((shiftStages.{u}).f q x) = transitionTerm.{u} n q (component.{u} q n x) := by
  have h : (component.{u} q (n + 1)).comp ((shiftStages.{u}).f q).hom =
      (transitionTerm.{u} n q).comp (component.{u} q n) := by
    apply DirectSum.linearMap_ext (A.{u})
    intro m
    apply LinearMap.ext
    intro y
    change component.{u} q (n + 1) ((shiftStages.{u}).f q (lof.{u} q m y)) =
      transitionTerm.{u} n q (component.{u} q n (lof.{u} q m y))
    rw [shift_lof.{u}]
    by_cases hm : m = n
    · subst m
      simp
    · simp [DirectSum.component.of, hm]
  exact DFunLike.congr_fun h x

private instance subtraction_mono : Mono subtraction.{u} := by
  apply HomologicalComplex.mono_of_mono_f
  intro q
  apply (ModuleCat.mono_iff_injective _).mpr
  change Function.Injective ((subtraction.{u}).f q).hom
  apply (LinearMap.ker_eq_bot.mp ?_)
  apply bot_unique
  intro x hx
  change x - (shiftStages.{u}).f q x = 0 at hx
  have he : x = (shiftStages.{u}).f q x := sub_eq_zero.mp hx
  have hc (n : ℕ) : component.{u} q n x = 0 := by
    induction n with
    | zero =>
      exact (congrArg (component.{u} q 0) he).trans (shift_coordinate_zero.{u} q x)
    | succ n ih =>
      exact (congrArg (component.{u} q (n + 1)) he).trans
        ((shift_coordinate_succ.{u} q n x).trans (by rw [ih, map_zero]))
  change x = 0
  apply DirectSum.ext_component (A.{u})
  intro n
  simpa using hc n

private def sumToLimit : sumStages.{u} ⟶ X.{u} :=
  (sumCoconeIsColimit.{u}).desc (Cofan.mk X.{u} into.{u})

private lemma sumInto_toLimit (n : ℕ) : sumInto.{u} n ≫ sumToLimit.{u} = into.{u} n :=
  (sumCoconeIsColimit.{u}).fac _ ⟨n⟩

private lemma sumInto_toLimit_assoc (n : ℕ) {Y : Complex.{u}} (g : X.{u} ⟶ Y) :
    sumInto.{u} n ≫ sumToLimit.{u} ≫ g = into.{u} n ≫ g := by
  rw [← Category.assoc, sumInto_toLimit.{u}]

private lemma into_step (n : ℕ) : transition.{u} n ≫ into.{u} (n + 1) = into.{u} n := by
  have h := (limitCocone.{u}).w (homOfLE (Nat.le_succ n))
  rwa [Functor.ofSequence_map_homOfLE_succ] at h

private lemma subtraction_toLimit : subtraction.{u} ≫ sumToLimit.{u} = 0 := by
  apply sum_hom_ext.{u}
  intro n
  simp [subtraction, Preadditive.sub_comp, Preadditive.comp_sub, sumInto_shift_assoc,
    sumInto_toLimit.{u}, into_step.{u}]

private def quotientCocone (s : Cofork subtraction.{u} (0 : sumStages.{u} ⟶ sumStages.{u})) :
    Cocone stages.{u} :=
  ⟨s.pt, NatTrans.ofSequence (fun n => sumInto.{u} n ≫ s.π) (by
    intro n
    have hz : subtraction.{u} ≫ s.π = 0 := by simp [s.condition]
    have hz' := congrArg (fun g => sumInto.{u} n ≫ g) hz
    simp only [subtraction, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      sumInto_shift_assoc, comp_zero, sub_eq_zero] at hz'
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact hz'.symm)⟩

private def sumToLimitIsCokernel : IsColimit (CokernelCofork.ofπ sumToLimit.{u} subtraction_toLimit.{u}) := by
  refine Cofork.IsColimit.mk _ (fun s => (limitCoconeIsColimit.{u}).desc (quotientCocone.{u} s)) ?_ ?_
  · intro s
    change sumToLimit.{u} ≫ (limitCoconeIsColimit.{u}).desc (quotientCocone.{u} s) = s.π
    apply sum_hom_ext.{u}
    intro n
    exact (sumInto_toLimit_assoc n _).trans ((limitCoconeIsColimit.{u}).fac (quotientCocone.{u} s) n)
  · intro s m hm
    apply (limitCoconeIsColimit.{u}).hom_ext
    intro n
    change into.{u} n ≫ m = into.{u} n ≫ (limitCoconeIsColimit.{u}).desc (quotientCocone.{u} s)
    have hm' : sumToLimit.{u} ≫ m = s.π := hm
    have e₁ : into.{u} n ≫ m = (sumInto.{u} n ≫ sumToLimit.{u}) ≫ m :=
      congrArg (fun f : stage.{u} n ⟶ X.{u} => f ≫ m) (sumInto_toLimit.{u} n).symm
    have e₂ : (sumInto.{u} n ≫ sumToLimit.{u}) ≫ m = sumInto.{u} n ≫ (sumToLimit.{u} ≫ m) :=
      Category.assoc _ _ _
    have e₃ : sumInto.{u} n ≫ (sumToLimit.{u} ≫ m) = sumInto.{u} n ≫ s.π :=
      congrArg (fun f : sumStages.{u} ⟶ s.pt => sumInto.{u} n ≫ f) hm'
    have e₄ : into.{u} n ≫ (limitCoconeIsColimit.{u}).desc (quotientCocone.{u} s) = sumInto.{u} n ≫ s.π :=
      (limitCoconeIsColimit.{u}).fac (quotientCocone.{u} s) n
    exact e₁.trans (e₂.trans (e₃.trans e₄.symm))

private def limitIso : cokernel subtraction.{u} ≅ X.{u} :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel subtraction.{u}) sumToLimitIsCokernel.{u}

private abbrev P : Complex.{u} := CochainComplex.mappingCone subtraction.{u}

private lemma P_Kprojective : (P.{u}).IsKProjective := by
  let prop := (HomotopyCategory.subcategoryAcyclic (ModuleCat.{u} (A.{u}))).leftOrthogonal
  rw [CochainComplex.isKProjective_iff_leftOrthogonal]
  have hsum := (CochainComplex.isKProjective_iff_leftOrthogonal sumStages.{u}).mp sum_Kprojective.{u}
  exact ObjectProperty.ext_of_isTriangulatedClosed₃ prop
    (CochainComplex.mappingCone.triangleh subtraction.{u})
    (HomotopyCategory.mappingCone_triangleh_distinguished subtraction.{u}) hsum hsum

private def replacement : P.{u} ⟶ X.{u} :=
  CochainComplex.mappingCone.descShortComplex (ShortComplex.cokernelSequence subtraction.{u}) ≫
    (limitIso.{u}).hom

private lemma replacement_quasiIso : QuasiIso replacement.{u} := by
  have hs : (ShortComplex.cokernelSequence subtraction.{u}).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := inferInstanceAs (Mono subtraction.{u})
      epi_g := inferInstance }
  let g : P.{u} ⟶ cokernel subtraction.{u} :=
    CochainComplex.mappingCone.descShortComplex (ShortComplex.cokernelSequence subtraction.{u})
  have hg : QuasiIso g := CochainComplex.mappingCone.quasiIso_descShortComplex hs
  let j : cokernel subtraction.{u} ⟶ X.{u} := (limitIso.{u}).hom
  have hj : IsIso j := inferInstanceAs (IsIso (limitIso.{u}).hom)
  change QuasiIso (g ≫ j)
  exact quasiIso_comp g j

/- Each transition vanishes over the residue field. Extension of scalars commutes
   with direct sums and mapping cones, so the telescope becomes acyclic. -/
private abbrev k := IsLocalRing.ResidueField (A.{u})

private abbrev residueModules : ModuleCat.{u} (A.{u}) ⥤ ModuleCat.{u} k.{u} :=
  ModuleCat.extendScalars (IsLocalRing.residue (A.{u}))

private instance : (residueModules.{u}).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    let kA := (ModuleCat.restrictScalars (IsLocalRing.residue (A.{u}))).obj (ModuleCat.of k.{u} k.{u})
    let unit : kA := (1 : k.{u})
    change TensorProduct.tmul (A.{u}) unit ((f + g) x) =
      TensorProduct.tmul (A.{u}) unit (f x) + TensorProduct.tmul (A.{u}) unit (g x)
    simp [TensorProduct.tmul_add]

private abbrev residueComplexes := (residueModules.{u}).mapHomologicalComplex (ComplexShape.up ℤ)

private def coordinateInclude (n : ℕ) (q : ℤ) : Term.{u} n q →ₗ[(A.{u})] Term.{u} (n + 1) q :=
  Finsupp.lsum (A.{u}) fun a => Finsupp.lsingle (includeConfiguration a)

private lemma transition_smul (n : ℕ) (q : ℤ) (x : Term.{u} n q) :
    transitionTerm.{u} n q x = variableMonomial.{u} n • coordinateInclude.{u} n q x := by
  have he : transitionTerm.{u} n q = variableMonomial.{u} n • coordinateInclude.{u} n q := by
    apply Finsupp.lhom_ext
    intro a r
    rw [transitionTerm_single.{u}, LinearMap.smul_apply, coordinateInclude, Finsupp.lsum_single]
    exact (Finsupp.smul_single (variableMonomial.{u} n) (includeConfiguration a) r).symm
  exact DFunLike.congr_fun he x

private lemma residue_transition (n : ℕ) : (residueComplexes.{u}).map (transition.{u} n) = 0 := by
  ext q : 1
  change (residueModules.{u}).map ((transition.{u} n).f q) = 0
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let kA := (ModuleCat.restrictScalars (IsLocalRing.residue (A.{u}))).obj (ModuleCat.of k.{u} k.{u})
  let unit : kA := (1 : k.{u})
  change TensorProduct.tmul (A.{u}) unit (transitionTerm.{u} n q x) = 0
  rw [transition_smul.{u} n q, ← TensorProduct.smul_tmul]
  have he : variableMonomial.{u} n • unit = (0 : kA) := by
    change IsLocalRing.residue (A.{u}) (variableMonomial.{u} n) * (1 : k.{u}) = 0
    rw [residue_var.{u}, zero_mul]
  rw [he, TensorProduct.zero_tmul]

private lemma residue_shift : (residueComplexes.{u}).map shiftStages.{u} = 0 := by
  have : PreservesColimitsOfShape (Discrete ℕ) residueComplexes.{u} := by
    apply HomologicalComplex.preservesColimitsOfShape_of_eval
    intro q
    change PreservesColimitsOfShape (Discrete ℕ)
      (HomologicalComplex.eval (ModuleCat.{u} (A.{u})) (ComplexShape.up ℤ) q ⋙ residueModules.{u})
    infer_instance
  have he := isColimitOfPreserves residueComplexes.{u} sumCoconeIsColimit.{u}
  apply he.hom_ext
  intro ⟨n⟩
  change (residueComplexes.{u}).map (sumInto.{u} n) ≫ (residueComplexes.{u}).map shiftStages.{u} =
    (residueComplexes.{u}).map (sumInto.{u} n) ≫ 0
  rw [← Functor.map_comp, sumInto_shift.{u}, Functor.map_comp, residue_transition.{u}, zero_comp, comp_zero]

private lemma residue_subtraction :
    (residueComplexes.{u}).map subtraction.{u} = 𝟙 ((residueComplexes.{u}).obj sumStages.{u}) := by
  rw [subtraction, Functor.map_sub, residue_shift.{u}, sub_zero]
  exact (residueComplexes.{u}).map_id sumStages.{u}

private lemma identityCone_acyclic (Y : CochainComplex (ModuleCat.{u} k.{u}) ℤ) :
    (CochainComplex.mappingCone (𝟙 Y)).Acyclic := by
  have hs : (ShortComplex.cokernelSequence (𝟙 Y)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := inferInstanceAs (Mono (𝟙 Y))
      epi_g := inferInstance }
  let f := CochainComplex.mappingCone.descShortComplex (ShortComplex.cokernelSequence (𝟙 Y))
  have hf : QuasiIso f := CochainComplex.mappingCone.quasiIso_descShortComplex hs
  intro n
  apply (exactAt_iff_of_quasiIsoAt f n).mpr
  exact HomologicalComplex.acyclic_of_isZero _ (isZero_cokernel_of_epi (𝟙 Y)) n

private lemma P_residue_acyclic : ((residueComplexes.{u}).obj P.{u}).Acyclic := by
  have e := CochainComplex.mappingCone.mapHomologicalComplexIso subtraction.{u} residueModules.{u}
  have h : (CochainComplex.mappingCone ((residueComplexes.{u}).map subtraction.{u})).Acyclic := by
    rw [residue_subtraction.{u}]
    exact identityCone_acyclic.{u} _
  intro n
  exact (h n).of_iso e.symm

private lemma X_derived_residue_acyclic : DerivedResidueAcyclic (A.{u}) X.{u} :=
  ⟨P.{u}, replacement.{u}, P_Kprojective.{u}, replacement_quasiIso.{u}, P_residue_acyclic.{u}⟩

private lemma counterexample : ¬ (type_of% @OMA.S_mo_396154.main.{u}) := by
  intro h
  exact X_not_acyclic.{u} (h (A.{u}) (X.{u}) X_finite.{u} X_derived_residue_acyclic.{u})

end OMA.S_mo_396154

open OMA.S_mo_396154 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396154.main) :=
  counterexample
