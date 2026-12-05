import OMAStatements.S_mo_403908
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Chain
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# A locally finite linear group that fails uniform exactness

In GL₄ over the algebraic closure of the field of two elements, averaging
over finite subgroups and applying the layer-cake identity would turn a bound
for exactness witnesses into a uniform bound for four-generator Følner sets.
These bounded sets transfer to an ultrapower. Specializing four polynomial
transvections yields two elements that freely generate a subgroup there,
contradicting the four simultaneous Følner inequalities.

For related results see Isaac Goldbring, *A non-uniformly inner amenable
group*, Lemma 2.6, and Narutaka Ozawa, *Uniform amenability at infinity*,
Corollary C. The free-group boundary estimate also appears in the proof
submitted for MO-97728 (PR #172280).
-/

section

namespace UniformExpansion

open scoped Classical

private def other (w : FreeGroup Bool) : Bool :=
  match w.toWord with
  | [] => false
  | (a, _) :: _ => !a

private def letter (p : Bool × Bool) : FreeGroup Bool := FreeGroup.mk [p]

private theorem prepend (w : FreeGroup Bool) (b : Bool) :
    (letter (other w, b) * w).toWord = (other w, b) :: w.toWord := by
  rw [FreeGroup.toWord_mul, letter, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
  simp only [List.singleton_append, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  cases h : w.toWord with
  | nil => rfl
  | cons p l =>
    rcases p with ⟨a, c⟩
    cases a <;> simp [other, h]

/-- Equivariant free coordinates obtained by choosing one point in each right coset. -/
private theorem free_coordinates {G : Type} [Group G] (f : FreeGroup Bool →* G)
    (hf : Function.Injective f) :
    ∃ u : G → FreeGroup Bool, ∀ g x, u (f g * x) = g * u x := by
  classical
  let q : G → Quotient (QuotientGroup.rightRel f.range) := Quotient.mk _
  have hmem (x : G) : x * (q x).out⁻¹ ∈ f.range :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq (q x)))
  let u (x : G) : FreeGroup Bool := (hmem x).choose
  have hu (x : G) : f (u x) = x * (q x).out⁻¹ := (hmem x).choose_spec
  have hq (g : FreeGroup Bool) (x : G) : q (f g * x) = q x := by
    symm
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simp [mul_assoc]
  refine ⟨u, fun g x => hf ?_⟩
  rw [hu, hq, map_mul, hu, mul_assoc]

/-- Four free translations cannot have arbitrarily small boundary on one finite set.
The reduced-word expansion in each right coset is adapted from the checked
proof of MO-97728 (PR #172280). -/
theorem incompatible {G : Type} [Group G] (f : FreeGroup Bool →* G)
    (hf : Function.Injective f) (F : Finset G)
    (hbound : ∀ p : Bool × Bool,
      (((F.image (fun x => f (FreeGroup.mk [p]) * x)) \ F).card : ℝ) < (1/4 : ℝ) * F.card) :
    False := by
  classical
  obtain ⟨u, hu⟩ := free_coordinates f hf
  let color (x : G) (b : Bool) := (other (u x), b)
  let shift (p : Bool × Bool) := f (letter p)
  let e (z : Bool × G) := shift (color z.2 z.1) * z.2
  have he (b : Bool) (x : G) : (u (e (b,x))).toWord = color x b :: (u x).toWord :=
    (congrArg FreeGroup.toWord (hu (letter (color x b)) x)).trans (prepend _ _)
  have hinj : Function.Injective e := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have hh := congrArg (fun t => (u t).toWord) h
    change (u (e (a,x))).toWord = (u (e (b,y))).toWord at hh
    rw [he, he, List.cons.injEq] at hh
    have hcol := hh.1
    have hab : a = b := congrArg Prod.snd hcol
    change shift (color x a) * x = shift (color y b) * y at h
    rw [hcol] at h
    exact Prod.ext hab (mul_left_cancel h)
  let extra (p : Bool × Bool) := F.image (fun x => shift p * x) \ F
  let all := F ∪ Finset.univ.biUnion extra
  have hb (p : Bool × Bool) : ((extra p).card : ℝ) < (1/4:ℝ) * F.card := by
    exact hbound p
  have lower : 2 * F.card ≤ all.card := by
    have hmaps : Set.MapsTo e (((Finset.univ : Finset Bool) ×ˢ F : Finset (Bool × G)) : Set _) all := by
      rintro ⟨b,x⟩ hx
      have hxF := (Finset.mem_product.mp hx).2
      by_cases h : e (b,x) ∈ F
      · exact Finset.mem_union_left _ h
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨color x b, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨?_, h⟩⟩)
        exact Finset.mem_image_of_mem _ hxF
    simpa only [Finset.card_product, Finset.card_univ, Fintype.card_bool] using
      Finset.card_le_card_of_injOn e hmaps hinj.injOn
  have upper : all.card ≤ F.card + ∑ p, (extra p).card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hsum : (∑ p, ((extra p).card : ℝ)) < ∑ _p : Bool × Bool, (1/4:ℝ) * F.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => hb p)
  have hn : (2:ℝ) * F.card ≤ F.card + ∑ p, ((extra p).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast lower.trans upper
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

end UniformExpansion

end

section

namespace OMA.S_mo_403908

private def firstPort : Bool × Bool → Fin 4
  | (false, true) => 0
  | (false, false) => 1
  | (true, true) => 2
  | (true, false) => 3

private def lastPort (a : Bool × Bool) : Fin 4 := firstPort (a.1, !a.2)

private theorem distinctPorts (a : Bool × Bool) : firstPort a ≠ lastPort a := by
  obtain ⟨g,s⟩ := a
  cases g <;> cases s <;> decide

private theorem distinctAcross (a b : Bool × Bool) (h : a.1 = b.1 → a.2 = b.2) :
    lastPort a ≠ firstPort b := by
  obtain ⟨g,s⟩ := a
  obtain ⟨k,t⟩ := b
  cases g <;> cases k <;> cases s <;> cases t <;> simp_all [firstPort, lastPort]

/-- Replace each signed generator by two involutions, reversing their order for an inverse. -/
private def expand : List (Bool × Bool) → List (Fin 4)
  | [] => []
  | a :: w => firstPort a :: lastPort a :: expand w

private theorem expand_chain (w : List (Bool × Bool)) (hw : FreeGroup.IsReduced w) :
    (expand w).IsChain (· ≠ ·) := by
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    cases w with
    | nil => exact List.isChain_pair.mpr (distinctPorts a)
    | cons b l =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hw
      exact List.isChain_cons_cons.mpr ⟨distinctPorts a,
        List.isChain_cons_cons.mpr ⟨distinctAcross a b hab, ih ht⟩⟩

variable {G : Type*} [Group G]

def wordGenerator (j : Fin 4 → G) (b : Bool) : G :=
  if b then j 2 * j 3 else j 0 * j 1

/-- The homomorphism given by the two disjoint pairs of involutions. -/
def freeLift (j : Fin 4 → G) : FreeGroup Bool →* G := FreeGroup.lift (wordGenerator j)

@[simp] theorem freeLift_false (j : Fin 4 → G) :
    freeLift j (FreeGroup.of false) = j 0 * j 1 := by simp [freeLift, wordGenerator]

@[simp] theorem freeLift_true (j : Fin 4 → G) :
    freeLift j (FreeGroup.of true) = j 2 * j 3 := by simp [freeLift, wordGenerator]

private theorem evalSigned (j : Fin 4 → G) (hj : ∀ i, (j i)⁻¹ = j i) (a : Bool × Bool) :
    (cond a.2 (wordGenerator j a.1) (wordGenerator j a.1)⁻¹) = j (firstPort a) * j (lastPort a) := by
  obtain ⟨b,s⟩ := a
  cases b <;> cases s <;> simp [wordGenerator, firstPort, lastPort, hj]

private theorem freeLift_mk_word (j : Fin 4 → G) (hj : ∀ i, (j i)⁻¹ = j i)
    (w : List (Bool × Bool)) : freeLift j (FreeGroup.mk w) = ((expand w).map j).prod := by
  rw [freeLift, FreeGroup.lift_mk]
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [expand, List.map_cons, List.prod_cons]
    rw [ih, evalSigned j hj, mul_assoc]

/-- Every nontrivial reduced word in the two generators gives a nontrivial reduced word
in the four involutions. -/
theorem freeLift_injective (j : Fin 4 → G) (hj : ∀ i, (j i)⁻¹ = j i)
    (hfree : ∀ w : List (Fin 4), w ≠ [] → w.IsChain (· ≠ ·) → (w.map j).prod ≠ 1) :
    Function.Injective (freeLift j) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  by_contra h
  have hn : (expand x.toWord) ≠ [] := by
    have hne : x.toWord ≠ [] := fun he => h (FreeGroup.toWord_injective (he.trans FreeGroup.toWord_one.symm))
    cases he : x.toWord with
    | nil => exact (hne he).elim
    | cons a w => exact List.cons_ne_nil _ _
  apply hfree (expand x.toWord) hn (expand_chain _ FreeGroup.isReduced_toWord)
  rw [← freeLift_mk_word j hj, FreeGroup.mk_toWord, hx]

end OMA.S_mo_403908

end

section

namespace OMA.S_mo_403908

open Filter
variable {G : Type*} [Group G]

private theorem prod_germ_letters (l : Filter ℕ) (j : Fin 4 → ℕ → G) (w : List (Fin 4)) :
    (w.map (fun i => (Germ.ofFun (j i) : Germ l G))).prod =
      Germ.ofFun (fun n => (w.map (fun i => j i n)).prod) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.map_cons, List.prod_cons, ih]; rfl

/-- Eventual absence of each reduced relation gives an embedded free group in the ultrapower. -/
theorem freeLift_germs_injective (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (j : Fin 4 → ℕ → G) (hj : ∀ i n, (j i n)⁻¹ = j i n)
    (hfree : ∀ w : List (Fin 4), w ≠ [] → w.IsChain (· ≠ ·) →
      ∀ᶠ n in atTop, (w.map (fun i => j i n)).prod ≠ 1) :
    Function.Injective (freeLift (fun i => (Germ.ofFun (j i) : Germ (U : Filter ℕ) G))) := by
  apply freeLift_injective
  · intro i
    change Germ.ofFun (fun n => (j i n)⁻¹) = (Germ.ofFun (j i) : Germ (U : Filter ℕ) G)
    exact Germ.coe_eq.mpr (.of_forall (hj i))
  · intro w hw hc he
    rw [prod_germ_letters] at he
    have he' : ∀ᶠ n in U, (w.map (fun i => j i n)).prod = 1 := Germ.coe_eq.mp he
    obtain ⟨n, hnon, hone⟩ := (((hfree w hw hc).filter_mono hU).and he').exists
    exact hnon hone

/-- Evaluating any word in the germs is the germ of its coordinate evaluations. -/
theorem freeLift_germs_apply (l : Filter ℕ) (j : Fin 4 → ℕ → G) (g : FreeGroup Bool) :
    freeLift (fun i => (Germ.ofFun (j i) : Germ l G)) g =
      Germ.ofFun (fun n => freeLift (fun i => j i n) g) := by
  let coord : FreeGroup Bool →* (ℕ → G) :=
    { toFun := fun w n => freeLift (fun i => j i n) w
      map_one' := funext fun n => map_one (freeLift (fun i => j i n))
      map_mul' := fun x y => funext fun n => map_mul (freeLift (fun i => j i n)) x y }
  let φ := (Germ.coeMulHom (M := G) l).comp coord
  change FreeGroup.lift _ g = φ g
  symm
  apply FreeGroup.lift_unique
  intro b
  change Germ.ofFun (fun n => freeLift (fun i => j i n) (FreeGroup.of b)) =
    wordGenerator (fun i => (Germ.ofFun (j i) : Germ l G)) b
  cases b <;> simp only [freeLift_false, freeLift_true] <;> rfl

end OMA.S_mo_403908

end

section

namespace LinearExact

abbrev K := AlgebraicClosure (ZMod 2)

open Polynomial

/-- There are only finitely many roots of nonzero polynomials with a fixed degree bound. -/
theorem exists_param (n : ℕ) : ∃ t : K, ∀ p : Polynomial (ZMod 2),
    p ≠ 0 → p.natDegree ≤ n → aeval t p ≠ 0 := by
  classical
  let P := degreeLT (ZMod 2) (n + 1)
  let : Fintype P := Fintype.ofEquiv _ (degreeLTEquiv (ZMod 2) (n + 1)).toEquiv.symm
  let roots : Finset K := Finset.univ.biUnion (fun p : P => (p.val.aroots K).toFinset)
  obtain ⟨t, ht⟩ := roots.exists_notMem
  refine ⟨t, fun p hp hd hzero => ht ?_⟩
  have hd' : p ∈ P := mem_degreeLT.mpr (p.degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd)))
  exact Finset.mem_biUnion.mpr ⟨⟨p,hd'⟩, Finset.mem_univ _,
    Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hp,hzero⟩)⟩

noncomputable def param (n : ℕ) : K := (exists_param n).choose

theorem param_spec {p : Polynomial (ZMod 2)} (n : ℕ) (hp : p ≠ 0) (hd : p.natDegree ≤ n) :
    aeval (param n) p ≠ 0 := (exists_param n).choose_spec p hp hd

/-- A finite family of invertible matrices over the algebraic closure of a finite field lies in
the image of the general linear group of a single finite subfield. -/
theorem finite_group_for {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type} [Finite α]
    (g : α → Matrix.GeneralLinearGroup ι K) :
    ∃ H : Subgroup (Matrix.GeneralLinearGroup ι K), Finite H ∧ ∀ a, g a ∈ H := by
  classical
  let entry (u : α × ι × ι) : K := g u.1 u.2.1 u.2.2
  let S := Set.range entry
  let E := IntermediateField.adjoin (ZMod 2) S
  have : Finite S := (Set.finite_range entry).to_subtype
  have : FiniteDimensional (ZMod 2) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : Finite E := Module.finite_of_finite (ZMod 2)
  let embed := Matrix.GeneralLinearGroup.map (n := ι) E.val.toRingHom
  refine ⟨embed.range, Finite.of_surjective _ embed.rangeRestrict_surjective, fun a => ?_⟩
  let M : Matrix ι ι E := fun i j =>
    ⟨g a i j, IntermediateField.subset_adjoin _ _ ⟨(a,i,j),rfl⟩⟩
  have hM : M.map E.val = (g a).val := rfl
  have hd : M.det ≠ 0 := by
    intro h
    apply (g a).det_ne_zero
    rw [← hM]
    exact (E.val.map_det M).symm.trans ((congrArg E.val h).trans (map_zero E.val))
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hd, Matrix.GeneralLinearGroup.ext fun _ _ => rfl⟩

end LinearExact

end

section

namespace LinearExact

abbrev GL4 := Matrix.GeneralLinearGroup (Fin 4) K
noncomputable abbrev Top4 := (⊤ : Subgroup GL4)

noncomputable def topLift : GL4 →* Top4 := Subgroup.topEquiv.symm.toMonoidHom

theorem topLift_injective : Function.Injective topLift := Subgroup.topEquiv.symm.injective

theorem top_finite_group_for {α : Type} [Finite α] (g : α → Top4) :
    ∃ H : Subgroup Top4, Finite H ∧ ∀ a, g a ∈ H := by
  obtain ⟨H,hH,hg⟩ := finite_group_for (fun a => (g a).val)
  let J := H.comap Top4.subtype
  let f (j : J) : H := ⟨j.val.val,j.property⟩
  refine ⟨J, Finite.of_injective f ?_, hg⟩
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun q : H => q.val) h))

theorem map_prod_ne_one {α : Type} (g : α → GL4) (w : List α)
    (h : (w.map g).prod ≠ 1) : (w.map (fun a => topLift (g a))).prod ≠ 1 := by
  intro hn
  apply h
  apply topLift_injective
  simpa only [map_list_prod, List.map_map, Function.comp_def, map_one] using hn

end LinearExact

end

section

noncomputable section

namespace UniformWords

open Polynomial Matrix

abbrev M (R : Type*) := Matrix (Fin 4) (Fin 4) R
abbrev F := ZMod 2
abbrev P := Polynomial F

def rank (i j : Fin 4) : M F := fun r c => if r = i ∧ c ≠ j then 1 else 0

theorem rank_mul (i j k l : Fin 4) :
    rank i j * rank k l = if j = k then 0 else rank i l := by
  classical
  ext r c
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · by_cases h : j = k <;> by_cases hr : r = i <;> by_cases hc : c = l <;>
      simp [rank, h, Ne.symm, hr, hc]
  · intro q _ hq
    simp [rank, hq]
  · simp

theorem rank_ne_zero (i j : Fin 4) : rank i j ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_ne j
  intro h
  have he := congrArg (fun A : M F => A i c) h
  simp [rank, hc] at he

def generator (i : Fin 4) : M P := 1 + (X : P) • (rank i i).map C
def word (w : List (Fin 4)) : M P := (w.map generator).prod

private theorem poly_gen (i : Fin 4) :
    matPolyEquiv (generator i) = 1 + X * C (rank i i) := by
  simp [generator, matPolyEquiv_map_smul]

private theorem poly_gen_deg (i : Fin 4) : (matPolyEquiv (generator i)).natDegree ≤ 1 := by
  rw [poly_gen]
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_mul_le ..).trans (by simp)

private theorem poly_gen_coeff (i : Fin 4) : (matPolyEquiv (generator i)).coeff 1 = rank i i := by
  rw [poly_gen]
  simp [coeff_one]

private theorem word_deg (w : List (Fin 4)) : (matPolyEquiv (word w)).natDegree ≤ w.length := by
  induction w with
  | nil => simp [word]
  | cons a l ih =>
    change (matPolyEquiv (generator a * word l)).natDegree ≤ l.length + 1
    rw [map_mul]
    exact (natDegree_mul_le ..).trans (by have := poly_gen_deg a; omega)

private theorem word_coeff (i : Fin 4) (w : List (Fin 4))
    (hc : (i :: w).IsChain (· ≠ ·)) :
    ∃ j, (matPolyEquiv (word (i :: w))).coeff (i :: w).length = rank i j := by
  induction w generalizing i with
  | nil => exact ⟨i, by simpa [word] using poly_gen_coeff i⟩
  | cons a w ih =>
    obtain ⟨hia, hrest⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨j, hj⟩ := ih a hrest
    refine ⟨j, ?_⟩
    change (matPolyEquiv (generator i * word (a :: w))).coeff ((a :: w).length + 1) = _
    rw [map_mul, Nat.add_comm, coeff_mul_add_eq_of_natDegree_le (poly_gen_deg i) (word_deg _),
      poly_gen_coeff, hj, rank_mul, if_neg hia]

theorem word_ne_one (w : List (Fin 4)) (hne : w ≠ []) (hc : w.IsChain (· ≠ ·)) :
    word w ≠ 1 := by
  obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨j,hj⟩ := word_coeff i t hc
  intro h
  rw [h, map_one] at hj
  exact rank_ne_zero i j (by simpa [coeff_one] using hj.symm)

theorem word_detected (w : List (Fin 4)) (hne : w ≠ []) (hc : w.IsChain (· ≠ ·)) :
    ∃ i j, (word w - 1) i j ≠ 0 := by
  by_contra! h
  apply word_ne_one w hne hc
  exact Matrix.ext (fun i j => sub_eq_zero.mp (h i j))

theorem generator_sq (i : Fin 4) : generator i * generator i = 1 := by
  let B : M P := (rank i i).map C
  have hB : B * B = 0 := by
    change (C : F →+* P).mapMatrix (rank i i) * (C : F →+* P).mapMatrix (rank i i) = 0
    rw [← map_mul, rank_mul, if_pos rfl, map_zero]
  let A : M P := (X : P) • B
  have hA : A * A = 0 := by
    change (X : P) • B * ((X : P) • B) = 0
    rw [Matrix.smul_mul, Matrix.mul_smul, hB, smul_zero, smul_zero]
  have htwo : A + A = 0 := Matrix.ext (fun r c => CharTwo.add_self_eq_zero (A r c))
  change (1+A)*(1+A)=1
  simp only [add_mul, mul_add, one_mul, mul_one, hA, add_zero]
  rw [add_assoc, htwo, add_zero]

variable {K : Type*} [Field K] [Algebra F K]

def genGL (t : K) (i : Fin 4) : Matrix.GeneralLinearGroup (Fin 4) K where
  val := (aeval t).toRingHom.mapMatrix (generator i)
  inv := (aeval t).toRingHom.mapMatrix (generator i)
  val_inv := by rw [← map_mul, generator_sq, map_one]
  inv_val := by rw [← map_mul, generator_sq, map_one]

theorem genGL_mul_self (t : K) (i : Fin 4) : genGL t i * genGL t i = 1 := by
  apply Units.ext
  exact (genGL t i).val_inv

theorem wordGL_val (t : K) (w : List (Fin 4)) :
    ((w.map (genGL t)).prod : M K) = (aeval t).toRingHom.mapMatrix (word w) := by
  induction w with
  | nil => simp [word]
  | cons a w ih =>
    change ((genGL t a : M K) * ((w.map (genGL t)).prod : M K)) =
      (aeval t).toRingHom.mapMatrix (generator a * word w)
    rw [map_mul, ih]
    rfl

theorem wordGL_ne_one_of_eval (w : List (Fin 4)) (i j : Fin 4) (t : K)
    (h : aeval t ((word w - 1) i j) ≠ 0) : (w.map (genGL t)).prod ≠ 1 := by
  intro he
  have hem := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 4) K => (A : M K)) he
  change ((w.map (genGL t)).prod : M K) = 1 at hem
  rw [wordGL_val] at hem
  have hz : (aeval t).toRingHom.mapMatrix (word w - 1) = 0 := by
    rw [map_sub, hem, map_one, sub_self]
  exact h (congrArg (fun A : M K => A i j) hz)

end UniformWords

end

end

section

namespace UniformWords

theorem eventually_word_ne_one (w : List (Fin 4)) (hne : w ≠ [])
    (hc : w.IsChain (· ≠ ·)) :
    ∀ᶠ n in Filter.atTop, (w.map (genGL (LinearExact.param n))).prod ≠ 1 := by
  obtain ⟨i, j, hp⟩ := word_detected w hne hc
  refine Filter.eventually_atTop.2 ⟨((word w - 1) i j).natDegree, fun n hn => ?_⟩
  exact wordGL_ne_one_of_eval w i j _ (LinearExact.param_spec n hp hn)

end UniformWords

end

section

namespace OMA.S_mo_403908

open scoped Classical

/-- Averaging over a finite subgroup preserves the common support and its error bound. -/
theorem average_weights {G : Type} [Group G] (H : Subgroup G) [Fintype H]
    {E F : Finset G} {ε : ℝ} (hE : ∀ s ∈ E, s ∈ H) (hw : AdmitsWeights E F ε) :
    ∃ μ : G → ℝ, (∀ y, 0 ≤ μ y) ∧ (∀ y, y ∉ F → μ y = 0) ∧
      (∑ y ∈ F, μ y) = 1 ∧ ∀ s ∈ E,
        (∑ y ∈ F ∪ F.image (fun z => s * z), |μ (s⁻¹ * y) - μ y|) ≤ ε := by
  classical
  obtain ⟨η, hpos, hsupp, htotal, herr⟩ := hw
  let d : ℝ := Fintype.card H
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let μ : G → ℝ := fun y => (∑ x : H, η x y) / d
  refine ⟨μ, fun y => div_nonneg (Finset.sum_nonneg fun x _ => hpos x y) hd.le, ?_, ?_, ?_⟩
  · intro y hy
    simp [μ, hsupp _ _ hy]
  · change ∑ y ∈ F, (∑ x : H, η x y) / d = 1
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [htotal, d, hd.ne']
  · intro s hs
    let t : H := ⟨s, hE s hs⟩
    let T := F ∪ F.image (fun z => s * z)
    have hshift (y : G) : (∑ x : H, η (s * x) y) = ∑ x : H, η x y :=
      (Equiv.mulLeft t).bijective.sum_comp (fun x : H => η x y)
    have hpoint (y : G) :
        |μ (s⁻¹ * y) - μ y| ≤ (∑ x : H, |η x (s⁻¹ * y) - η (s * x) y|) / d := by
      dsimp only [μ]
      rw [← hshift y, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hd]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hd.le
    calc
      ∑ y ∈ T, |μ (s⁻¹ * y) - μ y| ≤
          ∑ y ∈ T, (∑ x : H, |η x (s⁻¹ * y) - η (s * x) y|) / d :=
        Finset.sum_le_sum fun y _ => hpoint y
      _ = (∑ x : H, ∑ y ∈ T, |η x (s⁻¹ * y) - η (s * x) y|) / d := by
        rw [← Finset.sum_div, Finset.sum_comm]
      _ ≤ (∑ _x : H, ε) / d := div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun x _ => herr s hs x) hd.le
      _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        apply (div_eq_iff hd.ne').2
        exact mul_comm d ε

end OMA.S_mo_403908

end

section

namespace UniformLinear

open MeasureTheory
open scoped Classical

private noncomputable def strip (a b : ℝ) : ℝ → ℝ :=
  (Set.Ico a b).indicator (fun _ => 1)

private lemma strip_integrable (a b : ℝ) : Integrable (strip a b) := by
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact integrableOn_const (by simp [Real.volume_Ico])

private lemma strip_integral (a b : ℝ) : ∫ t, strip a b t = max (b-a) 0 := by
  simp [strip, integral_indicator_const, Real.volume_real_Ico]

private lemma sum_strip {X : Type*} (S : Finset X) (a b : X → ℝ) (t : ℝ) :
    (∑ y ∈ S, strip (a y) (b y) t) =
      ((S.filter (fun y => t ∈ Set.Ico (a y) (b y))).card : ℝ) := by
  classical
  simp only [strip, Set.indicator_apply, Finset.sum_boole]

/-- A level of a finitely supported probability has small one-sided boundary
simultaneously for all four prescribed translations. -/
theorem finite_coarea {G : Type} [Group G] (E F : Finset G) (w : G → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hsupp : ∀ y ∉ F, w y = 0)
    (hmass : (∑ y ∈ F, w y) = 1) (hE : E.card ≤ 4)
    (herr : ∀ s ∈ E,
      (∑ y ∈ F ∪ F.image (fun z => s * z), |w (s⁻¹ * y) - w y|) ≤ 1/64) :
    ∃ B ⊆ F, B.Nonempty ∧ ∀ s ∈ E,
      ((B.image (fun z => s * z) \ B).card : ℝ) < (1/4:ℝ) * B.card := by
  classical
  let level (t : ℝ) := F.filter fun y => t ∈ Set.Ico 0 (w y)
  let mass (t : ℝ) := ∑ y ∈ F, strip 0 (w y) t
  let dom (s : G) := F ∪ F.image (fun z => s*z)
  let cost (s : G) (t : ℝ) := ∑ y ∈ dom s, strip (w y) (w (s⁻¹*y)) t
  have hlevel (t : ℝ) : mass t = ((level t).card : ℝ) :=
    sum_strip F (fun _ => 0) w t
  have hcross (s : G) (t : ℝ) :
      (((level t).image (fun z => s*z) \ level t).card : ℝ) ≤ cost s t := by
    dsimp only [cost]
    rw [sum_strip]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyim, hyout⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyim
    have hzF := (Finset.mem_filter.mp hz).1
    obtain ⟨ht, htz⟩ := (Finset.mem_filter.mp hz).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hzF), ?_, by simpa using htz⟩
    by_cases hyF : s*z ∈ F
    · by_contra! hh
      exact hyout (Finset.mem_filter.mpr ⟨hyF, ht, hh⟩)
    · simpa [hsupp _ hyF] using ht
  have cost_pos (s : G) (t : ℝ) : 0 ≤ cost s t := (Nat.cast_nonneg _).trans (hcross s t)
  have int_mass : Integrable mass := integrable_finsetSum F (fun y _ => strip_integrable 0 (w y))
  have int_cost (s : G) : Integrable (cost s) :=
    integrable_finsetSum (dom s) (fun y _ => strip_integrable (w y) (w (s⁻¹ * y)))
  have total : ∫ t, mass t = 1 := by
    dsimp only [mass]
    rw [integral_finsetSum _ (fun y _ => strip_integrable 0 (w y))]
    simpa only [strip_integral, sub_zero, max_eq_left (hw _)] using hmass
  have bound (s : G) (hs : s ∈ E) : (∫ t, cost s t) ≤ 1/64 := by
    dsimp only [cost]
    rw [integral_finsetSum _ (fun y _ => strip_integrable (w y) (w (s⁻¹*y)))]
    apply le_trans _ (herr s hs)
    apply Finset.sum_le_sum
    intro y _
    rw [strip_integral]
    exact max_le (le_abs_self _) (abs_nonneg _)
  by_contra! hfail
  have bad (t : ℝ) : (1/4:ℝ)*mass t ≤ ∑ s ∈ E, cost s t := by
    rw [hlevel]
    by_cases hn : (level t).Nonempty
    · obtain ⟨s, hs, h⟩ := hfail (level t) (Finset.filter_subset _ _) hn
      exact (h.trans (hcross s t)).trans (Finset.single_le_sum (fun a _ => cost_pos a t) hs)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simpa using Finset.sum_nonneg (fun s (_ : s ∈ E) => cost_pos s t)
  have hi := integral_mono (int_mass.const_mul (1/4)) (integrable_finsetSum E (fun s _ => int_cost s)) bad
  rw [integral_const_mul, total, mul_one, integral_finsetSum E (fun s _ => int_cost s)] at hi
  have hsum := Finset.sum_le_sum bound
  have hcard : (E.card : ℝ) ≤ 4 := by exact_mod_cast hE
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

end UniformLinear

end

section

namespace MO403908

open Filter
open scoped Classical

/-- The one-sided boundary consists of the elements of `gF` outside `F`. -/
noncomputable def boundaryCard {G : Type*} [Group G] (g : G) (F : Finset G) : ℕ :=
  ((F.image (fun x => g * x)) \ F).card

private theorem boundary_image {G : Type*} [Group G] {d : ℕ} (g : G) (a : Fin d → G)
    (hinj : Function.Injective a) :
    boundaryCard g (Finset.univ.image a) =
      (Finset.univ.filter fun i : Fin d => ∀ j, g * a i ≠ a j).card := by
  let bad := Finset.univ.filter fun i : Fin d => ∀ j, g * a i ≠ a j
  have he : (Finset.univ.image a).image (fun x => g * x) \ Finset.univ.image a =
      bad.image (fun i => g * a i) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
      bad, Finset.mem_filter, not_exists]
    constructor
    · rintro ⟨⟨_, ⟨i, rfl⟩, rfl⟩, miss⟩
      exact ⟨i, fun j h => miss j h.symm, rfl⟩
    · rintro ⟨i, miss, rfl⟩
      exact ⟨⟨a i, ⟨i, rfl⟩, rfl⟩, fun j h => miss j h.symm⟩
  exact (congrArg Finset.card he).trans <|
    Finset.card_image_of_injective bad (fun i j h => hinj (mul_left_cancel h))

/-- Equality of two germs has the same truth value in almost every coordinate. -/
private theorem equality_profile {G : Type*} (U : Ultrafilter ℕ) (a b : ℕ → G) :
    ∀ᶠ n in U, ((Germ.ofFun a : Germ (U : Filter ℕ) G) = Germ.ofFun b ↔ a n = b n) := by
  by_cases h : (Germ.ofFun a : Germ (U : Filter ℕ) G) = Germ.ofFun b
  · exact (Germ.coe_eq.mp h).mono fun n hn => ⟨fun _ => hn, fun _ => h⟩
  · have hh : ∀ᶠ n in U, a n ≠ b n := Ultrafilter.eventually_not.mpr (fun he => h (Germ.coe_eq.mpr he))
    exact hh.mono fun n hn => ⟨fun he => (h he).elim, fun he => (hn he).elim⟩

/-- Bounded finite witnesses in a sequence of groups with common underlying `G` give an
actual finite witness in its ultrapower. Its size and all the boundary sizes are exactly
those of the coordinate witnesses on one member of the ultrafilter. -/
theorem transfer_profile {G I : Type*} [Group G] [Finite I] (U : Ultrafilter ℕ)
    (S : I → ℕ → G) (F : ℕ → Finset G) (N : ℕ) (hne : ∀ n, (F n).Nonempty)
    (hle : ∀ n, (F n).card ≤ N) :
    ∃ T : Finset (Germ (U : Filter ℕ) G), T.Nonempty ∧
      ∀ᶠ n in U, T.card = (F n).card ∧ ∀ j : I,
        boundaryCard (Germ.ofFun (S j)) T = boundaryCard (S j n) (F n) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : Fin (N+1), ∀ᶠ n in U, (F n).card = d.val := by
    by_contra h
    have miss (d : Fin (N+1)) : ∀ᶠ n in U, (F n).card ≠ d.val :=
      Ultrafilter.eventually_not.mpr fun hd => h ⟨d, hd⟩
    obtain ⟨n, hn⟩ := (eventually_all.mpr miss).exists
    exact hn ⟨(F n).card, Nat.lt_succ_of_le (hle n)⟩ rfl
  let row (n : ℕ) (i : Fin d.val) : G :=
    if h : (F n).card = d.val then ((Finset.equivFinOfCardEq h).symm i).val else 1
  have hrow (n : ℕ) (hn : (F n).card = d.val) :
      Function.Injective (row n) ∧ Finset.univ.image (row n) = F n := by
    let e := (Finset.equivFinOfCardEq hn).symm
    have he (i : Fin d.val) : row n i = (e i).val := dif_pos hn
    refine ⟨fun i j h => e.injective (Subtype.ext ((he i).symm.trans (h.trans (he j)))), ?_⟩
    ext x
    constructor
    · rintro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [he]
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (he i).trans (congrArg Subtype.val hi)⟩
  let a (i : Fin d.val) : Germ (U : Filter ℕ) G := Germ.ofFun fun n => row n i
  have hinj : Function.Injective a := by
    intro i j hij
    obtain ⟨n, hn, hxy⟩ := (hd.and (Germ.coe_eq.mp hij)).exists
    exact (hrow n hn).1 hxy
  let T := Finset.univ.image a
  have hcard : T.card = d.val := (Finset.card_image_of_injective _ hinj).trans (by simp)
  have hpos : 0 < d.val := by
    obtain ⟨n, hn⟩ := hd.exists
    rw [← hn]
    exact Finset.card_pos.mpr (hne n)
  have relations : ∀ᶠ n in U, ∀ j : I, ∀ i k : Fin d.val,
      (Germ.ofFun (S j) * a i = a k ↔ S j n * row n i = row n k) := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro k
    exact equality_profile U (fun n => S j n * row n i) (fun n => row n k)
  refine ⟨T, Finset.card_pos.mp (hcard.trans_gt hpos), ?_⟩
  filter_upwards [hd, relations] with n hn hrel
  refine ⟨hcard.trans hn.symm, ?_⟩
  intro j
  obtain ⟨hrowinj, hrowset⟩ := hrow n hn
  rw [← hrowset, boundary_image _ _ hrowinj]
  change boundaryCard _ (Finset.univ.image a) = _
  rw [boundary_image _ _ hinj]
  exact congrArg Finset.card (Finset.filter_congr fun i _ => forall_congr' fun k => not_congr (hrel j i k))

end MO403908

end

section

namespace MO403908

open OMA.S_mo_403908 Filter
open scoped Classical

/-- Uniform support bounds pass four simultaneous Følner tests to the ultrapower. -/
theorem uniform_germ_boundary {G : Type} [Group G] (hG : UniformlyExact G)
    (U : Ultrafilter ℕ) (S : Bool × Bool → ℕ → G)
    (hfin : ∀ n, ∃ H : Subgroup G, Finite H ∧ ∀ p, S p n ∈ H) :
    ∃ T : Finset (Germ (U : Filter ℕ) G), T.Nonempty ∧
      ∀ p, (boundaryCard (Germ.ofFun (S p)) T : ℝ) < (1/4 : ℝ) * T.card := by
  classical
  obtain ⟨bound, hu⟩ := hG
  let δ : ℝ := 1/64
  let N := (Finset.range 5).sup fun k => bound k δ
  have step (n : ℕ) : ∃ B : Finset G, B.Nonempty ∧ B.card ≤ N ∧
      ∀ p, (boundaryCard (S p n) B : ℝ) < (1/4 : ℝ) * B.card := by
    let E : Finset G := Finset.univ.image (fun p => S p n)
    have hE : E.card ≤ 4 := by
      apply Finset.card_image_le.trans
      decide
    obtain ⟨H, hHfin, hsub⟩ := hfin n
    let _ : Finite H := hHfin
    let _ : Fintype H := Fintype.ofFinite H
    have hEH : ∀ s ∈ E, s ∈ H := by
      intro s hs
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
      exact hsub p
    obtain ⟨F, hF, hw⟩ := hu E δ (by norm_num [δ])
    obtain ⟨μ, hμ, hsupp, htotal, herr⟩ := average_weights H hEH hw
    obtain ⟨B, hBF, hB, hbd⟩ := UniformLinear.finite_coarea E F μ hμ hsupp htotal hE herr
    have hbound : bound E.card δ ≤ N :=
      Finset.le_sup (f := fun k => bound k δ) (Finset.mem_range.mpr (by omega))
    exact ⟨B, hB, (Finset.card_le_card hBF).trans (hF.trans hbound),
      fun p => hbd (S p n) (Finset.mem_image_of_mem _ (Finset.mem_univ p))⟩
  choose B hne hsize hbd using step
  obtain ⟨T, hT, he⟩ := transfer_profile U S B N hne hsize
  obtain ⟨n, hcard, hb⟩ := he.exists
  refine ⟨T, hT, fun p => ?_⟩
  rw [hb p, hcard]
  exact hbd n p

end MO403908

end

section

open Filter OMA.S_mo_403908 LinearExact UniformWords

/-- The full linear group in dimension four over the algebraic closure of the field
with two elements yields a counterexample. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403908.main) := by
  classical
  intro hall
  have hexact : UniformlyExact Top4 := hall 4 K ⊤
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let j (i : Fin 4) (n : ℕ) : Top4 := topLift (genGL (param n) i)
  let f := freeLift (fun i => (Germ.ofFun (j i) : Germ (U : Filter ℕ) Top4))
  have hj (i : Fin 4) (n : ℕ) : (j i n)⁻¹ = j i n := by
    apply inv_eq_of_mul_eq_one_right
    change topLift _ * topLift _ = 1
    rw [← map_mul, genGL_mul_self, map_one]
  have hf : Function.Injective f := by
    apply freeLift_germs_injective U (Ultrafilter.of_le _) j hj
    intro w hne hc
    filter_upwards [eventually_word_ne_one w hne hc] with n hn
    exact map_prod_ne_one _ w hn
  let S (p : Bool × Bool) (n : ℕ) : Top4 := freeLift (fun i => j i n) (FreeGroup.mk [p])
  obtain ⟨T, _, hb⟩ := MO403908.uniform_germ_boundary hexact U S
    (fun n => top_finite_group_for (fun p => S p n))
  apply UniformExpansion.incompatible f hf T
  intro p
  have hword : f (FreeGroup.mk [p]) = Germ.ofFun (S p) :=
    freeLift_germs_apply _ j _
  rw [hword]
  exact hb p

end
