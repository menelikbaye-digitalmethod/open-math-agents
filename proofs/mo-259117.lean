import OMAStatements.S_mo_259117
import Mathlib.Algebra.Group.Torsion
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

namespace MO259117Proof

noncomputable section

open Classical

/-! ## Section 1: Divisible hull, UniqueSums, IsDomain, and Free Abelian Subgroups -/

section DivHull

variable {A : Type} [AddCommGroup A] [IsAddTorsionFree A]

lemma nsmul_eq_zero_iff_of_tf {n : ℕ} (hn : n ≠ 0) {a : A} : n • a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h0 : n • (0 : A) = 0 := nsmul_zero n
    exact IsAddTorsionFree.nsmul_right_injective hn (h.trans h0.symm)
  · intro h; rw [h, nsmul_zero]

def divHullSetoid (A : Type) [AddCommGroup A] [IsAddTorsionFree A] : Setoid (A × ℕ+) where
  r x y := (y.2 : ℕ) • x.1 = (x.2 : ℕ) • y.1
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {x y z} hxy hyz => by
        have h1 : (y.2 : ℕ) • ((z.2 : ℕ) • x.1) = (y.2 : ℕ) • ((x.2 : ℕ) • z.1) := by
          calc
            (y.2 : ℕ) • ((z.2 : ℕ) • x.1) = (z.2 : ℕ) • ((y.2 : ℕ) • x.1) := by
              rw [← mul_nsmul', ← mul_nsmul', mul_comm]
            _ = (z.2 : ℕ) • ((x.2 : ℕ) • y.1) := by rw [hxy]
            _ = (x.2 : ℕ) • ((z.2 : ℕ) • y.1) := by
              rw [← mul_nsmul', ← mul_nsmul', mul_comm]
            _ = (x.2 : ℕ) • ((y.2 : ℕ) • z.1) := by rw [hyz]
            _ = (y.2 : ℕ) • ((x.2 : ℕ) • z.1) := by
              rw [← mul_nsmul', ← mul_nsmul', mul_comm]
        exact IsAddTorsionFree.nsmul_right_injective y.2.pos.ne' h1 }

def DivHull (A : Type) [AddCommGroup A] [IsAddTorsionFree A] : Type :=
  Quotient (divHullSetoid A)

namespace DivHull

def mk (a : A) (d : ℕ+) : DivHull A := Quotient.mk (divHullSetoid A) (a, d)

lemma mk_eq {a₁ a₂ : A} {d₁ d₂ : ℕ+} :
    mk a₁ d₁ = mk a₂ d₂ ↔ (d₂ : ℕ) • a₁ = (d₁ : ℕ) • a₂ :=
  Quotient.eq (r := divHullSetoid A)

instance : Zero (DivHull A) := ⟨mk 0 1⟩

instance : Add (DivHull A) :=
  ⟨Quotient.lift₂ (fun x y => mk ((y.2 : ℕ) • x.1 + (x.2 : ℕ) • y.1) (x.2 * y.2))
    (fun x₁ y₁ x₂ y₂ hx hy => by
      rw [mk_eq]
      have hx' : (x₂.2 : ℕ) • x₁.1 = (x₁.2 : ℕ) • x₂.1 := hx
      have hy' : (y₂.2 : ℕ) • y₁.1 = (y₁.2 : ℕ) • y₂.1 := hy
      simp only [PNat.mul_coe, smul_add, ← mul_nsmul']
      congr 1
      · calc
          (x₂.2 * y₂.2 * y₁.2 : ℕ) • x₁.1 = ((y₂.2 * y₁.2) * x₂.2 : ℕ) • x₁.1 := by ring_nf
          _ = (y₂.2 * y₁.2 : ℕ) • ((x₂.2 : ℕ) • x₁.1) := by rw [mul_nsmul']
          _ = (y₂.2 * y₁.2 : ℕ) • ((x₁.2 : ℕ) • x₂.1) := by rw [hx']
          _ = (x₁.2 * y₁.2 * y₂.2 : ℕ) • x₂.1 := by rw [← mul_nsmul']; ring_nf
      · calc
          (x₂.2 * y₂.2 * x₁.2 : ℕ) • y₁.1 = ((x₂.2 * x₁.2) * y₂.2 : ℕ) • y₁.1 := by ring_nf
          _ = (x₂.2 * x₁.2 : ℕ) • ((y₂.2 : ℕ) • y₁.1) := by rw [mul_nsmul']
          _ = (x₂.2 * x₁.2 : ℕ) • ((y₁.2 : ℕ) • y₂.1) := by rw [hy']
          _ = (x₁.2 * y₁.2 * x₂.2 : ℕ) • y₂.1 := by rw [← mul_nsmul']; ring_nf)⟩

instance : Neg (DivHull A) :=
  ⟨Quotient.lift (fun x => mk (-x.1) x.2)
    (fun x₁ x₂ hx => by
      rw [mk_eq]
      have hx' : (x₂.2 : ℕ) • x₁.1 = (x₁.2 : ℕ) • x₂.1 := hx
      simp only [smul_neg, hx'])⟩

lemma mk_add_mk (a₁ a₂ : A) (d₁ d₂ : ℕ+) :
    mk a₁ d₁ + mk a₂ d₂ = mk ((d₂ : ℕ) • a₁ + (d₁ : ℕ) • a₂) (d₁ * d₂) := rfl

lemma neg_mk (a : A) (d : ℕ+) : -mk a d = mk (-a) d := rfl

instance : AddCommGroup (DivHull A) where
  add_assoc := fun x y z => by
    induction x using Quotient.ind with | _ x =>
    induction y using Quotient.ind with | _ y =>
    induction z using Quotient.ind with | _ z =>
    change mk _ _ = mk _ _
    rw [mk_eq]
    simp only [PNat.mul_coe, smul_add, ← mul_nsmul', add_assoc]
    congr 1
    · congr 1; ring
    · congr 1
      · congr 1; ring
      · congr 1; ring
  zero_add := fun x => by
    induction x using Quotient.ind with | _ x =>
    change mk _ _ = mk _ _
    rw [mk_eq]
    simp
  add_zero := fun x => by
    induction x using Quotient.ind with | _ x =>
    change mk _ _ = mk _ _
    rw [mk_eq]
    simp
  add_comm := fun x y => by
    induction x using Quotient.ind with | _ x =>
    induction y using Quotient.ind with | _ y =>
    change mk _ _ = mk _ _
    rw [mk_eq]
    simp only [PNat.mul_coe, smul_add, ← mul_nsmul']
    rw [add_comm]
    congr 1 <;> congr 1 <;> ring
  neg_add_cancel := fun x => by
    induction x using Quotient.ind with | _ x =>
    change mk _ _ = mk 0 1
    rw [mk_eq]
    simp [smul_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

private def qDen (q : ℚ) : ℕ+ := ⟨q.den, q.den_pos⟩

@[simp] private lemma qDen_coe (q : ℚ) : ((qDen q : ℕ+) : ℕ) = q.den := rfl

instance : SMul ℚ (DivHull A) :=
  ⟨fun q => Quotient.lift
    (fun x => mk (q.num • x.1) (qDen q * x.2))
    (fun x₁ x₂ hx => by
      rw [mk_eq]
      have hx₀ : (x₂.2 : ℕ) • x₁.1 = (x₁.2 : ℕ) • x₂.1 := hx
      have hx' : ((x₂.2 : ℕ) : ℤ) • x₁.1 = ((x₁.2 : ℕ) : ℤ) • x₂.1 := by
        simpa [natCast_zsmul] using hx₀
      change ((qDen q * x₂.2 : ℕ+) : ℕ) • (q.num • x₁.1) =
        ((qDen q * x₁.2 : ℕ+) : ℕ) • (q.num • x₂.1)
      simp only [PNat.mul_coe, qDen_coe]
      rw [← natCast_zsmul, ← natCast_zsmul, Nat.cast_mul, Nat.cast_mul, smul_smul, smul_smul]
      calc
        ((q.den : ℤ) * (x₂.2 : ℕ) * q.num) • x₁.1 =
            ((q.den : ℤ) * q.num) • (((x₂.2 : ℕ) : ℤ) • x₁.1) := by rw [smul_smul]; congr 1; ring
        _ = ((q.den : ℤ) * q.num) • (((x₁.2 : ℕ) : ℤ) • x₂.1) := by rw [hx']
        _ = ((q.den : ℤ) * (x₁.2 : ℕ) * q.num) • x₂.1 := by rw [smul_smul]; congr 1; ring)⟩

lemma qsmul_mk (q : ℚ) (a : A) (d : ℕ+) :
    q • mk a d = mk (q.num • a) (qDen q * d) := rfl

lemma smul_mk_eq {n : ℤ} {m : ℕ+} (a : A) (d : ℕ+) :
    ((n : ℚ) / (m : ℚ)) • mk a d = mk (n • a) (m * d) := by
  rw [qsmul_mk, mk_eq]
  set q : ℚ := (n : ℚ) / (m : ℚ)
  have hq : q.num * (m : ℤ) = n * (q.den : ℤ) := by
    have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.pos.ne'
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (n : ℚ) / (m : ℚ) := Rat.num_div_den q
    have h2 : (q.num : ℚ) * (m : ℚ) = (n : ℚ) * (q.den : ℚ) := by
      field_simp [hm, hd] at h1; linarith
    exact_mod_cast h2
  change ((m * d : ℕ+) : ℕ) • (q.num • a) = ((qDen q * d : ℕ+) : ℕ) • (n • a)
  simp only [PNat.mul_coe, qDen_coe, ← natCast_zsmul, Nat.cast_mul, smul_smul]
  congr 1
  calc
    (m : ℤ) * (d : ℤ) * q.num = (d : ℤ) * (q.num * (m : ℤ)) := by ring
    _ = (d : ℤ) * (n * (q.den : ℤ)) := by rw [hq]
    _ = (q.den : ℤ) * (d : ℤ) * n := by ring

instance : Module ℚ (DivHull A) where
  one_smul := fun x => by
    induction x using Quotient.ind with | _ x =>
    change (1 : ℚ) • mk x.1 x.2 = mk x.1 x.2
    rw [qsmul_mk, mk_eq]; simp
  mul_smul := fun q₁ q₂ x => by
    induction x using Quotient.ind with | _ x =>
    change (q₁ * q₂) • mk x.1 x.2 = q₁ • (q₂ • mk x.1 x.2)
    have hmul : q₁ * q₂ = ((q₁.num * q₂.num : ℤ) : ℚ) /
        (((qDen q₁ * qDen q₂ : ℕ+) : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
      simp only [PNat.mul_coe, qDen_coe, Int.cast_mul, Nat.cast_mul]
      ring
    rw [hmul, smul_mk_eq, qsmul_mk, qsmul_mk, mk_eq]
    simp only [PNat.mul_coe, qDen_coe, ← natCast_zsmul, Nat.cast_mul, smul_smul]
    congr 1; ring
  smul_zero := fun q => by
    change q • mk 0 1 = mk 0 1
    rw [qsmul_mk, mk_eq]; simp
  smul_add := fun q x y => by
    induction x using Quotient.ind with | _ x =>
    induction y using Quotient.ind with | _ y =>
    change q • (mk x.1 x.2 + mk y.1 y.2) = q • mk x.1 x.2 + q • mk y.1 y.2
    rw [mk_add_mk, qsmul_mk, qsmul_mk, qsmul_mk, mk_add_mk, mk_eq]
    simp only [PNat.mul_coe, qDen_coe, smul_add, ← natCast_zsmul, Nat.cast_mul, smul_smul]
    congr 1 <;> (congr 1; ring)
  add_smul := fun q₁ q₂ x => by
    induction x using Quotient.ind with | _ x =>
    change (q₁ + q₂) • mk x.1 x.2 = q₁ • mk x.1 x.2 + q₂ • mk x.1 x.2
    have hadd : q₁ + q₂ = ((q₁.num * q₂.den + q₂.num * q₁.den : ℤ) : ℚ) /
        (((qDen q₁ * qDen q₂ : ℕ+) : ℕ) : ℚ) := by
      have hd₁ : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_pos.ne'
      have hd₂ : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_pos.ne'
      conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
      simp only [PNat.mul_coe, qDen_coe, Int.cast_add, Int.cast_mul, Nat.cast_mul]
      field_simp [hd₁, hd₂]
      push_cast; ring
    rw [hadd, smul_mk_eq, qsmul_mk, qsmul_mk, mk_add_mk, mk_eq]
    simp only [PNat.mul_coe, qDen_coe, smul_add, add_smul, ← natCast_zsmul, Nat.cast_mul, smul_smul]
    congr 1 <;> (congr 1; ring)
  zero_smul := fun x => by
    induction x using Quotient.ind with | _ x =>
    change (0 : ℚ) • mk x.1 x.2 = mk 0 1
    rw [qsmul_mk, mk_eq]; simp

def toDivHull : A →+ DivHull A where
  toFun a := mk a 1
  map_zero' := rfl
  map_add' a b := by
    rw [mk_add_mk, mk_eq]; simp

lemma toDivHull_injective : Function.Injective (toDivHull (A := A)) := by
  intro a b h
  have := (mk_eq (A := A)).mp h
  simpa using this

end DivHull

end DivHull

local instance instUniqueSumsOfIsAddTorsionFree (A : Type) [AddCommGroup A] [IsAddTorsionFree A] :
    UniqueSums A :=
  UniqueSums.of_injective_addHom (DivHull.toDivHull (A := A)).toAddHom DivHull.toDivHull_injective
    (TwoUniqueSums.toUniqueSums (DivHull A))

lemma isDomain_addMonoidAlgebra (k : Type) [Field k] (A : Type) [AddCommGroup A]
    [IsAddTorsionFree A] : IsDomain (AddMonoidAlgebra k A) :=
  inferInstance

lemma uniqueProds_of_isMulTorsionFree (G : Type) [CommGroup G] [IsMulTorsionFree G] :
    UniqueProds G := by
  let f : G →ₙ* Multiplicative (Additive G) :=
    { toFun := fun g => Multiplicative.ofAdd (Additive.ofMul g)
      map_mul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun _ _ h => h
  exact UniqueProds.of_injective_mulHom f hf inferInstance

lemma isDomain_monoidAlgebra (k : Type) [Field k] (G : Type) [CommGroup G] [IsMulTorsionFree G] :
    IsDomain (MonoidAlgebra k G) := by
  let _ : UniqueProds G := uniqueProds_of_isMulTorsionFree G
  infer_instance

/-! ## Section 1b: Free Abelian Groups, Subgroups, and Splittings -/

section FreeAbelian

def IsFreeAbelian (M : Type) [AddCommGroup M] : Prop :=
  ∃ (ι : Type), Nonempty (M ≃+ (ι →₀ ℤ))

lemma isFreeAbelian_of_equiv {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (h : IsFreeAbelian N) : IsFreeAbelian M := by
  rcases h with ⟨ι, ⟨eN⟩⟩
  exact ⟨ι, ⟨e.trans eN⟩⟩

/-- Every subgroup of a free abelian group `ι →₀ ℤ` is free abelian (Lemma 4.1). -/
theorem isFreeAbelian_addSubgroup_finsupp {ι : Type} (B : AddSubgroup (ι →₀ ℤ)) :
    IsFreeAbelian B := by
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hwf : WellFounded ((· < ·) : ι → ι → Prop) := WellOrderingRel.isWellOrder.wf
  -- Subgroups supported on `≤ i` and `< i`.
  let Ble (i : ι) : Set (ι →₀ ℤ) := {f | f ∈ B ∧ ∀ j ∈ f.support, j ≤ i}
  let hasGen (i : ι) : Prop := ∃ f ∈ Ble i, 0 < f i
  -- Least positive `i`-th coordinate in `Ble i`, and a chosen witness.
  let hex (i : ι) (hi : hasGen i) : ∃ n : ℕ, 0 < n ∧ ∃ f ∈ Ble i, f i = (n : ℤ) := by
    rcases hi with ⟨f, hf, hpos⟩
    refine ⟨(f i).toNat, ?_, f, hf, ?_⟩
    · omega
    · exact (Int.toNat_of_nonneg (le_of_lt hpos)).symm
  let leastPos (i : ι) (hi : hasGen i) : ℕ := Nat.find (hex i hi)
  have hleast_spec : ∀ (i : ι) (hi : hasGen i),
      0 < leastPos i hi ∧ ∃ f ∈ Ble i, f i = (leastPos i hi : ℤ) :=
    fun i hi => Nat.find_spec (hex i hi)
  have hleast_min : ∀ (i : ι) (hi : hasGen i) (n : ℕ),
      0 < n → (∃ f ∈ Ble i, f i = (n : ℤ)) → leastPos i hi ≤ n :=
    fun i hi n hn hf => Nat.find_min' (hex i hi) ⟨hn, hf⟩
  have hdvd : ∀ (i : ι) (hi : hasGen i) (f : ι →₀ ℤ),
      f ∈ Ble i → (leastPos i hi : ℤ) ∣ f i := by
    intro i hi f hf
    obtain ⟨hpos, g, hg, hgi⟩ := hleast_spec i hi
    set d : ℤ := (leastPos i hi : ℤ)
    have hd_pos : 0 < d := Int.natCast_pos.mpr hpos
    set q : ℤ := f i / d
    set r : ℤ := f i % d
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hd_pos)
    have hr_lt : r < d := Int.emod_lt_of_pos _ hd_pos
    have hfr : (f - q • g) i = r := by
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, zsmul_eq_mul, hgi]
      have hdiv : d * q + r = f i := Int.mul_ediv_add_emod (f i) d
      calc
        f i - q * d = (d * q + r) - q * d := by rw [hdiv]
        _ = r := by ring
    have hmem : f - q • g ∈ Ble i := by
      refine ⟨B.sub_mem hf.1 (B.zsmul_mem hg.1 q), fun j hj => ?_⟩
      have hj' : j ∈ f.support ∨ j ∈ g.support := by
        by_contra hc
        push Not at hc
        have h1 : f j = 0 := Finsupp.notMem_support_iff.mp hc.1
        have h2 : g j = 0 := Finsupp.notMem_support_iff.mp hc.2
        have h3 : (f - q • g) j = 0 := by simp [h1, h2]
        exact (Finsupp.mem_support_iff.mp hj) h3
      rcases hj' with h1 | h2
      · exact hf.2 j h1
      · exact hg.2 j h2
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
      have hle := hleast_min i hi r.toNat (by omega)
        ⟨f - q • g, hmem, by rw [hfr, Int.toNat_of_nonneg hr_nonneg]⟩
      omega
    exact Int.dvd_of_emod_eq_zero hr0
  let J := {i : ι // hasGen i}
  let gen : J → B := fun j =>
    ⟨Classical.choose (hleast_spec j.1 j.2).2,
      (Classical.choose_spec (hleast_spec j.1 j.2).2).1.1⟩
  have hgen_supp : ∀ (j : J) (k : ι), k ∈ (gen j : ι →₀ ℤ).support → k ≤ j.1 :=
    fun j => (Classical.choose_spec (hleast_spec j.1 j.2).2).1.2
  have hgen_diag : ∀ (j : J), (gen j : ι →₀ ℤ) j.1 = (leastPos j.1 j.2 : ℤ) :=
    fun j => (Classical.choose_spec (hleast_spec j.1 j.2).2).2
  have hgen_pos : ∀ (j : J), 0 < (gen j : ι →₀ ℤ) j.1 := fun j => by
    rw [hgen_diag j]
    exact Int.natCast_pos.mpr (hleast_spec j.1 j.2).1
  let φ : (J →₀ ℤ) →+ B := Finsupp.liftAddHom (fun j =>
    { toFun := fun z : ℤ => z • gen j
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul _ _ _ })
  have hφ_apply : ∀ (c : J →₀ ℤ) (k : ι),
      ((φ c : B) : ι →₀ ℤ) k = ∑ j ∈ c.support, c j * (gen j : ι →₀ ℤ) k := by
    intro c k
    have hsum : φ c = ∑ j ∈ c.support, c j • gen j := by
      simp [φ, Finsupp.liftAddHom_apply, Finsupp.sum]
    rw [hsum]
    have hval : ((∑ j ∈ c.support, c j • gen j : B) : ι →₀ ℤ) =
        ∑ j ∈ c.support, c j • (gen j : ι →₀ ℤ) := by
      simp
    rw [hval, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl (fun j _ => by simp)
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ heq
    suffices h0 : ∀ c : J →₀ ℤ, φ c = 0 → c = 0 by
      have := h0 (c₁ - c₂) (by rw [map_sub, heq, sub_self])
      exact sub_eq_zero.mp this
    intro c hc
    by_contra hc_ne
    have hsupp_ne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc_ne
    have himg_ne : (c.support.image Subtype.val).Nonempty := hsupp_ne.image _
    let i₀ : ι := (c.support.image Subtype.val).max' himg_ne
    have hi₀_mem : i₀ ∈ c.support.image Subtype.val := Finset.max'_mem _ _
    obtain ⟨j₀, hj₀_supp, hj₀_eq⟩ := Finset.mem_image.mp hi₀_mem
    have hval0 : ((φ c : B) : ι →₀ ℤ) i₀ = 0 := by rw [hc]; rfl
    rw [hφ_apply] at hval0
    have hsingle : ∑ j ∈ c.support, c j * (gen j : ι →₀ ℤ) i₀ =
        c j₀ * (gen j₀ : ι →₀ ℤ) i₀ := by
      refine Finset.sum_eq_single j₀ (fun j hj hne => ?_) (fun h => (h hj₀_supp).elim)
      have hj_le : j.1 ≤ i₀ := Finset.le_max' _ j.1 (Finset.mem_image_of_mem _ hj)
      have hj_lt : j.1 < i₀ := lt_of_le_of_ne hj_le (fun h => hne (Subtype.ext (h.trans hj₀_eq.symm)))
      have hzero : (gen j : ι →₀ ℤ) i₀ = 0 := by
        by_contra hnz
        have hle := hgen_supp j i₀ (Finsupp.mem_support_iff.mpr hnz)
        exact not_lt_of_ge hle hj_lt
      rw [hzero, mul_zero]
    rw [hsingle, ← hj₀_eq] at hval0
    have hcj₀ : c j₀ ≠ 0 := Finsupp.mem_support_iff.mp hj₀_supp
    have hpos := ne_of_gt (hgen_pos j₀)
    exact (mul_ne_zero hcj₀ hpos) hval0
  have hφ_surj : Function.Surjective φ := by
    suffices hbound : ∀ (i₀ : ι) (f : B),
        (∀ j ∈ (f : ι →₀ ℤ).support, j ≤ i₀) → ∃ c, φ c = f by
      intro f
      by_cases hf : (f : ι →₀ ℤ) = 0
      · exact ⟨0, Subtype.ext (by simp [hf])⟩
      · have hne : (f : ι →₀ ℤ).support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
        let i₀ := (f : ι →₀ ℤ).support.max' hne
        exact hbound i₀ f (fun j hj => Finset.le_max' _ j hj)
    intro i₀
    refine hwf.induction
      (C := fun i₀ => ∀ (f : B), (∀ j ∈ (f : ι →₀ ℤ).support, j ≤ i₀) → ∃ c, φ c = f)
      i₀ (fun i₀ ih => ?_)
    intro f hf
    have hf_ble : (f : ι →₀ ℤ) ∈ Ble i₀ := ⟨f.2, hf⟩
    by_cases hfi₀ : (f : ι →₀ ℤ) i₀ = 0
    · by_cases hf0 : (f : ι →₀ ℤ) = 0
      · exact ⟨0, Subtype.ext (by simp [hf0])⟩
      · have hne : (f : ι →₀ ℤ).support.Nonempty := Finsupp.support_nonempty_iff.mpr hf0
        let i₁ := (f : ι →₀ ℤ).support.max' hne
        have hi₁_mem : i₁ ∈ (f : ι →₀ ℤ).support := Finset.max'_mem _ _
        have hi₁_lt : i₁ < i₀ := lt_of_le_of_ne (hf_ble.2 i₁ hi₁_mem)
          (fun h => (Finsupp.mem_support_iff.mp hi₁_mem) (h ▸ hfi₀))
        exact ih i₁ hi₁_lt f (fun j hj => Finset.le_max' _ j hj)
    · have hgen_i₀ : hasGen i₀ := by
        rcases lt_or_gt_of_ne hfi₀ with hlt | hgt
        · refine ⟨-(f : ι →₀ ℤ), ⟨B.neg_mem f.2, fun j hj => ?_⟩, by simp; omega⟩
          exact hf_ble.2 j (by simpa using hj)
        · exact ⟨f, hf_ble, hgt⟩
      let j₀ : J := ⟨i₀, hgen_i₀⟩
      obtain ⟨q, hq⟩ := hdvd i₀ hgen_i₀ (f : ι →₀ ℤ) hf_ble
      let f' : B := f - q • gen j₀
      have hf'_i₀ : (f' : ι →₀ ℤ) i₀ = 0 := by
        change (f : ι →₀ ℤ) i₀ - q * (gen j₀ : ι →₀ ℤ) i₀ = 0
        rw [hgen_diag j₀, hq]; ring
      have hf'_le : ∀ j ∈ (f' : ι →₀ ℤ).support, j ≤ i₀ := by
        intro j hj
        have hmem : j ∈ (f : ι →₀ ℤ).support ∨ j ∈ (gen j₀ : ι →₀ ℤ).support := by
          by_contra hc
          push Not at hc
          have h1 : (f : ι →₀ ℤ) j = 0 := Finsupp.notMem_support_iff.mp hc.1
          have h2 : (gen j₀ : ι →₀ ℤ) j = 0 := Finsupp.notMem_support_iff.mp hc.2
          have h3 : (f' : ι →₀ ℤ) j = 0 := by
            change (f : ι →₀ ℤ) j - q * (gen j₀ : ι →₀ ℤ) j = 0
            rw [h1, h2]; ring
          exact (Finsupp.mem_support_iff.mp hj) h3
        rcases hmem with h1 | h2
        · exact hf_ble.2 j h1
        · exact hgen_supp j₀ j h2
      obtain ⟨c', hc'⟩ : ∃ c', φ c' = f' := by
        by_cases hf'0 : (f' : ι →₀ ℤ) = 0
        · exact ⟨0, Subtype.ext (by simp [hf'0])⟩
        · have hne : (f' : ι →₀ ℤ).support.Nonempty := Finsupp.support_nonempty_iff.mpr hf'0
          let i₁ := (f' : ι →₀ ℤ).support.max' hne
          have hi₁_mem : i₁ ∈ (f' : ι →₀ ℤ).support := Finset.max'_mem _ _
          have hi₁_lt : i₁ < i₀ := lt_of_le_of_ne (hf'_le i₁ hi₁_mem)
            (fun h => (Finsupp.mem_support_iff.mp hi₁_mem) (h ▸ hf'_i₀))
          exact ih i₁ hi₁_lt f' (fun j hj => Finset.le_max' _ j hj)
      refine ⟨c' + Finsupp.single j₀ q, ?_⟩
      rw [map_add, hc']
      have hsingle : φ (Finsupp.single j₀ q) = q • gen j₀ := by
        simp [φ]
      rw [hsingle]
      simp [f']
  exact ⟨J, ⟨(AddEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩⟩

lemma isFreeAbelian_of_injective {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (hf : Function.Injective f) (hN : IsFreeAbelian N) :
    IsFreeAbelian M := by
  rcases hN with ⟨ι, ⟨eN⟩⟩
  let g : M →+ (ι →₀ ℤ) := eN.toAddMonoidHom.comp f
  have hg : Function.Injective g := eN.injective.comp hf
  have hfree := isFreeAbelian_addSubgroup_finsupp g.range
  exact isFreeAbelian_of_equiv (AddEquiv.ofBijective g.rangeRestrict
    ⟨fun a b h => hg (congrArg Subtype.val h), g.rangeRestrict_surjective⟩) hfree

/-- Splitting of an abelian group extension with free quotient. -/
lemma exists_splitting_of_free_quotient {A : Type} [AddCommGroup A] (M : AddSubgroup A)
    (hfree : IsFreeAbelian (A ⧸ M)) :
    ∃ (I : Type) (e : A ≃+ M × (I →₀ ℤ)), ∀ m : M, e (m : A) = (m, 0) := by
  rcases hfree with ⟨I, ⟨eQ⟩⟩
  let q : A →+ (I →₀ ℤ) := eQ.toAddMonoidHom.comp (QuotientAddGroup.mk' M)
  have hq_surj : Function.Surjective q := eQ.surjective.comp (QuotientAddGroup.mk'_surjective M)
  have hq_ker : ∀ a : A, q a = 0 ↔ a ∈ M := by
    intro a
    change eQ (QuotientAddGroup.mk' M a) = 0 ↔ a ∈ M
    rw [map_eq_zero_iff eQ eQ.injective]
    exact QuotientAddGroup.eq_zero_iff a
  let liftGen : I → A := fun i => Classical.choose (hq_surj (Finsupp.single i 1))
  have hliftGen : ∀ i : I, q (liftGen i) = Finsupp.single i 1 :=
    fun i => Classical.choose_spec (hq_surj (Finsupp.single i 1))
  let s : (I →₀ ℤ) →+ A := Finsupp.liftAddHom (fun i =>
    { toFun := fun z : ℤ => z • liftGen i
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul _ _ _ })
  have hqs : ∀ x : I →₀ ℤ, q (s x) = x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single i z =>
      simp only [s, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        map_zsmul, hliftGen]
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨I,
    { toFun := fun a => (⟨a - s (q a), (hq_ker _).mp (by rw [map_sub, hqs, sub_self])⟩, q a)
      invFun := fun p => (p.1 : A) + s p.2
      left_inv := fun a => by simp
      right_inv := fun ⟨m, x⟩ => by
        have hqm : q (m : A) = 0 := (hq_ker (m : A)).mpr m.2
        have hqmx : q ((m : A) + s x) = x := by rw [map_add, hqm, zero_add, hqs]
        refine Prod.ext (Subtype.ext ?_) hqmx
        simp [hqmx]
      map_add' := fun a b => by
        refine Prod.ext (Subtype.ext ?_) (map_add q a b)
        change (a + b) - s (q (a + b)) = (a - s (q a)) + (b - s (q b))
        rw [map_add, map_add]; abel },
    fun m => by
      have hqm : q (m : A) = 0 := (hq_ker (m : A)).mpr m.2
      refine Prod.ext (Subtype.ext ?_) hqm
      simp [hqm]⟩

end FreeAbelian

/-! ## Section 2: Group-Algebra Fraction Field, Monomial Subgroup, and Support Translation -/

section GroupField

abbrev GroupField (k A : Type) [Field k] [AddCommGroup A] [IsAddTorsionFree A] : Type :=
  FractionRing (AddMonoidAlgebra k A)

section BasicGroupField

variable (k A : Type) [Field k] [AddCommGroup A] [IsAddTorsionFree A]

lemma algMap_injective : Function.Injective (algebraMap (AddMonoidAlgebra k A) (GroupField k A)) :=
  IsFractionRing.injective (AddMonoidAlgebra k A) (GroupField k A)

def baseMap : k →+* GroupField k A :=
  (algebraMap (AddMonoidAlgebra k A) (GroupField k A)).comp
    (AddMonoidAlgebra.singleZeroRingHom : k →+* AddMonoidAlgebra k A)

lemma baseMap_apply (c : k) :
    baseMap k A c = algebraMap (AddMonoidAlgebra k A) (GroupField k A)
      (AddMonoidAlgebra.single 0 c) := rfl

lemma baseMap_injective : Function.Injective (baseMap k A) := by
  intro c₁ c₂ h
  have h1 : AddMonoidAlgebra.single (0 : A) c₁ = AddMonoidAlgebra.single (0 : A) c₂ :=
    algMap_injective k A h
  have h2 := congrArg (fun f : AddMonoidAlgebra k A => f.coeff 0) h1
  simpa using h2

instance instCharZeroGroupField [CharZero k] : CharZero (GroupField k A) :=
  ⟨fun m n h => Nat.cast_injective (baseMap_injective k A (by simpa [map_natCast] using h))⟩

def monoVal (a : A) : GroupField k A :=
  algebraMap (AddMonoidAlgebra k A) (GroupField k A) (AddMonoidAlgebra.single a (1 : k))

lemma monoVal_ne_zero (a : A) : monoVal k A a ≠ 0 := by
  intro h
  have h1 : AddMonoidAlgebra.single a (1 : k) = 0 := by
    apply algMap_injective k A
    simp only [monoVal, map_zero] at h ⊢
    exact h
  have h2 : (1 : k) = 0 := by
    have := congrArg (fun f : AddMonoidAlgebra k A => f.coeff a) h1
    simp at this
  exact one_ne_zero h2

lemma monoVal_zero : monoVal k A 0 = 1 := by
  simp [monoVal, AddMonoidAlgebra.one_def]

lemma monoVal_add (a b : A) : monoVal k A (a + b) = monoVal k A a * monoVal k A b := by
  simp only [monoVal, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

def monoUnit (a : A) : (GroupField k A)ˣ :=
  Units.mk0 (monoVal k A a) (monoVal_ne_zero k A a)

@[simp] lemma coe_monoUnit (a : A) : (monoUnit k A a : GroupField k A) = monoVal k A a := rfl

lemma monoUnit_zero : monoUnit k A 0 = 1 := Units.ext (monoVal_zero k A)

lemma monoUnit_add (a b : A) : monoUnit k A (a + b) = monoUnit k A a * monoUnit k A b :=
  Units.ext (monoVal_add k A a b)

lemma monoUnit_neg (a : A) : monoUnit k A (-a) = (monoUnit k A a)⁻¹ := by
  apply mul_right_cancel (b := monoUnit k A a)
  rw [← monoUnit_add, neg_add_cancel, monoUnit_zero, inv_mul_cancel]

lemma base_mul_mono_eq (c : k) (a : A) :
    baseMap k A c * monoVal k A a =
      algebraMap (AddMonoidAlgebra k A) (GroupField k A) (AddMonoidAlgebra.single a c) := by
  rw [baseMap_apply, monoVal, ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

lemma base_mul_mono_injective {c₁ c₂ : kˣ} {a₁ a₂ : A}
    (h : baseMap k A (c₁ : k) * monoVal k A a₁ =
         baseMap k A (c₂ : k) * monoVal k A a₂) :
    c₁ = c₂ ∧ a₁ = a₂ := by
  rw [base_mul_mono_eq, base_mul_mono_eq] at h
  have hs : AddMonoidAlgebra.single a₁ (c₁ : k) = AddMonoidAlgebra.single a₂ (c₂ : k) :=
    algMap_injective k A h
  have ha : a₁ = a₂ := by
    by_contra hne
    have h0 := congrArg (fun f : AddMonoidAlgebra k A => f.coeff a₁) hs
    simp [Ne.symm hne] at h0
  subst ha
  have hc : (c₁ : k) = (c₂ : k) := by
    have := congrArg (fun f : AddMonoidAlgebra k A => f.coeff a₁) hs
    simpa using this
  exact ⟨Units.ext hc, rfl⟩

def monSubgroup : Subgroup (GroupField k A)ˣ where
  carrier := {u | ∃ (c : kˣ) (a : A), (u : GroupField k A) =
    baseMap k A (c : k) * monoVal k A a}
  one_mem' := ⟨1, 0, by simp [monoVal_zero]⟩
  mul_mem' := by
    rintro u v ⟨c₁, a₁, h₁⟩ ⟨c₂, a₂, h₂⟩
    refine ⟨c₁ * c₂, a₁ + a₂, ?_⟩
    simp only [Units.val_mul, h₁, h₂, map_mul, monoVal_add]
    ring
  inv_mem' := by
    rintro u ⟨c, a, h⟩
    refine ⟨c⁻¹, -a, ?_⟩
    have hu : ((u⁻¹ : (GroupField k A)ˣ) : GroupField k A) * (u : GroupField k A) = 1 :=
      Units.inv_mul u
    have hprod : (baseMap k A ((c⁻¹ : kˣ) : k) * monoVal k A (-a)) *
        (baseMap k A (c : k) * monoVal k A a) = 1 := by
      calc
        _ = baseMap k A (((c⁻¹ : kˣ) : k) * (c : k)) *
            (monoVal k A (-a) * monoVal k A a) := by rw [map_mul]; ring
        _ = 1 * monoVal k A (-a + a) := by
          rw [Units.inv_mul, map_one, ← monoVal_add]
        _ = 1 := by rw [neg_add_cancel, monoVal_zero, one_mul]
    rw [← h] at hprod
    exact mul_right_cancel₀ u.ne_zero (hu.trans hprod.symm)

def Defect : Type := Additive ((GroupField k A)ˣ ⧸ monSubgroup k A)

end BasicGroupField

namespace Defect

variable {k A : Type} [Field k] [AddCommGroup A] [IsAddTorsionFree A]

def ofQuot (q : (GroupField k A)ˣ ⧸ monSubgroup k A) : Defect k A :=
  Additive.ofMul q

def toQuot (x : Defect k A) : (GroupField k A)ˣ ⧸ monSubgroup k A :=
  Additive.toMul x

def mk (u : (GroupField k A)ˣ) : Defect k A :=
  ofQuot (QuotientGroup.mk u)

lemma ofQuot_toQuot (x : Defect k A) : ofQuot (toQuot x) = x := rfl

lemma toQuot_ofQuot (q : (GroupField k A)ˣ ⧸ monSubgroup k A) : toQuot (ofQuot q) = q := rfl

lemma ofQuot_injective : Function.Injective (ofQuot (k := k) (A := A)) := fun _ _ h => h

instance instAddCommGroup : AddCommGroup (Defect k A) :=
  @Additive.addCommGroup ((GroupField k A)ˣ ⧸ monSubgroup k A)
    (QuotientGroup.Quotient.commGroup (monSubgroup k A))

lemma zero_def : (0 : Defect k A) = ofQuot 1 := rfl

lemma add_def (x y : Defect k A) : x + y = ofQuot (toQuot x * toQuot y) := rfl

lemma mk_eq_zero_iff (u : (GroupField k A)ˣ) : mk u = 0 ↔ u ∈ monSubgroup k A :=
  QuotientGroup.eq_one_iff u

lemma mk_eq_iff (u v : (GroupField k A)ˣ) : mk u = mk v ↔ u⁻¹ * v ∈ monSubgroup k A :=
  QuotientGroup.eq

lemma induction_on {p : Defect k A → Prop} (x : Defect k A)
    (h : ∀ u : (GroupField k A)ˣ, p (mk u)) : p x :=
  QuotientGroup.induction_on (C := fun q => p (ofQuot q)) (toQuot x) h

end Defect

lemma subtype_inj {A : Type} [AddCommGroup A] (M : AddSubgroup A) :
    Function.Injective M.subtype :=
  Subtype.val_injective

section Functoriality

variable {k A B : Type} [Field k] [AddCommGroup A] [IsAddTorsionFree A]
  [AddCommGroup B] [IsAddTorsionFree B]

def mapAlg (f : A →+ B) : AddMonoidAlgebra k A →+* AddMonoidAlgebra k B :=
  AddMonoidAlgebra.mapDomainRingHom k f

omit [IsAddTorsionFree A] [IsAddTorsionFree B] in
lemma mapAlg_single (f : A →+ B) (a : A) (c : k) :
    mapAlg (k := k) f (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (f a) c := by
  simp [mapAlg, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

omit [IsAddTorsionFree A] [IsAddTorsionFree B] in
lemma mapAlg_coeff (f : A →+ B) (x : AddMonoidAlgebra k A) :
    (mapAlg (k := k) f x).coeff = Finsupp.mapDomain f x.coeff := rfl

omit [IsAddTorsionFree A] [IsAddTorsionFree B] in
lemma mapAlg_injective (f : A →+ B) (hf : Function.Injective f) :
    Function.Injective (mapAlg (k := k) f) := by
  intro x y h
  have hc : Finsupp.mapDomain f x.coeff = Finsupp.mapDomain f y.coeff :=
    congrArg AddMonoidAlgebra.coeff h
  exact AddMonoidAlgebra.coeffEquiv.injective (Finsupp.mapDomain_injective hf hc)

def mapFrac (f : A →+ B) (hf : Function.Injective f) : GroupField k A →+* GroupField k B :=
  IsFractionRing.lift (g := (algebraMap (AddMonoidAlgebra k B) (GroupField k B)).comp
    (mapAlg (k := k) f)) ((algMap_injective k B).comp (mapAlg_injective f hf))

lemma mapFrac_algMap (f : A →+ B) (hf : Function.Injective f) (x : AddMonoidAlgebra k A) :
    mapFrac (k := k) f hf (algebraMap (AddMonoidAlgebra k A) (GroupField k A) x) =
      algebraMap (AddMonoidAlgebra k B) (GroupField k B) (mapAlg (k := k) f x) :=
  IsFractionRing.lift_algebraMap _ x

lemma mapFrac_base (f : A →+ B) (hf : Function.Injective f) (c : k) :
    mapFrac (k := k) f hf (baseMap k A c) = baseMap k B c := by
  rw [baseMap_apply, baseMap_apply, mapFrac_algMap, mapAlg_single, map_zero]

lemma mapFrac_monoVal (f : A →+ B) (hf : Function.Injective f) (a : A) :
    mapFrac (k := k) f hf (monoVal k A a) = monoVal k B (f a) := by
  simp only [monoVal, mapFrac_algMap, mapAlg_single]

lemma mapFrac_injective (f : A →+ B) (hf : Function.Injective f) :
    Function.Injective (mapFrac (k := k) f hf) :=
  RingHom.injective _

lemma coeff_single_mul {k A : Type} [Field k] [AddCommGroup A]
    (x y : A) (c : k) (b : AddMonoidAlgebra k A) :
    (AddMonoidAlgebra.single x c * b).coeff (x + y) = c * b.coeff y := by
  have hsum : b = ∑ z ∈ b.coeff.support, AddMonoidAlgebra.single z (b.coeff z) := by
    apply AddMonoidAlgebra.coeffEquiv.injective
    have h1 := map_sum (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := A))
      (fun z => AddMonoidAlgebra.single z (b.coeff z)) b.coeff.support
    change b.coeff = (∑ z ∈ b.coeff.support, AddMonoidAlgebra.single z (b.coeff z)).coeff
    rw [show (∑ z ∈ b.coeff.support, AddMonoidAlgebra.single z (b.coeff z)).coeff =
      ∑ z ∈ b.coeff.support, Finsupp.single z (b.coeff z) from h1]
    exact (Finsupp.sum_single b.coeff).symm
  conv_lhs => rw [hsum, Finset.mul_sum]
  have h2 := congrArg (fun f : A →₀ k => f (x + y))
    (map_sum (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := A))
      (fun z => AddMonoidAlgebra.single x c * AddMonoidAlgebra.single z (b.coeff z)) b.coeff.support)
  change (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := A)
      (∑ z ∈ b.coeff.support, AddMonoidAlgebra.single x c * AddMonoidAlgebra.single z (b.coeff z))) (x + y) = _
  rw [h2, Finsupp.finsetSum_apply]
  by_cases hy : y ∈ b.coeff.support
  · rw [Finset.sum_eq_single y]
    · change (AddMonoidAlgebra.single x c * AddMonoidAlgebra.single y (b.coeff y)).coeff (x + y) = _
      rw [AddMonoidAlgebra.single_mul_single]; simp
    · intro z _ hzy
      change (AddMonoidAlgebra.single x c * AddMonoidAlgebra.single z (b.coeff z)).coeff (x + y) = 0
      rw [AddMonoidAlgebra.single_mul_single]
      have hne : x + z ≠ x + y := fun h => hzy (add_left_cancel h)
      simp [hne]
    · intro h; exact (h hy).elim
  · have hy0 : b.coeff y = 0 := Finsupp.notMem_support_iff.mp hy
    rw [hy0, mul_zero]
    refine Finset.sum_eq_zero (fun z hz => ?_)
    change (AddMonoidAlgebra.single x c * AddMonoidAlgebra.single z (b.coeff z)).coeff (x + y) = 0
    rw [AddMonoidAlgebra.single_mul_single]
    have hne : x + z ≠ x + y := fun h => hy (add_left_cancel h ▸ hz)
    simp [hne]

def mapDefectMul (f : A →+ B) (hf : Function.Injective f) :
    ((GroupField k A)ˣ ⧸ monSubgroup k A) →* ((GroupField k B)ˣ ⧸ monSubgroup k B) :=
  QuotientGroup.map (monSubgroup k A) (monSubgroup k B)
    (Units.map (mapFrac (k := k) f hf).toMonoidHom)
    (by
      rintro u ⟨c, a, hu⟩
      refine ⟨c, f a, ?_⟩
      change mapFrac (k := k) f hf (u : GroupField k A) = baseMap k B (c : k) * monoVal k B (f a)
      rw [hu, map_mul, mapFrac_base, mapFrac_monoVal])

def mapDefect (f : A →+ B) (hf : Function.Injective f) : Defect k A →+ Defect k B where
  toFun x := Defect.ofQuot (mapDefectMul (k := k) f hf (Defect.toQuot x))
  map_zero' := by rw [Defect.zero_def, Defect.toQuot_ofQuot, map_one]; rfl
  map_add' x y := by rw [Defect.add_def, Defect.toQuot_ofQuot, map_mul]; rfl

lemma mapDefect_mk (f : A →+ B) (hf : Function.Injective f) (u : (GroupField k A)ˣ) :
    mapDefect (k := k) f hf (Defect.mk u) =
      Defect.mk (Units.map (mapFrac (k := k) f hf).toMonoidHom u) := rfl

lemma mapDefect_zsmul (f : A →+ B) (hf : Function.Injective f) (z : ℤ) (x : Defect k A) :
    mapDefect (k := k) f hf (z • x) = z • mapDefect (k := k) f hf x :=
  map_zsmul (mapDefect (k := k) f hf) z x

/-- Lemma 4.2 (Support translation): for any injective `f : A →+ B`, `mapDefect f` is injective. -/
theorem mapDefect_injective (f : A →+ B) (hf : Function.Injective f) :
    Function.Injective (mapDefect (k := k) f hf) := by
  suffices hmul : Function.Injective (mapDefectMul (k := k) f hf) from
    fun x y h => Defect.ofQuot_injective (hmul (Defect.ofQuot_injective h))
  rw [injective_iff_map_eq_one]
  intro q hq
  induction q using QuotientGroup.induction_on with | H u =>
  have hmem : Units.map (mapFrac (k := k) f hf).toMonoidHom u ∈ monSubgroup k B :=
    (QuotientGroup.eq_one_iff _).mp hq
  apply (QuotientGroup.eq_one_iff _).mpr
  rcases hmem with ⟨c, v, huv⟩
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra k A) (u : GroupField k A)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbeq : mapFrac (k := k) f hf (algebraMap (AddMonoidAlgebra k A) (GroupField k A) a) =
      (baseMap k B (c : k) * monoVal k B v) *
      mapFrac (k := k) f hf (algebraMap (AddMonoidAlgebra k A) (GroupField k A) b) := by
    have h1 : (u : GroupField k A) * algebraMap (AddMonoidAlgebra k A) (GroupField k A) b =
        algebraMap (AddMonoidAlgebra k A) (GroupField k A) a := by
      rw [← hab, div_mul_cancel₀ _ (by
        intro hb'
        exact hb0 (algMap_injective k A (by simpa using hb')))]
    have h2 := congrArg (mapFrac (k := k) f hf) h1
    rw [map_mul] at h2
    have hu' : mapFrac (k := k) f hf (u : GroupField k A) =
        baseMap k B (c : k) * monoVal k B v := huv
    rw [hu'] at h2
    exact h2.symm
  rw [mapFrac_algMap, mapFrac_algMap, base_mul_mono_eq, ← map_mul] at hbeq
  have halg : mapAlg (k := k) f a = AddMonoidAlgebra.single v (c : k) * mapAlg (k := k) f b :=
    algMap_injective k B hbeq
  have hb_coeff0 : b.coeff ≠ 0 := fun h => hb0 (AddMonoidAlgebra.coeffEquiv.injective h)
  obtain ⟨g, hg_supp⟩ := Finsupp.support_nonempty_iff.mpr hb_coeff0
  have hbg : b.coeff g ≠ 0 := Finsupp.mem_support_iff.mp hg_supp
  have hrhs : (AddMonoidAlgebra.single v (c : k) * mapAlg (k := k) f b).coeff (v + f g) =
      (c : k) * b.coeff g := by
    rw [coeff_single_mul, mapAlg_coeff, Finsupp.mapDomain_apply hf]
  have hlhs_ne : (mapAlg (k := k) f a).coeff (v + f g) ≠ 0 := by
    rw [halg, hrhs]
    exact mul_ne_zero c.ne_zero hbg
  have hvfg_mem : v + f g ∈ (mapAlg (k := k) f a).coeff.support :=
    Finsupp.mem_support_iff.mpr hlhs_ne
  rw [mapAlg_coeff] at hvfg_mem
  have hvfg_img : v + f g ∈ a.coeff.support.image f :=
    Finsupp.mapDomain_support hvfg_mem
  obtain ⟨g', _, hg'⟩ := Finset.mem_image.mp hvfg_img
  have hv : v = f (g' - g) := by
    rw [map_sub, hg']; abel
  refine ⟨c, g' - g, ?_⟩
  apply mapFrac_injective (k := k) f hf
  rw [map_mul, mapFrac_base, mapFrac_monoVal, ← hv]
  exact huv

end Functoriality

end GroupField

/-! ## Section 3: One-Variable Puiseux Quotient `Defect F ℚ` is Free Abelian -/

section Puiseux

open Polynomial UniqueFactorizationMonoid

variable (F : Type) [Field F]

/-- Monic irreducible polynomials in `F[X]` other than `X`. -/
abbrev IrredNonX : Type :=
  {p : Polynomial F // p.Monic ∧ Irreducible p ∧ p ≠ Polynomial.X}

def polyToAdd : Polynomial F →+* AddMonoidAlgebra F ℤ :=
  Polynomial.eval₂RingHom
    (AddMonoidAlgebra.singleZeroRingHom : F →+* AddMonoidAlgebra F ℤ)
    (AddMonoidAlgebra.single (1 : ℤ) (1 : F))

lemma single_one_pow (n : ℕ) :
    (AddMonoidAlgebra.single (1 : ℤ) (1 : F)) ^ n = AddMonoidAlgebra.single (n : ℤ) (1 : F) := by
  induction n with
  | zero => exact pow_zero _
  | succ n ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one, Nat.cast_succ]

lemma polyToAdd_C (c : F) : polyToAdd F (Polynomial.C c) = AddMonoidAlgebra.single (0 : ℤ) c := by
  change Polynomial.eval₂ (AddMonoidAlgebra.singleZeroRingHom : F →+* AddMonoidAlgebra F ℤ)
    (AddMonoidAlgebra.single (1 : ℤ) (1 : F)) (Polynomial.C c) = _
  rw [Polynomial.eval₂_C]
  rfl

lemma polyToAdd_X : polyToAdd F Polynomial.X = AddMonoidAlgebra.single (1 : ℤ) (1 : F) := by
  change Polynomial.eval₂ (AddMonoidAlgebra.singleZeroRingHom : F →+* AddMonoidAlgebra F ℤ)
    (AddMonoidAlgebra.single (1 : ℤ) (1 : F)) Polynomial.X = _
  rw [Polynomial.eval₂_X]

lemma polyToAdd_monomial (n : ℕ) (c : F) :
    polyToAdd F (Polynomial.monomial n c) = AddMonoidAlgebra.single (n : ℤ) c := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyToAdd_C, polyToAdd_X,
    single_one_pow, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

lemma polyToAdd_coeff_nat (p : Polynomial F) (n : ℕ) :
    (polyToAdd F p).coeff (n : ℤ) = p.coeff n := by
  have hsum : polyToAdd F p = ∑ i ∈ p.support, polyToAdd F (Polynomial.monomial i (p.coeff i)) := by
    conv_lhs => rw [p.as_sum_support]
    rw [map_sum]
  rw [hsum]
  have h1 := congrArg (fun f : ℤ →₀ F => f (n : ℤ))
    (map_sum (AddMonoidAlgebra.coeffAddEquiv (R := F) (M := ℤ))
      (fun i => polyToAdd F (Polynomial.monomial i (p.coeff i))) p.support)
  change (AddMonoidAlgebra.coeffAddEquiv (R := F) (M := ℤ)
      (∑ i ∈ p.support, polyToAdd F (Polynomial.monomial i (p.coeff i)))) (n : ℤ) = _
  rw [h1, Finsupp.finsetSum_apply]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · change (polyToAdd F (Polynomial.monomial n (p.coeff n))).coeff (n : ℤ) = _
      rw [polyToAdd_monomial]
      change (Finsupp.single (n : ℤ) (p.coeff n)) (n : ℤ) = p.coeff n
      exact Finsupp.single_eq_same
    · intro i _ hne
      change (polyToAdd F (Polynomial.monomial i (p.coeff i))).coeff (n : ℤ) = 0
      rw [polyToAdd_monomial]
      have hzne : (i : ℤ) ≠ (n : ℤ) := fun h => hne (Int.ofNat.inj h)
      change (Finsupp.single (i : ℤ) (p.coeff i)) (n : ℤ) = 0
      exact Finsupp.single_eq_of_ne hzne.symm
    · intro h; exact (h hn).elim
  · have hzero : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [hzero]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    change (polyToAdd F (Polynomial.monomial i (p.coeff i))).coeff (n : ℤ) = 0
    rw [polyToAdd_monomial]
    have hzne : (i : ℤ) ≠ (n : ℤ) := fun h => hn (Int.ofNat.inj h ▸ hi)
    change (Finsupp.single (i : ℤ) (p.coeff i)) (n : ℤ) = 0
    exact Finsupp.single_eq_of_ne hzne.symm

lemma polyToAdd_injective : Function.Injective (polyToAdd F) := by
  intro p q h
  ext n
  rw [← polyToAdd_coeff_nat F p n, ← polyToAdd_coeff_nat F q n, h]

lemma exists_poly_of_nonneg_support (a : AddMonoidAlgebra F ℤ)
    (ha : ∀ z ∈ a.coeff.support, 0 ≤ z) : ∃ p : Polynomial F, polyToAdd F p = a := by
  let p : Polynomial F :=
    ∑ z ∈ a.coeff.support, Polynomial.monomial z.toNat (a.coeff z)
  refine ⟨p, ?_⟩
  rw [map_sum]
  have hsum : ∑ z ∈ a.coeff.support, polyToAdd F (Polynomial.monomial z.toNat (a.coeff z)) =
      ∑ z ∈ a.coeff.support, AddMonoidAlgebra.single z (a.coeff z) := by
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [polyToAdd_monomial, Int.toNat_of_nonneg (ha z hz)]
  rw [hsum]
  apply AddMonoidAlgebra.coeffEquiv.injective
  have h1 := map_sum (AddMonoidAlgebra.coeffAddEquiv (R := F) (M := ℤ))
    (fun z => AddMonoidAlgebra.single z (a.coeff z)) a.coeff.support
  change (∑ z ∈ a.coeff.support, AddMonoidAlgebra.single z (a.coeff z)).coeff = a.coeff
  rw [show (∑ z ∈ a.coeff.support, AddMonoidAlgebra.single z (a.coeff z)).coeff =
      ∑ z ∈ a.coeff.support, Finsupp.single z (a.coeff z) from h1]
  exact Finsupp.sum_single a.coeff

def fracPolyMap : FractionRing (Polynomial F) →+* GroupField F ℤ :=
  IsFractionRing.lift
    (g := (algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ)).comp (polyToAdd F))
    ((algMap_injective F ℤ).comp (polyToAdd_injective F))

lemma fracPolyMap_algMap (p : Polynomial F) :
    fracPolyMap F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) p) =
      algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ) (polyToAdd F p) :=
  IsFractionRing.lift_algebraMap _ p

lemma fracPolyMap_bijective : Function.Bijective (fracPolyMap F) := by
  refine ⟨RingHom.injective _, fun x => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra F ℤ) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  let S : Finset ℤ := a.coeff.support ∪ b.coeff.support
  let m : ℕ := S.sup (fun z => (-z).toNat)
  have hm : ∀ z ∈ S, 0 ≤ (m : ℤ) + z := by
    intro z hz
    have hle : (-z).toNat ≤ m := Finset.le_sup (f := fun z => (-z).toNat) hz
    omega
  let shift := AddMonoidAlgebra.single (m : ℤ) (1 : F)
  have hshift_supp : ∀ (u : AddMonoidAlgebra F ℤ),
      (∀ z ∈ u.coeff.support, z ∈ S) → ∀ w ∈ (shift * u).coeff.support, 0 ≤ w := by
    intro u hu w hw
    have hne : (shift * u).coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
    have hcoeff : (shift * u).coeff w = (1 : F) * u.coeff (w - (m : ℤ)) := by
      have := coeff_single_mul (m : ℤ) (w - (m : ℤ)) (1 : F) u
      simpa [shift, add_sub_cancel] using this
    rw [hcoeff, one_mul] at hne
    have hmem : w - (m : ℤ) ∈ S := hu _ (Finsupp.mem_support_iff.mpr hne)
    have := hm (w - (m : ℤ)) hmem
    omega
  obtain ⟨p, hp⟩ := exists_poly_of_nonneg_support F (shift * a)
    (hshift_supp a (fun z hz => Finset.mem_union_left _ hz))
  obtain ⟨q, hq⟩ := exists_poly_of_nonneg_support F (shift * b)
    (hshift_supp b (fun z hz => Finset.mem_union_right _ hz))
  have hshift0 : algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ) shift ≠ 0 :=
    monoVal_ne_zero F ℤ (m : ℤ)
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hq
    have h1 : algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ) (shift * b) = 0 := by
      rw [← hq, map_zero]
    rw [map_mul] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact hshift0 h
    · exact hb0 (algMap_injective F ℤ (by simpa using h))
  refine ⟨algebraMap (Polynomial F) (FractionRing (Polynomial F)) p /
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) q, ?_⟩
  rw [map_div₀, fracPolyMap_algMap, fracPolyMap_algMap, hp, hq, map_mul, map_mul,
    mul_div_mul_left _ _ hshift0]

def fracPolyEquiv : FractionRing (Polynomial F) ≃+* GroupField F ℤ :=
  RingEquiv.ofBijective (fracPolyMap F) (fracPolyMap_bijective F)

lemma fracPolyEquiv_algMap (p : Polynomial F) :
    fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) p) =
      algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ) (polyToAdd F p) :=
  fracPolyMap_algMap F p

lemma fracPolyEquiv_C (c : F) :
    fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) (Polynomial.C c)) =
      baseMap F ℤ c := by
  rw [fracPolyEquiv_algMap, polyToAdd_C, baseMap_apply]

lemma fracPolyEquiv_X :
    fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) Polynomial.X) =
      monoVal F ℤ 1 := by
  rw [fracPolyEquiv_algMap, polyToAdd_X, monoVal]

/-- Valuation of a nonzero polynomial at all monic irreducibles other than `X`. -/
def polyVal (p : Polynomial F) : IrredNonX F →₀ ℤ :=
  Finsupp.ofSupportFinite
    (fun q : IrredNonX F => ((normalizedFactors p).count q.1 : ℤ))
    (by
      have hsub : Function.support (fun q : IrredNonX F => ((normalizedFactors p).count q.1 : ℤ)) ⊆
          Subtype.val ⁻¹' ((normalizedFactors p).toFinset : Set (Polynomial F)) := by
        intro q hq
        simp only [Function.mem_support, ne_eq, Int.natCast_eq_zero, Multiset.count_eq_zero,
          not_not] at hq
        exact Multiset.mem_toFinset.mpr hq
      exact (((normalizedFactors p).toFinset.finite_toSet).preimage
        (Subtype.val_injective.injOn)).subset hsub)

@[simp] lemma polyVal_apply (p : Polynomial F) (q : IrredNonX F) :
    polyVal F p q = ((normalizedFactors p).count q.1 : ℤ) := rfl

lemma polyVal_mul {p r : Polynomial F} (hp : p ≠ 0) (hr : r ≠ 0) :
    polyVal F (p * r) = polyVal F p + polyVal F r := by
  ext q
  simp only [polyVal_apply, Finsupp.add_apply, normalizedFactors_mul hp hr, Multiset.count_add,
    Nat.cast_add]

lemma polyVal_one : polyVal F 1 = 0 := by
  ext q; simp

lemma polyVal_C {c : F} (hc : c ≠ 0) : polyVal F (Polynomial.C c) = 0 := by
  ext q
  simp only [polyVal_apply, Finsupp.zero_apply, Int.natCast_eq_zero]
  rw [normalizedFactors_of_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))]
  simp

lemma polyVal_X : polyVal F Polynomial.X = 0 := by
  ext q
  simp only [polyVal_apply, Finsupp.zero_apply, Int.natCast_eq_zero]
  have hX : Irreducible (Polynomial.X : Polynomial F) := Polynomial.irreducible_X
  have hnormX : normalize (Polynomial.X : Polynomial F) = Polynomial.X :=
    Polynomial.monic_X.normalize_eq_self
  rw [normalizedFactors_irreducible hX, hnormX, Multiset.count_singleton]
  simp [q.2.2.2]

lemma polyVal_irred (q : IrredNonX F) : polyVal F q.1 = Finsupp.single q 1 := by
  ext r
  simp only [polyVal_apply, Finsupp.single_apply]
  rw [normalizedFactors_irreducible q.2.2.1, q.2.1.normalize_eq_self, Multiset.count_singleton]
  by_cases h : q = r
  · subst h; simp
  · have hval : q.1 ≠ r.1 := fun heq => h (Subtype.ext heq)
    simp [h, Ne.symm hval]

lemma polyVal_eq_iff_monSubgroup {p r : Polynomial F} (hp : p ≠ 0) (hr : r ≠ 0) :
    polyVal F p = polyVal F r ↔
      ∃ (c : Fˣ) (k : ℤ),
        fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) p /
          algebraMap (Polynomial F) (FractionRing (Polynomial F)) r) =
          baseMap F ℤ (c : F) * monoVal F ℤ k := by
  constructor
  · intro hval
    have hcount_neX : ∀ u : Polynomial F, u ≠ Polynomial.X →
        (normalizedFactors p).count u = (normalizedFactors r).count u := by
      intro u hu
      by_cases hp_mem : u ∈ normalizedFactors p
      · have hirr : Irreducible u := irreducible_of_normalized_factor u hp_mem
        have hmon : u.Monic :=
          (Polynomial.normalize_eq_self_iff_monic hirr.ne_zero).mp (normalize_normalized_factor u hp_mem)
        have := congrArg (fun f => f ⟨u, hmon, hirr, hu⟩) hval
        exact Int.ofNat.inj this
      · by_cases hr_mem : u ∈ normalizedFactors r
        · have hirr : Irreducible u := irreducible_of_normalized_factor u hr_mem
          have hmon : u.Monic :=
            (Polynomial.normalize_eq_self_iff_monic hirr.ne_zero).mp (normalize_normalized_factor u hr_mem)
          have := congrArg (fun f => f ⟨u, hmon, hirr, hu⟩) hval
          exact Int.ofNat.inj this
        · rw [Multiset.count_eq_zero.mpr hp_mem, Multiset.count_eq_zero.mpr hr_mem]
    let a := (normalizedFactors p).count (Polynomial.X : Polynomial F)
    let b := (normalizedFactors r).count (Polynomial.X : Polynomial F)
    have hms : normalizedFactors p + Multiset.replicate b Polynomial.X =
        normalizedFactors r + Multiset.replicate a Polynomial.X := by
      ext u
      simp only [Multiset.count_add, Multiset.count_replicate]
      by_cases hu : u = Polynomial.X
      · subst hu; simp [a, b, add_comm]
      · simp [Ne.symm hu, hcount_neX u hu]
    have hprod_eq : (normalizedFactors p).prod * Polynomial.X ^ b =
        (normalizedFactors r).prod * Polynomial.X ^ a := by
      have := congrArg Multiset.prod hms
      simpa [Multiset.prod_add, Multiset.prod_replicate] using this
    obtain ⟨u₁, hu₁⟩ := prod_normalizedFactors hp
    obtain ⟨u₂, hu₂⟩ := prod_normalizedFactors hr
    obtain ⟨c₁, hc₁u, hc₁⟩ := Polynomial.isUnit_iff.mp u₁.isUnit
    obtain ⟨c₂, hc₂u, hc₂⟩ := Polynomial.isUnit_iff.mp u₂.isUnit
    have hc₁_ne : c₁ ≠ 0 := hc₁u.ne_zero
    have hc₂_ne : c₂ ≠ 0 := hc₂u.ne_zero
    have hpoly : p * Polynomial.C c₂ * Polynomial.X ^ b =
        r * Polynomial.C c₁ * Polynomial.X ^ a := by
      calc
        p * Polynomial.C c₂ * Polynomial.X ^ b
            = ((normalizedFactors p).prod * Polynomial.C c₁) * Polynomial.C c₂ * Polynomial.X ^ b := by
              rw [hc₁, hu₁]
        _ = ((normalizedFactors p).prod * Polynomial.X ^ b) * (Polynomial.C c₁ * Polynomial.C c₂) := by
              ring
        _ = ((normalizedFactors r).prod * Polynomial.X ^ a) * (Polynomial.C c₁ * Polynomial.C c₂) := by
              rw [hprod_eq]
        _ = ((normalizedFactors r).prod * Polynomial.C c₂) * Polynomial.C c₁ * Polynomial.X ^ a := by
              ring
        _ = r * Polynomial.C c₁ * Polynomial.X ^ a := by rw [hc₂, hu₂]
    let c : Fˣ := Units.mk0 c₁ hc₁_ne * (Units.mk0 c₂ hc₂_ne)⁻¹
    refine ⟨c, (a : ℤ) - (b : ℤ), ?_⟩
    have hmap := congrArg (fun t => fracPolyEquiv F
      (algebraMap (Polynomial F) (FractionRing (Polynomial F)) t)) hpoly
    simp only [map_mul, map_pow, fracPolyEquiv_C, fracPolyEquiv_X] at hmap
    have hr_ne : fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) r) ≠ 0 := by
      intro h0
      have h1 : algebraMap (Polynomial F) (FractionRing (Polynomial F)) r = 0 :=
        (fracPolyEquiv F).injective (h0.trans (map_zero _).symm)
      exact hr (IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F))
        (h1.trans (map_zero _).symm))
    have hc₂_map_ne : baseMap F ℤ c₂ ≠ 0 :=
      fun h0 => hc₂_ne (baseMap_injective F ℤ (h0.trans (map_zero _).symm))
    have hXb_ne : monoVal F ℤ 1 ^ b ≠ 0 := pow_ne_zero b (monoVal_ne_zero F ℤ 1)
    have hmono_pow : ∀ n : ℕ, monoVal F ℤ 1 ^ n = monoVal F ℤ (n : ℤ) := fun n => by
      simp only [monoVal, ← map_pow, single_one_pow]
    have hdiv : fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) p) /
        fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) r) =
        (baseMap F ℤ c₁ / baseMap F ℤ c₂) * (monoVal F ℤ 1 ^ a / monoVal F ℤ 1 ^ b) := by
      rw [div_mul_div_comm, div_eq_div_iff hr_ne (mul_ne_zero hc₂_map_ne hXb_ne)]
      calc
        fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) p) *
            (baseMap F ℤ c₂ * monoVal F ℤ 1 ^ b)
            = fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) p) *
              baseMap F ℤ c₂ * monoVal F ℤ 1 ^ b := by ring
        _ = fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) r) *
              baseMap F ℤ c₁ * monoVal F ℤ 1 ^ a := hmap
        _ = baseMap F ℤ c₁ * monoVal F ℤ 1 ^ a *
              fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) r) := by ring
    rw [map_div₀, hdiv]
    have hc_eq : baseMap F ℤ (c : F) = baseMap F ℤ c₁ / baseMap F ℤ c₂ := by
      change baseMap F ℤ (c₁ * c₂⁻¹) = _
      rw [map_mul, map_inv₀, div_eq_mul_inv]
    have hpow_eq : monoVal F ℤ ((a : ℤ) - (b : ℤ)) = monoVal F ℤ 1 ^ a / monoVal F ℤ 1 ^ b := by
      rw [hmono_pow a, hmono_pow b, eq_div_iff (monoVal_ne_zero F ℤ (b : ℤ)), ← monoVal_add,
        sub_add_cancel]
    rw [hc_eq, hpow_eq]
  · rintro ⟨c, k, h⟩
    have hr_ne : fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) r) ≠ 0 := by
      intro h0
      have h1 : algebraMap (Polynomial F) (FractionRing (Polynomial F)) r = 0 :=
        (fracPolyEquiv F).injective (h0.trans (map_zero _).symm)
      exact hr (IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F))
        (h1.trans (map_zero _).symm))
    rw [map_div₀, div_eq_iff hr_ne] at h
    let m : ℕ := (-k).toNat
    have hkm : 0 ≤ k + (m : ℤ) := by omega
    let n : ℕ := (k + (m : ℤ)).toNat
    have hkn : k + (m : ℤ) = (n : ℤ) := (Int.toNat_of_nonneg hkm).symm
    have hmul := congrArg (fun t => t * monoVal F ℤ (m : ℤ)) h
    have hmono_pow : ∀ l : ℕ, monoVal F ℤ (l : ℤ) =
        fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) (Polynomial.X ^ l)) := fun l => by
      rw [map_pow, map_pow, fracPolyEquiv_X]; simp only [monoVal, ← map_pow, single_one_pow]
    have hlhs : fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) p) *
        monoVal F ℤ (m : ℤ) =
        fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) (p * Polynomial.X ^ m)) := by
      rw [hmono_pow m, ← map_mul, ← map_mul]
    have hrhs : (baseMap F ℤ (c : F) * monoVal F ℤ k *
        fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) r)) *
        monoVal F ℤ (m : ℤ) =
        fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F))
          (Polynomial.C (c : F) * Polynomial.X ^ n * r)) := by
      have hk_add : monoVal F ℤ k * monoVal F ℤ (m : ℤ) = monoVal F ℤ (n : ℤ) := by
        rw [← monoVal_add, hkn]
      calc
        _ = baseMap F ℤ (c : F) * (monoVal F ℤ k * monoVal F ℤ (m : ℤ)) *
            fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) r) := by ring
        _ = baseMap F ℤ (c : F) * monoVal F ℤ (n : ℤ) *
            fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) r) := by rw [hk_add]
        _ = _ := by rw [← fracPolyEquiv_C, hmono_pow n]; simp only [map_mul]
    rw [hlhs, hrhs] at hmul
    have hpeq : p * Polynomial.X ^ m = Polynomial.C (c : F) * Polynomial.X ^ n * r :=
      IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F))
        ((fracPolyEquiv F).injective hmul)
    have hXm : (Polynomial.X : Polynomial F) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
    have hXn : (Polynomial.X : Polynomial F) ^ n ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
    have hCc : Polynomial.C (c : F) ≠ 0 := Polynomial.C_ne_zero.mpr c.ne_zero
    have hv := congrArg (polyVal F) hpeq
    rw [polyVal_mul F hp hXm, polyVal_mul F (mul_ne_zero hCc hXn) hr,
      polyVal_mul F hCc hXn, polyVal_C F c.ne_zero] at hv
    have hpowX : ∀ l : ℕ, polyVal F ((Polynomial.X : Polynomial F) ^ l) = 0 := fun l => by
      induction l with
      | zero => simpa using polyVal_one F
      | succ l ih =>
        rw [pow_succ, polyVal_mul F (pow_ne_zero l Polynomial.X_ne_zero) Polynomial.X_ne_zero,
          ih, polyVal_X, add_zero]
    rw [hpowX m, hpowX n, add_zero, zero_add, zero_add] at hv
    exact hv

/-- Multiplicative homomorphism from `(GroupField F ℤ)ˣ` to `Multiplicative (IrredNonX F →₀ ℤ)`. -/
def fracValHom : (GroupField F ℤ)ˣ →* Multiplicative (IrredNonX F →₀ ℤ) where
  toFun u :=
    let pr := Classical.choose (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (u : GroupField F ℤ)))
    let q := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (u : GroupField F ℤ))))
    Multiplicative.ofAdd (polyVal F pr - polyVal F q)
  map_one' := by
    let a := Classical.choose (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm ((1 : (GroupField F ℤ)ˣ) : GroupField F ℤ)))
    let b := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm ((1 : (GroupField F ℤ)ˣ) : GroupField F ℤ))))
    have hspec : b ∈ nonZeroDivisors (Polynomial F) ∧
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) a /
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) b =
        (fracPolyEquiv F).symm ((1 : (GroupField F ℤ)ˣ) : GroupField F ℤ) :=
      Classical.choose_spec (Classical.choose_spec
        (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm ((1 : (GroupField F ℤ)ˣ) : GroupField F ℤ))))
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hspec.1
    have h1 : algebraMap (Polynomial F) (FractionRing (Polynomial F)) a =
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) b := by
      have hne : algebraMap (Polynomial F) (FractionRing (Polynomial F)) b ≠ 0 :=
        fun h => hb0 (IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F)) (h.trans (map_zero _).symm))
      have hab : algebraMap (Polynomial F) (FractionRing (Polynomial F)) a /
          algebraMap (Polynomial F) (FractionRing (Polynomial F)) b = 1 := by
        simpa using hspec.2
      exact (div_eq_one_iff_eq hne).mp hab
    have hab_eq : a = b := IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F)) h1
    change Multiplicative.ofAdd (polyVal F a - polyVal F b) = 1
    rw [hab_eq, sub_self]; rfl
  map_mul' u v := by
    let au := Classical.choose (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (u : GroupField F ℤ)))
    let bu := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (u : GroupField F ℤ))))
    have hspec_u : bu ∈ nonZeroDivisors (Polynomial F) ∧
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) au /
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) bu =
        (fracPolyEquiv F).symm (u : GroupField F ℤ) :=
      Classical.choose_spec (Classical.choose_spec
        (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (u : GroupField F ℤ))))
    let av := Classical.choose (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (v : GroupField F ℤ)))
    let bv := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (v : GroupField F ℤ))))
    have hspec_v : bv ∈ nonZeroDivisors (Polynomial F) ∧
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) av /
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) bv =
        (fracPolyEquiv F).symm (v : GroupField F ℤ) :=
      Classical.choose_spec (Classical.choose_spec
        (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (v : GroupField F ℤ))))
    let auv := Classical.choose (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm ((u * v : (GroupField F ℤ)ˣ) : GroupField F ℤ)))
    let buv := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm ((u * v : (GroupField F ℤ)ˣ) : GroupField F ℤ))))
    have hspec_uv : buv ∈ nonZeroDivisors (Polynomial F) ∧
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) auv /
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) buv =
        (fracPolyEquiv F).symm ((u * v : (GroupField F ℤ)ˣ) : GroupField F ℤ) :=
      Classical.choose_spec (Classical.choose_spec
        (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm ((u * v : (GroupField F ℤ)ˣ) : GroupField F ℤ))))
    have hbu0 : bu ≠ 0 := nonZeroDivisors.ne_zero hspec_u.1
    have hbv0 : bv ≠ 0 := nonZeroDivisors.ne_zero hspec_v.1
    have hbuv0 : buv ≠ 0 := nonZeroDivisors.ne_zero hspec_uv.1
    have hau0 : au ≠ 0 := by
      intro h0
      have h1 := hspec_u.2
      rw [h0, map_zero, zero_div] at h1
      exact u.ne_zero ((fracPolyEquiv F).symm.injective (h1.symm.trans (map_zero _).symm))
    have hav0 : av ≠ 0 := by
      intro h0
      have h1 := hspec_v.2
      rw [h0, map_zero, zero_div] at h1
      exact v.ne_zero ((fracPolyEquiv F).symm.injective (h1.symm.trans (map_zero _).symm))
    have hauv0 : auv ≠ 0 := by
      intro h0
      have h1 := hspec_uv.2
      rw [h0, map_zero, zero_div] at h1
      exact (u * v).ne_zero ((fracPolyEquiv F).symm.injective (h1.symm.trans (map_zero _).symm))
    have heq : auv * (bu * bv) = (au * av) * buv := by
      apply IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F))
      have h1 : algebraMap (Polynomial F) (FractionRing (Polynomial F)) auv /
          algebraMap (Polynomial F) (FractionRing (Polynomial F)) buv =
          (algebraMap (Polynomial F) (FractionRing (Polynomial F)) au /
            algebraMap (Polynomial F) (FractionRing (Polynomial F)) bu) *
          (algebraMap (Polynomial F) (FractionRing (Polynomial F)) av /
            algebraMap (Polynomial F) (FractionRing (Polynomial F)) bv) := by
        rw [hspec_uv.2, hspec_u.2, hspec_v.2, Units.val_mul, map_mul]
      rw [div_mul_div_comm, ← map_mul, ← map_mul] at h1
      have hne1 : algebraMap (Polynomial F) (FractionRing (Polynomial F)) buv ≠ 0 :=
        fun h => hbuv0 (IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F)) (h.trans (map_zero _).symm))
      have hne2 : algebraMap (Polynomial F) (FractionRing (Polynomial F)) (bu * bv) ≠ 0 :=
        fun h => mul_ne_zero hbu0 hbv0
          (IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F)) (h.trans (map_zero _).symm))
      rw [div_eq_div_iff hne1 hne2] at h1
      simpa only [map_mul] using h1
    have hv := congrArg (polyVal F) heq
    rw [polyVal_mul F hauv0 (mul_ne_zero hbu0 hbv0), polyVal_mul F hbu0 hbv0,
      polyVal_mul F (mul_ne_zero hau0 hav0) hbuv0, polyVal_mul F hau0 hav0] at hv
    change Multiplicative.ofAdd (polyVal F auv - polyVal F buv) =
      Multiplicative.ofAdd (polyVal F au - polyVal F bu) *
      Multiplicative.ofAdd (polyVal F av - polyVal F bv)
    rw [← ofAdd_add]
    congr 1
    ext q
    have hq := congrArg (fun f => f q) hv
    simp only [Finsupp.add_apply] at hq
    simp only [Finsupp.sub_apply, Finsupp.add_apply]
    linarith

lemma fracValHom_of_div {u : (GroupField F ℤ)ˣ} {p r : Polynomial F}
    (hp : p ≠ 0) (hr : r ≠ 0)
    (h : (fracPolyEquiv F).symm (u : GroupField F ℤ) =
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) p /
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) r) :
    fracValHom F u = Multiplicative.ofAdd (polyVal F p - polyVal F r) := by
  let a := Classical.choose (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (u : GroupField F ℤ)))
  let b := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (u : GroupField F ℤ))))
  have hspec : b ∈ nonZeroDivisors (Polynomial F) ∧
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) a /
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) b =
      (fracPolyEquiv F).symm (u : GroupField F ℤ) :=
    Classical.choose_spec (Classical.choose_spec
      (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (u : GroupField F ℤ))))
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hspec.1
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := hspec.2
    rw [h0, map_zero, zero_div] at h1
    exact u.ne_zero ((fracPolyEquiv F).symm.injective (h1.symm.trans (map_zero _).symm))
  have heq : a * r = p * b := by
    apply IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F))
    have h1 := hspec.2.trans h
    have hnb : algebraMap (Polynomial F) (FractionRing (Polynomial F)) b ≠ 0 :=
      fun h0 => hb0 (IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F)) (h0.trans (map_zero _).symm))
    have hnr : algebraMap (Polynomial F) (FractionRing (Polynomial F)) r ≠ 0 :=
      fun h0 => hr (IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F)) (h0.trans (map_zero _).symm))
    rw [div_eq_div_iff hnb hnr] at h1
    simpa only [map_mul] using h1
  have hv := congrArg (polyVal F) heq
  rw [polyVal_mul F ha0 hr, polyVal_mul F hp hb0] at hv
  change Multiplicative.ofAdd (polyVal F a - polyVal F b) = Multiplicative.ofAdd (polyVal F p - polyVal F r)
  congr 1
  ext q
  have hq := congrArg (fun f => f q) hv
  simp only [Finsupp.add_apply] at hq
  simp only [Finsupp.sub_apply]
  linarith

lemma fracValHom_poly {p : Polynomial F} (hp : p ≠ 0) :
    let u : (GroupField F ℤ)ˣ :=
      Units.mk0 (algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ) (polyToAdd F p))
        (fun h => hp (polyToAdd_injective F (algMap_injective F ℤ (by rw [map_zero, map_zero]; exact h))))
    fracValHom F u = Multiplicative.ofAdd (polyVal F p) := by
  intro u
  have h1 : (fracPolyEquiv F).symm (u : GroupField F ℤ) =
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) p /
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) 1 := by
    rw [map_one, div_one]
    apply (fracPolyEquiv F).injective
    rw [RingEquiv.apply_symm_apply, fracPolyEquiv_algMap]
    rfl
  rw [fracValHom_of_div F hp one_ne_zero h1, polyVal_one, sub_zero]

lemma fracValHom_ker : (fracValHom F).ker = monSubgroup F ℤ := by
  ext u
  rw [MonoidHom.mem_ker]
  let a := Classical.choose (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (u : GroupField F ℤ)))
  let b := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (u : GroupField F ℤ))))
  have hspec : b ∈ nonZeroDivisors (Polynomial F) ∧
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) a /
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) b =
      (fracPolyEquiv F).symm (u : GroupField F ℤ) :=
    Classical.choose_spec (Classical.choose_spec
      (IsFractionRing.div_surjective (A := Polynomial F) ((fracPolyEquiv F).symm (u : GroupField F ℤ))))
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hspec.1
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := hspec.2
    rw [h0, map_zero, zero_div] at h1
    exact u.ne_zero ((fracPolyEquiv F).symm.injective (h1.symm.trans (map_zero _).symm))
  have hval : fracValHom F u = Multiplicative.ofAdd (polyVal F a - polyVal F b) :=
    fracValHom_of_div F ha0 hb0 hspec.2.symm
  rw [hval]
  have hiff1 : Multiplicative.ofAdd (polyVal F a - polyVal F b) = 1 ↔ polyVal F a = polyVal F b := by
    constructor
    · intro h
      have h0 : polyVal F a - polyVal F b = 0 := Multiplicative.ofAdd.injective h
      exact sub_eq_zero.mp h0
    · intro h; rw [h, sub_self]; rfl
  rw [hiff1, polyVal_eq_iff_monSubgroup F ha0 hb0]
  have hu : fracPolyEquiv F (algebraMap (Polynomial F) (FractionRing (Polynomial F)) a /
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) b) = (u : GroupField F ℤ) := by
    rw [hspec.2, RingEquiv.apply_symm_apply]
  rw [hu]
  rfl

lemma fracValHom_surjective : Function.Surjective (fracValHom F) := by
  intro y
  let x : IrredNonX F →₀ ℤ := Multiplicative.toAdd y
  suffices h : ∀ z : IrredNonX F →₀ ℤ, ∃ u : (GroupField F ℤ)ˣ,
      fracValHom F u = Multiplicative.ofAdd z from h x
  intro z
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨1, by rw [map_one]; rfl⟩
  | add z₁ z₂ h₁ h₂ =>
    rcases h₁ with ⟨u₁, hu₁⟩
    rcases h₂ with ⟨u₂, hu₂⟩
    exact ⟨u₁ * u₂, by rw [map_mul, hu₁, hu₂, ← ofAdd_add]⟩
  | single q n =>
    let u : (GroupField F ℤ)ˣ :=
      Units.mk0 (algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ) (polyToAdd F q.1))
        (fun h => q.2.2.1.ne_zero (polyToAdd_injective F (algMap_injective F ℤ (by simpa using h))))
    refine ⟨u ^ n, ?_⟩
    rw [map_zpow, fracValHom_poly F q.2.2.1.ne_zero, polyVal_irred F q, ← ofAdd_zsmul,
      Finsupp.smul_single, smul_eq_mul, mul_one]

def stageIso : Defect F ℤ ≃+ (IrredNonX F →₀ ℤ) :=
  let mulIso : ((GroupField F ℤ)ˣ ⧸ monSubgroup F ℤ) ≃* Multiplicative (IrredNonX F →₀ ℤ) :=
    (QuotientGroup.quotientMulEquivOfEq (fracValHom_ker F).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (fracValHom F) (fracValHom_surjective F))
  { toFun := fun x => Multiplicative.toAdd (mulIso (Defect.toQuot x))
    invFun := fun f => Defect.ofQuot (mulIso.symm (Multiplicative.ofAdd f))
    left_inv := fun x => by
      change Defect.ofQuot (mulIso.symm (mulIso (Defect.toQuot x))) = x
      rw [mulIso.symm_apply_apply]; rfl
    right_inv := fun f => by
      change Multiplicative.toAdd (mulIso (mulIso.symm (Multiplicative.ofAdd f))) = f
      rw [mulIso.apply_symm_apply]; rfl
    map_add' := fun x y => by
      rw [Defect.add_def, Defect.toQuot_ofQuot, map_mul]; rfl }

lemma stageIso_mk (u : (GroupField F ℤ)ˣ) :
    stageIso F (Defect.mk u) = Multiplicative.toAdd (fracValHom F u) := rfl

lemma stageIso_poly {p : Polynomial F} (hp : p ≠ 0) :
    let u : (GroupField F ℤ)ˣ :=
      Units.mk0 (algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ) (polyToAdd F p))
        (fun h => hp (polyToAdd_injective F (algMap_injective F ℤ (by simpa using h))))
    stageIso F (Defect.mk u) = polyVal F p := by
  intro u
  rw [stageIso_mk, fracValHom_poly F hp]
  rfl

/-- Multiplication by `d > 0` on `ℤ`. -/
def mulD (d : ℕ) : ℤ →+ ℤ where
  toFun m := (d : ℤ) * m
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

lemma mulD_injective {d : ℕ} (hd : 0 < d) : Function.Injective (mulD d) := by
  intro a b h
  have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
  exact mul_left_cancel₀ hd0 h

lemma mapAlg_mulD_polyToAdd (d : ℕ) (p : Polynomial F) :
    mapAlg (k := F) (mulD d) (polyToAdd F p) = polyToAdd F (p.comp (Polynomial.X ^ d)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, Polynomial.add_comp, map_add, ihp, ihq]
  | monomial n c =>
    rw [polyToAdd_monomial, mapAlg_single, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      map_mul, map_pow, map_pow, polyToAdd_C, polyToAdd_X]
    change AddMonoidAlgebra.single ((d : ℤ) * (n : ℤ)) c =
      AddMonoidAlgebra.single (0 : ℤ) c *
      ((AddMonoidAlgebra.single (1 : ℤ) (1 : F)) ^ d) ^ n
    rw [← pow_mul, single_one_pow, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    congr 1

lemma stageIso_mapDefect_mulD {d : ℕ} (hd : 0 < d) (p : IrredNonX F) :
    stageIso F (mapDefect (k := F) (mulD d) (mulD_injective hd)
      ((stageIso F).symm (Finsupp.single p 1))) = polyVal F (p.1.comp (Polynomial.X ^ d)) := by
  let u : (GroupField F ℤ)ˣ :=
    Units.mk0 (algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ) (polyToAdd F p.1))
      (fun h => p.2.2.1.ne_zero (polyToAdd_injective F (algMap_injective F ℤ (by rw [map_zero, map_zero]; exact h))))
  have hu : (stageIso F).symm (Finsupp.single p 1) = Defect.mk u := by
    apply (stageIso F).injective
    rw [AddEquiv.apply_symm_apply, stageIso_poly F p.2.2.1.ne_zero, polyVal_irred]
  rw [hu]
  have hcomp_ne : p.1.comp (Polynomial.X ^ d) ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
    have hpos : 0 < p.1.natDegree := p.2.2.1.natDegree_pos
    exact (mul_ne_zero hpos.ne' hd.ne') hdeg
  let u' : (GroupField F ℤ)ˣ :=
    Units.mk0 (algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ)
      (polyToAdd F (p.1.comp (Polynomial.X ^ d))))
      (fun h => hcomp_ne (polyToAdd_injective F (algMap_injective F ℤ (by rw [map_zero, map_zero]; exact h))))
  have hmap_u : Units.map (mapFrac (k := F) (mulD d) (mulD_injective hd)).toMonoidHom u = u' := by
    apply Units.ext
    change mapFrac (k := F) (mulD d) (mulD_injective hd)
        (algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ) (polyToAdd F p.1)) =
      algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ) (polyToAdd F (p.1.comp (Polynomial.X ^ d)))
    rw [mapFrac_algMap, mapAlg_mulD_polyToAdd]
  have hdef : mapDefect (k := F) (mulD d) (mulD_injective hd) (Defect.mk u) = Defect.mk u' := by
    rw [mapDefect_mk, hmap_u]
  rw [hdef, stageIso_poly F hcomp_ne]

/-! ### Characteristic-zero squarefree substitution and splitting -/

section CharZeroSplitting

variable [CharZero F]

omit [CharZero F] in
lemma eval_zero_ne_zero_of_irredNonX (p : IrredNonX F) : p.1.eval 0 ≠ 0 := by
  intro h0
  have hdvd : Polynomial.X ∣ p.1 := Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])
  obtain ⟨r, hr⟩ := hdvd
  rcases p.2.2.1.isUnit_or_isUnit hr with hX | hr_unit
  · exact Polynomial.irreducible_X.not_isUnit hX
  · obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hr_unit
    have hlead : p.1.leadingCoeff = c := by
      rw [hr, ← hc, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul,
        Polynomial.leadingCoeff_C]
    have hc1 : c = 1 := by rw [← hlead, p.2.1.leadingCoeff]
    rw [hc1, map_one] at hc
    rw [← hc, mul_one] at hr
    exact p.2.2.2 hr

lemma comp_X_pow_squarefree {d : ℕ} (hd : 0 < d) (p : IrredNonX F) :
    Squarefree (p.1.comp (Polynomial.X ^ d)) := by
  have hsep : p.1.Separable := p.2.2.1.separable
  rcases hsep with ⟨A, B, hAB⟩
  let φ : Polynomial F →+* Polynomial F :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ d)
  have hφ : ∀ r : Polynomial F, φ r = r.comp (Polynomial.X ^ d) := fun _ => rfl
  have hcop_comp : IsCoprime (p.1.comp (Polynomial.X ^ d))
      ((Polynomial.derivative p.1).comp (Polynomial.X ^ d)) := by
    refine ⟨A.comp (Polynomial.X ^ d), B.comp (Polynomial.X ^ d), ?_⟩
    have := congrArg φ hAB
    simpa [hφ] using this
  have hev : (p.1.comp (Polynomial.X ^ d)).eval 0 ≠ 0 := by
    rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hd.ne']
    exact eval_zero_ne_zero_of_irredNonX F p
  have hcop_X : IsCoprime (p.1.comp (Polynomial.X ^ d)) Polynomial.X := by
    have hdivX : Polynomial.X ∣ (p.1.comp (Polynomial.X ^ d)) -
        Polynomial.C ((p.1.comp (Polynomial.X ^ d)).eval 0) := by
      rw [Polynomial.X_dvd_iff]
      simp [Polynomial.coeff_zero_eq_eval_zero]
    obtain ⟨Q, hQ⟩ := hdivX
    refine ⟨Polynomial.C ((p.1.comp (Polynomial.X ^ d)).eval 0)⁻¹,
      -Polynomial.C ((p.1.comp (Polynomial.X ^ d)).eval 0)⁻¹ * Q, ?_⟩
    have h1 : p.1.comp (Polynomial.X ^ d) - Polynomial.X * Q =
        Polynomial.C ((p.1.comp (Polynomial.X ^ d)).eval 0) := by
      linear_combination hQ
    calc
      Polynomial.C ((p.1.comp (Polynomial.X ^ d)).eval 0)⁻¹ * (p.1.comp (Polynomial.X ^ d)) +
          (-Polynomial.C ((p.1.comp (Polynomial.X ^ d)).eval 0)⁻¹ * Q) * Polynomial.X
          = Polynomial.C ((p.1.comp (Polynomial.X ^ d)).eval 0)⁻¹ *
            (p.1.comp (Polynomial.X ^ d) - Polynomial.X * Q) := by ring
      _ = Polynomial.C ((p.1.comp (Polynomial.X ^ d)).eval 0)⁻¹ *
            Polynomial.C ((p.1.comp (Polynomial.X ^ d)).eval 0) := by rw [h1]
      _ = Polynomial.C (((p.1.comp (Polynomial.X ^ d)).eval 0)⁻¹ *
            (p.1.comp (Polynomial.X ^ d)).eval 0) := by rw [← map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hev, map_one]
  have hcop_Xpow : IsCoprime (p.1.comp (Polynomial.X ^ d)) (Polynomial.X ^ (d - 1)) :=
    hcop_X.pow_right
  have hd_ne : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hcop_Cd : IsCoprime (p.1.comp (Polynomial.X ^ d)) (Polynomial.C (d : F)) :=
    ⟨0, Polynomial.C (d : F)⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hd_ne, map_one]⟩
  have hderiv : Polynomial.derivative (p.1.comp (Polynomial.X ^ d)) =
      (Polynomial.derivative p.1).comp (Polynomial.X ^ d) *
      (Polynomial.C (d : F) * Polynomial.X ^ (d - 1)) := by
    rw [Polynomial.derivative_comp, Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
    ring
  have hsep_comp : (p.1.comp (Polynomial.X ^ d)).Separable := by
    change IsCoprime (p.1.comp (Polynomial.X ^ d)) (Polynomial.derivative (p.1.comp (Polynomial.X ^ d)))
    rw [hderiv]
    exact hcop_comp.mul_right (hcop_Cd.mul_right hcop_Xpow)
  exact hsep_comp.squarefree

omit [CharZero F] in
lemma comp_X_pow_ne_zero {d : ℕ} (hd : 0 < d) (p : IrredNonX F) :
    p.1.comp (Polynomial.X ^ d) ≠ 0 := by
  intro h0
  have hev := congrArg (Polynomial.eval 0) h0
  rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hd.ne',
    Polynomial.eval_zero] at hev
  exact eval_zero_ne_zero_of_irredNonX F p hev

omit [CharZero F] in
lemma comp_X_pow_not_isUnit {d : ℕ} (hd : 0 < d) (p : IrredNonX F) :
    ¬ IsUnit (p.1.comp (Polynomial.X ^ d)) := by
  intro hu
  have hdeg0 : (p.1.comp (Polynomial.X ^ d)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow] at hdeg0
  exact (mul_ne_zero p.2.2.1.natDegree_pos.ne' hd.ne') hdeg0

omit [CharZero F] in
lemma comp_X_pow_coprime {d : ℕ} {p₁ p₂ : IrredNonX F} (hne : p₁ ≠ p₂) :
    IsCoprime (p₁.1.comp (Polynomial.X ^ d)) (p₂.1.comp (Polynomial.X ^ d)) := by
  have hndvd : ¬ (p₁.1 ∣ p₂.1) := by
    intro hdvd
    obtain ⟨r, hr⟩ := hdvd
    rcases p₂.2.2.1.isUnit_or_isUnit hr with h1 | h2
    · exact p₁.2.2.1.not_isUnit h1
    · obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp h2
      have hlead : p₂.1.leadingCoeff = c := by
        rw [hr, ← hc, Polynomial.leadingCoeff_mul, p₁.2.1.leadingCoeff, one_mul,
          Polynomial.leadingCoeff_C]
      have hc1 : c = 1 := by rw [← hlead, p₂.2.1.leadingCoeff]
      rw [hc1, map_one] at hc
      rw [← hc, mul_one] at hr
      exact hne (Subtype.ext hr.symm)
  have hcop : IsCoprime p₁.1 p₂.1 := p₁.2.2.1.coprime_iff_not_dvd.mpr hndvd
  rcases hcop with ⟨A, B, hAB⟩
  let φ : Polynomial F →+* Polynomial F :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ d)
  refine ⟨A.comp (Polynomial.X ^ d), B.comp (Polynomial.X ^ d), ?_⟩
  have h1 := congrArg φ hAB
  rw [map_add, map_mul, map_mul, map_one] at h1
  exact h1

omit [CharZero F] in
lemma exists_unique_owner {d : ℕ} (_hd : 0 < d) (q : IrredNonX F) :
    ∃! p : IrredNonX F, q.1 ∣ p.1.comp (Polynomial.X ^ d) := by
  have : Fact (Irreducible q.1) := ⟨q.2.2.1⟩
  let y : AdjoinRoot q.1 := AdjoinRoot.root q.1
  have hmin_y : minpoly F y = q.1 := by
    rw [AdjoinRoot.minpoly_root q.2.2.1.ne_zero, q.2.1.leadingCoeff, inv_one, map_one, mul_one]
  have hy_ne : y ≠ 0 := by
    intro h0
    have hdvd : q.1 ∣ Polynomial.X := by
      rw [← hmin_y]
      exact minpoly.dvd F y (by simpa using h0)
    obtain ⟨r, hr_eq⟩ := hdvd
    rcases Polynomial.irreducible_X.isUnit_or_isUnit hr_eq with hq' | hr'
    · exact q.2.2.1.not_isUnit hq'
    · obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hr'
      have hlead : (1 : F) = c := by
        have := congrArg Polynomial.leadingCoeff hr_eq
        rw [Polynomial.leadingCoeff_X, Polynomial.leadingCoeff_mul, q.2.1.leadingCoeff,
          one_mul, ← hc, Polynomial.leadingCoeff_C] at this
        exact this
      rw [← hlead, map_one] at hc
      rw [← hc, mul_one] at hr_eq
      exact q.2.2.2 hr_eq.symm
  have hy_int : IsIntegral F (y ^ d) := (AdjoinRoot.isIntegral_root q.2.2.1.ne_zero).pow d
  let p₀ : Polynomial F := minpoly F (y ^ d)
  have hp₀_mon : p₀.Monic := minpoly.monic hy_int
  have hp₀_irr : Irreducible p₀ := minpoly.irreducible hy_int
  have hp₀_neX : p₀ ≠ Polynomial.X := by
    intro hX
    have h0 : Polynomial.aeval (y ^ d) p₀ = 0 := minpoly.aeval F (y ^ d)
    rw [hX, Polynomial.aeval_X] at h0
    exact pow_ne_zero d hy_ne h0
  let p : IrredNonX F := ⟨p₀, hp₀_mon, hp₀_irr, hp₀_neX⟩
  have hdvd_p : q.1 ∣ p.1.comp (Polynomial.X ^ d) := by
    rw [← hmin_y]
    apply minpoly.dvd F y
    change Polynomial.aeval y (p₀.comp (Polynomial.X ^ d)) = 0
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    exact minpoly.aeval F (y ^ d)
  refine ⟨p, hdvd_p, fun p' hp' => ?_⟩
  by_contra hne
  have hcop := comp_X_pow_coprime F (d := d) hne
  have h1 : q.1 ∣ 1 := by
    rcases hcop with ⟨A, B, hAB⟩
    rw [← hAB]
    exact dvd_add (dvd_mul_of_dvd_right hp' A) (dvd_mul_of_dvd_right hdvd_p B)
  exact q.2.2.1.not_isUnit (isUnit_of_dvd_one h1)

lemma count_comp_X_pow {d : ℕ} (hd : 0 < d) (p q : IrredNonX F) :
    (normalizedFactors (p.1.comp (Polynomial.X ^ d))).count q.1 =
      if q.1 ∣ p.1.comp (Polynomial.X ^ d) then 1 else 0 := by
  have hne : p.1.comp (Polynomial.X ^ d) ≠ 0 := comp_X_pow_ne_zero F hd p
  have hsq : Squarefree (p.1.comp (Polynomial.X ^ d)) := comp_X_pow_squarefree F hd p
  by_cases hdvd : q.1 ∣ p.1.comp (Polynomial.X ^ d)
  · rw [if_pos hdvd]
    have hmem : q.1 ∈ normalizedFactors (p.1.comp (Polynomial.X ^ d)) := by
      rw [Polynomial.mem_normalizedFactors_iff hne]
      exact ⟨q.2.2.1, q.2.1, hdvd⟩
    have hpos : 1 ≤ (normalizedFactors (p.1.comp (Polynomial.X ^ d))).count q.1 :=
      Multiset.one_le_count_iff_mem.mpr hmem
    have hle : (normalizedFactors (p.1.comp (Polynomial.X ^ d))).count q.1 ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (normalizedFactors (p.1.comp (Polynomial.X ^ d))).count q.1 := by omega
      have hsq_dvd : q.1 * q.1 ∣ p.1.comp (Polynomial.X ^ d) := by
        have hrep : Multiset.replicate 2 q.1 ≤ normalizedFactors (p.1.comp (Polynomial.X ^ d)) :=
          Multiset.le_iff_count.mpr (fun a => by
            rw [Multiset.count_replicate]
            split_ifs with ha
            · subst ha; exact hge2
            · exact Nat.zero_le _)
        have hpd : (Multiset.replicate 2 q.1).prod ∣ (normalizedFactors (p.1.comp (Polynomial.X ^ d))).prod :=
          Multiset.prod_dvd_prod_of_le hrep
        rw [Multiset.prod_replicate, sq] at hpd
        exact hpd.trans (prod_normalizedFactors hne).dvd
      exact q.2.2.1.not_isUnit (hsq q.1 hsq_dvd)
    omega
  · rw [if_neg hdvd]
    apply Multiset.count_eq_zero.mpr
    intro hmem
    exact hdvd (dvd_of_mem_normalizedFactors hmem)

omit [CharZero F] in
lemma exists_fiber_mem {d : ℕ} (hd : 0 < d) (p : IrredNonX F) :
    ∃ q : IrredNonX F, q.1 ∣ p.1.comp (Polynomial.X ^ d) := by
  have hne : p.1.comp (Polynomial.X ^ d) ≠ 0 := comp_X_pow_ne_zero F hd p
  have hnu : ¬ IsUnit (p.1.comp (Polynomial.X ^ d)) := comp_X_pow_not_isUnit F hd p
  obtain ⟨q₀, hq₀⟩ := exists_mem_normalizedFactors hne hnu
  have hirr : Irreducible q₀ := irreducible_of_normalized_factor q₀ hq₀
  have hmon : q₀.Monic :=
    (Polynomial.normalize_eq_self_iff_monic hirr.ne_zero).mp (normalize_normalized_factor q₀ hq₀)
  have hdvd : q₀ ∣ p.1.comp (Polynomial.X ^ d) := dvd_of_mem_normalizedFactors hq₀
  have hneX : q₀ ≠ Polynomial.X := by
    intro hX
    rw [hX] at hdvd
    have hev : (p.1.comp (Polynomial.X ^ d)).eval 0 = 0 := by
      simpa [Polynomial.coeff_zero_eq_eval_zero] using (Polynomial.X_dvd_iff.mp hdvd)
    rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hd.ne'] at hev
    exact eval_zero_ne_zero_of_irredNonX F p hev
  exact ⟨⟨q₀, hmon, hirr, hneX⟩, hdvd⟩

/-- Splitting of the transition map `mapDefect (mulD d) : Defect F ℤ →+ Defect F ℤ`. -/
lemma exists_stage_complement {d : ℕ} (hd : 0 < d) :
    ∃ (C : Type) (e : (Defect F ℤ) × (C →₀ ℤ) ≃+ Defect F ℤ),
      ∀ x : Defect F ℤ, e (x, 0) = mapDefect (k := F) (mulD d) (mulD_injective hd) x := by
  -- Choose owner and representative in each fiber `S_p`.
  let owner : IrredNonX F → IrredNonX F :=
    fun q => Classical.choose (exists_unique_owner F hd q)
  have howner_dvd : ∀ q : IrredNonX F, q.1 ∣ (owner q).1.comp (Polynomial.X ^ d) :=
    fun q => (Classical.choose_spec (exists_unique_owner F hd q)).1
  have howner_uniq : ∀ (p q : IrredNonX F), q.1 ∣ p.1.comp (Polynomial.X ^ d) → owner q = p :=
    fun p q h => ((Classical.choose_spec (exists_unique_owner F hd q)).2 p h).symm
  let rep : IrredNonX F → IrredNonX F :=
    fun p => Classical.choose (exists_fiber_mem F hd p)
  have hrep_dvd : ∀ p : IrredNonX F, (rep p).1 ∣ p.1.comp (Polynomial.X ^ d) :=
    fun p => Classical.choose_spec (exists_fiber_mem F hd p)
  have howner_rep : ∀ p : IrredNonX F, owner (rep p) = p :=
    fun p => howner_uniq p (rep p) (hrep_dvd p)
  let C : Type := {q : IrredNonX F // q ≠ rep (owner q)}
  -- Explicit splitting at the `IrredNonX F →₀ ℤ` level!
  let T : (IrredNonX F →₀ ℤ) →+ (IrredNonX F →₀ ℤ) :=
    (stageIso F).toAddMonoidHom.comp
      ((mapDefect (k := F) (mulD d) (mulD_injective hd)).comp (stageIso F).symm.toAddMonoidHom)
  have hT_single : ∀ (p : IrredNonX F) (z : ℤ) (q : IrredNonX F),
      T (Finsupp.single p z) q = if owner q = p then z else 0 := by
    intro p z q
    have h1 : Finsupp.single p z = z • Finsupp.single p (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul]
    have hT1 : T (Finsupp.single p 1) = polyVal F (p.1.comp (Polynomial.X ^ d)) :=
      stageIso_mapDefect_mulD F hd p
    rw [hT1, polyVal_apply, count_comp_X_pow F hd p q]
    by_cases h : owner q = p
    · have hdvd : q.1 ∣ p.1.comp (Polynomial.X ^ d) := h ▸ howner_dvd q
      rw [if_pos hdvd, if_pos h]; simp
    · have hndvd : ¬ q.1 ∣ p.1.comp (Polynomial.X ^ d) := fun hdvd => h (howner_uniq p q hdvd)
      rw [if_neg hndvd, if_neg h]; simp
  have hT_apply : ∀ (a : IrredNonX F →₀ ℤ) (q : IrredNonX F), T a q = a (owner q) := by
    intro a q
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [h₁, h₂]
    | single p z =>
      rw [hT_single, Finsupp.single_apply]
      by_cases h : p = owner q
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h]
  let embC : (C →₀ ℤ) →+ (IrredNonX F →₀ ℤ) := Finsupp.mapDomain.addMonoidHom Subtype.val
  have hembC_apply : ∀ (b : C →₀ ℤ) (q : IrredNonX F),
      embC b q = if h : q ≠ rep (owner q) then b ⟨q, h⟩ else 0 := by
    intro b q
    by_cases h : q ≠ rep (owner q)
    · rw [dif_pos h]
      exact Finsupp.mapDomain_apply Subtype.val_injective b ⟨q, h⟩
    · rw [dif_neg h]
      by_contra hnz
      have hmem : q ∈ (embC b).support := Finsupp.mem_support_iff.mpr hnz
      have himg : q ∈ b.support.image Subtype.val := Finsupp.mapDomain_support hmem
      obtain ⟨c, _, hc⟩ := Finset.mem_image.mp himg
      exact h (hc ▸ c.2)
  -- Inverse coordinates: `x ↦ (fun p => x (rep p), fun c => x c.1 - x (rep (owner c.1)))`
  let projA : (IrredNonX F →₀ ℤ) →+ (IrredNonX F →₀ ℤ) :=
    { toFun := fun x => Finsupp.ofSupportFinite (fun p => x (rep p))
        (by
          have hinj : Function.Injective rep := fun p₁ p₂ h => by
            have := congrArg owner h
            rwa [howner_rep, howner_rep] at this
          have hsub : Function.support (fun p => x (rep p)) ⊆ rep ⁻¹' (x.support : Set (IrredNonX F)) := by
            intro p hp
            exact Finsupp.mem_support_iff.mpr hp
          exact (x.support.finite_toSet.preimage hinj.injOn).subset hsub)
      map_zero' := by ext p; rfl
      map_add' := fun x y => by ext p; rfl }
  let projB : (IrredNonX F →₀ ℤ) →+ (C →₀ ℤ) :=
    { toFun := fun x => Finsupp.ofSupportFinite (fun c : C => x c.1 - x (rep (owner c.1)))
        (by
          -- Supported on `{c | c.1 ∈ x.support} ∪ {c | rep (owner c.1) ∈ x.support}` (wait: `owner` has finite fibers!)
          have hfin_fiber : ∀ p : IrredNonX F, ({q : IrredNonX F | owner q = p}).Finite := by
            intro p
            have hsub : {q : IrredNonX F | owner q = p} ⊆
                Subtype.val ⁻¹' ((normalizedFactors (p.1.comp (Polynomial.X ^ d))).toFinset : Set (Polynomial F)) := by
              intro q hq
              have hdvd : q.1 ∣ p.1.comp (Polynomial.X ^ d) := hq ▸ howner_dvd q
              exact Multiset.mem_toFinset.mpr
                ((Polynomial.mem_normalizedFactors_iff (comp_X_pow_ne_zero F hd p)).mpr
                  ⟨q.2.2.1, q.2.1, hdvd⟩)
            exact (((normalizedFactors (p.1.comp (Polynomial.X ^ d))).toFinset.finite_toSet).preimage
              Subtype.val_injective.injOn).subset hsub
          have hsub : Function.support (fun c : C => x c.1 - x (rep (owner c.1))) ⊆
              Subtype.val ⁻¹' ((x.support : Set (IrredNonX F)) ∪
                ⋃ r ∈ (x.support : Set (IrredNonX F)), {q : IrredNonX F | owner q = owner r}) := by
            intro c hc
            simp only [Function.mem_support, ne_eq, sub_eq_zero] at hc
            by_cases hx1 : x c.1 = 0
            · have hx2 : x (rep (owner c.1)) ≠ 0 := by intro h; exact hc (hx1.trans h.symm)
              right
              refine Set.mem_biUnion (Finsupp.mem_support_iff.mpr hx2) ?_
              change owner c.1 = owner (rep (owner c.1))
              exact (howner_rep (owner c.1)).symm
            · left
              exact Finsupp.mem_support_iff.mpr hx1
          have hfin_union : ((x.support : Set (IrredNonX F)) ∪
              ⋃ r ∈ (x.support : Set (IrredNonX F)), {q : IrredNonX F | owner q = owner r}).Finite :=
            x.support.finite_toSet.union (x.support.finite_toSet.biUnion (fun r _ => hfin_fiber (owner r)))
          exact (hfin_union.preimage Subtype.val_injective.injOn).subset hsub)
      map_zero' := by ext c; simp [Finsupp.ofSupportFinite_coe]
      map_add' := fun x y => by ext c; simp [Finsupp.ofSupportFinite_coe]; ring }
  let eF : (IrredNonX F →₀ ℤ) × (C →₀ ℤ) ≃+ (IrredNonX F →₀ ℤ) :=
    { toFun := fun p => T p.1 + embC p.2
      invFun := fun x => (projA x, projB x)
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ ?_
        · ext p
          change (T a + embC b) (rep p) = a p
          rw [Finsupp.add_apply, hT_apply, howner_rep, hembC_apply,
            dif_neg (by rw [howner_rep]; exact not_not.mpr rfl), add_zero]
        · ext c
          change (T a + embC b) c.1 - (T a + embC b) (rep (owner c.1)) = b c
          rw [Finsupp.add_apply, Finsupp.add_apply, hT_apply, hT_apply, howner_rep,
            hembC_apply, dif_pos c.2, hembC_apply,
            dif_neg (by rw [howner_rep]; exact not_not.mpr rfl)]
          ring
      right_inv := fun x => by
        ext q
        change T (projA x) q + embC (projB x) q = x q
        rw [hT_apply, hembC_apply]
        change x (rep (owner q)) + (if h : q ≠ rep (owner q) then x q - x (rep (owner q)) else 0) = x q
        split_ifs with h
        · ring
        · push Not at h; rw [← h, add_zero]
      map_add' := fun p₁ p₂ => by
        change T (p₁.1 + p₂.1) + embC (p₁.2 + p₂.2) = (T p₁.1 + embC p₁.2) + (T p₂.1 + embC p₂.2)
        rw [map_add, map_add]; abel }
  let prodIso : (Defect F ℤ) × (C →₀ ℤ) ≃+ (IrredNonX F →₀ ℤ) × (C →₀ ℤ) :=
    { toFun := fun p => (stageIso F p.1, p.2)
      invFun := fun p => ((stageIso F).symm p.1, p.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp
      map_add' := fun p₁ p₂ => by refine Prod.ext (map_add (stageIso F) _ _) rfl }
  let e : (Defect F ℤ) × (C →₀ ℤ) ≃+ Defect F ℤ :=
    (prodIso.trans eF).trans (stageIso F).symm
  refine ⟨C, e, fun x => ?_⟩
  change (stageIso F).symm (T (stageIso F x) + embC 0) = _
  rw [map_zero, add_zero]
  simp [T]

/-- Stage embedding `m ↦ m / (n+1)!` from `ℤ` into `ℚ`. -/
def stageEmb (n : ℕ) : ℤ →+ ℚ where
  toFun m := (m : ℚ) / ((n + 1).factorial : ℚ)
  map_zero' := by simp
  map_add' a b := by push_cast; ring

lemma stageEmb_injective (n : ℕ) : Function.Injective (stageEmb n) := by
  intro a b h
  have hfac : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : (a : ℚ) = (b : ℚ) := by
    change (a : ℚ) / ((n + 1).factorial : ℚ) = (b : ℚ) / ((n + 1).factorial : ℚ) at h
    exact (div_left_inj' hfac).mp h
  exact Int.cast_injective h1

lemma stageEmb_succ (n : ℕ) :
    (stageEmb (n + 1)).comp (mulD (n + 2)) = stageEmb n := by
  apply AddMonoidHom.ext
  intro m
  change (((n + 2 : ℕ) * m : ℤ) : ℚ) / ((n + 2).factorial : ℚ) =
    (m : ℚ) / ((n + 1).factorial : ℚ)
  rw [Nat.factorial_succ, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  have h1 : ((n + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1, h2]

lemma mapDefect_congr {k A B : Type} [Field k] [AddCommGroup A] [IsAddTorsionFree A]
    [AddCommGroup B] [IsAddTorsionFree B]
    {f g : A →+ B} (hfg : f = g) (hf : Function.Injective f) (hg : Function.Injective g) :
    mapDefect (k := k) f hf = mapDefect (k := k) g hg := by
  subst hfg; rfl

lemma mapDefect_comp {k A B C : Type} [Field k] [AddCommGroup A] [IsAddTorsionFree A]
    [AddCommGroup B] [IsAddTorsionFree B] [AddCommGroup C] [IsAddTorsionFree C]
    (f : A →+ B) (hf : Function.Injective f) (g : B →+ C) (hg : Function.Injective g) :
    (mapDefect (k := k) g hg).comp (mapDefect (k := k) f hf) =
      mapDefect (k := k) (g.comp f) (hg.comp hf) := by
  have hfrac : (mapFrac (k := k) g hg).comp (mapFrac (k := k) f hf) =
      mapFrac (k := k) (g.comp f) (hg.comp hf) := by
    apply IsFractionRing.ringHom_ext (A := AddMonoidAlgebra k A)
    intro x
    simp only [RingHom.comp_apply, mapFrac_algMap]
    congr 1
    apply AddMonoidAlgebra.coeffEquiv.injective
    change Finsupp.mapDomain g (Finsupp.mapDomain f x.coeff) = Finsupp.mapDomain (g ∘ f) x.coeff
    exact (Finsupp.mapDomain_comp (f := f) (g := g)).symm
  ext x
  induction x using Defect.induction_on with | h u =>
  change mapDefect (k := k) g hg (mapDefect (k := k) f hf (Defect.mk u)) =
    mapDefect (k := k) (g.comp f) (hg.comp hf) (Defect.mk u)
  rw [mapDefect_mk, mapDefect_mk, mapDefect_mk]
  congr 1
  apply Units.ext
  change mapFrac (k := k) g hg (mapFrac (k := k) f hf (u : GroupField k A)) =
    mapFrac (k := k) (g.comp f) (hg.comp hf) (u : GroupField k A)
  rw [← RingHom.comp_apply, hfrac]

/-- Lemma 3.1 (Puiseux quotient): for `CharZero F`, `Defect F ℚ` is free abelian. -/
theorem isFreeAbelian_defect_rat : IsFreeAbelian (Defect F ℚ) := by
  let ι (n : ℕ) : Defect F ℤ →+ Defect F ℚ :=
    mapDefect (k := F) (stageEmb n) (stageEmb_injective n)
  have hι_inj : ∀ n, Function.Injective (ι n) := fun n => mapDefect_injective _ _
  have hι_step : ∀ n (x : Defect F ℤ),
      ι (n + 1) (mapDefect (k := F) (mulD (n + 2)) (mulD_injective (by omega)) x) = ι n x := by
    intro n x
    have hcomp := mapDefect_comp (k := F) (mulD (n + 2)) (mulD_injective (by omega))
      (stageEmb (n + 1)) (stageEmb_injective (n + 1))
    have h1 := congrArg (fun φ : Defect F ℤ →+ Defect F ℚ => φ x) hcomp
    simp only [AddMonoidHom.comp_apply] at h1
    rw [h1]
    exact congrArg (fun φ : Defect F ℤ →+ Defect F ℚ => φ x)
      (mapDefect_congr (k := F) (stageEmb_succ n) _ _)
  -- Choose complement `(C n, e n)` at each step `n → n + 1`.
  let C (n : ℕ) : Type := Classical.choose (exists_stage_complement F (d := n + 2) (by omega))
  let e (n : ℕ) : (Defect F ℤ) × (C n →₀ ℤ) ≃+ Defect F ℤ :=
    Classical.choose (Classical.choose_spec (exists_stage_complement F (d := n + 2) (by omega)))
  have he_fst : ∀ n (x : Defect F ℤ),
      e n (x, 0) = mapDefect (k := F) (mulD (n + 2)) (mulD_injective (by omega)) x :=
    fun n => Classical.choose_spec (Classical.choose_spec (exists_stage_complement F (d := n + 2) (by omega)))
  -- Basis index `Idx = IrredNonX F ⊕ Σ n : ℕ, C n`.
  let Idx : Type := IrredNonX F ⊕ Σ n : ℕ, C n
  let gen : Idx → Defect F ℚ
    | Sum.inl p => ι 0 ((stageIso F).symm (Finsupp.single p 1))
    | Sum.inr ⟨n, c⟩ => ι (n + 1) (e n (0, Finsupp.single c 1))
  let Φ : (Idx →₀ ℤ) →+ Defect F ℚ := Finsupp.liftAddHom (fun idx =>
    { toFun := fun z : ℤ => z • gen idx
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul (gen idx) a b })
  -- Stage membership: every `gen` with level `< m` lies in `Set.range (ι m)`.
  have hι_le : ∀ {m n : ℕ}, m ≤ n → ∀ y, y ∈ Set.range (ι m) → y ∈ Set.range (ι n) := by
    intro m n hmn
    induction hmn with
    | refl => intro y hy; exact hy
    | @step k _ ih =>
      intro y hy
      obtain ⟨x, rfl⟩ := ih y hy
      exact ⟨mapDefect (k := F) (mulD (k + 2)) (mulD_injective (by omega)) x, hι_step k x⟩
  have hΦ_stage : ∀ (m : ℕ) (f : Idx →₀ ℤ),
      (∀ n c, Sum.inr ⟨n, c⟩ ∈ f.support → n < m) → Φ f ∈ Set.range (ι m) := by
    intro m f hf
    have hsum : Φ f = ∑ idx ∈ f.support, f idx • gen idx := by
      simp [Φ, Finsupp.liftAddHom_apply, Finsupp.sum]
    rw [hsum]
    have hterm : ∀ idx ∈ f.support, ∃ x : Defect F ℤ, ι m x = f idx • gen idx := by
      intro idx hidx
      have hgen : ∃ x : Defect F ℤ, ι m x = gen idx := by
        cases idx with
        | inl p =>
          exact hι_le (Nat.zero_le m) _ ⟨(stageIso F).symm (Finsupp.single p 1), rfl⟩
        | inr nc =>
          rcases nc with ⟨n, c⟩
          exact hι_le (hf n c hidx) _ ⟨e n (0, Finsupp.single c 1), rfl⟩
      obtain ⟨x, hx⟩ := hgen
      exact ⟨f idx • x, by rw [mapDefect_zsmul, hx]⟩
    refine ⟨∑ idx ∈ f.support, if h : idx ∈ f.support then Classical.choose (hterm idx h) else 0, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl (fun idx hidx => ?_)
    rw [dif_pos hidx, Classical.choose_spec (hterm idx hidx)]
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf_ne
    -- Check if any `Sum.inr ⟨n, c⟩` is in `f.support`.
    by_cases hinr : ∃ n c, Sum.inr ⟨n, c⟩ ∈ f.support
    · let S : Finset ℕ := f.support.biUnion (fun idx => match idx with
        | Sum.inl _ => ∅
        | Sum.inr ⟨n, _⟩ => {n})
      have hS_ne : S.Nonempty := by
        rcases hinr with ⟨n, c, hmem⟩
        exact ⟨n, Finset.mem_biUnion.mpr ⟨Sum.inr ⟨n, c⟩, hmem, Finset.mem_singleton_self n⟩⟩
      let m := S.max' hS_ne
      have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
      obtain ⟨idx₀, hidx₀_supp, hidx₀_m⟩ := Finset.mem_biUnion.mp hm_mem
      cases idx₀ with
      | inl _ => simp at hidx₀_m
      | inr nc₀ =>
        rcases nc₀ with ⟨n₀, c₀⟩
        simp only [Finset.mem_singleton] at hidx₀_m
        subst hidx₀_m
        -- Split `f = f_lt + f_eq` where `f_eq` has all `inr ⟨m, c⟩` terms and `f_lt` has all `< m` terms.
        let f_lt : Idx →₀ ℤ := f.filter (fun idx => match idx with
          | Sum.inl _ => True
          | Sum.inr ⟨n, _⟩ => n < m)
        let f_eq : Idx →₀ ℤ := f.filter (fun idx => match idx with
          | Sum.inl _ => False
          | Sum.inr ⟨n, _⟩ => n = m)
        have hf_split : f = f_lt + f_eq := by
          ext idx
          simp only [Finsupp.add_apply, f_lt, f_eq, Finsupp.filter_apply]
          cases idx with
          | inl p => simp
          | inr nc =>
            rcases nc with ⟨n, c⟩
            by_cases hmem : Sum.inr ⟨n, c⟩ ∈ f.support
            · have hn_le : n ≤ m := Finset.le_max' S n
                (Finset.mem_biUnion.mpr ⟨Sum.inr ⟨n, c⟩, hmem, Finset.mem_singleton_self n⟩)
              rcases lt_or_eq_of_le hn_le with hlt | heq
              · simp [hlt, ne_of_lt hlt]
              · simp [heq]
            · have hf0 : f (Sum.inr ⟨n, c⟩) = 0 := Finsupp.notMem_support_iff.mp hmem
              simp [hf0]
        have hlt_mem : Φ f_lt ∈ Set.range (ι m) := by
          refine hΦ_stage m f_lt (fun n c hmem => ?_)
          have hne : f_lt (Sum.inr ⟨n, c⟩) ≠ 0 := Finsupp.mem_support_iff.mp hmem
          simp only [f_lt, Finsupp.filter_apply] at hne
          by_contra hnot
          rw [if_neg hnot] at hne
          exact hne rfl
        obtain ⟨x, hx⟩ := hlt_mem
        -- Express `Φ f_eq` as `ι (m + 1) (e m (0, b))` where `b c = f (inr ⟨m, c⟩)`.
        have hinj_inr : Function.Injective (fun c : C m => (Sum.inr ⟨m, c⟩ : Idx)) :=
          fun c₁ c₂ h => eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
        let b : C m →₀ ℤ := Finsupp.ofSupportFinite (fun c => f (Sum.inr ⟨m, c⟩))
          (by
            have hsub : Function.support (fun c => f (Sum.inr ⟨m, c⟩)) ⊆
                (fun c : C m => (Sum.inr ⟨m, c⟩ : Idx)) ⁻¹' (f.support : Set Idx) := by
              intro c hc; exact Finsupp.mem_support_iff.mpr hc
            exact (f.support.finite_toSet.preimage hinj_inr.injOn).subset hsub)
        have hfeq_val : Φ f_eq = ι (m + 1) (e m (0, b)) := by
          have hb_eq : f_eq = Finsupp.mapDomain (fun c : C m => (Sum.inr ⟨m, c⟩ : Idx)) b := by
            ext idx
            cases idx with
            | inl p =>
              simp only [f_eq, Finsupp.filter_apply, if_false]
              symm
              by_contra hnz
              have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hnz)
              obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmem
              cases hc
            | inr nc =>
              rcases nc with ⟨n, c⟩
              by_cases hnm : n = m
              · subst hnm
                simp only [f_eq, Finsupp.filter_apply, if_true]
                rw [Finsupp.mapDomain_apply hinj_inr]
                rfl
              · simp only [f_eq, Finsupp.filter_apply, if_neg hnm]
                symm
                by_contra hnz
                have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hnz)
                obtain ⟨c', _, hc'⟩ := Finset.mem_image.mp hmem
                have hnm' := (Sigma.mk.inj (Sum.inr.inj hc')).1
                exact hnm hnm'.symm
          rw [hb_eq]
          induction b using Finsupp.induction_linear with
          | zero =>
            rw [Finsupp.mapDomain_zero, map_zero]
            have h00 : ((0 : Defect F ℤ), (0 : C m →₀ ℤ)) = 0 := rfl
            rw [h00, map_zero, map_zero]
          | add b₁ b₂ h₁ h₂ =>
            rw [Finsupp.mapDomain_add, map_add, h₁, h₂, ← map_add (ι (m + 1)), ← map_add (e m)]
            congr 2; exact Prod.ext (zero_add (0 : Defect F ℤ)) rfl
          | single c z =>
            rw [Finsupp.mapDomain_single]
            simp only [Φ, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, gen]
            rw [← mapDefect_zsmul, ← map_zsmul (e m)]
            congr 2
            exact Prod.ext (by change z • (0 : Defect F ℤ) = 0; exact zsmul_zero (α := Defect F ℤ) z)
              (by change z • Finsupp.single c (1 : ℤ) = Finsupp.single c z
                  rw [Finsupp.smul_single, smul_eq_mul, mul_one])
        -- Now `0 = Φ f = ι m x + ι (m + 1) (e m (0, b)) = ι (m + 1) (e m (x, b))`!
        have hzero : ι (m + 1) (e m (x, b)) = 0 := by
          have he_add : e m (x, b) = e m (x, 0) + e m (0, b) := by
            rw [← map_add (e m)]
            congr 1
            exact Prod.ext (add_zero x).symm (zero_add b).symm
          rw [he_add, map_add, he_fst m x, hι_step m x, hx, ← hfeq_val, ← map_add, ← hf_split, hf]
        have hxb0 : e m (x, b) = 0 := hι_inj (m + 1) (hzero.trans (map_zero (ι (m + 1))).symm)
        have hpair0 : (x, b) = (0, 0) := (e m).injective (hxb0.trans (map_zero (e m)).symm)
        have hb0 : b = 0 := congrArg Prod.snd hpair0
        have hc₀0 : f (Sum.inr ⟨m, c₀⟩) = 0 := congrArg (fun g : C m →₀ ℤ => g c₀) hb0
        exact (Finsupp.mem_support_iff.mp hidx₀_supp) hc₀0
    · -- Only `Sum.inl` terms appear in `f.support`!
      push Not at hinr
      have hinj_inl : Function.Injective (Sum.inl : IrredNonX F → Idx) := fun _ _ h => Sum.inl.inj h
      let a : IrredNonX F →₀ ℤ := Finsupp.ofSupportFinite (fun p => f (Sum.inl p))
        (by
          have hsub : Function.support (fun p => f (Sum.inl p)) ⊆
              (Sum.inl : IrredNonX F → Idx) ⁻¹' (f.support : Set Idx) :=
            fun p hp => Finsupp.mem_support_iff.mpr hp
          exact (f.support.finite_toSet.preimage hinj_inl.injOn).subset hsub)
      have hf_eq : f = Finsupp.mapDomain Sum.inl a := by
        ext idx
        cases idx with
        | inl p =>
          rw [Finsupp.mapDomain_apply hinj_inl]; rfl
        | inr nc =>
          rcases nc with ⟨n, c⟩
          have hf0 : f (Sum.inr ⟨n, c⟩) = 0 := Finsupp.notMem_support_iff.mp (hinr n c)
          rw [hf0]; symm
          by_contra hnz
          have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hnz)
          obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
          cases hp
      have hΦa : Φ (Finsupp.mapDomain Sum.inl a) = ι 0 ((stageIso F).symm a) := by
        induction a using Finsupp.induction_linear with
        | zero => simp
        | add a₁ a₂ h₁ h₂ => rw [Finsupp.mapDomain_add, map_add, h₁, h₂, map_add, map_add]
        | single p z =>
          rw [Finsupp.mapDomain_single]
          simp only [Φ, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, gen]
          rw [← mapDefect_zsmul, ← map_zsmul (stageIso F).symm,
            Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hf_eq, hΦa] at hf
      have ha0 : a = 0 := (stageIso F).symm.injective
        ((hι_inj 0 (hf.trans (map_zero (ι 0)).symm)).trans (map_zero (stageIso F).symm).symm)
      exact hf_ne (by rw [hf_eq, ha0, Finsupp.mapDomain_zero])
  have hΦ_surj : Function.Surjective Φ := by
    -- First show `range (ι m) ⊆ range Φ` by induction on `m : ℕ`.
    have hstage_sub : ∀ m : ℕ, ∀ x : Defect F ℤ, ∃ f : Idx →₀ ℤ, Φ f = ι m x := by
      intro m
      induction m with
      | zero =>
        intro x
        let a := stageIso F x
        refine ⟨Finsupp.mapDomain Sum.inl a, ?_⟩
        have hΦa : ∀ a' : IrredNonX F →₀ ℤ,
            Φ (Finsupp.mapDomain Sum.inl a') = ι 0 ((stageIso F).symm a') := by
          intro a'
          induction a' using Finsupp.induction_linear with
          | zero => simp
          | add a₁ a₂ h₁ h₂ => rw [Finsupp.mapDomain_add, map_add, h₁, h₂, map_add, map_add]
          | single p z =>
            rw [Finsupp.mapDomain_single]
            simp only [Φ, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, gen]
            rw [← mapDefect_zsmul, ← map_zsmul (stageIso F).symm,
              Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hΦa a, AddEquiv.symm_apply_apply]
      | succ m ih =>
        intro x
        rcases hxb : (e m).symm x with ⟨x', b⟩
        have hx : x = e m (x', b) := by
          rw [← hxb, (e m).apply_symm_apply]
        obtain ⟨f₁, hf₁⟩ := ih x'
        have hf₂_all : ∀ b' : C m →₀ ℤ,
            Φ (Finsupp.mapDomain (fun c : C m => (Sum.inr ⟨m, c⟩ : Idx)) b') = ι (m + 1) (e m (0, b')) := by
          intro b'
          induction b' using Finsupp.induction_linear with
          | zero =>
            rw [Finsupp.mapDomain_zero, map_zero]
            have h00 : ((0 : Defect F ℤ), (0 : C m →₀ ℤ)) = 0 := rfl
            rw [h00, map_zero, map_zero]
          | add b₁ b₂ h₁ h₂ =>
            rw [Finsupp.mapDomain_add, map_add, h₁, h₂, ← map_add (ι (m + 1)), ← map_add (e m)]
            congr 2; exact Prod.ext (zero_add (0 : Defect F ℤ)) rfl
          | single c z =>
            rw [Finsupp.mapDomain_single]
            simp only [Φ, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, gen]
            rw [← mapDefect_zsmul, ← map_zsmul (e m)]
            congr 2
            exact Prod.ext (by change z • (0 : Defect F ℤ) = 0; exact zsmul_zero (α := Defect F ℤ) z)
              (by change z • Finsupp.single c (1 : ℤ) = Finsupp.single c z
                  rw [Finsupp.smul_single, smul_eq_mul, mul_one])
        let f₂ : Idx →₀ ℤ := Finsupp.mapDomain (fun c : C m => (Sum.inr ⟨m, c⟩ : Idx)) b
        have hf₂ : Φ f₂ = ι (m + 1) (e m (0, b)) := hf₂_all b
        refine ⟨f₁ + f₂, ?_⟩
        rw [map_add, hf₁, hf₂, ← hι_step m x', ← he_fst m x', ← map_add (ι (m + 1)),
          ← map_add (e m)]
        congr 2; rw [hx]; congr 1; exact Prod.ext (add_zero x') (zero_add b)
    -- Every `y ∈ Defect F ℚ` lies in `range (ι m)` for some `m : ℕ`.
    intro y
    induction y using Defect.induction_on with | h u =>
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra F ℚ) (u : GroupField F ℚ)
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_div] at hab; exact u.ne_zero hab.symm
    let S : Finset ℚ := a.coeff.support ∪ b.coeff.support
    let m : ℕ := S.sup Rat.den
    have hden : ∀ q ∈ S, ∃ z : ℤ, stageEmb m z = q := by
      intro q hq
      have hle : q.den ≤ m := Finset.le_sup (f := Rat.den) hq
      have hdvd : q.den ∣ (m + 1).factorial := Nat.dvd_factorial q.den_pos (by omega)
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨q.num * (k : ℤ), ?_⟩
      change ((q.num * (k : ℤ) : ℤ) : ℚ) / ((m + 1).factorial : ℚ) = q
      rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      have hk0 : (k : ℚ) ≠ 0 := by
        intro h0
        have hk' : k = 0 := Nat.cast_eq_zero.mp h0
        rw [hk', mul_zero] at hk
        exact Nat.factorial_ne_zero (m + 1) hk
      have hqd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      rw [mul_div_mul_right _ _ hk0, Rat.num_div_den]
    -- Lift `a` and `b` to `AddMonoidAlgebra F ℤ` via `stageEmb m`!
    have hlift : ∀ (x : AddMonoidAlgebra F ℚ), (∀ q ∈ x.coeff.support, q ∈ S) →
        ∃ x₀ : AddMonoidAlgebra F ℤ, mapAlg (k := F) (stageEmb m) x₀ = x := by
      intro x hx
      let x₀ : AddMonoidAlgebra F ℤ :=
        ∑ q ∈ x.coeff.support, AddMonoidAlgebra.single
          (if h : q ∈ S then Classical.choose (hden q h) else 0) (x.coeff q)
      refine ⟨x₀, ?_⟩
      rw [map_sum]
      have hsum : ∑ q ∈ x.coeff.support, mapAlg (k := F) (stageEmb m)
          (AddMonoidAlgebra.single (if h : q ∈ S then Classical.choose (hden q h) else 0) (x.coeff q)) =
          ∑ q ∈ x.coeff.support, AddMonoidAlgebra.single q (x.coeff q) := by
        refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [mapAlg_single, dif_pos (hx q hq), Classical.choose_spec (hden q (hx q hq))]
      rw [hsum]
      apply AddMonoidAlgebra.coeffEquiv.injective
      change (∑ q ∈ x.coeff.support, AddMonoidAlgebra.single q (x.coeff q)).coeff = x.coeff
      rw [show (∑ q ∈ x.coeff.support, AddMonoidAlgebra.single q (x.coeff q)).coeff =
          ∑ q ∈ x.coeff.support, Finsupp.single q (x.coeff q) by
        exact map_sum (AddMonoidAlgebra.coeffAddEquiv (R := F) (M := ℚ))
          (fun q => AddMonoidAlgebra.single q (x.coeff q)) x.coeff.support]
      exact Finsupp.sum_single x.coeff
    obtain ⟨a₀, ha₀⟩ := hlift a (fun q hq => Finset.mem_union_left _ hq)
    obtain ⟨b₀, hb₀⟩ := hlift b (fun q hq => Finset.mem_union_right _ hq)
    have ha₀_ne : a₀ ≠ 0 := fun h0 => ha0 (by rw [← ha₀, h0, map_zero])
    have hb₀_ne : b₀ ≠ 0 := fun h0 => hb0 (by rw [← hb₀, h0, map_zero])
    let v_val : GroupField F ℤ :=
      algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ) a₀ /
      algebraMap (AddMonoidAlgebra F ℤ) (GroupField F ℤ) b₀
    have hv_ne : v_val ≠ 0 := div_ne_zero
      (fun h => ha₀_ne (algMap_injective F ℤ (by simpa using h)))
      (fun h => hb₀_ne (algMap_injective F ℤ (by simpa using h)))
    let v : (GroupField F ℤ)ˣ := Units.mk0 v_val hv_ne
    have hmap_v : Units.map (mapFrac (k := F) (stageEmb m) (stageEmb_injective m)).toMonoidHom v = u := by
      apply Units.ext
      change mapFrac (k := F) (stageEmb m) (stageEmb_injective m) v_val = (u : GroupField F ℚ)
      simp only [v_val, map_div₀, mapFrac_algMap, ha₀, hb₀]
      exact hab
    obtain ⟨f, hf⟩ := hstage_sub m (Defect.mk v)
    refine ⟨f, ?_⟩
    rw [hf]
    dsimp only [ι]
    rw [mapDefect_mk, hmap_v]
  exact ⟨Idx, ⟨(AddEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).symm⟩⟩

end CharZeroSplitting

end Puiseux

/-! ## Section 4: Divisible Defect Freeness and General Defect Freeness -/

section DefectFreeness

section ProdRatSplitting

variable (k B : Type) [Field k] [AddCommGroup B] [IsAddTorsionFree B]

/-- Ring homomorphism `k[B × ℚ] →+* (K k B)[ℚ]` sending `single (b, q) c ↦ single q (algMap (single b c))`. -/
def prodToNestedAlg : AddMonoidAlgebra k (B × ℚ) →+* AddMonoidAlgebra (GroupField k B) ℚ where
  toFun x := x.coeff.sum fun p c =>
    AddMonoidAlgebra.single p.2
      (algebraMap (AddMonoidAlgebra k B) (GroupField k B) (AddMonoidAlgebra.single p.1 c))
  map_zero' := by
    change (0 : B × ℚ →₀ k).sum _ = 0
    exact Finsupp.sum_zero_index
  map_add' x y := by
    change (x.coeff + y.coeff).sum _ = x.coeff.sum _ + y.coeff.sum _
    refine Finsupp.sum_add_index' (fun p => by simp) (fun p c₁ c₂ => ?_)
    rw [AddMonoidAlgebra.single_add, map_add, AddMonoidAlgebra.single_add]
  map_one' := by
    change (Finsupp.single ((0 : B), (0 : ℚ)) (1 : k)).sum _ = 1
    rw [Finsupp.sum_single_index (by simp)]
    change AddMonoidAlgebra.single (0 : ℚ) (algebraMap (AddMonoidAlgebra k B) (GroupField k B) 1) = 1
    rw [map_one]
    exact (AddMonoidAlgebra.one_def).symm
  map_mul' x y := by
    have hsingle : ∀ (p : B × ℚ) (c : k),
        (AddMonoidAlgebra.single p c).coeff.sum
          (fun p' c' => AddMonoidAlgebra.single p'.2
            (algebraMap (AddMonoidAlgebra k B) (GroupField k B) (AddMonoidAlgebra.single p'.1 c'))) =
          AddMonoidAlgebra.single p.2
            (algebraMap (AddMonoidAlgebra k B) (GroupField k B) (AddMonoidAlgebra.single p.1 c)) := by
      intro p c
      exact Finsupp.sum_single_index (by simp)
    have hdecomp : ∀ u : AddMonoidAlgebra k (B × ℚ),
        u = ∑ p ∈ u.coeff.support, AddMonoidAlgebra.single p (u.coeff p) := by
      intro u
      apply AddMonoidAlgebra.coeffEquiv.injective
      have h1 := map_sum (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := B × ℚ))
        (fun p => AddMonoidAlgebra.single p (u.coeff p)) u.coeff.support
      change u.coeff = (∑ p ∈ u.coeff.support, AddMonoidAlgebra.single p (u.coeff p)).coeff
      rw [show (∑ p ∈ u.coeff.support, AddMonoidAlgebra.single p (u.coeff p)).coeff =
          ∑ p ∈ u.coeff.support, Finsupp.single p (u.coeff p) from h1]
      exact (Finsupp.sum_single u.coeff).symm
    let f : AddMonoidAlgebra k (B × ℚ) →+ AddMonoidAlgebra (GroupField k B) ℚ :=
      { toFun := fun u => u.coeff.sum fun p c =>
          AddMonoidAlgebra.single p.2
            (algebraMap (AddMonoidAlgebra k B) (GroupField k B) (AddMonoidAlgebra.single p.1 c))
        map_zero' := Finsupp.sum_zero_index
        map_add' := fun u v => Finsupp.sum_add_index' (fun p => by simp) (fun p c₁ c₂ => by
          rw [AddMonoidAlgebra.single_add, map_add, AddMonoidAlgebra.single_add]) }
    change f (x * y) = f x * f y
    conv_lhs => rw [hdecomp x, hdecomp y, Finset.sum_mul_sum]
    conv_rhs => rw [hdecomp x, hdecomp y]
    rw [map_sum, map_sum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [AddMonoidAlgebra.single_mul_single]
    have hf_s : ∀ (p' : B × ℚ) (c' : k), f (AddMonoidAlgebra.single p' c') =
        AddMonoidAlgebra.single p'.2
          (algebraMap (AddMonoidAlgebra k B) (GroupField k B) (AddMonoidAlgebra.single p'.1 c')) :=
      hsingle
    rw [hf_s, hf_s, hf_s, AddMonoidAlgebra.single_mul_single, ← map_mul,
      AddMonoidAlgebra.single_mul_single]
    rfl

lemma prodToNestedAlg_single (b : B) (q : ℚ) (c : k) :
    prodToNestedAlg k B (AddMonoidAlgebra.single (b, q) c) =
      AddMonoidAlgebra.single q
        (algebraMap (AddMonoidAlgebra k B) (GroupField k B) (AddMonoidAlgebra.single b c)) := by
  change (Finsupp.single (b, q) c).sum (fun p c' =>
    AddMonoidAlgebra.single p.2
      (algebraMap (AddMonoidAlgebra k B) (GroupField k B) (AddMonoidAlgebra.single p.1 c'))) = _
  exact Finsupp.sum_single_index (by simp)

lemma prodToNestedAlg_coeff (x : AddMonoidAlgebra k (B × ℚ)) (q : ℚ) :
    (prodToNestedAlg k B x).coeff q =
      algebraMap (AddMonoidAlgebra k B) (GroupField k B)
        (∑ p ∈ x.coeff.support.filter (fun p => p.2 = q), AddMonoidAlgebra.single p.1 (x.coeff p)) := by
  change (∑ p ∈ x.coeff.support, AddMonoidAlgebra.single p.2
      (algebraMap (AddMonoidAlgebra k B) (GroupField k B) (AddMonoidAlgebra.single p.1 (x.coeff p)))).coeff q = _
  have h1 := congrArg (fun g : ℚ →₀ GroupField k B => g q)
    (map_sum (AddMonoidAlgebra.coeffAddEquiv (R := GroupField k B) (M := ℚ))
      (fun p => AddMonoidAlgebra.single p.2
        (algebraMap (AddMonoidAlgebra k B) (GroupField k B) (AddMonoidAlgebra.single p.1 (x.coeff p))))
      x.coeff.support)
  change (AddMonoidAlgebra.coeffAddEquiv (R := GroupField k B) (M := ℚ)
      (∑ p ∈ x.coeff.support, _)) q = _
  rw [h1, Finsupp.finsetSum_apply, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  change (Finsupp.single p.2
      (algebraMap (AddMonoidAlgebra k B) (GroupField k B) (AddMonoidAlgebra.single p.1 (x.coeff p)))) q = _
  by_cases hq : p.2 = q
  · rw [if_pos hq, hq, Finsupp.single_eq_same]
  · rw [if_neg hq, Finsupp.single_eq_of_ne (Ne.symm hq)]

lemma prodToNestedAlg_injective : Function.Injective (prodToNestedAlg k B) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply AddMonoidAlgebra.coeffEquiv.injective
  ext ⟨b, q⟩
  have hq : (prodToNestedAlg k B x).coeff q = 0 := by rw [hx]; rfl
  rw [prodToNestedAlg_coeff] at hq
  have hsum0 : ∑ p ∈ x.coeff.support.filter (fun p => p.2 = q),
      AddMonoidAlgebra.single p.1 (x.coeff p) = 0 :=
    algMap_injective k B (by rw [map_zero]; exact hq)
  have hb0 := congrArg (fun u : AddMonoidAlgebra k B => u.coeff b) hsum0
  have h1 := congrArg (fun g : B →₀ k => g b)
    (map_sum (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := B))
      (fun p => AddMonoidAlgebra.single p.1 (x.coeff p))
      (x.coeff.support.filter (fun p => p.2 = q)))
  change (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := B) _) b = 0 at hb0
  rw [h1, Finsupp.finsetSum_apply] at hb0
  by_cases hmem : (b, q) ∈ x.coeff.support
  · have hmem' : (b, q) ∈ x.coeff.support.filter (fun p => p.2 = q) :=
      Finset.mem_filter.mpr ⟨hmem, rfl⟩
    rw [Finset.sum_eq_single (b, q)] at hb0
    · simp at hb0; exact hb0
    · intro p hp hne
      have hp2 : p.2 = q := (Finset.mem_filter.mp hp).2
      have hp1 : p.1 ≠ b := fun h => hne (Prod.ext h hp2)
      change (Finsupp.single p.1 (x.coeff p)) b = 0
      exact Finsupp.single_eq_of_ne hp1.symm
    · intro h; exact (h hmem').elim
  · exact Finsupp.notMem_support_iff.mp hmem

def prodToNestedFrac : GroupField k (B × ℚ) →+* GroupField (GroupField k B) ℚ :=
  IsFractionRing.lift
    (g := (algebraMap (AddMonoidAlgebra (GroupField k B) ℚ) (GroupField (GroupField k B) ℚ)).comp
      (prodToNestedAlg k B))
    ((algMap_injective (GroupField k B) ℚ).comp (prodToNestedAlg_injective k B))

lemma prodToNestedFrac_algMap (x : AddMonoidAlgebra k (B × ℚ)) :
    prodToNestedFrac k B (algebraMap (AddMonoidAlgebra k (B × ℚ)) (GroupField k (B × ℚ)) x) =
      algebraMap (AddMonoidAlgebra (GroupField k B) ℚ) (GroupField (GroupField k B) ℚ)
        (prodToNestedAlg k B x) :=
  IsFractionRing.lift_algebraMap _ x

lemma prodToNestedAlg_lift_single (u : AddMonoidAlgebra k B) (q : ℚ) :
    prodToNestedAlg k B (∑ b ∈ u.coeff.support, AddMonoidAlgebra.single (b, q) (u.coeff b)) =
      AddMonoidAlgebra.single q (algebraMap (AddMonoidAlgebra k B) (GroupField k B) u) := by
  rw [map_sum]
  have h1 : ∑ b ∈ u.coeff.support, prodToNestedAlg k B (AddMonoidAlgebra.single (b, q) (u.coeff b)) =
      ∑ b ∈ u.coeff.support, AddMonoidAlgebra.single q
        (algebraMap (AddMonoidAlgebra k B) (GroupField k B) (AddMonoidAlgebra.single b (u.coeff b))) :=
    Finset.sum_congr rfl (fun b _ => prodToNestedAlg_single k B b q (u.coeff b))
  rw [h1]
  have hsingle_sum : ∀ (S : Finset B) (g : B → GroupField k B),
      ∑ b ∈ S, AddMonoidAlgebra.single q (g b) = AddMonoidAlgebra.single q (∑ b ∈ S, g b) := by
    intro S g
    exact (map_sum (AddMonoidAlgebra.singleAddHom (R := GroupField k B) q) g S).symm
  rw [hsingle_sum, ← map_sum]
  congr 2
  apply AddMonoidAlgebra.coeffEquiv.injective
  have h2 := map_sum (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := B))
    (fun b => AddMonoidAlgebra.single b (u.coeff b)) u.coeff.support
  change (∑ b ∈ u.coeff.support, AddMonoidAlgebra.single b (u.coeff b)).coeff = u.coeff
  rw [show (∑ b ∈ u.coeff.support, AddMonoidAlgebra.single b (u.coeff b)).coeff =
      ∑ b ∈ u.coeff.support, Finsupp.single b (u.coeff b) from h2]
  exact Finsupp.sum_single u.coeff

lemma prodToNestedFrac_bijective : Function.Bijective (prodToNestedFrac k B) := by
  refine ⟨RingHom.injective _, fun y => ?_⟩
  obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra (GroupField k B) ℚ) y
  have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero hv
  -- Collect finitely many coefficients from `u` and `v`, and clear their common denominator in `k[B]`.
  let S : Finset ℚ := u.coeff.support ∪ v.coeff.support
  have hclear : ∀ (w : AddMonoidAlgebra (GroupField k B) ℚ) (q : ℚ),
      ∃ (num den : AddMonoidAlgebra k B), den ≠ 0 ∧
        algebraMap (AddMonoidAlgebra k B) (GroupField k B) den * w.coeff q =
          algebraMap (AddMonoidAlgebra k B) (GroupField k B) num := by
    intro w q
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra k B) (w.coeff q)
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    refine ⟨a, b, hb0, ?_⟩
    rw [← hab, mul_div_cancel₀ _ (fun h => hb0 (algMap_injective k B (by rw [map_zero]; exact h)))]
  let du (q : ℚ) : AddMonoidAlgebra k B := Classical.choose (Classical.choose_spec (hclear u q))
  let dv (q : ℚ) : AddMonoidAlgebra k B := Classical.choose (Classical.choose_spec (hclear v q))
  have hdu0 : ∀ q, du q ≠ 0 := fun q => (Classical.choose_spec (Classical.choose_spec (hclear u q))).1
  have hdv0 : ∀ q, dv q ≠ 0 := fun q => (Classical.choose_spec (Classical.choose_spec (hclear v q))).1
  let D : AddMonoidAlgebra k B := (∏ q ∈ S, du q) * (∏ q ∈ S, dv q)
  have hD0 : D ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun q _ => hdu0 q))
    (Finset.prod_ne_zero_iff.mpr (fun q _ => hdv0 q))
  have hlift_mul : ∀ (w : AddMonoidAlgebra (GroupField k B) ℚ),
      (∀ q ∈ w.coeff.support, ∃ num : AddMonoidAlgebra k B,
        algebraMap (AddMonoidAlgebra k B) (GroupField k B) D * w.coeff q =
          algebraMap (AddMonoidAlgebra k B) (GroupField k B) num) →
      ∃ x : AddMonoidAlgebra k (B × ℚ),
        prodToNestedAlg k B x =
          AddMonoidAlgebra.single (0 : ℚ) (algebraMap (AddMonoidAlgebra k B) (GroupField k B) D) * w := by
    intro w hw
    let num (q : ℚ) : AddMonoidAlgebra k B :=
      if h : q ∈ w.coeff.support then Classical.choose (hw q h) else 0
    let x : AddMonoidAlgebra k (B × ℚ) :=
      ∑ q ∈ w.coeff.support, ∑ b ∈ (num q).coeff.support,
        AddMonoidAlgebra.single (b, q) ((num q).coeff b)
    refine ⟨x, ?_⟩
    rw [map_sum]
    have h1 : ∑ q ∈ w.coeff.support,
        prodToNestedAlg k B (∑ b ∈ (num q).coeff.support,
          AddMonoidAlgebra.single (b, q) ((num q).coeff b)) =
        ∑ q ∈ w.coeff.support, AddMonoidAlgebra.single q
          (algebraMap (AddMonoidAlgebra k B) (GroupField k B) (num q)) :=
      Finset.sum_congr rfl (fun q _ => prodToNestedAlg_lift_single k B (num q) q)
    rw [h1]
    have hw_decomp : w = ∑ q ∈ w.coeff.support, AddMonoidAlgebra.single q (w.coeff q) := by
      apply AddMonoidAlgebra.coeffEquiv.injective
      have h2 := map_sum (AddMonoidAlgebra.coeffAddEquiv (R := GroupField k B) (M := ℚ))
        (fun q => AddMonoidAlgebra.single q (w.coeff q)) w.coeff.support
      change w.coeff = (∑ q ∈ w.coeff.support, AddMonoidAlgebra.single q (w.coeff q)).coeff
      rw [show (∑ q ∈ w.coeff.support, AddMonoidAlgebra.single q (w.coeff q)).coeff =
          ∑ q ∈ w.coeff.support, Finsupp.single q (w.coeff q) from h2]
      exact (Finsupp.sum_single w.coeff).symm
    conv_rhs => rw [hw_decomp, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [AddMonoidAlgebra.single_mul_single, zero_add]
    congr 1
    simp only [num, dif_pos hq]
    exact (Classical.choose_spec (hw q hq)).symm
  obtain ⟨xu, hxu⟩ := hlift_mul u (fun q hq => by
    have hqS : q ∈ S := Finset.mem_union_left _ hq
    have hdvd : du q ∣ D := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem du hqS) _
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c * Classical.choose (hclear u q), ?_⟩
    rw [hc, map_mul, mul_comm (algebraMap _ _ (du q)), mul_assoc,
      (Classical.choose_spec (Classical.choose_spec (hclear u q))).2, ← map_mul])
  obtain ⟨xv, hxv⟩ := hlift_mul v (fun q hq => by
    have hqS : q ∈ S := Finset.mem_union_right _ hq
    have hdvd : dv q ∣ D := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem dv hqS) _
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c * Classical.choose (hclear v q), ?_⟩
    rw [hc, map_mul, mul_comm (algebraMap _ _ (dv q)), mul_assoc,
      (Classical.choose_spec (Classical.choose_spec (hclear v q))).2, ← map_mul])
  have hD_alg : algebraMap (AddMonoidAlgebra (GroupField k B) ℚ) (GroupField (GroupField k B) ℚ)
      (AddMonoidAlgebra.single (0 : ℚ) (algebraMap (AddMonoidAlgebra k B) (GroupField k B) D)) ≠ 0 := by
    intro h0
    have h1 : AddMonoidAlgebra.single (0 : ℚ) (algebraMap (AddMonoidAlgebra k B) (GroupField k B) D) = 0 :=
      algMap_injective (GroupField k B) ℚ (h0.trans (map_zero _).symm)
    have h3 := congrArg (fun g : AddMonoidAlgebra (GroupField k B) ℚ => g.coeff 0) h1
    simp at h3
    exact hD0 h3
  refine ⟨algebraMap (AddMonoidAlgebra k (B × ℚ)) (GroupField k (B × ℚ)) xu /
      algebraMap (AddMonoidAlgebra k (B × ℚ)) (GroupField k (B × ℚ)) xv, ?_⟩
  rw [map_div₀, prodToNestedFrac_algMap, prodToNestedFrac_algMap, hxu, hxv,
    map_mul (algebraMap (AddMonoidAlgebra (GroupField k B) ℚ) (GroupField (GroupField k B) ℚ)),
    map_mul (algebraMap (AddMonoidAlgebra (GroupField k B) ℚ) (GroupField (GroupField k B) ℚ)),
    mul_div_mul_left _ _ hD_alg]

def prodToNestedEquiv : GroupField k (B × ℚ) ≃+* GroupField (GroupField k B) ℚ :=
  RingEquiv.ofBijective (prodToNestedFrac k B) (prodToNestedFrac_bijective k B)

lemma prodToNestedEquiv_algMap (x : AddMonoidAlgebra k (B × ℚ)) :
    prodToNestedEquiv k B (algebraMap (AddMonoidAlgebra k (B × ℚ)) (GroupField k (B × ℚ)) x) =
      algebraMap (AddMonoidAlgebra (GroupField k B) ℚ) (GroupField (GroupField k B) ℚ)
        (prodToNestedAlg k B x) :=
  prodToNestedFrac_algMap k B x

omit [IsAddTorsionFree B] in
lemma inlRat_injective : Function.Injective (AddMonoidHom.inl B ℚ) :=
  fun _ _ h => congrArg Prod.fst h

lemma prodToNestedEquiv_inl (f : GroupField k B) :
    prodToNestedEquiv k B (mapFrac (k := k) (AddMonoidHom.inl B ℚ) (inlRat_injective B) f) =
      baseMap (GroupField k B) ℚ f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra k B) f
  rw [map_div₀, map_div₀, map_div₀, mapFrac_algMap, mapFrac_algMap,
    prodToNestedEquiv_algMap, prodToNestedEquiv_algMap]
  have hsingle : ∀ u : AddMonoidAlgebra k B,
      prodToNestedAlg k B (mapAlg (k := k) (AddMonoidHom.inl B ℚ) u) =
        AddMonoidAlgebra.single (0 : ℚ) (algebraMap (AddMonoidAlgebra k B) (GroupField k B) u) := by
    intro u
    have hdecomp : u = ∑ x ∈ u.coeff.support, AddMonoidAlgebra.single x (u.coeff x) := by
      apply AddMonoidAlgebra.coeffEquiv.injective
      have h1 := map_sum (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := B))
        (fun x => AddMonoidAlgebra.single x (u.coeff x)) u.coeff.support
      change u.coeff = (∑ x ∈ u.coeff.support, AddMonoidAlgebra.single x (u.coeff x)).coeff
      rw [show (∑ x ∈ u.coeff.support, AddMonoidAlgebra.single x (u.coeff x)).coeff =
          ∑ x ∈ u.coeff.support, Finsupp.single x (u.coeff x) from h1]
      exact (Finsupp.sum_single u.coeff).symm
    conv_lhs => rw [hdecomp, map_sum]
    have hmap : ∑ x ∈ u.coeff.support, mapAlg (k := k) (AddMonoidHom.inl B ℚ)
          (AddMonoidAlgebra.single x (u.coeff x)) =
        ∑ x ∈ u.coeff.support, AddMonoidAlgebra.single (x, (0 : ℚ)) (u.coeff x) :=
      Finset.sum_congr rfl (fun x _ => mapAlg_single _ _ _)
    rw [hmap]
    exact prodToNestedAlg_lift_single k B u 0
  rw [hsingle a, hsingle b, baseMap_apply, baseMap_apply]

lemma prodToNestedEquiv_mono_inr (q : ℚ) :
    prodToNestedEquiv k B (monoVal k (B × ℚ) (0, q)) = monoVal (GroupField k B) ℚ q := by
  rw [monoVal, prodToNestedEquiv_algMap, prodToNestedAlg_single]
  change algebraMap (AddMonoidAlgebra (GroupField k B) ℚ) (GroupField (GroupField k B) ℚ)
    (AddMonoidAlgebra.single q (algebraMap (AddMonoidAlgebra k B) (GroupField k B) 1)) = _
  rw [map_one]
  rfl

/-- Successor splitting: for `CharZero k`, `Defect k (B × ℚ) ≃+ Defect k B × (C →₀ ℤ)`. -/
lemma exists_prod_rat_complement [CharZero k] :
    ∃ (C : Type) (e : (Defect k B) × (C →₀ ℤ) ≃+ Defect k (B × ℚ)),
      ∀ x : Defect k B, e (x, 0) =
        mapDefect (k := k) (AddMonoidHom.inl B ℚ) (inlRat_injective B) x := by
  let inlB : B →+ B × ℚ := AddMonoidHom.inl B ℚ
  have hinlB : Function.Injective inlB := inlRat_injective B
  -- Surjective homomorphism `proj : Defect k (B × ℚ) →+ Defect (GroupField k B) ℚ`
  let projMul : ((GroupField k (B × ℚ))ˣ ⧸ monSubgroup k (B × ℚ)) →*
      ((GroupField (GroupField k B) ℚ)ˣ ⧸ monSubgroup (GroupField k B) ℚ) :=
    QuotientGroup.map (monSubgroup k (B × ℚ)) (monSubgroup (GroupField k B) ℚ)
      (Units.map (prodToNestedEquiv k B).toMonoidHom)
      (by
        rintro u ⟨c, ⟨b, q⟩, hu⟩
        have hf_ne : baseMap k B (c : k) * monoVal k B b ≠ 0 :=
          mul_ne_zero (fun h => c.ne_zero (baseMap_injective k B (by rw [map_zero]; exact h)))
            (monoVal_ne_zero k B b)
        refine ⟨Units.mk0 (baseMap k B (c : k) * monoVal k B b) hf_ne, q, ?_⟩
        change prodToNestedEquiv k B (u : GroupField k (B × ℚ)) =
          baseMap (GroupField k B) ℚ (baseMap k B (c : k) * monoVal k B b) *
          monoVal (GroupField k B) ℚ q
        have hdecomp : (b, q) = (b, (0 : ℚ)) + ((0 : B), q) := by ext <;> simp
        rw [hu, hdecomp, monoVal_add, ← mul_assoc, map_mul, prodToNestedEquiv_mono_inr]
        congr 1
        have hbm : baseMap k (B × ℚ) (c : k) * monoVal k (B × ℚ) (b, (0 : ℚ)) =
            mapFrac (k := k) inlB hinlB (baseMap k B (c : k) * monoVal k B b) := by
          rw [map_mul, mapFrac_base, mapFrac_monoVal]; rfl
        rw [hbm, prodToNestedEquiv_inl])
  let proj : Defect k (B × ℚ) →+ Defect (GroupField k B) ℚ :=
    { toFun := fun x => Defect.ofQuot (projMul (Defect.toQuot x))
      map_zero' := by rw [Defect.zero_def, Defect.toQuot_ofQuot, map_one]; rfl
      map_add' := fun x y => by rw [Defect.add_def, Defect.toQuot_ofQuot, map_mul]; rfl }
  have hproj_surj : Function.Surjective proj := by
    intro y
    induction y using Defect.induction_on with | h v =>
    let u : (GroupField k (B × ℚ))ˣ := Units.map (prodToNestedEquiv k B).symm.toMonoidHom v
    refine ⟨Defect.mk u, ?_⟩
    change Defect.mk (Units.map (prodToNestedEquiv k B).toMonoidHom u) = Defect.mk v
    congr 1
    apply Units.ext
    change prodToNestedEquiv k B ((prodToNestedEquiv k B).symm (v : GroupField (GroupField k B) ℚ)) = v
    exact (prodToNestedEquiv k B).apply_symm_apply _
  let ιB : Defect k B →+ Defect k (B × ℚ) := mapDefect (k := k) inlB hinlB
  have hιB_inj : Function.Injective ιB := mapDefect_injective inlB hinlB
  -- Characterize `proj.ker` as `ιB.range`.
  let M : AddSubgroup (Defect k (B × ℚ)) := ιB.range
  have hker : ∀ x : Defect k (B × ℚ), proj x = 0 ↔ x ∈ M := by
    intro x
    constructor
    · intro hx
      induction x using Defect.induction_on with | h u =>
      have hmem : Units.map (prodToNestedEquiv k B).toMonoidHom u ∈ monSubgroup (GroupField k B) ℚ :=
        (Defect.mk_eq_zero_iff _).mp hx
      rcases hmem with ⟨f, q, hfq⟩
      refine ⟨Defect.mk f, ?_⟩
      change mapDefect (k := k) inlB hinlB (Defect.mk f) = Defect.mk u
      rw [mapDefect_mk, Defect.mk_eq_iff]
      refine ⟨1, (0, q), ?_⟩
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one, map_one, one_mul]
      have hfu : (u : GroupField k (B × ℚ)) =
          mapFrac (k := k) inlB hinlB (f : GroupField k B) * monoVal k (B × ℚ) (0, q) := by
        apply (prodToNestedEquiv k B).injective
        rw [map_mul, prodToNestedEquiv_inl, prodToNestedEquiv_mono_inr]
        exact hfq
      have hinv : ((Units.map (mapFrac (k := k) inlB hinlB).toMonoidHom f : (GroupField k (B × ℚ))ˣ) :
          GroupField k (B × ℚ))⁻¹ * (u : GroupField k (B × ℚ)) = monoVal k (B × ℚ) (0, q) := by
        change (mapFrac (k := k) inlB hinlB (f : GroupField k B))⁻¹ * (u : GroupField k (B × ℚ)) = _
        rw [hfu, ← mul_assoc, inv_mul_cancel₀
          (fun h => f.ne_zero (mapFrac_injective inlB hinlB (by rw [map_zero]; exact h))), one_mul]
      exact hinv
    · rintro ⟨y, rfl⟩
      induction y using Defect.induction_on with | h f =>
      change Defect.mk (Units.map (prodToNestedEquiv k B).toMonoidHom
        (Units.map (mapFrac (k := k) inlB hinlB).toMonoidHom f)) = 0
      rw [Defect.mk_eq_zero_iff]
      refine ⟨f, 0, ?_⟩
      change prodToNestedEquiv k B (mapFrac (k := k) inlB hinlB (f : GroupField k B)) =
        baseMap (GroupField k B) ℚ (f : GroupField k B) * monoVal (GroupField k B) ℚ 0
      rw [prodToNestedEquiv_inl, monoVal_zero, mul_one]
  -- Thus `Defect k (B × ℚ) ⧸ M ≃+ Defect (GroupField k B) ℚ` is free abelian!
  let qEquiv : (Defect k (B × ℚ) ⧸ M) ≃+ Defect (GroupField k B) ℚ :=
    AddEquiv.ofBijective
      (QuotientAddGroup.lift M proj (fun x hx => (hker x).mpr hx))
      ⟨fun a b hab => by
        induction a using QuotientAddGroup.induction_on with | H x =>
        induction b using QuotientAddGroup.induction_on with | H y =>
        have hxy : proj (-x + y) = 0 := by
          have h1 : proj x = proj y := hab
          rw [map_add, map_neg, h1, neg_add_cancel]
        exact (QuotientAddGroup.eq).mpr ((hker (-x + y)).mp hxy),
       fun z => by
        obtain ⟨x, rfl⟩ := hproj_surj z
        exact ⟨QuotientAddGroup.mk x, rfl⟩⟩
  have hQ_free : IsFreeAbelian (Defect k (B × ℚ) ⧸ M) :=
    isFreeAbelian_of_equiv qEquiv (isFreeAbelian_defect_rat (GroupField k B))
  obtain ⟨C, eSplit, heSplit⟩ := exists_splitting_of_free_quotient M hQ_free
  let fM : Defect k B →+ M :=
    { toFun := fun x => ⟨ιB x, ⟨x, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero ιB)
      map_add' := fun x y => Subtype.ext (map_add ιB x y) }
  let eM : Defect k B ≃+ M :=
    AddEquiv.ofBijective fM
      ⟨fun x y h => hιB_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let prodIso : (Defect k B) × (C →₀ ℤ) ≃+ M × (C →₀ ℤ) :=
    { toFun := fun p => (eM p.1, p.2)
      invFun := fun p => (eM.symm p.1, p.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp
      map_add' := fun p₁ p₂ => Prod.ext (map_add eM _ _) rfl }
  let e : (Defect k B) × (C →₀ ℤ) ≃+ Defect k (B × ℚ) := prodIso.trans eSplit.symm
  refine ⟨C, e, fun x => ?_⟩
  change eSplit.symm (eM x, 0) = ιB x
  apply eSplit.injective
  rw [eSplit.apply_symm_apply]
  exact (heSplit (eM x)).symm

end ProdRatSplitting

private lemma defect_mem_range_subtype {k A : Type} [Field k] [AddCommGroup A] [IsAddTorsionFree A]
    (M : AddSubgroup A) (u : (GroupField k A)ˣ)
    (a b : AddMonoidAlgebra k A) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : (u : GroupField k A) =
      algebraMap (AddMonoidAlgebra k A) (GroupField k A) a /
      algebraMap (AddMonoidAlgebra k A) (GroupField k A) b)
    (haM : ∀ v ∈ a.coeff.support, v ∈ M) (hbM : ∀ v ∈ b.coeff.support, v ∈ M) :
    Defect.mk u ∈ Set.range (mapDefect (k := k) M.subtype (subtype_inj M)) := by
  have hlift_alg : ∀ (x : AddMonoidAlgebra k A), (∀ v ∈ x.coeff.support, v ∈ M) →
      ∃ x₀ : AddMonoidAlgebra k M, mapAlg (k := k) M.subtype x₀ = x := by
    intro x hx
    let x₀ : AddMonoidAlgebra k M :=
      ∑ v ∈ x.coeff.support, AddMonoidAlgebra.single
        (if h : v ∈ M then (⟨v, h⟩ : M) else 0) (x.coeff v)
    refine ⟨x₀, ?_⟩
    rw [map_sum]
    have h1 : ∑ v ∈ x.coeff.support, mapAlg (k := k) M.subtype
        (AddMonoidAlgebra.single (if h : v ∈ M then (⟨v, h⟩ : M) else 0) (x.coeff v)) =
        ∑ v ∈ x.coeff.support, AddMonoidAlgebra.single v (x.coeff v) := by
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [mapAlg_single, dif_pos (hx v hv)]; rfl
    rw [h1]
    apply AddMonoidAlgebra.coeffEquiv.injective
    have h2 := map_sum (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := A))
      (fun v => AddMonoidAlgebra.single v (x.coeff v)) x.coeff.support
    change (∑ v ∈ x.coeff.support, AddMonoidAlgebra.single v (x.coeff v)).coeff = x.coeff
    rw [show (∑ v ∈ x.coeff.support, AddMonoidAlgebra.single v (x.coeff v)).coeff =
        ∑ v ∈ x.coeff.support, Finsupp.single v (x.coeff v) from h2]
    exact Finsupp.sum_single x.coeff
  obtain ⟨a₀, ha₀⟩ := hlift_alg a haM
  obtain ⟨b₀, hb₀⟩ := hlift_alg b hbM
  have ha₀0 : a₀ ≠ 0 := fun h => ha0 (by rw [← ha₀, h, map_zero])
  have hb₀0 : b₀ ≠ 0 := fun h => hb0 (by rw [← hb₀, h, map_zero])
  let w_val : GroupField k M :=
    algebraMap (AddMonoidAlgebra k M) (GroupField k M) a₀ /
    algebraMap (AddMonoidAlgebra k M) (GroupField k M) b₀
  have hw_ne : w_val ≠ 0 := div_ne_zero
    (fun h => ha₀0 (algMap_injective k M (h.trans (map_zero _).symm)))
    (fun h => hb₀0 (algMap_injective k M (h.trans (map_zero _).symm)))
  let w : (GroupField k M)ˣ := Units.mk0 w_val hw_ne
  refine ⟨Defect.mk w, ?_⟩
  rw [mapDefect_mk]
  congr 1
  apply Units.ext
  change mapFrac (k := k) M.subtype (subtype_inj M) w_val = (u : GroupField k A)
  simp only [w_val, map_div₀, mapFrac_algMap, ha₀, hb₀]
  exact hab.symm

private lemma defect_eq_zero_of_zero_supp {k A : Type} [Field k] [AddCommGroup A] [IsAddTorsionFree A]
    (u : (GroupField k A)ˣ) (a b : AddMonoidAlgebra k A) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : (u : GroupField k A) =
      algebraMap (AddMonoidAlgebra k A) (GroupField k A) a /
      algebraMap (AddMonoidAlgebra k A) (GroupField k A) b)
    (ha0s : ∀ v ∈ a.coeff.support, v = 0) (hb0s : ∀ v ∈ b.coeff.support, v = 0) :
    Defect.mk u = 0 := by
  have hsingle0 : ∀ (x : AddMonoidAlgebra k A), (∀ v ∈ x.coeff.support, v = 0) →
      x = AddMonoidAlgebra.single (0 : A) (x.coeff 0) := by
    intro x hx
    apply AddMonoidAlgebra.coeffEquiv.injective
    ext v
    by_cases hv : v = 0
    · subst hv; simp
    · have hxv : x.coeff v = 0 := by
        by_contra hnz
        exact hv (hx v (Finsupp.mem_support_iff.mpr hnz))
      change x.coeff v = (Finsupp.single (0 : A) (x.coeff 0)) v
      rw [hxv, Finsupp.single_eq_of_ne hv]
  have ha_eq := hsingle0 a ha0s
  have hb_eq := hsingle0 b hb0s
  have hca : a.coeff 0 ≠ 0 := fun h => ha0 (by rw [ha_eq, h, AddMonoidAlgebra.single_zero])
  have hcb : b.coeff 0 ≠ 0 := fun h => hb0 (by rw [hb_eq, h, AddMonoidAlgebra.single_zero])
  rw [Defect.mk_eq_zero_iff]
  refine ⟨Units.mk0 (a.coeff 0) hca * (Units.mk0 (b.coeff 0) hcb)⁻¹, 0, ?_⟩
  rw [monoVal_zero, mul_one, hab]
  conv_lhs => rw [ha_eq, hb_eq]
  rw [← baseMap_apply, ← baseMap_apply]
  change baseMap k A (a.coeff 0) / baseMap k A (b.coeff 0) =
    baseMap k A (a.coeff 0 * (b.coeff 0)⁻¹)
  rw [map_mul, map_inv₀, div_eq_mul_inv]

/-- Proposition 4.3 (Divisible case): for `CharZero k` and any `ι : Type`, `Defect k (ι →₀ ℚ)` is free abelian. -/
theorem isFreeAbelian_defect_finsupp_rat (k ι : Type) [Field k] [CharZero k] :
    IsFreeAbelian (Defect k (ι →₀ ℚ)) := by
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hwf : WellFounded ((· < ·) : ι → ι → Prop) := WellOrderingRel.isWellOrder.wf
  -- Subgroups `Vlt i` and `Vle i` of `ι →₀ ℚ`.
  let Vlt (i : ι) : AddSubgroup (ι →₀ ℚ) :=
    { carrier := {v | ∀ j ∈ v.support, j < i}
      zero_mem' := fun j hj => by simp at hj
      add_mem' := fun {u v} hu hv j hj => by
        rcases Finset.mem_union.mp (Finsupp.support_add hj) with h | h
        · exact hu j h
        · exact hv j h
      neg_mem' := fun {u} hu j hj => hu j (by simpa using hj) }
  let Vle (i : ι) : AddSubgroup (ι →₀ ℚ) :=
    { carrier := {v | ∀ j ∈ v.support, j ≤ i}
      zero_mem' := fun j hj => by simp at hj
      add_mem' := fun {u v} hu hv j hj => by
        rcases Finset.mem_union.mp (Finsupp.support_add hj) with h | h
        · exact hu j h
        · exact hv j h
      neg_mem' := fun {u} hu j hj => hu j (by simpa using hj) }
  -- `Vlt i × ℚ ≃+ Vle i` sending `(u, q) ↦ u + single i q`.
  let inclLtLe (i : ι) : Vlt i →+ Vle i :=
    { toFun := fun u => ⟨u.1, fun j hj => le_of_lt (u.2 j hj)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hinclLtLe : ∀ i, Function.Injective (inclLtLe i) :=
    fun _ _ _ h => Subtype.ext (by simpa [inclLtLe] using congrArg Subtype.val h)
  let vleEquiv (i : ι) : Vlt i × ℚ ≃+ Vle i :=
    { toFun := fun p => ⟨p.1.1 + Finsupp.single i p.2, fun j hj => by
        rcases Finset.mem_union.mp (Finsupp.support_add hj) with h | h
        · exact le_of_lt (p.1.2 j h)
        · have hji : j = i := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
          exact le_of_eq hji⟩
      invFun := fun v => (⟨v.1.erase i, fun j hj => by
        rw [Finsupp.support_erase] at hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        exact lt_of_le_of_ne (v.2 j (Finset.mem_erase.mp hj).2) hne⟩, v.1 i)
      left_inv := fun ⟨u, q⟩ => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · ext j
          by_cases hji : j = i
          · subst hji
            have hu0 : u.1 j = 0 := by
              by_contra hnz
              exact lt_irrefl j (u.2 j (Finsupp.mem_support_iff.mpr hnz))
            simp [hu0]
          · rw [Finsupp.erase_ne hji, Finsupp.add_apply, Finsupp.single_eq_of_ne hji,
              add_zero]
        · have hu0 : u.1 i = 0 := by
            by_contra hnz
            exact lt_irrefl i (u.2 i (Finsupp.mem_support_iff.mpr hnz))
          simp [hu0]
      right_inv := fun v => by
        apply Subtype.ext
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · rw [Finsupp.add_apply, Finsupp.erase_ne hji, Finsupp.single_eq_of_ne hji,
            add_zero]
      map_add' := fun p₁ p₂ => by
        apply Subtype.ext
        change (p₁.1.1 + p₂.1.1) + Finsupp.single i (p₁.2 + p₂.2) =
          (p₁.1.1 + Finsupp.single i p₁.2) + (p₂.1.1 + Finsupp.single i p₂.2)
        rw [Finsupp.single_add]; abel }
  -- Transport `exists_prod_rat_complement` to `Defect k (Vlt i) × (C i →₀ ℤ) ≃+ Defect k (Vle i)`.
  have hstep : ∀ i : ι, ∃ (Ci : Type) (ei : Defect k (Vlt i) × (Ci →₀ ℤ) ≃+ Defect k (Vle i)),
      ∀ x : Defect k (Vlt i), ei (x, 0) = mapDefect (k := k) (inclLtLe i) (hinclLtLe i) x := by
    intro i
    obtain ⟨Ci, e₀, he₀⟩ := exists_prod_rat_complement k (Vlt i)
    let eV : Defect k (Vlt i × ℚ) ≃+ Defect k (Vle i) :=
      AddEquiv.ofBijective
        (mapDefect (k := k) (vleEquiv i).toAddMonoidHom (vleEquiv i).injective)
        ⟨mapDefect_injective _ _, fun y => by
          let inv := mapDefect (k := k) (vleEquiv i).symm.toAddMonoidHom (vleEquiv i).symm.injective
          refine ⟨inv y, ?_⟩
          have hcomp := mapDefect_comp (k := k) (vleEquiv i).symm.toAddMonoidHom
            (vleEquiv i).symm.injective (vleEquiv i).toAddMonoidHom (vleEquiv i).injective
          have h1 := congrArg (fun φ : Defect k (Vle i) →+ Defect k (Vle i) => φ y) hcomp
          simp only [AddMonoidHom.comp_apply] at h1
          rw [h1]
          have hid : (vleEquiv i).toAddMonoidHom.comp (vleEquiv i).symm.toAddMonoidHom =
              AddMonoidHom.id (Vle i) := by ext v; simp
          rw [mapDefect_congr (k := k) hid _ Function.injective_id]
          induction y using Defect.induction_on with | h u =>
          rw [mapDefect_mk]
          congr 1
          apply Units.ext
          have hfid : mapFrac (k := k) (AddMonoidHom.id (Vle i)) Function.injective_id =
              RingHom.id (GroupField k (Vle i)) := by
            apply IsFractionRing.ringHom_ext (A := AddMonoidAlgebra k (Vle i))
            intro x
            simp only [RingHom.id_apply, mapFrac_algMap]
            congr 1
            apply AddMonoidAlgebra.coeffEquiv.injective
            change Finsupp.mapDomain id x.coeff = x.coeff
            exact Finsupp.mapDomain_id
          change mapFrac (k := k) (AddMonoidHom.id (Vle i)) Function.injective_id (u : GroupField k (Vle i)) = u
          rw [hfid]; rfl⟩
    refine ⟨Ci, e₀.trans eV, fun x => ?_⟩
    change mapDefect (k := k) (vleEquiv i).toAddMonoidHom (vleEquiv i).injective (e₀ (x, 0)) = _
    rw [he₀ x]
    have hcomp := mapDefect_comp (k := k) (AddMonoidHom.inl (Vlt i) ℚ)
      (inlRat_injective (Vlt i)) (vleEquiv i).toAddMonoidHom (vleEquiv i).injective
    have h1 := congrArg (fun φ : Defect k (Vlt i) →+ Defect k (Vle i) => φ x) hcomp
    simp only [AddMonoidHom.comp_apply] at h1
    rw [h1]
    have heq : (vleEquiv i).toAddMonoidHom.comp (AddMonoidHom.inl (Vlt i) ℚ) = inclLtLe i := by
      apply AddMonoidHom.ext; intro u; apply Subtype.ext
      change u.1 + Finsupp.single i (0 : ℚ) = u.1; simp
    exact congrArg (fun φ : Defect k (Vlt i) →+ Defect k (Vle i) => φ x)
      (mapDefect_congr (k := k) heq _ _)
  let C (i : ι) : Type := Classical.choose (hstep i)
  let e (i : ι) : Defect k (Vlt i) × (C i →₀ ℤ) ≃+ Defect k (Vle i) :=
    Classical.choose (Classical.choose_spec (hstep i))
  have he_fst : ∀ i (x : Defect k (Vlt i)),
      e i (x, 0) = mapDefect (k := k) (inclLtLe i) (hinclLtLe i) x :=
    fun i => Classical.choose_spec (Classical.choose_spec (hstep i))
  let ιLe (i : ι) : Defect k (Vle i) →+ Defect k (ι →₀ ℚ) :=
    mapDefect (k := k) (Vle i).subtype (subtype_inj (Vle i))
  let ιLt (i : ι) : Defect k (Vlt i) →+ Defect k (ι →₀ ℚ) :=
    mapDefect (k := k) (Vlt i).subtype (subtype_inj (Vlt i))
  have hιLe_inj : ∀ i, Function.Injective (ιLe i) := fun i => mapDefect_injective _ _
  have hιLt_eq : ∀ i (x : Defect k (Vlt i)),
      ιLe i (mapDefect (k := k) (inclLtLe i) (hinclLtLe i) x) = ιLt i x := by
    intro i x
    have hcomp := mapDefect_comp (k := k) (inclLtLe i) (hinclLtLe i)
      (Vle i).subtype (subtype_inj (Vle i))
    have h1 := congrArg (fun φ : Defect k (Vlt i) →+ Defect k (ι →₀ ℚ) => φ x) hcomp
    simp only [AddMonoidHom.comp_apply] at h1
    rw [h1]
    exact congrArg (fun φ : Defect k (Vlt i) →+ Defect k (ι →₀ ℚ) => φ x)
      (mapDefect_congr (k := k) (by ext u; rfl) _ _)
  have hle_lt : ∀ {i j : ι}, i < j → ∀ y, y ∈ Set.range (ιLe i) → y ∈ Set.range (ιLt j) := by
    rintro i j hij y ⟨x, rfl⟩
    let emb : Vle i →+ Vlt j :=
      { toFun := fun v => ⟨v.1, fun r hr => lt_of_le_of_lt (v.2 r hr) hij⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hemb : Function.Injective emb :=
      fun _ _ h => Subtype.ext (by simpa [emb] using congrArg Subtype.val h)
    refine ⟨mapDefect (k := k) emb hemb x, ?_⟩
    have hcomp := mapDefect_comp (k := k) emb hemb (Vlt j).subtype (subtype_inj (Vlt j))
    have h1 := congrArg (fun φ : Defect k (Vle i) →+ Defect k (ι →₀ ℚ) => φ x) hcomp
    simp only [AddMonoidHom.comp_apply] at h1
    rw [h1]
    exact congrArg (fun φ : Defect k (Vle i) →+ Defect k (ι →₀ ℚ) => φ x)
      (mapDefect_congr (k := k) (by ext v; rfl) _ _)
  -- Basis index `Idx = Σ i : ι, C i` and homomorphism `Ψ : (Idx →₀ ℤ) →+ Defect k (ι →₀ ℚ)`.
  let Idx : Type := Σ i : ι, C i
  let gen : Idx → Defect k (ι →₀ ℚ) := fun ⟨i, c⟩ => ιLe i (e i (0, Finsupp.single c 1))
  let Ψ : (Idx →₀ ℤ) →+ Defect k (ι →₀ ℚ) := Finsupp.liftAddHom (fun idx =>
    { toFun := fun z : ℤ => z • gen idx
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul (gen idx) a b })
  have hΨ_lt : ∀ (i₀ : ι) (f : Idx →₀ ℤ),
      (∀ idx ∈ f.support, idx.1 < i₀) → Ψ f ∈ Set.range (ιLt i₀) := by
    intro i₀ f hf
    have hsum : Ψ f = ∑ idx ∈ f.support, f idx • gen idx := by
      simp [Ψ, Finsupp.liftAddHom_apply, Finsupp.sum]
    rw [hsum]
    have hterm : ∀ idx ∈ f.support, ∃ x : Defect k (Vlt i₀), ιLt i₀ x = f idx • gen idx := by
      intro idx hidx
      obtain ⟨x, hx⟩ := hle_lt (hf idx hidx) (gen idx) ⟨e idx.1 (0, Finsupp.single idx.2 1), rfl⟩
      exact ⟨f idx • x, by rw [map_zsmul (ιLt i₀), hx]⟩
    refine ⟨∑ idx ∈ f.support, if h : idx ∈ f.support then Classical.choose (hterm idx h) else 0, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl (fun idx hidx => ?_)
    rw [dif_pos hidx, Classical.choose_spec (hterm idx hidx)]
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf_ne
    have hsupp_ne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf_ne
    let S : Finset ι := f.support.image Sigma.fst
    have hS_ne : S.Nonempty := hsupp_ne.image _
    let i₀ : ι := S.max' hS_ne
    have hi₀_mem : i₀ ∈ S := Finset.max'_mem S hS_ne
    obtain ⟨⟨i', c₀⟩, hc₀_supp, hi'_eq⟩ := Finset.mem_image.mp hi₀_mem
    dsimp only at hi'_eq
    subst hi'_eq
    let f_lt : Idx →₀ ℤ := f.filter (fun idx => idx.1 < i₀)
    let f_eq : Idx →₀ ℤ := f.filter (fun idx => idx.1 = i₀)
    have hf_split : f = f_lt + f_eq := by
      ext idx
      simp only [Finsupp.add_apply, f_lt, f_eq, Finsupp.filter_apply]
      by_cases hmem : idx ∈ f.support
      · have hle : idx.1 ≤ i₀ := Finset.le_max' S idx.1 (Finset.mem_image_of_mem _ hmem)
        rcases lt_or_eq_of_le hle with hlt | heq
        · simp [hlt, ne_of_lt hlt]
        · simp [heq]
      · have h0 : f idx = 0 := Finsupp.notMem_support_iff.mp hmem
        simp [h0]
    have hlt_mem : Ψ f_lt ∈ Set.range (ιLt i₀) := by
      refine hΨ_lt i₀ f_lt (fun idx hmem => ?_)
      have hne : f_lt idx ≠ 0 := Finsupp.mem_support_iff.mp hmem
      simp only [f_lt, Finsupp.filter_apply] at hne
      by_contra hnot
      rw [if_neg hnot] at hne
      exact hne rfl
    obtain ⟨x, hx⟩ := hlt_mem
    have hinj_c : Function.Injective (fun c : C i₀ => (⟨i₀, c⟩ : Idx)) :=
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
    let b : C i₀ →₀ ℤ := Finsupp.ofSupportFinite (fun c => f ⟨i₀, c⟩)
      (by
        have hsub : Function.support (fun c => f ⟨i₀, c⟩) ⊆
            (fun c : C i₀ => (⟨i₀, c⟩ : Idx)) ⁻¹' (f.support : Set Idx) :=
          fun c hc => Finsupp.mem_support_iff.mpr hc
        exact (f.support.finite_toSet.preimage hinj_c.injOn).subset hsub)
    have hfeq_val : Ψ f_eq = ιLe i₀ (e i₀ (0, b)) := by
      have hb_eq : f_eq = Finsupp.mapDomain (fun c : C i₀ => (⟨i₀, c⟩ : Idx)) b := by
        ext ⟨j, c⟩
        by_cases hji : j = i₀
        · subst hji
          simp only [f_eq, Finsupp.filter_apply, if_true]
          rw [Finsupp.mapDomain_apply hinj_c]
          rfl
        · simp only [f_eq, Finsupp.filter_apply, if_neg hji]
          symm
          by_contra hnz
          have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hnz)
          obtain ⟨c', _, hc'⟩ := Finset.mem_image.mp hmem
          exact hji (Sigma.mk.inj hc').1.symm
      rw [hb_eq]
      induction b using Finsupp.induction_linear with
      | zero =>
        rw [Finsupp.mapDomain_zero, map_zero]
        have h00 : ((0 : Defect k (Vlt i₀)), (0 : C i₀ →₀ ℤ)) = 0 := rfl
        rw [h00, map_zero, map_zero]
      | add b₁ b₂ h₁ h₂ =>
        rw [Finsupp.mapDomain_add, map_add, h₁, h₂, ← map_add (ιLe i₀), ← map_add (e i₀)]
        congr 2; exact Prod.ext (zero_add (0 : Defect k (Vlt i₀))) rfl
      | single c z =>
        rw [Finsupp.mapDomain_single]
        simp only [Ψ, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, gen]
        rw [← map_zsmul (ιLe i₀), ← map_zsmul (e i₀)]
        congr 2
        exact Prod.ext (by change z • (0 : Defect k (Vlt i₀)) = 0; exact zsmul_zero (α := Defect k (Vlt i₀)) z)
          (by change z • Finsupp.single c (1 : ℤ) = Finsupp.single c z
              rw [Finsupp.smul_single, smul_eq_mul, mul_one])
    have hzero : ιLe i₀ (e i₀ (x, b)) = 0 := by
      have he_add : e i₀ (x, b) = e i₀ (x, 0) + e i₀ (0, b) := by
        rw [← map_add (e i₀)]
        congr 1; exact Prod.ext (add_zero x).symm (zero_add b).symm
      rw [he_add, map_add, he_fst i₀ x, hιLt_eq i₀ x, hx, ← hfeq_val, ← map_add, ← hf_split, hf]
    have hxb0 : e i₀ (x, b) = 0 := hιLe_inj i₀ (hzero.trans (map_zero (ιLe i₀)).symm)
    have hpair0 : (x, b) = (0, 0) := (e i₀).injective (hxb0.trans (map_zero (e i₀)).symm)
    have hb0 : b = 0 := congrArg Prod.snd hpair0
    have hc₀0 : f ⟨i₀, c₀⟩ = 0 := congrArg (fun g : C i₀ →₀ ℤ => g c₀) hb0
    exact (Finsupp.mem_support_iff.mp hc₀_supp) hc₀0
  have hΨ_surj : Function.Surjective Ψ := by
    -- First show by well-founded induction on `i₀ : ι` that `range (ιLe i₀) ⊆ range Ψ`.
    have hle_sub : ∀ (i₀ : ι) (x : Defect k (Vle i₀)), ∃ f : Idx →₀ ℤ, Ψ f = ιLe i₀ x := by
      intro i₀
      refine hwf.induction
        (C := fun i₀ => ∀ x : Defect k (Vle i₀), ∃ f : Idx →₀ ℤ, Ψ f = ιLe i₀ x)
        i₀ (fun i₀ ih => ?_)
      intro x
      rcases hxb : (e i₀).symm x with ⟨x_lt, b⟩
      have hx : x = e i₀ (x_lt, b) := by rw [← hxb, (e i₀).apply_symm_apply]
      clear hxb
      -- Show `ιLt i₀ x_lt ∈ range Ψ` by extracting max coordinate `< i₀`.
      obtain ⟨f₁, hf₁⟩ : ∃ f₁ : Idx →₀ ℤ, Ψ f₁ = ιLt i₀ x_lt := by
        induction x_lt using Defect.induction_on with | h u_lt =>
        obtain ⟨a, d, hd, had⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra k (Vlt i₀))
          (u_lt : GroupField k (Vlt i₀))
        have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
        have ha0 : a ≠ 0 := by
          intro h0; rw [h0, map_zero, zero_div] at had; exact u_lt.ne_zero had.symm
        let u : (GroupField k (ι →₀ ℚ))ˣ :=
          Units.map (mapFrac (k := k) (Vlt i₀).subtype (subtype_inj (Vlt i₀))).toMonoidHom u_lt
        let a' := mapAlg (k := k) (Vlt i₀).subtype a
        let d' := mapAlg (k := k) (Vlt i₀).subtype d
        have ha'0 : a' ≠ 0 := fun h => ha0 (mapAlg_injective _ (subtype_inj (Vlt i₀)) (h.trans (map_zero _).symm))
        have hd'0 : d' ≠ 0 := fun h => hd0 (mapAlg_injective _ (subtype_inj (Vlt i₀)) (h.trans (map_zero _).symm))
        have hu_eq : (u : GroupField k (ι →₀ ℚ)) =
            algebraMap (AddMonoidAlgebra k (ι →₀ ℚ)) (GroupField k (ι →₀ ℚ)) a' /
            algebraMap (AddMonoidAlgebra k (ι →₀ ℚ)) (GroupField k (ι →₀ ℚ)) d' := by
          change mapFrac (k := k) (Vlt i₀).subtype (subtype_inj (Vlt i₀)) (u_lt : GroupField k (Vlt i₀)) = _
          rw [← had, map_div₀, mapFrac_algMap, mapFrac_algMap]
        have hsupp_lt : ∀ v ∈ a'.coeff.support ∪ d'.coeff.support, ∀ j ∈ v.support, j < i₀ := by
          intro v hv j hj
          rcases Finset.mem_union.mp hv with h | h
          · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
            exact w.2 j hj
          · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
            exact w.2 j hj
        have hιLt_mk : ιLt i₀ (Defect.mk u_lt) = Defect.mk u := mapDefect_mk _ _ _
        rw [hιLt_mk]
        let coords : Finset ι := (a'.coeff.support ∪ d'.coeff.support).biUnion Finsupp.support
        by_cases hcoords : coords.Nonempty
        · let i₁ : ι := coords.max' hcoords
          have hi₁_mem : i₁ ∈ coords := Finset.max'_mem coords hcoords
          obtain ⟨v₀, hv₀, hi₁_v₀⟩ := Finset.mem_biUnion.mp hi₁_mem
          have hi₁_lt : i₁ < i₀ := hsupp_lt v₀ hv₀ i₁ hi₁_v₀
          have hmem_le : Defect.mk u ∈ Set.range (ιLe i₁) :=
            defect_mem_range_subtype (Vle i₁) u a' d' ha'0 hd'0 hu_eq
              (fun v hv j hj => Finset.le_max' coords j (Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_left _ hv, hj⟩))
              (fun v hv j hj => Finset.le_max' coords j (Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_right _ hv, hj⟩))
          obtain ⟨x₁, hx₁⟩ := hmem_le
          obtain ⟨f₁, hf₁⟩ := ih i₁ hi₁_lt x₁
          refine ⟨f₁, hf₁.trans hx₁⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hcoords
          have hall0 : ∀ v ∈ a'.coeff.support ∪ d'.coeff.support, v = 0 := by
            intro v hv
            ext j
            by_contra hnz
            have hj : j ∈ coords := Finset.mem_biUnion.mpr ⟨v, hv, Finsupp.mem_support_iff.mpr hnz⟩
            rw [hcoords] at hj; exact Finset.notMem_empty j hj
          have h0 : Defect.mk u = (0 : Defect k (ι →₀ ℚ)) :=
            defect_eq_zero_of_zero_supp u a' d' ha'0 hd'0 hu_eq
              (fun v hv => hall0 v (Finset.mem_union_left _ hv))
              (fun v hv => hall0 v (Finset.mem_union_right _ hv))
          exact ⟨0, by rw [map_zero]; exact h0.symm⟩
      -- Express `ιLe i₀ (e i₀ (0, b))` as `Ψ f₂`.
      have hf₂_all : ∀ b' : C i₀ →₀ ℤ,
          Ψ (Finsupp.mapDomain (fun c : C i₀ => (⟨i₀, c⟩ : Idx)) b') = ιLe i₀ (e i₀ (0, b')) := by
        intro b'
        induction b' using Finsupp.induction_linear with
        | zero =>
          rw [Finsupp.mapDomain_zero, map_zero]
          have h00 : ((0 : Defect k (Vlt i₀)), (0 : C i₀ →₀ ℤ)) = 0 := rfl
          rw [h00, map_zero, map_zero]
        | add b₁ b₂ h₁ h₂ =>
          rw [Finsupp.mapDomain_add, map_add, h₁, h₂, ← map_add (ιLe i₀), ← map_add (e i₀)]
          congr 2; exact Prod.ext (zero_add (0 : Defect k (Vlt i₀))) rfl
        | single c z =>
          rw [Finsupp.mapDomain_single]
          simp only [Ψ, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk, gen]
          rw [← map_zsmul (ιLe i₀), ← map_zsmul (e i₀)]
          congr 2
          exact Prod.ext (by change z • (0 : Defect k (Vlt i₀)) = 0; exact zsmul_zero (α := Defect k (Vlt i₀)) z)
            (by change z • Finsupp.single c (1 : ℤ) = Finsupp.single c z
                rw [Finsupp.smul_single, smul_eq_mul, mul_one])
      let f₂ : Idx →₀ ℤ := Finsupp.mapDomain (fun c : C i₀ => (⟨i₀, c⟩ : Idx)) b
      have hf₂ : Ψ f₂ = ιLe i₀ (e i₀ (0, b)) := hf₂_all b
      refine ⟨f₁ + f₂, ?_⟩
      rw [map_add, hf₁, hf₂, ← hιLt_eq i₀ x_lt, ← he_fst i₀ x_lt, ← map_add (ιLe i₀),
        ← map_add (e i₀)]
      congr 2; rw [hx]; congr 1; exact Prod.ext (add_zero x_lt) (zero_add b)
    -- Now every `y ∈ Defect k (ι →₀ ℚ)` lies in `range (ιLe i₀)` or is `0`.
    intro y
    induction y using Defect.induction_on with | h u =>
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra k (ι →₀ ℚ))
      (u : GroupField k (ι →₀ ℚ))
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_div] at hab; exact u.ne_zero hab.symm
    let coords : Finset ι := (a.coeff.support ∪ b.coeff.support).biUnion Finsupp.support
    by_cases hcoords : coords.Nonempty
    · let i₀ : ι := coords.max' hcoords
      have hmem : Defect.mk u ∈ Set.range (ιLe i₀) :=
        defect_mem_range_subtype (Vle i₀) u a b ha0 hb0 hab.symm
          (fun v hv j hj => Finset.le_max' coords j (Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_left _ hv, hj⟩))
          (fun v hv j hj => Finset.le_max' coords j (Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_right _ hv, hj⟩))
      obtain ⟨x₀, hx₀⟩ := hmem
      obtain ⟨f, hf⟩ := hle_sub i₀ x₀
      exact ⟨f, hf.trans hx₀⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hcoords
      have hall0 : ∀ v ∈ a.coeff.support ∪ b.coeff.support, v = 0 := by
        intro v hv
        ext j
        by_contra hnz
        have hj : j ∈ coords := Finset.mem_biUnion.mpr ⟨v, hv, Finsupp.mem_support_iff.mpr hnz⟩
        rw [hcoords] at hj; exact Finset.notMem_empty j hj
      have h0 : Defect.mk u = (0 : Defect k (ι →₀ ℚ)) :=
        defect_eq_zero_of_zero_supp u a b ha0 hb0 hab.symm
          (fun v hv => hall0 v (Finset.mem_union_left _ hv))
          (fun v hv => hall0 v (Finset.mem_union_right _ hv))
      exact ⟨0, by rw [map_zero]; exact h0.symm⟩
  exact ⟨Idx, ⟨(AddEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩).symm⟩⟩

/-- Theorem 4.4 (Defect freeness): for `CharZero k` and any torsion-free abelian `A`, `Defect k A` is free abelian. -/
theorem isFreeAbelian_defect (k A : Type) [Field k] [CharZero k]
    [AddCommGroup A] [IsAddTorsionFree A] : IsFreeAbelian (Defect k A) := by
  let B := Module.Basis.ofVectorSpace ℚ (DivHull A)
  let ι : Type := Module.Basis.ofVectorSpaceIndex ℚ (DivHull A)
  let emb : A →+ (ι →₀ ℚ) :=
    B.repr.toAddEquiv.toAddMonoidHom.comp (DivHull.toDivHull (A := A))
  have hemb : Function.Injective emb :=
    B.repr.toAddEquiv.injective.comp DivHull.toDivHull_injective
  exact isFreeAbelian_of_injective
    (mapDefect (k := k) emb hemb)
    (mapDefect_injective emb hemb)
    (isFreeAbelian_defect_finsupp_rat k ι)

end DefectFreeness

/-! ## Section 5: Two-Frame Reconstruction, Transcendence Degree, and Main Disproof -/

section Reconstruction

def fracRingEquivOfRingEquiv {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (e : R ≃+* S) : FractionRing R ≃+* FractionRing S :=
  let fwd : FractionRing R →+* FractionRing S :=
    IsFractionRing.lift (g := (algebraMap S (FractionRing S)).comp e.toRingHom)
      ((IsFractionRing.injective S (FractionRing S)).comp e.injective)
  let bwd : FractionRing S →+* FractionRing R :=
    IsFractionRing.lift (g := (algebraMap R (FractionRing R)).comp e.symm.toRingHom)
      ((IsFractionRing.injective R (FractionRing R)).comp e.symm.injective)
  have hlr : bwd.comp fwd = RingHom.id (FractionRing R) :=
    IsFractionRing.ringHom_ext (A := R) (fun x => by
      simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd, IsFractionRing.lift_algebraMap]
      congr 1; exact e.symm_apply_apply x)
  have hrl : fwd.comp bwd = RingHom.id (FractionRing S) :=
    IsFractionRing.ringHom_ext (A := S) (fun y => by
      simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd, IsFractionRing.lift_algebraMap]
      congr 1; exact e.apply_symm_apply y)
  { toFun := fwd
    invFun := bwd
    left_inv := fun x => RingHom.congr_fun hlr x
    right_inv := fun y => RingHom.congr_fun hrl y
    map_mul' := map_mul fwd
    map_add' := map_add fwd }

lemma fracRingEquivOfRingEquiv_algMap {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (e : R ≃+* S) (x : R) :
    fracRingEquivOfRingEquiv e (algebraMap R (FractionRing R) x) =
      algebraMap S (FractionRing S) (e x) := by
  change IsFractionRing.lift
    (g := (algebraMap S (FractionRing S)).comp e.toRingHom)
    ((IsFractionRing.injective S (FractionRing S)).comp e.injective)
    (algebraMap R (FractionRing R) x) = _
  exact IsFractionRing.lift_algebraMap _ x

lemma ringHom_baseMap_rat {A B : Type} [AddCommGroup A] [IsAddTorsionFree A]
    [AddCommGroup B] [IsAddTorsionFree B]
    (φ : GroupField ℚ A →+* GroupField ℚ B) (q : ℚ) :
    φ (baseMap ℚ A q) = baseMap ℚ B q := by
  have hA : baseMap ℚ A q = (q : GroupField ℚ A) := by
    rw [← map_ratCast (baseMap ℚ A) q, Rat.cast_id]
  have hB : baseMap ℚ B q = (q : GroupField ℚ B) := by
    rw [← map_ratCast (baseMap ℚ B) q, Rat.cast_id]
  rw [hA, hB, map_ratCast]

lemma ringEquiv_baseMap_rat {A B : Type} [AddCommGroup A] [IsAddTorsionFree A]
    [AddCommGroup B] [IsAddTorsionFree B]
    (φ : GroupField ℚ A ≃+* GroupField ℚ B) (q : ℚ) :
    φ (baseMap ℚ A q) = baseMap ℚ B q :=
  ringHom_baseMap_rat φ.toRingHom q

lemma monoVal_nsmul (k A : Type) [Field k] [AddCommGroup A] [IsAddTorsionFree A]
    (n : ℕ) (a : A) : monoVal k A (n • a) = (monoVal k A a) ^ n := by
  induction n with
  | zero => simp [monoVal_zero]
  | succ n ih => rw [succ_nsmul, monoVal_add, ih, pow_succ]

lemma monoVal_neg (k A : Type) [Field k] [AddCommGroup A] [IsAddTorsionFree A]
    (a : A) : monoVal k A (-a) = (monoVal k A a)⁻¹ := by
  apply mul_right_cancel₀ (monoVal_ne_zero k A a)
  rw [← monoVal_add, neg_add_cancel, monoVal_zero, inv_mul_cancel₀ (monoVal_ne_zero k A a)]

/-- Given a splitting `B ≃+ N × (J →₀ ℤ)` extending `N ↪ B`, the monomials of the free basis
form a transcendence basis of `GroupField ℚ B` over `GroupField ℚ N`. -/
lemma isTranscendenceBasis_of_splitting {B : Type} [AddCommGroup B] [IsAddTorsionFree B]
    (N : AddSubgroup B) {J : Type} (eB : B ≃+ N × (J →₀ ℤ))
    (heB : ∀ n : N, eB (n : B) = (n, 0)) :
    letI : Algebra (GroupField ℚ N) (GroupField ℚ B) :=
      (mapFrac (k := ℚ) N.subtype (subtype_inj N)).toAlgebra
    IsTranscendenceBasis (GroupField ℚ N)
      (fun j : J => monoVal ℚ B (eB.symm (0, Finsupp.single j 1))) := by
  let ιN : GroupField ℚ N →+* GroupField ℚ B := mapFrac (k := ℚ) N.subtype (subtype_inj N)
  let _ : Algebra (GroupField ℚ N) (GroupField ℚ B) := ιN.toAlgebra
  let y : J → GroupField ℚ B := fun j => monoVal ℚ B (eB.symm (0, Finsupp.single j 1))
  have hprod_mono : ∀ ν : J →₀ ℕ,
      ∏ j ∈ ν.support, (y j) ^ (ν j) =
        monoVal ℚ B (eB.symm (0, ν.mapRange (Nat.cast : ℕ → ℤ) rfl)) := by
    intro ν
    change ν.prod (fun j m => (y j) ^ m) = _
    induction ν using Finsupp.induction_linear with
    | zero =>
      rw [Finsupp.prod_zero_index, Finsupp.mapRange_zero]
      have h00 : ((0 : N), (0 : J →₀ ℤ)) = 0 := rfl
      rw [h00, map_zero, monoVal_zero]
    | add ν₁ ν₂ h₁ h₂ =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        h₁, h₂, ← monoVal_add, ← map_add eB.symm]
      congr 2
      refine Prod.ext (zero_add (0 : N)) ?_
      ext j; simp
    | single j m =>
      rw [Finsupp.prod_single_index (h := fun j' m' => (y j') ^ m') (pow_zero _)]
      dsimp only [y]
      rw [← monoVal_nsmul, ← map_nsmul eB.symm]
      congr 2
      refine Prod.ext (by change m • (0 : N) = 0; exact nsmul_zero m) ?_
      ext j'
      change (m • Finsupp.single j (1 : ℤ)) j' = ((Finsupp.single j m).mapRange (Nat.cast : ℕ → ℤ) rfl) j'
      rw [Finsupp.smul_single, nsmul_eq_mul, mul_one, Finsupp.mapRange_single]
  -- Part 1: Algebraic independence of `y` over `GroupField ℚ N`.
  have hind : AlgebraicIndependent (GroupField ℚ N) y := by
    rw [algebraicIndependent_iff]
    intro p hp
    let S : Finset (J →₀ ℕ) := p.support
    have hclear : ∀ ν : J →₀ ℕ,
        ∃ (num den : AddMonoidAlgebra ℚ N), den ≠ 0 ∧
          algebraMap (AddMonoidAlgebra ℚ N) (GroupField ℚ N) den * p.coeff ν =
            algebraMap (AddMonoidAlgebra ℚ N) (GroupField ℚ N) num := by
      intro ν
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra ℚ N) (p.coeff ν)
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      refine ⟨a, b, hb0, ?_⟩
      rw [← hab, mul_div_cancel₀ _ (fun h => hb0 (algMap_injective ℚ N (h.trans (map_zero _).symm)))]
    let den (ν : J →₀ ℕ) : AddMonoidAlgebra ℚ N := Classical.choose (Classical.choose_spec (hclear ν))
    have hden0 : ∀ ν, den ν ≠ 0 := fun ν => (Classical.choose_spec (Classical.choose_spec (hclear ν))).1
    let D : AddMonoidAlgebra ℚ N := ∏ ν ∈ S, den ν
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun ν _ => hden0 ν)
    have hDc : ∀ ν ∈ S, ∃ c : AddMonoidAlgebra ℚ N,
        algebraMap (AddMonoidAlgebra ℚ N) (GroupField ℚ N) D * p.coeff ν =
          algebraMap (AddMonoidAlgebra ℚ N) (GroupField ℚ N) c := by
      intro ν hν
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem den hν
      refine ⟨q * Classical.choose (hclear ν), ?_⟩
      dsimp only [D]
      rw [hq, map_mul, mul_comm (algebraMap _ _ (den ν)), mul_assoc,
        (Classical.choose_spec (Classical.choose_spec (hclear ν))).2, ← map_mul]
    let c (ν : J →₀ ℕ) : AddMonoidAlgebra ℚ N :=
      if h : ν ∈ S then Classical.choose (hDc ν h) else 0
    let g (ν : J →₀ ℕ) : B := eB.symm (0, ν.mapRange (Nat.cast : ℕ → ℤ) rfl)
    let a : AddMonoidAlgebra ℚ B :=
      ∑ ν ∈ S, mapAlg (k := ℚ) N.subtype (c ν) * AddMonoidAlgebra.single (g ν) (1 : ℚ)
    have ha_alg : algebraMap (AddMonoidAlgebra ℚ B) (GroupField ℚ B) a = 0 := by
      have h0 : ιN (algebraMap (AddMonoidAlgebra ℚ N) (GroupField ℚ N) D) * MvPolynomial.aeval y p = 0 := by
        rw [hp, mul_zero]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum] at h0
      rw [← h0, map_sum]
      refine Finset.sum_congr rfl (fun ν hν => ?_)
      rw [map_mul, ← mapFrac_algMap (k := ℚ) N.subtype (subtype_inj N), hprod_mono ν]
      change ιN (algebraMap (AddMonoidAlgebra ℚ N) (GroupField ℚ N) (c ν)) * monoVal ℚ B (g ν) =
        ιN (algebraMap (AddMonoidAlgebra ℚ N) (GroupField ℚ N) D) *
          (ιN (p.coeff ν) * monoVal ℚ B (g ν))
      rw [← mul_assoc, ← map_mul ιN]
      congr 2
      dsimp only [c]
      rw [dif_pos hν]
      exact (Classical.choose_spec (hDc ν hν)).symm
    have ha0 : a = 0 := algMap_injective ℚ B (ha_alg.trans (map_zero _).symm)
    -- Extract every coefficient `(c ν₀).coeff n₀ = 0` for `ν₀ ∈ S`, `n₀ : N`.
    by_contra hp_ne
    have hS_ne : S.Nonempty := MvPolynomial.support_nonempty.mpr hp_ne
    obtain ⟨ν₀, hν₀⟩ := hS_ne
    have hc₀ : c ν₀ = 0 := by
      apply AddMonoidAlgebra.coeffEquiv.injective
      ext n₀
      let b₀ : B := eB.symm (n₀, ν₀.mapRange (Nat.cast : ℕ → ℤ) rfl)
      have hab₀ : a.coeff b₀ = 0 := by rw [ha0]; rfl
      have hsum_coeff := congrArg (fun f : B →₀ ℚ => f b₀)
        (map_sum (AddMonoidAlgebra.coeffAddEquiv (R := ℚ) (M := B))
          (fun ν => mapAlg (k := ℚ) N.subtype (c ν) * AddMonoidAlgebra.single (g ν) (1 : ℚ)) S)
      change (AddMonoidAlgebra.coeffAddEquiv (R := ℚ) (M := B) a) b₀ = 0 at hab₀
      rw [hsum_coeff, Finsupp.finsetSum_apply] at hab₀
      rw [Finset.sum_eq_single ν₀] at hab₀
      · change (mapAlg (k := ℚ) N.subtype (c ν₀) * AddMonoidAlgebra.single (g ν₀) (1 : ℚ)).coeff b₀ = 0 at hab₀
        have hsplit : b₀ = g ν₀ + (b₀ - g ν₀) := by abel
        rw [hsplit, mul_comm, coeff_single_mul, one_mul] at hab₀
        have hsub : b₀ - g ν₀ = (n₀ : B) := by
          apply eB.injective
          rw [map_sub, eB.apply_symm_apply, eB.apply_symm_apply, heB n₀]
          exact Prod.ext (sub_zero n₀) (sub_self _)
        rw [hsub, mapAlg_coeff] at hab₀
        change (Finsupp.mapDomain N.subtype (c ν₀).coeff) (N.subtype n₀) = 0 at hab₀
        rw [Finsupp.mapDomain_apply (subtype_inj N)] at hab₀
        exact hab₀
      · intro ν _ hne
        change (mapAlg (k := ℚ) N.subtype (c ν) * AddMonoidAlgebra.single (g ν) (1 : ℚ)).coeff b₀ = 0
        have hsplit : b₀ = g ν + (b₀ - g ν) := by abel
        rw [hsplit, mul_comm, coeff_single_mul, one_mul]
        by_contra hnz
        have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hnz)
        obtain ⟨n, _, hn⟩ := Finset.mem_image.mp hmem
        have heq := congrArg eB hn
        change eB (n : B) = eB (b₀ - g ν) at heq
        rw [heB n, map_sub, eB.apply_symm_apply, eB.apply_symm_apply] at heq
        have hsnd : (0 : J →₀ ℤ) = ν₀.mapRange (Nat.cast : ℕ → ℤ) rfl - ν.mapRange (Nat.cast : ℕ → ℤ) rfl :=
          congrArg Prod.snd heq
        have hνeq : ν = ν₀ := by
          ext j
          have hj := congrArg (fun f : J →₀ ℤ => f j) hsnd
          simp only [Finsupp.zero_apply, Finsupp.sub_apply, Finsupp.mapRange_apply] at hj
          exact Nat.cast_injective (sub_eq_zero.mp hj.symm).symm
        exact hne hνeq
      · intro h; exact (h hν₀).elim
    have hDp : algebraMap (AddMonoidAlgebra ℚ N) (GroupField ℚ N) D * p.coeff ν₀ = 0 := by
      have hspec := Classical.choose_spec (hDc ν₀ hν₀)
      have hc₀' : Classical.choose (hDc ν₀ hν₀) = 0 := by simpa [c, dif_pos hν₀] using hc₀
      rw [hspec, hc₀', map_zero]
    have hD_alg : algebraMap (AddMonoidAlgebra ℚ N) (GroupField ℚ N) D ≠ 0 :=
      fun h => hD0 (algMap_injective ℚ N (h.trans (map_zero _).symm))
    have hp0 : p.coeff ν₀ = 0 := (mul_eq_zero.mp hDp).resolve_left hD_alg
    exact (MvPolynomial.mem_support_iff.mp hν₀) hp0
  -- Part 2: `GroupField ℚ B` is algebraic over `Algebra.adjoin (GroupField ℚ N) (Set.range y)`.
  let R := Algebra.adjoin (GroupField ℚ N) (Set.range y)
  have hmono_mem_R : ∀ w : J →₀ ℕ,
      monoVal ℚ B (eB.symm (0, w.mapRange (Nat.cast : ℕ → ℤ) rfl)) ∈ R := by
    intro w
    rw [← hprod_mono w]
    exact R.prod_mem (fun j _ => R.pow_mem (Algebra.subset_adjoin ⟨j, rfl⟩) (w j))
  have hclear_mem_R : ∀ x : AddMonoidAlgebra ℚ B,
      ∃ w : J →₀ ℕ,
        monoVal ℚ B (eB.symm (0, w.mapRange (Nat.cast : ℕ → ℤ) rfl)) *
          algebraMap (AddMonoidAlgebra ℚ B) (GroupField ℚ B) x ∈ R := by
    intro x
    let T : Finset B := x.coeff.support
    let U : Finset J := T.biUnion (fun t => (eB t).2.support)
    let M : ℕ := T.sup (fun t => U.sup (fun j => ((eB t).2 j).natAbs))
    let w : J →₀ ℕ := ∑ j ∈ U, Finsupp.single j M
    refine ⟨w, ?_⟩
    have hx_decomp : x = ∑ t ∈ T, AddMonoidAlgebra.single t (x.coeff t) := by
      apply AddMonoidAlgebra.coeffEquiv.injective
      have h1 := map_sum (AddMonoidAlgebra.coeffAddEquiv (R := ℚ) (M := B))
        (fun t => AddMonoidAlgebra.single t (x.coeff t)) T
      change x.coeff = (∑ t ∈ T, AddMonoidAlgebra.single t (x.coeff t)).coeff
      rw [show (∑ t ∈ T, AddMonoidAlgebra.single t (x.coeff t)).coeff =
          ∑ t ∈ T, Finsupp.single t (x.coeff t) from h1]
      exact (Finsupp.sum_single x.coeff).symm
    rw [hx_decomp, map_sum, Finset.mul_sum]
    refine R.sum_mem (fun t ht => ?_)
    have hw_apply : ∀ j : J, w j = if j ∈ U then M else 0 := by
      intro j
      change (∑ j' ∈ U, Finsupp.single j' M) j = _
      rw [Finsupp.finsetSum_apply]
      by_cases hj : j ∈ U
      · rw [if_pos hj, Finset.sum_eq_single j]
        · exact Finsupp.single_eq_same
        · intro j' _ hne; exact Finsupp.single_eq_of_ne (Ne.symm hne)
        · intro h; exact (h hj).elim
      · rw [if_neg hj, Finset.sum_eq_zero]
        intro j' hj'
        exact Finsupp.single_eq_of_ne (fun h => hj (h ▸ hj'))
    have hnonneg : ∀ j : J, 0 ≤ (eB t).2 j + (w j : ℤ) := by
      intro j
      rw [hw_apply j]
      by_cases hj : j ∈ U
      · rw [if_pos hj]
        have hle1 : ((eB t).2 j).natAbs ≤ U.sup (fun j' => ((eB t).2 j').natAbs) :=
          Finset.le_sup (f := fun j' => ((eB t).2 j').natAbs) hj
        have hle2 : U.sup (fun j' => ((eB t).2 j').natAbs) ≤ M :=
          Finset.le_sup (f := fun t' => U.sup (fun j' => ((eB t').2 j').natAbs)) ht
        have hle : ((eB t).2 j).natAbs ≤ M := le_trans hle1 hle2
        have habs : -((M : ℤ)) ≤ (eB t).2 j := by
          have := neg_abs_le ((eB t).2 j)
          have hcast : |((eB t).2 j)| = (((eB t).2 j).natAbs : ℤ) := Int.abs_eq_natAbs _
          omega
        omega
      · rw [if_neg hj]
        have h0 : (eB t).2 j = 0 := by
          by_contra hnz
          exact hj (Finset.mem_biUnion.mpr ⟨t, ht, Finsupp.mem_support_iff.mpr hnz⟩)
        simp [h0]
    let u_t : J →₀ ℕ := ((eB t).2 + w.mapRange (Nat.cast : ℕ → ℤ) rfl).mapRange Int.toNat rfl
    have hu_t : u_t.mapRange (Nat.cast : ℕ → ℤ) rfl = (eB t).2 + w.mapRange (Nat.cast : ℕ → ℤ) rfl := by
      ext j
      simp only [u_t, Finsupp.mapRange_apply, Finsupp.add_apply]
      exact Int.toNat_of_nonneg (hnonneg j)
    have ht_eq : t + eB.symm (0, w.mapRange (Nat.cast : ℕ → ℤ) rfl) =
        ((eB t).1 : B) + eB.symm (0, u_t.mapRange (Nat.cast : ℕ → ℤ) rfl) := by
      apply eB.injective
      rw [map_add, map_add, eB.apply_symm_apply, eB.apply_symm_apply, heB (eB t).1, hu_t]
      exact Prod.ext (by simp) (by simp)
    rw [← base_mul_mono_eq, mul_left_comm, ← monoVal_add, add_comm, ht_eq, monoVal_add, ← mul_assoc]
    have hcoeff_mem : baseMap ℚ B (x.coeff t) * monoVal ℚ B ((eB t).1 : B) ∈ R := by
      have heq : baseMap ℚ B (x.coeff t) * monoVal ℚ B ((eB t).1 : B) =
          ιN (baseMap ℚ N (x.coeff t) * monoVal ℚ N (eB t).1) := by
        rw [map_mul, mapFrac_base, mapFrac_monoVal]; rfl
      rw [heq]
      exact R.algebraMap_mem _
    exact R.mul_mem hcoeff_mem (hmono_mem_R u_t)
  have halg : Algebra.IsAlgebraic R (GroupField ℚ B) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra ℚ B) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨wa, hwa⟩ := hclear_mem_R a
    obtain ⟨wb, hwb⟩ := hclear_mem_R b
    let ma := monoVal ℚ B (eB.symm (0, wa.mapRange (Nat.cast : ℕ → ℤ) rfl))
    let mb := monoVal ℚ B (eB.symm (0, wb.mapRange (Nat.cast : ℕ → ℤ) rfl))
    let num' : GroupField ℚ B := mb * (ma * algebraMap (AddMonoidAlgebra ℚ B) (GroupField ℚ B) a)
    let den' : GroupField ℚ B := ma * (mb * algebraMap (AddMonoidAlgebra ℚ B) (GroupField ℚ B) b)
    have hnum'_mem : num' ∈ R := R.mul_mem (hmono_mem_R wb) hwa
    have hden'_mem : den' ∈ R := R.mul_mem (hmono_mem_R wa) hwb
    have hden'_ne : den' ≠ 0 := mul_ne_zero (monoVal_ne_zero _ _ _)
      (mul_ne_zero (monoVal_ne_zero _ _ _) (fun h => hb0 (algMap_injective ℚ B (h.trans (map_zero _).symm))))
    let P : Polynomial R := Polynomial.C ⟨den', hden'_mem⟩ * Polynomial.X - Polynomial.C ⟨num', hnum'_mem⟩
    refine ⟨P, ?_, ?_⟩
    · intro hP0
      have h1 := congrArg (fun q : Polynomial R => q.coeff 1) hP0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at h1
      exact hden'_ne (congrArg Subtype.val h1)
    · simp only [P, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change den' * (algebraMap (AddMonoidAlgebra ℚ B) (GroupField ℚ B) a /
        algebraMap (AddMonoidAlgebra ℚ B) (GroupField ℚ B) b) - num' = 0
      have hba : algebraMap (AddMonoidAlgebra ℚ B) (GroupField ℚ B) b ≠ 0 :=
        fun h => hb0 (algMap_injective ℚ B (h.trans (map_zero _).symm))
      dsimp only [den', num']
      field_simp [hba]
      ring
  exact isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, halg⟩

/-- Transport a transcendence basis along a semilinear field isomorphism `(φ, φMN)`. -/
lemma isTranscendenceBasis_transport {A B : Type} [AddCommGroup A] [IsAddTorsionFree A]
    [AddCommGroup B] [IsAddTorsionFree B]
    (M : AddSubgroup A) (N : AddSubgroup B)
    (φ : GroupField ℚ A ≃+* GroupField ℚ B)
    (φMN : GroupField ℚ M ≃+* GroupField ℚ N)
    (hcomm : ∀ x : GroupField ℚ M,
      φ (mapFrac (k := ℚ) M.subtype (subtype_inj M) x) =
        mapFrac (k := ℚ) N.subtype (subtype_inj N) (φMN x))
    {I : Type} {x : I → GroupField ℚ A}
    (hx :
      letI : Algebra (GroupField ℚ M) (GroupField ℚ A) :=
        (mapFrac (k := ℚ) M.subtype (subtype_inj M)).toAlgebra
      IsTranscendenceBasis (GroupField ℚ M) x) :
    letI : Algebra (GroupField ℚ N) (GroupField ℚ B) :=
      (mapFrac (k := ℚ) N.subtype (subtype_inj N)).toAlgebra
    IsTranscendenceBasis (GroupField ℚ N) (φ ∘ x) := by
  let ιM : GroupField ℚ M →+* GroupField ℚ A := mapFrac (k := ℚ) M.subtype (subtype_inj M)
  let ιN : GroupField ℚ N →+* GroupField ℚ B := mapFrac (k := ℚ) N.subtype (subtype_inj N)
  let _ : Algebra (GroupField ℚ M) (GroupField ℚ A) := ιM.toAlgebra
  let _ : Algebra (GroupField ℚ N) (GroupField ℚ B) := ιN.toAlgebra
  have hcomm_symm : ∀ y : GroupField ℚ N, φ.symm (ιN y) = ιM (φMN.symm y) := by
    intro y
    apply φ.injective
    rw [φ.apply_symm_apply, hcomm, φMN.apply_symm_apply]
  have haeval_map : ∀ p : MvPolynomial I (GroupField ℚ M),
      φ (MvPolynomial.aeval x p) = MvPolynomial.aeval (φ ∘ x) (MvPolynomial.map φMN.toRingHom p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.aeval_C, MvPolynomial.map_C]
      exact hcomm c
    | add p₁ p₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
    | mul_X p i ih =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, ih, Function.comp_apply]
  have hind : AlgebraicIndependent (GroupField ℚ N) (φ ∘ x) := by
    rw [algebraicIndependent_iff]
    intro q hq
    let p : MvPolynomial I (GroupField ℚ M) := MvPolynomial.map φMN.symm.toRingHom q
    have hpq : MvPolynomial.map φMN.toRingHom p = q := by
      change MvPolynomial.map φMN.toRingHom (MvPolynomial.map φMN.symm.toRingHom q) = q
      rw [MvPolynomial.map_map]
      have hid : φMN.toRingHom.comp φMN.symm.toRingHom = RingHom.id _ := by
        ext y; exact φMN.apply_symm_apply y
      rw [hid, MvPolynomial.map_id]
    have h0 : MvPolynomial.aeval x p = 0 := by
      apply φ.injective
      rw [haeval_map p, hpq, hq, map_zero]
    have hp0 : p = 0 := hx.1.eq_zero_of_aeval_eq_zero p h0
    rw [← hpq, hp0, map_zero]
  let SA := Algebra.adjoin (GroupField ℚ M) (Set.range x)
  let SB := Algebra.adjoin (GroupField ℚ N) (Set.range (φ ∘ x))
  have hφ_mem : ∀ a ∈ SA, φ a ∈ SB := by
    intro a ha
    refine Algebra.adjoin_induction (p := fun a _ => φ a ∈ SB)
      (fun a' ha' => ?_) (fun c => ?_) (fun _ _ _ _ h₁ h₂ => ?_) (fun _ _ _ _ h₁ h₂ => ?_) ha
    · rcases ha' with ⟨i, rfl⟩
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    · change φ (ιM c) ∈ SB
      rw [hcomm c]
      exact SB.algebraMap_mem (φMN c)
    · rw [map_add]; exact SB.add_mem h₁ h₂
    · rw [map_mul]; exact SB.mul_mem h₁ h₂
  let φSub : SA →+* SB :=
    { toFun := fun a => ⟨φ a.1, hφ_mem a.1 a.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a.1 b.1)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ a.1 b.1) }
  have hφSub_inj : Function.Injective φSub :=
    fun a b h => Subtype.ext (φ.injective (congrArg Subtype.val h))
  have halg : Algebra.IsAlgebraic SB (GroupField ℚ B) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨P, hP0, hPval⟩ := hx.isAlgebraic.isAlgebraic (φ.symm z)
    let Q : Polynomial SB := P.map φSub
    refine ⟨Q, ?_, ?_⟩
    · intro hQ0
      apply hP0
      ext n
      have hn := congrArg (fun f : Polynomial SB => f.coeff n) hQ0
      simp only [Q, Polynomial.coeff_map, Polynomial.coeff_zero] at hn
      exact congrArg Subtype.val (hφSub_inj (hn.trans (map_zero φSub).symm))
    · have heval : ∀ R' : Polynomial SA,
          Polynomial.aeval z (R'.map φSub) = φ (Polynomial.aeval (φ.symm z) R') := by
        intro R'
        induction R' using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ =>
          rw [Polynomial.map_add, Polynomial.aeval_def, Polynomial.aeval_def,
            Polynomial.eval₂_add, Polynomial.eval₂_add, map_add φ]
          rw [← Polynomial.aeval_def, ← Polynomial.aeval_def, ← Polynomial.aeval_def,
            ← Polynomial.aeval_def, h₁, h₂]
        | monomial n c =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
            map_mul φ, map_pow φ, φ.apply_symm_apply]
          rfl
      rw [heval P, hPval, map_zero]
  exact isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, halg⟩

/-- Main reconstruction theorem (additive form): if `GroupField ℚ A ≃+* GroupField ℚ B`,
then `A ≃+ B`. -/
theorem addEquiv_of_groupField_equiv {A B : Type} [AddCommGroup A] [IsAddTorsionFree A]
    [AddCommGroup B] [IsAddTorsionFree B]
    (φ : GroupField ℚ A ≃+* GroupField ℚ B) : Nonempty (A ≃+ B) := by
  let M : AddSubgroup A :=
    { carrier := {a | ∃ (c : ℚˣ) (b : B), φ (monoVal ℚ A a) = baseMap ℚ B (c : ℚ) * monoVal ℚ B b}
      zero_mem' := ⟨1, 0, by rw [monoVal_zero, monoVal_zero, map_one, Units.val_one, map_one, mul_one]⟩
      add_mem' := by
        rintro a₁ a₂ ⟨c₁, b₁, h₁⟩ ⟨c₂, b₂, h₂⟩
        refine ⟨c₁ * c₂, b₁ + b₂, ?_⟩
        rw [monoVal_add, map_mul, h₁, h₂, Units.val_mul, map_mul, monoVal_add]
        ring
      neg_mem' := by
        rintro a ⟨c, b, h⟩
        refine ⟨c⁻¹, -b, ?_⟩
        rw [monoVal_neg, map_inv₀, h, mul_inv, Units.val_inv_eq_inv_val, map_inv₀, monoVal_neg] }
  let N : AddSubgroup B :=
    { carrier := {b | ∃ (c : ℚˣ) (a : A), φ.symm (monoVal ℚ B b) = baseMap ℚ A (c : ℚ) * monoVal ℚ A a}
      zero_mem' := ⟨1, 0, by rw [monoVal_zero, monoVal_zero, map_one, Units.val_one, map_one, mul_one]⟩
      add_mem' := by
        rintro b₁ b₂ ⟨c₁, a₁, h₁⟩ ⟨c₂, a₂, h₂⟩
        refine ⟨c₁ * c₂, a₁ + a₂, ?_⟩
        rw [monoVal_add, map_mul, h₁, h₂, Units.val_mul, map_mul, monoVal_add]
        ring
      neg_mem' := by
        rintro b ⟨c, a, h⟩
        refine ⟨c⁻¹, -a, ?_⟩
        rw [monoVal_neg, map_inv₀, h, mul_inv, Units.val_inv_eq_inv_val, map_inv₀, monoVal_neg] }
  -- Extract canonical `cA : M → ℚˣ`, `θFun : M → N` and their inverses.
  let cA (m : M) : ℚˣ := Classical.choose m.2
  let bA (m : M) : B := Classical.choose (Classical.choose_spec m.2)
  have hMA : ∀ m : M, φ (monoVal ℚ A m.1) = baseMap ℚ B (cA m : ℚ) * monoVal ℚ B (bA m) :=
    fun m => Classical.choose_spec (Classical.choose_spec m.2)
  have hbA_mem : ∀ m : M, bA m ∈ N := by
    intro m
    refine ⟨(cA m)⁻¹, m.1, ?_⟩
    have h1 := congrArg φ.symm (hMA m)
    rw [φ.symm_apply_apply, map_mul, ringEquiv_baseMap_rat φ.symm] at h1
    have h2 : baseMap ℚ A ((cA m : ℚ)⁻¹) * (baseMap ℚ A (cA m : ℚ) * φ.symm (monoVal ℚ B (bA m))) =
        baseMap ℚ A ((cA m : ℚ)⁻¹) * monoVal ℚ A m.1 := by rw [← h1]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (cA m).ne_zero, map_one, one_mul] at h2
    simpa [Units.val_inv_eq_inv_val] using h2
  let cB (n : N) : ℚˣ := Classical.choose n.2
  let aB (n : N) : A := Classical.choose (Classical.choose_spec n.2)
  have hNB : ∀ n : N, φ.symm (monoVal ℚ B n.1) = baseMap ℚ A (cB n : ℚ) * monoVal ℚ A (aB n) :=
    fun n => Classical.choose_spec (Classical.choose_spec n.2)
  have haB_mem : ∀ n : N, aB n ∈ M := by
    intro n
    refine ⟨(cB n)⁻¹, n.1, ?_⟩
    have h1 := congrArg φ (hNB n)
    rw [φ.apply_symm_apply, map_mul, ringEquiv_baseMap_rat φ] at h1
    have h2 : baseMap ℚ B ((cB n : ℚ)⁻¹) * (baseMap ℚ B (cB n : ℚ) * φ (monoVal ℚ A (aB n))) =
        baseMap ℚ B ((cB n : ℚ)⁻¹) * monoVal ℚ B n.1 := by rw [← h1]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (cB n).ne_zero, map_one, one_mul] at h2
    simpa [Units.val_inv_eq_inv_val] using h2
  have hcA_zero : cA 0 = 1 := by
    have h := hMA 0
    have h0 : φ (monoVal ℚ A (0 : A)) = baseMap ℚ B ((1 : ℚˣ) : ℚ) * monoVal ℚ B 0 := by
      rw [monoVal_zero, monoVal_zero, map_one, Units.val_one, map_one, mul_one]
    exact (base_mul_mono_injective ℚ B (h.symm.trans h0)).1
  have hadd_A : ∀ m₁ m₂ : M, cA (m₁ + m₂) = cA m₁ * cA m₂ ∧ bA (m₁ + m₂) = bA m₁ + bA m₂ := by
    intro m₁ m₂
    have h1 := hMA (m₁ + m₂)
    have h2 : φ (monoVal ℚ A (m₁ + m₂).1) =
        baseMap ℚ B ((cA m₁ * cA m₂ : ℚˣ) : ℚ) * monoVal ℚ B (bA m₁ + bA m₂) := by
      change φ (monoVal ℚ A (m₁.1 + m₂.1)) = _
      rw [monoVal_add, map_mul, hMA m₁, hMA m₂, Units.val_mul, map_mul, monoVal_add]
      ring
    exact base_mul_mono_injective ℚ B (h1.symm.trans h2)
  let θ : M ≃+ N :=
    { toFun := fun m => ⟨bA m, hbA_mem m⟩
      invFun := fun n => ⟨aB n, haB_mem n⟩
      left_inv := fun m => by
        apply Subtype.ext
        have h1 := congrArg φ (hNB ⟨bA m, hbA_mem m⟩)
        rw [φ.apply_symm_apply, map_mul, ringEquiv_baseMap_rat φ] at h1
        have h2 := hMA m
        rw [h1] at h2
        have h3 : φ (monoVal ℚ A m.1) =
            baseMap ℚ B ((cA m * cB ⟨bA m, hbA_mem m⟩ : ℚˣ) : ℚ) *
              φ (monoVal ℚ A (aB ⟨bA m, hbA_mem m⟩)) := by
          rw [h2, Units.val_mul, map_mul]; ring
        have h4 := congrArg φ.symm h3
        rw [φ.symm_apply_apply, map_mul, φ.symm_apply_apply,
          ringEquiv_baseMap_rat φ.symm] at h4
        have h5 : baseMap ℚ A ((1 : ℚˣ) : ℚ) * monoVal ℚ A m.1 =
            baseMap ℚ A ((cA m * cB ⟨bA m, hbA_mem m⟩ : ℚˣ) : ℚ) *
              monoVal ℚ A (aB ⟨bA m, hbA_mem m⟩) := by
          simpa using h4
        exact (base_mul_mono_injective ℚ A h5).2.symm
      right_inv := fun n => by
        apply Subtype.ext
        have h1 := congrArg φ.symm (hMA ⟨aB n, haB_mem n⟩)
        rw [φ.symm_apply_apply, map_mul, ringEquiv_baseMap_rat φ.symm] at h1
        have h2 := hNB n
        rw [h1] at h2
        have h3 : φ.symm (monoVal ℚ B n.1) =
            baseMap ℚ A ((cB n * cA ⟨aB n, haB_mem n⟩ : ℚˣ) : ℚ) *
              φ.symm (monoVal ℚ B (bA ⟨aB n, haB_mem n⟩)) := by
          rw [h2, Units.val_mul, map_mul]; ring
        have h4 := congrArg φ h3
        rw [φ.apply_symm_apply, map_mul, φ.apply_symm_apply,
          ringEquiv_baseMap_rat φ] at h4
        have h5 : baseMap ℚ B ((1 : ℚˣ) : ℚ) * monoVal ℚ B n.1 =
            baseMap ℚ B ((cB n * cA ⟨aB n, haB_mem n⟩ : ℚˣ) : ℚ) *
              monoVal ℚ B (bA ⟨aB n, haB_mem n⟩) := by
          simpa using h4
        exact (base_mul_mono_injective ℚ B h5).2.symm
      map_add' := fun m₁ m₂ => Subtype.ext (hadd_A m₁ m₂).2 }
  -- Construct twisted group-ring isomorphism `φMN_alg : ℚ[M] ≃+* ℚ[N]` and lift to `φMN`.
  let fwdAlg : AddMonoidAlgebra ℚ M →+* AddMonoidAlgebra ℚ N :=
    { toFun := fun x => x.coeff.sum (fun m q => AddMonoidAlgebra.single (θ m) (q * (cA m : ℚ)))
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun x y => by
        change (x.coeff + y.coeff).sum _ = x.coeff.sum _ + y.coeff.sum _
        refine Finsupp.sum_add_index' (fun m => by simp) (fun m q₁ q₂ => ?_)
        rw [add_mul, AddMonoidAlgebra.single_add]
      map_one' := by
        change (Finsupp.single (0 : M) (1 : ℚ)).sum _ = 1
        rw [Finsupp.sum_single_index (by simp), map_zero θ, hcA_zero, Units.val_one, mul_one]
        exact (AddMonoidAlgebra.one_def).symm
      map_mul' := fun x y => by
        let f : AddMonoidAlgebra ℚ M →+ AddMonoidAlgebra ℚ N :=
          { toFun := fun u => u.coeff.sum (fun m q => AddMonoidAlgebra.single (θ m) (q * (cA m : ℚ)))
            map_zero' := Finsupp.sum_zero_index
            map_add' := fun u v => Finsupp.sum_add_index' (fun m => by simp)
              (fun m q₁ q₂ => by rw [add_mul, AddMonoidAlgebra.single_add]) }
        have hfs : ∀ (m : M) (q : ℚ), f (AddMonoidAlgebra.single m q) =
            AddMonoidAlgebra.single (θ m) (q * (cA m : ℚ)) := by
          intro m q
          change (Finsupp.single m q).sum (fun m' q' => AddMonoidAlgebra.single (θ m') (q' * (cA m' : ℚ))) = _
          exact Finsupp.sum_single_index (by simp)
        have hdecomp : ∀ u : AddMonoidAlgebra ℚ M,
            u = ∑ m ∈ u.coeff.support, AddMonoidAlgebra.single m (u.coeff m) := by
          intro u
          apply AddMonoidAlgebra.coeffEquiv.injective
          have h1 := map_sum (AddMonoidAlgebra.coeffAddEquiv (R := ℚ) (M := M))
            (fun m => AddMonoidAlgebra.single m (u.coeff m)) u.coeff.support
          change u.coeff = (∑ m ∈ u.coeff.support, AddMonoidAlgebra.single m (u.coeff m)).coeff
          rw [show (∑ m ∈ u.coeff.support, AddMonoidAlgebra.single m (u.coeff m)).coeff =
              ∑ m ∈ u.coeff.support, Finsupp.single m (u.coeff m) from h1]
          exact (Finsupp.sum_single u.coeff).symm
        change f (x * y) = f x * f y
        conv_lhs => rw [hdecomp x, hdecomp y, Finset.sum_mul_sum]
        conv_rhs => rw [hdecomp x, hdecomp y]
        rw [map_sum, map_sum, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun m₁ _ => ?_)
        rw [map_sum]
        refine Finset.sum_congr rfl (fun m₂ _ => ?_)
        rw [AddMonoidAlgebra.single_mul_single, hfs, hfs, hfs, AddMonoidAlgebra.single_mul_single,
          map_add θ, (hadd_A m₁ m₂).1, Units.val_mul]
        congr 1; ring }
  have hfwd_single : ∀ (m : M) (q : ℚ),
      fwdAlg (AddMonoidAlgebra.single m q) = AddMonoidAlgebra.single (θ m) (q * (cA m : ℚ)) := by
    intro m q
    change (Finsupp.single m q).sum (fun m' q' => AddMonoidAlgebra.single (θ m') (q' * (cA m' : ℚ))) = _
    exact Finsupp.sum_single_index (by simp)
  have hfwd_bij : Function.Bijective fwdAlg := by
    let bwdFun : AddMonoidAlgebra ℚ N → AddMonoidAlgebra ℚ M :=
      fun y => y.coeff.sum (fun n q => AddMonoidAlgebra.single (θ.symm n) (q * ((cA (θ.symm n) : ℚ)⁻¹)))
    have hbwd_add : ∀ y₁ y₂, bwdFun (y₁ + y₂) = bwdFun y₁ + bwdFun y₂ := fun y₁ y₂ =>
      Finsupp.sum_add_index' (fun n => by simp) (fun n q₁ q₂ => by rw [add_mul, AddMonoidAlgebra.single_add])
    have hbwd_zero : bwdFun 0 = 0 := Finsupp.sum_zero_index
    let bwdHom : AddMonoidAlgebra ℚ N →+ AddMonoidAlgebra ℚ M :=
      { toFun := bwdFun, map_zero' := hbwd_zero, map_add' := hbwd_add }
    have hbwd_single : ∀ (n : N) (q : ℚ),
        bwdHom (AddMonoidAlgebra.single n q) =
          AddMonoidAlgebra.single (θ.symm n) (q * (cA (θ.symm n) : ℚ)⁻¹) := by
      intro n q
      change (Finsupp.single n q).sum (fun n' q' =>
        AddMonoidAlgebra.single (θ.symm n') (q' * (cA (θ.symm n') : ℚ)⁻¹)) = _
      exact Finsupp.sum_single_index (by simp)
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ h
      have hleft : ∀ x : AddMonoidAlgebra ℚ M, bwdHom (fwdAlg x) = x := by
        intro x
        have hdecomp : x = ∑ m ∈ x.coeff.support, AddMonoidAlgebra.single m (x.coeff m) := by
          apply AddMonoidAlgebra.coeffEquiv.injective
          have h1 := map_sum (AddMonoidAlgebra.coeffAddEquiv (R := ℚ) (M := M))
            (fun m => AddMonoidAlgebra.single m (x.coeff m)) x.coeff.support
          change x.coeff = (∑ m ∈ x.coeff.support, AddMonoidAlgebra.single m (x.coeff m)).coeff
          rw [show (∑ m ∈ x.coeff.support, AddMonoidAlgebra.single m (x.coeff m)).coeff =
              ∑ m ∈ x.coeff.support, Finsupp.single m (x.coeff m) from h1]
          exact (Finsupp.sum_single x.coeff).symm
        conv_lhs => rw [hdecomp]
        conv_rhs => rw [hdecomp]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [hfwd_single, hbwd_single, θ.symm_apply_apply, mul_assoc,
          mul_inv_cancel₀ (cA m).ne_zero, mul_one]
      rw [← hleft x₁, ← hleft x₂, h]
    · intro y
      refine ⟨bwdHom y, ?_⟩
      have hdecomp : y = ∑ n ∈ y.coeff.support, AddMonoidAlgebra.single n (y.coeff n) := by
        apply AddMonoidAlgebra.coeffEquiv.injective
        have h1 := map_sum (AddMonoidAlgebra.coeffAddEquiv (R := ℚ) (M := N))
          (fun n => AddMonoidAlgebra.single n (y.coeff n)) y.coeff.support
        change y.coeff = (∑ n ∈ y.coeff.support, AddMonoidAlgebra.single n (y.coeff n)).coeff
        rw [show (∑ n ∈ y.coeff.support, AddMonoidAlgebra.single n (y.coeff n)).coeff =
            ∑ n ∈ y.coeff.support, Finsupp.single n (y.coeff n) from h1]
        exact (Finsupp.sum_single y.coeff).symm
      conv_lhs => rw [hdecomp]
      conv_rhs => rw [hdecomp]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [hbwd_single, hfwd_single, θ.apply_symm_apply, mul_assoc,
        inv_mul_cancel₀ (cA (θ.symm n)).ne_zero, mul_one]
  let φMN_alg : AddMonoidAlgebra ℚ M ≃+* AddMonoidAlgebra ℚ N :=
    RingEquiv.ofBijective fwdAlg hfwd_bij
  let φMN : GroupField ℚ M ≃+* GroupField ℚ N := fracRingEquivOfRingEquiv φMN_alg
  have hcomm : ∀ x : GroupField ℚ M,
      φ (mapFrac (k := ℚ) M.subtype (subtype_inj M) x) =
        mapFrac (k := ℚ) N.subtype (subtype_inj N) (φMN x) := by
    have heq : φ.toRingHom.comp (mapFrac (k := ℚ) M.subtype (subtype_inj M)) =
        (mapFrac (k := ℚ) N.subtype (subtype_inj N)).comp φMN.toRingHom := by
      apply IsFractionRing.ringHom_ext (A := AddMonoidAlgebra ℚ M)
      intro x
      have hdecomp : x = ∑ m ∈ x.coeff.support, AddMonoidAlgebra.single m (x.coeff m) := by
        apply AddMonoidAlgebra.coeffEquiv.injective
        have h1 := map_sum (AddMonoidAlgebra.coeffAddEquiv (R := ℚ) (M := M))
          (fun m => AddMonoidAlgebra.single m (x.coeff m)) x.coeff.support
        change x.coeff = (∑ m ∈ x.coeff.support, AddMonoidAlgebra.single m (x.coeff m)).coeff
        rw [show (∑ m ∈ x.coeff.support, AddMonoidAlgebra.single m (x.coeff m)).coeff =
            ∑ m ∈ x.coeff.support, Finsupp.single m (x.coeff m) from h1]
        exact (Finsupp.sum_single x.coeff).symm
      rw [hdecomp, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [RingHom.comp_apply, mapFrac_algMap, mapAlg_single]
      change φ (algebraMap (AddMonoidAlgebra ℚ A) (GroupField ℚ A) (AddMonoidAlgebra.single m.1 (x.coeff m))) =
        mapFrac (k := ℚ) N.subtype (subtype_inj N)
          (fracRingEquivOfRingEquiv φMN_alg
            (algebraMap (AddMonoidAlgebra ℚ M) (GroupField ℚ M) (AddMonoidAlgebra.single m (x.coeff m))))
      rw [fracRingEquivOfRingEquiv_algMap]
      change φ (algebraMap (AddMonoidAlgebra ℚ A) (GroupField ℚ A) (AddMonoidAlgebra.single m.1 (x.coeff m))) =
        mapFrac (k := ℚ) N.subtype (subtype_inj N)
          (algebraMap (AddMonoidAlgebra ℚ N) (GroupField ℚ N) (fwdAlg (AddMonoidAlgebra.single m (x.coeff m))))
      rw [hfwd_single, mapFrac_algMap, mapAlg_single, ← base_mul_mono_eq, ← base_mul_mono_eq,
        map_mul, ringEquiv_baseMap_rat φ, hMA m, map_mul, mul_assoc]
      rfl
    intro x
    exact RingHom.congr_fun heq x
  -- Show `A ⧸ M` embeds into `Defect ℚ B` (hence is free abelian), and symmetrically `B ⧸ N`.
  let ψA : A →+ Defect ℚ B :=
    { toFun := fun a => Defect.mk (Units.map φ.toMonoidHom (monoUnit ℚ A a))
      map_zero' := by
        rw [monoUnit_zero, map_one]; rfl
      map_add' := fun a₁ a₂ => by
        rw [monoUnit_add, map_mul]; rfl }
  have hkerA : ∀ a : A, ψA a = 0 ↔ a ∈ M := by
    intro a
    change Defect.mk (Units.map φ.toMonoidHom (monoUnit ℚ A a)) = 0 ↔ a ∈ M
    rw [Defect.mk_eq_zero_iff]
    rfl
  have hfreeAM : IsFreeAbelian (A ⧸ M) := by
    refine isFreeAbelian_of_injective
      (QuotientAddGroup.lift M ψA (fun a ha => (hkerA a).mpr ha)) ?_
      (isFreeAbelian_defect ℚ B)
    intro q₁ q₂ hq
    induction q₁ using QuotientAddGroup.induction_on with | H a₁ =>
    induction q₂ using QuotientAddGroup.induction_on with | H a₂ =>
    have h1 : ψA a₁ = ψA a₂ := hq
    have h2 : ψA (-a₁ + a₂) = 0 := by rw [map_add, map_neg, h1, neg_add_cancel]
    exact (QuotientAddGroup.eq).mpr ((hkerA (-a₁ + a₂)).mp h2)
  let ψB : B →+ Defect ℚ A :=
    { toFun := fun b => Defect.mk (Units.map φ.symm.toMonoidHom (monoUnit ℚ B b))
      map_zero' := by
        rw [monoUnit_zero, map_one]; rfl
      map_add' := fun b₁ b₂ => by
        rw [monoUnit_add, map_mul]; rfl }
  have hkerB : ∀ b : B, ψB b = 0 ↔ b ∈ N := by
    intro b
    change Defect.mk (Units.map φ.symm.toMonoidHom (monoUnit ℚ B b)) = 0 ↔ b ∈ N
    rw [Defect.mk_eq_zero_iff]
    rfl
  have hfreeBN : IsFreeAbelian (B ⧸ N) := by
    refine isFreeAbelian_of_injective
      (QuotientAddGroup.lift N ψB (fun b hb => (hkerB b).mpr hb)) ?_
      (isFreeAbelian_defect ℚ A)
    intro q₁ q₂ hq
    induction q₁ using QuotientAddGroup.induction_on with | H b₁ =>
    induction q₂ using QuotientAddGroup.induction_on with | H b₂ =>
    have h1 : ψB b₁ = ψB b₂ := hq
    have h2 : ψB (-b₁ + b₂) = 0 := by rw [map_add, map_neg, h1, neg_add_cancel]
    exact (QuotientAddGroup.eq).mpr ((hkerB (-b₁ + b₂)).mp h2)
  -- Split `A ≃+ M × (I →₀ ℤ)` and `B ≃+ N × (J →₀ ℤ)`.
  obtain ⟨I, eA, heA⟩ := exists_splitting_of_free_quotient M hfreeAM
  obtain ⟨J, eB, heB⟩ := exists_splitting_of_free_quotient N hfreeBN
  -- Compare transcendence degrees to get `#I = #J`, hence `I ≃ J`.
  have hxA := isTranscendenceBasis_of_splitting M eA heA
  have hyB := isTranscendenceBasis_of_splitting N eB heB
  have hφxA := isTranscendenceBasis_transport M N φ φMN hcomm hxA
  let _ : Algebra (GroupField ℚ N) (GroupField ℚ B) :=
    (mapFrac (k := ℚ) N.subtype (subtype_inj N)).toAlgebra
  have hcard : Cardinal.mk I = Cardinal.mk J := IsTranscendenceBasis.cardinalMk_eq hφxA hyB
  obtain ⟨eIJ⟩ := Cardinal.eq.mp hcard
  let freeIso : (I →₀ ℤ) ≃+ (J →₀ ℤ) := Finsupp.domCongr eIJ
  let prodIso : M × (I →₀ ℤ) ≃+ N × (J →₀ ℤ) :=
    { toFun := fun p => (θ p.1, freeIso p.2)
      invFun := fun p => (θ.symm p.1, freeIso.symm p.2)
      left_inv := fun ⟨m, x⟩ => Prod.ext (θ.symm_apply_apply m) (freeIso.symm_apply_apply x)
      right_inv := fun ⟨n, y⟩ => Prod.ext (θ.apply_symm_apply n) (freeIso.apply_symm_apply y)
      map_add' := fun p₁ p₂ => Prod.ext (map_add θ _ _) (map_add freeIso _ _) }
  exact ⟨eA.trans (prodIso.trans eB.symm)⟩

/-- Main reconstruction theorem (multiplicative form): if `FractionRing (MonoidAlgebra ℚ G) ≃+* FractionRing (MonoidAlgebra ℚ H)`
for torsion-free abelian groups `G, H`, then `G ≃* H`. -/
theorem mulEquiv_of_fracMonoidAlgebra_equiv {G H : Type} [CommGroup G] [CommGroup H]
    [IsMulTorsionFree G] [IsMulTorsionFree H]
    (e : FractionRing (MonoidAlgebra ℚ G) ≃+* FractionRing (MonoidAlgebra ℚ H)) :
    Nonempty (G ≃* H) := by
  let _ : IsDomain (MonoidAlgebra ℚ G) := isDomain_monoidAlgebra ℚ G
  let _ : IsDomain (MonoidAlgebra ℚ H) := isDomain_monoidAlgebra ℚ H
  let eG : FractionRing (MonoidAlgebra ℚ G) ≃+* GroupField ℚ (Additive G) :=
    fracRingEquivOfRingEquiv (MonoidAlgebra.toAdditive ℚ G)
  let eH : FractionRing (MonoidAlgebra ℚ H) ≃+* GroupField ℚ (Additive H) :=
    fracRingEquivOfRingEquiv (MonoidAlgebra.toAdditive ℚ H)
  let φ : GroupField ℚ (Additive G) ≃+* GroupField ℚ (Additive H) :=
    eG.symm.trans (e.trans eH)
  obtain ⟨eAdd⟩ := addEquiv_of_groupField_equiv φ
  exact ⟨{ toFun := fun g => Additive.toMul (eAdd (Additive.ofMul g))
           invFun := fun h => Additive.toMul (eAdd.symm (Additive.ofMul h))
           left_inv := fun g => by simp
           right_inv := fun h => by simp
           map_mul' := fun g₁ g₂ => by
             change Additive.toMul (eAdd (Additive.ofMul g₁ + Additive.ofMul g₂)) = _
             rw [map_add]; rfl }⟩

end Reconstruction

end

end MO259117Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259117.main) := by
  rintro ⟨G, H, groupG, groupH, htfG, htfH, hne, ⟨e⟩⟩
  let _ : CommGroup G := groupG
  let _ : CommGroup H := groupH
  exact hne (MO259117Proof.mulEquiv_of_fracMonoidAlgebra_equiv e)
