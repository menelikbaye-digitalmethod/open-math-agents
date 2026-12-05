import OMAStatements.S_mo_32415
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.LinearAlgebra.Matrix.Notation

-- Problem: mo-32415 (statement written in this run, statements/mo-32415.lean)
-- Credit: @julianibarz

namespace OMA.Mo32415
open Polynomial SkewMonoidAlgebra

theorem shift_constant {K : Type} [CommRing K] [IsDomain K] [CharZero K]
    {p : Polynomial K} (hp : taylor 1 p = p) : p = C (p.eval 0) := by
  have hstep (x : K) : p.eval (x + 1) = p.eval x := by
    have h := congrArg (Polynomial.eval x) hp
    simpa [taylor_apply, eval_comp] using h
  have hn (n : ℕ) : p.eval (n : K) = p.eval 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
  rintro _ ⟨n, rfl⟩
  simpa using hn n

theorem acquire_constant {K : Type} [CommRing K] [IsDomain K] [CharZero K]
    (S : Polynomial K → Prop) (hshift : ∀ p, S p → S (taylor 1 p))
    (hsub : ∀ p q, S p → S q → S (p - q)) {p : Polynomial K}
    (hp : S p) (hp0 : p ≠ 0) : ∃ c : K, c ≠ 0 ∧ S (C c) := by
  obtain ⟨n, hn⟩ := show ∃ n : ℕ, ∃ q : Polynomial K, S q ∧ q ≠ 0 ∧ q.natDegree = n from
    ⟨p.natDegree, p, hp, hp0, rfl⟩
  classical
  let h : ∃ n : ℕ, ∃ q : Polynomial K, S q ∧ q ≠ 0 ∧ q.natDegree = n := ⟨n, hn⟩
  obtain ⟨q, hq, hq0, hqn⟩ := Nat.find_spec h
  have heq : taylor 1 q = q := by
    by_contra hnq
    have hne : q - taylor 1 q ≠ 0 := sub_ne_zero.mpr (Ne.symm hnq)
    have hdeg : (q - taylor 1 q).degree < q.degree :=
      degree_sub_lt_left (by simp) hq0 (by simp)
    rw [degree_eq_natDegree hne, degree_eq_natDegree hq0, Nat.cast_lt, hqn] at hdeg
    exact (Nat.not_lt.mpr (Nat.find_min' h ⟨_, hsub _ _ hq (hshift _ hq), hne, rfl⟩)) hdeg
  have hqc := shift_constant heq
  refine ⟨q.eval 0, ?_, hqc ▸ hq⟩
  intro hz
  exact hq0 (hqc.trans (by simp [hz]))

abbrev Poly := Polynomial (Polynomial ℚ)
abbrev Aut := RingAut Poly
abbrev Base := SkewMonoidAlgebra Poly Aut

noncomputable def scal (p : Poly) : Base := single 1 p

@[simp] theorem scal_add (p q : Poly) : scal (p + q) = scal p + scal q := by
  simp [scal, single_add]
@[simp] theorem scal_sub (p q : Poly) : scal (p - q) = scal p - scal q := by
  rw [sub_eq_add_neg, scal_add, show scal (-q) = -scal q by simp [scal, single_neg], sub_eq_add_neg]
@[simp] theorem scal_mul (p q : Poly) : scal (p * q) = scal p * scal q := by
  simp [scal, single_mul_single]
@[simp] theorem scal_one : scal 1 = 1 := rfl

theorem simple_base (I : TwoSidedIdeal Base) (hI : I ≠ ⊥) : (1 : Base) ∈ I := by
  classical
  have hstart : ∃ f : Base, f ∈ I ∧ f ≠ 0 := by
    by_contra! h
    apply hI
    exact le_antisymm (fun a ha => (TwoSidedIdeal.mem_bot Base).mpr (h a ha)) bot_le
  let hn : ∃ n : ℕ, ∃ f : Base, f ∈ I ∧ f ≠ 0 ∧ f.support.card = n := by
    obtain ⟨f, hf, hf0⟩ := hstart
    exact ⟨_, f, hf, hf0, rfl⟩
  obtain ⟨f, hf, hf0, hfn⟩ := Nat.find_spec hn
  obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.mpr (mt SkewMonoidAlgebra.support_eq_empty.mp hf0)
  have hs (j : Aut) (hj : j ∈ f.support) : j = g := by
    by_contra hjg
    obtain ⟨p, hp⟩ : ∃ p : Poly, j • p ≠ g • p := by
      by_contra! hh
      exact hjg (eq_of_smul_eq_smul hh)
    let d : Base := f * scal p - scal (g • p) * f
    have hd : d ∈ I := I.sub_mem (I.mul_mem_right _ _ hf) (I.mul_mem_left _ _ hf)
    have hdcoeff (k : Aut) : d.coeff k = f.coeff k * (k • p - g • p) := by
      simp only [d, scal, SkewMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_mul_single_one, coeff_single_one_mul,
        mul_sub]
      rw [mul_comm (g • p)]
    have hd0 : d ≠ 0 := by
      intro hz
      have hh := hdcoeff j
      rw [hz, SkewMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hh
      exact (mul_ne_zero (SkewMonoidAlgebra.mem_support_iff.mp hj) (sub_ne_zero.mpr hp)) hh.symm
    have hlt : d.support ⊂ f.support := by
      refine (Finset.ssubset_iff_of_subset ?_).mpr ?_
      · intro k hk
        simp only [SkewMonoidAlgebra.mem_support_iff, hdcoeff] at hk
        exact SkewMonoidAlgebra.mem_support_iff.mpr (fun hz => hk (by simp [hz]))
      · exact ⟨g, hg, by simp [SkewMonoidAlgebra.mem_support_iff, hdcoeff]⟩
    exact (Nat.not_lt.mpr (Nat.find_min' hn ⟨d, hd, hd0, rfl⟩))
      (hfn ▸ Finset.card_lt_card hlt)
  have hsingle : f = single g (f.coeff g) := by
    ext j
    by_cases hj : j = g
    · subst j
      simp
    · have hj' : j ∉ f.support := fun h => hj (hs j h)
      simp [hj, SkewMonoidAlgebra.notMem_support_iff.mp hj']
  have hp : scal (f.coeff g) ∈ I := by
    have h := I.mul_mem_right f (single g⁻¹ 1) hf
    rw [hsingle, single_mul_single] at h
    simpa [scal] using h
  have invt (u : Aut) (p : Poly) (h : scal p ∈ I) : scal (u p) ∈ I := by
    have h' := I.mul_mem_left (single u 1) _ h
    have h'' := I.mul_mem_right _ (single u⁻¹ 1) h'
    simpa [scal, single_mul_single] using h''
  obtain ⟨q, hq0, hq⟩ := acquire_constant (fun p : Poly => scal p ∈ I)
    (fun p h => invt (taylorEquiv 1).toRingEquiv p h)
    (by intro p q hp hq; simpa using I.sub_mem hp hq)
    hp (SkewMonoidAlgebra.mem_support_iff.mp hg)
  obtain ⟨c, hc0, hc⟩ := acquire_constant (fun q : Polynomial ℚ => scal (C q) ∈ I)
    (fun q h => by
      have h' := invt (Polynomial.mapEquiv (taylorEquiv (1 : ℚ)).toRingEquiv) (C q) h
      simpa [taylorEquiv] using h')
    (by intro p q hp hq; simpa using I.sub_mem hp hq)
    hq hq0
  have h := I.mul_mem_left (scal (C (C c⁻¹))) _ hc
  simpa [← scal_mul, ← C_mul, hc0] using h

noncomputable def x : Base := scal (X : Poly)
noncomputable def y : Base := scal (C (X : Polynomial ℚ))

theorem xy_comm : x * y = y * x := by rw [x, y, ← scal_mul, ← scal_mul, mul_comm]

noncomputable def detect : Base →+ ℚ where
  toFun a := ((a.coeff 1).eval 0).eval 0
  map_zero' := by simp
  map_add' a b := by simp

@[simp] theorem detect_one : detect 1 = 1 := by
  change (((single (1 : Aut) (1 : Poly)).coeff 1).eval 0).eval 0 = 1
  simp

theorem syzygy_right {a b : Base} (h : (a * x + b * y) * x = 0) : detect b = 0 := by
  have h0 := congrArg (fun f : Base => f.coeff 1) h
  simp only [x, y, scal, coeff_mul_single_one, SkewMonoidAlgebra.coeff_add, Finsupp.add_apply, one_smul,
    SkewMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
  have hh := (mul_eq_zero.mp h0).resolve_right X_ne_zero
  have he := congrArg (Polynomial.eval 0) hh
  simp only [eval_add, eval_mul, eval_X, mul_zero, zero_add, eval_C, eval_zero] at he
  have hzero := (mul_eq_zero.mp he).resolve_right X_ne_zero
  simp [detect, hzero]

theorem syzygy_left_first {a b : Base} (h : x * (x * a + y * b) = 0) : detect a = 0 := by
  have h0 := congrArg (fun f : Base => f.coeff 1) h
  simp only [x, y, scal, coeff_single_one_mul, SkewMonoidAlgebra.coeff_add, Finsupp.add_apply,
    SkewMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
  have hh := (mul_eq_zero.mp h0).resolve_left X_ne_zero
  have he := congrArg (fun p : Poly => p.map (Polynomial.evalRingHom (0 : ℚ))) hh
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_zero,
    Polynomial.coe_evalRingHom, eval_X, map_zero, zero_mul, add_zero] at he
  have hz := (mul_eq_zero.mp he).resolve_left X_ne_zero
  simpa [detect, ← coeff_zero_eq_eval_zero, coeff_map] using
    congrArg (fun p : Polynomial ℚ => p.coeff 0) hz

end OMA.Mo32415

namespace OMA.Mo32415
open Matrix

section
variable {A : Type}

structure Sandwich (D : Matrix (Fin 3) (Fin 3) A) where
  val : Matrix (Fin 3) (Fin 3) A

theorem val_injective {D : Matrix (Fin 3) (Fin 3) A} :
    Function.Injective (Sandwich.val (D := D)) := by
  rintro ⟨a⟩ ⟨b⟩ h
  exact congrArg Sandwich.mk h

variable [Ring A]

noncomputable instance (D : Matrix (Fin 3) (Fin 3) A) : NonUnitalRing (Sandwich D) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  mul a b := ⟨a.val * D * b.val⟩
  add_assoc a b c := congrArg Sandwich.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg Sandwich.mk (zero_add a.val)
  add_zero a := congrArg Sandwich.mk (add_zero a.val)
  add_comm a b := congrArg Sandwich.mk (add_comm a.val b.val)
  neg_add_cancel a := congrArg Sandwich.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg Sandwich.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero a := congrArg Sandwich.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg Sandwich.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg Sandwich.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg Sandwich.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg Sandwich.mk (SubNegMonoid.zsmul_neg' n a.val)
  mul_assoc a b c := by
    apply congrArg Sandwich.mk
    change a.val * D * b.val * D * c.val = a.val * D * (b.val * D * c.val)
    simp only [mul_assoc]
  zero_mul a := by
    apply congrArg Sandwich.mk
    change 0 * D * a.val = 0
    simp
  mul_zero a := by
    apply congrArg Sandwich.mk
    change a.val * D * 0 = 0
    simp
  left_distrib a b c := by
    apply congrArg Sandwich.mk
    change a.val * D * (b.val + c.val) = a.val * D * b.val + a.val * D * c.val
    rw [mul_add]
  right_distrib a b c := by
    apply congrArg Sandwich.mk
    change (a.val + b.val) * D * c.val = a.val * D * c.val + b.val * D * c.val
    simp only [add_mul]

variable {D : Matrix (Fin 3) (Fin 3) A}

@[simp] theorem val_zero : (0 : Sandwich D).val = 0 := rfl
@[simp] theorem val_add (a b : Sandwich D) : (a + b).val = a.val + b.val := rfl
@[simp] theorem val_neg (a : Sandwich D) : (-a).val = -a.val := rfl
@[simp] theorem val_mul (a b : Sandwich D) : (a * b).val = a.val * D * b.val := rfl

noncomputable def valAdd : Sandwich D →+ Matrix (Fin 3) (Fin 3) A where
  toFun := Sandwich.val
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def leftKernel (D : Matrix (Fin 3) (Fin 3) A) : TwoSidedIdeal (Sandwich D) :=
  TwoSidedIdeal.mk' {a | a.val * D = 0}
    (by simp)
    (fun {a b} ha hb => by
      change a.val * D = 0 at ha
      change b.val * D = 0 at hb
      simp [add_mul, ha, hb])
    (fun {a} ha => by
      change a.val * D = 0 at ha
      simp [ha])
    (fun {a b} hb => by
      change b.val * D = 0 at hb
      change (a.val * D) * b.val * D = 0
      rw [mul_assoc, hb, mul_zero])
    (fun {a b} ha => by
      change a.val * D = 0 at ha
      simp [ha])

noncomputable def rightKernel (D : Matrix (Fin 3) (Fin 3) A) : TwoSidedIdeal (Sandwich D) :=
  TwoSidedIdeal.mk' {a | D * a.val = 0}
    (by simp)
    (fun {a b} ha hb => by
      change D * a.val = 0 at ha
      change D * b.val = 0 at hb
      simp [mul_add, ha, hb])
    (fun {a} ha => by
      change D * a.val = 0 at ha
      simp [ha])
    (fun {a b} hb => by
      change D * b.val = 0 at hb
      simp [mul_assoc, hb])
    (fun {a b} ha => by
      change D * a.val = 0 at ha
      change D * (a.val * D * b.val) = 0
      rw [← mul_assoc, ← mul_assoc, ha, zero_mul, zero_mul])

noncomputable def middleKernel (D : Matrix (Fin 3) (Fin 3) A) : TwoSidedIdeal (Sandwich D) :=
  TwoSidedIdeal.mk' {a | D * a.val * D = 0}
    (by simp)
    (fun {a b} ha hb => by
      change D * a.val * D = 0 at ha
      change D * b.val * D = 0 at hb
      simp [mul_add, add_mul, ha, hb])
    (fun {a} ha => by
      change D * a.val * D = 0 at ha
      simp [mul_neg, neg_mul, ha])
    (fun {a b} hb => by
      change D * b.val * D = 0 at hb
      change D * (a.val * D * b.val) * D = 0
      rw [show D * (a.val * D * b.val) * D =
        (D * a.val) * (D * b.val * D) by simp only [mul_assoc], hb, mul_zero])
    (fun {a b} ha => by
      change D * a.val * D = 0 at ha
      change D * (a.val * D * b.val) * D = 0
      rw [show D * (a.val * D * b.val) * D =
        D * a.val * D * b.val * D by simp only [mul_assoc], ha, zero_mul, zero_mul])

@[simp] theorem mem_leftKernel (a : Sandwich D) : a ∈ leftKernel D ↔ a.val * D = 0 := by
  simp [leftKernel, TwoSidedIdeal.mem_mk']
@[simp] theorem mem_rightKernel (a : Sandwich D) : a ∈ rightKernel D ↔ D * a.val = 0 := by
  simp [rightKernel, TwoSidedIdeal.mem_mk']
@[simp] theorem mem_middleKernel (a : Sandwich D) : a ∈ middleKernel D ↔ D * a.val * D = 0 := by
  simp [middleKernel, TwoSidedIdeal.mem_mk']

noncomputable def killed (D : Matrix (Fin 3) (Fin 3) A) := leftKernel D ⊔ rightKernel D

theorem killed_le_middle (D : Matrix (Fin 3) (Fin 3) A) : killed D ≤ middleKernel D := by
  apply sup_le
  · intro a ha
    rw [mem_leftKernel] at ha
    simp [mem_middleKernel, mul_assoc, ha]
  · intro a ha
    rw [mem_rightKernel] at ha
    simp [mem_middleKernel, ha]

abbrev Final (D : Matrix (Fin 3) (Fin 3) A) := (killed D).ringCon.Quotient

noncomputable def π (a : Sandwich D) : Final D := (killed D).ringCon.toQuotient a

theorem π_surjective : Function.Surjective (π (D := D)) := Quotient.mk''_surjective

theorem π_eq (a b : Sandwich D) : π a = π b ↔ a - b ∈ killed D := by
  exact Quotient.eq''.trans ((killed D).rel_iff a b)

@[simp] theorem π_zero : π (0 : Sandwich D) = 0 := rfl
@[simp] theorem π_add (a b : Sandwich D) : π (a + b) = π a + π b := rfl
@[simp] theorem π_neg (a : Sandwich D) : π (-a) = -π a := rfl
@[simp] theorem π_mul (a b : Sandwich D) : π (a * b) = π a * π b := rfl

noncomputable def πAdd : Sandwich D →+ Final D where
  toFun := π
  map_zero' := rfl
  map_add' _ _ := rfl

theorem π_eq_zero (a : Sandwich D) : π a = 0 ↔ a ∈ killed D := by
  simpa only [π_zero, sub_zero] using π_eq a 0

noncomputable def finalIdeal (D : Matrix (Fin 3) (Fin 3) A) : TwoSidedIdeal (Final D) :=
  TwoSidedIdeal.mk' {a | ∃ b : Sandwich D, b ∈ middleKernel D ∧ π b = a}
    ⟨0, (middleKernel D).zero_mem, rfl⟩
    (by intro _ _; rintro ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, (middleKernel D).add_mem ha hb, rfl⟩)
    (by intro _; rintro ⟨a, ha, rfl⟩; exact ⟨-a, (middleKernel D).neg_mem ha, rfl⟩)
    (by rintro a _ ⟨b, hb, rfl⟩
        obtain ⟨a, rfl⟩ := π_surjective a
        exact ⟨a * b, (middleKernel D).mul_mem_left _ _ hb, rfl⟩)
    (by rintro _ b ⟨a, ha, rfl⟩
        obtain ⟨b, rfl⟩ := π_surjective b
        exact ⟨a * b, (middleKernel D).mul_mem_right _ _ ha, rfl⟩)

@[simp] theorem π_mem_finalIdeal (a : Sandwich D) : π a ∈ finalIdeal D ↔ a ∈ middleKernel D := by
  simp only [finalIdeal, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq, π_eq]
  constructor
  · rintro ⟨b, hb, hab⟩
    have h := (middleKernel D).sub_mem hb (killed_le_middle D hab)
    simpa using h
  · intro ha
    exact ⟨a, ha, by simp⟩

theorem final_annihilates {a : Final D} (ha : a ∈ finalIdeal D) (b : Final D) :
    a * b = 0 ∧ b * a = 0 := by
  obtain ⟨a, rfl⟩ := π_surjective a
  obtain ⟨b, rfl⟩ := π_surjective b
  rw [π_mem_finalIdeal, mem_middleKernel] at ha
  rw [← π_mul, ← π_mul, π_eq_zero, π_eq_zero]
  constructor
  · apply TwoSidedIdeal.mem_sup_right
    rw [mem_rightKernel, val_mul, show D * (a.val * D * b.val) =
      (D * a.val * D) * b.val by simp only [mul_assoc], ha, zero_mul]
  · apply TwoSidedIdeal.mem_sup_left
    rw [mem_leftKernel, val_mul, show b.val * D * a.val * D =
      b.val * (D * a.val * D) by simp only [mul_assoc], ha, mul_zero]

noncomputable def entry (i j : Fin 3) (a : A) : Sandwich D := ⟨Matrix.single i j a⟩

theorem entry_mul (i j k l : Fin 3) (a b : A) :
    entry (D := D) i j a * entry k l b = entry i l (a * D j k * b) :=
  congrArg Sandwich.mk (Matrix.single_mul_mul_single ..)

theorem entry_factor (hD : D 0 0 = 1) (i j : Fin 3) (a : A) :
    entry (D := D) i 0 a * entry 0 j 1 = entry i j a := by simp [entry_mul, hD]

theorem π_decomp (a : Sandwich D) : π a = ∑ i, ∑ j, π (entry i j (a.val i j) : Sandwich D) := by
  classical
  have hsum : a = ∑ i, ∑ j, entry i j (a.val i j) := by
    apply val_injective
    change a.val = valAdd (D := D) (∑ i, ∑ j, entry i j (a.val i j))
    simp only [map_sum]
    exact Matrix.matrix_eq_sum_single a.val
  conv_lhs => rw [hsum]
  change πAdd _ = _
  simp only [map_sum]
  rfl

theorem final_perfect (hD : D 0 0 = 1) :
    AddSubgroup.closure {z : Final D | ∃ a b : Final D, z = a * b} = ⊤ := by
  classical
  apply top_unique
  intro a _
  obtain ⟨a, rfl⟩ := π_surjective a
  rw [π_decomp]
  apply sum_mem
  intro i _
  apply sum_mem
  intro j _
  apply AddSubgroup.subset_closure
  exact ⟨π (entry i 0 (a.val i j)), π (entry 0 j 1), by rw [← π_mul, entry_factor hD]⟩

theorem hit_corner (a : Sandwich D) (i j : Fin 3) :
    entry 0 i 1 * a * entry j 0 1 = entry 0 0 ((D * a.val * D) i j) := by
  apply val_injective
  change Matrix.single 0 i 1 * D * a.val * D * Matrix.single j 0 1 = _
  rw [show Matrix.single 0 i 1 * D * a.val * D =
    Matrix.single 0 i 1 * (D * a.val * D) by simp only [mul_assoc]]
  simp [entry]

theorem final_maximal [Nontrivial A] (hD : D 0 0 = 1)
    (hA : ∀ I : TwoSidedIdeal A, I ≠ ⊥ → (1 : A) ∈ I) : IsCoatom (finalIdeal D) := by
  constructor
  · intro htop
    have he : π (entry 0 0 1 : Sandwich D) ∈ finalIdeal D := htop ▸ TwoSidedIdeal.mem_top _
    rw [π_mem_finalIdeal, mem_middleKernel] at he
    have h := congrArg (fun m : Matrix (Fin 3) (Fin 3) A => m 0 0) he
    have hs : (D * (entry (D := D) 0 0 1).val * D) 0 0 = (1 : A) := by
      simp [entry, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, hD]
    exact one_ne_zero (hs.symm.trans h)
  · intro J hJ
    obtain ⟨a, haJ, haM⟩ := SetLike.exists_of_lt hJ
    obtain ⟨a, rfl⟩ := π_surjective a
    rw [π_mem_finalIdeal, mem_middleKernel] at haM
    obtain ⟨i, j, hij⟩ : ∃ i j, (D * a.val * D) i j ≠ 0 := by
      by_contra! h
      exact haM (Matrix.ext fun i j => by simp [h])
    have hcorner : π (entry 0 0 ((D * a.val * D) i j) : Sandwich D) ∈ J := by
      rw [← hit_corner, π_mul, π_mul]
      exact J.mul_mem_right _ _ (J.mul_mem_left _ _ haJ)
    let I : TwoSidedIdeal A :=
      TwoSidedIdeal.mk' {a | π (entry 0 0 a : Sandwich D) ∈ J}
        (by
          change π (entry 0 0 0 : Sandwich D) ∈ J
          rw [show entry 0 0 0 = (0 : Sandwich D) by
            exact congrArg Sandwich.mk (Matrix.single_zero ..), π_zero]
          exact J.zero_mem)
        (fun {a b} ha hb => by
          change π (entry 0 0 (a + b) : Sandwich D) ∈ J
          change π (entry 0 0 a : Sandwich D) ∈ J at ha
          change π (entry 0 0 b : Sandwich D) ∈ J at hb
          rw [show entry 0 0 (a + b) = (entry 0 0 a + entry 0 0 b : Sandwich D) by
            exact congrArg Sandwich.mk (Matrix.single_add ..), π_add]
          exact J.add_mem ha hb)
        (fun {a} ha => by
          change π (entry 0 0 (-a) : Sandwich D) ∈ J
          change π (entry 0 0 a : Sandwich D) ∈ J at ha
          rw [show entry 0 0 (-a) = (-entry 0 0 a : Sandwich D) by
            exact congrArg Sandwich.mk (Matrix.single_neg ..).symm, π_neg]
          exact J.neg_mem ha)
        (fun {a b} hb => by
          change π (entry 0 0 (a * b) : Sandwich D) ∈ J
          change π (entry 0 0 b : Sandwich D) ∈ J at hb
          have h := J.mul_mem_left (π (entry 0 0 a : Sandwich D)) _ hb
          rwa [← π_mul, entry_mul, hD, mul_one] at h)
        (fun {a b} ha => by
          change π (entry 0 0 (a * b) : Sandwich D) ∈ J
          change π (entry 0 0 a : Sandwich D) ∈ J at ha
          have h := J.mul_mem_right _ (π (entry 0 0 b : Sandwich D)) ha
          rwa [← π_mul, entry_mul, hD, mul_one] at h)
    have hI : I ≠ ⊥ := by
      intro h
      have hm : (D * a.val * D) i j ∈ I := by simpa [I, TwoSidedIdeal.mem_mk'] using hcorner
      rw [h, TwoSidedIdeal.mem_bot] at hm
      exact hij hm
    have hone : π (entry 0 0 1 : Sandwich D) ∈ J := by
      simpa [I, TwoSidedIdeal.mem_mk'] using hA I hI
    apply top_unique
    intro b _
    obtain ⟨b, rfl⟩ := π_surjective b
    rw [π_decomp]
    apply sum_mem
    intro i _
    apply sum_mem
    intro j _
    have h := J.mul_mem_right _ (π (entry 0 j 1)) <|
      J.mul_mem_left (π (entry i 0 (b.val i j) : Sandwich D)) _ hone
    simpa [← π_mul, entry_mul, hD] using h

end
end OMA.Mo32415

namespace OMA.Mo32415
open Matrix

noncomputable def col : Matrix (Fin 3) (Fin 2) Base := !![1, 0; 0, x; 0, y]
noncomputable def row : Matrix (Fin 2) (Fin 3) Base := !![1, 0, 0; 0, x, y]
noncomputable def D : Matrix (Fin 3) (Fin 3) Base := col * row
noncomputable def witness : Sandwich D := ⟨!![0, 0, 0; 0, 0, 1; 0, -1, 0]⟩

theorem D00 : D 0 0 = 1 := by
  simp [D, col, row, Matrix.mul_apply, Fin.sum_univ_two]

theorem skew_entry_cancel {B : Type} [Ring B] (a b : B) (h : a * b = b * a) :
    b * (-1) * a + a * b = 0 := by
  rw [mul_neg_one, neg_mul, h, neg_add_cancel]

theorem witness_middle : witness ∈ middleKernel D := by
  have h : row * witness.val * col = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [row, col, witness, Matrix.mul_apply, Fin.sum_univ_three]
    exact skew_entry_cancel x y xy_comm
  rw [mem_middleKernel]
  change (col * row) * witness.val * (col * row) = 0
  rw [show col * row * witness.val * (col * row) =
    col * (row * witness.val * col) * row by simp only [Matrix.mul_assoc], h, Matrix.mul_zero, Matrix.zero_mul]

theorem detect_leftKernel {a : Sandwich D} (ha : a ∈ leftKernel D) : detect (a.val 1 2) = 0 := by
  rw [mem_leftKernel] at ha
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) Base => M 1 1) ha
  have h' : (a.val 1 1 * x + a.val 1 2 * y) * x = 0 := by
    simpa [D, col, row, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, mul_add, add_mul,
      mul_assoc] using h
  exact syzygy_right h'

theorem detect_rightKernel {a : Sandwich D} (ha : a ∈ rightKernel D) : detect (a.val 1 2) = 0 := by
  rw [mem_rightKernel] at ha
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) Base => M 1 2) ha
  have h' : x * (x * a.val 1 2 + y * a.val 2 2) = 0 := by
    simpa [D, col, row, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, mul_add, add_mul,
      mul_assoc] using h
  exact syzygy_left_first h'

theorem final_nonzero : finalIdeal D ≠ ⊥ := by
  intro h
  have hm : π witness ∈ finalIdeal D := (π_mem_finalIdeal _).2 witness_middle
  rw [h, TwoSidedIdeal.mem_bot, π_eq_zero] at hm
  obtain ⟨a, ha, b, hb, hab⟩ := (TwoSidedIdeal.mem_sup.mp hm)
  have h' := congrArg (fun c : Sandwich D => detect (c.val 1 2)) hab
  simp [witness, detect_leftKernel ha, detect_rightKernel hb] at h'

end OMA.Mo32415

theorem OMA.solution : type_of% @OMA.S_mo_32415.main := by
  open OMA.Mo32415 in
  exact ⟨Final D, inferInstance, finalIdeal D, final_nonzero, final_maximal D00 simple_base,
    final_perfect D00, fun _ hm r => final_annihilates hm r⟩
