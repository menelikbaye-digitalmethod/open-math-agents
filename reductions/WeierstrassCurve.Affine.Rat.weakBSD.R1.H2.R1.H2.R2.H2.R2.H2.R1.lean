import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Joining prime blocks in split two-descent

For the twist y² = x³ − n²x with all primes dividing the squarefree n
congruent to 3 modulo 8, the two Monsky equations take the form
y = Ax and x = Ay + y over the field with two elements. Here A is the
row-sum-zero matrix of quadratic nonresidues. See Heath-Brown, *The size
of Selmer groups for the congruent number problem, II*, appendix by Monsky.

We prove that regular blocks can be joined if the cross Legendre symbols
are all +1 in one direction. Reciprocity makes the opposite block constant.
The resulting diagonal shift in A disappears in A² + A + I. Thus an
arbitrarily long list of blocks can be tested using only the matrices of
the individual blocks. Related number-theoretic families were studied by
Cheng–Guo (2019) and Lee–Lee–Nam–Yu (2022). The geometric identification with the registered
Sha is a separate hypothesis. On the other curves the remaining input is
detection by finite-order characters.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R1

/-- For an arbitrary abelian group, a missing divisor at one dyadic layer is
equivalent to finiteness of the whole dyadic primary part. This includes the
infinite-layer convention for Nat.card. -/
theorem obstruction_iff_finite {A : Type*} [AddCommGroup A] :
    (∃ n : ℕ, ¬ 2^n ∣ Nat.card {a : A // 2^n • a = 0}) ↔
    Finite {a : A // ∃ j : ℕ, 2^j • a = 0} := by
  classical
  let T := {a : A // ∃ j : ℕ, 2^j • a = 0}
  constructor
  · rintro ⟨n, miss⟩
    let L := (nsmulAddMonoidHom (α := A) (2^n)).ker
    change ¬ 2^n ∣ Nat.card L at miss
    let _ : Finite L := Nat.finite_of_card_ne_zero fun h ↦ miss (h ▸ dvd_zero _)
    have bound (a : A) (j : ℕ) (hj : 2^j • a = 0) : 2^n • a = 0 := by
      obtain ⟨d, hd, ord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hj)
      by_cases small : d ≤ n
      · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (ord ▸ pow_dvd_pow 2 small)
      have split : 2^d = 2^(d-n)*2^n := by rw [←pow_add, Nat.sub_add_cancel (by omega)]
      have hb : 2^n • (2^(d-n) • a) = 0 := by
        rw [←mul_smul, mul_comm, ← split, ←ord]
        exact addOrderOf_nsmul_eq_zero a
      let b : L := ⟨2^(d-n) • a, hb⟩
      have div : 2^(d-n) ∣ addOrderOf a := ⟨2^n, ord.trans split⟩
      have ob : addOrderOf b = 2^n := by
        rw [← addOrderOf_injective L.subtype Subtype.val_injective b]
        change addOrderOf (2^(d-n) • a) = 2^n
        rw [addOrderOf_nsmul_of_dvd (by positivity) div, ord, split, Nat.mul_div_cancel_left _ (by positivity)]
      exact (miss (ob ▸ addOrderOf_dvd_natCard b)).elim
    let f (a : T) : L := ⟨a.1, by obtain ⟨j,h⟩ := a.2; exact bound a.1 j h⟩
    exact Finite.of_injective f fun a b h ↦ Subtype.ext (congrArg (fun z : L ↦ (z : A)) h)
  · intro finite
    let _ : Finite T := finite
    let n := Nat.card T
    let f (a : {a : A // 2^n • a = 0}) : T := ⟨a.1,n,a.2⟩
    have inj : Function.Injective f := fun a b h ↦ Subtype.ext (congrArg (fun z : T ↦ z.1) h)
    let _ := Finite.of_injective f inj
    let _ : Nonempty {a : A // 2^n • a = 0} := ⟨⟨0,smul_zero _⟩⟩
    exact ⟨n,fun h ↦ (Nat.not_le_of_lt n.lt_two_pow_self)
      ((Nat.le_of_dvd Nat.card_pos h).trans (Nat.card_le_card_of_injective f inj))⟩

/-- An admissible rational change of variables preserves the split cubic. Its
three new roots are u⁻² times the old roots translated by minus r. -/
theorem congruent_splitting_field (n : ℕ) (v : WeierstrassCurve.VariableChange ℚ) :
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-(n : ℚ)^2,0⟩
    let P := (v • W).twoTorsionPolynomial.toPoly
    Nonempty (P.SplittingField ≃ₐ[ℚ] ℚ) := by
  intro W P
  let a := (↑v.u⁻¹ : ℚ)^2
  let C := Polynomial.C (R := ℚ)
  let X := Polynomial.X (R := ℚ)
  have fac : P = C 4 * (X - C (a*(-v.r))) *
      (X - C (a*((n : ℚ)-v.r))) * (X - C (a*(-(n : ℚ)-v.r))) := by
    dsimp only [P, W, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, a, C, X]
    rw [WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
      WeierstrassCurve.variableChange_b₆]
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      map_add,map_sub,map_mul,map_neg,map_pow,map_zero,map_ofNat]
    ring
  have sp : P.Splits := by
    rw [fac]
    exact (((Polynomial.Splits.C _).mul (.X_sub_C _)).mul (.X_sub_C _)).mul (.X_sub_C _)
  let _ : Polynomial.IsSplittingField ℚ ℚ P := ⟨by simpa using sp, Subsingleton.elim _ _⟩
  exact ⟨(Polynomial.IsSplittingField.algEquiv ℚ P).symm⟩

/-- Quadratic reciprocity and the characteristic-two shift remove the
off-diagonal interactions from the homogeneous kernel test. -/
theorem regular_union (S T : Finset ℕ) (hd : Disjoint S T)
    (hs : ∀ p ∈ S, p % 4 = 3) (ht : ∀ q ∈ T, q % 4 = 3)
    (cross : ∀ p ∈ S, ∀ q ∈ T, jacobiSym p q = 1) :
    let row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
    ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0
    let regular (S : Finset ℕ) := ∀ x y : ℕ → ZMod 2,
    (∀ p ∈ S, y p = row S x p ∧ x p = row S y p + y p) →
    ∀ p ∈ S, x p = 0 ∧ y p = 0
    regular S → regular T → regular (S ∪ T) := by
  intro row regular sgood tgood x y eqs
  have right (z : ℕ → ZMod 2) (q : ℕ) (hq : q ∈ T) :
      row (S ∪ T) z q = row T z q := by
    dsimp only [row]
    rw [Finset.sum_union hd]
    have h : (∑ p ∈ S, if jacobiSym p q = -1 then z q + z p else 0) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [cross p hp q hq]
    rw [h, zero_add]
  have zeros := tgood x y (fun q hq ↦ by
    simpa only [right _ q hq] using eqs q (Finset.mem_union_right S hq))
  let c : ZMod 2 := T.card
  have c2 : c*c = c := (by decide : ∀ t : ZMod 2, t*t=t) c
  have left (z : ℕ → ZMod 2) (hz : ∀ q ∈ T, z q = 0) (p : ℕ) (hp : p ∈ S) :
      row (S ∪ T) z p = row S z p + c*z p := by
    dsimp only [row]
    rw [Finset.sum_union hd]
    congr 1
    calc
      _ = ∑ _q ∈ T, z p := Finset.sum_congr rfl fun q hq ↦ by
        have reciprocity := jacobiSym.quadratic_reciprocity_three_mod_four (hs p hp) (ht q hq)
        have h := cross p hp q hq
        have hn : jacobiSym q p = -1 := by omega
        simp [hn, hz q hq]
      _ = _ := by simp [c, nsmul_eq_mul]
  have orig (p : ℕ) (hp : p ∈ S) := eqs p (Finset.mem_union_left T hp)
  have yy (p : ℕ) (hp : p ∈ S) : y p = row S x p + c*x p :=
    (orig p hp).1.trans (left x (fun q h ↦ (zeros q h).1) p hp)
  let z (p : ℕ) := y p + c*x p
  have hz (p : ℕ) (hp : p ∈ S) : z p = row S x p := by
    dsimp [z]
    rw [yy p hp]
    rw [add_assoc, (show ∀ t : ZMod 2, t+t=0 by decide), add_zero]
  have lin (p : ℕ) : row S z p = row S y p + c * row S x p := by
    dsimp only [row]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> (try dsimp only [z]) <;> ring
  have both := sgood x z (fun p hp ↦ ⟨hz p hp, by
    have second := (orig p hp).2
    rw [left y (fun q h ↦ (zeros q h).2) p hp] at second
    rw [lin, ← hz p hp]
    dsimp only [z]
    rw [mul_add, ← mul_assoc, c2]
    linear_combination (norm := ring_nf) second
    simp [show (2 : ZMod 2) = 0 by decide]⟩)
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨hx, h⟩ := both p hp
    exact ⟨hx, by simpa [z,hx] using h⟩
  · exact zeros p hp

private theorem mem_support {q : ℕ} (bs : List (Finset ℕ)) :
    q ∈ bs.foldr (· ∪ ·) ∅ ↔ ∃ S ∈ bs, q ∈ S := by
  induction bs with
  | nil => simp
  | cons S bs ih => simp [ih]

theorem regular_blocks (bs : List (Finset ℕ)) :
    let row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
    ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0
    let regular (S : Finset ℕ) := ∀ x y : ℕ → ZMod 2,
    (∀ p ∈ S, y p = row S x p ∧ x p = row S y p + y p) →
    ∀ p ∈ S, x p = 0 ∧ y p = 0
    let support (bs : List (Finset ℕ)) := bs.foldr (· ∪ ·) ∅
    let ordered (S T : Finset ℕ) := Disjoint S T ∧ ∀ p ∈ S, ∀ q ∈ T, jacobiSym p q = 1
    bs.Pairwise ordered →
    (∀ S ∈ bs, regular S ∧ ∀ p ∈ S, p % 4 = 3) → regular (support bs) := by
  intro row regular support ordered pairs blocks
  induction bs with
  | nil => simp [support, regular]
  | cons S bs ih =>
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp pairs
    have first := blocks S (.head _)
    have rest := fun T h ↦ blocks T (List.mem_cons_of_mem _ h)
    have sep : Disjoint S (support bs) := by
      refine Finset.disjoint_left.mpr fun q hq mem ↦ ?_
      obtain ⟨T,ht,h⟩ := (mem_support bs).mp mem
      exact Finset.disjoint_left.mp (before T ht).1 hq h
    apply regular_union S (support bs) sep first.2
    · intro q h
      obtain ⟨T,ht,hT⟩ := (mem_support bs).mp h
      exact (rest T ht).2 q hT
    · intro p hp q h
      obtain ⟨T,ht,hT⟩ := (mem_support bs).mp h
      exact (before T ht).2 p hp q hT
    · exact first.1
    · exact ih tail rest

/-- Characters separating the first layer embed every finite-exponent
layer into their joint finite target. The index chosen here only uses
the number of characters and their common exponent. -/
theorem character_bound {A : Type*} [AddCommGroup A] (k m : ℕ)
    (χ : Fin m → A →+ ZMod (2^k))
    (sep : ∀ a : A, 2 • a = 0 → (∀ i, χ i a = 0) → a = 0) :
    ¬ 2^(k*m+1) ∣ Nat.card {a : A // 2^(k*m+1) • a = 0} := by
  let B := Fin m → ZMod (2^k)
  have killed (n : ℕ) (a : A) (ha : 2^n • a = 0) (hz : ∀ i, χ i a = 0) : a = 0 := by
    induction n generalizing a with
    | zero => simpa using ha
    | succ n ih =>
      apply sep a _ hz
      apply ih ((2 : ℕ) • a)
      · simpa only [← mul_smul, ← pow_succ] using ha
      · intro i
        simp [hz]
  let n := k*m+1
  have size : Nat.card B = 2^(k*m) := by simp [B,pow_mul]
  let f (a : {a : A // 2^n • a = 0}) : B := fun i ↦ χ i a.1
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact killed n _ (by rw [nsmul_sub,a.property,b.property,sub_self])
      (fun i ↦ by rw [map_sub,sub_eq_zero]; exact congrFun h i)
  let _ := Finite.of_injective f inj
  let _ : Nonempty {a : A // 2^n • a = 0} := ⟨⟨0,smul_zero _⟩⟩
  intro h
  have bound := Nat.card_le_card_of_injective f inj
  rw [size] at bound
  have bad := (Nat.le_of_dvd Nat.card_pos h).trans bound
  rw [pow_succ] at bad
  have positive := Nat.two_pow_pos (k*m)
  omega


/-- Direct kernel check for the prime block 3, 11, 59. -/
theorem regular_3_11_59 :
    let row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
    ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0
    let regular (S : Finset ℕ) := ∀ x y : ℕ → ZMod 2,
    (∀ p ∈ S, y p = row S x p ∧ x p = row S y p + y p) →
    ∀ p ∈ S, x p = 0 ∧ y p = 0
    regular {3, 11, 59} := by
  intro row regular x y eqs
  have h3 := eqs 3 (by decide)
  have h11 := eqs 11 (by decide)
  have h59 := eqs 59 (by decide)
  have solve : ∀ x3 x11 x59 y3 y11 y59 : ZMod 2,
      (y3 = (x3 + x11) + (x3 + x59) ∧ x3 = ((y3 + y11) + (y3 + y59)) + y3) →
      (y11 = 0 ∧ x11 = (0) + y11) →
      (y59 = (x59 + x11) ∧ x59 = ((y59 + y11)) + y59) →
      (x3 = 0 ∧ y3 = 0) ∧ (x11 = 0 ∧ y11 = 0) ∧ (x59 = 0 ∧ y59 = 0) := by
    intros
    grind
  have allZero := solve (x 3) (x 11) (x 59) (y 3) (y 11) (y 59)
    (by convert h3 using 1 <;> norm_num [row, Finset.sum_insert, Finset.sum_singleton])
    (by convert h11 using 1 <;> norm_num [row, Finset.sum_insert, Finset.sum_singleton])
    (by convert h59 using 1 <;> norm_num [row, Finset.sum_insert, Finset.sum_singleton])
  simpa [Finset.forall_mem_insert] using allZero

/-- Direct kernel check for the prime block 3, 11, 19, 43. -/
theorem regular_3_11_19_43 :
    let row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
    ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0
    let regular (S : Finset ℕ) := ∀ x y : ℕ → ZMod 2,
    (∀ p ∈ S, y p = row S x p ∧ x p = row S y p + y p) →
    ∀ p ∈ S, x p = 0 ∧ y p = 0
    regular {3, 11, 19, 43} := by
  intro row regular x y eqs
  have h3 := eqs 3 (by decide)
  have h11 := eqs 11 (by decide)
  have h19 := eqs 19 (by decide)
  have h43 := eqs 43 (by decide)
  have solve : ∀ x3 x11 x19 x43 y3 y11 y19 y43 : ZMod 2,
      (y3 = (x3 + x11) ∧ x3 = ((y3 + y11)) + y3) →
      (y11 = (x11 + x19) + (x11 + x43) ∧ x11 = ((y11 + y19) + (y11 + y43)) + y11) →
      (y19 = (x19 + x3) ∧ x19 = ((y19 + y3)) + y19) →
      (y43 = (x43 + x3) + (x43 + x19) ∧ x43 = ((y43 + y3) + (y43 + y19)) + y43) →
      (x3 = 0 ∧ y3 = 0) ∧ (x11 = 0 ∧ y11 = 0) ∧ (x19 = 0 ∧ y19 = 0) ∧ (x43 = 0 ∧ y43 = 0) := by
    intros
    grind
  have allZero := solve (x 3) (x 11) (x 19) (x 43) (y 3) (y 11) (y 19) (y 43)
    (by convert h3 using 1 <;> norm_num [row, Finset.sum_insert, Finset.sum_singleton])
    (by convert h11 using 1 <;> norm_num [row, Finset.sum_insert, Finset.sum_singleton])
    (by convert h19 using 1 <;> norm_num [row, Finset.sum_insert, Finset.sum_singleton])
    (by convert h43 using 1 <;> norm_num [row, Finset.sum_insert, Finset.sum_singleton])
  simpa [Finset.forall_mem_insert] using allZero

/-- The triple 3, 11, 19 has a nonzero Monsky vector. The prime congruences
alone therefore do not suffice for the block condition. -/
theorem singular_3_11_19 :
    let row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
    ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0
    let regular (S : Finset ℕ) := ∀ x y : ℕ → ZMod 2,
    (∀ p ∈ S, y p = row S x p ∧ x p = row S y p + y p) →
    ∀ p ∈ S, x p = 0 ∧ y p = 0
    ¬ regular {3,11,19} := by
  intro row regular reg
  let x (p : ℕ) : ZMod 2 := if p = 11 ∨ p = 19 then 1 else 0
  let y (p : ℕ) : ZMod 2 := if p = 3 ∨ p = 19 then 1 else 0
  have z := reg x y (by
    norm_num [row,x,y,Finset.forall_mem_insert,Finset.sum_insert]
    decide)
  have h := (z 11 (by decide)).1
  norm_num [x] at h

/-- The normalized two-descent comparison on odd congruent-number twists. The Monsky
kernel maps onto the order-two subgroup of the registered Sha over the splitting field. -/
def H1 : Prop :=
  let row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
    ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0
  let model (n : ℕ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(n : ℚ)^2, 0⟩
  ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3) →
  ∀ (v : WeierstrassCurve.VariableChange ℚ) (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E = v • model (∏ p ∈ S, p) →
    let K := E.twoTorsionPolynomial.toPoly.SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ _
    let A := (E.baseChange K).toAffine.tateShafarevich
    Nonempty (K ≃ₐ[ℚ] ℚ) →
    ∃ f : {w : (S → ZMod 2) × (S → ZMod 2) //
      ∀ p : S, let ext (u : S → ZMod 2) (i : ℕ) := if h : i ∈ S then u ⟨i,h⟩ else 0
               w.2 p = row S (ext w.1) p ∧ w.1 p = row S (ext w.2) p + w.2 p} →
      {a : A // 2 • a = 0}, Function.Surjective f

/-- On the complementary curves, finite-order additive characters must jointly
detect the nonzero classes of order two. Pairing against finitely many torsion
classes is one possible source of such characters. -/
def H2 : Prop :=
  let row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
    ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0
  let regular (S : Finset ℕ) := ∀ x y : ℕ → ZMod 2,
    (∀ p ∈ S, y p = row S x p ∧ x p = row S y p + y p) →
    ∀ p ∈ S, x p = 0 ∧ y p = 0
  let model (n : ℕ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(n : ℚ)^2, 0⟩
  let support (bs : List (Finset ℕ)) := bs.foldr (· ∪ ·) ∅
  let ordered (S T : Finset ℕ) := Disjoint S T ∧ ∀ p ∈ S, ∀ q ∈ T, jacobiSym p q = 1
  let covered (E : WeierstrassCurve.Affine ℚ) :=
    ∃ (bs : List (Finset ℕ)) (v : WeierstrassCurve.VariableChange ℚ),
      bs.Pairwise ordered ∧
      (∀ S ∈ bs, S.card ≤ 4 ∧ regular S ∧ ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3) ∧
      E = v • model (∏ p ∈ support bs, p)
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ¬ covered E →
    let K := E.twoTorsionPolynomial.toPoly.SplittingField
    letI : NumberField K := NumberField.of_module_finite ℚ _
    let A := (E.baseChange K).toAffine.tateShafarevich
    ∃ k m : ℕ, ∃ χ : Fin m → A →+ ZMod (2^k),
      ∀ a : A, 2 • a = 0 → (∀ i, χ i a = 0) → a = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro compare residual E hE
  classical
  let row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
    ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0
  let regular (S : Finset ℕ) := ∀ x y : ℕ → ZMod 2,
    (∀ p ∈ S, y p = row S x p ∧ x p = row S y p + y p) →
    ∀ p ∈ S, x p = 0 ∧ y p = 0
  let model (n : ℕ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(n : ℚ)^2, 0⟩
  let support (bs : List (Finset ℕ)) := bs.foldr (· ∪ ·) ∅
  let ordered (S T : Finset ℕ) := Disjoint S T ∧ ∀ p ∈ S, ∀ q ∈ T, jacobiSym p q = 1
  let covered (E : WeierstrassCurve.Affine ℚ) :=
    ∃ (bs : List (Finset ℕ)) (v : WeierstrassCurve.VariableChange ℚ),
      bs.Pairwise ordered ∧
      (∀ S ∈ bs, S.card ≤ 4 ∧ regular S ∧ ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3) ∧
      E = v • model (∏ p ∈ support bs, p)
  by_cases inside : covered E
  · obtain ⟨bs,v,pairwise,blocks,shape⟩ := inside
    let S := support bs
    have prime (p : ℕ) (h : p ∈ S) : p.Prime ∧ p % 8 = 3 := by
      obtain ⟨T,ht,mem⟩ := (mem_support bs).mp h
      exact (blocks T ht).2.2 p mem
    have reg : regular S := regular_blocks bs pairwise (fun T ht ↦
      ⟨(blocks T ht).2.1, fun p hp ↦ by have := ((blocks T ht).2.2 p hp).2; omega⟩)
    let K := E.twoTorsionPolynomial.toPoly.SplittingField
    let _ : NumberField K := NumberField.of_module_finite ℚ _
    let A := (E.baseChange K).toAffine.tateShafarevich
    have rational : Nonempty (K ≃ₐ[ℚ] ℚ) := by
      change Nonempty (E.twoTorsionPolynomial.toPoly.SplittingField ≃ₐ[ℚ] ℚ)
      rw [shape]
      exact congruent_splitting_field _ v
    obtain ⟨f, onto⟩ := compare S prime v E shape rational
    have unique (a b : {a : A // 2 • a = 0}) : a = b := by
      obtain ⟨u,rfl⟩ := onto a
      obtain ⟨w,rfl⟩ := onto b
      congr 1
      apply Subtype.ext
      let ext (u : S → ZMod 2) (i : ℕ) := if h : i ∈ S then u ⟨i,h⟩ else 0
      have trivial (x y : S → ZMod 2)
          (eqs : ∀ p : S, y p = row S (ext x) p ∧ x p = row S (ext y) p + y p) :
          x = 0 ∧ y = 0 := by
        have h := reg (ext x) (ext y) (fun p hp ↦ by
          simpa only [ext, dif_pos hp] using eqs ⟨p,hp⟩)
        constructor
        · ext p
          simpa [ext] using (h p p.property).1
        · ext p
          simpa [ext] using (h p p.property).2
      obtain ⟨u1,u2⟩ := trivial _ _ u.property
      obtain ⟨w1,w2⟩ := trivial _ _ w.property
      exact Prod.ext (u1.trans w1.symm) (u2.trans w2.symm)
    let _ : Subsingleton {a : A // 2 • a = 0} := ⟨unique⟩
    let _ : Nonempty {a : A // 2 • a = 0} := ⟨⟨0, smul_zero _⟩⟩
    refine ⟨1, ?_⟩
    simp only [pow_one]
    change ¬ 2 ∣ Nat.card {a : A // 2 • a = 0}
    rw [Nat.card_of_subsingleton (⟨0,smul_zero _⟩ : {a : A // 2 • a = 0})]
    decide
  · obtain ⟨k,m,χ,sep⟩ := residual E inside
    exact ⟨k*m+1, character_bound k m χ sep⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R1
