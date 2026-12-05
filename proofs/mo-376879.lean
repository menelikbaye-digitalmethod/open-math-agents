import OMAStatements.S_mo_376879

-- Credit: @LewisCrabtree

/-!
Disproof of MathOverflow #376879 (Tensor product of modules over twisted differential operators).

Counterexample:
* Let `R = {(p, q) ∈ ℂ[t] × ℂ[t] | p(0) = q(0)} ≅ ℂ[x, y]/(x y)` be the coordinate ring of the node.
* Take `N₁ = R` and `N₂ = ℂ[t]/(t^2)` (realized as `ℂ × ℂ` with `(p, q) • (a, b) = (p(0) a, p(0) b + p'(0) a)`).
* By induction on Grothendieck order `n`, every `d ∈ D_n(R)` preserves the two branch ideals
  `{(p, 0)}` and `{(0, q)}`, hence preserves the maximal ideal `m = {(p, q) | p(0) = 0}`.
  Therefore `χ(d) = (d 1).1(0)` defines a `ℂ`-algebra homomorphism `D(R) → ℂ`, giving `M₁ = ℂ`
  the structure of a `D(N₁)`-module whose `R`-action factors through `R / m`.
* Take `M₂ = N₂` as the tautological `D(N₂)`-module.
* Every `ℂ`-linear endomorphism of `N₂` has Grothendieck order at most `2` (since the nilpotent
  part `E₂₁` of `R` on `N₂` satisfies `E₂₁² = 0`), so `D(N₁ ⊗_R N₂) ≅ D(N₂) = End_ℂ(ℂ × ℂ) ≅ M₂(ℂ)`.
* Meanwhile `M₁ ⊗_R M₂ ≅ ℂ` is 1-dimensional over `ℂ` (spanned by `u₀ = 1 ⊗ (1, 0) ≠ 0`, since
  `x = (t, 0)` kills `M₁` while `x • (1, 0) = (0, 1)`).
* Any `ℂ`-linear `D(N₁ ⊗_R N₂)`-action on `M₁ ⊗_R M₂` makes the matrix units `e12T, e21T` act as
  scalars `a, b ∈ ℂ` on `u₀`; then `e12T * e21T + e21T * e12T = 1` gives `2(ab) • u₀ = u₀` while
  `(e12T * e21T) * (e21T * e12T) = 0` gives `(ab)² • u₀ = 0`, forcing `u₀ = 0`, contradiction.
-/

namespace OMA.P_mo_376879

noncomputable section

open OMA.S_mo_376879
open scoped TensorProduct Polynomial

/-- The coordinate ring of the node `ℂ[x, y]/(x y)` realized as the subalgebra
`{(p, q) ∈ ℂ[t] × ℂ[t] | p.coeff 0 = q.coeff 0}`. -/
private def NodeRingSub : Subalgebra ℂ (ℂ[X] × ℂ[X]) where
  carrier := {a | a.1.coeff 0 = a.2.coeff 0}
  mul_mem' {a b} ha hb := by
    change a.1.coeff 0 = a.2.coeff 0 at ha
    change b.1.coeff 0 = b.2.coeff 0 at hb
    show (a.1 * b.1).coeff 0 = (a.2 * b.2).coeff 0
    rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, ha, hb]
  add_mem' {a b} ha hb := by
    change a.1.coeff 0 = a.2.coeff 0 at ha
    change b.1.coeff 0 = b.2.coeff 0 at hb
    show (a.1 + b.1).coeff 0 = (a.2 + b.2).coeff 0
    rw [Polynomial.coeff_add, Polynomial.coeff_add, ha, hb]
  algebraMap_mem' c := by
    show (Polynomial.C c).coeff 0 = (Polynomial.C c).coeff 0
    rfl

private def NodeRing : Type := NodeRingSub
private instance : CommRing NodeRing := inferInstanceAs (CommRing NodeRingSub)
private instance : Algebra ℂ NodeRing := inferInstanceAs (Algebra ℂ NodeRingSub)

private def nr1 (r : NodeRing) : ℂ[X] := (r : NodeRingSub).1.1
private def nr2 (r : NodeRing) : ℂ[X] := (r : NodeRingSub).1.2
private lemma nr_eq (r : NodeRing) : (nr1 r).coeff 0 = (nr2 r).coeff 0 := (r : NodeRingSub).2
private def mkNR (p q : ℂ[X]) (h : p.coeff 0 = q.coeff 0) : NodeRing :=
  (⟨(p, q), h⟩ : NodeRingSub)

private lemma nr_ext {r s : NodeRing} (h1 : nr1 r = nr1 s) (h2 : nr2 r = nr2 s) : r = s := by
  apply Subtype.ext
  exact Prod.ext h1 h2

private lemma nr1_zero : nr1 0 = 0 := rfl
private lemma nr2_zero : nr2 0 = 0 := rfl
private lemma nr1_one : nr1 1 = 1 := rfl
private lemma nr1_add (r s : NodeRing) : nr1 (r + s) = nr1 r + nr1 s := rfl
private lemma nr2_add (r s : NodeRing) : nr2 (r + s) = nr2 r + nr2 s := rfl
private lemma nr1_neg (r : NodeRing) : nr1 (-r) = -nr1 r := rfl
private lemma nr2_neg (r : NodeRing) : nr2 (-r) = -nr2 r := rfl
private lemma nr1_mul (r s : NodeRing) : nr1 (r * s) = nr1 r * nr1 s := rfl
private lemma nr2_mul (r s : NodeRing) : nr2 (r * s) = nr2 r * nr2 s := rfl
private lemma nr1_smul (c : ℂ) (r : NodeRing) : nr1 (c • r) = c • nr1 r := rfl

private def xElem : NodeRing := mkNR Polynomial.X 0 (by simp)
private def yElem : NodeRing := mkNR 0 Polynomial.X (by simp)

private lemma coeff_one_mul (p q : ℂ[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [add_comm]

/-- Every Grothendieck differential operator on `NodeRing` preserves the two branch ideals
`{(p, 0)}` and `{(0, q)}`. -/
private lemma diffOp_preserves_branches :
    ∀ (n : ℕ) (d : Module.End ℂ NodeRing), IsDiffOpLe NodeRing n d →
      (∀ a : NodeRing, nr2 a = 0 → nr2 (d a) = 0) ∧
      (∀ a : NodeRing, nr1 a = 0 → nr1 (d a) = 0) := by
  intro n
  induction n with
  | zero =>
    intro d hd
    constructor
    · intro a ha
      have hya : yElem * a = 0 := nr_ext
        (by rw [nr1_mul, nr1_zero]; change (0 : ℂ[X]) * nr1 a = 0; simp)
        (by rw [nr2_mul, nr2_zero, ha, mul_zero])
      have hcomm := congrArg (fun f : Module.End ℂ NodeRing => nr2 (f a)) (hd yElem)
      rw [opComm, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at hcomm
      have hmul : mulBy NodeRing NodeRing yElem a = 0 := hya
      rw [hmul, map_zero, zero_sub, nr2_neg] at hcomm
      have h2 : Polynomial.X * nr2 (d a) = 0 := by
        have hneg := neg_eq_zero.mp hcomm
        change nr2 (yElem * d a) = 0 at hneg
        rw [nr2_mul] at hneg
        exact hneg
      exact (mul_eq_zero.mp h2).resolve_left Polynomial.X_ne_zero
    · intro a ha
      have hxa : xElem * a = 0 := nr_ext
        (by rw [nr1_mul, nr1_zero, ha, mul_zero])
        (by rw [nr2_mul, nr2_zero]; change (0 : ℂ[X]) * nr2 a = 0; simp)
      have hcomm := congrArg (fun f : Module.End ℂ NodeRing => nr1 (f a)) (hd xElem)
      rw [opComm, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at hcomm
      have hmul : mulBy NodeRing NodeRing xElem a = 0 := hxa
      rw [hmul, map_zero, zero_sub, nr1_neg] at hcomm
      have h1 : Polynomial.X * nr1 (d a) = 0 := by
        have hneg := neg_eq_zero.mp hcomm
        change nr1 (xElem * d a) = 0 at hneg
        rw [nr1_mul] at hneg
        exact hneg
      exact (mul_eq_zero.mp h1).resolve_left Polynomial.X_ne_zero
  | succ k ih =>
    intro d hd
    constructor
    · intro a ha
      have hya : yElem * a = 0 := nr_ext
        (by rw [nr1_mul, nr1_zero]; change (0 : ℂ[X]) * nr1 a = 0; simp)
        (by rw [nr2_mul, nr2_zero, ha, mul_zero])
      have he := (ih (opComm NodeRing d yElem) (hd yElem)).1 a ha
      rw [opComm, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at he
      have hmul : mulBy NodeRing NodeRing yElem a = 0 := hya
      rw [hmul, map_zero, zero_sub, nr2_neg] at he
      have h2 : Polynomial.X * nr2 (d a) = 0 := by
        have hneg := neg_eq_zero.mp he
        change nr2 (yElem * d a) = 0 at hneg
        rw [nr2_mul] at hneg
        exact hneg
      exact (mul_eq_zero.mp h2).resolve_left Polynomial.X_ne_zero
    · intro a ha
      have hxa : xElem * a = 0 := nr_ext
        (by rw [nr1_mul, nr1_zero, ha, mul_zero])
        (by rw [nr2_mul, nr2_zero]; change (0 : ℂ[X]) * nr2 a = 0; simp)
      have he := (ih (opComm NodeRing d xElem) (hd xElem)).2 a ha
      rw [opComm, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at he
      have hmul : mulBy NodeRing NodeRing xElem a = 0 := hxa
      rw [hmul, map_zero, zero_sub, nr1_neg] at he
      have h1 : Polynomial.X * nr1 (d a) = 0 := by
        have hneg := neg_eq_zero.mp he
        change nr1 (xElem * d a) = 0 at hneg
        rw [nr1_mul] at hneg
        exact hneg
      exact (mul_eq_zero.mp h1).resolve_left Polynomial.X_ne_zero

/-- Every differential operator on `NodeRing` preserves the maximal ideal
`m = {(p, q) | p.coeff 0 = 0}`. -/
private lemma diffOp_preserves_maxIdeal (d : diffOp NodeRing NodeRing)
    (m : NodeRing) (hm : (nr1 m).coeff 0 = 0) : (nr1 (d.1 m)).coeff 0 = 0 := by
  obtain ⟨n, hn⟩ := d.2
  have hbr := diffOp_preserves_branches n d.1 hn
  have hm2 : (nr2 m).coeff 0 = 0 := by rw [← nr_eq m]; exact hm
  let mx : NodeRing := mkNR (nr1 m) 0 (by simp [hm])
  let my : NodeRing := mkNR 0 (nr2 m) (by simp [hm2])
  have hsplit : m = mx + my := nr_ext
    (by rw [nr1_add]; change nr1 m = nr1 m + 0; simp)
    (by rw [nr2_add]; change nr2 m = 0 + nr2 m; simp)
  have h1 : nr2 (d.1 mx) = 0 := hbr.1 mx rfl
  have h2 : nr1 (d.1 my) = 0 := hbr.2 my rfl
  have h1' : (nr1 (d.1 mx)).coeff 0 = 0 := by
    rw [nr_eq (d.1 mx), h1]; simp
  rw [hsplit, map_add, nr1_add, Polynomial.coeff_add, h1', h2]
  simp

/-- The augmentation character `χ : D(NodeRing) →ₐ[ℂ] ℂ`, `d ↦ (nr1 (d 1)).coeff 0`. -/
private def chi : diffOp NodeRing NodeRing →ₐ[ℂ] ℂ where
  toFun d := (nr1 (d.1 1)).coeff 0
  map_one' := by simp [nr1_one]
  map_zero' := by simp [nr1_zero]
  map_add' d₁ d₂ := by
    change (nr1 (d₁.1 1 + d₂.1 1)).coeff 0 = (nr1 (d₁.1 1)).coeff 0 + (nr1 (d₂.1 1)).coeff 0
    rw [nr1_add, Polynomial.coeff_add]
  map_mul' d₁ d₂ := by
    let c : ℂ := (nr1 (d₂.1 1)).coeff 0
    let m : NodeRing := d₂.1 1 - algebraMap ℂ NodeRing c
    have hm : (nr1 m).coeff 0 = 0 := by
      rw [show nr1 m = nr1 (d₂.1 1) - Polynomial.C c from rfl, Polynomial.coeff_sub,
        Polynomial.coeff_C_zero, sub_self]
    have hd2 : d₂.1 1 = c • (1 : NodeRing) + m := by
      simp [m, Algebra.algebraMap_eq_smul_one]
    change (nr1 (d₁.1 (d₂.1 1))).coeff 0 = (nr1 (d₁.1 1)).coeff 0 * c
    rw [hd2, map_add, map_smul, nr1_add, nr1_smul, Polynomial.coeff_add, Polynomial.coeff_smul,
      smul_eq_mul, diffOp_preserves_maxIdeal d₁ m hm, add_zero, mul_comm]
  commutes' c := by
    change (nr1 (c • (1 : NodeRing))).coeff 0 = c
    rw [nr1_smul, nr1_one, Polynomial.coeff_smul, Polynomial.coeff_one_zero, smul_eq_mul, mul_one]

/-- `M₁ = ℂ` as a `NodeRing`-module and `D(NodeRing)`-module via `chi`. -/
private def M1Type : Type := ℂ
private def toC (a : M1Type) : ℂ := a
private def ofC (c : ℂ) : M1Type := c

private instance : AddCommGroup M1Type := inferInstanceAs (AddCommGroup ℂ)
private instance : Module ℂ M1Type := inferInstanceAs (Module ℂ ℂ)

private instance : Module NodeRing M1Type where
  smul r a := ofC ((nr1 r).coeff 0 * toC a)
  one_smul a := by
    change ofC ((1 : ℂ[X]).coeff 0 * toC a) = ofC (toC a)
    rw [Polynomial.coeff_one_zero, one_mul]
  mul_smul r s a := by
    change ofC ((nr1 r * nr1 s).coeff 0 * toC a) = ofC ((nr1 r).coeff 0 * ((nr1 s).coeff 0 * toC a))
    simp [Polynomial.mul_coeff_zero, mul_assoc]
  smul_zero r := by change ofC ((nr1 r).coeff 0 * 0) = ofC 0; simp
  smul_add r a b := by
    change ofC ((nr1 r).coeff 0 * (toC a + toC b)) =
      ofC ((nr1 r).coeff 0 * toC a + (nr1 r).coeff 0 * toC b)
    rw [mul_add]
  add_smul r s a := by
    change ofC ((nr1 r + nr1 s).coeff 0 * toC a) =
      ofC ((nr1 r).coeff 0 * toC a + (nr1 s).coeff 0 * toC a)
    simp [add_mul]
  zero_smul a := by change ofC ((0 : ℂ[X]).coeff 0 * toC a) = ofC 0; simp

private instance : IsScalarTower ℂ NodeRing M1Type where
  smul_assoc c r a := by
    change ofC ((c • nr1 r).coeff 0 * toC a) = ofC (c * ((nr1 r).coeff 0 * toC a))
    simp [mul_assoc]

private instance : Module (diffOp NodeRing NodeRing) M1Type where
  smul d a := ofC (chi d * toC a)
  one_smul a := by
    change ofC (chi 1 * toC a) = ofC (toC a)
    rw [map_one, one_mul]
  mul_smul d₁ d₂ a := by
    change ofC (chi (d₁ * d₂) * toC a) = ofC (chi d₁ * (chi d₂ * toC a))
    simp [map_mul, mul_assoc]
  smul_zero d := by change ofC (chi d * 0) = ofC 0; simp
  smul_add d a b := by
    change ofC (chi d * (toC a + toC b)) = ofC (chi d * toC a + chi d * toC b)
    rw [mul_add]
  add_smul d₁ d₂ a := by
    change ofC (chi (d₁ + d₂) * toC a) = ofC (chi d₁ * toC a + chi d₂ * toC a)
    simp [map_add, add_mul]
  zero_smul a := by change ofC (chi 0 * toC a) = ofC 0; simp

private instance : IsScalarTower ℂ (diffOp NodeRing NodeRing) M1Type where
  smul_assoc c d a := by
    change ofC (chi (c • d) * toC a) = ofC (c * (chi d * toC a))
    simp [map_smul, mul_assoc]

private lemma m1_compat (r : NodeRing) (m : M1Type) :
    r • m = toDiffOp NodeRing NodeRing r • m := by
  change ofC ((nr1 r).coeff 0 * toC m) = ofC ((nr1 r * 1).coeff 0 * toC m)
  simp

/-- `N₂ = ℂ × ℂ` as the dual-number `NodeRing`-module `ℂ[t]/(t^2)`. -/
private def N2Type : Type := ℂ × ℂ
private def toC2 (a : N2Type) : ℂ × ℂ := a
private def ofC2 (p : ℂ × ℂ) : N2Type := p

private instance : AddCommGroup N2Type := inferInstanceAs (AddCommGroup (ℂ × ℂ))
private instance : Module ℂ N2Type := inferInstanceAs (Module ℂ (ℂ × ℂ))

private instance : Module NodeRing N2Type where
  smul r a := ofC2 ((nr1 r).coeff 0 * (toC2 a).1,
    (nr1 r).coeff 0 * (toC2 a).2 + (nr1 r).coeff 1 * (toC2 a).1)
  one_smul a := by
    rcases a with ⟨x, y⟩
    have h1 : (1 : ℂ[X]).coeff 1 = 0 := by simp [Polynomial.coeff_one]
    change ofC2 ((1 : ℂ[X]).coeff 0 * x, (1 : ℂ[X]).coeff 0 * y + (1 : ℂ[X]).coeff 1 * x) =
      ofC2 (x, y)
    simp [h1]
  mul_smul r s a := by
    rcases a with ⟨x, y⟩
    change ofC2 ((nr1 r * nr1 s).coeff 0 * x,
        (nr1 r * nr1 s).coeff 0 * y + (nr1 r * nr1 s).coeff 1 * x) =
      ofC2 ((nr1 r).coeff 0 * ((nr1 s).coeff 0 * x),
        (nr1 r).coeff 0 * ((nr1 s).coeff 0 * y + (nr1 s).coeff 1 * x) +
          (nr1 r).coeff 1 * ((nr1 s).coeff 0 * x))
    rw [Polynomial.mul_coeff_zero, coeff_one_mul]
    congr 1; apply Prod.ext <;> ring
  smul_zero r := by
    change ofC2 ((nr1 r).coeff 0 * 0, (nr1 r).coeff 0 * 0 + (nr1 r).coeff 1 * 0) = ofC2 (0, 0)
    simp
  smul_add r a b := by
    rcases a with ⟨x₁, y₁⟩; rcases b with ⟨x₂, y₂⟩
    change ofC2 ((nr1 r).coeff 0 * (x₁ + x₂),
        (nr1 r).coeff 0 * (y₁ + y₂) + (nr1 r).coeff 1 * (x₁ + x₂)) =
      ofC2 ((nr1 r).coeff 0 * x₁ + (nr1 r).coeff 0 * x₂,
        ((nr1 r).coeff 0 * y₁ + (nr1 r).coeff 1 * x₁) +
          ((nr1 r).coeff 0 * y₂ + (nr1 r).coeff 1 * x₂))
    congr 1; apply Prod.ext <;> ring
  add_smul r s a := by
    rcases a with ⟨x, y⟩
    change ofC2 ((nr1 r + nr1 s).coeff 0 * x,
        (nr1 r + nr1 s).coeff 0 * y + (nr1 r + nr1 s).coeff 1 * x) =
      ofC2 ((nr1 r).coeff 0 * x + (nr1 s).coeff 0 * x,
        ((nr1 r).coeff 0 * y + (nr1 r).coeff 1 * x) +
          ((nr1 s).coeff 0 * y + (nr1 s).coeff 1 * x))
    simp only [Polynomial.coeff_add]
    congr 1; apply Prod.ext <;> ring
  zero_smul a := by
    rcases a with ⟨x, y⟩
    change ofC2 ((0 : ℂ[X]).coeff 0 * x, (0 : ℂ[X]).coeff 0 * y + (0 : ℂ[X]).coeff 1 * x) =
      ofC2 (0, 0)
    simp

private instance : IsScalarTower ℂ NodeRing N2Type where
  smul_assoc c r a := by
    rcases a with ⟨x, y⟩
    change ofC2 ((c • nr1 r).coeff 0 * x, (c • nr1 r).coeff 0 * y + (c • nr1 r).coeff 1 * x) =
      ofC2 (c * ((nr1 r).coeff 0 * x), c * ((nr1 r).coeff 0 * y + (nr1 r).coeff 1 * x))
    simp only [Polynomial.coeff_smul, smul_eq_mul]
    congr 1; apply Prod.ext <;> ring

private instance : Module (diffOp NodeRing N2Type) N2Type where
  smul d a := d.1 a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero d := map_zero d.1
  smul_add d a b := map_add d.1 a b
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

private instance : IsScalarTower ℂ (diffOp NodeRing N2Type) N2Type where
  smul_assoc _ _ _ := rfl

private lemma m2_compat (r : NodeRing) (m : N2Type) :
    r • m = toDiffOp NodeRing N2Type r • m := rfl

/-- The nilpotent shift operator `E₂₁ : (a, b) ↦ (0, a)` on `N2Type`. -/
private def E21 : Module.End ℂ N2Type where
  toFun x := ofC2 (0, (toC2 x).1)
  map_add' a b := by
    rcases a with ⟨x₁, y₁⟩; rcases b with ⟨x₂, y₂⟩
    change ofC2 (0, x₁ + x₂) = ofC2 (0 + 0, x₁ + x₂); simp
  map_smul' c a := by
    rcases a with ⟨x, y⟩
    change ofC2 (0, c * x) = ofC2 (c * 0, c * x); simp

/-- The opposite matrix unit `E₁₂ : (a, b) ↦ (b, 0)` on `N2Type`. -/
private def E12 : Module.End ℂ N2Type where
  toFun x := ofC2 ((toC2 x).2, 0)
  map_add' a b := by
    rcases a with ⟨x₁, y₁⟩; rcases b with ⟨x₂, y₂⟩
    change ofC2 (y₁ + y₂, 0) = ofC2 (y₁ + y₂, 0 + 0); simp
  map_smul' c a := by
    rcases a with ⟨x, y⟩
    change ofC2 (c * y, 0) = ofC2 (c * y, c * 0); simp

private lemma E21_mul_E21 : E21 * E21 = 0 := by
  ext ⟨a, b⟩
  rfl

private lemma mulBy_N2_eq (f : NodeRing) :
    mulBy NodeRing N2Type f = ((nr1 f).coeff 0) • (1 : Module.End ℂ N2Type) +
      ((nr1 f).coeff 1) • E21 := by
  apply LinearMap.ext
  rintro ⟨a, b⟩
  change ofC2 ((nr1 f).coeff 0 * a, (nr1 f).coeff 0 * b + (nr1 f).coeff 1 * a) =
    ofC2 ((nr1 f).coeff 0 * a + (nr1 f).coeff 1 * 0, (nr1 f).coeff 0 * b + (nr1 f).coeff 1 * a)
  simp

private lemma opComm_N2_eq (d : Module.End ℂ N2Type) (f : NodeRing) :
    opComm NodeRing d f = ((nr1 f).coeff 1) • (d * E21 - E21 * d) := by
  rw [opComm, mulBy_N2_eq]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub]
  abel

/-- Every `ℂ`-linear endomorphism of `N2Type` is a Grothendieck differential operator of order ≤ 2. -/
private lemma end_mem_diffOp_N2 (d : Module.End ℂ N2Type) :
    IsDiffOpLe NodeRing 2 d := by
  intro f g h
  simp only [opComm_N2_eq, smul_mul_assoc, mul_smul_comm, smul_sub, sub_mul, mul_sub]
  simp only [E21_mul_E21, mul_zero, zero_mul, smul_zero, sub_self, mul_assoc]
  simp only [← mul_assoc, E21_mul_E21, mul_zero, zero_mul, smul_zero, sub_self]

/-- Transport an operator on `N2Type` across `NodeRing ⊗[NodeRing] N2Type ≃ₗ[NodeRing] N2Type`. -/
private def lidEquiv : (NodeRing ⊗[NodeRing] N2Type) ≃ₗ[NodeRing] N2Type :=
  TensorProduct.lid NodeRing N2Type

private def conjOp (d : Module.End ℂ N2Type) : Module.End ℂ (NodeRing ⊗[NodeRing] N2Type) where
  toFun v := lidEquiv.symm (d (lidEquiv v))
  map_add' v w := by simp
  map_smul' c v := by
    change lidEquiv.symm (d (lidEquiv (c • v))) = c • lidEquiv.symm (d (lidEquiv v))
    have h1 : lidEquiv (c • v) = c • lidEquiv v := by
      rw [← algebraMap_smul NodeRing c v, map_smul, algebraMap_smul]
    have h2 : ∀ y : N2Type, lidEquiv.symm (c • y) = c • lidEquiv.symm y := by
      intro y
      rw [← algebraMap_smul NodeRing c y, map_smul, algebraMap_smul]
    rw [h1, map_smul, h2]

private lemma conjOp_mul (d₁ d₂ : Module.End ℂ N2Type) :
    conjOp (d₁ * d₂) = conjOp d₁ * conjOp d₂ := by
  ext v; simp [conjOp]

private lemma conjOp_add (d₁ d₂ : Module.End ℂ N2Type) :
    conjOp (d₁ + d₂) = conjOp d₁ + conjOp d₂ := by
  ext v; simp [conjOp]

private lemma conjOp_one : conjOp 1 = 1 := by
  ext v; simp [conjOp]

private lemma conjOp_zero : conjOp 0 = 0 := by
  ext v; simp [conjOp]

private lemma conjOp_opComm (d : Module.End ℂ N2Type) (f : NodeRing) :
    opComm NodeRing (conjOp d) f = conjOp (opComm NodeRing d f) := by
  ext v
  simp [opComm, conjOp, mulBy]

private lemma conjOp_isDiffOpLe (n : ℕ) (d : Module.End ℂ N2Type)
    (hd : IsDiffOpLe NodeRing n d) : IsDiffOpLe NodeRing n (conjOp d) := by
  induction n generalizing d with
  | zero =>
    intro f
    rw [conjOp_opComm, hd f, conjOp_zero]
  | succ k ih =>
    intro f
    rw [conjOp_opComm]
    exact ih (opComm NodeRing d f) (hd f)

private def e12T : diffOp NodeRing (NodeRing ⊗[NodeRing] N2Type) :=
  ⟨conjOp E12, ⟨2, conjOp_isDiffOpLe 2 E12 (end_mem_diffOp_N2 E12)⟩⟩

private def e21T : diffOp NodeRing (NodeRing ⊗[NodeRing] N2Type) :=
  ⟨conjOp E21, ⟨2, conjOp_isDiffOpLe 2 E21 (end_mem_diffOp_N2 E21)⟩⟩

private lemma e12_e21_add_eq_one : e12T * e21T + e21T * e12T = 1 := by
  have hN2 : E12 * E21 + E21 * E12 = 1 := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    change ofC2 (a + 0, 0 + b) = ofC2 (a, b)
    simp
  apply Subtype.ext
  change conjOp E12 * conjOp E21 + conjOp E21 * conjOp E12 = 1
  rw [← conjOp_mul, ← conjOp_mul, ← conjOp_add, hN2, conjOp_one]

private lemma e12_e21_mul_eq_zero : (e12T * e21T) * (e21T * e12T) = 0 := by
  have hN2 : (E12 * E21) * (E21 * E12) = 0 := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    rfl
  apply Subtype.ext
  change (conjOp E12 * conjOp E21) * (conjOp E21 * conjOp E12) = 0
  rw [← conjOp_mul, ← conjOp_mul, ← conjOp_mul, hN2, conjOp_zero]

/-- The nonzero generator `u0 = 1 ⊗ (1, 0)` of `M1Type ⊗[NodeRing] N2Type`. -/
private def u0 : M1Type ⊗[NodeRing] N2Type := ofC 1 ⊗ₜ[NodeRing] ofC2 (1, 0)

private lemma u0_ne_zero : u0 ≠ 0 := by
  let bil : M1Type →ₗ[NodeRing] N2Type →ₗ[NodeRing] M1Type :=
    { toFun := fun m1 =>
        { toFun := fun n2 => ofC (toC m1 * (toC2 n2).1)
          map_add' := fun a b => by
            rcases a with ⟨x₁, y₁⟩; rcases b with ⟨x₂, y₂⟩
            change ofC (toC m1 * (x₁ + x₂)) = ofC (toC m1 * x₁ + toC m1 * x₂)
            rw [mul_add]
          map_smul' := fun r a => by
            rcases a with ⟨x, y⟩
            change ofC (toC m1 * ((nr1 r).coeff 0 * x)) = ofC ((nr1 r).coeff 0 * (toC m1 * x))
            congr 1; ring }
      map_add' := fun a b => by
        apply LinearMap.ext; rintro ⟨x, y⟩
        change ofC ((toC a + toC b) * x) = ofC (toC a * x + toC b * x)
        rw [add_mul]
      map_smul' := fun r a => by
        apply LinearMap.ext; rintro ⟨x, y⟩
        change ofC (((nr1 r).coeff 0 * toC a) * x) = ofC ((nr1 r).coeff 0 * (toC a * x))
        congr 1; ring }
  intro h0
  have heval : toC (TensorProduct.lift bil u0) = 0 := by
    rw [h0, map_zero]
    rfl
  rw [u0, TensorProduct.lift.tmul] at heval
  change (1 : ℂ) * 1 = 0 at heval
  norm_num at heval

private lemma mem_span_u0 (v : M1Type ⊗[NodeRing] N2Type) : ∃ c : ℂ, v = c • u0 := by
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul m1 n2 =>
    rcases n2 with ⟨a, b⟩
    refine ⟨toC m1 * a, ?_⟩
    have hx10 : xElem • ofC2 (1, 0) = ofC2 (0, 1) := by
      change ofC2 ((Polynomial.X : ℂ[X]).coeff 0 * 1,
        (Polynomial.X : ℂ[X]).coeff 0 * 0 + (Polynomial.X : ℂ[X]).coeff 1 * 1) = ofC2 (0, 1)
      simp
    have hsplit : ofC2 (a, b) =
        algebraMap ℂ NodeRing a • ofC2 (1, 0) +
        algebraMap ℂ NodeRing b • (xElem • ofC2 (1, 0)) := by
      rw [hx10]
      have hC1 : ∀ z : ℂ, (Polynomial.C z).coeff 1 = 0 := fun z => by simp
      change ofC2 (a, b) = ofC2 ((Polynomial.C a).coeff 0 * 1 + (Polynomial.C b).coeff 0 * 0,
        ((Polynomial.C a).coeff 0 * 0 + (Polynomial.C a).coeff 1 * 1) +
          ((Polynomial.C b).coeff 0 * 1 + (Polynomial.C b).coeff 1 * 0))
      simp [hC1]
    have hkill : m1 ⊗ₜ[NodeRing] (xElem • ofC2 (1, 0)) = 0 := by
      rw [← TensorProduct.smul_tmul]
      have hx0 : xElem • m1 = 0 := by
        change ofC ((Polynomial.X : ℂ[X]).coeff 0 * toC m1) = ofC 0
        simp
      rw [hx0, TensorProduct.zero_tmul]
    have hm1 : m1 = algebraMap ℂ NodeRing (toC m1) • ofC 1 := by
      change toC m1 = (Polynomial.C (toC m1)).coeff 0 * 1
      simp
    calc
      m1 ⊗ₜ[NodeRing] ofC2 (a, b)
          = algebraMap ℂ NodeRing a • (m1 ⊗ₜ[NodeRing] ofC2 (1, 0)) +
            algebraMap ℂ NodeRing b • (m1 ⊗ₜ[NodeRing] (xElem • ofC2 (1, 0))) := by
              rw [hsplit, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
      _ = algebraMap ℂ NodeRing a • (m1 ⊗ₜ[NodeRing] ofC2 (1, 0)) := by
              rw [hkill, smul_zero, add_zero]
      _ = algebraMap ℂ NodeRing a •
            ((algebraMap ℂ NodeRing (toC m1) • ofC 1) ⊗ₜ[NodeRing] ofC2 (1, 0)) := by
              rw [← hm1]
      _ = (toC m1 * a) • u0 := by
              rw [TensorProduct.smul_tmul', smul_smul, ← map_mul, algebraMap_smul, mul_comm]
              rfl
  | add v₁ v₂ ih₁ ih₂ =>
    obtain ⟨c₁, rfl⟩ := ih₁
    obtain ⟨c₂, rfl⟩ := ih₂
    exact ⟨c₁ + c₂, by rw [add_smul]⟩

end

end OMA.P_mo_376879

open OMA.S_mo_376879 OMA.P_mo_376879 in
open scoped TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376879.main) := by
  intro hmain
  obtain ⟨inst, htower⟩ := hmain NodeRing NodeRing N2Type M1Type m1_compat N2Type m2_compat
  let _ : Module (diffOp NodeRing (NodeRing ⊗[NodeRing] N2Type)) (M1Type ⊗[NodeRing] N2Type) := inst
  let _ : IsScalarTower ℂ (diffOp NodeRing (NodeRing ⊗[NodeRing] N2Type))
      (M1Type ⊗[NodeRing] N2Type) := htower
  have hcomm_smul : ∀ (d : diffOp NodeRing (NodeRing ⊗[NodeRing] N2Type)) (c : ℂ)
      (v : M1Type ⊗[NodeRing] N2Type), d • (c • v) = c • (d • v) := by
    intro d c v
    rw [← algebraMap_smul (diffOp NodeRing (NodeRing ⊗[NodeRing] N2Type)) c v,
      smul_smul, ← Algebra.commutes, ← smul_smul, algebraMap_smul]
  obtain ⟨a, ha⟩ := mem_span_u0 (e12T • u0)
  obtain ⟨b, hb⟩ := mem_span_u0 (e21T • u0)
  have h12_21 : (e12T * e21T) • u0 = (a * b) • u0 := by
    rw [mul_smul, hb, hcomm_smul, ha, smul_smul, mul_comm]
  have h21_12 : (e21T * e12T) • u0 = (a * b) • u0 := by
    rw [mul_smul, ha, hcomm_smul, hb, smul_smul]
  have hsum : (2 * (a * b)) • u0 = u0 := by
    calc
      (2 * (a * b)) • u0 = (a * b) • u0 + (a * b) • u0 := by rw [two_mul, add_smul]
      _ = (e12T * e21T) • u0 + (e21T * e12T) • u0 := by rw [h12_21, h21_12]
      _ = (e12T * e21T + e21T * e12T) • u0 := (add_smul _ _ _).symm
      _ = (1 : diffOp NodeRing (NodeRing ⊗[NodeRing] N2Type)) • u0 := by rw [e12_e21_add_eq_one]
      _ = u0 := one_smul _ _
  have hsq : ((a * b) * (a * b)) • u0 = 0 := by
    calc
      ((a * b) * (a * b)) • u0 = (a * b) • ((a * b) • u0) := by rw [mul_smul]
      _ = (a * b) • ((e12T * e21T) • u0) := by rw [h12_21]
      _ = (e12T * e21T) • ((a * b) • u0) := (hcomm_smul _ _ _).symm
      _ = (e12T * e21T) • ((e21T * e12T) • u0) := by rw [h21_12]
      _ = ((e12T * e21T) * (e21T * e12T)) • u0 := (mul_smul _ _ _).symm
      _ = (0 : diffOp NodeRing (NodeRing ⊗[NodeRing] N2Type)) • u0 := by rw [e12_e21_mul_eq_zero]
      _ = 0 := zero_smul _ _
  have hab : (a * b) • u0 = 0 := by
    calc
      (a * b) • u0 = (a * b) • ((2 * (a * b)) • u0) := by rw [hsum]
      _ = (2 : ℂ) • (((a * b) * (a * b)) • u0) := by rw [smul_smul, smul_smul]; congr 1; ring
      _ = (2 : ℂ) • 0 := by rw [hsq]
      _ = 0 := smul_zero _
  have hu0 : u0 = 0 := by
    calc
      u0 = (2 * (a * b)) • u0 := hsum.symm
      _ = (2 : ℂ) • ((a * b) • u0) := by rw [mul_smul]
      _ = (2 : ℂ) • 0 := by rw [hab]
      _ = 0 := smul_zero _
  exact u0_ne_zero hu0
