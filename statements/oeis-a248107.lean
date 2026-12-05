import Mathlib

/-!
# A248107: isomorphism classes of affine Mendelsohn triple systems

Source: https://oeis.org/A248107

The entry conjectures that, for every n ≥ 1, the number of isomorphism classes of affine
Mendelsohn triple systems of order n equals A352561, the number of isomorphism classes of
modules with n elements over the ring of integers of the imaginary quadratic field of
discriminant -3. That ring is presented here as ℤ[X] / (X² - X + 1), the usual order with
minimal polynomial X² - X + 1.

An affine Mendelsohn triple system of order n is read from the source as an abelian group
structure on a set of n elements together with a group automorphism f satisfying
f(f(x)) + f(-x) + x = 0 for all x (the condition used in the source's enumeration), and
with the quasigroup operation given by x * y = (1 - f)(x) + f(y). Two such systems are
isomorphic when a bijection of the underlying set carries both the group law and the
automorphism of one to those of the other. The same convention (structures on `Fin n`,
quotient by bijections) is used for the modules on the A352561 side.

The identification for all n is the recorded conjecture and is the claim formalized here.
The special case in which 3 does not divide n is a theorem in the literature; that is a
weaker claim and is not what is stated below.
-/

namespace OMA.S_oeis_a248107

/-- The ring of integers of the imaginary quadratic field of discriminant -3, as
`ℤ[X] / (X² - X + 1)`. -/
abbrev Eisenstein : Type := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℤ)

/-- An affine Mendelsohn triple system of order `n`, presented on `Fin n`. -/
structure AffineMTS (n : ℕ) where
  add : Fin n → Fin n → Fin n
  zero : Fin n
  neg : Fin n → Fin n
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  f : Equiv.Perm (Fin n)
  f_hom : ∀ x y, f (add x y) = add (f x) (f y)
  f_cond : ∀ x, add (add (f (f x)) (f (neg x))) x = zero

/-- An isomorphism of affine presentations is a bijection carrying the group law and
the distinguished automorphism of one to those of the other. -/
def IsoMTS {n : ℕ} (A B : AffineMTS n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    (∀ x y, σ (A.add x y) = B.add (σ x) (σ y)) ∧
      σ A.zero = B.zero ∧
        (∀ x, σ (A.neg x) = B.neg (σ x)) ∧
          (∀ x, σ (A.f x) = B.f (σ x))

/-- A352561: a module of cardinality `n` over the Eisenstein integers, presented on
`Fin n`. -/
structure EisensteinModule (n : ℕ) where
  add : Fin n → Fin n → Fin n
  zero : Fin n
  neg : Fin n → Fin n
  smul : Eisenstein → Fin n → Fin n
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (r + s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (r * s) x = smul r (smul s x)
  one_smul : ∀ x, smul 1 x = x
  zero_smul : ∀ x, smul 0 x = zero

/-- An isomorphism of finite Eisenstein modules is a bijection carrying addition and
the scalar action of one to those of the other. -/
def IsoMod {n : ℕ} (A B : EisensteinModule n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    (∀ x y, σ (A.add x y) = B.add (σ x) (σ y)) ∧
      σ A.zero = B.zero ∧
        (∀ r x, σ (A.smul r x) = B.smul r (σ x))

/-- A248107(n): the number of isomorphism classes of affine Mendelsohn triple systems
of order `n`. -/
noncomputable def a248107 (n : ℕ) : ℕ :=
  Nat.card (Quot (fun A B : AffineMTS n => IsoMTS A B))

/-- A352561(n): the number of isomorphism classes of modules with `n` elements over
the ring of integers of the imaginary quadratic field of discriminant -3. -/
noncomputable def a352561 (n : ℕ) : ℕ :=
  Nat.card (Quot (fun A B : EisensteinModule n => IsoMod A B))

/-- The recorded conjecture: the two counts agree for every `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a248107 n = a352561 n := by
  sorry

end OMA.S_oeis_a248107
