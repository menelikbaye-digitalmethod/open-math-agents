import Mathlib

/-!
# Is a *complete ring complete in the graded category?

Source: https://mathoverflow.net/questions/111585
Credit: @Andyi955

Following Bruns and Herzog (Cohen-Macaulay Rings, before Proposition 3.6.16):
a Z-graded commutative ring `R = ⨁_{n : ℤ} R_n` is `*local` if it has a unique maximal
homogeneous ideal `m`, and a Noetherian `*local` ring `(R, m)` is `*complete` if its
degree-zero local ring `(R_0, m_0)` is `m_0`-adically complete (where `m_0 = m ∩ R_0`).

In the category of Z-graded rings, the inverse limit of an inverse system `(R^i)` has
degree-`n` component equal to the inverse limit of `(R^i)_n`. For the inverse system
`R / m^k`, the degree-`n` component is `R_n / (m^k ∩ R_n)`. The question asks whether
every Noetherian `*complete` `*local` Z-graded commutative ring `R` is complete in the
category of Z-graded rings, i.e., whether the canonical map `R_n → lim_k R_n / (m^k ∩ R_n)`
is bijective for every `n : ℤ`.
-/

namespace OMA.S_mo_111585

/-- A Z-graded commutative ring `(R, A)` is `*local` with maximal homogeneous ideal `m`
if `m` is a proper homogeneous ideal containing every proper homogeneous ideal of `R`. -/
def IsStarLocal {R : Type*} [CommRing R] (A : ℤ → AddSubgroup R) [GradedRing A]
    (m : Ideal R) : Prop :=
  m.IsHomogeneous A ∧ m ≠ ⊤ ∧ ∀ I : Ideal R, I.IsHomogeneous A → I ≠ ⊤ → I ≤ m

/-- The subgroup `m ^ k ∩ A n` of the degree-`n` homogeneous component `A n`. -/
def gradePowSubgroup {R : Type*} [CommRing R] (A : ℤ → AddSubgroup R)
    (m : Ideal R) (n : ℤ) (k : ℕ) : AddSubgroup (A n) :=
  (m ^ k).toAddSubgroup.comap (A n).subtype

/-- The canonical transition homomorphism `A n / (m ^ l ∩ A n) →+ A n / (m ^ k ∩ A n)`
for `k ≤ l`. -/
def gradeTransition {R : Type*} [CommRing R] (A : ℤ → AddSubgroup R)
    (m : Ideal R) (n : ℤ) {k l : ℕ} (hkl : k ≤ l) :
    (A n ⧸ gradePowSubgroup A m n l) →+ (A n ⧸ gradePowSubgroup A m n k) :=
  QuotientAddGroup.map (gradePowSubgroup A m n l) (gradePowSubgroup A m n k)
    (AddMonoidHom.id (A n)) (fun _ hx => Ideal.pow_le_pow_right hkl hx)

/-- The degree-`n` component `lim_k A n / (m ^ k ∩ A n)` of the inverse limit
`lim_k (R / m ^ k)` in the category of Z-graded rings. -/
def GradedCompletionComponent {R : Type*} [CommRing R] (A : ℤ → AddSubgroup R)
    (m : Ideal R) (n : ℤ) : Type _ :=
  { f : ∀ k : ℕ, A n ⧸ gradePowSubgroup A m n k //
    ∀ {k l : ℕ} (hkl : k ≤ l), gradeTransition A m n hkl (f l) = f k }

/-- The canonical map from the degree-`n` component `A n` to the degree-`n` component
of the graded completion `lim_k (R / m ^ k)`. -/
def toGradedCompletionComponent {R : Type*} [CommRing R] (A : ℤ → AddSubgroup R)
    (m : Ideal R) (n : ℤ) (x : A n) : GradedCompletionComponent A m n :=
  ⟨fun _ => QuotientAddGroup.mk x, fun _ => rfl⟩

/-- **MathOverflow #111585**: Every Noetherian `*complete` `*local` Z-graded commutative ring
is complete in the category of Z-graded rings, i.e., for every `n : ℤ`, the canonical map
`A n → lim_k A n / (m ^ k ∩ A n)` is bijective. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R]
      (A : ℤ → AddSubgroup R) [GradedRing A] (m : Ideal R),
      IsStarLocal A m →
      IsAdicComplete (m.comap (algebraMap (A 0) R)) (A 0) →
      ∀ n : ℤ, Function.Bijective (toGradedCompletionComponent A m n) := by
  sorry

end OMA.S_mo_111585
