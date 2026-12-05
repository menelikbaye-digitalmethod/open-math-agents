import Mathlib

/-! # Model theory of non-reduced schemes
Source: https://mathoverflow.net/questions/219726

Use uniform quantifier-free formulas in the language of algebras with named
coefficients. A definable family is interpreted on every commutative test
algebra, with its maps induced by algebra homomorphisms.
-/
namespace OMA.S_mo_219726
universe u

def Solutions {k : Type u} [CommRing k] {n : ℕ}
    (E : Set (MvPolynomial (Fin n) k)) (R : Type u) [CommRing R] [Algebra k R] :=
  {x : Fin n → R // ∀ p ∈ E, MvPolynomial.aeval x p = 0}

def mapSolutions {k : Type u} [CommRing k] {n : ℕ}
    (E : Set (MvPolynomial (Fin n) k)) {R T : Type u}
    [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
    (f : R →ₐ[k] T) (x : Solutions E R) : Solutions E T :=
  ⟨fun i => f (x.val i), by
    intro p hp
    have h : MvPolynomial.aeval (fun i => f (x.val i)) p = f (MvPolynomial.aeval x.val p) := by
      change (MvPolynomial.aeval (fun i => f (x.val i))) p = (f.comp (MvPolynomial.aeval x.val)) p
      congr 1
      ext i
      simp
    rw [h, x.property p hp, map_zero]⟩

theorem main : ∀ (k : Type u) [Field k] (n m : ℕ)
    (E : Finset (MvPolynomial (Fin n) k)) (F : Finset (MvPolynomial (Fin m) k)),
    let es : Set (MvPolynomial (Fin n) k) := ↑E
    let fs : Set (MvPolynomial (Fin m) k) := ↑F
    let A := MvPolynomial (Fin n) k ⧸ Ideal.span es
    let B := MvPolynomial (Fin m) k ⧸ Ideal.span fs
    (∃ e : ∀ (R : Type u) [CommRing R] [Algebra k R],
        (A →ₐ[k] R) ≃ Solutions es R,
        ∀ (R T : Type u) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
          (f : R →ₐ[k] T) (g : A →ₐ[k] R),
          e T (f.comp g) = mapSolutions es f (e R g)) ∧
    ((∃ e : ∀ (R : Type u) [CommRing R] [Algebra k R],
        Solutions es R ≃ Solutions fs R,
        ∀ (R T : Type u) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
          (f : R →ₐ[k] T) (x : Solutions es R),
          e T (mapSolutions es f x) = mapSolutions fs f (e R x)) → Nonempty (A ≃ₐ[k] B)) := by sorry

end OMA.S_mo_219726
