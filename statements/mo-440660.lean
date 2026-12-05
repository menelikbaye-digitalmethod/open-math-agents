import Mathlib

open scoped BigOperators
open MvPolynomial

namespace OMA.S_mo_440660

abbrev Vars (q t : ℕ) := Fin (q+t+1)

def window {q t : ℕ} (i : Fin (t+1)) (j : Fin (q+1)) : Vars q t :=
  ⟨i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩

def initial {q t : ℕ} (i : Fin q) : Vars q t :=
  ⟨i.val, by have := i.isLt; omega⟩

noncomputable def shiftIdeal {k : Type} [Field k] (q t : ℕ) (g : MvPolynomial (Fin (q+1)) k) :
    Ideal (MvPolynomial (Vars q t) k) :=
  Ideal.span (Set.range (fun i : Fin (t+1) ↦ rename (window (q := q) i) g))

noncomputable def affineForm {k : Type} [Field k] {q t : ℕ} (c : k) (a : Vars q t → k) :
    MvPolynomial (Vars q t) k :=
  c • (1 : MvPolynomial (Vars q t) k) + ∑ i, a i • X i

def solutions {k K : Type} [Field k] [Field K] [Algebra k K] (q t : ℕ)
    (g : MvPolynomial (Fin (q+1)) k) : Set (Vars q t → K) :=
  {z | ∀ i : Fin (t+1), aeval (fun j ↦ z (window i j)) g = 0}

def vanishes {k K : Type} [Field k] [Field K] [Algebra k K] (q t : ℕ)
    (g : MvPolynomial (Fin (q+1)) k) (c : k) (a : Vars q t → k) : Prop :=
  ∀ z ∈ (solutions q t g : Set (Vars q t → K)),
    algebraMap k K c + ∑ i, algebraMap k K (a i)*z i = 0

noncomputable def monicEquation {k : Type} [Field k] {q : ℕ} (F : MvPolynomial (Fin q) k) :
    MvPolynomial (Fin (q+1)) k :=
  X (Fin.last q) - rename Fin.castSucc F

noncomputable def rolling {k : Type} [Field k] {q : ℕ} (F : MvPolynomial (Fin q) k) (j : ℕ) :
    MvPolynomial (Fin q) k :=
  if hj : j < q then X ⟨j,hj⟩
  else aeval (fun i : Fin q ↦ rolling F (j-q+i.val)) F
termination_by j
decreasing_by
  have := i.isLt
  omega

noncomputable def substitute {k : Type} [Field k] {q t : ℕ} (F : MvPolynomial (Fin q) k) :
    MvPolynomial (Vars q t) k →ₐ[k] MvPolynomial (Fin q) k :=
  aeval (fun i : Vars q t ↦ rolling F i.val)

theorem main : ∀ {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [CharZero k],
    (∀ q t (g : MvPolynomial (Fin (q+1)) k),
      (∀ c (a : Vars q t → k), vanishes (K := K) q t g c a ↔
        affineForm c a ∈ (shiftIdeal q t g).radical) ∧
      ∃ (N : MvPolynomial (Vars q t) k →ₗ[k] MvPolynomial (Vars q t) k)
        (S : Finset ((Vars q t) →₀ ℕ)),
        (∀ p, N p = 0 ↔ p ∈ (shiftIdeal q t g).radical) ∧
        ∀ c (a : Vars q t → k), vanishes (K := K) q t g c a ↔
          ∀ d ∈ S, c * coeff d (N 1) + ∑ i, a i * coeff d (N (X i)) = 0) ∧
    (∀ q t (F : MvPolynomial (Fin q) k),
      shiftIdeal q t (monicEquation F) = RingHom.ker (substitute (t := t) F).toRingHom ∧
      Function.Surjective (substitute (t := t) F) ∧
      (shiftIdeal q t (monicEquation F)).IsPrime ∧
      ∀ c (a : Vars q t → k), vanishes (K := K) q t (monicEquation F) c a ↔
        c • 1 + ∑ i, a i • rolling F i.val = 0) ∧
    (∀ t c (a : Vars 1 t → k),
      vanishes (K := K) 1 t (monicEquation ((X (0 : Fin 1) : MvPolynomial (Fin 1) k)^2)) c a →
        c = 0 ∧ a = 0) := by
  sorry

end OMA.S_mo_440660
