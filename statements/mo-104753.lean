import Mathlib

/-!
# Witt vector isomorphism for the p-adic completion of the Frobenius direct limit of Z_p[t]^

Source: https://mathoverflow.net/questions/104753 (TOM, 2012-08-15)
Credit: @CydeWeys

The question asks:
  Suppose R = Z_p[t], and R_hat is its p-adic completion. Suppose we have an endomorphism Phi
  of R_hat whose reduction mod p is the absolute Frobenius of R_hat / p R_hat. Let
  R_infty = dir.lim R_hat be the direct limit over copies of R_hat indexed by N with transition
  maps given by Phi, and let R_hat_infty be the p-adic completion of R_infty. Is R_hat_infty
  isomorphic to W(R_hat_infty / p R_hat_infty), the Witt vectors over R_hat_infty / p R_hat_infty?

What is stated: the affirmative answer for every prime `p : ℕ` and every ring endomorphism
`Φ : Rhat p →+* Rhat p` reducing modulo `p` to the `p`-th power Frobenius map on
`Rhat p ⧸ Ideal.span {(p : Rhat p)}`.

Formalisation choices:
* `Rhat p` is the `Ideal.span {(p : Polynomial ℤ_[p])}`-adic completion `AdicCompletion` of
  `Polynomial ℤ_[p]`.
* `Rinf Φ` is the sequential `DirectLimit` over `ℕ` of copies of `Rhat p` with transition maps
  given by iterates of `Φ`.
* `RhatInf Φ` is the `Ideal.span {(p : Rinf Φ)}`-adic completion `AdicCompletion` of `Rinf Φ`.
* `theorem main` asserts `Nonempty (RhatInf Φ ≃+* WittVector p (RhatInf Φ ⧸ Ideal.span {↑p}))`.
-/

namespace OMA.S_mo_104753

/-- The `p`-adic completion of `Polynomial ℤ_[p]`. -/
abbrev Rhat (p : ℕ) [Fact p.Prime] : Type :=
  AdicCompletion (Ideal.span {(p : Polynomial ℤ_[p])}) (Polynomial ℤ_[p])

/-- The `n`-fold iterate of a ring endomorphism as a ring homomorphism. -/
def iterateRingHom {A : Type*} [CommRing A] (Φ : A →+* A) (n : ℕ) : A →+* A where
  toFun := Φ^[n]
  map_one' := by induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]
  map_mul' x y := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ih]
  map_zero' := by induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]
  map_add' x y := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- Transition maps for the sequential direct limit along `Φ`. -/
def transMap {A : Type*} [CommRing A] (Φ : A →+* A) (i j : ℕ) (_ : i ≤ j) : A →+* A :=
  iterateRingHom Φ (j - i)

instance instDirectedSystemTransMap {A : Type*} [CommRing A] (Φ : A →+* A) :
    DirectedSystem (fun _ : ℕ => A) (fun i j h => transMap Φ i j h) where
  map_self i x := by simp [transMap, iterateRingHom]
  map_map i j k hij hjk x := by
    simp only [transMap, iterateRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← Function.iterate_add_apply, Nat.sub_add_sub_cancel hjk hij]

/-- The direct limit `R_∞ = lim_{→ n} R̂` along `Φ`. -/
abbrev Rinf {p : ℕ} [Fact p.Prime] (Φ : Rhat p →+* Rhat p) : Type :=
  DirectLimit (fun _ : ℕ => Rhat p) (transMap Φ)

/-- The `p`-adic completion `R̂_∞` of `R_∞`. -/
abbrev RhatInf {p : ℕ} [Fact p.Prime] (Φ : Rhat p →+* Rhat p) : Type :=
  AdicCompletion (Ideal.span {(p : Rinf Φ)}) (Rinf Φ)

/-- For every prime `p` and every Frobenius lift `Φ` on `R̂ = (ℤ_[p][t])^`, the `p`-adic
completion `R̂_∞` of the direct limit along `Φ` is ring-isomorphic to the ring of Witt vectors
`WittVector p (R̂_∞ ⧸ (p))`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (Φ : Rhat p →+* Rhat p),
      (∀ x : Rhat p,
        Ideal.Quotient.mk (Ideal.span {(p : Rhat p)}) (Φ x) =
          (Ideal.Quotient.mk (Ideal.span {(p : Rhat p)}) x) ^ p) →
      Nonempty (RhatInf Φ ≃+* WittVector p (RhatInf Φ ⧸ Ideal.span {(p : RhatInf Φ)})) := by
  sorry

end OMA.S_mo_104753
