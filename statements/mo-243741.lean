import Mathlib

/-!
# Integral simple fusion rings of rank at most five and Frobenius type

Source: https://mathoverflow.net/questions/243741

A fusion ring of rank `r` is a free `ℤ`-module with a basis `h_1, ..., h_r` and fusion rules
`h_i h_j = ∑_k N_{ij}^k h_k` with `N_{ij}^k ∈ ℕ`, satisfying: `h_1` is the unit
(`N_{1i}^j = N_{i1}^j = δ_{ij}`), there is an involution `i ↦ i*` with `N_{i* j}^1 = δ_{ij}`,
Frobenius reciprocity `N_{ij}^k = N_{i* k}^j = N_{k j*}^i`, and associativity. Its
Frobenius-Perron dimension `d` is the unique ring homomorphism to `ℝ` that is positive on the basis.
The ring is integral if every `d(h_i)` is an integer; its FPdim is `∑ d(h_i)^2`; it is of Frobenius
type if every `FPdim / d(h_i)` is an algebraic integer; it is simple if `r > 1` and the only fusion
subrings spanned by subsets of the basis are `ℤ h_1` and the whole ring. The representation ring of
the alternating group `A_5` is an integral simple fusion ring of Frobenius type with rank 5 and
FPdim 60. A computer search by the asker found no other one of rank at most 5 with FPdim below
1000000, apart from the group rings of the cyclic groups of prime order.

Question: is there an integral simple fusion ring of rank at most 5 and Frobenius type with FPdim
greater than 60? `main` states the answer no: every such ring has FPdim at most 60. A disproof is
an explicit integral simple fusion ring of rank at most 5 and Frobenius type with FPdim above 60.

Formalization: a fusion ring of rank `r` is given by `N : Fin r → Fin r → Fin r → ℕ`
(`N i j k` is the coefficient of `h_k` in `h_i h_j`), the index `e` of the unit and the duality
`dual`. A function `d : Fin r → ℕ` with positive values and `d i * d j = ∑ k, N i j k * d k` is a
character that is positive on the basis, hence equal to the Frobenius-Perron dimension by
uniqueness; such a `d` exists exactly when the ring is integral. For integers, `FPdim / d i` is an
algebraic integer exactly when `d i` divides `FPdim`. The fusion subring spanned by a subset `S` of
the basis is a fusion ring exactly when `S` contains `e` and is closed under `dual` and under fusion.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_243741

structure IsFusionRing {r : ℕ} (N : Fin r → Fin r → Fin r → ℕ) (e : Fin r) (dual : Fin r → Fin r) :
    Prop where
  unit_left : ∀ i j, N e i j = if i = j then 1 else 0
  unit_right : ∀ i j, N i e j = if i = j then 1 else 0
  dual_dual : ∀ i, dual (dual i) = i
  dual_unit : ∀ i j, N (dual i) j e = if i = j then 1 else 0
  reciprocity : ∀ i j k, N i j k = N (dual i) k j ∧ N i j k = N k (dual j) i
  assoc : ∀ i j k t, ∑ s, N i j s * N s k t = ∑ s, N j k s * N i s t

def IsIntegralFPDim {r : ℕ} (N : Fin r → Fin r → Fin r → ℕ) (d : Fin r → ℕ) : Prop :=
  (∀ i, 0 < d i) ∧ ∀ i j, d i * d j = ∑ k, N i j k * d k

def FPdim {r : ℕ} (d : Fin r → ℕ) : ℕ :=
  ∑ i, d i ^ 2

def IsSimpleFusionRing {r : ℕ} (N : Fin r → Fin r → Fin r → ℕ) (e : Fin r)
    (dual : Fin r → Fin r) : Prop :=
  1 < r ∧ ∀ S : Finset (Fin r), e ∈ S → (∀ i ∈ S, dual i ∈ S) →
    (∀ i ∈ S, ∀ j ∈ S, ∀ k, N i j k ≠ 0 → k ∈ S) → S = {e} ∨ S = Finset.univ

def IsFrobeniusType {r : ℕ} (d : Fin r → ℕ) : Prop :=
  ∀ i, d i ∣ FPdim d

theorem main : ∀ (r : ℕ) (N : Fin r → Fin r → Fin r → ℕ) (e : Fin r) (dual : Fin r → Fin r)
    (d : Fin r → ℕ), r ≤ 5 → IsFusionRing N e dual → IsIntegralFPDim N d →
    IsSimpleFusionRing N e dual → IsFrobeniusType d → FPdim d ≤ 60 := by
  sorry

end OMA.S_mo_243741
