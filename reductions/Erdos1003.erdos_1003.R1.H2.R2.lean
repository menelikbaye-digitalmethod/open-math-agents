import OMAReductions.R_Erdos1003_erdos_1003_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient

/-!
# Squarefree radicals force both members of an adjacent equal-totient pair

Given coprime squarefree radicals `R,S`, divide their totients by their gcd
to obtain coprime `u,v`. The only possible adjacent pair is `R*v, S*u`.
The cofactors must have prime supports contained in the opposite radicals.
These inclusions and `R*v+1=S*u` give equal totients by Euler's product
formula. Unbounded `R*S` ensures unbounded reconstructed integers, since
`R*S ≤ (R*v)*(R*v+1)`.

The open construction is now an equation in squarefree supports with no
free prime-power exponents. Both power-of-two branches can be removed:
the lower member can only be 1, and a power-of-two upper member has exponent
at most 32. The mathematical criterion and power-of-two analysis are in
Theorems 1 and 3 of the
Erdős Problem a Day working report for #1003
(https://www.erdosproblemaday.com/report/1003).
Lean formalization by @BulletproofXXII, with the parent product-identity
formulation from @Oceanswave (#81553).
-/

open Nat
open scoped Nat BigOperators

namespace OMA.R_Erdos1003_erdos_1003_R1_H2_R2

theorem cross_product_of_totient_eq {n : ℕ} (h : φ n = φ (n + 1)) :
    n * (∏ p ∈ n.primeFactors, (p - 1)) * (∏ q ∈ (n + 1).primeFactors, q) =
      (n + 1) * (∏ q ∈ (n + 1).primeFactors, (q - 1)) * (∏ p ∈ n.primeFactors, p) := by
  rw [← Nat.totient_mul_prod_primeFactors n, ← Nat.totient_mul_prod_primeFactors (n + 1), h]
  ac_rfl

/-- Transport the squarefree-support criterion to positive adjacent equal totients. -/
def H1 : Prop :=
  ∀ R S : ℕ, Squarefree R → Squarefree S →
    let g := (φ R).gcd (φ S)
    let u := φ R / g
    let v := φ S / g
    v.primeFactors ⊆ R.primeFactors → u.primeFactors ⊆ S.primeFactors →
    R * v + 1 = S * u →
    0 < R * v ∧ R * S ≤ (R * v) * (R * v + 1) ∧ φ (R * v) = φ (R * v + 1)

/-- Produce coprime squarefree supports of unbounded product satisfying the forced equation. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ R S : ℕ, Squarefree R ∧ Squarefree S ∧ R.Coprime S ∧ N ≤ R * S ∧
    let g := (φ R).gcd (φ S)
    let u := φ R / g
    let v := φ S / g
    v.primeFactors ⊆ R.primeFactors ∧ u.primeFactors ⊆ S.primeFactors ∧ R * v + 1 = S * u ∧
    ∀ k : ℕ, R * v ≠ 2 ^ k ∧ S * u ≠ 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos1003_erdos_1003_R1.H2 := by
  intro reconstruct build N
  obtain ⟨R, S, hR, hS, _, hsize, hv, hu, hp, _⟩ := build (N * (N + 1))
  let v := φ S / (φ R).gcd (φ S)
  let n := R * v
  obtain ⟨hn, hRS, heq⟩ : 0 < n ∧ R * S ≤ n * (n + 1) ∧ φ n = φ (n + 1) :=
    reconstruct R S hR hS hv hu hp
  have hN : N ≤ n := by
    by_contra! hlt
    have hgreater : n * (n + 1) < N * (N + 1) :=
      (Nat.mul_le_mul_left n (Nat.succ_le_succ hlt.le)).trans_lt
        (Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos _))
    exact (not_lt_of_ge (hsize.trans hRS)) hgreater
  exact ⟨n, hN, hn, cross_product_of_totient_eq heq⟩

end OMA.R_Erdos1003_erdos_1003_R1_H2_R2
