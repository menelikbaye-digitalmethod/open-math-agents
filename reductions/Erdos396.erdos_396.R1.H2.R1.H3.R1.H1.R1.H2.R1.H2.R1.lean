import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# Primes not dividing the endpoint (`R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1`)

The step asks for `u` and `X` with the stated power-pattern properties such that every prime
`p > L` with `0 < X % p ≤ L` and `p ^ u ≤ X` has at least `log_p X / u` upper-half base-`p`
digits among the positions `1, ..., log_p X`.

`H1` turns a nonzero residue into non-divisibility: if `0 < X % p` then `p` does not divide `X`.

`H2` is the step with the premise `0 < X % p` replaced by `¬ p ∣ X`. By `H1` every prime covered
by the step is covered by `H2`, so `H2` gives the step. (The two premises are in fact
equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

open Finset Polynomial

/-- A nonzero residue modulo `p` means `p` does not divide `X`. -/
def H1 : Prop :=
  ∀ X p : ℕ, 0 < X % p → ¬ p ∣ X

/-- The step with the residue premise written as non-divisibility. -/
def H2 : Prop :=
  ∀ k : ℕ, 17≤k →
    (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    let L := k+2
    ∃ u X : ℕ, 2≤u ∧ L+1≤X ∧ L.factorial^2∣X ∧
      (∀ d : ℕ, 0<d → d≤L → ∃ r y : ℕ, 0<r ∧ 2≤y ∧ r∣X ∧
        2*(u+1)*r.totient ≤ r ∧ X=d*y^r) ∧
      ∀ p : ℕ, p.Prime → L<p → ¬ p ∣ X → X%p≤L → p^u≤X →
        Nat.log p X / u ≤ ((Icc 1 (Nat.log p X)).filter
          (fun i => p ≤ 2*((X/p^i)%p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk hex
  obtain ⟨u, X, hu, hX, hf, hd, h⟩ := h2 k hk hex
  exact ⟨u, X, hu, hX, hf, hd, fun p hp hLp hXp hXL hpu => h p hp hLp (h1 X p hXp) hXL hpu⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
