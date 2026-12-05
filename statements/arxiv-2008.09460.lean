import Mathlib

/-!
# The mass-transport order on finite particle configurations

Source: https://arxiv.org/abs/2008.09460, Lemma 4.1, items (1) (a) ⟺ (c), (2) and (4)(a)
(Pablo Groisman and Nahuel Soprano-Loto, "Rank dependent branching-selection particle systems")

A configuration of N particles is a vector ζ in [-∞, ∞)^N; particles may sit at -∞. For
configurations ζ of N particles and ζ' of N' particles, the paper writes ζ ≼ ζ' when, for every
x in [-∞, ∞), the number of particles of ζ strictly above x is at most the number of particles of
ζ' strictly above x. The operator A_x appends a particle at position x as the last coordinate.
Lemma 4.1 lists elementary properties of this order; the paper states it without proof. The
three conjuncts of `main` are:

* item (1), (a) ⟺ (c): ζ ≼ ζ' holds exactly when N ≤ N' and there is an injective map κ from the
  labels of ζ to the labels of ζ' with ζ(i) ≤ ζ'(κ(i)) for every i;
* item (2): ζ ≼ A_x(ζ) for every x;
* item (4)(a): if ζ ≼ ζ' and x ≤ x', then A_x(ζ) ≼ A_x'(ζ').

Modelling notes. The value space [-∞, ∞) is `WithBot ℝ`, and a configuration of N particles is a
function `Fin N → WithBot ℝ`. In item (1) the paper puts the condition N ≤ N' inside (c) only. Read
literally, (a) does not force N ≤ N' when particles sit at -∞, since such particles are never
counted: two particles at -∞ are ≼ one particle at -∞, yet no injection of labels exists. So the
equivalence is stated with N ≤ N' on both sides, which is the form in which it holds and is used.
The paper takes N ≥ 1; the statement here also allows empty configurations. The remaining items of
Lemma 4.1 (the order-statistics form (1)(b), the jump operator and the trim operator) are not
formalized, and neither is the scaling-limit conjecture of the paper.
-/

namespace OMA.S_arxiv_2008_09460

/-- The mass-transport order ζ ≼ ζ': for every level x in [-∞, ∞), the number of particles of ζ
strictly above x is at most the number of particles of ζ' strictly above x. -/
def MassTransportLE {N N' : ℕ} (ζ : Fin N → WithBot ℝ) (ζ' : Fin N' → WithBot ℝ) : Prop :=
  ∀ x : WithBot ℝ,
    (Finset.univ.filter (fun i : Fin N => x < ζ i)).card ≤
      (Finset.univ.filter (fun j : Fin N' => x < ζ' j)).card

/-- The append operator A_x: the configuration (ζ(1), ..., ζ(N), x) of N + 1 particles. -/
def append {N : ℕ} (x : WithBot ℝ) (ζ : Fin N → WithBot ℝ) : Fin (N + 1) → WithBot ℝ :=
  fun i => if h : i.val < N then ζ ⟨i.val, h⟩ else x

theorem main :
    (∀ (N N' : ℕ) (ζ : Fin N → WithBot ℝ) (ζ' : Fin N' → WithBot ℝ),
      (N ≤ N' ∧ MassTransportLE ζ ζ') ↔
        (N ≤ N' ∧ ∃ κ : Fin N → Fin N', Function.Injective κ ∧ ∀ i, ζ i ≤ ζ' (κ i))) ∧
    (∀ (N : ℕ) (ζ : Fin N → WithBot ℝ) (x : WithBot ℝ), MassTransportLE ζ (append x ζ)) ∧
    (∀ (N N' : ℕ) (ζ : Fin N → WithBot ℝ) (ζ' : Fin N' → WithBot ℝ) (x x' : WithBot ℝ),
      MassTransportLE ζ ζ' → x ≤ x' → MassTransportLE (append x ζ) (append x' ζ')) := by
  sorry

end OMA.S_arxiv_2008_09460
