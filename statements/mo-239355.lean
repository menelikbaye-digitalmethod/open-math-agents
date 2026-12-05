import Mathlib

/-!
# Finite quotient chains and the index of stabilization

Source: https://mathoverflow.net/questions/239355/pro-v-topology-on-a-free-group
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We isolate the finite-chain argument in the question, encoding
quotient relations as sets of pairs. A descending chain of finite
sets eventually stabilizes. Even on a two-element state set, a
descending chain of equivalence relations can first change after
any prescribed index. Thus a bound on the number of states alone,
without a structural condition on the filtration, gives no index bound.
-/

namespace OMA.S_mo_239355

theorem main :
    (∀ {X : Type} (R : ℕ → Finset X), Antitone R →
      ∃ i : ℕ, ∀ j ≥ i, R j = R i) ∧
    (∀ k : ℕ, ∃ R : ℕ → Finset (Fin 2 × Fin 2),
      Antitone R ∧ (∀ n, Equivalence (fun x y => (x,y) ∈ R n)) ∧
      (∀ j ≤ k, R j = Finset.univ) ∧ R (k+1) ≠ Finset.univ) := by
  sorry

end OMA.S_mo_239355