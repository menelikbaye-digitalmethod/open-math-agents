import Mathlib

/-!
# A suboptimal locally optimal switch setting for a random walk

Source: https://mathoverflow.net/questions/50572
Credit: @harryxo

The question asks whether a local optimum can fail to be a global optimum
when directing the switches of a random walk toward an absorbing target.

Formalization notes

* A finite directed graph lists each vertex's out-neighbors and assigns
  nonnegative outgoing weights summing to one. The target is absorbing.
  A switch has exactly two distinct choices, labeled by Booleans.
* A stationary policy gives the probability of taking the second edge at
  each switch. A unilateral change affects only the policy at one switch.
* The objective is the probability of reaching the target from the fixed
  start. Finite-horizon probabilities obey the one-step recursion, and their
  supremum is the probability of eventually reaching the target.
* Each vertex is reachable from the start and can reach the target in the
  underlying graph, as permitted in the question's connectivity note.
-/

namespace OMA.S_mo_50572

structure SwitchGraph (V : Type) [Fintype V] [DecidableEq V] where
  edges : V → Finset V
  weights : V → V → ℝ
  switches : Finset V
  next : V → Bool → V
  target : V
  weights_nonneg : ∀ x y, 0 ≤ weights x y
  weights_zero : ∀ x y, y ∉ edges x → weights x y = 0
  weights_sum : ∀ x, ∑ y, weights x y = 1
  target_edges : edges target = {target}
  target_not_switch : target ∉ switches
  switch_edges : ∀ x ∈ switches,
    next x false ≠ next x true ∧ edges x = {next x false, next x true}

abbrev Policy (V : Type) := V → Set.Icc (0 : ℝ) 1

noncomputable def hitWithin {V : Type} [Fintype V] [DecidableEq V]
    (G : SwitchGraph V) (p : Policy V) : ℕ → V → ℝ
  | 0, x => if x = G.target then 1 else 0
  | n + 1, x =>
      if x = G.target then 1
      else if x ∈ G.switches then
        (1 - (p x : ℝ)) * hitWithin G p n (G.next x false) +
          (p x : ℝ) * hitWithin G p n (G.next x true)
      else ∑ y, G.weights x y * hitWithin G p n y

noncomputable def reach {V : Type} [Fintype V] [DecidableEq V]
    (G : SwitchGraph V) (p : Policy V) (s : V) : ℝ :=
  ⨆ n : ℕ, hitWithin G p n s

theorem main :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SwitchGraph V) (s : V),
      (∀ x, Relation.ReflTransGen (fun a b => b ∈ G.edges a) s x ∧
        Relation.ReflTransGen (fun a b => b ∈ G.edges a) x G.target) ∧
      ∃ p q : Policy V,
        (∀ x ∈ G.switches, ∀ p' : Policy V,
          (∀ y ∈ G.switches, y ≠ x → p' y = p y) → reach G p' s ≤ reach G p s) ∧
        reach G p s < reach G q s := by
  sorry

end OMA.S_mo_50572
