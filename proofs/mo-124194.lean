import OMAStatements.S_mo_124194
import Mathlib

/-!
The claim fails for `M = 3`. Take `G = C₅ + K₁` on `Fin 6`: the 5-cycle `0-1-2-3-4-0` and the
isolated vertex `5`. Its independence number is `3 ≤ M`.

* `G` has no triangle, so the clique `K` (of size `m + 1`) forces `m = 1`.
* For `m = 1`, `I = ∅` and `K` is an edge. The other two vertices of the cycle that are not
  adjacent to each other, together with `5`, form an independent set of size `3 > M - m = 2`
  that avoids `K`.
-/

namespace OMA.P124194

open OMA.S_mo_124194

/-- The adjacency relation of the 5-cycle `0-1-2-3-4-0` (before symmetrising). -/
def r (i j : Fin 6) : Prop := i.val < 5 ∧ j.val = (i.val + 1) % 5

instance : DecidableRel r := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The 5-cycle on `0, …, 4` plus the isolated vertex `5`. -/
def G : SimpleGraph (Fin 6) := SimpleGraph.fromRel r

instance : DecidableRel G.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ (r a b ∨ r b a)) (SimpleGraph.fromRel_adj r a b).symm

lemma alpha_le : ∀ S : Finset (Fin 6), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → S.card ≤ 3 := by
  decide

lemma no_tri : ∀ a b c : Fin 6, G.Adj a b → G.Adj b c → G.Adj a c → False := by
  decide

lemma escape : ∀ a b : Fin 6, G.Adj a b → ∃ S : Finset (Fin 6), Disjoint S {a, b} ∧
    (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧ S.card = 3 := by
  decide

end OMA.P124194

open OMA.S_mo_124194 OMA.P124194 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124194.main) := by
  intro h
  obtain ⟨m, hm1, hm3, I, K, hIK, hIc, hKc, hI, hK, hS⟩ :=
    h 3 (by norm_num) G (fun S hS => alpha_le S hS)
  rcases Nat.lt_or_ge 1 m with hm | hm
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < K.card)
    exact no_tri a b c (hK a ha b hb hab) (hK b hb c hc hbc) (hK a ha c hc hac)
  · obtain rfl : m = 1 := by omega
    have hI0 : I = ∅ := Finset.card_eq_zero.mp hIc
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hKc
    obtain ⟨S, hSd, hSi, hSc⟩ := escape a b (hK a (by simp) b (by simp) hab)
    have := hS S (by rw [hI0, Finset.empty_union]; exact hSd) hSi
    omega
