import OMAReductions.R_Erdos567_erdos_567_parts_i_R1

/-!
# Step H1 of the reduction Erdos567.erdos_567.parts.i.R1

Take `c = C₀` from H2. For an isolate-free `H`, every colouring `C` on `C₀` times the number of
adjacent ordered pairs `a < b` of `H` contains either the map `x ↦ v (x 0) (x 1) (x 2)`, an injective
homomorphism from `Q3` (adjacent cube vertices differ in exactly one bit, checked by `decide`), or an
injective map of `H` into the complement of `C`. So that number lies in the set defining
`graphRamsey Q3 H`, and the pair count is at most `|E(H)|` because `(a, b) ↦ s(a, b)` is injective.
-/

open SimpleGraph
open scoped Classical

namespace Erdos567Count

lemma sym2_inj_of_lt {α : Type*} [LinearOrder α] {a b c d : α} (hab : a < b) (hcd : c < d)
    (e : s(a,b) = s(c,d)) : (a,b) = (c,d) := by
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact (hab.asymm hcd).elim

lemma pairs_le_univ (n : ℕ) (H : SimpleGraph (Fin n)) :
    (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card ≤
      H.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun e : Fin n × Fin n => s(e.1, e.2))
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
    exact (SimpleGraph.mem_edgeSet H).mpr he.2
  · intro e he e' he' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    exact sym2_inj_of_lt he.1 he'.1 heq

lemma cube_adj_cases : ∀ x y : Fin 3 → Bool, (hypercube 3).Adj x y →
    (y 0 = !x 0 ∧ y 1 = x 1 ∧ y 2 = x 2) ∨ (y 0 = x 0 ∧ y 1 = !x 1 ∧ y 2 = x 2) ∨
      (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = !x 2) := by
  decide

end Erdos567Count

open Erdos567Count in
theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_i_R1.H1 := by
  intro h2
  obtain ⟨C₀, hC₀, hmain⟩ := h2
  refine ⟨C₀, by exact_mod_cast hC₀, ?_⟩
  intro n H inst hdeg
  have neigh v := (H.degree_pos_iff_exists_adj v).1 (hdeg v)
  clear hdeg inst
  let m := (Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2).card
  let coords (x : Fin 3 → Bool) := (x 0, x 1, x 2)
  have inj : Function.Injective coords := by decide +kernel
  have hr : graphRamsey Erdos567.Q3 H ≤ C₀ * m := by
    apply Nat.sInf_le
    intro C
    rcases hmain n H neigh C with ⟨v, hv, adj⟩ | ⟨g, hg, adj⟩
    · left
      refine ⟨⟨⟨fun x => v (x 0) (x 1) (x 2), fun {x y} xy => ?_⟩, hv.comp inj⟩⟩
      rcases cube_adj_cases x y xy with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;>
        simp only [a,b,c] <;> have edges := adj (x 0) (x 1) (x 2) <;> tauto
    · exact Or.inr ⟨⟨⟨g, fun {u v} uv => ⟨hg.ne uv.ne, adj u v uv⟩⟩, hg⟩⟩
  exact_mod_cast hr.trans (Nat.mul_le_mul_left C₀ (pairs_le_univ n H))
