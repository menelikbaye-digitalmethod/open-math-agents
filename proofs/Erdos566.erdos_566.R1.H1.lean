import OMAReductions.R_Erdos566_erdos_566_R1

/-!
# Step H1 of the reduction Erdos566.erdos_566.R1

Ordered pairs `a < b` of adjacent vertices inject into the edge set (via `s(a, b)`), both for the
induced graph on `S` and for `H`, so the edge-count hypothesis gives the pair-count hypothesis of H2.
H2 then gives `C₀`; for every isolate-free `H` its alternative (an injective homomorphism of `G`
into `C`, or an injective map of `H` into the complement of `C`) shows that `C₀` times the pair
count lies in the set defining `graphRamsey G H`, hence `graphRamsey G H ≤ C₀ * |E(H)|`.
-/

open SimpleGraph
open scoped Classical

namespace Erdos566Count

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

lemma pairs_le (p : ℕ) (G : SimpleGraph (Fin p)) (S : Finset (Fin p)) :
    ((S ×ˢ S).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)).card ≤
      (G.induce (S : Set (Fin p))).edgeSet.ncard := by
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective (f := (Subtype.val : S → Fin p)) Subtype.val_injective), ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun e : Fin p × Fin p => s(e.1, e.2))
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at he
    obtain ⟨⟨h1, h2⟩, -, hadj⟩ := he
    refine ⟨s(⟨e.1, h1⟩, ⟨e.2, h2⟩), ?_, ?_⟩
    · exact (SimpleGraph.mem_edgeSet _).mpr (by simpa using hadj)
    · simp
  · intro e he e' he' heq
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at he he'
    exact sym2_inj_of_lt he.2.1 he'.2.1 heq

end Erdos566Count

open Erdos566Count in
theorem OMA.solution : OMA.R_Erdos566_erdos_566_R1.H1 := by
  intro h2 p G hG
  obtain ⟨C₀, hC₀, hmain⟩ := h2 p G (fun S hS => (pairs_le p G S).trans (hG S hS))
  refine ⟨C₀, by exact_mod_cast hC₀, ?_⟩
  intro n H inst hdeg
  have neigh v := (H.degree_pos_iff_exists_adj v).1 (hdeg v)
  clear hdeg inst
  let m := (Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2).card
  have hr : graphRamsey G H ≤ C₀ * m := by
    apply Nat.sInf_le
    intro C
    rcases hmain n H neigh C with ⟨f, hf, adj⟩ | ⟨g, hg, adj⟩
    · exact Or.inl ⟨⟨⟨f, fun {u v} uv => adj u v uv⟩, hf⟩⟩
    · exact Or.inr ⟨⟨⟨g, fun {u v} uv => ⟨hg.ne uv.ne, adj u v uv⟩⟩, hg⟩⟩
  exact_mod_cast hr.trans (Nat.mul_le_mul_left C₀ (pairs_le_univ n H))
