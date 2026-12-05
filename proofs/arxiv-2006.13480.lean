import OMAStatements.S_arxiv_2006_13480
import Mathlib

-- Problem: Conjecture 5, class eps013
-- Two copies of K5 glued at the vertex 4 (9 vertices): connected, all degrees even, cycles of
-- lengths 3, 4, 5, no cycle of length 6 (kernel check over closed walks), so cycle lengths are
-- <= 5 or >= 7; no vertex has degree 2.

def G : SimpleGraph (Fin 9) := SimpleGraph.fromRel fun u v =>
  (u.val ≤ 4 ∧ v.val ≤ 4) ∨ (4 ≤ u.val ∧ 4 ≤ v.val)

instance : DecidableRel G.Adj := fun u v =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj _ u v).symm

open OMA.S_arxiv_2006_13480 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2006_13480.main) := by
  intro h
  have walk6 : ∀ a b : Fin 9, G.Adj a b → ∀ c : Fin 9, G.Adj b c → ∀ d : Fin 9, G.Adj c d →
      ∀ e : Fin 9, G.Adj d e → ∀ g : Fin 9, G.Adj e g → G.Adj g a →
      (a = c ∨ a = d ∨ a = e ∨ b = d ∨ b = e ∨ b = g ∨ c = e ∨ c = g ∨ d = g) := by
    decide +kernel
  have no6 : ¬ HasCycle G 6 := by
    rintro ⟨-, f, hf, hadj⟩
    rcases walk6 _ _ (hadj 0) _ (hadj 1) _ (hadj 2) _ (hadj 3) _ (hadj 4) (hadj 5) with
      h | h | h | h | h | h | h | h | h <;> exact absurd (hf h) (by decide)
  obtain ⟨v, hv⟩ := h 9 G (by norm_num)
    ⟨by decide, by decide, fun k hk => by
      have h6 : k ≠ 6 := by rintro rfl; exact no6 hk
      have h9 := Fintype.card_le_of_injective _ hk.2.choose_spec.1
      simp at h9
      have h3 := hk.1
      omega,
     ⟨4, ⟨by norm_num, ![0, 1, 2, 3], by decide, by decide⟩, rfl⟩,
     ⟨5, ⟨by norm_num, ![0, 1, 2, 3, 4], by decide, by decide⟩, rfl⟩,
     ⟨3, ⟨le_refl _, ![0, 1, 2], by decide, by decide⟩, rfl⟩⟩
  revert v
  decide
