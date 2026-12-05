import OMAStatements.S_mo_120922
/-!
The Cantor space `ℕ → Bool` is a counterexample. It is compact, so it is star compact with
`K = univ`; it is metrizable, hence Tychonoff, and its diagonal is closed in a metrizable space,
hence a `G_δ` set; and its cardinality is `2^ℵ₀`.
-/

namespace OMA.P_mo_120922
open OMA.S_mo_120922

theorem main_proof :
    ¬ ∀ (X : Type) [TopologicalSpace X] [T35Space X],
      StarCompact X → IsGδ (Set.diagonal X) → Cardinal.mk X < 2 ^ Cardinal.aleph0 := by
  intro h
  have hs : StarCompact (ℕ → Bool) := by
    intro 𝒰 _ hcov
    refine ⟨Set.univ, isCompact_univ, fun x => ?_⟩
    have hx : x ∈ ⋃₀ 𝒰 := hcov ▸ Set.mem_univ x
    obtain ⟨U, hU, hxU⟩ := hx
    exact ⟨U, hU, hxU, ⟨x, hxU, Set.mem_univ x⟩⟩
  have hd : IsGδ (Set.diagonal (ℕ → Bool)) := isClosed_diagonal.isGδ
  have hc := h (ℕ → Bool) hs hd
  aesop
end OMA.P_mo_120922

theorem OMA.solution : type_of% @OMA.S_mo_120922.main :=
  OMA.P_mo_120922.main_proof
