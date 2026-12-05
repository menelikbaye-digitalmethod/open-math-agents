import Mathlib

/-!
The group-theoretic obstruction used in the question holds for every simple
group whose cardinality is not 2: it has no subgroup of index 2. Indeed,
every index-2 subgroup is normal, and a simple group has only the trivial
and whole normal subgroups. This applies in particular to A₅.

Source: https://mathoverflow.net/questions/219613
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_219613

theorem main : ∀ (G : Type) [Group G] [IsSimpleGroup G], Nat.card G ≠ 2 →
    ∀ H : Subgroup G, H.index ≠ 2 := by sorry

end OMA.S_mo_219613