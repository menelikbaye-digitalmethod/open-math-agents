import Mathlib

/-!
# The proposed graph ℓᵖ norm fails for the union construction

Schemer1, “Generalization of ℓᵖ norm to graph theory”, MathOverflow 485328,
https://mathoverflow.net/questions/485328 (CC BY-SA 4.0). Formalization: AndrewG179.
The source writes an edge as the directed edge `e_{i,j}:v_i → v_j`, forms graph addition
by union (allowing overlap), then formally adds inverses and extends scalars. We retain
that directed-edge convention. A graph is represented by its finite set of ordered edges
in a common vertex universe; adding isolated vertices adds an edgeless graph, declared
zero in the source. Here `d_i` means total degree (incoming plus outgoing; loops count
twice). The single-edge obstruction at p = 1 is unaffected by using in- or out-degree
alone, since one endpoint still has nonzero degree. The displayed exponent `1/p`
requires p ≠ 0; no further p-range is stated. The free K-vector space on graph symbols
modulo `[G ∪ H] − [G] − [H]` presents precisely the formal addition of inverses and
scalar extension: linear maps out are exactly assignments respecting graph union as
addition. The theorem records the claimed norm extension, not a characterization of
balls for other graph norms.
-/
namespace OMA.S_mo_485328

abbrev Graph (V : Type) := Finset (V × V)

noncomputable def joinG {V : Type} (G H : Graph V) : Graph V := by
  classical
  exact G ∪ H

noncomputable def deg {V : Type} (G : Graph V) (v : V) : ℕ := by
  classical
  exact (G.filter (fun e => e.1 = v)).card + (G.filter (fun e => e.2 = v)).card

noncomputable def weight {V : Type} (p : ℝ) (G : Graph V) : ℝ :=
  ∑ e ∈ G, (((deg G e.1 : ℝ)^p + (deg G e.2 : ℝ)^p) ^ (1/p))

noncomputable def relations (K V : Type) [NormedField K] : Submodule K (Graph V →₀ K) := by
  classical
  exact Submodule.span K {z | ∃ G H : Graph V,
    z = Finsupp.single (joinG G H) 1 - Finsupp.single G 1 - Finsupp.single H 1}

abbrev GraphSpace (K V : Type) [NormedField K] := (Graph V →₀ K) ⧸ relations K V

noncomputable def gen (K : Type) [NormedField K] {V : Type} (G : Graph V) : GraphSpace K V :=
  (relations K V).mkQ (Finsupp.single G 1)

theorem main : ∀ (K V : Type) [NormedField K] [CharZero K] (p : ℝ), p ≠ 0 →
    ∃ N : Seminorm K (GraphSpace K V), (∀ z, N z = 0 → z = 0) ∧
      ∀ G : Graph V, N (gen K G) = weight p G := by sorry

end OMA.S_mo_485328
