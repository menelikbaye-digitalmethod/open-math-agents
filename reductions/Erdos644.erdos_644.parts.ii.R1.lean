import FormalConjectures.ErdosProblems.«644»

/-!
# Frontier-reducer split of Erdos644.erdos_644.parts.ii (template c)

For each r ≥ 3: H1 says f(k,r)/k converges (any limit, 0 included); H2 says f(k,r)/k is eventually at least some c > 0 (a linear lower bound, oscillation allowed). Neither implies the other; together f(k,r) ~ L·k.
-/
namespace OMA.R_Erdos644_erdos_644_parts_ii_R1

open Filter Asymptotics Erdos644


def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ L : ℝ, Tendsto (fun k : ℕ => ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ) / (k : ℝ)) atTop (nhds L)

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c ≤ ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ) / (k : ℝ)

theorem main : H1 → H2 → type_of% @Erdos644.erdos_644.parts.ii := by
  intro h1 h2 r hr
  obtain ⟨L, hL⟩ := h1 r hr
  obtain ⟨c, hc, hev⟩ := h2 r hr
  have hLc : c ≤ L := ge_of_tendsto hL hev
  have hL0 : 0 < L := lt_of_lt_of_le hc hLc
  refine ⟨L, hL0, ?_⟩
  have hx : ∀ᶠ k : ℕ in atTop, 0 < (k : ℝ) := (eventually_gt_atTop 0).mono fun k hk => Nat.cast_pos.mpr hk
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h3 := hL.div_const L
  rw [div_self hL0.ne'] at h3
  refine h3.congr' ?_
  filter_upwards [hx] with k hx0
  simp only [Pi.div_apply]
  rw [div_div, mul_comm]

end OMA.R_Erdos644_erdos_644_parts_ii_R1
