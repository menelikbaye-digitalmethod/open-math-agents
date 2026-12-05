import FormalConjectures.ErdosProblems.«1061»

/-!
# Frontier-reducer split of Erdos1061.erdos_1061 (template c)

H1 says the density S(x)/x of solutions to σ(a)+σ(b)=σ(a+b) converges (possibly to 0). H2 says the density is eventually bounded below by a positive constant (possibly oscillating). H1 allows limit 0, H2 allows no limit; together the limit L is at least c > 0 and S ~ L·x.
-/
namespace OMA.R_Erdos1061_erdos_1061_R1

open Filter Asymptotics Erdos1061


def H1 : Prop :=
  ∃ L : ℝ, Tendsto (fun x : ℝ => S x / x) atTop (nhds L)

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c ≤ S x / x

theorem main : H1 → H2 → type_of% @Erdos1061.erdos_1061 := by
  intro h1 h2
  obtain ⟨L, hL⟩ := h1
  obtain ⟨c, hc, hev⟩ := h2
  have hLc : c ≤ L := ge_of_tendsto hL hev
  have hL0 : 0 < L := lt_of_lt_of_le hc hLc
  refine ⟨L, hL0, ?_⟩
  have hx : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h3 := hL.div_const L
  rw [div_self hL0.ne'] at h3
  refine h3.congr' ?_
  filter_upwards [hx] with x hx0
  simp only [Pi.div_apply]
  rw [div_div, mul_comm]

end OMA.R_Erdos1061_erdos_1061_R1
