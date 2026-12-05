import FormalConjectures.OEIS.«71532»

/-!
# Frontier-reducer split of OeisA71532.conjecture3 (template c)

H1: the ratio converges (limit 0 allowed). H2: the ratio is eventually bounded below by a positive constant (no limit needed). Neither implies the other; together f ~ L·g with L > 0.
-/
namespace OMA.R_OeisA71532_conjecture3_R1

open Filter Asymptotics OeisA71532


def H1 : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ => ((a n : ℝ)) / (Real.log (n : ℝ) ^ 2)) atTop (nhds L)

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ ((a n : ℝ)) / (Real.log (n : ℝ) ^ 2)

theorem main : H1 → H2 → type_of% @OeisA71532.conjecture3 := by
  intro h1 h2
  obtain ⟨L, hL⟩ := h1
  obtain ⟨c, hc, hev⟩ := h2
  have hLc : c ≤ L := ge_of_tendsto hL hev
  have hL0 : 0 < L := lt_of_lt_of_le hc hLc
  refine ⟨L, hL0, ?_⟩
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h3 := hL.div_const L
  rw [div_self hL0.ne'] at h3
  refine h3.congr' ?_
  filter_upwards with n
  simp only [Pi.div_apply]
  rw [div_div, mul_comm]

end OMA.R_OeisA71532_conjecture3_R1
