import OMAStatements.S_arxiv_2610_30139
import Mathlib

open scoped BigOperators

theorem OMA.swapL {P E : Type} [Fintype P] [Fintype E] [DecidableEq E]
    (roads : P → Finset E) (x : P → ℝ) (c : E → ℝ) :
    ∑ e, c e * (∑ p ∈ Finset.univ.filter (fun p => e ∈ roads p), x p)
      = ∑ p, x p * (∑ e ∈ roads p, c e) := by
  have h1 : ∀ p, x p * (∑ e ∈ roads p, c e) = ∑ e, if e ∈ roads p then c e * x p else 0 := by
    intro p
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  simp_rw [h1, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30139.main := by
  intro P E K V _ _ _ _ _ commodity roads transit d W f c C hC hc x hx
  have hC0 : C ≠ 0 := ne_of_gt hC
  have hload : ∀ e, 0 ≤ OMA.S_arxiv_2610_30139.edgeLoad roads x e := by
    intro e
    exact Finset.sum_nonneg (fun p _ => hx.1 p)
  have hcost : (∑ e, c e * (OMA.S_arxiv_2610_30139.edgeLoad roads x e / C))
      + ∑ p, x p * (∑ v ∈ transit p, f v)
      = ∑ p, x p * ((∑ e ∈ roads p, c e) / C + ∑ v ∈ transit p, f v) := by
    have h2 : (∑ e, c e * (OMA.S_arxiv_2610_30139.edgeLoad roads x e / C))
        = (∑ p, x p * (∑ e ∈ roads p, c e)) / C := by
      rw [← OMA.swapL roads x c, Finset.sum_div]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      unfold OMA.S_arxiv_2610_30139.edgeLoad
      ring
    rw [h2, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    ring
  refine ⟨fun e => ⟨div_nonneg (hload e) hC.le, ?_⟩, hcost, ?_⟩
  · field_simp
  · intro y hy
    show _ ≤ (∑ e, c e * y e) + ∑ p, x p * (∑ v ∈ transit p, f v)
    rw [← hcost]
    apply add_le_add_left
    apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left _ (hc e)
    rw [div_le_iff₀ hC, mul_comm]
    exact hy e
