import OMAStatements.S_oeis_a357196

open Finset OMA.S_oeis_a357196
namespace OMA.P_oeis_a357196

lemma alternating_iff (n : ℕ) (i j : Fin 6) (k l : Fin n) (h : k < l) :
    alternating (i,k) (i+1,k) (j,l) (j+1,l) ↔ i=j ∨ i=j+1 := by
  fin_cases i <;> fin_cases j <;>
    simp [alternating, between, before, h, not_lt_of_ge (le_of_lt h)]

lemma crossPairs_card (n : ℕ) : (crossPairs n).card = 12 * n.choose 2 := by
  have he : crossPairs n =
      ((univ : Finset (Fin 6 × Fin 6)).filter fun p => p.1=p.2 ∨ p.1=p.2+1) ×ˢ
      ((univ : Finset (Fin n)) ×ˢ univ).filter (fun p => p.1<p.2) := by
    ext c
    simp only [crossPairs, mem_filter, mem_univ, true_and, mem_product]
    by_cases h : c.2.1 < c.2.2
    · simp [h, alternating_iff n c.1.1 c.1.2 c.2.1 c.2.2 h, and_comm]
    · simp [h]
  rw [he, card_product, card_product_filter_lt]
  have hc : ((univ : Finset (Fin 6 × Fin 6)).filter fun p => p.1=p.2 ∨ p.1=p.2+1).card = 12 := by decide
  simp [hc]

lemma choose_two_rat (m : ℕ) : (m.choose 2 : ℚ) = (m:ℚ)*((m:ℚ)-1)/2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    rw [ih]
    ring


lemma cuts_card (n : ℕ) (h : simple n) (e : Label n) :
    (cuts n e).card = ((crossPairs n).filter (incident e)).card := by
  apply card_image_iff.mpr
  exact h.mono (filter_subset _ _)

lemma incidences (n : ℕ) :
    (∑ e : Label n, ((crossPairs n).filter (incident e)).card) = 2*(crossPairs n).card := by
  have hd := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset (Label n)))
    (t := crossPairs n) (r := fun e c => incident e c)
  change (∑ e : Label n, ((crossPairs n).filter (incident e)).card) =
    ∑ c ∈ crossPairs n, ((univ : Finset (Label n)).filter (fun e => incident e c)).card at hd
  rw [hd]
  have hc : ∀ c ∈ crossPairs n,
      ((univ : Finset (Label n)).filter (fun e => incident e c)).card = 2 := by
    intro c hc
    have hk : c.2.1 < c.2.2 := (mem_filter.mp hc).2.1
    have hn : (c.1.1,c.2.1) ≠ (c.1.2,c.2.2) := by
      intro hh
      exact (ne_of_lt hk) (congrArg Prod.snd hh)
    have he : ((univ : Finset (Label n)).filter (fun e => incident e c)) =
        {(c.1.1,c.2.1), (c.1.2,c.2.2)} := by
      apply Finset.ext
      intro e
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, incident, Finset.mem_insert, Finset.mem_singleton]
    simp [he, hn]
  calc
    _ = ∑ c ∈ crossPairs n, 2 := sum_congr rfl hc
    _ = _ := by simp [mul_comm]

lemma edges_count (n : ℕ) (h : simple n) : numEdges n = 12*n^2+6 := by
  simp only [numEdges, cuts_card n h, sum_add_distrib]
  rw [incidences, crossPairs_card]
  simp only [sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin]
  have hh := choose_two_rat n
  have hr : (6 + 6*n + (6*n + 2*(12*n.choose 2)) : ℚ) = 12*(n:ℚ)^2+6 := by
    nlinarith
  exact_mod_cast hr

lemma vertices_count (n : ℕ) (h : simple n) : numVertices n = 6*n^2+6 := by
  have hi : ((crossPairs n).image (intersection n)).card = (crossPairs n).card :=
    card_image_iff.mpr h
  rw [numVertices, hi, crossPairs_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hh := choose_two_rat n
  have hr : (6 + 6*n + 12*n.choose 2 : ℚ) = 6*(n:ℚ)^2+6 := by
    nlinarith
  exact_mod_cast hr

lemma result (n : ℕ) (h : simple n) : a n = 6*n^2+1 := by
  rw [a, edges_count n h, vertices_count n h]
  omega

end OMA.P_oeis_a357196

theorem OMA.solution : type_of% @OMA.S_oeis_a357196.main := by
  intro n h
  exact OMA.P_oeis_a357196.result n h
