import FormalConjectures.ErdosProblems.«652»

/-! Following @Genbox and @jacklarmer, each pair of distances has at most two
preimages away from the centers. The centers supply a witness that the product
of the two distance sets is nonempty. -/
open Finset
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @Erdos652.erdos_652.variants.product := by
  let : DecidableEq ℝ² := Classical.decEq _
  let : DecidableEq ℝ := Classical.decEq _
  refine ⟨1 / 4, by norm_num, fun P p hp q hq hpq => ?_⟩
  let D (a : ℝ²) := (P.erase a).image (dist · a)
  have memD {a x} (hx : x ∈ P) (h : x ≠ a) : dist x a ∈ D a :=
    mem_image_of_mem _ (mem_erase.2 ⟨h, hx⟩)
  have pos : 0 < (D p ×ˢ D q).card :=
    card_pos.2 ⟨_, mk_mem_product (memD hq hpq.symm) (memD hp hpq)⟩
  have cnt := card_le_mul_card_image_of_maps_to (s := (P.erase p).erase q)
    (t := D p ×ˢ D q) (f := fun x => (dist x p, dist x q))
    (fun x hx => by simp only [mem_erase] at hx; exact mk_mem_product (memD hx.2.2 hx.2.1) (memD hx.2.2 hx.1))
    2 fun d _ => by
      by_contra h
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 (not_le.1 h)
      simp only [mem_filter, Prod.ext_iff] at ha hb hc
      exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
        finrank_euclideanSpace_fin hpq hab ha.2.1 hb.2.1 hc.2.1 ha.2.2 hb.2.2 hc.2.2).elim hac.symm hbc.symm
  rw [card_erase_of_mem (mem_erase.2 ⟨hpq.symm, hq⟩), card_erase_of_mem hp] at cnt
  have bound : P.card ≤ 4 * (D p ×ˢ D q).card := by omega
  rw [card_product] at bound
  change _ ≤ 4 * (distinctDistancesFrom P p * distinctDistancesFrom P q) at bound
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by norm_num), mul_comm _ (4 : ℝ)]
  exact_mod_cast bound
