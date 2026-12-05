import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R2
import Mathlib

/-! Counting colorings directly gives the four-class averaging bound. -/

-- Original proof by @jleguina.

open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R2.H2 := by
  classical
  intro B K w hw
  let G (f : B → Fin 4) (i : Fin 4) := B.filter fun x => ∃ hx : x ∈ B, f ⟨x, hx⟩ = i
  let good (f : B → Fin 4) (L : AffineSubspace ℝ ℝ²) := ∀ i, w L i ⊆ G f i
  let J (f : B → Fin 4) := K.filter (good f)
  let F (L : AffineSubspace ℝ ℝ²) := univ.filter fun f : B → Fin 4 => good f L
  have count (L : AffineSubspace ℝ ℝ²) (hL : L ∈ K) :
      Fintype.card (B → Fin 4) ≤ 4 ^ 16 * (F L).card := by
    let used (x : B) := ∃ i, (x : ℝ²) ∈ w L i
    let allowed (x : B) : Finset (Fin 4) := if h : used x then {h.choose} else univ
    have unique (x : B) (i j : Fin 4) (hi : (x : ℝ²) ∈ w L i) (hj : (x : ℝ²) ∈ w L j) :
        i = j := by
      by_contra hn
      exact disjoint_left.mp ((hw L hL).2 hn) hi hj
    have hF : F L = Fintype.piFinset allowed := by
      ext f
      simp only [F, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro hf x
        by_cases hx : used x
        · simpa [allowed, hx] using
            (mem_filter.mp (hf hx.choose hx.choose_spec)).2.choose_spec
        · simp [allowed, hx]
      · intro hf i x hx
        have hxB := ((hw L hL).1 i).1 hx
        let y : B := ⟨x, hxB⟩
        have hu : used y := ⟨i, hx⟩
        have hc : f y = hu.choose := by simpa [allowed, hu] using hf y
        exact mem_filter.mpr ⟨hxB, hxB, hc.trans (unique y _ _ hu.choose_spec hx)⟩
    let fixed := (univ : Finset B).filter used
    let free := (univ : Finset B).filter fun x => ¬ used x
    have hfixed : fixed.card ≤ 16 := by
      calc
        fixed.card ≤ ((univ : Finset (Fin 4)).biUnion (w L)).card := by
          apply card_le_card_of_injOn (fun x : B => (x : ℝ²))
          · intro x hx
            obtain ⟨i, hi⟩ := (mem_filter.mp hx).2
            exact mem_biUnion.mpr ⟨i, mem_univ i, hi⟩
          · exact Subtype.val_injective.injOn
        _ ≤ 16 := by
          simpa using card_biUnion_le_card_mul (univ : Finset (Fin 4)) (w L) 4
            (fun i _ => ((hw L hL).1 i).2)
    have partition : fixed.card + free.card = Fintype.card B := by
      simpa only [fixed, free, card_univ] using
        (card_filter_add_card_filter_not (s := (univ : Finset B)) used)
    have hfree : (F L).card = 4 ^ free.card := by
      rw [hF, Fintype.card_piFinset]
      calc
        _ = ∏ x : B, if used x then (1 : ℕ) else 4 := by
          apply prod_congr rfl
          intro x _
          by_cases hx : used x <;> simp [allowed, hx]
        _ = _ := by rw [prod_ite]; simp [free]
    rw [Fintype.card_fun, Fintype.card_fin, ← partition, pow_add, hfree]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hfixed)
  have swap : (∑ f : B → Fin 4, (J f).card) = ∑ L ∈ K, (F L).card := by
    simp only [J, F, card_filter]
    exact sum_comm
  have lower : Fintype.card (B → Fin 4) * K.card ≤ ∑ f : B → Fin 4, 4 ^ 16 * (J f).card := by
    calc
      _ = ∑ _L ∈ K, Fintype.card (B → Fin 4) := by simp [mul_comm]
      _ ≤ ∑ L ∈ K, 4 ^ 16 * (F L).card := sum_le_sum count
      _ = _ := by rw [← mul_sum, ← swap, mul_sum]
  obtain ⟨f, hf⟩ : ∃ f : B → Fin 4, K.card ≤ 4 ^ 16 * (J f).card := by
    by_contra! no
    have hu : (∑ f : B → Fin 4, 4 ^ 16 * (J f).card) < ∑ _f : B → Fin 4, K.card :=
      sum_lt_sum_of_nonempty univ_nonempty (fun f _ => no f)
    exact (not_lt_of_ge lower) (by simpa [mul_comm] using hu)
  refine ⟨G f, fun i => filter_subset _ _, ?_, J f, filter_subset _ _, hf, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨_, hxi, ei⟩ := mem_filter.mp hi
    obtain ⟨_, hxj, ej⟩ := mem_filter.mp hj
    exact hij (ei.symm.trans ej)
  · intro L hL
    exact (mem_filter.mp hL).2
