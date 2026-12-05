import FormalConjectures.ErdosProblems.«1026»
/-!
Erdos Problem 1026, lower bound. Suppose every monotone or antitone subsequence sum is below
`T = (1/√2 - ε)/√n * ∑ x`. For each `i` let `A i`, `B i` be the largest sums of increasing, decreasing
subsequences whose terms precede `i` and are below, above `x i`. The squares `[A i, A i + x i) × [B i, B i + x i)` are
disjoint and lie in `[0, T)²`, so `∑ x² ≤ T²`; Cauchy-Schwarz gives `∑ x ≤ √n T`, a contradiction.

Credit: the incumbent proof by @TheWaler. Reused from it: the weighted Erdos-Szekeres strategy, the extremal
sums A and B from one lemma applied to the sequence and its reverse order, extending an extremal set by
inserting an index, the disjoint rectangles in the box, the comparison of areas by Lebesgue measure,
Cauchy-Schwarz, and 1/√2 ≤ 1. New: the argument by contradiction (which replaces the maximum M and the case
n = 0), extremal sets that exclude i, and the real-valued measure computation.
-/

open Finset MeasureTheory

theorem OMA.solution : type_of% @Erdos1026.erdos_1026.variants.lower_bound := by
  refine fun ε e => .of_forall fun n x h p => ?_
  by_contra! H
  have t := H 0 ⟨∅, by simp [MonotoneOn]⟩
  set T := _ * ∑ i, x i with E
  have g (f : Fin n → ℝ) (d : ∀ I : Finset _, MonotoneOn f I → ∑ k ∈ I, x k ≤ T) :
      ∃ A : Fin n → ℝ, ∀ i, 0 ≤ A i ∧ A i + x i ≤ T ∧ ∀ j, i < j → f i < f j → A i + x i ≤ A j := by
    choose I a b using fun i ↦ Set.exists_max_image
      {I : Finset _ | MonotoneOn f I ∧ ∀ k ∈ I, k < i ∧ f k < f i} (∑ k ∈ ·, x k)
      (Set.toFinite _) ⟨∅, by simp [MonotoneOn]⟩
    have m i : MonotoneOn f ↑(insert i (I i)) := by grind [MonotoneOn, a i]
    have s i : ∑ k ∈ insert i (I i), x k = x i + ∑ k ∈ I i, x k := sum_insert (by grind)
    exact ⟨fun i => ∑ k ∈ I i, x k, fun i => ⟨sum_nonneg fun k _ => (p k).le,
      by linarith [d _ (m i), s i], fun j _ _ => by grind [b j _ ⟨m i, by grind⟩]⟩⟩
  obtain ⟨A, a⟩ := g x fun I m => (H _ ⟨I, .inl m, rfl⟩).le
  obtain ⟨B, b⟩ := g (-x ·) fun I m =>
    (H _ ⟨I, .inr (by simpa using m.neg), rfl⟩).le
  have F (a b c d : ℝ) : volume (Set.Ico a b ×ˢ Set.Ico c d) ≠ ⊤ := by
    simp [Measure.volume_eq_prod, ENNReal.mul_eq_top]
  have v := (measureReal_biUnion_finset (s := univ)
    (f := fun i => Set.Ico (A i) (A i + x i) ×ˢ Set.Ico (B i) (B i + x i))
    (fun i _ j _ q => Set.disjoint_left.2 fun y _ _ => by
      grind [h.ne q, a i, a j, b i, b j])
    (fun _ _ => by measurability) fun _ _ => F _ _ _ _).symm.trans_le
    (measureReal_mono (s₂ := Set.Ico 0 T ×ˢ Set.Ico 0 T) (fun y w => by
      simp at w ⊢
      grind) (F _ _ _ _))
  simp [Measure.volume_eq_prod, measureReal_prod_prod, fun i => (p i).le, t.le, ← sq] at v
  have c := Real.sum_mul_le_sqrt_mul_sqrt univ 1 x
  simp at c
  have r := Real.sqrt_nonneg n
  have k := div_le_of_le_mul₀ r t.le (c.trans (mul_comm T _ ▸
    mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨t.le, v⟩) r))
  have o : 1 / √2 ≤ 1 := div_le_self zero_le_one (Real.one_le_sqrt.2 one_le_two)
  rw [div_mul_comm] at E
  nlinarith [pos_of_mul_pos_right (E ▸ t) (div_nonneg (sum_nonneg fun i _ => (p i).le) r)]
