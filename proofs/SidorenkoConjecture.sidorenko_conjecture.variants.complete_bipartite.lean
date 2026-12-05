import FormalConjectures.Wikipedia.SidorenkoConjecture

/-! Sidorenko’s inequality for complete bipartite graphs, by two applications of the power mean. -/

open Finset SimpleGraph

theorem OMA.P {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (r : ℝ)
    (hr : 0 ≤ r) (k : ℕ) :
    ((∑ x, f x) / (r * Fintype.card X)) ^ k ≤ (∑ x, f x ^ k) / (r ^ k * Fintype.card X) := by
  simpa only [div_pow, ← sum_div, ← mul_sum, inv_mul_eq_div, div_div] using
    Real.pow_arith_mean_le_arith_mean_pow univ (fun _ => (Fintype.card X : ℝ)⁻¹) (f · / r) (by simp)
      (by simp) (fun x _ => div_nonneg (hf x) hr) k

theorem OMA.solution :
    type_of% @SidorenkoConjecture.sidorenko_conjecture.variants.complete_bipartite := by
  intro s t _ W _ _ _ G _
  have E := encard_edgeSet_completeBipartiteGraph (W₁ := Fin s) (W₂ := Fin t)
  simp [← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard] at E
  norm_cast at E
  classical
  let C (f : Fin s → W) := { w // ∀ i, G.Adj w (f i) }
  let c f := Fintype.card (C f)
  have count : homCount (completeBipartiteGraph (Fin s) (Fin t)) G = ∑ f, c f ^ t := by
    let e : (completeBipartiteGraph (Fin s) (Fin t) →g G) ≃ Σ f, Fin t → C f :=
      { toFun h := ⟨fun i => h (.inl i), fun j => ⟨h (.inr j), fun i => h.map_adj (by simp)⟩⟩
        invFun p := ⟨Sum.elim p.1 fun j => (p.2 j).1, by
          rintro (i | j) (a | b) h <;> simp_all [(p.2 _).2 _, ((p.2 _).2 _).symm]⟩
        left_inv h := by ext (_ | _) <;> rfl
        right_inv _ := rfl }
    simp [homCount, Fintype.card_congr e, c]
  have swap : ∑ f, (c f : ℝ) = ∑ w, (G.degree w : ℝ) ^ s := by
    norm_cast
    simpa [c, ← card_neighborSet_eq_degree] using
      Fintype.card_congr (α := Σ f, C f) (β := Σ w, Fin s → G.neighborSet w)
        ⟨fun p => ⟨p.2, fun i => ⟨_, p.2.2 i⟩⟩, fun p => ⟨fun i => (p.2 i).1, p.1, fun i => (p.2 i).2⟩,
          fun _ => rfl, fun _ => rfl⟩
  have hN : (0 : ℝ) ≤ Fintype.card W := by positivity
  simp only [homDensity, SidorenkoConjecture.homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset,
    ← sum_degrees_eq_twice_card_edges, count, E, pow_mul, Nat.cast_sum, Nat.cast_pow,
    Fintype.card_fin, Fintype.card_sum, sq]
  refine (pow_le_pow_left₀ (by positivity)
    ((P (fun w => (G.degree w : ℝ)) (fun _ => by positivity) _ hN s).trans_eq ?_) t).trans
    ((P (fun f => (c f : ℝ)) (fun _ => by positivity) _ hN t).trans_eq ?_)
  · rw [swap]; simp [mul_comm]
  · simp [pow_add, mul_comm]
