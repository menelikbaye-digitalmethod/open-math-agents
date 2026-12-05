import OMAReductions.R_Homogeneous_homogeneousSpace_exists_surjective_R1
-- Credit: @LordMike (first proof)

/-!
The metrizable case. The empty space is its own homogeneous preimage. Otherwise the
Hausdorff-Alexandroff theorem maps the Cantor space onto X, and the Cantor space is
homogeneous by flipping the coordinates where two points differ.
-/

theorem OMA.solution : OMA.R_Homogeneous_homogeneousSpace_exists_surjective_R1.H1 := by
  intro X t h3 h4 h5
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨Empty, inferInstance, inferInstance, inferInstance, ⟨fun x => x.elim⟩,
      Empty.elim, continuous_of_discreteTopology, isEmptyElim⟩
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨f, hf, hs⟩ := exists_nat_bool_continuous_surjective_of_compact X
  refine ⟨ℕ → Bool, inferInstance, inferInstance, inferInstance, ⟨fun x y => ?_⟩, f, hf, hs⟩
  let g : (ℕ → Bool) → (ℕ → Bool) := fun z i => xor (z i) (xor (x i) (y i))
  have hg : Continuous g := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun b : Bool => xor b (xor (x i) (y i)))).comp
      (continuous_apply i)
  have hinv : Function.Involutive g := fun z => funext fun i => by
    simp only [g]; cases z i <;> cases x i <;> cases y i <;> rfl
  exact ⟨⟨hinv.toPerm g, hg, hg⟩, funext fun i => by
    change xor (x i) (xor (x i) (y i)) = y i; cases x i <;> cases y i <;> rfl⟩
