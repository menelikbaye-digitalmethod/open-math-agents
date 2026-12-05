import OMAStatements.S_mo_383913

/-!
# Counting edge and triangle configurations by their inventory

Source: https://mathoverflow.net/questions/383913
Credit: @pq321
-/

namespace ClusterConfigurations
open OMA.S_mo_383913

private lemma expansion (n m t : ℕ) :
    inventory n m t = ∑ u : EdgeSlots n m, ∑ v : TriangleSlots n t,
      AddMonoidAlgebra.single (tally u v) 1 := by
  classical
  unfold inventory
  rw [Fintype.sum_pow, Fintype.sum_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp [tally, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single]

private lemma supported {n m t : ℕ} (s : State n) :
    s ∈ (inventory n m t).coeff.support ↔
      ∃ (u : EdgeSlots n m) (v : TriangleSlots n t), tally u v = s := by
  classical
  rw [Finsupp.mem_support_iff, expansion]
  simp [Finsupp.single_apply]

private lemma total {n : ℕ} (m t : ℕ) (a b : V n → ℕ) (score : Edges n → ℕ) :
    coeffTotal m t a b score = slotTotal m t a b score := by
  classical
  let f : State n → ℕ →+ ℕ := fun s =>
    { toFun := fun c => c * weighted a b score s
      map_zero' := zero_mul _
      map_add' := fun _ _ => add_mul .. }
  let L := (Finsupp.liftAddHom f).comp
    (AddMonoidAlgebra.coeffAddEquiv (R := ℕ) (M := State n)).toAddMonoidHom
  change L (inventory n m t) = _
  rw [expansion]
  simp only [map_sum]
  unfold slotTotal
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  change Finsupp.liftAddHom f (Finsupp.single (tally u v) 1) = _
  rw [Finsupp.liftAddHom_apply_single]
  exact one_mul _

theorem result : type_of% @OMA.S_mo_383913.main := by
  classical
  intro n m t a b
  refine ⟨?_, total m t a b, ?_⟩
  · intro flag g
    unfold graphs
    constructor
    · intro h
      obtain ⟨⟨a', b', g'⟩, hs, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hmem, ha, hb, hg, ht⟩ := Finset.mem_filter.mp hs
      change a' = a at ha
      change b' = b at hb
      cases ha
      cases hb
      exact ⟨(supported _).mp hmem, hg, ht⟩
    · rintro ⟨hs, hg, ht⟩
      exact Finset.mem_image.mpr ⟨(a,b,g), Finset.mem_filter.mpr
        ⟨(supported _).mpr hs, rfl, rfl, hg, ht⟩, rfl⟩
  · intro i _
    rw [total, total]

end ClusterConfigurations

theorem OMA.solution : type_of% @OMA.S_mo_383913.main :=
  ClusterConfigurations.result
