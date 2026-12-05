import OMAStatements.S_mo_433837
import Mathlib

open OMA.S_mo_433837

private theorem gonality_exists (k K : Type) [Field k] [Field K] [Algebra k K]
    (h : FunctionField k K) : ∃ g, IsGonality k K g := by
  classical
  have ex : ∃ n : ℕ, ∃ t : RatFunc k →ₐ[k] K, mapDegree t = n ∧ 0 < n := by
    obtain ⟨t, ht⟩ := h
    exact ⟨_, t, rfl, ht⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun t ht => Nat.find_min' ex ⟨t, rfl, ht⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_433837.main := by
  intro k KX KY _ _ _ _ _ hx hy
  obtain ⟨gx, hgx⟩ := gonality_exists k KX hx
  obtain ⟨gy, hgy⟩ := gonality_exists k KY hy
  refine ⟨gx, gy, hgx, hgy, ?_⟩
  intro f hf
  obtain ⟨t, ht, hpos⟩ := hgy.1
  letI : Algebra KY KX := f.toRingHom.toAlgebra
  letI : Algebra (RatFunc k) KY := t.toRingHom.toAlgebra
  letI : Algebra (RatFunc k) KX := (f.comp t).toRingHom.toAlgebra
  haveI : IsScalarTower (RatFunc k) KY KX := IsScalarTower.of_algebraMap_eq' rfl
  have hm : mapDegree (f.comp t) = mapDegree f * gy := by
    rw [← ht]
    exact (Module.finrank_mul_finrank (RatFunc k) KY KX).symm.trans (Nat.mul_comm _ _)
  have hh := hgx.2 (f.comp t) (by rw [hm]; exact Nat.mul_pos hf hpos)
  rwa [hm] at hh
