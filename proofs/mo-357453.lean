import OMAStatements.S_mo_357453
import Mathlib

open OMA.S_mo_357453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma mo357453_dihedral : NonAbelian (DihedralGroup 4) ∧ PropP (DihedralGroup 4) := by
  unfold NonAbelian PropP
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma mo357453_quaternion :
    NonAbelian (QuaternionGroup 2) ∧ PropP (QuaternionGroup 2) := by
  unfold NonAbelian PropP
  decide +kernel

lemma mo357453_perm (n : ℕ) (hn : 5 ≤ n) : ¬ PropP (Equiv.Perm (Fin n)) := by
  intro h
  let φ : Equiv.Perm (Fin 5) →* Equiv.Perm (Fin n) :=
    Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb hn)
  have hinj : Function.Injective φ := by
    apply Equiv.Perm.viaEmbeddingHom_injective
  have key : ∀ a b : Equiv.Perm (Fin 5), φ a * φ b = φ b * φ a ↔ a * b = b * a := by
    intro a b
    rw [← map_mul, ← map_mul]
    exact hinj.eq_iff
  have hzx : (Equiv.swap (1 : Fin 5) 4 * Equiv.swap 0 1) ≠
      Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 4 := by decide
  have hwy : (Equiv.swap (3 : Fin 5) 4 * Equiv.swap 2 3) ≠
      Equiv.swap (2 : Fin 5) 3 * Equiv.swap 3 4 := by decide
  have hyx : (Equiv.swap (2 : Fin 5) 3 * Equiv.swap 0 1) =
      Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3 := by decide
  have hzy : (Equiv.swap (1 : Fin 5) 4 * Equiv.swap 2 3) =
      Equiv.swap (2 : Fin 5) 3 * Equiv.swap 1 4 := by decide
  have H := h (φ (Equiv.swap 0 1)) (φ (Equiv.swap 2 3))
    ⟨φ (Equiv.swap 1 4), mt (key _ _).1 hzx⟩
    ⟨φ (Equiv.swap 3 4), mt (key _ _).1 hwy⟩
    ((key _ _).2 hyx) (φ (Equiv.swap 1 4))
  exact hzx ((key _ _).1 (H.1 ((key _ _).2 hzy)))

theorem OMA.solution : type_of% @OMA.S_mo_357453.main := by
  exact ⟨mo357453_dihedral, mo357453_quaternion, mo357453_perm⟩
