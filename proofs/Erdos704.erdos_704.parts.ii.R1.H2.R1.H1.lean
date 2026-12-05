import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1_H2_R1
import Mathlib

namespace E704Mono

noncomputable def pad (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => x i) 0)

theorem dist_pad (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    dist (pad n x) (pad n y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [pad]

end E704Mono

theorem OMA.solution : OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R1.H1 := by
  apply monotone_nat_of_le_succ
  intro n
  exact SimpleGraph.chromaticNumber_mono_of_hom
    ⟨E704Mono.pad n, fun {a b} h => by
      show dist (E704Mono.pad n a) (E704Mono.pad n b) = 1
      rw [E704Mono.dist_pad]; exact h⟩
