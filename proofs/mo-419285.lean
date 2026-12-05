import OMAStatements.S_mo_419285
import Mathlib

open OMA.S_mo_419285

theorem OMA.solution : type_of% @OMA.S_mo_419285.main := by
  intro F _ _ Vec Spinor _ _ _ _ n B φ
  dsimp only
  set V : Vec := ∑ i : Fin n, B.inner (B.cliff (B.e i) (B.dirac φ)) φ • B.e i
  have hV : ∀ X : Vec, B.g V X = B.inner (B.cliff X (B.dirac φ)) φ := by
    intro X
    calc B.g V X
        = ∑ i : Fin n, B.inner (B.cliff (B.e i) (B.dirac φ)) φ * B.g (B.e i) X := by
            simp [V, map_sum, LinearMap.sum_apply, smul_eq_mul]
      _ = ∑ i : Fin n, B.g (B.e i) X * B.inner (B.cliff (B.e i) (B.dirac φ)) φ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = B.inner (B.cliff (∑ i : Fin n, B.g (B.e i) X • B.e i) (B.dirac φ)) φ := by
            simp [map_sum, LinearMap.sum_apply, smul_eq_mul]
      _ = B.inner (B.cliff X (B.dirac φ)) φ := by
            rw [← B.e_decomp X]
  refine ⟨hV, ?_⟩
  have hterm : ∀ i : Fin n,
      B.g (B.lc (B.e i) V) (B.e i) =
        B.inner (B.cliff (B.e i) (B.spinConn (B.e i) (B.dirac φ))) φ -
        B.inner (B.dirac φ) (B.cliff (B.e i) (B.spinConn (B.e i) φ)) := by
    intro i
    have h1 := B.lc_metric (B.e i) V (B.e i)
    rw [hV (B.e i), hV (B.lc (B.e i) (B.e i))] at h1
    have h2 := B.spinConn_metric (B.e i) (B.cliff (B.e i) (B.dirac φ)) φ
    rw [B.spinConn_cliff, map_add, LinearMap.add_apply] at h2
    have h3 := B.cliff_skew (B.e i) (B.dirac φ) (B.spinConn (B.e i) φ)
    have h4 : B.g (B.lc (B.e i) V) (B.e i) =
        B.deriv (B.e i) (B.inner (B.cliff (B.e i) (B.dirac φ)) φ) -
        B.inner (B.cliff (B.lc (B.e i) (B.e i)) (B.dirac φ)) φ :=
      eq_sub_of_add_eq h1.symm
    rw [h4, h2, h3]
    ring
  symm
  calc B.div V
      = ∑ i : Fin n, B.g (B.lc (B.e i) V) (B.e i) := rfl
    _ = ∑ i : Fin n,
          (B.inner (B.cliff (B.e i) (B.spinConn (B.e i) (B.dirac φ))) φ -
           B.inner (B.dirac φ) (B.cliff (B.e i) (B.spinConn (B.e i) φ))) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ i : Fin n, B.inner (B.cliff (B.e i) (B.spinConn (B.e i) (B.dirac φ))) φ) -
        (∑ i : Fin n, B.inner (B.dirac φ) (B.cliff (B.e i) (B.spinConn (B.e i) φ))) :=
        Finset.sum_sub_distrib _ _
    _ = B.inner (∑ i : Fin n, B.cliff (B.e i) (B.spinConn (B.e i) (B.dirac φ))) φ -
        B.inner (B.dirac φ) (∑ i : Fin n, B.cliff (B.e i) (B.spinConn (B.e i) φ)) := by
        simp only [map_sum, LinearMap.sum_apply]
    _ = B.inner (B.dirac (B.dirac φ)) φ - B.inner (B.dirac φ) (B.dirac φ) := rfl
