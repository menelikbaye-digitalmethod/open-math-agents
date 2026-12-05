import OMAReductions.R_oeis_a303393_R1_H2_R1
import Mathlib

namespace Tri303

theorem ordered {m u v : ℕ} (he : 4*m+1 = u^2+v^2) (hle : v ≤ u) :
    ∃ x y : ℕ, m = x*(x+1)/2 + y*(y+1)/2 := by
  have hp : u%2 + v%2 = 1 := by
    have h : (4*m+1)%2 = 1 := by omega
    rw [he, Nat.add_mod, Nat.pow_mod u, Nat.pow_mod v] at h
    rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> simp_all
  let x := (u+v)/2
  let y := (u-v)/2
  have hx : u+v = 2*x+1 := by dsimp [x]; omega
  have hy : u-v = 2*y+1 := by dsimp [y]; omega
  have he₁ : u = x+y+1 := by omega
  have he₂ : x = y+v := by omega
  have hxd := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one x)
  have hyd := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one y)
  refine ⟨x,y,?_⟩
  rw [he₁, he₂] at he
  rw [he₂] at hxd ⊢
  nlinarith

theorem fromNorm (m : ℕ) (huv : ∃ u v : ℕ, 4*m+1 = u^2+v^2) :
    ∃ x y : ℕ, m = x*(x+1)/2 + y*(y+1)/2 := by
  obtain ⟨u,v,h⟩ := huv
  rcases le_total v u with hv | hu
  · exact ordered h hv
  · exact ordered (h.trans (Nat.add_comm _ _)) hu

end Tri303

theorem OMA.solution : OMA.R_oeis_a303393_R1_H2_R1.H1 := Tri303.fromNorm