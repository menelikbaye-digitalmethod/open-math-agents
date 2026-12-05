import OMAStatements.S_mo_508665
import Mathlib
open OMA.S_mo_508665
namespace Counter
def a : K := ((0, 1), 0)
def d : K := (0, (1, 0))
def A : Matrix (Fin 2) (Fin 2) K := !![a, 0; 0, e]
def B : Matrix (Fin 2) (Fin 2) K := !![e, -d; e, d]
theorem comm (x y : K) : m x y = m y x := by
  ext <;> simp [m, f, t] <;> ring
theorem dist (x y z : K) : m x (y + z) = m x y + m x z := by
  ext <;> simp [m, f, t] <;> ring
theorem unit (x : K) : m e x = x := by
  ext <;> simp [m, e, f, t]
theorem zero (x : K) : m 0 x = 0 := by
  ext <;> simp [m, f, t]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodiv : ∀ x y : K, m x y = 0 → x = 0 ∨ y = 0 := by
  decide +kernel
theorem bij (x : K) (hx : x ≠ 0) : Function.Bijective (m x) := by
  apply (Finite.injective_iff_bijective).mp
  intro y z h
  have hh := dist x (y-z) z
  rw [sub_add_cancel, h] at hh
  exact sub_eq_zero.mp ((nodiv _ _ (by simpa using hh.symm)).resolve_left hx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dbl : ∀ x y : K, x + x = y + y → x = y := by decide +kernel
theorem injA : Function.Bijective (act m A) := by
  apply Finite.injective_iff_bijective.mp
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [act, A, Fin.sum_univ_two, zero, unit] at h0 h1
  funext i
  fin_cases i
  · exact (bij a (by decide)).1 h0
  · exact h1
theorem negd (x : K) : m (-d) x = -m d x := by
  ext <;> simp [m, d, f, t] <;> ring
theorem injB : Function.Bijective (act m B) := by
  apply Finite.injective_iff_bijective.mp
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [act, B, Fin.sum_univ_two, unit] at h0 h1
  simp only [negd] at h0
  have hh : m d (v 1) + m d (v 1) = m d (w 1) + m d (w 1) := by
    abel_nf at *
    grind
  have h' := (bij d (by decide)).1 (dbl _ _ hh)
  rw [h'] at h1
  funext i
  fin_cases i
  · exact add_right_cancel h1
  · exact h'
end Counter
open Counter in
theorem OMA.solution : type_of% @OMA.S_mo_508665.main := by
  refine ⟨⟨by decide, unit, comm, dist, bij⟩, A, B, injA, injB, ?_⟩
  intro hAB
  let v : Fin 2 → K := ![-m d d, d]
  have bad : act m (prodM m A B) v = act m (prodM m A B) 0 := by
    funext i
    fin_cases i <;> decide
  have eq := congrFun (hAB.1 bad) 1
  exact (show d ≠ 0 by decide) eq
