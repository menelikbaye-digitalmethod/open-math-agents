import OMAStatements.S_mo_357904
import Mathlib
open OMA.S_mo_357904
open Filter
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_357904.main := by
  intro N hN a ha rec st n g hg
  have eqn (p : ℕ) (hp : Nat.Prime p) (hN' : ¬ p ∣ N) (m : ℕ) : a (p^m) = tracePower m (a p) := by
    induction m using Nat.twoStepInduction with
    | zero => simp [tracePower, ha]
    | one => simp [tracePower, Polynomial.Chebyshev.U_one] <;> ring
    | more m h0 h1 =>
      rw [rec p hp hN', h0, h1]
      simp only [tracePower, Nat.cast_add, Nat.cast_ofNat, Polynomial.Chebyshev.U_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Nat.cast_one]
      ring
  have h := st (fun x => g (tracePower n x)) (hg.comp ((Polynomial.Chebyshev.U ℝ n).continuous.comp (continuous_id.div_const 2)))
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro X
  change avg N X (fun p => g (tracePower n (a p))) = avg N X (fun p => g (a (p^n)))
  unfold avg
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨_, hprime, hgood⟩ := Finset.mem_filter.mp hp
  exact congrArg g (eqn p hprime hgood n).symm
