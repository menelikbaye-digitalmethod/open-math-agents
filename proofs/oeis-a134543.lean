import OMAStatements.S_oeis_a134543
import Mathlib

open OMA.S_oeis_a134543 Filter
open scoped Topology

private theorem triangular (m : ℕ) :
    ∑ t ∈ Finset.range m, ((t : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a134543.main := by
  intro j
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (2*j+1)] with n hn
  let k := n-j
  change ((j : ℝ) + 1) * ((j : ℝ) + 2) / 2 = (T n k : ℝ)
  have hm : mertens 1 = 1 := by simp [mertens]
  have he (i : ℕ) (hi : i ∈ Finset.Icc k n) : (n / i) = 1 := by
    have hi' := Finset.mem_Icc.mp hi
    have h1 : 1 ≤ n/i := (Nat.le_div_iff_mul_le (by dsimp [k] at hi'; omega)).2 (by omega)
    have h2 : n/i < 2 := (Nat.div_lt_iff_lt_mul (by dsimp [k] at hi'; omega)).2 (by dsimp [k] at hi'; omega)
    omega
  have H : T n k = ∑ i ∈ Finset.Icc k n, ((i : ℤ) + 1 - k) := by
    unfold T
    exact Finset.sum_congr rfl (fun i hi => by rw [he i hi, hm, mul_one])
  have H' : (∑ t ∈ Finset.range (j+1), ((t : ℤ)+1)) =
      ∑ i ∈ Finset.Icc k n, ((i : ℤ) + 1 - k) := by
    refine Finset.sum_bij (fun t _ => k+t) ?_ ?_ ?_ ?_
    · intro t ht
      have := Finset.mem_range.mp ht
      simp only [Finset.mem_Icc]
      dsimp [k]
      omega
    · intro t ht u hu h
      omega
    · intro i hi
      obtain ⟨hki,hin⟩ := Finset.mem_Icc.mp hi
      refine ⟨i-k, Finset.mem_range.mpr ?_, by omega⟩
      dsimp [k] at *
      omega
    · intro t ht
      push_cast
      ring
  rw [H, ← H']
  push_cast
  rw [triangular]
  push_cast
  ring