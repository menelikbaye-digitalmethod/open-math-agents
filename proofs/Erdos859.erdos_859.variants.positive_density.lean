import FormalConjectures.ErdosProblems.«859»

/-!
Write `t !` for the period and `S` for the divisor sum set. For positive indices, membership in `S` is
`t !`-periodic, so the counting function `N` satisfies `N (t ! + n + 1) = N (n + 1) + t ! * c` with
`c = (N (t ! + 1) - N 1) / t !`. Hence `g n = ‖N (n + 1) - (n + 1) * c‖` is periodic, so it takes finitely many
values and is bounded by some `M`. The partial density at `n + 1` is therefore within `M / (n + 1)` of `c`, and
`c > 0` because `t ! ∈ S`. Counting from `1` removes the need for a separate case at `0` or a modified set.

Reused from the incumbent proof: the period `t !`; the proof of periodicity through `exists_congr`,
`and_congr_left`, `Nat.dvd_factorial` and the bound of an element by the sum (`Finset.single_le_sum`); the use of
`Nat.count` with the constant `c = count / t !`; positivity of `c` from the witness set `{t}`; an error term that is
bounded over `n`, using `tendsto_const_div_atTop_nhds_zero_nat`; and the conversion of `Set.ncard` to `Nat.count`
via `Nat.count_eq_card_filter_range`, `Set.ncard_coe_finset`, `congr`/`ext`/`simp [and_comm]`; the induction giving
the count over shifted periods; and reducing `n` modulo `t !`.
New here: working at `n + 1`, the bounded periodic error function, and the uniform treatment of `t = 0`
(only the witness `t ! ∈ S` splits on it).
-/
open Nat Set Filter

theorem OMA.solution : type_of% @Erdos859.erdos_859.variants.positive_density := by
  classical
  intro t
  let S := Erdos859.DivisorSumSet t
  let N (n : ℕ) : ℝ := count (· ∈ S) n
  let c := (N (t ! + 1) - N 1) / (t !)
  let g (n : ℕ) := ‖N (n + 1) - (n + 1 : ℕ) * c‖
  have d := t.factorial_pos
  have p n : t ! + n + 1 ∈ S ↔ n + 1 ∈ S :=
    exists_congr fun s => and_congr_left fun h => forall₂_congr fun i m => by
      obtain _ | i := i
      · simp
      · simp [add_assoc, Nat.dvd_add_right (dvd_factorial i.succ_pos (h ▸ Finset.single_le_sum (f := id) (by simp) m))]
  have h n : N (t ! + n + 1) = N (n + 1) + t ! * c := by
    induction n with
    | zero => simp [c, d.ne', mul_div_cancel₀]
    | succ n =>
      simp_all [N, ← add_assoc, count_succ]
      linarith
  have b : g.Periodic (t !) := fun n => by
    rw [add_comm]
    simp [g, h]
    ring_nf
  have m : t ! ∈ S := by
    rcases t with _ | t
    exacts [⟨∅, by simp⟩, ⟨{t + 1}, by simp [dvd_factorial, factorial_ne_zero]⟩]
  have ⟨M, k⟩ := ((finite_Iio (t !)).image g).bddAbove
  refine ⟨c, _root_.div_pos (sub_pos.2 (Nat.cast_lt.2 ((count_monotone _ d).trans_lt (count_strict_mono m (lt_succ_self _))))) (mod_cast d), tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun n e => ?_⟩) (tendsto_const_div_atTop_nhds_zero_nat M))⟩
  obtain _ | n := n
  · cases e
  have q : (S ∩ univ ∩ Iio (n + 1)).ncard = count (· ∈ S) (n + 1) := by
    simp [count_eq_card_filter_range, ← ncard_coe_finset, inter_def, and_comm]
  rw [partialDensity, q, univ_inter, ncard_Iio_nat, div_sub' (by positivity), norm_div, Real.norm_natCast]
  gcongr
  exact k ⟨_, n.mod_lt d, b.map_mod_nat n⟩
