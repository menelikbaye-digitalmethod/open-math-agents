import FormalConjectures.ErdosProblems.«1028»

/-! Erdős Problem 1028, upper bound: `H n ≤ 3 n ^ (3 / 2)` for `n ≥ 1`, by derandomised exponential moments
(Erdős's probabilistic argument with conditional expectations, replacing the Sylvester–Hadamard colouring of the
incumbent). Colour the pairs one at a time, keeping `∑ X ⊆ {1..n}, cosh (l * S_X) ≤ 2 ^ n * cosh l ^ (#pairs coloured)`:
by the addition formula the two choices of sign for a new pair average to at most a factor `cosh l`. With
`l = n / n ^ (3 / 2)`, `cosh l ≤ exp (l ^ 2 / 2)` and `2 < e`, all `n * n` pairs give `exp |l * S_X| ≤ exp (5 n / 2)`.

Credit: the incumbent proof by @Genbox. Reused from it: unfolding the asymptotic bound with `IsBigO.of_bound` and an
eventual lower bound on `n`; the identity `(n ^ (3 / 2)) ^ 2 = n ^ 3` (via `rpow_mul`); removing the norms by
nonnegativity; bounding `H n` with `Nat.sInf_le` applied to a suitable colouring. The colouring and the bound on its
imbalance (the rest of the proof) are new here. -/

open Finset Real Function

theorem OMA.solution : type_of% @Erdos1028.erdos_1028.variants.upper_bound := by
  refine .of_bound 3 ((Filter.eventually_gt_atTop 0).mono fun n h ↦ ?_)
  have s : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = n ^ 3 := by
    rw [← rpow_mul_natCast] <;> norm_num
  set r := (n : ℝ) ^ (3 / 2 : ℝ)
  have p : 0 < r := rpow_pos_of_pos (mod_cast h) _
  rw [norm_natCast, norm_of_nonneg p.le]
  let G l (f : _ → ℤ) (E : Finset (Σ _ : ℕ, ℕ)) (X : Finset ℕ) :=
    cosh (l * ∑ e ∈ E with e ∈ X.sigma fun x ↦ X.filter (x < ·), f e)
  have q l E : ∃ f, (∀ e, f e = 1 ∨ f e = -1) ∧
      ∑ X ∈ (Icc 1 n).powerset, G l f E X ≤ 2 ^ n * cosh l ^ #E := by
    induction E using Finset.induction with
    | empty => exact ⟨1, by simp [G]⟩
    | insert e E i j =>
      have ⟨f, a, b⟩ := j
      by_contra! g
      have w := sum_le_sum (s := (Icc 1 n).powerset) fun X _ ↦
        show G l (update f e 1) (insert e E) X + G l (update f e (-1)) (insert e E) X ≤
          2 * cosh l * G l f E X by
        simp only [G, filter_insert]
        split_ifs <;> simp [i, mul_add, cosh_add, sum_update_of_notMem, -Int.cast_sum, -mem_sigma] <;>
          nlinarith [one_le_cosh l, (cosh_pos _ : 0 < G l f E X)]
      rw [sum_add_distrib, ← mul_sum] at w
      rw [card_insert_of_notMem i, pow_succ] at g
      nlinarith [cosh_pos l, g (update f e 1) (by grind), g (update f e (-1)) (by grind)]
  have ⟨f, a, b⟩ := q (n / r) ((Icc 1 n).sigma fun _ ↦ Icc 1 n)
  refine le_trans (Nat.cast_le.2 (Nat.sInf_le ⟨fun x y ↦ f ⟨x, y⟩, fun _ _ ↦ a _, fun X k ↦ ?_⟩))
    (Nat.floor_le (by positivity))
  rw [Int.natCast_floor_eq_floor (by positivity), Int.le_floor]
  have z := (single_le_sum (fun _ _ ↦ (cosh_pos _).le) (mem_powerset.2 k)).trans b
  simp only [filter_mem_eq_inter, inter_eq_right.2 (sigma_mono k fun _ ↦ (filter_subset _ _).trans k), sum_sigma] at z
  rw [cosh_eq, div_le_iff₀ (by simp)] at z
  have q := (exp_abs_le _).trans z
  grw [exp_one_gt_two, exp_one_gt_two, cosh_le_exp_half_sq] at q
  simp [← exp_nat_mul, ← exp_add, abs_mul, abs_div, abs_of_pos p, div_pow, s, Erdos1028.imbalance] at q ⊢
  grw [show (1 : ℝ) ≤ n from mod_cast h] at q
  field_simp at q
  linarith
