import FormalConjectures.ErdosProblems.«1122»

/-!
Argument. `f` is additive and nondecreasing on the positive integers. For `1 < n`, start with `1` and
`n + 1` and iterate `x ↦ n * x + 1` and `y ↦ n * y - 1`. All values stay coprime to `n`, so additivity
and one monotonicity step give `x < n ^ (k + 1)` with `k * f n ≤ f x` and `n ^ k < y` with
`f y ≤ k * f n + f (n + 1)` (`g`). Taking `n ^ (t + 1) < m ^ (k + 1)` with `k = Nat.log m (n ^ (t + 1))`
compares `f n` with `f m`; letting `t` grow gives `f n * log m ≤ f m * log n` (`H`), and `m = 2` in both
directions gives the claim. No prime power values are computed (complete additivity is not needed).

Reused from the incumbent proof: `f 1 = 0` from additivity at `(1, 1)`; monotonicity of `f` from its
single steps by `Nat.le_induction`; the use of `m * x ± 1` being coprime to `m` with one monotonicity
step; the comparison of powers through `Nat.log`, the logarithm of the resulting inequality, and the
Archimedean conclusion; and the constant `c = f 2 / log 2`.
-/

open Real

theorem OMA.solution : type_of% @Erdos1122.erdos_1122.variants.monotone := by
  intro f h s
  have z : f 1 = 0 := by simpa using h 1 one_pos 1 one_pos
  have l {a b} (u : 0 < a) (v : a ≤ b) : f a ≤ f b :=
    Nat.le_induction le_rfl (fun _ w i => i.trans (s _ (u.trans_le w))) b v
  have g (n k : ℕ) (o : 1 < n) : ∃ x y, 0 < x ∧ x < n^(k+1) ∧ n.Coprime x ∧ k * f n ≤ f x ∧
      n^k < y ∧ n.Coprime y ∧ f y ≤ k * f n + f (n+1) := by
    induction k with
    | zero => exact ⟨1, n+1, by simp [z, o]; omega⟩
    | succ k i =>
      obtain ⟨x, y, a, b, c, d, e, i, j⟩ := i
      obtain ⟨u, v⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < y))
      have q := h n (by omega) y (by omega) i
      rw [v] at q
      have w : n^(k+1) < u := by rw [pow_succ']; nlinarith
      exact ⟨n*x+1, u, by simp, by rw [pow_succ']; nlinarith, by simp,
        by push_cast; linarith [h n (by omega) x a c, s (n*x) (by nlinarith)], w,
        .of_dvd_left ⟨y, v.symm⟩ (by simp), by push_cast; linarith [s u (by omega)]⟩
  have H (n m : ℕ) (o : 1 < n) (p : 1 < m) : f n * log m ≤ f m * log n := by
    by_contra! w
    obtain ⟨t, T⟩ := exists_lt_nsmul (sub_pos.2 w) ((log n + log m) * f m + f (m+1) * log m)
    obtain ⟨x, _, a, b, _, c, _⟩ := g n t o
    obtain ⟨_, y, _, _, _, _, d, _, e⟩ := g m (Nat.log m (n^(t+1)) + 1) p
    have L := log_pos (Nat.one_lt_cast.2 p)
    have B := (le_div_iff₀ L).1 (natLog_le_logb (n^(t+1)) m)
    simp at B e T
    nlinarith [l a (b.trans ((Nat.lt_pow_succ_log_self p _).trans d)).le, z.ge.trans (l one_pos p.le)]
  refine ⟨f 2 / log 2, fun n o => ?_⟩
  obtain rfl | o := Nat.eq_or_lt_of_le o
  · simp [z]
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exact (H n 2 o one_lt_two).antisymm (H 2 n one_lt_two o)
