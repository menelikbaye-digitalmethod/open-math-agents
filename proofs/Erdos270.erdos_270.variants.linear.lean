import FormalConjectures.ErdosProblems.«270»

/-! With `t n = 1 / ((n+2) ⋯ (2n+2))` one has `t n = (4n+6) t (n+1)`, so the partial sums `s n`
increase while `s n + 2 t n` decreases. Hence the sum `S` is finite and `t n ≤ S - s n ≤ 2 t n`.
If `S` is rational with denominator `q`, induction along the recurrence gives an integer `z` with
`q (S - s n) = z (4n+2) t n`, which is impossible at `n = q`.

Reused from the incumbent: the overall Cantor series strategy (multiply the tail at index
`n = q` by the denominator product, get an integer squeezed strictly between 0 and 1), and the ratio
recurrence `4n+2` of the denominator products. New: the telescoping bound replacing the geometric
comparison, the integrality by induction replacing the divisibility facts, the direct proof of the
recurrence replacing the factorial identities. -/

open Finset

lemma X (t : ℕ → ℝ) (h : ∀ n, t n = (4 * n + 6) * t (n + 1)) (p : ∀ n, 0 < t n)
    (o : t 0 = 2⁻¹) : Irrational (∑' n, t n) := by
  rintro ⟨a, e⟩
  have k n := (p n).le
  have B := Monotone.forall_le_of_antitone (f := fun n => ∑ i ∈ range n, t i)
    (monotone_nat_of_le_succ fun n => by simp [sum_range_succ, k])
    (antitone_nat_of_succ_le (f := fun n => ∑ i ∈ range n, t i + 2 * t n) fun n => by
      rw [sum_range_succ]
      nlinarith [h n, k (n + 1), mul_nonneg n.cast_nonneg (k (n + 1))])
    fun n => by simp [k]
  have c (n : ℕ) : ∃ z : ℤ, a.den * (∑' n, t n - ∑ i ∈ range n, t i) = z * ((4 * n + 2) * t n) :=
    n.rec ⟨a.num, by simp [o, ← e]; exact_mod_cast a.den_mul_eq_num⟩ fun n ⟨z, i⟩ =>
      ⟨z * (4 * n + 2) - a.den, by
        push_cast [sum_range_succ]
        linear_combination i + (z * (4 * n + 2) - a.den) * h n⟩
  obtain ⟨z, i⟩ := c a.den
  have l := (summable_of_sum_range_le k (B · 0)).sum_le_tsum (range (a.den + 1)) fun i _ => k i
  rw [sum_range_succ] at l
  have T := p a.den
  have r := mul_pos (Nat.cast_pos (α := ℝ).2 a.den_pos) T
  obtain j | j : z ≤ 0 ∨ 1 ≤ z := by omega
  all_goals
    rify at j
    nlinarith [mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ (4 * a.den + 2) * t a.den),
      Real.tsum_le_of_sum_range_le k (B · a.den)]

theorem OMA.solution : type_of% @Erdos270.erdos_270.variants.linear :=
  X _ (fun n => by
    simp only [id]
    rw [show n + 1 + 1 + (n + 1 + 1) = n + 1 + (n + 1) + 1 + 1 by omega,
      prod_Icc_succ_top (by omega), prod_Icc_succ_top (by omega),
      ← insert_Icc_add_one_left_eq_Icc (by omega : n + 2 ≤ _), prod_insert (by simp)]
    push_cast
    field_simp
    ring_nf) (fun n => inv_pos.2 (prod_pos fun i _ => by simp_all; omega)) (by simp)
