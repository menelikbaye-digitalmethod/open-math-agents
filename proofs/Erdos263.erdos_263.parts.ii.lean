import FormalConjectures.ErdosProblems.«263»

/-!
The sequence is `2 ^ (n + g n)`, where `g n` is the least number of the form `2 ^ 5 ^ k` that is at least `n`,
written explicitly with `Nat.clog`. At `n = 2 ^ 5 ^ k` the term is `4 ^ n`, so the `n`-th roots stay bounded
along these indices; right after it the exponent jumps to at least `n ^ 5`.
Both ratios of an asymptotic sequence `b` to `a` are bounded, so the partial sum up to `n` has a denominator
at most `2 ^ (3 * n * (n + 1) + 1)`, while the tail is at most `2 ^ (-n ^ 5)`. Hence the sum is a Liouville number.

Reused from the incumbent proof (Liam Price's construction, as credited in the statement file): the sequence of
powers of two whose exponent grows by one per step apart from jumps of a monotone bonus that the index catches
up with, the root bound `4` at indices before a jump (including the use of `Real.rpow` root and cast lemmas there),
the strict monotonicity of the exponent, the geometric bound on the reciprocal tail with
`summable_geometric_two'`, splitting off the tail with `sum_add_tsum_nat_add` and its positivity,
clearing denominators by the product of the earlier terms, and beating that product by the jump.
New here: the closed form by `Nat.clog`, global ratio bounds from convergence, and the Liouville criterion
in place of the integer gap argument.
-/

open Finset

def a (n : ℕ) := 2 ^ (n + 2 ^ 5 ^ Nat.clog 5 (Nat.clog 2 n))

theorem OMA.solution : type_of% @Erdos263.erdos_263.parts.ii := by
  have K (r : ℝ) : ∃ n : ℕ, r < n ∧ (∀ i ≤ n, a i ≤ 2 ^ (n + n)) ∧ ∀ i > n, 2 ^ (i + n ^ 5) ≤ a i := by
    obtain ⟨k, h⟩ := exists_nat_gt r
    unfold a
    refine ⟨2 ^ 5 ^ k, h.trans (mod_cast (Nat.lt_pow_self (by simp)).trans (Nat.lt_pow_self (by simp))), fun i h ↦ ?_, fun i h ↦ ?_⟩
    · have := Nat.clog_le_of_le_pow (Nat.clog_le_of_le_pow h)
      gcongr <;> simp
    · rw [← pow_mul, ← pow_succ]
      gcongr <;> simp_all [Nat.lt_clog_iff_pow_lt]
  refine fun h ↦ absurd (h a ⟨by simp [a], fun i j h ↦ Nat.pow_lt_pow_right (by simp) (add_lt_add_of_lt_of_le h (by gcongr <;> simp)), fun b ⟨p, t⟩ ↦ Liouville.irrational fun s ↦ ?_⟩) fun h ↦ ?_
  swap
  · obtain ⟨N, H⟩ := Filter.eventually_atTop.1 (h.eventually_gt_atTop 4)
    obtain ⟨n, r, A, _⟩ := K N
    refine (H n (mod_cast r.le)).not_ge ?_
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by simp) (by simp) (r.trans_le' (by simp)), Real.rpow_natCast]
    exact_mod_cast (A n le_rfl).trans_eq (by rw [← two_mul, pow_mul]; rfl)
  obtain ⟨c, C⟩ := t.bddAbove_range
  obtain ⟨d, E⟩ := (t.inv₀ one_ne_zero).bddAbove_range
  obtain ⟨n, r, A, B⟩ := K (c ⊔ d ⊔ s ⊔ 3)
  simp at r
  have v : (n : ℝ) < 2 ^ n := mod_cast Nat.lt_two_pow_self
  have F k : 1 / (b (k + (n + 1)) : ℝ) ≤ 1 / 2 ^ n ^ 5 / 2 / 2 ^ k := by
    have := (div_le_iff₀ (mod_cast p _)).1 ((C ⟨k + (n + 1), rfl⟩).trans (r.1.1.1.trans v).le)
    rw [div_div, div_div]
    exact one_div_le_one_div_of_le (by positivity) (mod_cast le_of_mul_le_mul_left (((B _ (by omega)).trans (mod_cast this)).trans' (Eq.le (by ring))) n.two_pow_pos)
  have G := (summable_geometric_two' _).of_nonneg_of_le (fun _ ↦ by positivity) F
  have T := G.tsum_pos (fun _ ↦ by positivity) 0 (by simp [p])
  have S : Summable fun i ↦ 1 / (b i : ℝ) := (summable_nat_add_iff (n + 1)).1 G
  have P : ∀ m ≤ n + 1, ∃ P : ℤ, ∃ Q : ℕ, 1 < Q ∧ Q ≤ 2 ^ (3 * n * m + 1) ∧ ∑ i ∈ range m, 1 / (b i : ℝ) = P / Q := by
    refine Nat.rec (fun _ ↦ ⟨0, 2, by simp⟩) fun m h l ↦ ?_
    obtain ⟨P, Q, q, u, w⟩ := h (by omega)
    have J := (div_le_iff₀ (by simp [a])).1 ((inv_div (a m : ℝ) _).ge.trans <| (E ⟨m, rfl⟩).trans (r.1.1.2.trans v).le)
    have := p m
    have := pos_of_gt q
    refine ⟨P * b m + Q, Q * b m, by nlinarith, (Nat.mul_le_mul u ((mod_cast J : b m ≤ 2 ^ n * a m).trans (Nat.mul_le_mul_left _ (A m (by omega))))).trans_eq (by dsimp; ring), ?_⟩
    push_cast [sum_range_succ, w]
    field_simp
  obtain ⟨P, Q, q, u, w⟩ := P _ le_rfl
  rw [← S.sum_add_tsum_nat_add (n + 1), w]
  refine ⟨P, Q, mod_cast q, by simpa using T.ne', ?_⟩
  rw [Int.cast_natCast, add_sub_cancel_left, abs_of_pos T]
  refine (hasSum_le F G.hasSum (hasSum_geometric_two' _)).trans_lt (one_div_lt_one_div_of_lt (by positivity) (mod_cast ?_))
  grw [u, ← pow_mul, r.1.2]
  · refine Nat.pow_le_pow_right two_pos ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt r.2
    ring_nf
    omega
  simp
