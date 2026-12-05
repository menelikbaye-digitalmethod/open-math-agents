import FormalConjectures.ErdosProblems.«264»

/-! Kovač–Tao (arXiv:2406.17593): a summable, slowly thinning sequence is not an irrationality
sequence. The whole strategy is the informal argument of Kovač and Tao and is reused from the
incumbent formal proof (OMA.KovacTao): perturb `a n` by an integer `b n ∈ [1, 1 + D]`, keep the
remaining target between the smallest and largest reachable tail sums by a greedy choice, start
from a rational target supplied by `exists_rat_btwn`, and squeeze. Also reused from it: the gap
estimate `1 / a n ^ 2 ≤ U - L` obtained termwise from `D` times the tail of `1 / a k ^ 2` for
`a k ≥ D + 1`, the bound `1 / (A + c) - 1 / (A + c + 1) ≤ 1 / A ^ 2`, the one-step relation for
tails, the comparison summability argument, `choose!`-style selection and recursive remainder.
Changes here: the range of `b n` is `{1}` for `n < D`, so there is no separate prefix sum and the
total is the rational target itself; tails are total minus partial sum; a short induction on `c`
inside the greedy step replaces the `Nat.find` grid lemma; the limit is identified by uniqueness
of limits from the constancy of the difference of remainder and chosen tail. -/

set_option maxHeartbeats 1000000 in
open Filter Finset in
theorem OMA.solution : type_of% @Erdos264.erdos_264.variants.ko_tao_neg := by
  intro a h1 h2 h3 ⟨C, hC, h4⟩ h
  obtain ⟨D, hN, hM⟩ := ((eventually_forall_ge_atTop.2 h4).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hC).eventually_ge_atTop 4)).exists
  have p n : 0 < a n := (a n).pos_of_ne_zero fun h => h2 ⟨n, h⟩
  let t n (c : ℕ) : ℝ := 1 / (a n + (1 + c))
  let z (_ : ℕ) := 0
  let d n := if n < D then 0 else D
  have Q n : StrictAnti (t n) := fun c e w => by
    dsimp [t]
    gcongr
  have S (e : ℕ → ℕ) : Summable fun n => t n (e n) := h3.of_nonneg_of_le (fun _ => by positivity) fun n => by
    have := p n
    dsimp [t]
    gcongr
    norm_cast
    omega
  let U (e : ℕ → ℕ) n := ∑' i, t i (e i) - ∑ i ∈ range n, t i (e i)
  have R e n : U e n = t n (e n) + U e (n + 1) := by
    simp only [U, sum_range_succ]
    ring
  have Z e : Tendsto (U e) atTop (nhds 0) := by
    simpa [U] using (S e).hasSum.tendsto_sum_nat.const_sub (∑' i, t i (e i))
  have G n (hn : D ≤ n) : 1 / (a n : ℝ) ^ 2 ≤ U z (n + 1) - U d (n + 1) := by
    have V e : HasSum (fun k : Set.Ioi n => t k (e k)) (U e (n + 1)) := by
      rw [show Set.Ioi n = {x | x ∉ range (n + 1)} by ext; simp]
      exact ((range _).hasSum_compl_iff (f := fun k => t k (e k))).2 (by simpa [U] using (S e).hasSum)
    have J := (V z).sub (V d)
    have e (k : Set.Ioi n) : D / 4 * (1 / (a k : ℝ) ^ 2) ≤ t k 0 - t k (d k) := by
      have k1 : n < k := k.2
      have w : (D + 1 : ℝ) ≤ a k := by have := h1.id_le k; norm_cast; dsimp at this; omega
      have := p k
      rw [show d k = D from if_neg (by omega)]
      dsimp [t]
      field_simp
      push_cast
      ring_nf
      nlinarith [mul_nonneg D.cast_nonneg (sub_nonneg.2 w)]
    apply (hasSum_le e (Summable.of_nonneg_of_le (fun _ => by positivity) e J.summable).hasSum J).trans'
    have := p n
    rw [tsum_mul_left, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (hN n hn) D.cast_nonneg]
  have step n r : ∃ c ≤ D, U d n ≤ r ∧ r ≤ U z n → U d (n + 1) ≤ r - t n c ∧ r - t n c ≤ U z (n + 1) := by
    by_contra! H
    have K c : c ≤ d n → r - t n c ≤ U z (n + 1) := c.rec (fun _ => show r - t n 0 ≤ _ by linarith [(H 0 D.zero_le).1.2, R z n]) fun c k hc => by
        have hn : D ≤ n ∧ c + 1 ≤ D := by grind
        have : t n c - t n (c + 1) ≤ 1 / a n ^ 2 := by
          have := p n
          dsimp [t]
          field_simp
          push_cast
          nlinarith
        linarith [G n hn.1, lt_of_not_ge fun w => ((H c (by omega)).2 w).not_ge (k (by omega))]
    exact ((H (d n) (by grind)).2 (by linarith [R d n, (H 0 D.zero_le).1.1])).not_ge (K _ le_rfl)
  choose c hc H using step
  obtain ⟨q, hq⟩ := exists_rat_btwn (show U d 0 < U z 0 by
    simpa [U] using (S d).tsum_lt_tsum (i := D) (fun n => (Q n).antitone (d n).zero_le)
      (Q D (by simpa [d] using D.pos_of_ne_zero fun w => by norm_num [w] at hM)) (S z))
  let r (n : ℕ) : ℝ := n.rec q fun n r => r - t n (c n r)
  have i n : U d n ≤ r n ∧ r n ≤ U z n := n.rec ⟨hq.1.le, hq.2.le⟩ fun n => H n _
  let E n := c n (r n)
  have F n : r n - U E n = q - ∑' i, t i (E i) := n.rec (by simp [r, U]) fun n k => by linarith [R E n, show r (n + 1) = r n - t n (E n) from rfl]
  have T := tendsto_nhds_unique ((((Z d).squeeze (Z _) (fun n => (i n).1) fun n => (i n).2).sub (Z E)).congr F) tendsto_const_nhds
  exact h (fun n => 1 + E n) ⟨1 + D, Set.forall_mem_range.2 fun n => by simp [E, hc]⟩
    ⟨0, Set.forall_mem_range.2 fun n => by positivity⟩ (by grind) (by grind) ⟨q, by
      simpa [t, sub_eq_zero] using T.symm⟩
