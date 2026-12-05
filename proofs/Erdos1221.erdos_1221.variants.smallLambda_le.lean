import FormalConjectures.ErdosProblems.«1221»

/-! De Bruijn--Erdős upper bound for `smallLambda` (arc-birth argument).

Suppose the liminf exceeds `K > r / ((r+1) log (1+1/r))`, and look at time `N = (r+1)M`. An arc of
`r` steps all of whose `r+1` points have index `< t` is at least as long as some `r`-span of time `t`
(`arc`), and all but `(r+1)(N-t)` arcs are of that kind (`C`). Greedily choose `r+1` new such arcs for
each `t = rM+1, ..., N` (`G`). Their lengths are at least the increments of `K log t`, while all `N`
arcs have total length `r`; the logarithms telescope to `log (1+1/r)` exactly.

Reused from the incumbent (the E1221W3 proof, @Genbox, after de Bruijn and Erdős): the overall
arc-birth argument by contradiction at one late time `N`, the bound by `r+1` arcs for each point,
strict monotonicity and periodicity of `unrolled` (and the case split on the quotient), the
passage from an old arc at time `N` to an arc at an earlier time, the total `r` of all `r`-spans,
`log x ≤ x - 1` for the increments, and the liminf unpacking with an intermediate `L`.
New: the arc comparison is only an inequality proved by induction on the step (no birth times, no
lifting lemma), counting is by injectivity of index shifts instead of ceilings, the greedy choice
replaces the rearrangement lemma, and the slack `K < L` gives an exact telescoping sum. -/

open Finset Erdos1221 Filter

theorem OMA.solution : type_of% @Erdos1221.erdos_1221.variants.smallLambda_le := by
  intro r hr
  refine iSup₂_le fun a ha => le_of_not_gt fun h => ?_
  obtain ⟨L, -, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨K, hK, hL⟩ := exists_between (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((eventually_lt_of_lt_liminf h2).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (L / (L - K))))
  obtain ⟨M, hM⟩ := exists_gt m
  have l : 0 < Real.log (1 + 1 / (r : ℝ)) := Real.log_pos (by simp; omega)
  have K0 := hK.trans_le' (by positivity)
  rw [div_mul_div_comm, mul_one, div_lt_iff₀ (by positivity)] at hK
  have mono {n} (h : 0 < n) : StrictMono (unrolled a n) := by
    intro j k e
    simp only [unrolled, dif_pos h]
    obtain h1 | h1 := (Nat.div_le_div_right (c := n) e.le).lt_or_eq
    · have : (↑(j / n) : ℝ) + 1 ≤ ↑(k / n) := mod_cast h1
      refine (add_lt_add_of_lt_of_le (Int.fract_lt_one _) le_rfl).trans_le ?_
      linarith [show 0 ≤ sortedPoint a n ⟨k % n, Nat.mod_lt k h⟩ from Int.fract_nonneg _]
    · rw [h1, add_lt_add_iff_right]
      apply (Tuple.monotone_sort (pts a n)).strictMono_of_injective
        fun x y h => (Tuple.sort _).injective (Fin.ext (ha h))
      have := Nat.div_add_mod j n
      rw [h1] at this
      exact Fin.mk_lt_mk.2 (by have := Nat.div_add_mod k n; omega)
  have B := Nat.le_mul_of_pos_left M hr
  obtain ⟨N, hN⟩ : ∃ N, N = r * M + M := ⟨_, rfl⟩
  have N0 : 0 < N := by omega
  let g w (i : Fin N) := Tuple.sort (pts a N) ⟨(i + w) % N, Nat.mod_lt _ N0⟩
  have arc {t i} (ht : 0 < t) (H : ∀ w ≤ r, (g w i : ℕ) < t) : minSpan a t r ≤ rSpan a N r i := by
    have E w (hw : w ≤ r) : ∃ j : Fin t,
        unrolled a t (j + t * ((i + w) / N)) = unrolled a N (i + w) :=
      ⟨(Tuple.sort (pts a t)).symm ⟨_, H w hw⟩, by
        simp [g, unrolled, ht, N0, sortedPoint, pts, Nat.mod_eq_of_lt, Nat.add_mul_div_left]⟩
    obtain ⟨j, hj⟩ := E 0 r.zero_le
    simp [Nat.div_eq_of_lt] at hj
    have Z w : w ≤ r → unrolled a t (j + w) ≤ unrolled a N (i + w) := by
      induction w with
      | zero => simp [hj]
      | succ w ih =>
        intro hw
        obtain ⟨k, hk⟩ := E _ hw
        rw [← hk]
        refine (mono ht).monotone ((mono ht).lt_iff_lt.1 ((ih (by omega)).trans_lt ?_))
        rw [hk]
        exact mono N0 (by omega)
    refine (ciInf_le (Set.finite_range _).bddBelow j).trans ?_
    unfold rSpan
    linarith [Z r le_rfl]
  let A t : Finset (Fin N) := ((range (r + 1)).biUnion fun w => {i | t ≤ (g w i : ℕ)})ᶜ
  have C t : N ≤ #(A t) + (r + 1) * (N - t) := by
    have := card_biUnion_le_card_mul (range (r + 1))
      (fun w => {i | t ≤ (g w i : ℕ)}) (N - t) fun w _ => by
        rw [← Nat.card_Ico]
        exact card_le_card_of_injOn (g w ·) (by intro; simp) fun i _ k _ h =>
          Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' w
            (Fin.mk.inj ((Tuple.sort _).injective (Fin.ext h)))) i.2 k.2)
    simp [A, card_compl] at *
    omega
  have G j : j ≤ M → ∃ S ⊆ A (r * M + j), #S = (r + 1) * j ∧
      (r + 1) * K * (Real.log (r * M + j) - Real.log (r * M)) ≤ ∑ i ∈ S, rSpan a N r i := by
    induction j with
    | zero => exact fun _ => ⟨∅, by simp⟩
    | succ j ih =>
      intro h
      obtain ⟨S, s1, s2, s3⟩ := ih (by omega)
      have c := C (r * M + (j + 1))
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le h
      rw [show N - (r * M + (j + 1)) = x by omega] at c
      obtain ⟨T, t1, t2, t3⟩ := exists_subsuperset_card_eq (n := (r + 1) * (j + 1))
        (t := A (r * M + (j + 1)))
        (s1.trans fun i => by simp [A]; grind) (by rw [s2]; gcongr; omega)
        (by subst hx; linarith)
      refine ⟨T, t2, t3, ?_⟩
      have e := card_nsmul_le_sum (T \ S) (fun i => rSpan a N r i) _ fun i hi =>
        arc (Nat.succ_pos (r * M + j)) fun w hw => by
          have := t2 (mem_sdiff.1 hi).1
          simp [A] at this
          exact this w (by omega)
      rw [card_sdiff_of_subset t1, t3, s2, ← Nat.mul_sub, Nat.add_sub_cancel_left] at e
      simp at e
      push_cast
      rw [← sum_sdiff t1, ← add_assoc]
      obtain ⟨t, ht⟩ : ∃ t, t = r * M + j := ⟨_, rfl⟩
      obtain ⟨b, q⟩ := hm (t + 1) (by omega)
      have b := (ENNReal.ofReal_lt_ofReal_iff'.1 b).1
      have t0 : (0 : ℝ) < t := mod_cast (by omega)
      have g := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (t + 1) / t by positivity)
      rw [Real.log_div (by positivity) t0.ne', add_div, div_self t0.ne', add_sub_cancel_left,
        le_div_iff₀ t0] at g
      rw [div_lt_iff₀ (sub_pos.2 hL)] at q
      have : K * (Real.log (t + 1) - Real.log t) ≤ minSpan a (t + 1) r := by
        push_cast at b q
        refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < t * (t + 1))
        nlinarith [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ K * (t + 1))]
      rw [← ht] at e
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ r + 1)
      rw [show (r * M + j : ℝ) = t by simp [ht]] at *
      linarith
  obtain ⟨S, -, s2, s3⟩ := G M le_rfl
  rw [(card_eq_iff_eq_univ S).1 (by simp [s2, hN]; ring),
    Fin.sum_univ_eq_sum_range fun i => rSpan a N r i] at s3
  have p j : unrolled a N (N + j) = unrolled a N j + 1 := by
    simp [unrolled, N0, Nat.add_div_left]; ring
  have e := sum_range_add (unrolled a N) N r
  rw [add_comm N, sum_range_add] at e
  simp [p, sum_add_distrib] at e
  simp [rSpan, add_comm _ r] at s3
  have : (0 : ℝ) < M := mod_cast (by omega)
  have : (0 : ℝ) < r := mod_cast hr
  rw [← Real.log_div (by positivity) (by positivity),
    show (r * M + M : ℝ) / (r * M) = 1 + 1 / r by field_simp] at s3
  linarith
