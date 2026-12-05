import FormalConjectures.ErdosProblems.«560»

-- Problem: Erdős Problem 560 — upper bound
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/560.lean:80 (declaration Erdos560.erdos_560.variants.upper_bound)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset SimpleGraph Nat Real
open scoped Nat

private lemma choose_convex {n h x y : ℕ} (hxy : x + y = 2 * h) :
    2 * h.choose n ≤ x.choose n + y.choose n := by
  wlog hx : x ≤ h
  · rw [add_comm]; exact this (by omega) (by omega)
  obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hx
  obtain rfl : y = x + 2 * d := by omega
  clear hxy hx; induction d with
  | zero => simp; omega
  | succ d ih => cases n with
    | zero => simp
    | succ k =>
      rw [← add_assoc, show x + 2 * (d + 1) = x + 2 * d + 1 + 1 by omega]
      simp only [choose_succ_succ']
      linarith [choose_le_choose k (by omega : x + d ≤ x + 2 * d),
        choose_le_choose k (by omega : x + d ≤ x + 2 * d + 1)]

theorem OMA.solution : type_of% @Erdos560.erdos_560.variants.upper_bound := by
  intro n hn
  suffices ∃ h b, (n - 1) * (2 * h).descFactorial n < b * h.descFactorial n ∧
      4 * h * b < 3 * n ^ 3 * 2 ^ n by
    classical
    obtain ⟨h, b, H, hab⟩ := this
    let K := completeBipartiteGraph (Fin n) (Fin n)
    suffices sizeRamsey K K ≤ 2 * h * b by rify at this hab; linarith
    simp only [descFactorial_eq_factorial_mul_choose, mul_left_comm _ (n !)] at H
    replace H := Nat.lt_of_mul_lt_mul_left H
    let e := finSumFinEquiv (m := 2 * h) (n := b)
    let F := (completeBipartiteGraph _ _).comap e.symm
    let N (G : SimpleGraph _) v := univ.filter fun u => G.Adj (e (.inl u)) (e (.inr v))
    let U := (univ : Finset (Fin (2 * h))).powersetCard n
    have mono {G} (hlt : (n - 1) * (2 * h).choose n < ∑ v, (#(N G v)).choose n) : K ⊑ G := by
      let P S := univ.filter (S ⊆ N G ·)
      have hsum : ∑ v, (#(N G v)).choose n = ∑ S ∈ U, #(P S) := by
        simp_rw [← card_powersetCard, P, card_filter]; rw [sum_comm]
        congr; ext v; rw [← card_filter]; congr 1; ext; simp [U, and_comm]
      obtain ⟨S, hS, hSc⟩ := exists_lt_of_sum_lt
        (show ∑ _ ∈ U, (n - 1) < ∑ S ∈ U, #(P S) by simpa [hsum, U, mul_comm] using hlt)
      obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show n ≤ #(P S) by omega)
      exact ⟨.completeBipartiteGraph (S.map (.trans .inl e.toEmbedding)) (T.map (.trans .inr e.toEmbedding))
        (by simp_all [U]) (by simp [hc]) fun _ hx _ hy => by
          rcases mem_map.1 hx with ⟨u, hu, rfl⟩; rcases mem_map.1 hy with ⟨v, hv, rfl⟩
          exact (mem_filter.1 ((mem_filter.1 (hT hv)).2 hu)).2⟩
    refine Nat.sInf_le ⟨2 * h + b, F, by
      rw [← card_coe_set_eq, card_congr (Iso.comap e.symm _).mapEdgeSet,
        card_coe_set_eq, Set.ncard_def, encard_edgeSet_completeBipartiteGraph]; simp, fun R _ => ?_⟩
    have htot := sum_le_sum (s := univ) fun (v : Fin b) _ => choose_convex (n := n) <| by
      simpa using card_filter_add_card_filter_not (s := univ) fun u => R.Adj (e (.inl u)) (e (.inr v))
    exact (lt_or_ge _ _).imp mono fun _ => mono (by simp [N, F, sum_add_distrib] at *; nlinarith)
  let m := n ^ 2 / 4
  let h := m + n
  by_cases hn39 : n < 39
  · exact ⟨h, _, (by decide +kernel : ∀ n < 39, 1 ≤ n →
      let h := n ^ 2 / 4 + n; let p := (n - 1) * (2 * h).descFactorial n; let d := h.descFactorial n
      p < (p / d + 1) * d ∧ 4 * h * (p / d + 1) < 3 * n ^ 3 * 2 ^ n) n hn39 hn⟩
  have hpow : 2 ^ n = 2 ^ 5 * 2 ^ (n - 5) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hm : 4 * m ≤ n ^ 2 ∧ n ^ 2 ≤ 4 * m + 3 := by dsimp [m]; omega
  refine ⟨h, 87 * n * 2 ^ (n - 5), ?_, ?_⟩
  · have hge : 39 ≤ n := by omega
    have hhR : (h : ℝ) = m + n := by simp [h]
    have hd := descFactorial_pos.mpr (show n ≤ h by omega)
    rify at hm hge hpow hd ⊢
    have hm0 : (0 : ℝ) < 2 * m := by nlinarith
    have hbind : ∀ k ≤ n, ((2 * h).descFactorial k : ℝ) ≤
        2 ^ k * (h.descFactorial k : ℝ) * exp ((k : ℝ) * (k - 1) / (4 * m)) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        simp only [descFactorial_succ, cast_mul]
        grw [ih (by omega)]
        rw [cast_sub (by omega), cast_sub (by omega)]; push_cast; rify at hk
        grw [show 2 * (h : ℝ) - k ≤ 2 * (h - k) * exp (k / (2 * m)) by
          nlinarith [add_one_le_exp ((k : ℝ) / (2 * m)),
            mul_div_cancel₀ (k : ℝ) hm0.ne', div_nonneg (cast_nonneg k) hm0.le]]
        rw [show ((k : ℝ) + 1) * (k + 1 - 1) / (4 * m) =
          k / (2 * m) + k * (k - 1) / (4 * m) by ring, exp_add, pow_succ]
        exact le_of_eq (by ring)
    grw [show ((n - 1 : ℕ) : ℝ) ≤ n by exact_mod_cast sub_le n 1, hbind n le_rfl,
      (exp_le_exp.mpr <| (div_le_one (by linarith)).mpr (by nlinarith)).trans_lt
        (by linarith [exp_one_lt_d9] : exp 1 < 87 / 32)]
    exact le_of_eq (by rw [hpow]; ring)
  · rw [hpow]
    linarith [mul_lt_mul_of_pos_right
      (show 4 * h * (87 * n) < 3 * n ^ 3 * 2 ^ 5 by dsimp [h]; nlinarith) (Nat.two_pow_pos (n - 5))]
