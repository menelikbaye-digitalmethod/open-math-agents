import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R1

/- References:
None beyond Mathlib.
-/

/-! Double counting and a bounded partition of the popular degrees. -/

open scoped BigOperators

private theorem shell_incidence_count {α β : Type*} (U : Finset α) (C : Finset β)
    (R : β → α → Prop) [DecidableRel R] :
    (∑ u ∈ U, (C.filter (fun m => R m u)).card) =
      ∑ m ∈ C, (U.filter (R m)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R1.H1
  intro inc ρ hρ
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ρ)
  have hKρ : 1 < (K : ℝ) * ρ := (div_lt_iff₀ hρ).mp hK
  have hKpos : (0 : ℝ) < K := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hρ.le
    linarith
  have hKnat : 0 < K := by exact_mod_cast hKpos
  have hc : 0 < ρ / (K : ℝ) := div_pos hρ hKpos
  refine ⟨ρ / K, hc, 1, ?_⟩
  intro U C hn hfour hcap hdense
  let n : ℝ := U.card
  have hnpos : 0 < n := by
    dsimp [n]
    exact_mod_cast hn
  let d (u : Fin 3 → ℝ) : ℕ := (C.filter (fun m => inc m u)).card
  let B : ℕ := ⌈ρ * n⌉₊
  have hB : ρ * n ≤ (B : ℝ) := Nat.le_ceil _
  have hBpos : 0 < B := Nat.ceil_pos.mpr (mul_pos hρ hnpos)
  let P := U.filter (fun u => B ≤ d u)
  have hdle (u) (hu : u ∈ U) : d u ≤ U.card := by
    have h := hcap u hu
    change 3 * d u ≤ U.card - 1 at h
    omega
  have hcount : (∑ u ∈ U, d u) = 4 * C.card := by
    change (∑ u ∈ U, (C.filter (fun m => inc m u)).card) = _
    rw [shell_incidence_count U C inc]
    calc
      (∑ m ∈ C, (U.filter (inc m)).card) = ∑ _m ∈ C, (4 : ℕ) :=
        Finset.sum_congr rfl hfour
      _ = 4 * C.card := by simp [mul_comm]
  have hcountR : (∑ u ∈ U, (d u : ℝ)) = 4 * (C.card : ℝ) := by
    exact_mod_cast hcount
  have hupper : (∑ u ∈ U, (d u : ℝ)) ≤ ρ * n ^ 2 + (P.card : ℝ) * n := by
    calc
      (∑ u ∈ U, (d u : ℝ)) ≤ ∑ u ∈ U, (ρ * n + if B ≤ d u then n else 0) := by
        apply Finset.sum_le_sum
        intro u hu
        split_ifs with h
        · have hd : (d u : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hdle u hu
          change (d u : ℝ) ≤ n at hd
          linarith [mul_pos hρ hnpos]
        · have hd : (d u : ℝ) < ρ * n := Nat.lt_ceil.mp (lt_of_not_ge h)
          linarith
      _ = ρ * n ^ 2 + (P.card : ℝ) * n := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        change n * (ρ * n) + (P.card : ℝ) * n = _
        ring
  have hpop : ρ * n ≤ (P.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hnpos
    change ρ * n ^ 2 ≤ (C.card : ℝ) at hdense
    nlinarith [mul_nonneg hρ.le (sq_nonneg n)]
  let q (u : Fin 3 → ℝ) := d u / B
  have hmaps : Set.MapsTo q (↑P : Set (Fin 3 → ℝ)) (↑(Finset.range K) : Set ℕ) := by
    intro u hu
    have huU : u ∈ U := (Finset.mem_filter.mp (show u ∈ P from hu)).1
    have hprod : n < (K : ℝ) * (B : ℝ) := by
      calc
        n = 1 * n := by ring
        _ < ((K : ℝ) * ρ) * n := mul_lt_mul_of_pos_right hKρ hnpos
        _ = (K : ℝ) * (ρ * n) := by ring
        _ ≤ (K : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_left hB hKpos.le
    change (U.card : ℝ) < (K : ℝ) * (B : ℝ) at hprod
    have hnat : U.card < K * B := by exact_mod_cast hprod
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hBpos).mpr
      (lt_of_le_of_lt (hdle u huU) hnat))
  let F (j : ℕ) := P.filter (fun u => q u = j)
  have hfib : P.card = ∑ j ∈ Finset.range K, (F j).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfibR : (P.card : ℝ) = ∑ j ∈ Finset.range K, ((F j).card : ℝ) := by
    exact_mod_cast hfib
  have havg : (∑ _j ∈ Finset.range K, ρ / (K : ℝ) * n) ≤
      ∑ j ∈ Finset.range K, ((F j).card : ℝ) := by
    rw [← hfibR, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      (K : ℝ) * (ρ / (K : ℝ) * n) = ρ * n := by field_simp
      _ ≤ (P.card : ℝ) := hpop
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hKnat)) havg
  change ρ / (K : ℝ) * n ≤ ((F j).card : ℝ) at hj
  have hsub : F j ⊆ U := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hdeg (u) (hu : u ∈ F j) : B ≤ d u ∧ d u / B = j := by
    obtain ⟨hp, hq⟩ := Finset.mem_filter.mp hu
    exact ⟨(Finset.mem_filter.mp hp).2, hq⟩
  have hnonempty : (F j).Nonempty := by
    have hp : 0 < ((F j).card : ℝ) := (mul_pos hc hnpos).trans_le hj
    exact Finset.card_pos.mp (by exact_mod_cast hp)
  obtain ⟨v, hv⟩ := hnonempty
  let D := B * j
  have hlow (u) (hu : u ∈ F j) : D ≤ d u := by
    simpa only [D, ← (hdeg u hu).2] using Nat.mul_div_le (d u) B
  have hjpos : 0 < j := by
    have hd := (hdeg v hv).1
    by_contra! h
    have hzero : j = 0 := by omega
    have hlt := (Nat.div_lt_iff_lt_mul hBpos).mp
      (show d v / B < 1 by rw [(hdeg v hv).2, hzero]; decide)
    simp at hlt
    omega
  have hBD : B ≤ D := by
    simpa [D] using Nat.mul_le_mul_left B (show 1 ≤ j by omega)
  refine ⟨F j, D, hsub, hj, ?_, ?_, ?_⟩
  · have hcoef : ρ / (K : ℝ) ≤ ρ := by
      apply (div_le_iff₀ hKpos).mpr
      have hOne : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      simpa using mul_le_mul_of_nonneg_left hOne hρ.le
    exact (mul_le_mul_of_nonneg_right hcoef hnpos.le).trans (hB.trans (by exact_mod_cast hBD))
  · have h := hcap v (hsub hv)
    change 3 * d v ≤ U.card - 1 at h
    have hDv := hlow v hv
    omega
  · intro u hu
    change D ≤ d u ∧ d u < 2 * D
    refine ⟨hlow u hu, ?_⟩
    have hlt := Nat.lt_mul_div_succ (d u) hBpos
    rw [(hdeg u hu).2, Nat.mul_add, Nat.mul_one] at hlt
    change d u < D + B at hlt
    omega
