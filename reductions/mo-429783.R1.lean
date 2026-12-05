import OMAStatements.S_mo_429783

/-!
The equality set meets at most one prime-count level for each integer square root.
Cauchy–Schwarz bounds its cardinality using the second moment of the lengths of
the prime-count fibers. Each positive-level fiber is a truncated prime gap.
The count-zero fiber has at most one point. Each other fiber has size at most
the gap whose left endpoint is its prime, so the numerator in H1 is at most
one plus the sum of squared gaps with left endpoint at most n. Theorem 1 of
Stadlmann (https://arxiv.org/abs/2212.10867) bounds that sum by O(n^(5/4)).
-/

namespace OMA.R_mo_429783_R1

open Finset Filter Topology OMA.S_mo_429783

/-- The second moment of prime-count fibers is little-o of n times its square root. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    (∑ k ∈ (Icc 1 n).image Nat.primeCounting,
      (((Icc 1 n).filter fun x => x.primeCounting = k).card : ℝ) ^ 2) /
      ((n : ℝ) * Real.sqrt n)) atTop (𝓝 0)

/-- The number of distinct prime counts at coincidences is bounded by the number of square roots. -/
def H2 : Prop :=
  ∀ n : ℕ, (((Icc 1 n).filter fun x => S x = x.primeCounting).image
    Nat.primeCounting).card ≤ n.sqrt + 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_429783.main := by
  intro moment groups
  let M : ℕ → ℝ := fun n =>
    ∑ k ∈ (Icc 1 n).image Nat.primeCounting,
      (((Icc 1 n).filter fun x => x.primeCounting = k).card : ℝ) ^ 2
  have bound (n : ℕ) (hn : 1 ≤ n) :
      ((tau n : ℝ) / n) ^ 2 ≤ 2 * (M n / ((n : ℝ) * Real.sqrt n)) := by
    let all := Icc 1 n
    let hit := all.filter fun x => S x = x.primeCounting
    let counts := hit.image Nat.primeCounting
    let size (k : ℕ) := ((hit.filter fun x => x.primeCounting = k).card : ℝ)
    have sub : hit ⊆ all := filter_subset _ _
    have split : (tau n : ℝ) = ∑ k ∈ counts, size k := by
      change (hit.card : ℝ) = ∑ k ∈ counts, size k
      dsimp only [counts, size]
      exact_mod_cast card_eq_sum_card_image Nat.primeCounting hit
    have cauchy : (tau n : ℝ) ^ 2 ≤ (counts.card : ℝ) * ∑ k ∈ counts, size k ^ 2 := by
      rw [split]
      exact sq_sum_le_card_mul_sum_sq
    have sum_bound : (∑ k ∈ counts, size k ^ 2) ≤ M n := by
      calc
        _ ≤ ∑ k ∈ counts, (((all.filter fun x => x.primeCounting = k).card : ℝ) ^ 2) := by
          apply sum_le_sum
          intro k hk
          gcongr
          have hcard : (hit.filter (fun x => x.primeCounting = k)).card ≤
              (all.filter (fun x => x.primeCounting = k)).card :=
            card_le_card (filter_subset_filter _ sub)
          dsimp only [size]
          exact_mod_cast hcard
        _ ≤ M n := by
          apply sum_le_sum_of_subset_of_nonneg (image_subset_image sub)
          intros
          positivity
    have npos : (0 : ℝ) < n := by exact_mod_cast hn
    have sqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 npos
    have sqrtsq := Real.sq_sqrt npos.le
    have hs1 : 1 ≤ Real.sqrt (n : ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    have hs2 : (n.sqrt : ℝ) ≤ Real.sqrt (n : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast Nat.sqrt_le' n
    have count_bound : (counts.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have cg : (counts.card : ℝ) ≤ (n.sqrt : ℝ) + 1 := by exact_mod_cast groups n
      linarith
    have mnonneg : 0 ≤ M n := sum_nonneg fun _ _ => sq_nonneg _
    have mul_bound : (tau n : ℝ) ^ 2 ≤ 2 * Real.sqrt (n : ℝ) * M n :=
      cauchy.trans ((mul_le_mul_of_nonneg_left sum_bound (by positivity)).trans
        (mul_le_mul_of_nonneg_right count_bound mnonneg))
    rw [div_pow]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).2
    calc
      _ ≤ 2 * Real.sqrt (n : ℝ) * M n := mul_bound
      _ = _ := by
        field_simp [ne_of_gt npos, ne_of_gt sqrtpos]
        ring_nf
        rw [sqrtsq]
        ring
  have upper : Tendsto (fun n : ℕ => 2 * (M n / ((n : ℝ) * Real.sqrt n)))
      atTop (𝓝 0) := by
    simpa using (show Tendsto (fun n : ℕ => M n / ((n : ℝ) * Real.sqrt n))
      atTop (𝓝 0) from moment).const_mul 2
  have squared : Tendsto (fun n : ℕ => ((tau n : ℝ) / n) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (Eventually.of_forall fun _ => sq_nonneg _)
      ((eventually_ge_atTop 1).mono fun n hn => bound n hn)
  have nonneg (n : ℕ) : (0 : ℝ) ≤ (tau n : ℝ) / n := by positivity
  simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (nonneg _)] using squared.sqrt

end OMA.R_mo_429783_R1
