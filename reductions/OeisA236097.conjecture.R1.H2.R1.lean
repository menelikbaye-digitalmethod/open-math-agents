import OMAReductions.R_OeisA236097_conjecture_R1

-- Reduction OeisA236097.conjecture.R1.H2.R1 of step OeisA236097.conjecture.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA236097_conjecture_R1_H2_R1

private abbrev goodPair (u v : ℕ) : Prop :=
  let p := u.totient + v.totient / 2 + 1
  let q := Nat.nth Nat.Prime (p - 1)
  p.Prime ∧ (q - p - 1).Prime ∧ (q - p + 1).Prime

/-- Represent even totals by odd summands with an admissible index. -/
def H1 : Prop :=
  ∀ m : ℕ, 2500 < m →
    ∃ u v : ℕ, Odd u ∧ Odd v ∧ 2 < v ∧ u + v = 2 * m ∧ goodPair u v

/-- Represent odd totals with an odd first summand and twice an odd second summand. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → Odd n →
    ∃ u v : ℕ, Odd u ∧ Odd v ∧ 2 < v ∧ u + 2 * v = n ∧ goodPair u v

private theorem a_pos_of_pair {u v : ℕ} (hu : 0 < u) (hv : 2 < v)
    (h : goodPair u v) : 0 < OeisA236097.a (u + v) := by
  unfold OeisA236097.a
  have hmem : u ∈ Finset.Ico 1 (u + v - 2) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨u, hmem, ?_⟩
  change 0 < (if goodPair u (u + v - u) then 1 else 0)
  rw [Nat.add_sub_cancel_left, if_pos h]
  exact Nat.zero_lt_one

private theorem goodPair_double_right {u v : ℕ} (hv : Odd v)
    (h : goodPair u v) : goodPair u (2 * v) := by
  simpa only [goodPair, Nat.totient_two_mul_of_odd hv] using h

private theorem goodPair_double {u v : ℕ} (hu : Odd u) (hv : Odd v)
    (h : goodPair u v) : goodPair (2 * u) (2 * v) := by
  simpa only [goodPair, Nat.totient_two_mul_of_odd hu, Nat.totient_two_mul_of_odd hv]
    using h

theorem main : H1 → H2 → OMA.R_OeisA236097_conjecture_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, hm⟩ := he
    by_cases hm_even : Even m
    · obtain ⟨t, ht⟩ := hm_even
      obtain ⟨u, v, hu, hv, hv_gt, hsum, hgood⟩ := h1 t (by omega)
      have hu_pos := hu.pos
      have hpos := a_pos_of_pair (show 0 < 2 * u by omega)
        (show 2 < 2 * v by omega) (goodPair_double hu hv hgood)
      rwa [show 2 * u + 2 * v = n by omega] at hpos
    · obtain ⟨u, v, hu, _, hv_gt, hsum, hgood⟩ := h1 m (by omega)
      have hpos := a_pos_of_pair hu.pos hv_gt hgood
      rwa [show u + v = n by omega] at hpos
  · obtain ⟨u, v, hu, hv, hv_gt, hsum, hgood⟩ := h2 n hn ho
    have hpos := a_pos_of_pair hu.pos (show 2 < 2 * v by omega)
      (goodPair_double_right hv hgood)
    rwa [hsum] at hpos

end OMA.R_OeisA236097_conjecture_R1_H2_R1
