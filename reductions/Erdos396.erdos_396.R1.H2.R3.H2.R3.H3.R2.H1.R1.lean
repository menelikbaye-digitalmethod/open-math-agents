import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2

/-!
# Smooth blocks and carries on a factorial progression

At an endpoint `n = (y!)² (t + 1) - 1`, every prime at most `y` gives a carry
in the units digit when doubling `n`. If a larger prime `p` divides `n - i`
with `i ≤ k` and `2 * k < y`, the units digit is `i` and the remaining digits
represent `n / p`. A high residue of this cofactor produces a carry one place
later in `n`. The two counting hypotheses concern the supply of smooth blocks
and the fraction of them excluded by cofactors with only low residues.
-/

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H1.R1 of step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H1
-- Credit: @proxical

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1

open Finset
open scoped Classical

/-- On arbitrarily deep factorial progressions, count blocks with no prime divisor
above both the factorial cutoff and the square root of twice the endpoint. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ D Y : ℕ, ∃ y ≥ max (2 * k + 1) Y, ∀ B : ℕ, ∃ X ≥ B,
    let smooth := (range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n
    D * X < y * smooth.card

/-- Among those blocks, bound the fraction with a prime divisor in the middle
range for which every residue of the cofactor lies in the lower half.
The surviving fraction may depend on the length of the block. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ d Y : ℕ, ∀ y ≥ Y, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let smooth := (range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n
    let bad := smooth.filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 2 ≤ 2 * n ∧
        (∃ i ≤ k, p ∣ n - i) ∧ ∀ j : ℕ, 2 * ((n / p) % p ^ j) < p ^ j
    (d + 1) * bad.card ≤ d * smooth.card

lemma carry_of_high_residue {p n j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (h : p ^ j ≤ 2 * (n % p ^ j)) :
    ∃ e ∈ Icc 1 (Nat.log p (2 * n)), 2 * (n / p ^ e) < (2 * n) / p ^ e := by
  have hpow := h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
  refine ⟨j, mem_Icc.mpr ⟨hj, Nat.le_log_of_pow_le hp.one_lt hpow⟩, ?_⟩
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).2
  nlinarith only [Nat.div_add_mod' n (p ^ j), h]

/-- Removing the units digit shifts a high residue by one place. -/
lemma high_residue_of_cofactor {p n j : ℕ} (h : p ^ j ≤ 2 * ((n / p) % p ^ j)) :
    p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
  rw [pow_succ']
  rw [← Nat.mod_mul_right_div_self n p (p ^ j)] at h
  calc
    p * p ^ j ≤ p * (2 * (n % (p * p ^ j) / p)) := Nat.mul_le_mul_left p h
    _ = 2 * ((n % (p * p ^ j) / p) * p) := by ring
    _ ≤ 2 * (n % (p * p ^ j)) := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)

lemma carry_of_dvd_succ {p n : ℕ} (hp : p.Prime) (hd : p ∣ n + 1) :
    ∃ e ∈ Icc 1 (Nat.log p (2 * n)), 2 * (n / p ^ e) < (2 * n) / p ^ e := by
  have hr : n % p + 1 = p := by
    have hlt := Nat.mod_lt n hp.pos
    by_contra hne
    have hsmall : n % p + 1 < p := by omega
    have hz := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt hsmall] at hz
    omega
  apply carry_of_high_residue hp (j := 1) le_rfl
  simp only [pow_one]
  have := hp.two_le
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2.H1 := by
  intro hdense hsieve k hk
  obtain ⟨d, Y, hsieve⟩ := hsieve k hk
  obtain ⟨y, hy, hdense⟩ := hdense k hk (2 * (k + 1) * (d + 1)) Y
  obtain ⟨X₀, hsieve⟩ := hsieve y ((le_max_right _ _).trans hy)
  refine ⟨y, by omega, fun B => ?_⟩
  obtain ⟨X, hX, hsize⟩ := hdense (max B X₀)
  let smooth := (range X).filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n
  let bad := smooth.filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 2 ≤ 2 * n ∧
      (∃ i ≤ k, p ∣ n - i) ∧ ∀ j : ℕ, 2 * ((n / p) % p ^ j) < p ^ j
  have hbad : (d + 1) * bad.card ≤ d * smooth.card :=
    hsieve X ((le_max_right _ _).trans hX)
  have hcard : (smooth \ bad).card + bad.card = smooth.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _ : bad ⊆ smooth)
  have hsurvive : smooth.card ≤ (d + 1) * (smooth \ bad).card := by
    rw [← hcard] at hbad ⊢
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add] at hbad ⊢
    omega
  refine ⟨X, (le_max_left _ _).trans hX, smooth \ bad,
    sdiff_subset.trans (filter_subset _ _), ?_, ?_⟩
  · apply (Nat.mul_lt_mul_right (Nat.succ_pos d)).mp
    calc
      2 * (k + 1) * X * (d + 1) = 2 * (k + 1) * (d + 1) * X := by ring
      _ < y * smooth.card := hsize
      _ ≤ y * ((d + 1) * (smooth \ bad).card) := Nat.mul_le_mul_left y hsurvive
      _ = y * (smooth \ bad).card * (d + 1) := by ring
  · intro t ht n p hp _ i hi hdiv
    obtain ⟨htSmooth, htGood⟩ := mem_sdiff.mp ht
    by_cases hpy : p ≤ y
    · apply carry_of_dvd_succ hp
      have hpos : 0 < y.factorial ^ 2 * (t + 1) := by positivity
      change p ∣ (y.factorial ^ 2 * (t + 1) - 1) + 1
      rw [Nat.sub_add_cancel hpos]
      exact (Nat.dvd_factorial hp.pos hpy).trans
        ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _))
    · have hmid : p ^ 2 ≤ 2 * n := (mem_filter.mp htSmooth).2 i hi p hp (by omega) hdiv
      have hhigh : ¬ ∀ j : ℕ, 2 * ((n / p) % p ^ j) < p ^ j := by
        intro hlow
        exact htGood (mem_filter.mpr ⟨htSmooth, p, hp, by omega, hmid, ⟨i, hi, hdiv⟩, hlow⟩)
      obtain ⟨j, hj⟩ := not_forall.mp hhigh
      exact carry_of_high_residue hp (j := j + 1) (by omega)
        (high_residue_of_cofactor (le_of_not_gt hj))

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1
