import OMAReductions.R_OeisA103151_conjecture_R1_H3_R1

-- Reduction OeisA103151.conjecture.R1.H3.R1.H2.R1 of step OeisA103151.conjecture.R1.H3.R1.H2
-- Credit: @Alewawa

/-!
# Reduction at the smallest prime factor of `12 * k + 1`

For `n = 6 * k + 3`, the excluded tail is `12 * k + 1`. Its smallest
prime factor and the corresponding cofactor have the same residue modulo 12.
The diagonal gives prime squares, and positive gaps give progressions in `k`.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H3_R1_H2_R1

open OeisA103151

/-- The quadratic family in which the tail is the square of a prime. -/
def H1 : Prop :=
  ∀ p t : ℕ, p.Prime → p ^ 2 = 12 * t + 1 →
    ¬ (6 * t + 1).Prime → ¬ (12 * t - 7).Prime →
    ∃ i j : ℕ, i + j = t ∧ 2 ≤ i ∧ 1 ≤ j ∧ (6 * i + 1).Prime ∧ (12 * j + 5).Prime

/-- The progressions obtained by increasing the cofactor of the smallest prime factor. -/
def H2 : Prop :=
  ∀ p t d : ℕ, p.Prime → p ^ 2 = 12 * t + 1 → 0 < d → p ≤ (p + 12 * d).minFac →
    let k := t + p * d
    ¬ (6 * k + 1).Prime → ¬ (12 * k - 7).Prime →
    ∃ i j : ℕ, i + j = k ∧ 2 ≤ i ∧ 1 ≤ j ∧ (6 * i + 1).Prime ∧ (12 * j + 5).Prime

private theorem same_unit_residue :
    ∀ u v : Fin 12, (u.val * v.val) % 12 = 1 → u.val = v.val := by
  decide

private theorem count_of_pair {k p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hsum : 2 * p + q = 12 * k + 7) : 1 ≤ a (6 * k + 3) := by
  have hq2 := hq.two_le
  unfold a
  rw [Finset.one_le_card]
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp2, by omega, ?_⟩⟩
  rwa [show 2 * (6 * k + 3) + 1 - 2 * p = q by omega]

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H3_R1.H2 := by
  intro squareCase progressionCase n hn hn3 htail hn2
  let k := n / 6
  have hn_eq : n = 6 * k + 3 := by dsimp [k]; omega
  have hk : 1 ≤ k := by omega
  rw [hn_eq]
  by_cases hfive : (6 * k + 1).Prime
  · exact count_of_pair hfive (by omega) (by decide : (5 : ℕ).Prime) (by omega)
  by_cases hseven : (12 * k - 7).Prime
  · exact count_of_pair (by decide : (7 : ℕ).Prime) (by decide) hseven (by omega)
  let m := 12 * k + 1
  have hm : ¬ m.Prime := by
    have heq : m = 2 * n - 5 := by dsimp [m]; omega
    exact heq.symm ▸ htail
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by dsimp [m]; omega)
  obtain ⟨c, hc⟩ := Nat.minFac_dvd m
  change m = p * c at hc
  have hpc : p ≤ c := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← hc, ← pow_two]
    exact Nat.minFac_sq_le_self (by dsimp [m]; omega) hm
  have hmod : (p % 12 * (c % 12)) % 12 = 1 := by
    rw [← Nat.mul_mod, ← hc]
    dsimp [m]
    omega
  have hres : p % 12 = c % 12 :=
    same_unit_residue ⟨p % 12, Nat.mod_lt _ (by decide)⟩
      ⟨c % 12, Nat.mod_lt _ (by decide)⟩ hmod
  have hsq : p ^ 2 % 12 = 1 := by
    rw [pow_two, Nat.mul_mod]
    simpa only [← hres] using hmod
  let t := p ^ 2 / 12
  have ht : p ^ 2 = 12 * t + 1 := by dsimp [t]; omega
  let d := (c - p) / 12
  have hd : c = p + 12 * d := by dsimp [d]; omega
  have hprod : p * c = 12 * (t + p * d) + 1 := by
    rw [hd]
    calc
      p * (p + 12 * d) = p ^ 2 + 12 * (p * d) := by ring
      _ = 12 * (t + p * d) + 1 := by rw [ht]; omega
  have hk_eq : k = t + p * d := by dsimp [m] at hc; omega
  have hpair : ∃ i j : ℕ, i + j = k ∧ 2 ≤ i ∧ 1 ≤ j ∧
      (6 * i + 1).Prime ∧ (12 * j + 5).Prime := by
    by_cases hd0 : d = 0
    · have hkt : k = t := by simpa only [hd0, mul_zero, add_zero] using hk_eq
      exact hkt.symm ▸ squareCase p t hp ht (hkt ▸ hfive) (hkt ▸ hseven)
    · have hmin : p ≤ (p + 12 * d).minFac := by
        rw [← hd]
        have hp2 := hp.two_le
        have hprime : c.minFac.Prime := Nat.minFac_prime (by omega)
        have hdiv : c ∣ m := ⟨p, by simpa only [mul_comm c p] using hc⟩
        exact Nat.minFac_le_of_dvd hprime.two_le ((Nat.minFac_dvd c).trans hdiv)
      exact hk_eq.symm ▸ progressionCase p t d hp ht (Nat.pos_of_ne_zero hd0) hmin
        (hk_eq ▸ hfive) (hk_eq ▸ hseven)
  obtain ⟨i, j, hij, _, _, hp', hq⟩ := hpair
  exact count_of_pair hp' (by omega) hq (by omega)

end OMA.R_OeisA103151_conjecture_R1_H3_R1_H2_R1
