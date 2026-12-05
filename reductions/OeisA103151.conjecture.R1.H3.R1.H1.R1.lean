import OMAReductions.R_OeisA103151_conjecture_R1_H3_R1

-- Reduction OeisA103151.conjecture.R1.H3.R1.H1.R1 of step OeisA103151.conjecture.R1.H3.R1.H1
-- Credit: @Alewawa

namespace OMA.R_OeisA103151_conjecture_R1_H3_R1_H1_R1

open OeisA103151

/-- The residual indices for which `6 * k - 1` is divisible by 5. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ¬ (60 * j + 7).Prime → ¬ (60 * j - 1).Prime →
    ∃ u v : ℕ, 2 ≤ u ∧ u + v = 5 * j ∧ (6 * u + 1).Prime ∧ (12 * v + 11).Prime

/-- The residual indices from a factorization of `6 * k - 1` with no factor 5. -/
def H2 : Prop :=
  ∀ s t : ℕ, 1 ≤ s → 1 ≤ t →
    let k := (6 * s + 5) * t + s + 1
    k % 5 ≠ 1 → ¬ (12 * k - 5).Prime → ¬ (12 * k - 13).Prime →
      ∃ u v : ℕ, 2 ≤ u ∧ u + v + 1 = k ∧ (6 * u + 1).Prime ∧ (12 * v + 11).Prime

private theorem composite_index {k : ℕ} (hk : 1 ≤ k) (hk5 : k % 5 ≠ 1)
    (hcomp : ¬ (6 * k - 1).Prime) :
    ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ k = (6 * s + 5) * t + s + 1 := by
  obtain ⟨a, b, ha, hb, hab⟩ :=
    (Nat.not_prime_iff_exists_mul_eq (show 2 ≤ 6 * k - 1 by omega)).mp hcomp
  have residues : ∀ i j : Fin 6, (i.val * j.val) % 6 = 5 →
      (i.val = 5 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 5) := by decide
  have hab6 : (a % 6 * (b % 6)) % 6 = 5 := by
    rw [← Nat.mul_mod, hab]
    omega
  obtain ⟨x, y, hx, hx6, hy6, hxy⟩ :
      ∃ x y : ℕ, x < 6 * k - 1 ∧ x % 6 = 5 ∧ y % 6 = 1 ∧
        x * y = 6 * k - 1 := by
    rcases residues ⟨a % 6, Nat.mod_lt _ (by decide)⟩
        ⟨b % 6, Nat.mod_lt _ (by decide)⟩ hab6 with h | h
    · exact ⟨a, b, ha, h.1, h.2, hab⟩
    · exact ⟨b, a, hb, h.2, h.1, by simpa only [Nat.mul_comm] using hab⟩
  have hx5 : x ≠ 5 := by
    intro h
    rw [h] at hxy
    omega
  have hy1 : y ≠ 1 := by
    intro h
    rw [h, mul_one] at hxy
    omega
  let s := x / 6
  let t := y / 6
  have hxs : x = 6 * s + 5 := by
    dsimp [s]
    omega
  have hyt : y = 6 * t + 1 := by
    dsimp [t]
    omega
  rw [hxs, hyt] at hxy
  have hexpand : (6 * s + 5) * (6 * t + 1) = 6 * ((6 * s + 5) * t + s) + 5 := by
    ring
  rw [hexpand] at hxy
  exact ⟨s, t, by omega, by omega, by omega⟩

private theorem counted_of_prime_pair (n p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (heq : 2 * n + 1 = 2 * p + q) : 1 ≤ a n := by
  have hq2 := hq.two_le
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨p, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, hp, hp2, by omega, ?_⟩
  rwa [show 2 * n + 1 - 2 * p = q by omega]

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H3_R1.H1 := by
  intro h1 h2 n hn hn3 hnp hn2
  let k := n / 6
  have hn_eq : n = 6 * k := by
    dsimp [k]
    omega
  have hk : 1 ≤ k := by omega
  have htail : ¬ (12 * k - 5).Prime := by
    rwa [show 12 * k - 5 = 2 * n - 5 by omega]
  by_cases h3 : (6 * k - 1).Prime
  · exact counted_of_prime_pair n (6 * k - 1) 3 h3 (by omega) (by decide) (by omega)
  by_cases h7 : (12 * k - 13).Prime
  · apply counted_of_prime_pair n 7 (12 * k - 13) (by decide) (by decide) h7
    have := h7.two_le
    omega
  have hw : ∃ u v : ℕ, 2 ≤ u ∧ u + v + 1 = k ∧ (6 * u + 1).Prime ∧
      (12 * v + 11).Prime := by
    by_cases hmod : k % 5 = 1
    · let j := k / 5
      have heq : k = 5 * j + 1 := by
        dsimp [j]
        omega
      have hj : 1 ≤ j := by
        by_contra! hj
        exact htail (show (12 * k - 5).Prime by
          rw [show k = 1 by omega]
          decide)
      have hleft : ¬ (60 * j + 7).Prime := by
        rwa [show 60 * j + 7 = 12 * k - 5 by omega]
      have hright : ¬ (60 * j - 1).Prime := by
        rwa [show 60 * j - 1 = 12 * k - 13 by omega]
      obtain ⟨u, v, hu, huv, hp, hq⟩ := h1 j hj hleft hright
      exact ⟨u, v, hu, by omega, hp, hq⟩
    · obtain ⟨s, t, hs, ht, heq⟩ := composite_index hk hmod h3
      rw [heq]
      exact h2 s t hs ht (by rwa [← heq]) (by rwa [← heq]) (by rwa [← heq])
  obtain ⟨u, v, hu, huv, hp, hq⟩ := hw
  exact counted_of_prime_pair n (6 * u + 1) (12 * v + 11) hp (by omega) hq (by omega)

end OMA.R_OeisA103151_conjecture_R1_H3_R1_H1_R1
