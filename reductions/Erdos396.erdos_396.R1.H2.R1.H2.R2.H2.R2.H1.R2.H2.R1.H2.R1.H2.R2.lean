import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1

/-!
# Reduction at a fixed power cutoff

A uniform bound for small-prime failures and a density bound for
large-prime quotient carries suffice for the parent hypothesis.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2

open Finset

def H1 : Prop :=
  ∃ K : ℕ, ∀ u : ℕ, 2 ≤ u → ∀ (N : ℕ) (B : Finset ℕ),
    (∀ m ∈ B, m ∈ range N ∧ 9 ≤ m ∧ m + 9 < N ∧
      ∃ t ∈ Icc (m - 8) (m + 9), ∃ p : ℕ,
        p.Prime ∧ 2 < p ∧ p ^ u ≤ N ∧ p ∣ t ∧
        ∀ r : ℕ, 1 ≤ r → p ^ (r + 1) ≤ N →
          2 * ((t / p) % p ^ r) < p ^ r) →
    3 ^ (u - 1) * B.card ≤ K * 2 ^ (u - 1) * N

def H2 : Prop :=
  ∀ K : ℕ, ∃ u D : ℕ, 2 ≤ u ∧ 1 ≤ D ∧
    D * (K * 2 ^ (u - 1)) ≤ 3 ^ (u - 1) ∧
    ∀ L : ℕ, ∃ N ≥ L, ∃ S : Finset ℕ,
      S ⊆ range N ∧
      (∀ m ∈ S, 9 ≤ m ∧ m + 9 < N ∧
        ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ,
          p.Prime → N < p ^ u → p ∣ t →
          ∃ r : ℕ, 1 ≤ r ∧ r < u ∧ p ^ r ≤ 2 * ((t / p) % p ^ r)) ∧
      2 * N < D * S.card

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2
  have liftCarry (t p r : ℕ) (hd : p ∣ t) (hr : 1 ≤ r)
      (hc : p ^ r ≤ 2 * ((t / p) % p ^ r)) :
      ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (t % p ^ j) := by
    have hdiv : t / p * p = t := Nat.div_mul_cancel hd
    have hmod : t % (p ^ r * p) = ((t / p) % p ^ r) * p := by
      calc
        t % (p ^ r * p) = (t / p * p) % (p ^ r * p) :=
          congrArg (fun n : ℕ => n % (p ^ r * p)) hdiv.symm
        _ = _ := by
          first
          | simpa only [Nat.mul_mod_mul_right]
          | rw [Nat.mul_comm (t / p) p, Nat.mul_comm (p ^ r) p,
                Nat.mul_mod_mul_left, Nat.mul_comm p ((t / p) % p ^ r)]
    refine ⟨r + 1, by omega, ?_⟩
    rw [pow_succ, hmod, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right p hc
  obtain ⟨K, hK⟩ := h1
  obtain ⟨u, D, hu, hD, hrate, hdensity⟩ := h2 K
  refine ⟨2 * D, by omega, ?_⟩
  intro k _hk L
  obtain ⟨N, hNL, large, hlargeRange, hlargeTest, hlargeCount⟩ := hdensity L
  refine ⟨N, hNL, ?_⟩
  let smallFailure (m : ℕ) : Prop :=
    9 ≤ m ∧ m + 9 < N ∧
    ∃ t ∈ Icc (m - 8) (m + 9), ∃ p : ℕ,
      p.Prime ∧ 2 < p ∧ p ^ u ≤ N ∧ p ∣ t ∧
      ∀ r : ℕ, 1 ≤ r → p ^ (r + 1) ≤ N →
        2 * ((t / p) % p ^ r) < p ^ r
  let bad := (range N).filter smallFailure
  let good := large \ bad
  have hbadMem (m : ℕ) : m ∈ bad ↔ m ∈ range N ∧ smallFailure m := by
    simp only [bad, Finset.mem_filter]
  have hbadCount : 3 ^ (u - 1) * bad.card ≤ K * 2 ^ (u - 1) * N :=
    hK u hu N bad (fun m hm => (hbadMem m).mp hm)
  have hscaled : 3 ^ (u - 1) * (D * bad.card) ≤ 3 ^ (u - 1) * N := by
    calc
      3 ^ (u - 1) * (D * bad.card) =
          D * (3 ^ (u - 1) * bad.card) := by ac_rfl
      _ ≤ D * (K * 2 ^ (u - 1) * N) := Nat.mul_le_mul_left D hbadCount
      _ = (D * (K * 2 ^ (u - 1))) * N := by ac_rfl
      _ ≤ 3 ^ (u - 1) * N := Nat.mul_le_mul_right N hrate
  have hloss : D * bad.card ≤ N := by
    apply le_of_not_gt
    intro hgt
    exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left hgt (by positivity))
  have hcover : large.card ≤ good.card + bad.card := by
    have hsubset : large ⊆ good ∪ bad := by
      intro m hm
      by_cases hb : m ∈ bad
      · exact Finset.mem_union.mpr (Or.inr hb)
      · have hg : m ∈ good := Finset.mem_sdiff.mpr ⟨hm, hb⟩
        exact Finset.mem_union.mpr (Or.inl hg)
    exact (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)
  have hsurvive : N < D * good.card := by
    have hsum := Nat.mul_le_mul_left D hcover
    rw [Nat.mul_add] at hsum
    omega
  have hcount : 2 * N < (2 * D) * good.card := by
    rw [Nat.mul_assoc]
    omega
  refine lt_of_lt_of_le hcount (Nat.mul_le_mul_left (2 * D) (Finset.card_le_card ?_))
  intro m hm
  have hmem : m ∈ large ∧ m ∉ bad := Finset.mem_sdiff.mp hm
  obtain ⟨hmLo, hmHi, hmCarry⟩ := hlargeTest m hmem.1
  simp only [Finset.mem_filter]
  refine ⟨hlargeRange hmem.1, hmLo, hmHi, ?_⟩
  intro t ht p hp hpC _hNk hd
  by_cases hcut : N < p ^ u
  · obtain ⟨r, hr, _, hc⟩ := hmCarry t ht p hp hcut hd
    exact liftCarry t p r hd hr hc
  · by_contra hno
    have hpTwo : 2 < p := by omega
    have hfailure : smallFailure m := by
      refine ⟨hmLo, hmHi, t, ht, p, hp, hpTwo, le_of_not_gt hcut, hd, ?_⟩
      intro r hr _hrN
      exact lt_of_not_ge (fun hc => hno (liftCarry t p r hd hr hc))
    exact hmem.2 ((hbadMem m).mpr ⟨hlargeRange hmem.1, hfailure⟩)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2
