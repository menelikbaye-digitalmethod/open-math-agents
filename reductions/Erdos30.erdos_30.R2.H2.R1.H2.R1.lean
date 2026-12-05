import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1

-- Reduction Erdos30.erdos_30.R2.H2.R1.H2.R1 of step Erdos30.erdos_30.R2.H2.R1.H2
-- Credit: @Lexovian

/-!
# Duality from sub-quarter `Erdos30.h` upper bounds to subpolynomial Sidon diameter bounds

The target step `OMA.R_Erdos30_erdos_30_R2_H2_R1.H2` asks whether for every `0 < η ≤ 1/2`,
every sufficiently large finite Sidon set `A ⊆ ℕ` admits `x, y ∈ A` with
`|A|^2 - |A|^(1 + η) ≤ y - x`.

We reduce this cleanly into two independent ingredients:
- `H1`: Translation-invariant Sidon packing and quadratic span theorem — every finite Sidon set
  `A ⊆ ℕ` with `2 ≤ |A|` admits extreme marks `x ≤ y` in `A` satisfying both Erdős–Turán's
  off-diagonal bound `|A|(|A| - 1) ≤ 2(y - x)` and the shifted interval bound
  `|A| ≤ Erdos30.h (y - x + 1)`.
- `H2`: Sub-quarter `Erdos30.h` upper bound on `0 < δ < 1/4` (`h(N) ≤ √N + N^δ` eventually).

Inside `main`, choosing `δ = η / 3 ∈ (0, 1/6] ⊂ (0, 1/4)` resolves the entire interval
`0 < η ≤ 1/2` (including the endpoint `η = 1/2` automatically, since `2δ = 2η/3 < η`).
-/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R1

open Filter

/-- Translation-invariant Sidon span and interval-packing bound for arbitrary finite Sidon
subsets `A ⊆ ℕ` with `2 ≤ |A|`. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → 2 ≤ A.card →
    ∃ x ∈ A, ∃ y ∈ A, x ≤ y ∧
      A.card * (A.card - 1) ≤ 2 * (y - x) ∧
      A.card ≤ Erdos30.h (y - x + 1)

/-- Sub-quarter `Erdos30.h` upper bound on `0 < δ < 1/4`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / 4 → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (Erdos30.h N : ℝ) ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ δ

section Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1.H2 := by
  intro h1 h2 η hη0 hη1
  let δ : ℝ := η / 3
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ4 : δ < (1 : ℝ) / 4 := by dsimp [δ]; linarith
  have h2δ_le : 2 * δ ≤ 1 := by dsimp [δ]; linarith
  obtain ⟨M, hM⟩ := h2 δ hδ0 hδ4
  have hgap : 0 < η - 2 * δ := by dsimp [δ]; linarith
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) ^ (η - 2 * δ)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (3 : ℝ))
  refine ⟨max (max (2 * M + 4) K1) 4, fun A hA hKA => ?_⟩
  have hkM : 2 * M + 4 ≤ A.card := (le_max_left _ _).trans ((le_max_left _ _).trans hKA)
  have hk1 : K1 ≤ A.card := (le_max_right _ _).trans ((le_max_left _ _).trans hKA)
  have hk4 : 4 ≤ A.card := (le_max_right _ _).trans hKA
  obtain ⟨x, hx, y, hy, hxy, hquad, hpack⟩ := h1 A hA (by omega)
  refine ⟨x, hx, y, hy, ?_⟩
  set D : ℕ := y - x
  have hsub : (y : ℝ) - (x : ℝ) = (D : ℝ) := by
    dsimp [D]
    exact (Nat.cast_sub hxy).symm
  rw [hsub]
  have hk_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
  have hk_ge1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ A.card)
  by_cases hbig : A.card ^ 2 ≤ D
  · have hbigR : (A.card : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast hbig
    have hnn : (0 : ℝ) ≤ (A.card : ℝ) ^ (1 + η) := Real.rpow_nonneg hk_pos.le (1 + η)
    linarith
  · push Not at hbig
    have hN_le : D + 1 ≤ A.card ^ 2 := by omega
    have hMN : M ≤ D + 1 := by
      have h3k : 3 * A.card ≤ A.card * (A.card - 1) := by
        have hk3 : 3 ≤ A.card - 1 := by omega
        calc
          3 * A.card = A.card * 3 := Nat.mul_comm 3 A.card
          _ ≤ A.card * (A.card - 1) := Nat.mul_le_mul_left A.card hk3
      omega
    have hhR : (A.card : ℝ) ≤ (Erdos30.h (D + 1) : ℝ) := by exact_mod_cast hpack
    have hup := hM (D + 1) hMN
    have hN_leR : ((D + 1 : ℕ) : ℝ) ≤ ((A.card ^ 2 : ℕ) : ℝ) := by exact_mod_cast hN_le
    have hpow_le : ((D + 1 : ℕ) : ℝ) ^ δ ≤ (A.card : ℝ) ^ (2 * δ) := by
      calc
        ((D + 1 : ℕ) : ℝ) ^ δ ≤ ((A.card ^ 2 : ℕ) : ℝ) ^ δ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hN_leR hδ0.le
        _ = ((A.card : ℝ) ^ (2 : ℕ)) ^ δ := by push_cast; rfl
        _ = (A.card : ℝ) ^ (2 * δ) := by
          rw [← Real.rpow_natCast (A.card : ℝ) 2, ← Real.rpow_mul hk_pos.le]
          ring_nf
    have hdiff_le_sqrt : (A.card : ℝ) - (A.card : ℝ) ^ (2 * δ) ≤ Real.sqrt ((D + 1 : ℕ) : ℝ) := by
      linarith
    have h2δ_le_k : (A.card : ℝ) ^ (2 * δ) ≤ (A.card : ℝ) := by
      calc
        (A.card : ℝ) ^ (2 * δ) ≤ (A.card : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk_ge1 h2δ_le
        _ = (A.card : ℝ) := Real.rpow_one _
    have hdiff_nn : 0 ≤ (A.card : ℝ) - (A.card : ℝ) ^ (2 * δ) := by linarith
    have hsq : ((A.card : ℝ) - (A.card : ℝ) ^ (2 * δ)) ^ 2 ≤ ((D + 1 : ℕ) : ℝ) := by
      have hmul := mul_self_le_mul_self hdiff_nn hdiff_le_sqrt
      have hsqrt_sq : Real.sqrt ((D + 1 : ℕ) : ℝ) * Real.sqrt ((D + 1 : ℕ) : ℝ) = ((D + 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      nlinarith
    push_cast at hsq
    have hpow_ge1 : (1 : ℝ) ≤ (A.card : ℝ) ^ (2 * δ) :=
      Real.one_le_rpow hk_ge1 (by linarith)
    have hk_pow_ge4 : (4 : ℝ) ≤ (A.card : ℝ) * (A.card : ℝ) ^ (2 * δ) := by
      have hk4R : (4 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hk4
      nlinarith
    have hmul_pow : (A.card : ℝ) * (A.card : ℝ) ^ (2 * δ) = (A.card : ℝ) ^ (1 + 2 * δ) := by
      rw [Real.rpow_add hk_pos, Real.rpow_one]
    have h3 : (3 : ℝ) ≤ (A.card : ℝ) ^ (η - 2 * δ) := hK1 A.card hk1
    have h3_le_pow : 3 * (A.card : ℝ) ^ (1 + 2 * δ) ≤ (A.card : ℝ) ^ (1 + η) := by
      calc
        3 * (A.card : ℝ) ^ (1 + 2 * δ)
            ≤ (A.card : ℝ) ^ (η - 2 * δ) * (A.card : ℝ) ^ (1 + 2 * δ) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hk_pos.le _)
        _ = (A.card : ℝ) ^ ((η - 2 * δ) + (1 + 2 * δ)) := (Real.rpow_add hk_pos _ _).symm
        _ = (A.card : ℝ) ^ (1 + η) := by ring_nf
    have hsq_nonneg : 0 ≤ ((A.card : ℝ) ^ (2 * δ)) ^ 2 := sq_nonneg _
    have hexpand : ((A.card : ℝ) - (A.card : ℝ) ^ (2 * δ)) ^ 2 =
        (A.card : ℝ) ^ 2 - 2 * ((A.card : ℝ) * (A.card : ℝ) ^ (2 * δ)) +
          ((A.card : ℝ) ^ (2 * δ)) ^ 2 := by ring
    rw [hexpand] at hsq
    nlinarith

end Proof

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R1
