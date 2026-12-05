import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1

/-!
Use the ordinary cardinality of the prime pairs instead of the two Möbius
divisor sums. For large arguments each admissible pair has the form
`(q,p) = (6*k+1,12*k+1)`, and its logarithmic weight is comparable to
the square of the logarithm of the lower endpoint.
-/

open Filter MeasureTheory
open scoped BigOperators Interval

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2

private theorem integral_cos_int (k : ℤ) :
    (∫ θ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * θ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hcoef : 2 * Real.pi * (k : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.cos hcoef, integral_cos]
  rw [mul_one, mul_zero, Real.sin_zero, sub_zero, if_neg hk]
  have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
    convert Real.sin_int_mul_pi (2 * k) using 2
    push_cast
    ring
  rw [hsin, smul_zero]

/-- Orthogonality leaves exactly the pairs that satisfy the affine linear equation. -/
private theorem orthogonality (N : ℕ) :
    (∫ θ in (0 : ℝ)..1,
      ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
          Real.log p * Real.log q * Real.cos (2 * Real.pi * ((p : ℝ) + 1 - 2 * q) * θ)) =
      ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
          if p + 1 = 2 * q then Real.log p * Real.log q else 0 := by
  classical
  rw [intervalIntegral.integral_finsetSum (fun p _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  apply Finset.sum_congr rfl
  intro p _
  rw [intervalIntegral.integral_finsetSum (fun q _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  apply Finset.sum_congr rfl
  intro q _
  rw [intervalIntegral.integral_const_mul]
  have hcast : ((p : ℝ) + 1 - 2 * q) = (((p : ℤ) + 1 - 2 * q : ℤ) : ℝ) := by
    push_cast
    rfl
  have heq : ((p : ℤ) + 1 - 2 * q = 0) ↔ p + 1 = 2 * q := by omega
  rw [hcast, integral_cos_int]
  simp only [heq]
  split <;> simp

private theorem prime_pair_residue {q : ℕ} (hq : q.Prime) (hgt : 3 < q)
    (hp : (2 * q - 1).Prime) : q % 6 = 1 := by
  have hodd := (Nat.odd_iff.mp (hq.odd_of_ne_two (by omega)))
  have hno (m : ℕ) (hm : m.Prime) (hm3 : 3 < m) : m % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hm).mp (Nat.dvd_of_mod_eq_zero h) with hh | hh <;> omega
  have hq3 := hno q hq hgt
  have hp3 := hno (2 * q - 1) hp (by omega)
  have hq3' : q % 3 = 1 := by
    by_contra h
    have ht : q % 3 = 2 := by omega
    have he : 2 * q - 1 = 3 * (2 * (q / 3) + 1) := by omega
    exact hp3 (by rw [he]; simp)
  have h6odd : q % 6 % 2 = 1 := by
    rwa [Nat.mod_mod_of_dvd q (by decide : 2 ∣ 6)]
  have h6three : q % 6 % 3 = 1 := by
    rwa [Nat.mod_mod_of_dvd q (by decide : 3 ∣ 6)]
  have h6lt : q % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases h6 : q % 6 <;> norm_num at h6odd <;> norm_num at h6three
  decide

private theorem pair_q_image {N : ℕ} (hN : 8 ≤ N) :
    (((Finset.range (N + 1)).filter
      (fun k => (6 * k + 1).Prime ∧ (12 * k + 1).Prime ∧ N ≤ 12 * k + 1 ∧ 6 * k + 1 ≤ N)).map
      (⟨fun k => 6 * k + 1, fun a b h => by
        change 6 * a + 1 = 6 * b + 1 at h
        omega⟩ : ℕ ↪ ℕ)) =
    (((Finset.Icc 1 N).filter Nat.Prime).filter
      (fun q => N ≤ 2 * q - 1 ∧ (2 * q - 1).Prime)) := by
  ext q
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨k, ⟨_, hq, hp, hlo, hhi⟩, rfl⟩
    change ((1 ≤ 6 * k + 1 ∧ 6 * k + 1 ≤ N) ∧ (6 * k + 1).Prime) ∧
      N ≤ 2 * (6 * k + 1) - 1 ∧ (2 * (6 * k + 1) - 1).Prime
    have he : 2 * (6 * k + 1) - 1 = 12 * k + 1 := by omega
    rw [he]
    exact ⟨⟨⟨by omega, hhi⟩, hq⟩, hlo, hp⟩
  · rintro ⟨⟨⟨_, hqN⟩, hq⟩, hlo, hp⟩
    have hq6 := prime_pair_residue hq (by omega : 3 < q) hp
    let k := q / 6
    have he : 6 * k + 1 = q := by dsimp [k]; omega
    have he' : 12 * k + 1 = 2 * q - 1 := by omega
    refine ⟨k, ⟨by dsimp [k]; omega, ?_, ?_, ?_, ?_⟩, he⟩
    · rwa [he]
    · rwa [he']
    · rwa [he']
    · rwa [he]

private theorem weighted_diagonal (N : ℕ) (hN : 8 ≤ N) :
    (∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
       ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
         if p + 1 = 2 * q then Real.log p * Real.log q else 0) =
    ∑ k ∈ (Finset.range (N + 1)).filter
      (fun k => (6 * k + 1).Prime ∧ (12 * k + 1).Prime ∧ N ≤ 12 * k + 1 ∧ 6 * k + 1 ≤ N),
      Real.log ((12 * k + 1 : ℕ) : ℝ) * Real.log ((6 * k + 1 : ℕ) : ℝ) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
        (fun q => N ≤ 2 * q - 1 ∧ (2 * q - 1).Prime),
        Real.log ((2 * q - 1 : ℕ) : ℝ) * Real.log q := by
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hq
      have hqN := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      have he (p : ℕ) : (p + 1 = 2 * q) ↔ p = 2 * q - 1 := by omega
      simp_rw [he, Finset.sum_ite_eq']
      have hle : 2 * q - 1 ≤ 2 * N := by omega
      simp only [Finset.mem_filter, Finset.mem_Icc, hle, and_true]
    _ = _ := by
      rw [← pair_q_image hN, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro k _
      change Real.log ((2 * (6 * k + 1) - 1 : ℕ) : ℝ) * Real.log ((6 * k + 1 : ℕ) : ℝ) = _
      rw [show 2 * (6 * k + 1) - 1 = 12 * k + 1 by omega]

private theorem pair_log_lower {N k : ℕ} (hN : 2 ^ 20 ≤ N) (hp : N ≤ 12 * k + 1) :
    (19 / 20 : ℝ) * Real.log N ^ 2 ≤
      Real.log ((12 * k + 1 : ℕ) : ℝ) * Real.log ((6 * k + 1 : ℕ) : ℝ) := by
  have hNpos : 0 < N := lt_of_lt_of_le (by decide) hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hN1 : 1 ≤ N := hNpos
  have hLg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hpow : (2 : ℝ) ^ (20 : ℕ) ≤ N := by exact_mod_cast hN
  have h20 := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h20
  norm_num at h20
  have hNp : Real.log (N : ℝ) ≤ Real.log ((12 * k + 1 : ℕ) : ℝ) :=
    Real.log_le_log hNR (by exact_mod_cast hp)
  have hhalf : (N : ℝ) / 2 ≤ ((6 * k + 1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast (show N ≤ (6 * k + 1) * 2 by omega)
  have hq := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) / 2) hhalf
  rw [Real.log_div hNR.ne' (by norm_num)] at hq
  have hq' : (19 / 20 : ℝ) * Real.log N ≤ Real.log ((6 * k + 1 : ℕ) : ℝ) := by
    linarith only [h20, hq]
  calc
    _ = Real.log N * ((19 / 20 : ℝ) * Real.log N) := by ring
    _ ≤ _ := mul_le_mul hNp hq' (mul_nonneg (by norm_num) hLg) (hLg.trans hNp)

private theorem weighted_lower {N : ℕ} (hN : 2 ^ 20 ≤ N)
    (hcount : (N : ℝ) / 3 ≤
      (((Finset.range (N + 1)).filter (fun k =>
        (6 * k + 1).Prime ∧ (12 * k + 1).Prime ∧ N ≤ 12 * k + 1 ∧ 6 * k + 1 ≤ N)).card : ℝ) *
      Real.log N ^ 2) :
    (19 / 60 : ℝ) * N ≤
      ∫ θ in (0 : ℝ)..1,
        ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
          ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
            Real.log p * Real.log q * Real.cos (2 * Real.pi * ((p : ℝ) + 1 - 2 * q) * θ) := by
  have hN8 : 8 ≤ N := (by decide : 8 ≤ 2 ^ 20).trans hN
  rw [orthogonality, weighted_diagonal N hN8]
  let G := (Finset.range (N + 1)).filter (fun k =>
    (6 * k + 1).Prime ∧ (12 * k + 1).Prime ∧ N ≤ 12 * k + 1 ∧ 6 * k + 1 ≤ N)
  have hweights :
      (∑ _k ∈ G, (19 / 20 : ℝ) * Real.log N ^ 2) ≤
        ∑ k ∈ G, Real.log ((12 * k + 1 : ℕ) : ℝ) * Real.log ((6 * k + 1 : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    exact pair_log_lower hN (Finset.mem_filter.mp hk).2.2.2.1
  change _ ≤ ∑ k ∈ G, _
  apply le_trans _ hweights
  rw [Finset.sum_const, nsmul_eq_mul]
  change _ ≤ (G.card : ℝ) * Real.log N ^ 2 at hcount
  have hm := mul_le_mul_of_nonneg_left hcount (by norm_num : (0 : ℝ) ≤ 19 / 20)
  linear_combination hm

/-- A one-sided upper bound on the major-arc integral. -/
def H1 : Prop :=
  let F (N : ℕ) (θ : ℝ) :=
    ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Real.log p * Real.log q * Real.cos (2 * Real.pi * ((p : ℝ) + 1 - 2 * q) * θ)
  let A (N : ℕ) : Set ℝ :=
    Set.Icc 0 1 ∩ ⋃ b : ℕ, ⋃ a : ℕ,
      ⋃ (_ : 0 < b ∧ (b : ℝ) ≤ Real.log N ^ 2 ∧ a ≤ b ∧ Nat.Coprime a b),
        Set.Icc ((a : ℝ) / b - Real.log N ^ 2 / N) ((a : ℝ) / b + Real.log N ^ 2 / N)
  ∀ᶠ N : ℕ in atTop, (∫ θ in A N, F N θ) ≤ (4 / 5 : ℝ) * N

/-- A lower bound for the ordinary cardinality of admissible pairs. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, (N : ℝ) / 3 ≤
    (((Finset.range (N + 1)).filter (fun k =>
      (6 * k + 1).Prime ∧ (12 * k + 1).Prime ∧ N ≤ 12 * k + 1 ∧ 6 * k + 1 ≤ N)).card : ℝ) *
    Real.log N ^ 2

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1.H2 := by
  intro hmajor hcount
  let F (N : ℕ) (θ : ℝ) :=
    ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Real.log p * Real.log q * Real.cos (2 * Real.pi * ((p : ℝ) + 1 - 2 * q) * θ)
  let A (N : ℕ) : Set ℝ :=
    Set.Icc 0 1 ∩ ⋃ b : ℕ, ⋃ a : ℕ,
      ⋃ (_ : 0 < b ∧ (b : ℝ) ≤ Real.log N ^ 2 ∧ a ≤ b ∧ Nat.Coprime a b),
        Set.Icc ((a : ℝ) / b - Real.log N ^ 2 / N) ((a : ℝ) / b + Real.log N ^ 2 / N)
  change ∀ᶠ N : ℕ in atTop, -(N : ℝ) / 2 < ∫ θ in Set.Icc 0 1 \ A N, F N θ
  change ∀ᶠ N : ℕ in atTop, (∫ θ in A N, F N θ) ≤ (4 / 5 : ℝ) * N at hmajor
  unfold H2 at hcount
  filter_upwards [hmajor, hcount, eventually_ge_atTop (2 ^ 20 : ℕ)] with N hM hC hN
  have meas : MeasurableSet (A N) := by
    apply measurableSet_Icc.inter
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => measurableSet_Icc
  have cont : Continuous (F N) := by unfold F; fun_prop
  have hW : (19 / 60 : ℝ) * N ≤ ∫ θ in (0 : ℝ)..1, F N θ := weighted_lower hN hC
  rw [setIntegral_sdiff meas cont.integrableOn_Icc (show A N ⊆ Set.Icc 0 1 from Set.inter_subset_left),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hpos : (0 : ℝ) < N := by
    exact_mod_cast ((by decide : 0 < (2 ^ 20 : ℕ)).trans_le hN)
  linarith only [hM, hW, hpos]

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2
