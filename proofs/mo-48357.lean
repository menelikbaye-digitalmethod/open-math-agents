import OMAStatements.S_mo_48357

namespace OMA.P_mo_48357

open Finset

lemma main_proof : ∀ (N : ℕ), 0 < N → ∀ (x : ℝ), 1 ≤ x → ∀ (M : ℕ), x * N = M →
    (∑ k ∈ Icc N M, ((N ^ 2 / k : ℕ) : ℝ)) =
      (∑ k ∈ Icc (⌊(N : ℝ) / x⌋₊ + 1) N, ((N ^ 2 / k : ℕ) : ℝ)) + N -
        x * N * Int.fract ((N : ℝ) / x) := by
  intro N hN x hx M hM
  set q : ℕ := ⌊(N : ℝ) / x⌋₊
  have hx0 : (0 : ℝ) < x := by linarith
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNx_nonneg : 0 ≤ (N : ℝ) / x := by positivity
  have hNM : N ≤ M := by
    have : (N : ℝ) ≤ M := by nlinarith
    exact_mod_cast this
  have hqN : q ≤ N := Nat.floor_le_of_le (div_le_self (by positivity) hx)
  have hq_le : (q : ℝ) ≤ (N : ℝ) / x := Nat.floor_le hNx_nonneg
  have hq_lt : (N : ℝ) / x < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hMq_le : M * q ≤ N ^ 2 := by
    have h1 : (M : ℝ) * q ≤ (N : ℝ) ^ 2 := by
      rw [← hM]
      calc x * N * q ≤ x * N * ((N : ℝ) / x) := by gcongr
        _ = (N : ℝ) ^ 2 := by field_simp
    exact_mod_cast h1
  have hN2_lt : N ^ 2 < M * (q + 1) := by
    have h1 : (N : ℝ) ^ 2 < (M : ℝ) * ((q : ℝ) + 1) := by
      rw [← hM]
      have h2 : x * N * ((N : ℝ) / x) = (N : ℝ) ^ 2 := by field_simp
      have h3 : x * N * ((N : ℝ) / x) < x * N * ((q : ℝ) + 1) := by gcongr
      linarith
    exact_mod_cast h1
  have hterm : x * (N : ℝ) * Int.fract ((N : ℝ) / x) = (N : ℝ) ^ 2 - (M : ℝ) * (q : ℝ) := by
    have hfloor : (⌊(N : ℝ) / x⌋ : ℝ) = (q : ℝ) := by
      have : ⌊(N : ℝ) / x⌋ = (q : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by exact_mod_cast hq_le, by exact_mod_cast hq_lt⟩
      exact_mod_cast this
    have h1 : x * (N : ℝ) * ((N : ℝ) / x) = (N : ℝ) ^ 2 := by field_simp
    rw [Int.fract, hfloor]
    linear_combination h1 - q * hM
  have hnat : (∑ k ∈ Icc N M, N ^ 2 / k) + N ^ 2 =
      (∑ j ∈ Icc (q + 1) N, N ^ 2 / j) + N + M * q := by
    have hswap :
        (∑ k ∈ Icc N M, ((Icc 1 N).filter (fun j => k * j ≤ N ^ 2)).card) =
        (∑ j ∈ Icc 1 N, ((Icc N M).filter (fun k => k * j ≤ N ^ 2)).card) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hlhs : (∑ k ∈ Icc N M, ((Icc 1 N).filter (fun j => k * j ≤ N ^ 2)).card) =
        ∑ k ∈ Icc N M, N ^ 2 / k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : 0 < k := by simp only [mem_Icc] at hk; omega
      have hNk : N ≤ k := (mem_Icc.mp hk).1
      have hfilt : (Icc 1 N).filter (fun j => k * j ≤ N ^ 2) = Icc 1 (N ^ 2 / k) := by
        ext j
        simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨h1, _⟩, hmul⟩
          exact ⟨h1, (Nat.le_div_iff_mul_le hk0).mpr (by linarith)⟩
        · rintro ⟨h1, hj⟩
          have hmul : k * j ≤ N ^ 2 := by
            have := (Nat.le_div_iff_mul_le hk0).mp hj
            linarith
          exact ⟨⟨h1, by nlinarith⟩, hmul⟩
      rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]
    have hsplit : Icc 1 N = Icc 1 q ∪ Icc (q + 1) N := by
      ext j; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 q) (Icc (q + 1) N) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [mem_Icc] at hj1 hj2
      omega
    have hrhs1 : (∑ j ∈ Icc 1 q, ((Icc N M).filter (fun k => k * j ≤ N ^ 2)).card) =
        ∑ _j ∈ Icc 1 q, (M + 1 - N) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjq : j ≤ q := (mem_Icc.mp hj).2
      have hfilt : (Icc N M).filter (fun k => k * j ≤ N ^ 2) = Icc N M :=
        Finset.filter_true_of_mem fun k hk =>
          (Nat.mul_le_mul (mem_Icc.mp hk).2 hjq).trans hMq_le
      rw [hfilt, Nat.card_Icc]
    have hrhs2 : (∑ j ∈ Icc (q + 1) N, ((Icc N M).filter (fun k => k * j ≤ N ^ 2)).card) =
        ∑ j ∈ Icc (q + 1) N, (N ^ 2 / j + 1 - N) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [mem_Icc] at hj
      have hj0 : 0 < j := by omega
      have hfilt : (Icc N M).filter (fun k => k * j ≤ N ^ 2) = Icc N (N ^ 2 / j) := by
        ext k
        simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨hNk, _⟩, hmul⟩
          exact ⟨hNk, (Nat.le_div_iff_mul_le hj0).mpr hmul⟩
        · rintro ⟨hNk, hk⟩
          have hmul : k * j ≤ N ^ 2 := (Nat.le_div_iff_mul_le hj0).mp hk
          have hkM : k ≤ M := by
            have : M * (q + 1) ≤ M * j := Nat.mul_le_mul_left M hj.1
            nlinarith
          exact ⟨⟨hNk, hkM⟩, hmul⟩
      rw [hfilt, Nat.card_Icc]
    have hsum : (∑ k ∈ Icc N M, N ^ 2 / k) =
        (∑ _j ∈ Icc 1 q, (M + 1 - N)) + ∑ j ∈ Icc (q + 1) N, (N ^ 2 / j + 1 - N) := by
      rw [← hlhs, hswap, hsplit, Finset.sum_union hdisj, hrhs1, hrhs2]
    have hpad : N * (N - 1) = (∑ _j ∈ Icc 1 q, (N - 1)) + ∑ _j ∈ Icc (q + 1) N, (N - 1) := by
      rw [← Finset.sum_union hdisj, ← hsplit, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have : N + 1 - 1 = N := by omega
      rw [this]
    have hpart1 : (∑ _j ∈ Icc 1 q, (M + 1 - N)) + ∑ _j ∈ Icc 1 q, (N - 1) = M * q := by
      rw [← Finset.sum_add_distrib]
      have : ∀ j ∈ Icc 1 q, (M + 1 - N) + (N - 1) = M := fun _ _ => by omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have : q + 1 - 1 = q := by omega
      rw [this, mul_comm]
    have hpart2 : (∑ j ∈ Icc (q + 1) N, (N ^ 2 / j + 1 - N)) + ∑ _j ∈ Icc (q + 1) N, (N - 1) =
        ∑ j ∈ Icc (q + 1) N, N ^ 2 / j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [mem_Icc] at hj
      have hj0 : 0 < j := by omega
      have hle : N ≤ N ^ 2 / j := (Nat.le_div_iff_mul_le hj0).mpr (by nlinarith)
      omega
    have hN2 : N * (N - 1) + N = N ^ 2 := by
      cases N with
      | zero => omega
      | succ n => rw [Nat.add_sub_cancel]; ring
    linarith
  have hreal : ((∑ k ∈ Icc N M, N ^ 2 / k : ℕ) : ℝ) + (N : ℝ) ^ 2 =
      ((∑ j ∈ Icc (q + 1) N, N ^ 2 / j : ℕ) : ℝ) + (N : ℝ) + (M : ℝ) * (q : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith [hreal, hterm]

end OMA.P_mo_48357

theorem OMA.solution : type_of% @OMA.S_mo_48357.main :=
  OMA.P_mo_48357.main_proof
