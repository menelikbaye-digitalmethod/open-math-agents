import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2
import Mathlib

/-!
# Shift averaging for reciprocal sums of a colour class

Step H1 of reduction R3.H2.R15.H2.R2 of Erdős 142 (reduction by @bennybuoy): for C > 0 there is
ε > 0 such that for every M and all large N, for every colouring c of ℕ with ⌈C log N⌉ colours
and every A ⊆ [1, N] with |A| ≥ N/2, some translate T of part of a colour class of A lies above M
and has Σ_{x ∈ T} 1/x ≥ ε. A double-counting argument, with ε = 1/(16C).

Proof. For a colour j and a shift s < N let T(j, s) be the set of x in (M + 1, N] with x + s in A
of colour j. Summing Σ_{x ∈ T(j,s)} 1/x over j and s gives Σ_{M+1 < x ≤ N} (1/x) · #{s < N :
x + s ∈ A}. For x ≤ N/4 at most x elements of A are not of the form x + s, so the count is at
least |A| - x ≥ N/4, and Σ_{M+1 < x ≤ N/4} 1/x ≥ log (N/4) - log (M + 2) (`harm_lb`). So the
total is at least (N/4)(log N - log 4 - log (M + 2)). If every T(j, s) had reciprocal sum below
1/(16C), the total would be below N ⌈C log N⌉ / (16C) ≤ N (log N / 16 + 1/(16C)), which is
smaller once log N ≥ 4 (3 + log (M + 2)) + 1/C.
-/

namespace OMAHarm

/-- Σ_{M < x ≤ Q} 1/x ≥ log (Q + 1) - log (M + 1). -/
theorem harm_lb (M : ℕ) : ∀ Q : ℕ, M ≤ Q →
    Real.log ((Q : ℝ) + 1) - Real.log ((M : ℝ) + 1)
      ≤ ∑ x ∈ Finset.Ioc M Q, ((x : ℝ))⁻¹ := by
  intro Q hQ
  induction Q, hQ using Nat.le_induction with
  | base => simp
  | succ Q hQ ih =>
    rw [Finset.sum_Ioc_succ_top hQ]
    have hq : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
    have h1 : Real.log (((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1))
        ≤ ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have h2 : ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) - 1 = ((Q : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    push_cast
    linarith

/-- For x ≥ 1 and A ⊆ [1, N], all but at most x elements of A are of the form x + s, s < N. -/
theorem shift_count (N x : ℕ) (hx : 1 ≤ x) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    A.card ≤ x + ((Finset.range N).filter (fun s => x + s ∈ A)).card := by
  have h1 : (A.filter (fun y => y < x)).card ≤ x := by
    calc (A.filter (fun y => y < x)).card ≤ (Finset.range x).card :=
          Finset.card_le_card (fun y hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
      _ = x := Finset.card_range x
  have h2 : (A.filter (fun y => ¬ y < x)).card
      ≤ ((Finset.range N).filter (fun s => x + s ∈ A)).card := by
    apply Finset.card_le_card_of_injOn (fun y => y - x)
    · intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      have hy3 := Finset.mem_Icc.mp (hA hy1)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
      · show y - x < N
        omega
      · show x + (y - x) ∈ A
        rw [Nat.add_sub_cancel' (by omega)]
        exact hy1
    · intro y hy y' hy' heq
      have hy2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have hy2' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy')).2
      have heq' : y - x = y' - x := heq
      omega
  have h3 := Finset.card_filter_add_card_filter_not (s := A) (fun y => y < x)
  omega

/-- Averaging over shifts and colours: some colour class of A, shifted down by some s, has
reciprocal sum at least 1/(16C) on (M + 1, N]. -/
theorem key (C : ℝ) (hC : 0 < C) (M N : ℕ)
    (hlog : 4 * (3 + Real.log ((M : ℝ) + 2)) + 1 / C ≤ Real.log (N : ℝ))
    (hN : 4 * (M + 1) + 4 ≤ N) (K : ℕ) (hK : (K : ℝ) ≤ C * Real.log (N : ℝ) + 1)
    (c : ℕ → Fin K) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hAc : N ≤ 2 * A.card) :
    ∃ (j : Fin K) (s : ℕ), 1 / (16 * C) ≤
      ∑ x ∈ (Finset.Ioc (M + 1) N).filter (fun x => x + s ∈ A ∧ c (x + s) = j),
        ((x : ℝ))⁻¹ := by
  classical
  by_contra hcon
  push Not at hcon
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hfib : ∀ s : ℕ, ∑ j : Fin K,
      ∑ x ∈ (Finset.Ioc (M + 1) N).filter (fun x => x + s ∈ A ∧ c (x + s) = j), ((x : ℝ))⁻¹
      = ∑ x ∈ (Finset.Ioc (M + 1) N).filter (fun x => x + s ∈ A), ((x : ℝ))⁻¹ := by
    intro s
    rw [← Finset.sum_fiberwise ((Finset.Ioc (M + 1) N).filter (fun x => x + s ∈ A))
      (fun x => c (x + s)) (fun x => ((x : ℝ))⁻¹)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.filter_filter]
  have hup : ∑ s ∈ Finset.range N,
      ∑ x ∈ (Finset.Ioc (M + 1) N).filter (fun x => x + s ∈ A), ((x : ℝ))⁻¹
      ≤ N * (K / (16 * C)) := by
    calc ∑ s ∈ Finset.range N,
          ∑ x ∈ (Finset.Ioc (M + 1) N).filter (fun x => x + s ∈ A), ((x : ℝ))⁻¹
        = ∑ s ∈ Finset.range N, ∑ j : Fin K,
            ∑ x ∈ (Finset.Ioc (M + 1) N).filter (fun x => x + s ∈ A ∧ c (x + s) = j),
              ((x : ℝ))⁻¹ := Finset.sum_congr rfl (fun s _ => (hfib s).symm)
      _ ≤ ∑ s ∈ Finset.range N, ∑ j : Fin K, 1 / (16 * C) :=
          Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun j _ => (hcon j s).le))
      _ = N * (K / (16 * C)) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  have hswap : ∑ s ∈ Finset.range N,
      ∑ x ∈ (Finset.Ioc (M + 1) N).filter (fun x => x + s ∈ A), ((x : ℝ))⁻¹
      = ∑ x ∈ Finset.Ioc (M + 1) N,
          (((Finset.range N).filter (fun s => x + s ∈ A)).card : ℝ) * ((x : ℝ))⁻¹ := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : Finset.Ioc (M + 1) (N / 4) ⊆ Finset.Ioc (M + 1) N :=
    Finset.Ioc_subset_Ioc_right (Nat.div_le_self N 4)
  have hlow : (N : ℝ) / 4 * ∑ x ∈ Finset.Ioc (M + 1) (N / 4), ((x : ℝ))⁻¹
      ≤ ∑ x ∈ Finset.Ioc (M + 1) N,
          (((Finset.range N).filter (fun s => x + s ∈ A)).card : ℝ) * ((x : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    calc ∑ x ∈ Finset.Ioc (M + 1) (N / 4), (N : ℝ) / 4 * ((x : ℝ))⁻¹
        ≤ ∑ x ∈ Finset.Ioc (M + 1) (N / 4),
            (((Finset.range N).filter (fun s => x + s ∈ A)).card : ℝ) * ((x : ℝ))⁻¹ := by
          apply Finset.sum_le_sum
          intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_Ioc.mp hx
          have h1 := shift_count N x (by omega) A hA
          have h2 : 4 * x ≤ N := by omega
          have h1R : (A.card : ℝ)
              ≤ x + (((Finset.range N).filter (fun s => x + s ∈ A)).card : ℝ) := by
            exact_mod_cast h1
          have h2R : 4 * (x : ℝ) ≤ N := by exact_mod_cast h2
          have h3R : (N : ℝ) ≤ 2 * A.card := by exact_mod_cast hAc
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
  have hharm := harm_lb (M + 1) (N / 4) (by omega)
  have hq : (N : ℝ) / 4 ≤ ((N / 4 : ℕ) : ℝ) + 1 := by
    have h1 : N < 4 * (N / 4 + 1) := by omega
    have hR : (N : ℝ) < 4 * (((N / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    linarith
  have hlq : Real.log ((N : ℝ) / 4) ≤ Real.log (((N / 4 : ℕ) : ℝ) + 1) :=
    Real.log_le_log (by positivity) hq
  have hl4 : Real.log 4 ≤ 2 := by
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hdiv : Real.log ((N : ℝ) / 4) = Real.log N - Real.log 4 :=
    Real.log_div hNpos.ne' (by norm_num)
  have hm : ((M + 1 : ℕ) : ℝ) + 1 = (M : ℝ) + 2 := by
    push_cast
    ring
  rw [hm] at hharm
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hlm : 0 ≤ Real.log ((M : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hS : Real.log N - Real.log 4 - Real.log ((M : ℝ) + 2)
      ≤ ∑ x ∈ Finset.Ioc (M + 1) (N / 4), ((x : ℝ))⁻¹ := by linarith
  have hchain : (N : ℝ) * ((Real.log N - Real.log 4 - Real.log ((M : ℝ) + 2)) / 4)
      ≤ N * (K / (16 * C)) := by
    calc (N : ℝ) * ((Real.log N - Real.log 4 - Real.log ((M : ℝ) + 2)) / 4)
        = (N : ℝ) / 4 * (Real.log N - Real.log 4 - Real.log ((M : ℝ) + 2)) := by ring
      _ ≤ (N : ℝ) / 4 * ∑ x ∈ Finset.Ioc (M + 1) (N / 4), ((x : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ ≤ _ := hlow
      _ = _ := hswap.symm
      _ ≤ _ := hup
  have hbr := le_of_mul_le_mul_left hchain hNpos
  have hK2 : (K : ℝ) / (16 * C) ≤ (C * Real.log N + 1) / (16 * C) :=
    div_le_div_of_nonneg_right hK (by positivity)
  have e : (C * Real.log N + 1) / (16 * C) = Real.log N / 16 + 1 / C / 16 := by
    field_simp
  have hCpos : 0 < 1 / C := by positivity
  linarith

end OMAHarm

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2.H1 := by
  intro C hC
  refine ⟨1 / (16 * C), by positivity, fun M => ?_⟩
  have hx : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (Filter.eventually_ge_atTop
      (4 * (3 + Real.log ((M : ℝ) + 2)) + 1 / C)),
    Filter.eventually_ge_atTop (4 * (M + 1) + 4)] with N hlog hNbig c A hA hAc
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hlm : 0 ≤ Real.log ((M : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hCpos : 0 < 1 / C := by positivity
  have hlogpos : 0 ≤ C * Real.log (N : ℝ) := mul_nonneg hC.le (by linarith)
  have hK : ((⌈C * Real.log (N : ℝ)⌉₊ : ℕ) : ℝ) ≤ C * Real.log (N : ℝ) + 1 :=
    (Nat.ceil_lt_add_one hlogpos).le
  obtain ⟨j, s, hjs⟩ := OMAHarm.key C hC M N hlog hNbig _ hK c A hA hAc
  refine ⟨_, s, 0, j, ?_, hjs, ?_⟩
  · intro x hx
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1
    omega
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    exact ⟨x + s, h.1, rfl, h.2⟩
