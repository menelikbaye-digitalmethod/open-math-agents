import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Step H1 of HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1

The prime-power part and the linear part of the pairwise `W`-tricked correlation are `O(1)`:
for fixed `W`, `r` and shifts the bound may depend on them. The linear part is at most
`(W / N) (#S + ψ(N + m₁) + ψ(N + m₂))`, bounded by Chebyshev's `ψ x ≤ (log 4 + 4) x`. A term of
the prime-power part vanishes unless `n + m₁` or `n + m₂` is a prime power that is not prime, so
the part is at most `(W / N) · 2 log X (ψ X - θ X)` with `X = N + m₁ + m₂`; Mathlib's
`ψ X - θ X ≤ 2 √X log X` and `log X ≤ 4 X^(1/4)` give `log X (ψ X - θ X) ≤ 32 X`.
-/

namespace OMAHLpp

open Finset Real Chebyshev
open ArithmeticFunction hiding log

/-- A shifted sum of `Λ` over `n ∈ S ⊆ (0, N]` restricted to a predicate on the shifted value is at
most the sum of `Λ` over `(0, N + M]` restricted to the same predicate, for `m ≤ M`. -/
theorem shift_le (S : Finset ℕ) (N m M : ℕ) (hS : S ⊆ Finset.Ioc 0 N) (hm : m ≤ M)
    (p : ℕ → Prop) [DecidablePred p] :
    ∑ n ∈ S.filter (fun n => p (n + m)), (Λ (n + m) : ℝ) ≤
      ∑ j ∈ (Finset.Ioc 0 (N + M)).filter p, (Λ j : ℝ) := by
  calc ∑ n ∈ S.filter (fun n => p (n + m)), (Λ (n + m) : ℝ)
      = ∑ j ∈ (S.filter (fun n => p (n + m))).map (addRightEmbedding m), (Λ j : ℝ) := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ j ∈ (Finset.Ioc 0 (N + M)).filter p, (Λ j : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨n, hn, rfl⟩ := Finset.mem_map.1 hj
          rw [Finset.mem_filter] at hn
          have h1 := hS hn.1
          rw [Finset.mem_Ioc] at h1
          rw [Finset.mem_filter, Finset.mem_Ioc]
          simp only [addRightEmbedding_apply]
          exact ⟨⟨by omega, by omega⟩, hn.2⟩
        · intro j _ _; exact vonMangoldt_nonneg

/-- `log X · (ψ X - θ X) ≤ 32 X` for `X ≥ 1`. -/
theorem log_mul_psi_sub_theta_le {X : ℝ} (hX : 1 ≤ X) : log X * (ψ X - θ X) ≤ 32 * X := by
  have hL : 0 ≤ log X := log_nonneg hX
  have hD : ψ X - θ X ≤ 2 * √X * log X := psi_sub_theta_le hX
  have hD0 : 0 ≤ ψ X - θ X := sub_nonneg.2 (theta_le_psi X)
  have h4 : log X ≤ X ^ (1 / 4 : ℝ) / (1 / 4) := log_le_rpow_div (by linarith) (by norm_num)
  have ht0 : 0 ≤ X ^ (1 / 4 : ℝ) := rpow_nonneg (by linarith) _
  have hts : (X ^ (1 / 4 : ℝ)) ^ 2 = √X := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), sqrt_eq_rpow]; norm_num
  have hs0 : 0 ≤ √X := sqrt_nonneg X
  have hss : √X * √X = X := mul_self_sqrt (by linarith)
  have hL4 : log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
    have : X ^ (1 / 4 : ℝ) / (1 / 4) = 4 * X ^ (1 / 4 : ℝ) := by ring
    linarith
  have hL2 : log X * log X ≤ 16 * √X := by
    have := mul_le_mul hL4 hL4 hL (by positivity)
    nlinarith [hts]
  calc log X * (ψ X - θ X) ≤ log X * (2 * √X * log X) := mul_le_mul_of_nonneg_left hD hL
    _ = 2 * √X * (log X * log X) := by ring
    _ ≤ 2 * √X * (16 * √X) := mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ = 32 * (√X * √X) := by ring
    _ = 32 * X := by rw [hss]

end OMAHLpp

open Finset Real Chebyshev in
open ArithmeticFunction hiding log in
open scoped ArithmeticFunction.vonMangoldt in
theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k m _ _ _ _ i₁ i₂ _
  refine Filter.Eventually.of_forall (fun s => ?_)
  intro W r _
  have hW0 : 0 < W := by
    show 0 < 2 * ∏ q ∈ s, (q : ℕ)
    have : 0 < ∏ q ∈ s, (q : ℕ) := Finset.prod_pos (fun q _ => q.2.1.pos)
    omega
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  set a : ℝ := (W.totient : ℝ) / (W : ℝ) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hWr]; exact_mod_cast Nat.totient_le W
  set m₁ := m i₁
  set m₂ := m i₂
  set M := m₁ + m₂ with hM
  set c0 : ℝ := Real.log 4 + 4 with hc0
  have hc0p : 0 < c0 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    rw [hc0]; linarith
  refine ⟨W * (c0 * (2 + 2 * M) + 1) + 64 * W * (1 + M) + 1, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨1, fun N hN => ?_⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r) with hS
  have hSsub : S ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  have hScard : (S.card : ℝ) ≤ N := by
    have := Finset.card_le_card hSsub
    rw [Nat.card_Ioc] at this
    exact_mod_cast (by omega : S.card ≤ N)
  have hXge : (1 : ℝ) ≤ ((N + M : ℕ) : ℝ) := by
    have : 1 ≤ N + M := by omega
    exact_mod_cast this
  -- the shifted sums of `Λ`
  have hpsi : ∀ m' : ℕ, m' ≤ M → ∑ n ∈ S, (Λ (n + m') : ℝ) ≤ c0 * (N + M) := by
    intro m' hm'
    have h := OMAHLpp.shift_le S N m' M hSsub hm' (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.filter_true_of_mem (fun _ _ => trivial)] at h
    have hpsi' : ψ ((N + M : ℕ) : ℝ) ≤ c0 * ((N + M : ℕ) : ℝ) :=
      psi_le_const_mul_self (by positivity)
    rw [Chebyshev.psi, Nat.floor_natCast] at hpsi'
    push_cast at hpsi'
    linarith
  have hnp : ∀ m' : ℕ, m' ≤ M →
      ∑ n ∈ S.filter (fun n => ¬ (n + m').Prime), (Λ (n + m') : ℝ) ≤
        ψ ((N + M : ℕ) : ℝ) - θ ((N + M : ℕ) : ℝ) := by
    intro m' hm'
    have h := OMAHLpp.shift_le S N m' M hSsub hm' (fun j => ¬ j.Prime)
    rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    exact h
  have hkey := OMAHLpp.log_mul_psi_sub_theta_le hXge
  set L := Real.log ((N + M : ℕ) : ℝ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hXge
  set D := ψ ((N + M : ℕ) : ℝ) - θ ((N + M : ℕ) : ℝ) with hDdef
  have h32 : (32 : ℝ) * ((N + M : ℕ) : ℝ) = 32 * ((N : ℝ) + M) := by push_cast; ring
  -- the linear part
  have hlin : |(W : ℝ) / (N : ℝ) * ∑ n ∈ S, (-(a * (Λ (n + m₁) : ℝ)) - a * (Λ (n + m₂) : ℝ) + 1)|
      ≤ W * (c0 * (2 + 2 * M) + 1) := by
    have h1 : |∑ n ∈ S, (-(a * (Λ (n + m₁) : ℝ)) - a * (Λ (n + m₂) : ℝ) + 1)| ≤
        ∑ n ∈ S, ((Λ (n + m₁) : ℝ) + (Λ (n + m₂) : ℝ) + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      have e1 : 0 ≤ (Λ (n + m₁) : ℝ) := vonMangoldt_nonneg
      have e2 : 0 ≤ (Λ (n + m₂) : ℝ) := vonMangoldt_nonneg
      rw [abs_le]
      constructor <;> nlinarith
    have h2 : ∑ n ∈ S, ((Λ (n + m₁) : ℝ) + (Λ (n + m₂) : ℝ) + 1) ≤
        c0 * (N + M) + c0 * (N + M) + N := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have := hpsi m₁ (by omega)
      have := hpsi m₂ (by omega)
      linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ W / N)]
    have h3 : (W : ℝ) / N * |∑ n ∈ S, (-(a * (Λ (n + m₁) : ℝ)) - a * (Λ (n + m₂) : ℝ) + 1)| ≤
        (W : ℝ) / N * (c0 * (N + M) + c0 * (N + M) + N) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    have h4 : (W : ℝ) / N * (c0 * (N + M) + c0 * (N + M) + N) ≤ W * (c0 * (2 + 2 * M) + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
      have hMr : (0 : ℝ) ≤ M := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hNr (by positivity : (0 : ℝ) ≤ W * c0 * M)]
    linarith
  -- the prime-power part
  have hpp : |(W : ℝ) / (N : ℝ) * ∑ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
      else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ)))| ≤ 64 * W * (1 + M) := by
    have hterm : ∀ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
        else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ))) ≤
        (if ¬ (n + m₁).Prime then (Λ (n + m₁) : ℝ) else 0) * L +
        (if ¬ (n + m₂).Prime then (Λ (n + m₂) : ℝ) else 0) * L := by
      intro n hn
      have hn' := hSsub hn
      rw [Finset.mem_Ioc] at hn'
      have e1 : 0 ≤ (Λ (n + m₁) : ℝ) := vonMangoldt_nonneg
      have e2 : 0 ≤ (Λ (n + m₂) : ℝ) := vonMangoldt_nonneg
      have l1 : (Λ (n + m₁) : ℝ) ≤ L := by
        refine vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast (by omega : 0 < n + m₁)) ?_)
        exact_mod_cast (by omega : n + m₁ ≤ N + M)
      have l2 : (Λ (n + m₂) : ℝ) ≤ L := by
        refine vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast (by omega : 0 < n + m₂)) ?_)
        exact_mod_cast (by omega : n + m₂ ≤ N + M)
      have hprod : (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ)) ≤
          (Λ (n + m₁) : ℝ) * (Λ (n + m₂) : ℝ) := by
        have : a * a ≤ 1 := by nlinarith
        nlinarith [mul_nonneg e1 e2]
      by_cases hA : (n + m₁).Prime <;> by_cases hB : (n + m₂).Prime
      · rw [if_pos ⟨hA, hB⟩, if_neg (not_not.2 hA), if_neg (not_not.2 hB)]
        simp
      · rw [if_neg (fun h => hB h.2), if_neg (not_not.2 hA), if_pos hB]
        nlinarith [mul_le_mul_of_nonneg_left l1 e2]
      · rw [if_neg (fun h => hA h.1), if_pos hA, if_neg (not_not.2 hB)]
        nlinarith [mul_le_mul_of_nonneg_left l2 e1]
      · rw [if_neg (fun h => hA h.1), if_pos hA, if_pos hB]
        nlinarith [mul_le_mul_of_nonneg_left l2 e1, mul_nonneg e2 hL0]
    have hsum0 : 0 ≤ ∑ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
        else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ))) := by
      refine Finset.sum_nonneg fun n _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg ha0 vonMangoldt_nonneg) (mul_nonneg ha0 vonMangoldt_nonneg)
    have hsum : ∑ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
        else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ))) ≤ 64 * (N + M) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter,
        ← Finset.sum_filter]
      have h1 := hnp m₁ (by omega)
      have h2 := hnp m₂ (by omega)
      have h3 : ∀ x y : ℝ, x ≤ D → y ≤ D → x * L + y * L ≤ 64 * (N + M) := by
        intro x y hx hy
        have hx' := mul_le_mul_of_nonneg_right hx hL0
        have hy' := mul_le_mul_of_nonneg_right hy hL0
        have hk : D * L ≤ 32 * ((N : ℝ) + M) := by rw [mul_comm D L, ← h32]; exact hkey
        linarith
      exact h3 _ _ h1 h2
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ W / N), abs_of_nonneg hsum0]
    have h5 : (W : ℝ) / N * ∑ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
        else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ))) ≤ (W : ℝ) / N * (64 * (N + M)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h6 : (W : ℝ) / N * (64 * (N + M)) ≤ 64 * W * (1 + M) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
      have hMr : (0 : ℝ) ≤ M := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hNr (by positivity : (0 : ℝ) ≤ 64 * W * M)]
    linarith
  have := add_le_add hpp hlin
  linarith
