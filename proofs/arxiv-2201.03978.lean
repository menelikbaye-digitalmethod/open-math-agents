import OMAStatements.S_arxiv_2201_03978
import Mathlib

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_03978.main := by
  intro X H G D _ _ _ _ _ _ _ _ velocity gradient divergence u transport force dualNorm k ν hk hν ε hε M hskew hdual hstep
  have step : ∀ n ∈ Finset.range M,
      (‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 +
          k * ν * ‖gradient (u (n + 1))‖ ^ 2 +
          k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2) =
        k * force (n + 1) (u (n + 1)) -
          (‖velocity (u (n + 1))‖ ^ 2 / 2 - ‖velocity (u n)‖ ^ 2 / 2) := by
    intro n hn
    have hn' : n < M := Finset.mem_range.mp hn
    have h := hstep n hn' (u (n + 1))
    rw [hskew] at h
    have hA : ⟪velocity (u (n + 1)) - velocity (u n), velocity (u (n + 1))⟫ =
        (‖velocity (u (n + 1))‖ ^ 2 - ‖velocity (u n)‖ ^ 2 +
          ‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2) / 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm]
      ring
    rw [hA, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    have hεn := hε (n + 1)
    have h2 := congrArg (fun t => k * t) h
    have e : k * ((‖velocity (u (n + 1))‖ ^ 2 - ‖velocity (u n)‖ ^ 2 +
          ‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2) / 2 / k + 0 +
          ν * ‖gradient (u (n + 1))‖ ^ 2 + ‖divergence (u (n + 1))‖ ^ 2 / ε (n + 1)) =
        (‖velocity (u (n + 1))‖ ^ 2 - ‖velocity (u n)‖ ^ 2 +
          ‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2) / 2 +
          k * ν * ‖gradient (u (n + 1))‖ ^ 2 + k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2 := by
      field_simp
      ring
    rw [e] at h2
    linarith
  have part1 : ‖velocity (u M)‖ ^ 2 / 2 +
        (∑ n ∈ Finset.range M, (‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 +
          k * ν * ‖gradient (u (n + 1))‖ ^ 2 +
          k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2)) =
        ‖velocity (u 0)‖ ^ 2 / 2 +
          (∑ n ∈ Finset.range M, k * force (n + 1) (u (n + 1))) := by
    rw [Finset.sum_congr rfl step, Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun n => ‖velocity (u n)‖ ^ 2 / 2)]
    ring
  refine ⟨part1, ?_⟩
  have bound : ∀ n ∈ Finset.range M,
      (‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 +
          k * ν / 2 * ‖gradient (u (n + 1))‖ ^ 2 +
          k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2) ≤
        (‖velocity (u (n + 1)) - velocity (u n)‖ ^ 2 / 2 +
          k * ν * ‖gradient (u (n + 1))‖ ^ 2 +
          k / ε (n + 1) * ‖divergence (u (n + 1))‖ ^ 2) -
          k * force (n + 1) (u (n + 1)) + k / (2 * ν) * dualNorm (n + 1) ^ 2 := by
    intro n _
    obtain ⟨hD0, hD⟩ := (hdual (n + 1)).1
    have hf := hD (u (n + 1))
    have hf' : force (n + 1) (u (n + 1)) ≤ dualNorm (n + 1) * ‖gradient (u (n + 1))‖ :=
      le_trans (le_abs_self _) hf
    set Dn := dualNorm (n + 1)
    set g := ‖gradient (u (n + 1))‖
    have amgm : Dn * g ≤ ν / 2 * g ^ 2 + Dn ^ 2 / (2 * ν) := by
      have h0 : 0 ≤ (ν * g - Dn) ^ 2 / (2 * ν) := by positivity
      have : (ν * g - Dn) ^ 2 / (2 * ν) = ν / 2 * g ^ 2 + Dn ^ 2 / (2 * ν) - Dn * g := by
        field_simp
        ring
      linarith
    have e1 : k / (2 * ν) * Dn ^ 2 = k * (Dn ^ 2 / (2 * ν)) := by ring
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_left (le_trans hf' amgm) hk.le]
  have s := Finset.sum_le_sum bound
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at s part1 ⊢
  linarith
