import OMAStatements.S_mo_498459
import Mathlib

open Filter UniformSpace Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498459.main) := by
  intro h
  obtain ⟨q, hq, hquot⟩ := h ℤ
  have hc : ∀ (N : ℕ), CauchySeq (fun n : ℕ => if n < N then (0:ℤ) else 1) := by
    intro N
    apply Tendsto.cauchySeq (x := (1:ℤ))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [not_lt.mpr hn]
  have h0 : CauchySeq (fun _ : ℕ => (0:ℤ)) := cauchySeq_const 0
  let s : ℕ → {s : ℕ → ℤ // CauchySeq s} := fun N => ⟨_, hc N⟩
  let s0 : {s : ℕ → ℤ // CauchySeq s} := ⟨_, h0⟩
  have hs : Tendsto s atTop (𝓝 s0) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop n] with N hN
    simp [s, s0, hN]
  have hqN : ∀ N, q (s N) = Completion.coe' (1:ℤ) := by
    intro N
    refine tendsto_nhds_unique (hq (s N)) ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [s, not_lt.mpr hn]
  have hq0 : q s0 = Completion.coe' (0:ℤ) :=
    tendsto_nhds_unique (hq s0) tendsto_const_nhds
  have h1 : Tendsto (fun N => q (s N)) atTop (𝓝 (q s0)) :=
    (hquot.continuous.tendsto s0).comp hs
  simp only [hqN, hq0] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  exact absurd (Completion.coe_injective ℤ h2) (by norm_num : ¬ ((0:ℤ) = 1))
