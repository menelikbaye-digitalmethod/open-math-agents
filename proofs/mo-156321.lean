import OMAStatements.S_mo_156321
import Mathlib

open Filter Topology TopologicalSpace

namespace P156321

abbrev E := lp (fun _ : ℕ => ℝ) 2

noncomputable def u (n : ℕ) : E := (1 / ((n : ℝ) + 1)) • lp.single 2 n (1 : ℝ)

noncomputable def t : ℕ → E
  | 0 => 0
  | N + 1 => t N + ((1 / 2 : ℝ) ^ (N + 1)) • u N

lemma t_apply (N n : ℕ) : t N n = if n < N then (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) else 0 := by
  induction N with
  | zero => simp [t]
  | succ N ih =>
    rw [t, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, ih,
      u, lp.coeFn_smul, Pi.smul_apply, lp.single_apply]
    by_cases h1 : n < N
    · have h2 : n ≠ N := h1.ne
      simp [h1, h1.trans (Nat.lt_succ_self N), h2]
    · by_cases h2 : n = N
      · subst h2; simp [div_eq_mul_inv]
      · have h3 : ¬ n < N + 1 := by omega
        simp [h1, h2, h3]

def A : Set E := insert 0 (Set.range u)

lemma t_mem (N : ℕ) : ∀ h ∈ convexHull ℝ A, t N + ((1 / 2 : ℝ) ^ N) • h ∈ convexHull ℝ A := by
  induction N with
  | zero => intro h hh; simpa [t] using hh
  | succ N ih =>
    intro h hh
    have hm : (1 / 2 : ℝ) • u N + (1 / 2 : ℝ) • h ∈ convexHull ℝ A :=
      (convex_convexHull ℝ A) (subset_convexHull ℝ A (Or.inr ⟨N, rfl⟩)) hh
        (by norm_num) (by norm_num) (by norm_num)
    simpa [t, smul_add, smul_smul, pow_succ, add_assoc] using ih _ hm

end P156321

open P156321 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156321.main) := by
  intro hmain
  have : SeparableSpace E := by
    let b := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ E)
    have hs : IsSeparable ((Submodule.span ℝ (Set.range b) : Submodule ℝ E) : Set E) :=
      (Set.countable_range b).isSeparable.span
    have h := hs.closure
    rwa [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe,
      isSeparable_univ_iff] at h
  have hut : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hn (n : ℕ) : ‖u n‖ = 1 / ((n : ℝ) + 1) := by
      rw [u, norm_smul, lp.norm_single (by norm_num), norm_one, mul_one,
        Real.norm_of_nonneg (by positivity)]
    simp_rw [hn]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hc := hmain E A hut.isCompact_insert_range
  obtain ⟨l, hl, φ, hφ, hlim⟩ := hc.tendsto_subseq fun N => by
    simpa using t_mem N 0 (subset_convexHull ℝ A (Or.inl rfl))
  let S : Set E := {v | ∃ M : ℕ, ∀ n, M ≤ n → v n = 0}
  have hS : Convex ℝ S := fun v ⟨M1, h1⟩ w ⟨M2, h2⟩ a b _ _ _ => ⟨max M1 M2, fun n hn => by
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
      h1 n ((le_max_left _ _).trans hn), h2 n ((le_max_right _ _).trans hn)]
    simp⟩
  have hAS : A ⊆ S := by
    rintro _ (rfl | ⟨m, rfl⟩)
    · exact ⟨0, fun _ _ => rfl⟩
    · refine ⟨m + 1, fun n hn => ?_⟩
      rw [u, lp.coeFn_smul, Pi.smul_apply,
        lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 m (1 : ℝ) (by omega), smul_zero]
  obtain ⟨N0, hN0⟩ := convexHull_min hAS hS hl
  have h2 : Tendsto (fun k => ‖(t (φ k) - l) N0‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun _ => lp.norm_apply_le_norm (by norm_num) _ N0)
      (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
  let c : ℝ := (1 / 2 : ℝ) ^ (N0 + 1) / ((N0 : ℝ) + 1)
  have h3 : ∀ᶠ k in atTop, ‖(t (φ k) - l) N0‖ = c := by
    filter_upwards [eventually_gt_atTop N0] with k hk
    have hk' : N0 < φ k := hk.trans_le (hφ.id_le k)
    rw [lp.coeFn_sub, Pi.sub_apply, t_apply, if_pos hk', hN0 N0 le_rfl, sub_zero,
      Real.norm_of_nonneg (by positivity)]
  have hc0 : c = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (h3.mono fun _ h => h.symm)) h2
  have hcp : 0 < c := by positivity
  linarith
