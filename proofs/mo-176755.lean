import OMAStatements.S_mo_176755

/-!
The infimum `inf_t ‖x - t • a‖` is the quotient norm of the class of `x` in `E ⧸ ℝ a`, so the
König-Wittstock functional is `N x = |ℓ x| + ‖π x‖` with `π : E → E ⧸ ℝ a`. The line `ℝ a` is
closed, so `‖π x‖ = 0` iff `x ∈ ℝ a`, and `ℓ (t • a) = t`: this gives definiteness. For
completeness, an `N`-Cauchy sequence has `ℓ (x n)` Cauchy in `ℝ` and `π (x n)` Cauchy in the Banach
space `E ⧸ ℝ a`; if `ℓ (x n) → c` and `π (x n) → π y`, then `z = y + (c - ℓ y) • a` is the limit.
-/

namespace MO176755

open OMA.S_mo_176755

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sInf_eq (a x : E) :
    sInf (Set.range fun t : ℝ => ‖x - t • a‖) = ‖(Submodule.span ℝ {a}).mkQ x‖ := by
  have h := quotient_norm_mk_eq (Submodule.span ℝ {a}).toAddSubgroup x
  have hset : (fun s : E => ‖x + s‖) '' ((Submodule.span ℝ {a}).toAddSubgroup : Set E)
      = Set.range fun t : ℝ => ‖x - t • a‖ := by
    ext r
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' : s ∈ Submodule.span ℝ {a} := hs
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs'
      exact ⟨-c, by simp [sub_eq_add_neg]⟩
    · rintro ⟨t, rfl⟩
      refine ⟨(-t) • a, ?_, by simp [sub_eq_add_neg]⟩
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  rw [← hset]
  exact h.symm

theorem N_eq (ℓ : E →ₗ[ℝ] ℝ) (a x : E) :
    konigWittstockNorm ℓ a x = |ℓ x| + ‖(Submodule.span ℝ {a}).mkQ x‖ := by
  unfold konigWittstockNorm
  rw [sInf_eq]

theorem mkQ_self (a : E) : (Submodule.span ℝ {a}).mkQ a = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_span_singleton_self a

theorem isRealNorm (ℓ : E →ₗ[ℝ] ℝ) (a : E) (ha : ℓ a = 1) :
    IsRealNorm (konigWittstockNorm ℓ a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [N_eq]
    positivity
  · intro x
    rw [N_eq]
    constructor
    · intro h
      have h1 : |ℓ x| = 0 := by
        have := abs_nonneg (ℓ x)
        have := norm_nonneg ((Submodule.span ℝ {a}).mkQ x)
        linarith
      have h2 : ‖(Submodule.span ℝ {a}).mkQ x‖ = 0 := by
        have := abs_nonneg (ℓ x)
        have := norm_nonneg ((Submodule.span ℝ {a}).mkQ x)
        linarith
      have hcl : IsClosed ((Submodule.span ℝ {a}).toAddSubgroup : Set E) :=
        Submodule.closed_of_finiteDimensional (Submodule.span ℝ {a})
      have hmem : x ∈ closure ((Submodule.span ℝ {a}).toAddSubgroup : Set E) :=
        QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure.mp h2
      rw [hcl.closure_eq] at hmem
      have hmem' : x ∈ Submodule.span ℝ {a} := hmem
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem'
      have hc : c = 0 := by
        have h3 : ℓ (c • a) = 0 := abs_eq_zero.mp h1
        rw [map_smul, ha, smul_eq_mul, mul_one] at h3
        exact h3
      rw [hc, zero_smul]
    · rintro rfl
      simp
  · intro c x
    rw [N_eq, N_eq, map_smul, map_smul, smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs]
    ring
  · intro x y
    rw [N_eq, N_eq, N_eq, map_add, map_add]
    have h1 := abs_add_le (ℓ x) (ℓ y)
    have h2 := norm_add_le ((Submodule.span ℝ {a}).mkQ x) ((Submodule.span ℝ {a}).mkQ y)
    linarith

theorem isCompleteNorm [CompleteSpace E] (ℓ : E →ₗ[ℝ] ℝ) (a : E) (ha : ℓ a = 1) :
    IsCompleteNorm (konigWittstockNorm ℓ a) := by
  intro x hx
  have hx' : ∀ ε > 0, ∃ K, ∀ m ≥ K, ∀ n ≥ K,
      |ℓ (x m) - ℓ (x n)| + ‖(Submodule.span ℝ {a}).mkQ (x m) - (Submodule.span ℝ {a}).mkQ (x n)‖
        < ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := hx ε hε
    refine ⟨K, fun m hm n hn => ?_⟩
    have h := hK m hm n hn
    rw [N_eq, map_sub, map_sub] at h
    exact h
  have hc1 : CauchySeq fun n => ℓ (x n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hx' ε hε
    refine ⟨K, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have h := hK m hm n hn
    have := norm_nonneg ((Submodule.span ℝ {a}).mkQ (x m) - (Submodule.span ℝ {a}).mkQ (x n))
    linarith
  have hc2 : CauchySeq fun n => (Submodule.span ℝ {a}).mkQ (x n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hx' ε hε
    refine ⟨K, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h := hK m hm n hn
    have := abs_nonneg (ℓ (x m) - ℓ (x n))
    linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hc1
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc2
  obtain ⟨y, rfl⟩ := (Submodule.span ℝ {a}).mkQ_surjective q
  refine ⟨y + (c - ℓ y) • a, ?_⟩
  intro ε hε
  obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp hc (ε / 2) (by linarith)
  obtain ⟨K2, hK2⟩ := Metric.tendsto_atTop.mp hq (ε / 2) (by linarith)
  refine ⟨max K1 K2, fun n hn => ?_⟩
  have h1 := hK1 n (le_trans (le_max_left _ _) hn)
  have h2 := hK2 n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq] at h1
  rw [dist_eq_norm] at h2
  rw [N_eq, map_sub, map_sub, map_add, map_add, map_smul, map_smul, ha, mkQ_self, smul_zero,
    add_zero, smul_eq_mul, mul_one]
  have e : ℓ (x n) - (ℓ y + (c - ℓ y)) = ℓ (x n) - c := by ring
  rw [e]
  linarith

end MO176755

theorem OMA.solution : type_of% @OMA.S_mo_176755.main := by
  intro E _ _ _ ℓ a ha
  exact ⟨MO176755.isRealNorm ℓ a ha, MO176755.isCompleteNorm ℓ a ha⟩
