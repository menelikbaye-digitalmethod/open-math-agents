import OMAStatements.S_mo_227358

namespace MO227358

open OMA.S_mo_227358

theorem main_proof : type_of% @OMA.S_mo_227358.main := by
  intro K Γ₀ _ _ v hsc a hdesc _
  refine subsingleton_of_forall_eq 0 fun q => ?_
  induction q using QuotientAddGroup.induction_on with
  | H b =>
    rw [QuotientAddGroup.eq_zero_iff]
    let c : ℕ → K := fun n => ∑ k ∈ Finset.range n, ((b k : v.integer) : K)
    let r : ℕ → Γ₀ := fun n => v (a n : K)
    have hmem_le : ∀ {n : ℕ} {t : v.integer},
        t ∈ Ideal.span {a n} → v (t : K) ≤ v (a n : K) := by
      intro n t ht
      have hset : (t : v.integer) ∈ (Ideal.span {a n} : Set v.integer) := ht
      rw [Valuation.integer.coe_span_singleton_eq_setOfPred_le_v_coe] at hset
      exact hset
    have hnest : ∀ n,
        {y : K | v (y - c (n + 1)) ≤ r (n + 1)} ⊆ {y : K | v (y - c n) ≤ r n} := by
      intro n y hy
      change v (y - c (n + 1)) ≤ v (a (n + 1) : K) at hy
      have ha_le : v (a (n + 1) : K) ≤ v (a n : K) :=
        hmem_le (hdesc n (Ideal.subset_span rfl))
      have hb_le : v ((b n : v.integer) : K) ≤ v (a n : K) :=
        hmem_le (b n).2
      have hc_diff : y - c n = (y - c (n + 1)) + ((b n : v.integer) : K) := by
        dsimp [c]
        rw [Finset.sum_range_succ]
        ring
      change v (y - c n) ≤ v (a n : K)
      rw [hc_diff]
      exact (v.map_add_le_max' _ _).trans (max_le (hy.trans ha_le) hb_le)
    obtain ⟨y0, hy0⟩ := hsc c r hnest
    have hy0_n : ∀ n, v (y0 - c n) ≤ v (a n : K) := by
      intro n
      have hmem := Set.mem_iInter.mp hy0 n
      exact hmem
    have hy0_int : ∀ n, y0 - c n ∈ v.integer := by
      intro n
      rw [Valuation.mem_integer_iff]
      have ha_int : v (a n : K) ≤ 1 := (Valuation.mem_integer_iff v _).mp (a n).2
      exact (hy0_n n).trans ha_int
    have hy0_mem : ∀ n, (⟨y0 - c n, hy0_int n⟩ : v.integer) ∈ Ideal.span {a n} := by
      intro n
      change (⟨y0 - c n, hy0_int n⟩ : v.integer) ∈ (Ideal.span {a n} : Set v.integer)
      rw [Valuation.integer.coe_span_singleton_eq_setOfPred_le_v_coe]
      exact hy0_n n
    refine ⟨fun n => ⟨⟨y0 - c n, hy0_int n⟩, hy0_mem n⟩, ?_⟩
    ext n
    change ((y0 - c n) - (y0 - c (n + 1))) = ((b n : v.integer) : K)
    dsimp [c]
    rw [Finset.sum_range_succ]
    ring

end MO227358

theorem OMA.solution : type_of% @OMA.S_mo_227358.main := MO227358.main_proof
