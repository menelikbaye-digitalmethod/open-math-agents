import OMAStatements.S_mo_313079
open Finset

namespace OMA.P_mo_313079

open OMA.S_mo_313079

lemma suffix_iff (x k : ℕ) (hx : x < 10 ^ (k + 1)) :
    SuffixDivisible x ↔ suffixLCM k (x % (10 ^ k)) ∣ x := by
  rw [suffixLCM, Finset.lcm_dvd_iff]
  constructor
  · intro h j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    rw [Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 10 hj₂)]
    exact h j hj₁
  · intro h j hj
    by_cases hjk : j ≤ k
    · have h' := h j (mem_Icc.mpr ⟨hj, hjk⟩)
      rwa [Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 10 hjk)] at h'
    · have hsmall : x < 10 ^ j :=
        hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.mod_eq_of_lt hsmall]

end OMA.P_mo_313079

open OMA.S_mo_313079 OMA.P_mo_313079

theorem OMA.solution : type_of% @OMA.S_mo_313079.main := by
  classical
  intro N k hN
  have hbase : 0 < 10 ^ k := by positivity
  unfold count
  rw [card_eq_sum_card_fiberwise (f := fun x => x % (10 ^ k))
    (t := range (10 ^ k)) (fun x _ => mem_range.mpr (Nat.mod_lt x hbase))]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.mp hr
  apply card_bij (fun x _ => x / (10 ^ k))
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx
    obtain ⟨⟨⟨hx₀, hxN⟩, hxs⟩, hrx⟩ := hx
    have he := Nat.div_add_mod' x (10 ^ k)
    rw [hrx] at he
    have hlt := hxN.trans_lt hN
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · apply (Nat.div_lt_iff_lt_mul hbase).mpr
      simpa [Nat.pow_succ, Nat.mul_comm] using hlt
    · rw [he]
      exact ⟨hx₀, hxN, hrx ▸ (suffix_iff x k hlt).mp hxs⟩
  · intro x hx y hy hxy
    simp only [mem_filter] at hx hy
    have ex := Nat.div_add_mod' x (10 ^ k)
    have ey := Nat.div_add_mod' y (10 ^ k)
    rw [hx.2] at ex
    rw [hy.2] at ey
    rw [← ex, ← ey, hxy]
  · intro a ha
    obtain ⟨_, hx₀, hxN, hdiv⟩ := mem_filter.mp ha
    have hmod : (a * 10 ^ k + r) % (10 ^ k) = r := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr']
    refine ⟨a * 10 ^ k + r, ?_, ?_⟩
    · apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hx₀, hxN⟩, ?_⟩, hmod⟩
      apply (suffix_iff _ k (hxN.trans_lt hN)).mpr
      rwa [hmod]
    · rw [Nat.mul_comm a, Nat.mul_add_div hbase, Nat.div_eq_of_lt hr', Nat.add_zero]
