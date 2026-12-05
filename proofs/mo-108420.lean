import OMAStatements.S_mo_108420
import Mathlib

/-! The set A of all numbers 4^k and 4^k + k has A - A containing every positive integer, and
its elements above 4^K are pairwise at least K apart, so long intervals contain few of them. -/

namespace MO108420Proof

open OMA.S_mo_108420

def AA : Set ℕ := {x | ∃ k, x = 4 ^ k ∨ x = 4 ^ k + k}

lemma idx_ge {K j : ℕ} (h : 4 ^ K ≤ 4 ^ j + j) : K ≤ j := by
  by_contra! hj
  have h1 : 4 ^ (j + 1) ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) hj
  have h2 : j < 4 ^ j := Nat.lt_pow_self (by norm_num)
  rw [pow_succ] at h1
  omega

lemma sep {K x y : ℕ} (hx : x ∈ AA) (hy : y ∈ AA) (hxK : 4 ^ K ≤ x) (hxy : x < y) :
    x + K ≤ y := by
  obtain ⟨j, hj⟩ := hx
  obtain ⟨k, hk⟩ := hy
  have hjK : K ≤ j := idx_ge (by omega)
  have hj4 : j < 4 ^ j := Nat.lt_pow_self (by norm_num)
  have hk4 : k < 4 ^ k := Nat.lt_pow_self (by norm_num)
  rcases lt_trichotomy j k with h | h | h
  · have h1 : 4 ^ (j + 1) ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at h1
    omega
  · subst h
    omega
  · have h1 : 4 ^ (k + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at h1
    omega

lemma div_ne {K x y : ℕ} (hK : 1 ≤ K) (hx : x ∈ AA) (hy : y ∈ AA) (hxK : 4 ^ K ≤ x)
    (hyK : 4 ^ K ≤ y) (he : x / K = y / K) : x = y := by
  have h1 := Nat.div_add_mod x K
  have h2 := Nat.div_add_mod y K
  have h3 := Nat.mod_lt x (show 0 < K by omega)
  have h4 := Nat.mod_lt y (show 0 < K by omega)
  rw [he] at h1
  generalize K * (y / K) = t at h1 h2
  rcases lt_trichotomy x y with h | h | h
  · have := sep hx hy hxK h
    omega
  · exact h
  · have := sep hy hx hyK h
    omega

lemma count_le (K M N : ℕ) (hK : 1 ≤ K) :
    (AA ∩ Set.Icc M N).ncard ≤ 4 ^ K + (N / K + 1 - M / K) := by
  classical
  set T := (Finset.Icc M N).filter (fun x => x ∈ AA ∧ 4 ^ K ≤ x) with hT
  have hsub : AA ∩ Set.Icc M N ⊆ ((Finset.range (4 ^ K) ∪ T : Finset ℕ) : Set ℕ) := by
    intro x hx
    simp only [Finset.coe_union, Finset.coe_range, Set.mem_union, Set.mem_Iio, hT,
      Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    by_cases h : x < 4 ^ K
    · exact Or.inl h
    · exact Or.inr ⟨hx.2, hx.1, by omega⟩
  have hTc : T.card ≤ (Finset.Icc (M / K) (N / K)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x / K)
    · intro x hx
      simp only [hT, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Nat.div_le_div_right hx.1.1, Nat.div_le_div_right hx.1.2⟩
    · intro x hx y hy he
      simp only [hT, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx hy
      exact div_ne hK hx.2.1 hy.2.1 hx.2.2 hy.2.2 he
  rw [Nat.card_Icc] at hTc
  calc (AA ∩ Set.Icc M N).ncard
      ≤ ((Finset.range (4 ^ K) ∪ T : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.range (4 ^ K) ∪ T).card := Set.ncard_coe_finset _
    _ ≤ (Finset.range (4 ^ K)).card + T.card := Finset.card_union_le _ _
    _ ≤ 4 ^ K + (N / K + 1 - M / K) := by rw [Finset.card_range]; omega

lemma zero_density : HasZeroUpperBanachDensity AA := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK1 : 1 ≤ K := by exact_mod_cast hKpos
  obtain ⟨L, hL⟩ := exists_nat_ge (2 * ((4 : ℝ) ^ K + 2) / ε)
  refine ⟨L, fun M N hMN => ?_⟩
  have hc := count_le K M N hK1
  have hdiv1 : M / K ≤ N / K + 1 := by
    have := Nat.div_le_div_right (c := K) (show M ≤ N by omega)
    omega
  have hcast : ((AA ∩ Set.Icc M N).ncard : ℝ) ≤ (4 : ℝ) ^ K + ((N / K : ℕ) : ℝ) + 1
      - ((M / K : ℕ) : ℝ) := by
    have : ((AA ∩ Set.Icc M N).ncard : ℝ) ≤ ((4 ^ K + (N / K + 1 - M / K) : ℕ) : ℝ) := by
      exact_mod_cast hc
    rw [Nat.cast_add, Nat.cast_sub hdiv1] at this
    push_cast at this
    linarith
  have hN : ((N / K : ℕ) : ℝ) ≤ (N : ℝ) / K := Nat.cast_div_le
  have hM : (M : ℝ) / K - 1 ≤ ((M / K : ℕ) : ℝ) := by
    have h1 := Nat.lt_div_mul_add (a := M) (show 0 < K by omega)
    have h2 : (M : ℝ) < ((M / K : ℕ) : ℝ) * K + K := by exact_mod_cast h1
    rw [div_sub_one hKpos.ne', div_le_iff₀ hKpos]
    linarith
  have hlen : (L : ℝ) ≤ (N : ℝ) - M := by
    have : ((M + L : ℕ) : ℝ) ≤ N := by exact_mod_cast hMN
    push_cast at this
    linarith
  have hD : 0 ≤ (N : ℝ) - M := le_trans (Nat.cast_nonneg _) hlen
  have hpart1 : (4 : ℝ) ^ K + 2 ≤ ε / 2 * ((N : ℝ) - M) := by
    have : 2 * ((4 : ℝ) ^ K + 2) / ε ≤ (N : ℝ) - M := le_trans hL hlen
    rw [div_le_iff₀ hε] at this
    linarith
  have hpart2 : ((N : ℝ) - M) / K ≤ ε / 2 * ((N : ℝ) - M) := by
    rw [div_le_iff₀ hKpos]
    have : 2 < ε * K := by
      rw [div_lt_iff₀ hε] at hK
      linarith
    nlinarith
  have hsplit : (N : ℝ) / K - (M : ℝ) / K = ((N : ℝ) - M) / K := by ring
  linarith

lemma diff_full (n : ℕ) : diffSet AA ∩ Set.Icc (1 : ℤ) n = Set.Icc (1 : ℤ) n := by
  apply Set.inter_eq_right.mpr
  intro d hd
  obtain ⟨h1, _⟩ := hd
  refine ⟨4 ^ d.toNat + d.toNat, ⟨d.toNat, Or.inr rfl⟩, 4 ^ d.toNat, ⟨d.toNat, Or.inl rfl⟩, ?_⟩
  push_cast
  omega

lemma density_one : upperDensity (diffSet AA) = 1 := by
  unfold upperDensity
  have : (fun n : ℕ => (((diffSet AA) ∩ Set.Icc (1 : ℤ) n).ncard : ℝ) / n)
      =ᶠ[Filter.atTop] fun _ => (1 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [diff_full, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    have : ((n : ℤ) + 1 - 1).toNat = n := by omega
    rw [this]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  rw [Filter.limsup_congr this, Filter.limsup_const]

end MO108420Proof

theorem OMA.solution : type_of% @OMA.S_mo_108420.main :=
  ⟨MO108420Proof.AA, MO108420Proof.zero_density, MO108420Proof.density_one⟩
