import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R1
import Mathlib

namespace ResidueGain142

open scoped BigOperators

theorem h1 :
    ∀ (N q : ℕ) (S : Finset ℕ) (F c : ℝ), 0 < q → 3*(q:ℝ) ≤ F → F ≤ N →
    0 ≤ c → S ⊆ Finset.Icc 1 N →
    let T := S.filter (q ≤ ·)
    let w := fun r => ((T.filter (fun x => x%q = r)).card : ℝ)
    (1+c)*(S.card:ℝ)^2/N < ∑ r ∈ Finset.range q, (w r)^2/(((N-r)/q:ℕ):ℝ) →
    ∃ r < q, let M := (N-r)/q
      1 ≤ M ∧ (∀ j ∈ Finset.Icc 1 M, r+q*j ∈ Finset.Icc 1 N) ∧
      (N:ℝ)/F ≤ M ∧ (1+c)*((S.card:ℝ)/N)*M ≤
        (((Finset.Icc 1 M).filter (fun j => r+q*j ∈ S)).card : ℝ) := by
  intro N q S F c hq hF hFN hc hS
  dsimp only
  intro hsum
  set T := S.filter (fun x => q ≤ x) with hT
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hFpos : (0:ℝ) < F := by linarith
  have hN3 : 3 * q ≤ N := by
    have h : ((3 * q : ℕ) : ℝ) ≤ N := by push_cast; linarith
    exact_mod_cast h
  have hNpos : (0:ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hM : ∀ r < q, 1 ≤ (N - r) / q ∧ q * ((N - r) / q) ≤ N - r ∧
      N ≤ 3 * (q * ((N - r) / q)) := by
    intro r hr
    refine ⟨Nat.div_pos (by omega) hq, Nat.mul_div_le (N - r) q, ?_⟩
    have h1 := Nat.div_add_mod (N - r) q
    have h2 := Nat.mod_lt (N - r) hq
    generalize q * ((N - r) / q) = X at h1 ⊢
    omega
  have hcount : ∀ r < q, (T.filter (fun x => x % q = r)).card ≤
      ((Finset.Icc 1 ((N - r) / q)).filter (fun j => r + q * j ∈ S)).card := by
    intro r hr
    apply Finset.card_le_card_of_injOn (fun x => x / q)
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hxT := Finset.mem_filter.mp hx'.1
      have hxS := hxT.1
      have hqx : q ≤ x := hxT.2
      have hxN : x ≤ N := (Finset.mem_Icc.mp (hS hxS)).2
      have hd := Nat.mod_add_div x q
      rw [hx'.2] at hd
      have hle : x / q ≤ (N - r) / q := by
        rw [Nat.le_div_iff_mul_le hq, mul_comm]
        generalize q * (x / q) = Y at hd ⊢
        omega
      have hmem : (x / q) ∈ (Finset.Icc 1 ((N - r) / q)).filter (fun j => r + q * j ∈ S) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos hqx hq, hle⟩, ?_⟩
        rw [hd]
        exact hxS
      exact hmem
    · intro x1 hx1 x2 hx2 heq
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      have e1 := Nat.mod_add_div x1 q
      have e2 := Nat.mod_add_div x2 q
      have heq' : x1 / q = x2 / q := heq
      rw [h1, heq'] at e1
      rw [h2] at e2
      omega
  have hsumw : ∑ r ∈ Finset.range q, ((T.filter (fun x => x % q = r)).card : ℝ) ≤ S.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun x => x % q) (s := T)
      (t := Finset.range q) (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hq))
    have hTS : T.card ≤ S.card := Finset.card_filter_le _ _
    have hnat : ∑ r ∈ Finset.range q, (T.filter (fun x => x % q = r)).card ≤ S.card := by
      rw [← hfib]
      exact hTS
    exact_mod_cast hnat
  by_contra hcon
  have hlt : ∀ r ∈ Finset.range q,
      ((T.filter (fun x => x % q = r)).card : ℝ) ^ 2 / (((N - r) / q : ℕ) : ℝ) ≤
        (1 + c) * ((S.card : ℝ) / N) * ((T.filter (fun x => x % q = r)).card : ℝ) := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    obtain ⟨hM1, hMle, hM3⟩ := hM r hr'
    have hcnt : (((Finset.Icc 1 ((N - r) / q)).filter (fun j => r + q * j ∈ S)).card : ℝ) <
        (1 + c) * ((S.card : ℝ) / N) * (((N - r) / q : ℕ) : ℝ) := by
      by_contra hge
      push_neg at hge
      apply hcon
      refine ⟨r, hr', hM1, ?_, ?_, hge⟩
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hA : q ≤ q * j := Nat.le_mul_of_pos_right q hj'.1
        have hB : q * j ≤ q * ((N - r) / q) := Nat.mul_le_mul_left q hj'.2
        refine Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [div_le_iff₀ hFpos]
        have hM3R : (N : ℝ) ≤ 3 * ((q : ℝ) * (((N - r) / q : ℕ) : ℝ)) := by exact_mod_cast hM3
        have hM0 : (0 : ℝ) ≤ (((N - r) / q : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
    have hw : (((T.filter (fun x => x % q = r)).card : ℕ) : ℝ) ≤
        (((Finset.Icc 1 ((N - r) / q)).filter (fun j => r + q * j ∈ S)).card : ℝ) := by
      exact_mod_cast hcount r hr'
    have hMpos : (0 : ℝ) < (((N - r) / q : ℕ) : ℝ) := by
      have : 0 < (N - r) / q := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hMpos]
    have hw0 : (0 : ℝ) ≤ ((T.filter (fun x => x % q = r)).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hle := Finset.sum_le_sum hlt
  rw [← Finset.mul_sum] at hle
  have hk : (0 : ℝ) ≤ (1 + c) * ((S.card : ℝ) / N) := by positivity
  have hfin := mul_le_mul_of_nonneg_left hsumw hk
  have heq : (1 + c) * ((S.card : ℝ) / N) * (S.card : ℝ) = (1 + c) * (S.card : ℝ) ^ 2 / N := by
    field_simp
  linarith

end ResidueGain142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R1.H1 := ResidueGain142.h1
