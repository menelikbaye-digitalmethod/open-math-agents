import OMAStatements.S_mo_408317
import Mathlib

-- Disproof: C(2) = 0. For r ≠ 1 positive, Q(r) = 1 / log((r+1)/|r-1|), small when r is close
-- to 1. Take r₁ = 1 + 1/n and the largest t with r₁^t ≤ 2; then c = 2 / r₁^t lies in
-- [1, 1 + 1/n), and 2 = r₁^t · c with Q(r₁), Q(c) ≤ 1 / log(2n). Letting n grow makes the sum
-- arbitrarily small, so the infimum is not positive.

namespace OMA.Proof_mo_408317

open OMA.S_mo_408317

theorem Q_le (r : ℚ) (hr : 0 < r) (M : ℝ) (hM : 1 < M)
    (h : M ≤ ((r : ℝ) + 1) / |(r : ℝ) - 1|) : Q r ≤ 1 / Real.log M := by
  have hr1 : r ≠ 1 := by
    rintro rfl
    norm_num at h; linarith
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hnum : (0 : ℝ) < r.num := by exact_mod_cast Rat.num_pos.2 hr
  have hrr : (r : ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
  have hne : ((r.num - r.den : ℤ) : ℝ) ≠ 0 := by
    intro h0
    apply hr1
    have : (r.num : ℝ) = r.den := by push_cast at h0; linarith
    have : (r : ℝ) = 1 := by rw [hrr, this, div_self hden.ne']
    exact_mod_cast this
  have hpos : (0 : ℝ) < ((r.num + r.den : ℤ) : ℝ) := by push_cast; linarith
  have habs : (0 : ℝ) < |((r.num - r.den : ℤ) : ℝ)| := abs_pos.2 hne
  have key : ((r.num + r.den : ℤ) : ℝ) / |((r.num - r.den : ℤ) : ℝ)| =
      ((r : ℝ) + 1) / |(r : ℝ) - 1| := by
    rw [hrr]
    have e1 : (r.num : ℝ) / r.den + 1 = ((r.num + r.den : ℤ) : ℝ) / r.den := by
      push_cast; field_simp
    have e2 : (r.num : ℝ) / r.den - 1 = ((r.num - r.den : ℤ) : ℝ) / r.den := by
      push_cast; field_simp
    rw [e1, e2, abs_div, abs_of_pos hden]
    field_simp
  unfold Q
  rw [if_neg hr1, ← Real.log_div hpos.ne' habs.ne', key]
  have hlogM : 0 < Real.log M := Real.log_pos hM
  exact one_div_le_one_div_of_le hlogM (Real.log_le_log (by linarith) h)

theorem C2_small (ε : ℝ) (hε : 0 < ε) :
    ∃ s ∈ {s : ℝ | ∃ l : List (ℚ × ℕ), (∀ x ∈ l, 0 < x.1) ∧
      (l.map (fun x => x.1 ^ x.2)).prod = (2 : ℚ) ∧ s = (l.map (fun x => Q x.1)).sum}, s < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (2 / ε))
  have hn0 : (0 : ℝ) < n := lt_trans (Real.exp_pos _) hn
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast hn0
    exact_mod_cast this
  set M : ℝ := 2 * n with hMdef
  have hM : 1 < M := by rw [hMdef]; linarith
  have hlogM : 2 / ε < Real.log M := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith
  have hlogpos : 0 < Real.log M := Real.log_pos hM
  have hbound : 2 * (1 / Real.log M) < ε := by
    rw [div_lt_iff₀ hε] at hlogM
    rw [mul_one_div, div_lt_iff₀ hlogpos]
    linarith
  set r1 : ℚ := 1 + 1 / n with hr1def
  have hr1 : 1 < r1 := by
    rw [hr1def]
    have : (0 : ℚ) < 1 / n := by
      have : (0 : ℚ) < n := by exact_mod_cast hn0
      positivity
    linarith
  have hex : ∃ t : ℕ, 2 < r1 ^ (t + 1) := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 : ℚ) hr1
    refine ⟨k, lt_trans hk ?_⟩
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (by positivity) hr1
  classical
  set t := Nat.find hex with ht
  have hup : 2 < r1 ^ (t + 1) := Nat.find_spec hex
  have hlow : r1 ^ t ≤ 2 := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0]; norm_num
    · have := Nat.find_min hex (show t - 1 < t by omega)
      rw [show t - 1 + 1 = t by omega] at this
      exact not_lt.1 this
  have hpow : 0 < r1 ^ t := by positivity
  set c : ℚ := 2 / r1 ^ t with hcdef
  have hc1 : 1 ≤ c := by rw [hcdef, le_div_iff₀ hpow]; linarith
  have hc2 : c < r1 := by
    rw [hcdef, div_lt_iff₀ hpow, ← pow_succ']
    exact hup
  have hcpos : 0 < c := by linarith
  refine ⟨Q r1 + Q c, ⟨[(r1, t), (c, 1)], ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · linarith
    · exact hcpos
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, mul_one]
    rw [hcdef]; field_simp
  · simp
  · have hn' : ((n : ℚ) : ℝ) = (n : ℝ) := by norm_cast
    have q1 : Q r1 ≤ 1 / Real.log M := by
      apply Q_le r1 (by linarith) M hM
      have e : ((r1 : ℚ) : ℝ) = 1 + 1 / (n : ℝ) := by rw [hr1def]; push_cast; rfl
      rw [e, show (1 : ℝ) + 1 / n - 1 = 1 / n by ring, abs_of_pos (by positivity)]
      rw [hMdef, le_div_iff₀ (by positivity)]
      field_simp
      linarith
    have q2 : Q c ≤ 1 / Real.log M := by
      by_cases hc : c = 1
      · rw [hc]; simp only [Q, if_true]; positivity
      · have hc' : 1 < c := lt_of_le_of_ne hc1 (Ne.symm hc)
        apply Q_le c hcpos M hM
        have hcR1 : (1 : ℝ) < c := by exact_mod_cast hc'
        have hcR2 : (c : ℝ) < 1 + 1 / n := by
          have : (c : ℝ) < (r1 : ℝ) := by exact_mod_cast hc2
          have e : ((r1 : ℚ) : ℝ) = 1 + 1 / (n : ℝ) := by rw [hr1def]; push_cast; rfl
          linarith
        rw [abs_of_pos (by linarith), le_div_iff₀ (by linarith), hMdef]
        have : (n : ℝ) * ((c : ℝ) - 1) < 1 := by
          have := mul_lt_mul_of_pos_left (show (c : ℝ) - 1 < 1 / n by linarith) hn0
          rwa [mul_one_div_cancel hn0.ne'] at this
        nlinarith
    linarith

end OMA.Proof_mo_408317

open OMA.Proof_mo_408317 OMA.S_mo_408317 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408317.main) := by
  intro h
  have hC := h.1 2 (by norm_num) (by norm_num)
  by_cases hb : BddBelow {s : ℝ | ∃ l : List (ℚ × ℕ), (∀ x ∈ l, 0 < x.1) ∧
      (l.map (fun x => x.1 ^ x.2)).prod = (2 : ℚ) ∧ s = (l.map (fun x => Q x.1)).sum}
  · obtain ⟨s, hs, hlt⟩ := C2_small (C 2) hC
    have := csInf_le hb hs
    have e : C 2 = sInf {s : ℝ | ∃ l : List (ℚ × ℕ), (∀ x ∈ l, 0 < x.1) ∧
      (l.map (fun x => x.1 ^ x.2)).prod = (2 : ℚ) ∧ s = (l.map (fun x => Q x.1)).sum} := rfl
    linarith
  · have e : C 2 = 0 := Real.sInf_of_not_bddBelow hb
    linarith
