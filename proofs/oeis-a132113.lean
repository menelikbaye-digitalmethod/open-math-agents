import OMAStatements.S_oeis_a132113

-- Problem: oeis-a132113 (statement written in this run, statements/oeis-a132113.lean)
-- Credit: @julianibarz

namespace OMA.OeisA132113Proof

open OMA.S_oeis_a132113
open Filter Topology

lemma rev_bounds {m k d : ℕ} (hm : m ≠ 0)
    (hlen : (Nat.digits 10 m).length = k + 1) (hd : m % 10 = d) :
    d * 10 ^ k ≤ rev m ∧ rev m < (d + 1) * 10 ^ k := by
  have he := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hm
  have ht : (Nat.digits 10 (m / 10)).length = k := by
    rw [he, List.length_cons] at hlen
    omega
  have hb : Nat.ofDigits 10 (Nat.digits 10 (m / 10)).reverse < 10 ^ k := by
    simpa only [List.length_reverse, ht] using Nat.ofDigits_lt_base_pow_length
      (l := (Nat.digits 10 (m / 10)).reverse) (by decide : 1 < 10)
      (fun x hx => Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hx))
  simp only [rev, he, hd, Nat.ofDigits_reverse_cons, ht]
  rw [Nat.mul_comm (10 ^ k) d, Nat.add_mul, Nat.one_mul]
  constructor <;> omega

lemma rev_mod {m k : ℕ} (hm : m ≠ 0)
    (hlen : (Nat.digits 10 m).length = k + 1) :
    rev m % 10 = m / 10 ^ k := by
  have hn : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
  have hh := List.drop_length_sub_one hn
  rw [hlen] at hh
  simp only [Nat.add_sub_cancel] at hh
  rw [Nat.self_div_pow_eq_ofDigits_drop k m (by decide : 2 ≤ 10), hh,
    Nat.ofDigits_singleton]
  rw [rev, Nat.ofDigits_mod_eq_head!]
  have he : (Nat.digits 10 m).reverse.head! = (Nat.digits 10 m).getLast hn := by
    have he := List.dropLast_append_getLast hn
    conv_lhs => rw [← he]
    simp
  rw [he, Nat.mod_eq_of_lt]
  exact Nat.digits_lt_base (by decide : 1 < 10) (List.getLast_mem hn)

lemma invariant_step {m k : ℕ} (hl : 4 * 10 ^ k ≤ m) (hu : m < 5 * 10 ^ k)
    (hm : m % 10 = 3) :
    4 * 10 ^ (k + 1) ≤ rev (8 * m) ∧
      rev (8 * m) < 5 * 10 ^ (k + 1) ∧ rev (8 * m) % 10 = 3 := by
  have hp : 0 < 10 ^ k := by positivity
  have hne : 8 * m ≠ 0 := by nlinarith
  have hl' : 3 * 10 ^ (k + 1) ≤ 8 * m := by rw [pow_succ]; nlinarith
  have hu' : 8 * m < 4 * 10 ^ (k + 1) := by rw [pow_succ]; nlinarith
  have hlen : (Nat.digits 10 (8 * m)).length = (k + 1) + 1 := by
    apply Nat.le_antisymm
    · apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
      rw [pow_succ]
      nlinarith
    · apply (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr
      nlinarith
  have hd : (8 * m) % 10 = 4 := by omega
  have hb := rev_bounds hne hlen hd
  refine ⟨hb.1, hb.2, ?_⟩
  rw [rev_mod hne hlen]
  apply Nat.div_eq_of_lt_le <;> nlinarith


set_option maxRecDepth 4000 in
lemma invariant (n : ℕ) :
    4 * 10 ^ (n + 18) ≤ a (n + 26) ∧ a (n + 26) < 5 * 10 ^ (n + 18) ∧
      a (n + 26) % 10 = 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simpa [a, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      invariant_step ih.1 ih.2.1 ih.2.2

lemma exponent_limit (c : ℕ) :
    Tendsto (fun n : ℕ => ((n + c : ℕ) : ℝ) * (1 / ((n + 26 : ℕ) : ℝ)))
      atTop (nhds 1) := by
  simpa [Nat.cast_add, Nat.cast_ofNat, mul_one_div, add_comm, div_eq_mul_inv] using
    (tendsto_add_mul_div_add_mul_atTop_nhds (c : ℝ) 26 1 (d := 1) (by norm_num))

lemma root_power_limit (c : ℕ) :
    Tendsto (fun n : ℕ => ((10 : ℝ) ^ (n + c)) ^ (1 / ((n + 26 : ℕ) : ℝ)))
      atTop (nhds 10) := by
  have h := (tendsto_const_nhds (x := (10 : ℝ))).rpow (exponent_limit c)
    (Or.inl (by norm_num : (10 : ℝ) ≠ 0))
  simpa only [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_one] using h

lemma limit_of_bounds
    (hb : ∀ n : ℕ, 4 * 10 ^ (n + 18) ≤ a (n + 26) ∧
      a (n + 26) < 5 * 10 ^ (n + 18)) :
    Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (nhds 10) := by
  apply (tendsto_add_atTop_iff_nat 26).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (root_power_limit 18) (root_power_limit 19)
  · intro n
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast (show 10 ^ (n + 18) ≤ a (n + 26) by have := (hb n).1; omega)
  · intro n
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    have hu : a (n + 26) ≤ 10 ^ (n + 19) := by
      have := (hb n).2
      rw [show n + 19 = (n + 18) + 1 by omega, pow_succ]
      omega
    exact_mod_cast hu

end OMA.OeisA132113Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a132113.main := by
  apply OMA.OeisA132113Proof.limit_of_bounds
  intro n
  exact ⟨(OMA.OeisA132113Proof.invariant n).1, (OMA.OeisA132113Proof.invariant n).2.1⟩
