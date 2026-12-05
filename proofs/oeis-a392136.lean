import OMAStatements.S_oeis_a392136
import Mathlib

-- Problem: OEIS A392136, the self-similarity formulas for the 7-adic exponent of A391956.
-- Upstream: formal-conjectures statements/oeis-a392136.lean:0 (declaration OMA.S_oeis_a392136.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! With `v = v₇`, `B n = ∑_{k≤n} v k`, `C n = ∑_{k≤n} k v k`, we have
`a n = ∑_{k≤n} (4k-2n-1) v k = 4 C n - (2n+1) B n`. If `v (N+t) = v t` for `1 ≤ t ≤ d`
(e.g. `7^m ∣ N`, `d < 7^m`), then `B (N+d) = B N + B d` and `C (N+d) = C N + C d + N B d`.
This gives `B (j 7^m) = j B (7^m) + B j`, `B (7^(m+1)) = 7 B (7^m) + 1`,
`a (j 7^m) = j a (7^m)` for `j ≤ 6`, and the first formula by direct substitution. -/

namespace A392136Aux

open OMA.S_oeis_a392136

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

def v (k : ℕ) : ℤ := (padicValNat 7 k : ℤ)
def Br (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, v (k + 1)
def Cr (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, ((k : ℤ) + 1) * v (k + 1)

theorem val_prod (s : Finset ℕ) (e : ℕ → ℤ) (hs : ∀ k ∈ s, k ≠ 0) :
    padicValRat 7 (∏ k ∈ s, (k : ℚ) ^ e k) = ∑ k ∈ s, e k * v k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast hs x (Finset.mem_insert_self x s)
    have hprod : (∏ k ∈ s, (k : ℚ) ^ e k) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      exact zpow_ne_zero _ (by exact_mod_cast hs k (Finset.mem_insert_of_mem hk))
    rw [padicValRat.mul (zpow_ne_zero _ hx0) hprod, padicValRat.zpow, padicValRat.of_nat,
      ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))]
    rfl

theorem Icc_range (g : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, g k = ∑ k ∈ Finset.range n, g (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem a_eq (n : ℕ) : a n = 4 * Cr n - (2 * n + 1) * Br n := by
  unfold a A391956
  rw [val_prod _ _ (fun k hk => by simp only [Finset.mem_Icc] at hk; omega), Icc_range]
  unfold Cr Br
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  ring

theorem v_add (N t m : ℕ) (hN : 7 ^ m ∣ N) (ht0 : 0 < t) (ht : t < 7 ^ m) :
    padicValNat 7 (N + t) = padicValNat 7 t := by
  have hvt : padicValNat 7 t < m := by
    by_contra h
    push Not at h
    have h1 : 7 ^ m ∣ t := (padicValNat_dvd_iff_le (by omega)).2 h
    have := Nat.le_of_dvd ht0 h1
    omega
  have h1 : 7 ^ padicValNat 7 t ∣ N + t :=
    Nat.dvd_add ((Nat.pow_dvd_pow 7 hvt.le).trans hN) pow_padicValNat_dvd
  have h2 : ¬ 7 ^ (padicValNat 7 t + 1) ∣ N + t := by
    intro h
    have h3 : 7 ^ (padicValNat 7 t + 1) ∣ N := (Nat.pow_dvd_pow 7 (by omega)).trans hN
    exact pow_succ_padicValNat_not_dvd (by omega) ((Nat.dvd_add_right h3).1 h)
  apply le_antisymm
  · by_contra h
    push Not at h
    exact h2 ((padicValNat_dvd_iff_le (by omega)).2 h)
  · exact (padicValNat_dvd_iff_le (by omega)).1 h1

theorem v_mul_pow (c m : ℕ) (hc : c ≠ 0) : v (c * 7 ^ m) = v c + m := by
  unfold v
  rw [padicValNat.mul hc (pow_ne_zero _ (by norm_num)), padicValNat.prime_pow]
  simp

theorem v_small (k : ℕ) (h0 : 0 < k) (h7 : k < 7) : v k = 0 := by
  unfold v
  rw [padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt h0 h7)]
  rfl

theorem Br_succ (n : ℕ) : Br (n + 1) = Br n + v (n + 1) := by
  unfold Br; rw [Finset.sum_range_succ]

theorem Br_shift (N d : ℕ) (H : ∀ t < d, v (N + t + 1) = v (t + 1)) :
    Br (N + d) = Br N + Br d := by
  unfold Br
  rw [Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl (fun t ht => H t (Finset.mem_range.1 ht))

theorem Cr_shift (N d : ℕ) (H : ∀ t < d, v (N + t + 1) = v (t + 1)) :
    Cr (N + d) = Cr N + Cr d + N * Br d := by
  unfold Cr Br
  rw [Finset.sum_range_add, add_assoc]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [H t (Finset.mem_range.1 ht)]
  push_cast
  ring

theorem Hpow (j m d : ℕ) (hd : d + 1 < 7 ^ m) :
    ∀ t < d + 1, v (j * 7 ^ m + t + 1) = v (t + 1) := by
  intro t ht
  unfold v
  rw [add_assoc, v_add (j * 7 ^ m) (t + 1) m (Dvd.intro_left _ rfl) (by omega) (by omega)]

theorem Br_small (j : ℕ) (hj : j < 7) : Br j = 0 := by
  induction j with
  | zero => simp [Br]
  | succ j ih => simp [Br_succ, ih (by omega), v_small _ (by omega) hj]

theorem Br_mul (m : ℕ) : ∀ j, Br (j * 7 ^ m) = j * Br (7 ^ m) + Br j := by
  have h1 : 1 ≤ 7 ^ m := Nat.one_le_pow _ _ (by norm_num)
  intro j
  induction j with
  | zero => simp [Br]
  | succ j ih =>
    have e : (j + 1) * 7 ^ m = j * 7 ^ m + (7 ^ m - 1) + 1 := by
      rw [add_mul, one_mul, add_assoc, Nat.sub_add_cancel h1]
    have e2 : 7 ^ m = (7 ^ m - 1) + 1 := (Nat.sub_add_cancel h1).symm
    have hsh : Br (j * 7 ^ m + (7 ^ m - 1)) = Br (j * 7 ^ m) + Br (7 ^ m - 1) := by
      rcases Nat.eq_zero_or_pos (7 ^ m - 1) with h0 | h0
      · rw [h0]; simp [Br]
      · obtain ⟨d, hd⟩ : ∃ d, 7 ^ m - 1 = d + 1 := ⟨7 ^ m - 1 - 1, by omega⟩
        rw [hd]
        exact Br_shift _ _ (Hpow j m d (by omega))
    have hlast : v ((j + 1) * 7 ^ m) = v (j + 1) + m := v_mul_pow (j + 1) m (by omega)
    have hpow : v (7 ^ m) = m := by
      have := v_mul_pow 1 m (by norm_num)
      rw [one_mul] at this
      rw [this]
      unfold v
      simp
    have hBpow : Br (7 ^ m) = Br (7 ^ m - 1) + m := by
      conv_lhs => rw [e2]
      rw [Br_succ, ← e2, hpow]
    rw [e, Br_succ, hsh, ← e, hlast, ih, Br_succ, hBpow]
    push_cast
    ring

theorem Br_pow (m : ℕ) : Br (7 ^ (m + 1)) = 7 * Br (7 ^ m) + 1 := by
  have h := Br_mul m 7
  have h7 : Br 7 = 1 := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, Br_succ, Br_small 6 (by norm_num)]
    unfold v
    simp
  rw [h7, show 7 * 7 ^ m = 7 ^ (m + 1) by ring] at h
  exact_mod_cast h

theorem fr_mul (m : ℕ) : ∀ j, 1 ≤ j → j ≤ 6 → a (j * 7 ^ m) = j * a (7 ^ m) := by
  have h1 : 1 ≤ 7 ^ m := Nat.one_le_pow _ _ (by norm_num)
  intro j hj1 hj6
  induction j with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have H : ∀ t < 7 ^ m, v (i * 7 ^ m + t + 1) = v (t + 1) := by
        intro t ht
        by_cases hlt : t + 1 < 7 ^ m
        · unfold v
          rw [add_assoc, v_add (i * 7 ^ m) (t + 1) m (Dvd.intro_left _ rfl) (by omega) hlt]
        · have ht' : t + 1 = 7 ^ m := by omega
          have e1 : i * 7 ^ m + t + 1 = (i + 1) * 7 ^ m := by rw [add_assoc, ht']; ring
          rw [e1, ht', v_mul_pow (i + 1) m (by omega), v_small (i + 1) (by omega) (by omega)]
          have := v_mul_pow 1 m (by norm_num)
          rw [one_mul] at this
          rw [this]
          unfold v
          simp
      have hB := Br_shift _ _ H
      have hC := Cr_shift _ _ H
      have e : (i + 1) * 7 ^ m = i * 7 ^ m + 7 ^ m := by ring
      have hBi := Br_mul m i
      rw [Br_small i (by omega)] at hBi
      have ih' := ih hi (by omega)
      rw [e, a_eq, hB, hC]
      rw [a_eq, a_eq] at ih'
      rw [a_eq]
      rw [hBi] at ih' ⊢
      push_cast at ih' ⊢
      linear_combination ih'

theorem solve :
    (∀ m j k : ℕ, 1 ≤ m → 1 ≤ j → 0 < k → k < 7 →
      a (j * 7 ^ m + 7 ^ (m - 1) * k) =
        a (j * 7 ^ m) + (k : ℤ) * (a (7 ^ (m - 1)) -
          2 * 7 ^ (m - 1) * ∑ i ∈ Finset.Icc 1 j, (A373217 i : ℤ))) ∧
    (∀ m j : ℕ, 1 ≤ j → j < 7 → a (j * 7 ^ m) = (j : ℤ) * a (7 ^ m)) := by
  refine ⟨fun m j k hm hj hk0 hk7 => ?_, fun m j hj1 hj7 => fr_mul m j hj1 (by omega)⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hX : 1 ≤ 7 ^ m := Nat.one_le_pow _ _ (by norm_num)
  -- shift by d = k * 7^m < 7^(m+1)
  have H : ∀ t < 7 ^ m * k, v (j * 7 ^ (m + 1) + t + 1) = v (t + 1) := by
    intro t ht
    unfold v
    have hlt : t + 1 < 7 ^ (m + 1) := by
      have : 7 ^ m * k ≤ 7 ^ m * 6 := Nat.mul_le_mul_left _ (by omega)
      rw [pow_succ]
      omega
    rw [add_assoc, v_add (j * 7 ^ (m + 1)) (t + 1) (m + 1) (Dvd.intro_left _ rfl) (by omega) hlt]
  have hB := Br_shift _ _ H
  have hC := Cr_shift _ _ H
  have hfd : a (7 ^ m * k) = k * a (7 ^ m) := by
    rw [mul_comm]; exact_mod_cast fr_mul m k hk0 (by omega)
  have hBd : Br (7 ^ m * k) = k * Br (7 ^ m) := by
    rw [mul_comm, Br_mul m k, Br_small k hk7, add_zero]
  have hBN : Br (j * 7 ^ (m + 1)) = j * Br (7 ^ (m + 1)) + Br j := Br_mul (m + 1) j
  have hBp := Br_pow m
  have hsum : ∑ i ∈ Finset.Icc 1 j, (A373217 i : ℤ) = j + Br j := by
    rw [Icc_range]
    unfold A373217 Br v
    push_cast
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  rw [hsum]
  rw [a_eq, a_eq, hBd] at hfd
  rw [a_eq (j * 7 ^ (m + 1) + 7 ^ m * k), a_eq (j * 7 ^ (m + 1)), a_eq (7 ^ m), hB, hC, hBd,
    hBN, hBp]
  push_cast at hfd ⊢
  linear_combination hfd

end A392136Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a392136.main := A392136Aux.solve
