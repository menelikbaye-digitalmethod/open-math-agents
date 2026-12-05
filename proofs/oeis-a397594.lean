import OMAStatements.S_oeis_a397594
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Proof of OEIS A397594

For every `a : ℕ → ℤ` satisfying `∑ j < m, coeff j (A(X / m) ^ m) = 4 ^ (m - 1)` for all `m ≥ 1`,
we prove `a n ≡ s n (mod 2)` for all `n`, where `s` is the explicit `{0, 1}` sequence with
`s 0 = s 1 = s 2 = 1`, `s 3 = 0`, and for `n > 3`, `s n = 1 ↔ ∃ k > 1, n = 2^k - 1 ∨ n = 2^k + 1`.

1. Clearing denominators by `m ^ (m - 1)` turns the hypothesis into an integer identity
   `∑ j < m, m ^ (m - 1 - j) * coeff j (A ^ m) = (4 * m) ^ (m - 1)`.
2. For `m = 2 ^ k * u` with `u` odd and `1 ≤ r ≤ m`, `2 ^ (k + 1) ∣ m.choose r * 2 ^ r`, so
   the sum modulo `2 ^ (k + 1)` only sees `a j` modulo `2` for `j < m - 1`.
3. Over `ZMod 2`, `S` satisfies `(1 + X ^ 2) * S + X * S ^ 2 = 1 + X ^ 4`, which implies the
   required congruences modulo `2 ^ (k + 1)` on `S` for both odd and even `m`.
-/

namespace OMA.P_oeis_a397594

open OMA.S_oeis_a397594
open PowerSeries
open scoped PowerSeries

section ArithmeticHelpers

private lemma exists_two_pow_mul_odd : ∀ m : ℕ, 0 < m →
    ∃ k u : ℕ, Odd u ∧ m = 2 ^ k * u := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases he : Even m
    · obtain ⟨q, hq⟩ := he
      have hq2 : m = 2 * q := by omega
      have hq_pos : 0 < q := by omega
      have hq_lt : q < m := by omega
      obtain ⟨k, u, hu, hqk⟩ := ih q hq_lt hq_pos
      refine ⟨k + 1, u, hu, ?_⟩
      rw [hq2, hqk, pow_succ']
      ring
    · exact ⟨0, m, Nat.not_even_iff_odd.mp he, by ring⟩

private lemma lt_two_pow_mul_odd_r {r : ℕ} (hr : 0 < r) :
    ∀ v : ℕ, 2 ^ v ∣ r → v + 1 ≤ r := by
  intro v hv
  have hle : 2 ^ v ≤ r := Nat.le_of_dvd hr hv
  have hlt : v < 2 ^ v := Nat.lt_two_pow_self
  omega

private lemma add_two_le_two_pow_mul_odd_r {r : ℕ} (hr : 3 ≤ r) :
    ∀ v : ℕ, 2 ^ v ∣ r → v + 2 ≤ r := by
  intro v hv
  have hle : 2 ^ v ≤ r := Nat.le_of_dvd (by omega) hv
  rcases v with _ | _ | v
  · omega
  · have h2 : 2 ∣ r := by simpa using hv
    obtain ⟨w, rfl⟩ := h2
    omega
  · have hpow : ∀ n : ℕ, n + 4 ≤ 2 ^ (n + 2) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ihn =>
        rw [pow_succ]
        omega
    have hle' : 2 ^ (v + 2) ≤ r := by simpa using hle
    exact le_trans (hpow v) hle'

private lemma two_pow_dvd_choose_mul_two_pow_gen (delta : ℕ) {m r k : ℕ}
    (hm : 0 < m) (hkm : 2 ^ k ∣ m) (hr : 1 ≤ r) (_hrm : r ≤ m)
    (hstep : ∀ v : ℕ, 2 ^ v ∣ r → v + delta ≤ r) :
    (2 ^ (k + delta) : ℤ) ∣ (m.choose r : ℤ) * 2 ^ r := by
  obtain ⟨v, w, hw_odd, hrv⟩ := exists_two_pow_mul_odd r (by omega)
  have hvr : v + delta ≤ r := hstep v ⟨w, hrv⟩
  have hrec : r * m.choose r = m * (m - 1).choose (r - 1) := by
    have h1 : r = (r - 1) + 1 := by omega
    have h2 : m = (m - 1) + 1 := by omega
    rw [h1, h2]
    have := (Nat.add_one_mul_choose_eq (m - 1) (r - 1)).symm
    rw [mul_comm] at this
    exact this
  have hrec_int : (r : ℤ) * (m.choose r : ℤ) = (m : ℤ) * ((m - 1).choose (r - 1) : ℤ) := by
    exact_mod_cast hrec
  obtain ⟨u, hmu⟩ := hkm
  have hmul_dvd : (2 ^ (k + delta + v) : ℤ) ∣ (r : ℤ) * ((m.choose r : ℤ) * 2 ^ r) := by
    have heq : (r : ℤ) * ((m.choose r : ℤ) * 2 ^ r) =
        ((m : ℤ) * 2 ^ r) * ((m - 1).choose (r - 1) : ℤ) := by
      calc (r : ℤ) * ((m.choose r : ℤ) * 2 ^ r)
          = ((r : ℤ) * (m.choose r : ℤ)) * 2 ^ r := by ring
        _ = ((m : ℤ) * ((m - 1).choose (r - 1) : ℤ)) * 2 ^ r := by rw [hrec_int]
        _ = ((m : ℤ) * 2 ^ r) * ((m - 1).choose (r - 1) : ℤ) := by ring
    rw [heq]
    refine dvd_mul_of_dvd_left ?_ _
    have hpow_le : (2 ^ (k + delta + v) : ℤ) ∣ (2 ^ k * 2 ^ r : ℤ) := by
      have hexp : k + delta + v ≤ k + r := by omega
      rw [← pow_add]
      exact_mod_cast Nat.pow_dvd_pow 2 hexp
    refine dvd_trans hpow_le ?_
    rw [hmu]
    push_cast
    exact ⟨(u : ℤ), by ring⟩
  have hsplit : (r : ℤ) * ((m.choose r : ℤ) * 2 ^ r) =
      (2 ^ v : ℤ) * ((w : ℤ) * ((m.choose r : ℤ) * 2 ^ r)) := by
    rw [hrv]
    push_cast
    ring
  rw [hsplit] at hmul_dvd
  have hpow_split : (2 ^ (k + delta + v) : ℤ) = (2 ^ v : ℤ) * (2 ^ (k + delta) : ℤ) := by
    rw [← pow_add]
    ring_nf
  rw [hpow_split] at hmul_dvd
  have hw_dvd : (2 ^ (k + delta) : ℤ) ∣ (w : ℤ) * ((m.choose r : ℤ) * 2 ^ r) :=
    (Int.mul_dvd_mul_iff_left (by positivity)).mp hmul_dvd
  have hcop : IsCoprime (2 ^ (k + delta) : ℤ) (w : ℤ) := by
    have hnat : Nat.Coprime (2 ^ (k + delta)) w := by
      apply Nat.Coprime.pow_left
      exact Nat.coprime_two_left.mpr hw_odd
    exact hnat.isCoprime
  exact hcop.dvd_of_dvd_mul_left hw_dvd

private lemma two_pow_dvd_choose_mul_two_pow {m r k : ℕ}
    (hm : 0 < m) (hkm : 2 ^ k ∣ m) (hr : 1 ≤ r) (hrm : r ≤ m) :
    (2 ^ (k + 1) : ℤ) ∣ (m.choose r : ℤ) * 2 ^ r :=
  two_pow_dvd_choose_mul_two_pow_gen 1 hm hkm hr hrm
    (fun v hv => lt_two_pow_mul_odd_r (by omega) v hv)

private lemma two_pow_dvd_choose_mul_two_pow_ge3 {m r k : ℕ}
    (hm : 0 < m) (hkm : 2 ^ k ∣ m) (hr : 3 ≤ r) (hrm : r ≤ m) :
    (2 ^ (k + 2) : ℤ) ∣ (m.choose r : ℤ) * 2 ^ r :=
  two_pow_dvd_choose_mul_two_pow_gen 2 hm hkm (by omega) hrm
    (fun v hv => add_two_le_two_pow_mul_odd_r hr v hv)

end ArithmeticHelpers

section TargetSequence

open Classical in
private noncomputable def s (n : ℕ) : ℤ :=
  if n ≤ 3 then (if n = 3 then 0 else 1)
  else if ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k + 1) then 1 else 0

private lemma s_zero : s 0 = 1 := by simp [s]
private lemma s_one : s 1 = 1 := by simp [s]
private lemma s_two : s 2 = 1 := by simp [s]
private lemma s_three : s 3 = 0 := by simp [s]

private lemma s_mem_zero_one (n : ℕ) : s n = 0 ∨ s n = 1 := by
  unfold s
  split_ifs <;> simp

private lemma s_sq_eq_self (n : ℕ) : s n * s n = s n := by
  rcases s_mem_zero_one n with h | h <;> simp [h]

private lemma s_gt_three {n : ℕ} (hn : 3 < n) :
    s n = 1 ↔ ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k + 1) := by
  unfold s
  rw [if_neg (by omega)]
  split_ifs with h <;> simp [h]

private lemma s_odd_iff_gt_three {n : ℕ} (hn : 3 < n) :
    Odd (s n) ↔ ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k + 1) := by
  rw [← s_gt_three hn]
  rcases s_mem_zero_one n with h | h <;> simp [h]

private lemma s_even_index (j : ℕ) : s (2 * j) = if j ≤ 1 then 1 else 0 := by
  by_cases hj : j ≤ 1
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [s]
  · rw [if_neg hj]
    unfold s
    rw [if_neg (by omega)]
    rw [if_neg]
    rintro ⟨k, hk, h⟩
    have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have h4 : 4 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    obtain ⟨t, ht⟩ := h2
    omega

private noncomputable def S : ℤ⟦X⟧ := PowerSeries.mk s

private noncomputable def S2 : (ZMod 2)⟦X⟧ := S.map (Int.castRingHom (ZMod 2))

private lemma coeff_S (n : ℕ) : coeff n S = s n := by
  simp [S]

private lemma coeff_S2 (n : ℕ) : coeff n S2 = (s n : ZMod 2) := by
  simp [S2, S]

end TargetSequence

section PowerSeriesParity

private lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := by
  fin_cases x <;> rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_neg (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private lemma ps_zmod2_add_self (f : (ZMod 2)⟦X⟧) : f + f = 0 := by
  ext n
  exact zmod2_add_self _

private lemma ps_zmod2_neg (f : (ZMod 2)⟦X⟧) : -f = f := by
  ext n
  exact zmod2_neg _

private lemma ps_zmod2_two_eq_zero : (2 : (ZMod 2)⟦X⟧) = 0 :=
  calc (2 : (ZMod 2)⟦X⟧) = 1 + 1 := (one_add_one_eq_two).symm
    _ = 0 := ps_zmod2_add_self 1

private lemma coeff_sq_eq {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    coeff n (f ^ 2) =
      (if Even n then (coeff (n / 2) f) ^ 2 else 0) +
        2 * ∑ p ∈ (Finset.antidiagonal n).filter (fun p => p.1 < p.2),
          coeff p.1 f * coeff p.2 f := by
  rw [sq, coeff_mul]
  let g : ℕ × ℕ → R := fun p => coeff p.1 f * coeff p.2 f
  have hsplit1 : ∑ p ∈ Finset.antidiagonal n, g p =
      (∑ p ∈ (Finset.antidiagonal n).filter (fun p => p.1 = p.2), g p) +
        (∑ p ∈ (Finset.antidiagonal n).filter (fun p => ¬ p.1 = p.2), g p) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsplit2 : ∑ p ∈ (Finset.antidiagonal n).filter (fun p => ¬ p.1 = p.2), g p =
      (∑ p ∈ ((Finset.antidiagonal n).filter (fun p => ¬ p.1 = p.2)).filter
          (fun p => p.1 < p.2), g p) +
        (∑ p ∈ ((Finset.antidiagonal n).filter (fun p => ¬ p.1 = p.2)).filter
          (fun p => ¬ p.1 < p.2), g p) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlt_eq : ((Finset.antidiagonal n).filter (fun p => ¬ p.1 = p.2)).filter
      (fun p => p.1 < p.2) = (Finset.antidiagonal n).filter (fun p => p.1 < p.2) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm, _⟩, hlt⟩; exact ⟨hm, hlt⟩
    · rintro ⟨hm, hlt⟩; exact ⟨⟨hm, by omega⟩, hlt⟩
  have hgt_eq : ((Finset.antidiagonal n).filter (fun p => ¬ p.1 = p.2)).filter
      (fun p => ¬ p.1 < p.2) = (Finset.antidiagonal n).filter (fun p => p.2 < p.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm, hne⟩, hnlt⟩; exact ⟨hm, by omega⟩
    · rintro ⟨hm, hgt⟩; exact ⟨⟨hm, by omega⟩, by omega⟩
  have hswap : ∑ p ∈ (Finset.antidiagonal n).filter (fun p => p.2 < p.1), g p =
      ∑ p ∈ (Finset.antidiagonal n).filter (fun p => p.1 < p.2), g p := by
    refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro a _ b _ h
      exact Prod.swap_inj.mp h
    · intro q hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hq ⊢
      exact ⟨by omega, hq.2⟩
    · intro p _
      simp [g, mul_comm]
  have hdiag : ∑ p ∈ (Finset.antidiagonal n).filter (fun p => p.1 = p.2), g p =
      if Even n then (coeff (n / 2) f) ^ 2 else 0 := by
    by_cases hn : Even n
    · rw [if_pos hn]
      obtain ⟨k, hk⟩ := hn
      have hn2 : n = 2 * k := by omega
      have hset : (Finset.antidiagonal n).filter (fun p => p.1 = p.2) = {(k, k)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
        omega
      rw [hset, Finset.sum_singleton]
      have hdiv : n / 2 = k := by omega
      rw [hdiv, sq]
    · rw [if_neg hn]
      have hset : (Finset.antidiagonal n).filter (fun p => p.1 = p.2) = ∅ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.notMem_empty, iff_false,
          not_and]
        intro hsum heq
        apply hn
        refine ⟨a, ?_⟩
        omega
      rw [hset, Finset.sum_empty]
  rw [hsplit1, hsplit2, hlt_eq, hgt_eq, hswap, hdiag, ← two_mul]

private lemma coeff_two_mul_sq_zmod2 (f : (ZMod 2)⟦X⟧) (j : ℕ) :
    coeff (2 * j) (f ^ 2) = coeff j f := by
  rw [coeff_sq_eq]
  have hev : Even (2 * j) := ⟨j, by omega⟩
  rw [if_pos hev]
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp [h2]

private lemma coeff_odd_sq_zmod2 (f : (ZMod 2)⟦X⟧) {n : ℕ} (hn : Odd n) :
    coeff n (f ^ 2) = 0 := by
  rw [coeff_sq_eq]
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  rw [if_neg hne]
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp [h2]

private lemma coeff_two_mul_add_one_sq_zmod2 (f : (ZMod 2)⟦X⟧) (j : ℕ) :
    coeff (2 * j + 1) (f ^ 2) = 0 :=
  coeff_odd_sq_zmod2 f ⟨j, rfl⟩

private def EvenSupp {R : Type*} [Ring R] (f : R⟦X⟧) : Prop :=
  ∀ n : ℕ, Odd n → coeff n f = 0

private lemma evenSupp_one {R : Type*} [Ring R] : EvenSupp (1 : R⟦X⟧) := by
  intro n hn
  rw [coeff_one, if_neg]
  rintro rfl
  exact (by decide : ¬ Odd 0) hn

private lemma evenSupp_X_pow_two {R : Type*} [Ring R] : EvenSupp ((X : R⟦X⟧) ^ 2) := by
  intro n hn
  rw [coeff_X_pow, if_neg]
  rintro rfl
  exact (by decide : ¬ Odd 2) hn

private lemma evenSupp_X_pow_four {R : Type*} [Ring R] : EvenSupp ((X : R⟦X⟧) ^ 4) := by
  intro n hn
  rw [coeff_X_pow, if_neg]
  rintro rfl
  exact (by decide : ¬ Odd 4) hn

private lemma evenSupp_add {R : Type*} [Ring R] {f g : R⟦X⟧}
    (hf : EvenSupp f) (hg : EvenSupp g) : EvenSupp (f + g) := by
  intro n hn
  rw [map_add, hf n hn, hg n hn, add_zero]

private lemma evenSupp_mul {R : Type*} [Ring R] {f g : R⟦X⟧}
    (hf : EvenSupp f) (hg : EvenSupp g) : EvenSupp (f * g) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  by_cases h1 : Odd p.1
  · rw [hf p.1 h1, zero_mul]
  · have h2 : Odd p.2 := by
      have he1 : Even p.1 := Nat.not_odd_iff_even.mp h1
      obtain ⟨a, ha⟩ := he1
      obtain ⟨b, hb⟩ := hn
      exact ⟨b - a, by omega⟩
    rw [hg p.2 h2, mul_zero]

private lemma evenSupp_pow {R : Type*} [Ring R] {f : R⟦X⟧}
    (hf : EvenSupp f) (k : ℕ) : EvenSupp (f ^ k) := by
  induction k with
  | zero => simpa using evenSupp_one
  | succ k ih =>
    rw [pow_succ]
    exact evenSupp_mul ih hf

private lemma evenSupp_sq_zmod2 (f : (ZMod 2)⟦X⟧) : EvenSupp (f ^ 2) :=
  fun _ hn => coeff_odd_sq_zmod2 f hn

private lemma coeff_two_mul_pow_two_mul_zmod2 (f : (ZMod 2)⟦X⟧) (k j : ℕ) :
    coeff (2 * j) (f ^ (2 * k)) = coeff j (f ^ k) := by
  rw [pow_mul']
  exact coeff_two_mul_sq_zmod2 (f ^ k) j

private lemma coeff_odd_pow_two_mul_zmod2 (f : (ZMod 2)⟦X⟧) (k : ℕ) {n : ℕ} (hn : Odd n) :
    coeff n (f ^ (2 * k)) = 0 := by
  rw [pow_mul']
  exact coeff_odd_sq_zmod2 (f ^ k) hn

private lemma coeff_mul_eq_of_evenSupp_odd {R : Type*} [Ring R]
    {g h₁ h₂ : R⟦X⟧} (hg : EvenSupp g)
    (hh : ∀ j : ℕ, Odd j → coeff j h₁ = coeff j h₂)
    {n : ℕ} (hn : Odd n) :
    coeff n (g * h₁) = coeff n (g * h₂) := by
  simp only [coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  by_cases h1 : Odd p.1
  · simp [hg p.1 h1]
  · have h2 : Odd p.2 := by
      have he1 : Even p.1 := Nat.not_odd_iff_even.mp h1
      obtain ⟨a, ha⟩ := he1
      obtain ⟨b, hb⟩ := hn
      exact ⟨b - a, by omega⟩
    rw [hh p.2 h2]

end PowerSeriesParity

section ZMod2Frobenius

open Classical

private noncomputable def L2 : (ZMod 2)⟦X⟧ :=
  PowerSeries.mk fun n => if ∃ k : ℕ, n = 2 ^ k then 1 else 0

private lemma coeff_L2 (n : ℕ) :
    coeff n L2 = if ∃ k : ℕ, n = 2 ^ k then 1 else 0 := by
  simp [L2]

private lemma L2_add_L2_sq : L2 + L2 ^ 2 = X := by
  ext n
  rw [map_add, coeff_X]
  rcases n with _ | _ | n
  · have h0 : ¬ ∃ k : ℕ, 0 = 2 ^ k := by
      rintro ⟨k, hk⟩
      have : 0 < 2 ^ k := pow_pos (by omega) k
      omega
    have hsq : coeff 0 (L2 ^ 2) = coeff 0 L2 := coeff_two_mul_sq_zmod2 L2 0
    rw [if_neg (by omega), hsq, coeff_L2, if_neg h0, add_zero]
  · have h1 : ∃ k : ℕ, 1 = 2 ^ k := ⟨0, by norm_num⟩
    have hsq : coeff 1 (L2 ^ 2) = 0 := coeff_odd_sq_zmod2 L2 ⟨0, rfl⟩
    rw [if_pos rfl, hsq, coeff_L2, if_pos h1, add_zero]
  · by_cases he : Even (n + 2)
    · obtain ⟨j, hj⟩ := he
      have hn : n + 2 = 2 * j := by omega
      rw [if_neg (by omega), hn, coeff_two_mul_sq_zmod2, coeff_L2, coeff_L2]
      have heq : (∃ k : ℕ, 2 * j = 2 ^ k) ↔ (∃ k : ℕ, j = 2 ^ k) := by
        constructor
        · rintro ⟨k, hk⟩
          rcases k with _ | k
          · omega
          · refine ⟨k, ?_⟩
            rw [pow_succ'] at hk
            omega
        · rintro ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          rw [pow_succ', hk]
      simp only [heq]
      exact zmod2_add_self _
    · have ho : Odd (n + 2) := Nat.not_even_iff_odd.mp he
      have hsq : coeff (n + 2) (L2 ^ 2) = 0 := coeff_odd_sq_zmod2 L2 ho
      have hno : ¬ ∃ k : ℕ, n + 2 = 2 ^ k := by
        rintro ⟨k, hk⟩
        rcases k with _ | k
        · omega
        · have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
          obtain ⟨t, ht⟩ := h2
          obtain ⟨b, hb⟩ := ho
          omega
      rw [if_neg (by omega), hsq, coeff_L2, if_neg hno]
      norm_num

private lemma one_add_X_sq_mul_L2 : (1 + X ^ 2) * L2 = X * S2 := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul']
  rcases n with _ | _ | _ | _ | _ | m
  · have h0 : ¬ ∃ k : ℕ, 0 = 2 ^ k := by
      rintro ⟨k, hk⟩
      have : 0 < 2 ^ k := pow_pos (by omega) k
      omega
    rw [if_neg (by omega), coeff_L2, if_neg h0, add_zero, coeff_zero_X_mul]
  · have h1 : ∃ k : ℕ, 1 = 2 ^ k := ⟨0, by norm_num⟩
    rw [if_neg (by omega), coeff_L2, if_pos h1, add_zero, coeff_succ_X_mul, coeff_S2, s_zero]
    rfl
  · have h2 : ∃ k : ℕ, 2 = 2 ^ k := ⟨1, by norm_num⟩
    have h0 : ¬ ∃ k : ℕ, 0 = 2 ^ k := by
      rintro ⟨k, hk⟩
      have : 0 < 2 ^ k := pow_pos (by omega) k
      omega
    rw [if_pos (by omega), show 2 - 2 = 0 by rfl, coeff_L2, coeff_L2, if_pos h2, if_neg h0,
      coeff_succ_X_mul, coeff_S2, s_one]
    rfl
  · have h3 : ¬ ∃ k : ℕ, 3 = 2 ^ k := by
      rintro ⟨k, hk⟩
      rcases k with _ | _ | k
      · omega
      · omega
      · have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    have h1 : ∃ k : ℕ, 1 = 2 ^ k := ⟨0, by norm_num⟩
    rw [if_pos (by omega), show 3 - 2 = 1 by rfl, coeff_L2, coeff_L2, if_neg h3, if_pos h1,
      coeff_succ_X_mul, coeff_S2, s_two]
    rfl
  · have h4 : ∃ k : ℕ, 4 = 2 ^ k := ⟨2, by norm_num⟩
    have h2 : ∃ k : ℕ, 2 = 2 ^ k := ⟨1, by norm_num⟩
    rw [if_pos (by omega), show 4 - 2 = 2 by rfl, coeff_L2, coeff_L2, if_pos h4, if_pos h2,
      coeff_succ_X_mul, coeff_S2, s_three]
    rfl
  · rw [if_pos (by omega), show m + 5 - 2 = m + 3 by omega, coeff_succ_X_mul,
      coeff_S2, coeff_L2, coeff_L2]
    have hs4 : s (m + 4) =
        if ∃ k : ℕ, 1 < k ∧ (m + 4 = 2 ^ k - 1 ∨ m + 4 = 2 ^ k + 1) then 1 else 0 := by
      unfold s
      rw [if_neg (by omega)]
    rw [hs4]
    have hdisj : ¬ ((∃ k : ℕ, m + 5 = 2 ^ k) ∧ (∃ k : ℕ, m + 3 = 2 ^ k)) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have ha3 : 3 ≤ a := by
        by_contra h
        have : a ≤ 2 := by omega
        have : 2 ^ a ≤ 4 := Nat.pow_le_pow_right (by omega) this
        omega
      have hb2 : 2 ≤ b := by
        by_contra h
        have : b ≤ 1 := by omega
        have : 2 ^ b ≤ 2 := Nat.pow_le_pow_right (by omega) this
        omega
      have h4a : 4 ∣ 2 ^ a := by
        simpa using Nat.pow_dvd_pow 2 (show 2 ≤ a by omega)
      have h4b : 4 ∣ 2 ^ b := by
        simpa using Nat.pow_dvd_pow 2 hb2
      obtain ⟨qa, hqa⟩ := h4a
      obtain ⟨qb, hqb⟩ := h4b
      rw [hqa] at ha
      rw [hqb] at hb
      omega
    have heqv : ((∃ k : ℕ, m + 5 = 2 ^ k) ∨ (∃ k : ℕ, m + 3 = 2 ^ k)) ↔
        (∃ k : ℕ, 1 < k ∧ (m + 4 = 2 ^ k - 1 ∨ m + 4 = 2 ^ k + 1)) := by
      constructor
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · have hk2 : 1 < k := by
            by_contra h
            have : k ≤ 1 := by omega
            have : 2 ^ k ≤ 2 := Nat.pow_le_pow_right (by omega) this
            omega
          exact ⟨k, hk2, Or.inl (by omega)⟩
        · have hk2 : 1 < k := by
            by_contra h
            have : k ≤ 1 := by omega
            have : 2 ^ k ≤ 2 := Nat.pow_le_pow_right (by omega) this
            omega
          exact ⟨k, hk2, Or.inr (by omega)⟩
      · rintro ⟨k, hk, h | h⟩
        · have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact Or.inl ⟨k, by omega⟩
        · exact Or.inr ⟨k, by omega⟩
    by_cases hA : ∃ k : ℕ, m + 5 = 2 ^ k <;> by_cases hB : ∃ k : ℕ, m + 3 = 2 ^ k
    · exact absurd ⟨hA, hB⟩ hdisj
    · have hC : ∃ k : ℕ, 1 < k ∧ (m + 4 = 2 ^ k - 1 ∨ m + 4 = 2 ^ k + 1) :=
        heqv.mp (Or.inl hA)
      rw [if_pos hA, if_neg hB, if_pos hC]
      rfl
    · have hC : ∃ k : ℕ, 1 < k ∧ (m + 4 = 2 ^ k - 1 ∨ m + 4 = 2 ^ k + 1) :=
        heqv.mp (Or.inr hB)
      rw [if_neg hA, if_pos hB, if_pos hC]
      rfl
    · have hC : ¬ ∃ k : ℕ, 1 < k ∧ (m + 4 = 2 ^ k - 1 ∨ m + 4 = 2 ^ k + 1) := by
        intro hc
        rcases heqv.mpr hc with h | h
        · exact hA h
        · exact hB h
      rw [if_neg hA, if_neg hB, if_neg hC]
      rfl

private lemma frob_S2 : (1 + X ^ 2) * S2 + X * S2 ^ 2 = 1 + X ^ 4 := by
  apply PowerSeries.X_mul_cancel
  have hsq : ((1 + X ^ 2 : (ZMod 2)⟦X⟧) ^ 2) = 1 + X ^ 4 := by
    calc (1 + X ^ 2 : (ZMod 2)⟦X⟧) ^ 2
        = 1 + 2 * X ^ 2 + X ^ 4 := by ring
      _ = 1 + 0 * X ^ 2 + X ^ 4 := by rw [ps_zmod2_two_eq_zero]
      _ = 1 + X ^ 4 := by ring
  calc X * ((1 + X ^ 2) * S2 + X * S2 ^ 2)
      = (1 + X ^ 2) * (X * S2) + (X * S2) ^ 2 := by ring
    _ = (1 + X ^ 2) * ((1 + X ^ 2) * L2) + ((1 + X ^ 2) * L2) ^ 2 := by rw [one_add_X_sq_mul_L2]
    _ = (1 + X ^ 2) ^ 2 * (L2 + L2 ^ 2) := by ring
    _ = (1 + X ^ 4) * X := by rw [hsq, L2_add_L2_sq]
    _ = X * (1 + X ^ 4) := by ring

end ZMod2Frobenius

section OddPowerSum

private noncomputable def S2_even : (ZMod 2)⟦X⟧ := 1 + X ^ 2
private noncomputable def S2_odd : (ZMod 2)⟦X⟧ := S2 - S2_even

private lemma S2_odd_coeff_even (j : ℕ) : coeff (2 * j) S2_odd = 0 := by
  simp only [S2_odd, S2_even, map_sub, map_add, coeff_one, coeff_X_pow, coeff_S2, s_even_index]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · by_cases hj1 : j = 1
    · subst hj1; simp
    · have hj2 : ¬ j ≤ 1 := by omega
      simp [hj0, hj1, hj2]

private lemma S2_pow_two_mul_add_one_coeff_even (k i : ℕ) :
    coeff (2 * i) (S2 ^ (2 * k + 1)) =
      if i = 0 then coeff 0 (S2 ^ k) else coeff i (S2 ^ k) + coeff (i - 1) (S2 ^ k) := by
  have hdecomp : S2 ^ (2 * k + 1) =
      (1 + X ^ 2) * (S2 ^ k) ^ 2 + S2_odd * (S2 ^ k) ^ 2 := by
    have hS : S2 = (1 + X ^ 2) + S2_odd := by
      simp [S2_odd, S2_even]
    rw [pow_succ']
    nth_rw 1 [hS]
    rw [add_mul, ← pow_mul']
  have hodd_vanish : coeff (2 * i) (S2_odd * (S2 ^ k) ^ 2) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = 2 * i := Finset.mem_antidiagonal.mp hp
    by_cases he : Even p.1
    · obtain ⟨a, ha⟩ := he
      have hp1 : p.1 = 2 * a := by omega
      rw [hp1, S2_odd_coeff_even, zero_mul]
    · have ho1 : Odd p.1 := Nat.not_even_iff_odd.mp he
      have ho2 : Odd p.2 := by
        obtain ⟨a, ha⟩ := ho1
        exact ⟨i - a - 1, by omega⟩
      rw [coeff_odd_sq_zmod2 (S2 ^ k) ho2, mul_zero]
  rw [hdecomp, map_add, hodd_vanish, add_zero, add_mul, one_mul, map_add,
    coeff_two_mul_sq_zmod2, coeff_X_pow_mul']
  rcases i with _ | i
  · simp
  · rw [if_pos (by omega), if_neg (Nat.succ_ne_zero i)]
    have hsub : 2 * (i + 1) - 2 = 2 * i := by omega
    rw [hsub, coeff_two_mul_sq_zmod2]
    simp

private lemma sum_even_S2_pow_two_mul_add_one (k n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), coeff (2 * i) (S2 ^ (2 * k + 1))) = coeff n (S2 ^ k) := by
  induction n with
  | zero =>
    simp [S2_pow_two_mul_add_one_coeff_even]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, S2_pow_two_mul_add_one_coeff_even, if_neg (Nat.succ_ne_zero n)]
    have : n + 1 - 1 = n := rfl
    rw [this]
    calc coeff n (S2 ^ k) + (coeff (n + 1) (S2 ^ k) + coeff n (S2 ^ k))
        = (coeff n (S2 ^ k) + coeff n (S2 ^ k)) + coeff (n + 1) (S2 ^ k) := by ring
      _ = 0 + coeff (n + 1) (S2 ^ k) := by rw [zmod2_add_self]
      _ = coeff (n + 1) (S2 ^ k) := zero_add _

private lemma S2_pow_two_mul_add_one_coeff_odd (k r : ℕ) :
    coeff (2 * r + 1) (S2 ^ (2 * k + 1)) =
      ∑ j ∈ Finset.range (r + 1), coeff j (S2 ^ (k + 1)) := by
  have heq : (1 + X ^ 2) * S2 ^ (2 * k + 1) =
      X * S2 ^ (2 * k + 2) + (1 + X ^ 4) * (S2 ^ k) ^ 2 := by
    have hmul := congrArg (· * (S2 ^ k) ^ 2) frob_S2
    have hpow2k : (S2 ^ k) ^ 2 = S2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hadd : (1 + X ^ 2) * S2 ^ (2 * k + 1) + X * S2 ^ (2 * k + 2) =
        (1 + X ^ 4) * (S2 ^ k) ^ 2 := by
      calc (1 + X ^ 2) * S2 ^ (2 * k + 1) + X * S2 ^ (2 * k + 2)
          = ((1 + X ^ 2) * S2 + X * S2 ^ 2) * S2 ^ (2 * k) := by
            rw [pow_succ', pow_add]
            ring
        _ = ((1 + X ^ 2) * S2 + X * S2 ^ 2) * (S2 ^ k) ^ 2 := by rw [hpow2k]
        _ = (1 + X ^ 4) * (S2 ^ k) ^ 2 := hmul
    calc (1 + X ^ 2) * S2 ^ (2 * k + 1)
        = (1 + X ^ 2) * S2 ^ (2 * k + 1) + (X * S2 ^ (2 * k + 2) + X * S2 ^ (2 * k + 2)) := by
          rw [ps_zmod2_add_self, add_zero]
      _ = ((1 + X ^ 2) * S2 ^ (2 * k + 1) + X * S2 ^ (2 * k + 2)) + X * S2 ^ (2 * k + 2) := by
          ring
      _ = X * S2 ^ (2 * k + 2) + (1 + X ^ 4) * (S2 ^ k) ^ 2 := by
          rw [hadd]; ring
  have heven : EvenSupp ((1 + X ^ 4) * (S2 ^ k) ^ 2) :=
    evenSupp_mul (evenSupp_add evenSupp_one evenSupp_X_pow_four) (evenSupp_sq_zmod2 _)
  have hstep : ∀ i : ℕ,
      (if i = 0 then coeff 1 (S2 ^ (2 * k + 1))
        else coeff (2 * i + 1) (S2 ^ (2 * k + 1)) + coeff (2 * i - 1) (S2 ^ (2 * k + 1))) =
      coeff i (S2 ^ (k + 1)) := by
    intro i
    have hci := congrArg (coeff (2 * i + 1)) heq
    rw [add_mul, one_mul, map_add, coeff_X_pow_mul', map_add,
      coeff_succ_X_mul, heven (2 * i + 1) ⟨i, rfl⟩, add_zero,
      show 2 * k + 2 = 2 * (k + 1) by omega, coeff_two_mul_pow_two_mul_zmod2] at hci
    rcases i with _ | i
    · simpa using hci
    · rw [if_neg (Nat.succ_ne_zero i)]
      rw [if_pos (by omega), show 2 * (i + 1) + 1 - 2 = 2 * (i + 1) - 1 by omega] at hci
      exact hci
  induction r with
  | zero =>
    have h0 := hstep 0
    simpa using h0
  | succ r ih =>
    have hr := hstep (r + 1)
    rw [if_neg (Nat.succ_ne_zero r), show 2 * (r + 1) - 1 = 2 * r + 1 by omega] at hr
    rw [Finset.sum_range_succ, ← ih]
    calc coeff (2 * (r + 1) + 1) (S2 ^ (2 * k + 1))
        = coeff (2 * (r + 1) + 1) (S2 ^ (2 * k + 1)) +
            (coeff (2 * r + 1) (S2 ^ (2 * k + 1)) + coeff (2 * r + 1) (S2 ^ (2 * k + 1))) := by
          rw [zmod2_add_self, add_zero]
      _ = (coeff (2 * (r + 1) + 1) (S2 ^ (2 * k + 1)) + coeff (2 * r + 1) (S2 ^ (2 * k + 1))) +
            coeff (2 * r + 1) (S2 ^ (2 * k + 1)) := by ring
      _ = coeff (r + 1) (S2 ^ (k + 1)) + coeff (2 * r + 1) (S2 ^ (2 * k + 1)) := by rw [hr]
      _ = coeff (2 * r + 1) (S2 ^ (2 * k + 1)) + coeff (r + 1) (S2 ^ (k + 1)) := add_comm _ _

private lemma sum_range_even_odd_succ {R : Type*} [AddCommMonoid R] (g : ℕ → R) (k : ℕ) :
    (∑ j ∈ Finset.range (2 * k + 1), g j) =
      (∑ i ∈ Finset.range (k + 1), g (2 * i)) + (∑ i ∈ Finset.range k, g (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => g (2 * i)) (k + 1),
      Finset.sum_range_succ (fun i => g (2 * i + 1)) k,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    abel

private lemma sum_range_even_odd {R : Type*} [AddCommMonoid R] (g : ℕ → R) (k : ℕ) :
    (∑ j ∈ Finset.range (2 * k), g j) =
      (∑ i ∈ Finset.range k, g (2 * i)) + (∑ i ∈ Finset.range k, g (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => g (2 * i)) k,
      Finset.sum_range_succ (fun i => g (2 * i + 1)) k]
    abel

private lemma sum_range_prefix_sum_zmod2 (f : ℕ → ZMod 2) (k : ℕ) :
    (∑ r ∈ Finset.range k, ∑ j ∈ Finset.range (r + 1), f j) =
      ∑ j ∈ Finset.range k, ((k - j : ℕ) : ZMod 2) * f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun j => ((k + 1 - j : ℕ) : ZMod 2) * f j) k]
    have hsplit : (∑ j ∈ Finset.range (k + 1), f j) = (∑ j ∈ Finset.range k, f j) + f k :=
      Finset.sum_range_succ f k
    rw [hsplit, show k + 1 - k = 1 by omega, Nat.cast_one, one_mul, ← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxk : x < k := Finset.mem_range.mp hx
    have hsub : k + 1 - x = (k - x) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
    ring

private noncomputable def T2 (m : ℕ) : ZMod 2 :=
  ∑ j ∈ Finset.range m, coeff j (S2 ^ m)

private noncomputable def U2 (k : ℕ) : ZMod 2 :=
  coeff k (S2 ^ k) + ∑ j ∈ Finset.range k, ((k - j : ℕ) : ZMod 2) * coeff j (S2 ^ (k + 1))

private lemma T2_two_mul_add_one (k : ℕ) : T2 (2 * k + 1) = U2 k := by
  unfold T2 U2
  rw [sum_range_even_odd_succ, sum_even_S2_pow_two_mul_add_one]
  congr 1
  have hodd : (∑ i ∈ Finset.range k, coeff (2 * i + 1) (S2 ^ (2 * k + 1))) =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (i + 1), coeff j (S2 ^ (k + 1)) := by
    refine Finset.sum_congr rfl fun i _ => S2_pow_two_mul_add_one_coeff_odd k i
  rw [hodd, sum_range_prefix_sum_zmod2]

private lemma U2_two_mul_add_one (t : ℕ) : U2 (2 * t + 1) = 0 := by
  unfold U2
  rw [S2_pow_two_mul_add_one_coeff_odd t t]
  have hsum : (∑ j ∈ Finset.range (2 * t + 1),
      ((2 * t + 1 - j : ℕ) : ZMod 2) * coeff j (S2 ^ (2 * t + 1 + 1))) =
      ∑ j ∈ Finset.range (t + 1), coeff j (S2 ^ (t + 1)) := by
    rw [sum_range_even_odd_succ]
    have hodd_zero : (∑ i ∈ Finset.range t,
        ((2 * t + 1 - (2 * i + 1) : ℕ) : ZMod 2) * coeff (2 * i + 1) (S2 ^ (2 * t + 1 + 1))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, coeff_odd_pow_two_mul_zmod2 S2 (t + 1) ⟨i, rfl⟩,
        mul_zero]
    have heven_eq : (∑ i ∈ Finset.range (t + 1),
        ((2 * t + 1 - 2 * i : ℕ) : ZMod 2) * coeff (2 * i) (S2 ^ (2 * t + 1 + 1))) =
        ∑ i ∈ Finset.range (t + 1), coeff i (S2 ^ (t + 1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hit : i < t + 1 := Finset.mem_range.mp hi
      have hcast : ((2 * t + 1 - 2 * i : ℕ) : ZMod 2) = 1 := by
        rw [show 2 * t + 1 - 2 * i = 2 * (t - i) + 1 by omega, Nat.cast_add, Nat.cast_mul]
        have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
        rw [h2, zero_mul, zero_add, Nat.cast_one]
      rw [hcast, one_mul, show 2 * t + 1 + 1 = 2 * (t + 1) by omega,
        coeff_two_mul_pow_two_mul_zmod2]
    rw [hodd_zero, add_zero, heven_eq]
  rw [hsum]
  exact zmod2_add_self _

private lemma U2_two_mul {t : ℕ} : U2 (2 * t) = U2 t := by
  unfold U2
  rw [coeff_two_mul_pow_two_mul_zmod2]
  congr 1
  rw [sum_range_even_odd]
  have heven_zero : (∑ i ∈ Finset.range t,
      ((2 * t - 2 * i : ℕ) : ZMod 2) * coeff (2 * i) (S2 ^ (2 * t + 1))) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hcast : ((2 * t - 2 * i : ℕ) : ZMod 2) = 0 := by
      rw [show 2 * t - 2 * i = 2 * (t - i) by omega, Nat.cast_mul]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]
    rw [hcast, zero_mul]
  have hodd_eq : (∑ i ∈ Finset.range t,
      ((2 * t - (2 * i + 1) : ℕ) : ZMod 2) * coeff (2 * i + 1) (S2 ^ (2 * t + 1))) =
      ∑ j ∈ Finset.range t, ((t - j : ℕ) : ZMod 2) * coeff j (S2 ^ (t + 1)) := by
    have h1 : (∑ i ∈ Finset.range t,
        ((2 * t - (2 * i + 1) : ℕ) : ZMod 2) * coeff (2 * i + 1) (S2 ^ (2 * t + 1))) =
        ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range (i + 1), coeff j (S2 ^ (t + 1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hit : i < t := Finset.mem_range.mp hi
      have hcast : ((2 * t - (2 * i + 1) : ℕ) : ZMod 2) = 1 := by
        rw [show 2 * t - (2 * i + 1) = 2 * (t - i - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul]
        have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
        rw [h2, zero_mul, zero_add, Nat.cast_one]
      rw [hcast, one_mul, S2_pow_two_mul_add_one_coeff_odd]
    rw [h1, sum_range_prefix_sum_zmod2]
  rw [heven_zero, zero_add, hodd_eq]

private lemma U2_eq_zero : ∀ k : ℕ, 0 < k → U2 k = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases he : Even k
    · obtain ⟨t, ht⟩ := he
      have hk2 : k = 2 * t := by omega
      have ht_pos : 0 < t := by omega
      have ht_lt : t < k := by omega
      rw [hk2, U2_two_mul]
      exact ih t ht_lt ht_pos
    · obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp he
      exact U2_two_mul_add_one t

private lemma T2_odd_eq_zero {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) : T2 m = 0 := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 0 < k := by omega
  rw [T2_two_mul_add_one]
  exact U2_eq_zero k hk

end OddPowerSum

section EvenPowerLift

private noncomputable def S_sq : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if Even n then s (n / 2) else 0

private noncomputable def D : ℤ⟦X⟧ :=
  PowerSeries.mk fun n =>
    ∑ p ∈ (Finset.antidiagonal n).filter (fun p => p.1 < p.2), s p.1 * s p.2

private lemma S_sq_evenSupp : EvenSupp S_sq := by
  intro n hn
  simp [S_sq, Nat.not_even_iff_odd.mpr hn]

private lemma S_sq_add_two_mul_D : S ^ 2 = S_sq + C 2 * D := by
  ext n
  rw [coeff_sq_eq, map_add, coeff_C_mul]
  simp only [S_sq, D, coeff_mk, coeff_S]
  congr 1
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]
    rw [sq, s_sq_eq_self]
  · simp [hn]

private lemma S_sq_map_zmod2 : S_sq.map (Int.castRingHom (ZMod 2)) = S2 ^ 2 := by
  ext n
  rw [coeff_map]
  by_cases hn : Even n
  · obtain ⟨j, hj⟩ := hn
    have hnj : n = 2 * j := by omega
    rw [hnj, coeff_two_mul_sq_zmod2, coeff_S2]
    simp [S_sq, show Even (2 * j) from ⟨j, by omega⟩]
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    rw [coeff_odd_sq_zmod2 S2 ho]
    simp [S_sq, hn]

private lemma D_map_zmod2_odd (r : ℕ) :
    coeff (2 * r + 1) (D.map (Int.castRingHom (ZMod 2))) = coeff (2 * r + 1) (X * S2 ^ 2) := by
  rw [coeff_map]
  simp only [D, coeff_mk, map_sum, map_mul]
  have h1 : coeff (2 * r + 1) (S2_even * S2_odd) =
      coeff (2 * r + 1) (X * S2 ^ 2) := by
    have heq : S2_even * S2_odd = X * S2 ^ 2 := by
      have hsq : ((1 + X ^ 2 : (ZMod 2)⟦X⟧) ^ 2) = 1 + X ^ 4 := by
        calc (1 + X ^ 2 : (ZMod 2)⟦X⟧) ^ 2
            = 1 + 2 * X ^ 2 + X ^ 4 := by ring
          _ = 1 + 0 * X ^ 2 + X ^ 4 := by rw [ps_zmod2_two_eq_zero]
          _ = 1 + X ^ 4 := by ring
      calc S2_even * S2_odd
          = (1 + X ^ 2) * (S2 - (1 + X ^ 2)) := rfl
        _ = (1 + X ^ 2) * S2 - (1 + X ^ 2) ^ 2 := by ring
        _ = (1 + X ^ 2) * S2 - (1 + X ^ 4) := by rw [hsq]
        _ = (1 + X ^ 2) * S2 + -(1 + X ^ 4) := sub_eq_add_neg _ _
        _ = (1 + X ^ 2) * S2 + (1 + X ^ 4) := by rw [ps_zmod2_neg]
        _ = (1 + X ^ 2) * S2 + ((1 + X ^ 2) * S2 + X * S2 ^ 2) := by rw [frob_S2]
        _ = ((1 + X ^ 2) * S2 + (1 + X ^ 2) * S2) + X * S2 ^ 2 := by ring
        _ = 0 + X * S2 ^ 2 := by rw [ps_zmod2_add_self]
        _ = X * S2 ^ 2 := zero_add _
    rw [heq]
  rw [← h1, coeff_mul]
  let A_lt := (Finset.antidiagonal (2 * r + 1)).filter (fun p => p.1 < p.2)
  let A_ev := (Finset.antidiagonal (2 * r + 1)).filter (fun p => Even p.1)
  have hsum_ev : (∑ p ∈ Finset.antidiagonal (2 * r + 1), coeff p.1 S2_even * coeff p.2 S2_odd) =
      ∑ p ∈ A_ev, (s p.1 : ZMod 2) * (s p.2 : ZMod 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (2 * r + 1)) (fun p => Even p.1)]
    have hnot : (∑ p ∈ (Finset.antidiagonal (2 * r + 1)).filter (fun p => ¬ Even p.1),
        coeff p.1 S2_even * coeff p.2 S2_odd) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      have ho : Odd p.1 := Nat.not_even_iff_odd.mp hp.2
      have hev_supp : coeff p.1 S2_even = 0 := by
        simp only [S2_even, map_add, coeff_one, coeff_X_pow]
        obtain ⟨a, ha⟩ := ho
        rw [if_neg (by omega), if_neg (by omega), add_zero]
      rw [hev_supp, zero_mul]
    rw [hnot, add_zero]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [A_ev, Finset.mem_filter, Finset.mem_antidiagonal] at hp
    have h1_ev : coeff p.1 S2_even = (s p.1 : ZMod 2) := by
      obtain ⟨a, ha⟩ := hp.2
      rw [show p.1 = 2 * a by omega, S2_even, map_add, coeff_one, coeff_X_pow, s_even_index]
      by_cases ha0 : a = 0
      · subst ha0; simp
      · by_cases ha1 : a = 1
        · subst ha1; simp
        · simp [ha0, ha1, show ¬ a ≤ 1 by omega]
    have h2_odd : coeff p.2 S2_odd = (s p.2 : ZMod 2) := by
      have ho2 : Odd p.2 := by
        obtain ⟨a, ha⟩ := hp.2
        exact ⟨r - a, by omega⟩
      obtain ⟨b, hb⟩ := ho2
      have hev2 : coeff p.2 S2_even = 0 := by
        simp only [S2_even, map_add, coeff_one, coeff_X_pow]
        rw [if_neg (by omega), if_neg (by omega), add_zero]
      rw [S2_odd, map_sub, hev2, sub_zero, coeff_S2]
    rw [h1_ev, h2_odd]
  rw [hsum_ev]
  change (∑ p ∈ A_lt, (Int.castRingHom (ZMod 2)) (s p.1) * (Int.castRingHom (ZMod 2)) (s p.2)) =
    ∑ p ∈ A_ev, (s p.1 : ZMod 2) * (s p.2 : ZMod 2)
  refine Finset.sum_bij (fun p _ => if Even p.1 then p else p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [A_lt, A_ev, Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
    by_cases he : Even p.1
    · simp [he, hp.1]
    · simp only [he, ↓reduceIte, Prod.fst_swap, Prod.snd_swap]
      refine ⟨by omega, ?_⟩
      have ho1 : Odd p.1 := Nat.not_even_iff_odd.mp he
      obtain ⟨a, ha⟩ := ho1
      exact ⟨r - a, by omega⟩
  · intro a ha b hb hab
    simp only [A_lt, Finset.mem_filter, Finset.mem_antidiagonal] at ha hb
    by_cases hae : Even a.1 <;> by_cases hbe : Even b.1
    · simpa [hae, hbe] using hab
    · simp only [hae, ↓reduceIte, hbe] at hab
      exfalso
      have hsum : a.1 + a.2 = 2 * r + 1 := ha.1
      have hswap : a.1 = b.2 ∧ a.2 = b.1 := by
        have h1 := congrArg Prod.fst hab
        have h2 := congrArg Prod.snd hab
        exact ⟨h1, h2⟩
      have ha2 : Odd a.2 := by
        obtain ⟨x, hx⟩ := hae
        exact ⟨r - x, by omega⟩
      have hb2 : Even b.2 := by
        obtain ⟨x, hx⟩ := Nat.not_even_iff_odd.mp hbe
        exact ⟨r - x, by omega⟩
      rw [← hswap.1] at hb2
      omega
    · simp only [hae, ↓reduceIte, hbe] at hab
      exfalso
      have hswap : a.2 = b.1 ∧ a.1 = b.2 := by
        have h1 := congrArg Prod.fst hab
        have h2 := congrArg Prod.snd hab
        exact ⟨h1, h2⟩
      have ha2 : Even a.2 := by
        obtain ⟨x, hx⟩ := Nat.not_even_iff_odd.mp hae
        exact ⟨r - x, by omega⟩
      have hb2 : Odd b.2 := by
        obtain ⟨x, hx⟩ := hbe
        exact ⟨r - x, by omega⟩
      rw [← hswap.2] at hb2
      omega
    · simp only [hae, ↓reduceIte, hbe] at hab
      exact Prod.swap_inj.mp hab
  · intro q hq
    simp only [A_ev, A_lt, Finset.mem_filter, Finset.mem_antidiagonal] at hq ⊢
    by_cases hlt : q.1 < q.2
    · refine ⟨q, ⟨hq.1, hlt⟩, ?_⟩
      simp [hq.2]
    · refine ⟨q.swap, ⟨?_, ?_⟩, ?_⟩
      · rw [Prod.fst_swap, Prod.snd_swap]; omega
      · rw [Prod.fst_swap, Prod.snd_swap]
        have hne : q.1 ≠ q.2 := by
          obtain ⟨a, ha⟩ := hq.2
          omega
        omega
      · have ho2 : ¬ Even q.2 := by
          intro he2
          obtain ⟨a, ha⟩ := hq.2
          obtain ⟨b, hb⟩ := he2
          omega
        simp [ho2]
  · intro p _
    by_cases he : Even p.1
    · simp [he]
    · simp [he, mul_comm]

private lemma coeff_S_pow_even_step {M k : ℕ} (hM : 0 < M) (hk : 1 ≤ k) (hkM : 2 ^ (k - 1) ∣ M) :
    (2 ^ (k + 1) : ℤ) ∣
      coeff (2 * M - 1) (S ^ (2 * M)) - (2 * M : ℤ) * coeff (2 * M - 1) (S_sq ^ (M - 1) * D) := by
  have hexp : S ^ (2 * M) = (C 2 * D + S_sq) ^ M := by
    rw [pow_mul, S_sq_add_two_mul_D, add_comm]
  rw [hexp, add_pow]
  have hmap : coeff (2 * M - 1) (∑ r ∈ Finset.range (M + 1),
      (C 2 * D) ^ r * S_sq ^ (M - r) * (M.choose r : ℤ⟦X⟧)) =
      ∑ r ∈ Finset.range (M + 1), (M.choose r : ℤ) * 2 ^ r *
        coeff (2 * M - 1) (S_sq ^ (M - r) * D ^ r) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hnat : (M.choose r : ℤ⟦X⟧) = C ((M.choose r : ℕ) : ℤ) :=
      (map_natCast C (M.choose r)).symm
    rw [hnat, mul_pow, ← map_pow C 2 r]
    have hcomm : C (2 ^ r : ℤ) * D ^ r * S_sq ^ (M - r) * C (M.choose r : ℤ) =
        C ((M.choose r : ℤ) * 2 ^ r) * (S_sq ^ (M - r) * D ^ r) := by
      rw [map_mul]
      ring
    rw [hcomm, coeff_C_mul]
  rw [hmap]
  have hr0 : coeff (2 * M - 1) (S_sq ^ M) = 0 :=
    evenSupp_pow S_sq_evenSupp M (2 * M - 1) ⟨M - 1, by omega⟩
  have hr0_term : (M.choose 0 : ℤ) * 2 ^ 0 * coeff (2 * M - 1) (S_sq ^ (M - 0) * D ^ 0) = 0 := by
    simp [hr0]
  have hsplit_ge1 : (∑ r ∈ Finset.range (M + 1), (M.choose r : ℤ) * 2 ^ r *
      coeff (2 * M - 1) (S_sq ^ (M - r) * D ^ r)) =
      (2 * M : ℤ) * coeff (2 * M - 1) (S_sq ^ (M - 1) * D) +
        ∑ r ∈ Finset.Ico 2 (M + 1), (M.choose r : ℤ) * 2 ^ r *
          coeff (2 * M - 1) (S_sq ^ (M - r) * D ^ r) := by
    rw [Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < M + 1),
      hr0_term, zero_add]
    simp [mul_comm]
  rw [hsplit_ge1, add_sub_cancel_left]
  refine Finset.dvd_sum fun r hr => ?_
  have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
  have hrM : r ≤ M := by have := (Finset.mem_Ico.mp hr).2; omega
  rcases (by omega : r = 2 ∨ 3 ≤ r) with rfl | hr3
  · have hc2 : (M.choose 2 : ℤ) * 4 = 2 * (M : ℤ) * ((M : ℤ) - 1) := by
      have hch : 2 * M.choose 2 = M * (M - 1) := by
        rw [Nat.choose_two_right]
        have hdvd : 2 ∣ M * (M - 1) := Even.two_dvd (Nat.even_mul_pred_self M)
        exact Nat.mul_div_cancel' hdvd
      have hch_int : 2 * (M.choose 2 : ℤ) = (M : ℤ) * ((M : ℤ) - 1) := by
        have : (M - 1 : ℕ) = (M : ℤ) - 1 := by omega
        calc 2 * (M.choose 2 : ℤ) = ((2 * M.choose 2 : ℕ) : ℤ) := by push_cast; rfl
          _ = ((M * (M - 1) : ℕ) : ℤ) := by rw [hch]
          _ = (M : ℤ) * ((M - 1 : ℕ) : ℤ) := by push_cast; rfl
          _ = (M : ℤ) * ((M : ℤ) - 1) := by rw [this]
      calc (M.choose 2 : ℤ) * 4 = 2 * (2 * (M.choose 2 : ℤ)) := by ring
        _ = 2 * ((M : ℤ) * ((M : ℤ) - 1)) := by rw [hch_int]
        _ = 2 * (M : ℤ) * ((M : ℤ) - 1) := by ring
    have hcoeff_even : (2 : ℤ) ∣ coeff (2 * M - 1) (S_sq ^ (M - 2) * D ^ 2) := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      change (Int.castRingHom (ZMod 2)) (coeff (2 * M - 1) (S_sq ^ (M - 2) * D ^ 2)) = 0
      rw [← coeff_map (Int.castRingHom (ZMod 2)), map_mul, map_pow, map_pow, S_sq_map_zmod2]
      refine evenSupp_mul (evenSupp_pow (evenSupp_sq_zmod2 S2) (M - 2)) (evenSupp_sq_zmod2 _)
        (2 * M - 1) ⟨M - 1, by omega⟩
    rw [show (2 : ℤ) ^ 2 = 4 by norm_num, hc2]
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
    · obtain ⟨w, hw⟩ := hcoeff_even
      rw [hw]
      by_cases hM_odd : Odd M
      · obtain ⟨t, ht⟩ := hM_odd
        have hM1 : (M : ℤ) - 1 = 2 * (t : ℤ) := by omega
        rw [hM1]
        refine ⟨2 * (M : ℤ) * (t : ℤ) * w, by ring⟩
      · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hM_odd
        have hM2 : (M : ℤ) = 2 * (t : ℤ) := by omega
        rw [hM2]
        refine ⟨2 * (t : ℤ) * ((2 * (t : ℤ)) - 1) * w, by ring⟩
    · obtain ⟨u, hMu⟩ := hkM
      obtain ⟨w, hw⟩ := hcoeff_even
      rw [hw, hMu]
      have hpow : (2 ^ (k + 1) : ℤ) = 2 ^ 2 * (2 ^ (k - 1) : ℤ) := by
        rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
      rw [hpow]
      push_cast
      exact ⟨(u : ℤ) * ((2 ^ (k - 1) * (u : ℤ)) - 1) * w, by ring⟩
  · refine dvd_mul_of_dvd_left ?_ _
    have hd := two_pow_dvd_choose_mul_two_pow_ge3 hM hkM hr3 hrM
    rwa [show k - 1 + 2 = k + 1 by omega] at hd

private lemma key_congruence_S {m : ℕ} (hm : 2 ≤ m) {k u : ℕ} (hu : Odd u) (hmk : m = 2 ^ k * u) :
    (2 ^ (k + 1) : ℤ) ∣ ∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (S ^ m) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hmodd : Odd m := by simpa [hmk] using hu
    have hm3 : 3 ≤ m := by
      rcases (by omega : m = 2 ∨ 3 ≤ m) with rfl | h
      · exfalso; exact (by decide : ¬ Odd 2) hmodd
      · exact h
    rw [pow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
    have hsum : (∑ j ∈ Finset.range m, (((m : ℤ) ^ (m - 1 - j) * coeff j (S ^ m) : ℤ) : ZMod 2)) =
        T2 m := by
      unfold T2
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm_zmod2 : ((m : ℤ) : ZMod 2) = 1 := by
        obtain ⟨t, ht⟩ := hmodd
        rw [ht]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2, zero_mul, zero_add]
      rw [Int.cast_mul, Int.cast_pow, hm_zmod2, one_pow, one_mul]
      change (Int.castRingHom (ZMod 2)) (coeff j (S ^ m)) = coeff j (S2 ^ m)
      rw [← coeff_map, map_pow]
      rfl
    change (∑ j ∈ Finset.range m, (((m : ℤ) ^ (m - 1 - j) * coeff j (S ^ m) : ℤ) : ZMod 2)) = 0
    rw [hsum]
    exact T2_odd_eq_zero hm3 hmodd
  · have hk1 : 1 ≤ k := by omega
    let M := 2 ^ (k - 1) * u
    have hM_pos : 0 < M := mul_pos (pow_pos (by omega) _) (Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hu))
    have hm2M : m = 2 * M := by
      rw [hmk, show 2 ^ k * u = 2 * (2 ^ (k - 1) * u) by
        rw [← mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega]]
    have hkm : 2 ^ k ∣ m := ⟨u, hmk⟩
    have hkM : 2 ^ (k - 1) ∣ M := ⟨u, rfl⟩
    have hsum_split : (∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (S ^ m)) =
        (∑ j ∈ Finset.range (m - 2), (m : ℤ) ^ (m - 1 - j) * coeff j (S ^ m)) +
          ((m : ℤ) * coeff (m - 2) (S ^ m) + coeff (m - 1) (S ^ m)) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ m - 2) (by omega : m - 2 ≤ m),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : m - 2 < m),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : m - 2 + 1 < m),
        show m - 2 + 1 = m - 1 by omega, show m - 1 + 1 = m by omega,
        Finset.Ico_self, Finset.sum_empty, add_zero,
        show m - 1 - (m - 2) = 1 by omega, show m - 1 - (m - 1) = 0 by omega]
      simp
    rw [hsum_split]
    refine dvd_add ?_ ?_
    · refine Finset.dvd_sum fun j hj => ?_
      have hj_lt : j < m - 2 := Finset.mem_range.mp hj
      have hexp : 2 ≤ m - 1 - j := by omega
      refine dvd_mul_of_dvd_left ?_ _
      have hd1 : (2 ^ (k + 1) : ℤ) ∣ (2 ^ (2 * k) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow 2 (by omega)
      have hd2 : (2 ^ (2 * k) : ℤ) ∣ (m : ℤ) ^ (m - 1 - j) := by
        have hd_m : (2 ^ k : ℤ) ∣ (m : ℤ) := by exact_mod_cast hkm
        have hd_pow : ((2 ^ k : ℤ) ^ 2) ∣ (m : ℤ) ^ 2 := pow_dvd_pow_of_dvd hd_m 2
        rw [← pow_mul, mul_comm k 2] at hd_pow
        exact dvd_trans hd_pow (pow_dvd_pow (m : ℤ) hexp)
      exact dvd_trans hd1 hd2
    · have hlift := coeff_S_pow_even_step hM_pos hk1 hkM
      have hm2M_int : (m : ℤ) = 2 * (M : ℤ) := by exact_mod_cast hm2M
      rw [← hm2M, ← hm2M_int] at hlift
      have hS_sq_D_zmod2 : ((coeff (m - 1) (S_sq ^ (M - 1) * D) : ℤ) : ZMod 2) = coeff (M - 1) (S2 ^ M) := by
        change (Int.castRingHom (ZMod 2)) (coeff (m - 1) (S_sq ^ (M - 1) * D)) = coeff (M - 1) (S2 ^ M)
        rw [← coeff_map (Int.castRingHom (ZMod 2)), map_mul, map_pow, S_sq_map_zmod2]
        have hM1 : (S2 ^ 2) ^ (M - 1) = S2 ^ (2 * (M - 1)) := by rw [← pow_mul]
        rw [hM1]
        have heven_g : EvenSupp (S2 ^ (2 * (M - 1))) := by
          rw [pow_mul']
          exact evenSupp_sq_zmod2 _
        have hodd_m1 : Odd (m - 1) := by
          rw [hm2M]
          exact ⟨M - 1, by omega⟩
        have heq_D : coeff (m - 1) (S2 ^ (2 * (M - 1)) * D.map (Int.castRingHom (ZMod 2))) =
            coeff (m - 1) (S2 ^ (2 * (M - 1)) * (X * S2 ^ 2)) := by
          refine coeff_mul_eq_of_evenSupp_odd heven_g (fun j hj => ?_) hodd_m1
          obtain ⟨r, rfl⟩ := hj
          exact D_map_zmod2_odd r
        rw [heq_D]
        have hmul_pow : S2 ^ (2 * (M - 1)) * (X * S2 ^ 2) = X * S2 ^ (2 * M) := by
          calc S2 ^ (2 * (M - 1)) * (X * S2 ^ 2)
              = X * (S2 ^ (2 * (M - 1)) * S2 ^ 2) := by ring
            _ = X * S2 ^ (2 * (M - 1) + 2) := by rw [← pow_add]
            _ = X * S2 ^ (2 * M) := by rw [show 2 * (M - 1) + 2 = 2 * M by omega]
        rw [hmul_pow, show m - 1 = (2 * (M - 1)) + 1 by omega, coeff_succ_X_mul,
          coeff_two_mul_pow_two_mul_zmod2]
      have hcm2_zmod2 : ((coeff (m - 2) (S ^ m) : ℤ) : ZMod 2) = coeff (M - 1) (S2 ^ M) := by
        change (Int.castRingHom (ZMod 2)) (coeff (m - 2) (S ^ m)) = coeff (M - 1) (S2 ^ M)
        rw [← coeff_map (Int.castRingHom (ZMod 2)), map_pow]
        change coeff (m - 2) (S2 ^ m) = coeff (M - 1) (S2 ^ M)
        rw [hm2M, show 2 * M - 2 = 2 * (M - 1) by omega, coeff_two_mul_pow_two_mul_zmod2]
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · have hdiff1 : (2 : ℤ) ∣ coeff (m - 1) (S_sq ^ (M - 1) * D) - coeff (m - 2) (S ^ m) := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
            ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hS_sq_D_zmod2, hcm2_zmod2, sub_self]
        have hmul1 : (2 ^ 2 : ℤ) ∣ (m : ℤ) * (coeff (m - 1) (S_sq ^ (M - 1) * D) - coeff (m - 2) (S ^ m)) := by
          have hd2m : (2 : ℤ) ∣ (m : ℤ) := ⟨M, by exact_mod_cast hm2M⟩
          rw [show (2 ^ 2 : ℤ) = 2 * 2 by norm_num]
          exact mul_dvd_mul hd2m hdiff1
        have hsum_2 : (2 ^ 2 : ℤ) ∣ 2 * ((m : ℤ) * coeff (m - 2) (S ^ m)) := by
          have hd2m : (2 : ℤ) ∣ (m : ℤ) := ⟨M, by exact_mod_cast hm2M⟩
          rw [show (2 ^ 2 : ℤ) = 2 * 2 by norm_num]
          exact mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hd2m _)
        have htarget : (m : ℤ) * coeff (m - 2) (S ^ m) + coeff (m - 1) (S ^ m) =
            (coeff (m - 1) (S ^ m) - (m : ℤ) * coeff (m - 1) (S_sq ^ (M - 1) * D)) +
              (m : ℤ) * (coeff (m - 1) (S_sq ^ (M - 1) * D) - coeff (m - 2) (S ^ m)) +
              2 * ((m : ℤ) * coeff (m - 2) (S ^ m)) := by ring
        rw [htarget]
        exact dvd_add (dvd_add hlift hmul1) hsum_2
      · have hM_even : Even M := by
          refine ⟨2 ^ (k - 2) * u, ?_⟩
          dsimp only [M]
          have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
            rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
          rw [hpow]
          ring
        have hM1_odd : Odd (M - 1) := by
          obtain ⟨t, ht⟩ := hM_even
          exact ⟨t - 1, by omega⟩
        have hM_eq0 : coeff (M - 1) (S2 ^ M) = 0 := by
          obtain ⟨t, ht⟩ := hM_even
          rw [← two_mul] at ht
          rw [ht]
          exact coeff_odd_pow_two_mul_zmod2 S2 t (by rwa [← ht])
        have hd1 : (2 : ℤ) ∣ coeff (m - 1) (S_sq ^ (M - 1) * D) := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
            ← ZMod.intCast_zmod_eq_zero_iff_dvd, hS_sq_D_zmod2, hM_eq0]
        have hd2 : (2 : ℤ) ∣ coeff (m - 2) (S ^ m) := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
            ← ZMod.intCast_zmod_eq_zero_iff_dvd, hcm2_zmod2, hM_eq0]
        have hdm : (2 ^ k : ℤ) ∣ (m : ℤ) := by exact_mod_cast hkm
        have hterm1 : (2 ^ (k + 1) : ℤ) ∣ (m : ℤ) * coeff (m - 2) (S ^ m) := by
          rw [pow_succ]
          exact mul_dvd_mul hdm hd2
        have hterm2 : (2 ^ (k + 1) : ℤ) ∣ (m : ℤ) * coeff (m - 1) (S_sq ^ (M - 1) * D) := by
          rw [pow_succ]
          exact mul_dvd_mul hdm hd1
        have hterm3 : (2 ^ (k + 1) : ℤ) ∣ coeff (m - 1) (S ^ m) := by
          have := dvd_add hlift hterm2
          simpa using this
        exact dvd_add hterm1 hterm3

end EvenPowerLift

section MainProof

private lemma coeff_pow_eq_of_coeff_eq_lt {R : Type*} [CommRing R] {M : ℕ}
    {f g : R⟦X⟧} (hfg : ∀ j : ℕ, j < M → coeff j f = coeff j g) :
    ∀ e j : ℕ, j < M → coeff j (f ^ e) = coeff j (g ^ e) := by
  intro e
  induction e with
  | zero =>
    intro j _
    simp
  | succ e ih =>
    intro j hj
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    rw [ih p.1 (by omega), hfg p.2 (by omega)]

private lemma cleared_denom_identity (a : ℕ → ℤ)
    (ha : ∀ m : ℕ, 0 < m →
      (∑ j ∈ Finset.range m, coeff j (scaledSeries a m ^ m)) = (4 : ℚ) ^ (m - 1)) :
    ∀ m : ℕ, 0 < m →
      (∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (PowerSeries.mk a ^ m)) =
        ((4 * m : ℕ) : ℤ) ^ (m - 1) := by
  intro m hm
  let A : ℤ⟦X⟧ := PowerSeries.mk a
  let Aq : ℚ⟦X⟧ := A.map (Int.castRingHom ℚ)
  have hsc : scaledSeries a m = PowerSeries.rescale ((m : ℚ)⁻¹) Aq := by
    ext j
    simp only [scaledSeries, Aq, A, PowerSeries.coeff_rescale, coeff_map, coeff_mk,
      eq_intCast, inv_pow, div_eq_mul_inv, mul_comm]
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq := ha m hm
  have hmul := congrArg (· * (m : ℚ) ^ (m - 1)) hq
  rw [Finset.sum_mul] at hmul
  have hsum_q : (∑ j ∈ Finset.range m, coeff j (scaledSeries a m ^ m) * (m : ℚ) ^ (m - 1)) =
      ∑ j ∈ Finset.range m, (((m : ℤ) ^ (m - 1 - j) * coeff j (A ^ m) : ℤ) : ℚ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m := Finset.mem_range.mp hj
    rw [hsc, ← map_pow, PowerSeries.coeff_rescale, ← map_pow, coeff_map]
    simp only [eq_intCast, inv_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    have hexp : m - 1 = j + (m - 1 - j) := by omega
    have hpow_mul_q : (m : ℚ) ^ (m - 1) = (m : ℚ) ^ j * (m : ℚ) ^ (m - 1 - j) := by
      conv_lhs => rw [hexp, pow_add]
    rw [hpow_mul_q]
    field_simp [hm_ne]
  rw [hsum_q, ← Int.cast_sum] at hmul
  have hrhs : (4 : ℚ) ^ (m - 1) * (m : ℚ) ^ (m - 1) = ((((4 * m : ℕ) : ℤ) ^ (m - 1) : ℤ) : ℚ) := by
    push_cast
    ring
  rw [hrhs] at hmul
  exact Int.cast_injective hmul

private lemma a_congr_s (a : ℕ → ℤ)
    (ha : ∀ m : ℕ, 0 < m →
      (∑ j ∈ Finset.range m, coeff j (scaledSeries a m ^ m)) = (4 : ℚ) ^ (m - 1)) :
    ∀ n : ℕ, (2 : ℤ) ∣ a n - s n := by
  have hZ := cleared_denom_identity a ha
  have ha0 : a 0 = 1 := by
    have h1 := hZ 1 (by omega)
    simpa [Finset.sum_range_one] using h1
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n'
    · rw [ha0, s_zero, sub_self]
      exact dvd_zero 2
    · let n := n' + 1
      let m := n + 1
      have hm2 : 2 ≤ m := by omega
      have hm_pos : 0 < m := by omega
      obtain ⟨k, u, hu_odd, hmk⟩ := exists_two_pow_mul_odd m hm_pos
      let Δ : ℤ⟦X⟧ := PowerSeries.mk fun j => if j < n then (a j - s j) / 2 else 0
      let E : ℤ⟦X⟧ := PowerSeries.monomial n (a n - s n)
      let B : ℤ⟦X⟧ := S + C 2 * Δ
      let A : ℤ⟦X⟧ := PowerSeries.mk a
      have hAB_lt : ∀ j : ℕ, j < m → coeff j A = coeff j (E + B) := by
        intro j hj
        simp only [A, E, B, Δ, map_add, coeff_mk, coeff_monomial, coeff_C_mul, coeff_S]
        by_cases hjn : j = n
        · subst hjn
          simp
        · have hj_lt : j < n := by omega
          have hd : (2 : ℤ) ∣ a j - s j := ih j hj_lt
          rw [if_neg hjn, zero_add, if_pos hj_lt, Int.mul_ediv_cancel' hd]
          ring
      have hpow_eq : ∀ j : ℕ, j < m → coeff j (A ^ m) = coeff j ((E + B) ^ m) :=
        fun j hj => coeff_pow_eq_of_coeff_eq_lt hAB_lt m j hj
      have hB0 : coeff 0 B = 1 := by
        have h0 := hAB_lt 0 (by omega)
        simp only [A, E, map_add, coeff_mk, coeff_monomial, if_neg (by omega : (0 : ℕ) ≠ n),
          zero_add] at h0
        rw [← h0, ha0]
      have hEB_expand : ∀ j : ℕ, j < m →
          coeff j ((E + B) ^ m) = coeff j (B ^ m) + if j = n then (m : ℤ) * (a n - s n) else 0 := by
        intro j hj
        rw [add_pow, map_sum, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1)]
        have hge2 : ∀ r ∈ Finset.Ico 2 (m + 1), coeff j (E ^ r * B ^ (m - r) * (m.choose r : ℤ⟦X⟧)) = 0 := by
          intro r hr
          have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
          have hE_pow : ∀ t : ℕ, E ^ t = PowerSeries.monomial (t * n) ((a n - s n) ^ t) := by
            intro t
            induction t with
            | zero => simp [E]
            | succ t iht =>
              dsimp only [E] at iht ⊢
              rw [pow_succ, iht, PowerSeries.monomial_mul_monomial, Nat.succ_mul, pow_succ]
          rw [hE_pow r, mul_assoc, coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hsum : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
          have hlt_rn : p.1 < r * n := by
            have : 2 * n ≤ r * n := Nat.mul_le_mul_right n hr2
            have hn1 : 1 ≤ n := by omega
            omega
          rw [coeff_monomial, if_neg hlt_rn.ne, zero_mul]
        have hsplit1 : (∑ r ∈ Finset.Ico 1 (m + 1),
            coeff j (E ^ r * B ^ (m - r) * (m.choose r : ℤ⟦X⟧))) =
            coeff j (E ^ 1 * B ^ (m - 1) * (m.choose 1 : ℤ⟦X⟧)) +
              ∑ r ∈ Finset.Ico 2 (m + 1), coeff j (E ^ r * B ^ (m - r) * (m.choose r : ℤ⟦X⟧)) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 1), show 1 + 1 = 2 by rfl]
        rw [show 0 + 1 = 1 by rfl, hsplit1, Finset.sum_eq_zero hge2, add_zero]
        have ht0 : coeff j (E ^ 0 * B ^ (m - 0) * (m.choose 0 : ℤ⟦X⟧)) = coeff j (B ^ m) := by
          simp
        have ht1 : coeff j (E ^ 1 * B ^ (m - 1) * (m.choose 1 : ℤ⟦X⟧)) =
            if j = n then (m : ℤ) * (a n - s n) else 0 := by
          have hm1 : (m.choose 1 : ℤ⟦X⟧) = C ((m : ℕ) : ℤ) := by
            rw [Nat.choose_one_right]
            exact (map_natCast C m).symm
          rw [pow_one, hm1, mul_assoc, mul_comm (B ^ (m - 1)) (C (m : ℤ)), ← mul_assoc,
            mul_comm E (C (m : ℤ)), mul_assoc, coeff_C_mul]
          rw [coeff_mul]
          by_cases hjn : j = n
          · rw [if_pos hjn, hjn]
            rw [Finset.sum_eq_single (n, 0)]
            · have hB0_pow : coeff 0 (B ^ (m - 1)) = 1 := by
                clear ht0 hge2 hsplit1
                induction (m - 1) with
                | zero => simp
                | succ e ihe =>
                  rw [pow_succ, coeff_mul]
                  rw [Finset.sum_eq_single (0, 0)]
                  · rw [ihe, hB0, mul_one]
                  · rintro ⟨a1, a2⟩ ha12 hne
                    have : a1 + a2 = 0 := Finset.mem_antidiagonal.mp ha12
                    exfalso; apply hne; ext <;> omega
                  · intro h00; exact absurd (Finset.mem_antidiagonal.mpr (rfl : (0 : ℕ) + 0 = 0)) h00
              simp [E, hB0_pow]
            · rintro ⟨p1, p2⟩ hp hne
              have hsum : p1 + p2 = n := Finset.mem_antidiagonal.mp hp
              have hne1 : p1 ≠ n := by
                intro h
                apply hne
                ext <;> omega
              simp [E, coeff_monomial, hne1]
            · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hmem
          · rw [if_neg hjn]
            have hzero : (∑ p ∈ Finset.antidiagonal j, coeff p.1 E * coeff p.2 (B ^ (m - 1))) = 0 := by
              refine Finset.sum_eq_zero fun p hp => ?_
              have hsum : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
              have hne1 : p.1 ≠ n := by omega
              simp [E, coeff_monomial, hne1]
            rw [hzero, mul_zero]
        rw [ht0, ht1]
      have hB_congr : ∀ j : ℕ, (2 ^ (k + 1) : ℤ) ∣ coeff j (B ^ m) - coeff j (S ^ m) := by
        intro j
        have hexpB : B ^ m = (C 2 * Δ + S) ^ m := by
          dsimp only [B]
          rw [add_comm]
        rw [hexpB, add_pow, map_sum, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1)]
        have h0_eq : coeff j ((C 2 * Δ) ^ 0 * S ^ (m - 0) * (m.choose 0 : ℤ⟦X⟧)) = coeff j (S ^ m) := by
          simp
        rw [h0_eq, add_sub_cancel_left, show 0 + 1 = 1 by rfl]
        refine Finset.dvd_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
        have hrm : r ≤ m := by have := (Finset.mem_Ico.mp hr).2; omega
        have hnat : (m.choose r : ℤ⟦X⟧) = C ((m.choose r : ℕ) : ℤ) :=
          (map_natCast C (m.choose r)).symm
        rw [hnat, mul_pow, ← map_pow C 2 r]
        have hcomm : C (2 ^ r : ℤ) * Δ ^ r * S ^ (m - r) * C (m.choose r : ℤ) =
            C ((m.choose r : ℤ) * 2 ^ r) * (Δ ^ r * S ^ (m - r)) := by
          rw [map_mul]
          ring
        rw [hcomm, coeff_C_mul]
        exact dvd_mul_of_dvd_left (two_pow_dvd_choose_mul_two_pow hm_pos ⟨u, hmk⟩ hr1 hrm) _
      have hZ_m := hZ m hm_pos
      have hLHS_dvd : (2 ^ (k + 1) : ℤ) ∣ ((4 * m : ℕ) : ℤ) ^ (m - 1) := by
        have h4m : (2 ^ (k + 2) : ℤ) ∣ ((4 * m : ℕ) : ℤ) := by
          rw [hmk]
          push_cast
          have hpow : (2 ^ (k + 2) : ℤ) = 4 * 2 ^ k := by
            rw [pow_add]
            ring
          rw [hpow]
          exact ⟨(u : ℤ), by ring⟩
        have hd1 : (2 ^ (k + 1) : ℤ) ∣ (2 ^ (k + 2) : ℤ) := by
          exact_mod_cast Nat.pow_dvd_pow 2 (by omega)
        have hd2 : (2 ^ (k + 2) : ℤ) ∣ ((4 * m : ℕ) : ℤ) ^ (m - 1) := by
          have hm1 : 1 ≤ m - 1 := by omega
          exact dvd_trans h4m (dvd_pow_self _ (by omega))
        exact dvd_trans hd1 hd2
      have hsum_A : (∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (A ^ m)) =
          (∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (B ^ m)) +
            (m : ℤ) * (a n - s n) := by
        have hcongr : (∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (A ^ m)) =
            ∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) *
              (coeff j (B ^ m) + if j = n then (m : ℤ) * (a n - s n) else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hpow_eq j (Finset.mem_range.mp hj), hEB_expand j (Finset.mem_range.mp hj)]
        rw [hcongr]
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single n]
        · simp [show m - 1 - n = 0 by omega]
        · intro j _ hjn
          simp [hjn]
        · intro hn_mem
          exact absurd (Finset.mem_range.mpr (by omega)) hn_mem
      have hsum_diff : (2 ^ (k + 1) : ℤ) ∣
          (∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (B ^ m)) -
            ∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (S ^ m) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j _ => ?_
        rw [← mul_sub]
        exact dvd_mul_of_dvd_right (hB_congr j) _
      have hS_dvd : (2 ^ (k + 1) : ℤ) ∣
          ∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (S ^ m) :=
        key_congruence_S hm2 hu_odd hmk
      have hB_dvd : (2 ^ (k + 1) : ℤ) ∣
          ∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (B ^ m) := by
        have := dvd_add hsum_diff hS_dvd
        simpa using this
      have hm_ans : (2 ^ (k + 1) : ℤ) ∣ (m : ℤ) * (a n - s n) := by
        have h1 : ((4 * m : ℕ) : ℤ) ^ (m - 1) -
            (∑ j ∈ Finset.range m, (m : ℤ) ^ (m - 1 - j) * coeff j (B ^ m)) =
            (m : ℤ) * (a n - s n) := by
          rw [← hZ_m, hsum_A]
          ring
        rw [← h1]
        exact dvd_sub hLHS_dvd hB_dvd
      rw [hmk] at hm_ans
      push_cast at hm_ans
      rw [pow_succ, mul_assoc] at hm_ans
      have hu_ans : (2 : ℤ) ∣ (u : ℤ) * (a n - s n) :=
        (Int.mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num : (2 : ℤ) ≠ 0))).mp hm_ans
      have hcop : IsCoprime (2 : ℤ) (u : ℤ) :=
        (Nat.coprime_two_left.mpr hu_odd).isCoprime
      exact hcop.dvd_of_dvd_mul_left hu_ans

private theorem main_proved :
    ∀ (a : ℕ → ℤ),
      (∀ m : ℕ, 0 < m →
        (∑ j ∈ Finset.range m, coeff j (scaledSeries a m ^ m)) = (4 : ℚ) ^ (m - 1)) →
      ∀ n : ℕ, 3 < n → (Odd (a n) ↔ ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k + 1)) := by
  intro a ha n hn
  have hdvd : (2 : ℤ) ∣ a n - s n := a_congr_s a ha n
  have hodd_eq : Odd (a n) ↔ Odd (s n) := by
    obtain ⟨t, ht⟩ := hdvd
    have ha_eq : a n = s n + 2 * t := by omega
    rw [ha_eq]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w - t, by omega⟩
    · rintro ⟨w, hw⟩
      exact ⟨w + t, by omega⟩
  exact hodd_eq.trans (s_odd_iff_gt_three hn)

end MainProof

end OMA.P_oeis_a397594

theorem OMA.solution : type_of% @OMA.S_oeis_a397594.main :=
  OMA.P_oeis_a397594.main_proved
