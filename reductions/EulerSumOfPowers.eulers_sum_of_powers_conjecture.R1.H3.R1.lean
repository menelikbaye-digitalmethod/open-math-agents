import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1

-- Reduction EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H3.R1
-- of step EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H3
-- Credit: @galkatz373

/-!
# Primitive normalization, mod-8 odd-summand invariant, and even/odd exponent split for EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H3

Assuming a hypothetical counterexample `∑ i : Fin n, (a i) ^ k = b ^ k` with `3 ≤ n < k` (`6 ≤ k`)
and `∀ i, 0 < a i`:
1. **Primitive normalization:** dividing by `g := Finset.univ.gcd a` (using `g ^ k ∣ b ^ k → g ∣ b`)
   produces positive `a' : Fin n → ℕ` and `b' : ℕ` with `Finset.univ.gcd a' = 1`, `∀ i, a' i < b'`,
   `2 ≤ b'`, and `∑ i, (a' i) ^ k = b' ^ k`.
2. **Exact mod-8 odd-summand invariant for even `k ≥ 6`:** every even `x` satisfies `8 ∣ x ^ k`
   and every odd `x` satisfies `x ^ k % 8 = 1`; primitivity forces at least one `a' i` to be odd,
   and comparing modulo `8` gives
   `(Finset.univ.filter (fun i => Odd (a' i))).card % 8 = b' % 2`.
   In particular, for every `3 ≤ n ≤ 7`, this forces `Odd b'` and a **unique** odd summand
   (`(Finset.univ.filter (fun i => Odd (a' i))).card = 1`)!
3. **Three-way structural split:**
   - `H1` (**Even exponent `k ≥ 6`, small `3 ≤ n ≤ 7`**): primitive with `Odd b'` and exactly one
     odd summand (`(Finset.univ.filter (fun i => Odd (a' i))).card = 1`).
   - `H2` (**Even exponent `k ≥ 6`, `8 ≤ n < k`**): primitive with
     `1 ≤ (Finset.univ.filter (fun i => Odd (a' i))).card` and mod-8 congruence `card % 8 = b' % 2`.
   - `H3` (**Odd exponent `k ≥ 7`, `3 ≤ n < k`**): primitive with `∀ i, a' i < b'`.
-/

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R1

open Finset

private theorem pow_mod_eight_of_even_exp {x k : ℕ} (hk : 6 ≤ k) (hke : Even k) :
    x ^ k % 8 = if Odd x then 1 else 0 := by
  obtain ⟨m, rfl⟩ := hke
  split_ifs with hox
  · have hxsq : (x * x) % 8 = 1 := by
      have hxm := Nat.odd_iff.mp hox
      have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
      rcases this with h1 | h3 | h5 | h7
      · rw [Nat.mul_mod, h1]
      · rw [Nat.mul_mod, h3]
      · rw [Nat.mul_mod, h5]
      · rw [Nat.mul_mod, h7]
    have hpow : x ^ (m + m) = (x * x) ^ m := by rw [pow_add, mul_pow]
    rw [hpow]
    have h1 : ∀ r : ℕ, (x * x) ^ r % 8 = 1 := fun r => by
      induction r with
      | zero => simp
      | succ s ih => rw [pow_succ, Nat.mul_mod, ih, hxsq]
    exact h1 m
  · have hxe : 2 ∣ x := (Nat.not_odd_iff_even.mp hox).two_dvd
    have h8 : 8 ∣ x ^ (m + m) := by
      have h1 : 2 ^ 3 ∣ x ^ 3 := pow_dvd_pow_of_dvd hxe 3
      exact h1.trans (pow_dvd_pow x (by omega))
    exact Nat.mod_eq_zero_of_dvd h8

private theorem sum_pow_mod_eight_eq_card_odd {n k : ℕ} (a : Fin n → ℕ)
    (hk : 6 ≤ k) (hke : Even k) :
    (∑ i : Fin n, (a i) ^ k) % 8 =
      ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a i))).card % 8 := by
  have hmod : ∀ s : Finset (Fin n),
      (∑ i ∈ s, (a i) ^ k) % 8 = (s.filter (fun i => Odd (a i))).card % 8 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j t hjt ih =>
      rw [Finset.sum_insert hjt, Finset.filter_insert]
      have hj := pow_mod_eight_of_even_exp (x := a j) hk hke
      split_ifs with hoj
      · rw [if_pos hoj] at hj
        rw [Finset.card_insert_of_notMem (by simp [hjt]), Nat.add_mod, hj, ih]
        omega
      · rw [if_neg hoj] at hj
        rw [Nat.add_mod, hj, ih]
        omega
  exact hmod Finset.univ

private theorem exists_odd_of_gcd_eq_one {n : ℕ} (a : Fin n → ℕ)
    (hgcd : (Finset.univ : Finset (Fin n)).gcd a = 1) :
    ∃ i : Fin n, Odd (a i) := by
  by_contra hno
  push Not at hno
  have h2dvd : ∀ i ∈ (Finset.univ : Finset (Fin n)), 2 ∣ a i := fun i _ =>
    (Nat.not_odd_iff_even.mp (hno i)).two_dvd
  have h2g : 2 ∣ (Finset.univ : Finset (Fin n)).gcd a := (Finset.dvd_gcd_iff).mpr h2dvd
  rw [hgcd] at h2g
  exact absurd (Nat.le_of_dvd (by decide) h2g) (by decide)

/-- Even exponent `k ≥ 6`, small `3 ≤ n ≤ 7` (`n < k`): primitive solutions force `Odd b` and
a unique odd summand. -/
def H1 : Prop :=
  ∀ n k b : ℕ, 3 ≤ n → n ≤ 7 → n < k → 6 ≤ k → Even k →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) →
    (Finset.univ : Finset (Fin n)).gcd a = 1 →
    Odd b →
    ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a i))).card = 1 →
    ∑ i, (a i) ^ k ≠ b ^ k

/-- Even exponent `k ≥ 6`, `8 ≤ n < k`: primitive solutions satisfy the mod-8 odd-summand
congruence `card % 8 = b % 2` with at least one odd summand. -/
def H2 : Prop :=
  ∀ n k b : ℕ, 8 ≤ n → n < k → 6 ≤ k → Even k →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) →
    (Finset.univ : Finset (Fin n)).gcd a = 1 →
    1 ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a i))).card →
    ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a i))).card % 8 = b % 2 →
    ∑ i, (a i) ^ k ≠ b ^ k

/-- Odd exponent `k ≥ 7`, `3 ≤ n < k`: primitive solutions with `∀ i, a i < b`. -/
def H3 : Prop :=
  ∀ n k b : ℕ, 3 ≤ n → n < k → 7 ≤ k → Odd k →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) →
    (Finset.univ : Finset (Fin n)).gcd a = 1 →
    ∑ i, (a i) ^ k ≠ b ^ k

theorem main : H1 → H2 → H3 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1.H3 := by
  intro hEvenSmall hEvenLarge hOdd n k b hn hk a ha hsum
  by_contra hlt
  have hnk : n < k := by omega
  have hn3 : 3 ≤ n := by omega
  have hk6 : 6 ≤ k := by omega
  set g := (Finset.univ : Finset (Fin n)).gcd a
  have hga : ∀ i : Fin n, g ∣ a i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hg_pos : 0 < g := by
    have hi0 : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    have hne : g ≠ 0 := fun h0 => by
      have := hga ⟨0, by omega⟩
      rw [h0, zero_dvd_iff] at this
      have := ha ⟨0, by omega⟩
      omega
    omega
  have hgb : g ∣ b := by
    apply (Nat.pow_dvd_pow_iff (by omega : k ≠ 0)).mp
    rw [← hsum]
    exact Finset.dvd_sum (fun i _ => pow_dvd_pow_of_dvd (hga i) k)
  let a' : Fin n → ℕ := fun i => a i / g
  set b' := b / g
  have ha' : ∀ i : Fin n, 0 < a' i := fun i =>
    Nat.div_pos (Nat.le_of_dvd (ha i) (hga i)) hg_pos
  have hsum' : ∑ i : Fin n, (a' i) ^ k = b' ^ k := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos k)
    rw [Finset.mul_sum, ← mul_pow, Nat.mul_div_cancel' hgb, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_pow, Nat.mul_div_cancel' (hga i)]
  have hgcd' : (Finset.univ : Finset (Fin n)).gcd a' = 1 := by
    set d := (Finset.univ : Finset (Fin n)).gcd a'
    have hdg : ∀ i ∈ (Finset.univ : Finset (Fin n)), g * d ∣ a i := by
      intro i hi
      have h1 : d ∣ a i / g := Finset.gcd_dvd hi
      have h2 := Nat.mul_dvd_mul_left g h1
      rwa [Nat.mul_div_cancel' (hga i)] at h2
    have hmul_dvd : g * d ∣ g := (Finset.dvd_gcd_iff).mpr hdg
    have hd_dvd_one : d ∣ 1 := by
      have : g * d ∣ g * 1 := by simpa using hmul_dvd
      exact (mul_dvd_mul_iff_left hg_pos.ne').mp this
    exact Nat.dvd_one.mp hd_dvd_one
  have hlt_b' : ∀ i : Fin n, a' i < b' := by
    intro i
    have hpow_lt : (a' i) ^ k < b' ^ k := by
      rw [← hsum']
      have hj : ∃ j : Fin n, j ≠ i := by
        by_cases hi0 : i.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
      obtain ⟨j, hji⟩ := hj
      have h2le : (a' i) ^ k + (a' j) ^ k ≤ ∑ x : Fin n, (a' x) ^ k := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset (f := fun x => (a' x) ^ k) hsub
        rw [Finset.sum_pair hji.symm] at hs
        exact hs
      have hposj : 0 < (a' j) ^ k := pow_pos (ha' j) k
      omega
    exact (Nat.pow_lt_pow_iff_left (by omega : k ≠ 0)).mp hpow_lt
  rcases Nat.even_or_odd k with hke | hko
  · have hmod8 : ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a' i))).card % 8 = b' % 2 := by
      have hL := sum_pow_mod_eight_eq_card_odd a' hk6 hke
      have hR := pow_mod_eight_of_even_exp (x := b') hk6 hke
      rw [hsum'] at hL
      rw [hL] at hR
      split_ifs at hR with hob
      · have := Nat.odd_iff.mp hob; omega
      · have := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hob); omega
    obtain ⟨i0, hi0⟩ := exists_odd_of_gcd_eq_one a' hgcd'
    have hcard_pos : 1 ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a' i))).card :=
      Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
    by_cases hn7 : n ≤ 7
    · have hcard_le : ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a' i))).card ≤ 7 := by
        calc ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a' i))).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := Fintype.card_fin n
          _ ≤ 7 := hn7
      have hcard1 : ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a' i))).card = 1 := by omega
      have hb_odd : Odd b' := Nat.odd_iff.mpr (by omega)
      exact hEvenSmall n k b' hn3 hn7 hnk hk6 hke a' ha' hlt_b' hgcd' hb_odd hcard1 hsum'
    · exact hEvenLarge n k b' (by omega) hnk hk6 hke a' ha' hlt_b' hgcd' hcard_pos hmod8 hsum'
  · have hk7 : 7 ≤ k := by obtain ⟨m, rfl⟩ := hko; omega
    exact hOdd n k b' hn3 hnk hk7 hko a' ha' hlt_b' hgcd' hsum'

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R1
