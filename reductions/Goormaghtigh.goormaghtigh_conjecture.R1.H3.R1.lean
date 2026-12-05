import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1

-- Reduction Goormaghtigh.goormaghtigh_conjecture.R1.H3.R1
-- of step Goormaghtigh.goormaghtigh_conjecture.R1.H3
-- Credit: @galkatz373

/-!
# Symmetry normalization, monotonicity, parity forcing, and 3-way structural split for Goormaghtigh.goormaghtigh_conjecture.R1.H3

For equal repunits `repunit x m = repunit y n` with `2 ≤ x`, `2 ≤ y`, `x ≠ y`, `4 ≤ m`, `4 ≤ n`:
1. **Symmetry & strict monotonicity normalization:** swapping `(x, m)` and `(y, n)` if needed gives
   `2 ≤ x < y`; strict monotonicity of `repunit` in both base and digits then forces `4 ≤ n < m`
   (in particular `5 ≤ m`).
2. **Exact algebraic, coprimality, order-of-magnitude, and parity invariants:**
   - Geometric-series identity `(y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1)`,
   - Coprimality `(repunit x m).Coprime (x * y)`,
   - Growth bounds `x ^ (m - 1) < y ^ n` and `y ^ (n - 1) < x ^ m`,
   - Exact parity equivalence `(Odd x ∧ Even m) ↔ (Odd y ∧ Even n)` (matching the parity of
     `repunit x m = repunit y n`).
3. **Three-way structural split:**
   - `H1` (**Even repunit branch**): `Odd x`, `Odd y`, `Even m`, `Even n`, `4 ≤ n < m`, `6 ≤ m`,
     `(x + 1) ∣ repunit x m`, `(y + 1) ∣ repunit y n`.
   - `H2` (**Odd repunit, base `x = 2`**): Mersenne-repunit equation
     `(y - 1) * (2 ^ m - 1) = y ^ n - 1` (`3 ≤ y`, `4 ≤ n < m`, `Odd y → Odd n`).
   - `H3` (**Odd repunit, `3 ≤ x < y`**): general odd-repunit equation
     `(y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1)` (`4 ≤ n < m`, `Odd x → Odd m`,
     `Odd y → Odd n`, `(repunit x m).Coprime (x * y)`).
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1

open Goormaghtigh Finset

private theorem repunit_strictMono_base {x y k : ℕ} (hk : 2 ≤ k) (hxy : x < y) :
    repunit x k < repunit y k := by
  unfold repunit
  apply Finset.sum_lt_sum
  · intro i _
    exact Nat.pow_le_pow_left hxy.le i
  · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hxy⟩

private theorem repunit_mono_digits {y m n : ℕ} (hmn : m ≤ n) :
    repunit y m ≤ repunit y n := by
  unfold repunit
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

private theorem repunit_geom {y n : ℕ} (hy : 2 ≤ y) :
    (y - 1) * repunit y n + 1 = y ^ n := by
  induction n with
  | zero => simp [repunit]
  | succ k ih =>
    unfold repunit at ih ⊢
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (y - 1) * y ^ k + y ^ k = y ^ (k + 1) := by
      have : (y - 1) * y ^ k + 1 * y ^ k = ((y - 1) + 1) * y ^ k := (add_mul _ _ _).symm
      rw [one_mul, Nat.sub_add_cancel (by omega)] at this
      rw [pow_succ']
      exact this
    omega

private theorem repunit_sub_one_eq_mul {y n : ℕ} (hn : 1 ≤ n) :
    repunit y n = 1 + y * repunit y (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    unfold repunit
    rw [Nat.add_sub_cancel, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, pow_succ']
    omega

private theorem repunit_coprime_base {y n : ℕ} (hn : 1 ≤ n) :
    (repunit y n).Coprime y := by
  rw [repunit_sub_one_eq_mul hn]
  refine Nat.coprime_of_dvd' fun p hp hpr hpy => ?_
  have h1 : p ∣ 1 := by
    have := Nat.dvd_sub hpr (dvd_mul_of_dvd_left hpy (repunit y (n - 1)))
    rwa [Nat.add_sub_cancel] at this
  have hle := Nat.le_of_dvd (by decide) h1
  have hge := hp.two_le
  omega

private theorem repunit_gt_pow_pred {y n : ℕ} (hn : 2 ≤ n) :
    y ^ (n - 1) < repunit y n := by
  unfold repunit
  have h1 : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp)]
  have hpos : 0 < ∑ i ∈ Finset.range (n - 1), y ^ i := by
    apply Finset.sum_pos' (fun i _ => Nat.zero_le _)
    exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  omega

private theorem repunit_lt_pow {y n : ℕ} (hy : 2 ≤ y) :
    repunit y n < y ^ n := by
  have hg := repunit_geom (n := n) hy
  have h1 : 1 ≤ y - 1 := by omega
  have h2 : repunit y n ≤ (y - 1) * repunit y n := Nat.le_mul_of_pos_left _ h1
  omega

private theorem repunit_mod_two_of_even_base {y n : ℕ} (hy : Even y) (hn : 1 ≤ n) :
    repunit y n % 2 = 1 := by
  rw [repunit_sub_one_eq_mul hn]
  obtain ⟨k, rfl⟩ := hy
  have h : 1 + (k + k) * repunit (k + k) (n - 1) = 1 + 2 * (k * repunit (k + k) (n - 1)) := by ring
  rw [h]
  omega

private theorem repunit_mod_two_of_odd_base {y n : ℕ} (hy : Odd y) :
    repunit y n % 2 = n % 2 := by
  induction n with
  | zero => simp [repunit]
  | succ k ih =>
    unfold repunit at ih ⊢
    rw [Finset.sum_range_succ]
    have hpow : (y ^ k) % 2 = 1 := by
      have : Odd (y ^ k) := hy.pow
      exact Nat.odd_iff.mp this
    omega

private theorem add_one_dvd_repunit_even {y k : ℕ} :
    (y + 1) ∣ repunit y (2 * k) := by
  induction k with
  | zero => simp [repunit]
  | succ m ih =>
    unfold repunit at ih ⊢
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : y ^ (2 * m) + y ^ (2 * m + 1) = (y + 1) * y ^ (2 * m) := by
      rw [pow_succ]; ring
    rw [add_assoc, hpair]
    exact dvd_add ih (dvd_mul_right (y + 1) (y ^ (2 * m)))

/-- Even-repunit branch (`Odd x`, `Odd y`, `Even m`, `Even n`, `4 ≤ n < m`, `6 ≤ m`,
`(x + 1) ∣ repunit x m`, `(y + 1) ∣ repunit y n`). -/
def H1 : Prop :=
  ∀ x y m n : ℕ, 3 ≤ x → x < y → Odd x → Odd y →
    4 ≤ n → n < m → 6 ≤ m → Even m → Even n →
    (x + 1) ∣ repunit x m → (y + 1) ∣ repunit y n →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    repunit x m = repunit y n →
    False

/-- Odd-repunit Mersenne branch (`x = 2`, `3 ≤ y`, `4 ≤ n < m`, `2 ^ m - 1 = repunit y n`). -/
def H2 : Prop :=
  ∀ y m n : ℕ, 3 ≤ y → 4 ≤ n → n < m →
    (Odd y → Odd n) →
    (y - 1) * (2 ^ m - 1) = y ^ n - 1 →
    2 ^ m - 1 = repunit y n →
    False

/-- General odd-repunit branch (`3 ≤ x < y`, `4 ≤ n < m`, `Odd x → Odd m`, `Odd y → Odd n`). -/
def H3 : Prop :=
  ∀ x y m n : ℕ, 3 ≤ x → x < y → 4 ≤ n → n < m →
    (Odd x → Odd m) → (Odd y → Odd n) →
    (repunit x m).Coprime (x * y) →
    x ^ (m - 1) < y ^ n → y ^ (n - 1) < x ^ m →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    repunit x m = repunit y n →
    False

lemma main_ordered (hEven : H1) (hBase2 : H2) (hOddGen : H3)
    {x y m n : ℕ} (hx : 2 ≤ x) (hxy : x < y) (hm : 4 ≤ m) (hn : 4 ≤ n)
    (heq : repunit x m = repunit y n) : False := by
  have hy : 3 ≤ y := by omega
  have hnm : n < m := by
    by_contra hge
    have hmn : m ≤ n := by omega
    have h1 : repunit x m < repunit y m := repunit_strictMono_base (by omega) hxy
    have h2 : repunit y m ≤ repunit y n := repunit_mono_digits hmn
    omega
  have hgx := repunit_geom (n := m) hx
  have hgy := repunit_geom (n := n) (by omega : 2 ≤ y)
  have hgeom : (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) := by
    have hxm : 1 ≤ x ^ m := one_le_pow₀ (by omega)
    have hyn : 1 ≤ y ^ n := one_le_pow₀ (by omega)
    have h1 : (y - 1) * ((x - 1) * repunit x m) = (x - 1) * ((y - 1) * repunit y n) := by
      rw [heq]; ring
    have h2 : (x - 1) * repunit x m = x ^ m - 1 := by omega
    have h3 : (y - 1) * repunit y n = y ^ n - 1 := by omega
    rwa [h2, h3] at h1
  have hcop : (repunit x m).Coprime (x * y) :=
    (repunit_coprime_base (by omega : 1 ≤ m)).mul_right
      (heq ▸ repunit_coprime_base (by omega : 1 ≤ n))
  have hxm_lt : x ^ (m - 1) < y ^ n :=
    lt_trans (repunit_gt_pow_pred (by omega)) (heq ▸ repunit_lt_pow (by omega))
  have hyn_lt : y ^ (n - 1) < x ^ m :=
    lt_trans (repunit_gt_pow_pred (by omega)) (heq.symm ▸ repunit_lt_pow hx)
  by_cases hpar : repunit x m % 2 = 0
  · have hx_odd : Odd x := by
      rcases Nat.even_or_odd x with hex | hox
      · exfalso; have := repunit_mod_two_of_even_base hex (by omega : 1 ≤ m); omega
      · exact hox
    have hy_odd : Odd y := by
      rcases Nat.even_or_odd y with hey | hoy
      · exfalso; have := repunit_mod_two_of_even_base hey (by omega : 1 ≤ n); omega
      · exact hoy
    have hm_even : Even m := by
      have := repunit_mod_two_of_odd_base (n := m) hx_odd
      exact Nat.even_iff.mpr (by omega)
    have hn_even : Even n := by
      have := repunit_mod_two_of_odd_base (n := n) hy_odd
      exact Nat.even_iff.mpr (by omega)
    have hx3 : 3 ≤ x := by obtain ⟨k, rfl⟩ := hx_odd; omega
    have hm6 : 6 ≤ m := by obtain ⟨k, rfl⟩ := hm_even; obtain ⟨j, rfl⟩ := hn_even; omega
    have hdx : (x + 1) ∣ repunit x m := by
      obtain ⟨k, rfl⟩ := hm_even; rw [← two_mul]; exact add_one_dvd_repunit_even
    have hdy : (y + 1) ∣ repunit y n := by
      obtain ⟨k, rfl⟩ := hn_even; rw [← two_mul]; exact add_one_dvd_repunit_even
    exact hEven x y m n hx3 hxy hx_odd hy_odd hn hnm hm6 hm_even hn_even hdx hdy hgeom heq
  · have hpar1 : repunit x m % 2 = 1 := by omega
    have hox_imp : Odd x → Odd m := fun hox => by
      have := repunit_mod_two_of_odd_base (n := m) hox
      exact Nat.odd_iff.mpr (by omega)
    have hoy_imp : Odd y → Odd n := fun hoy => by
      have := repunit_mod_two_of_odd_base (n := n) hoy
      exact Nat.odd_iff.mpr (by omega)
    by_cases hx2 : x = 2
    · subst hx2
      have h2m : repunit 2 m = 2 ^ m - 1 := by omega
      have hgeom2 : (y - 1) * (2 ^ m - 1) = y ^ n - 1 := by simpa using hgeom
      exact hBase2 y m n hy hn hnm hoy_imp hgeom2 (h2m ▸ heq)
    · exact hOddGen x y m n (by omega) hxy hn hnm hox_imp hoy_imp hcop hxm_lt hyn_lt hgeom heq

theorem main : H1 → H2 → H3 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1.H3 := by
  intro hEven hBase2 hOddGen x y m n hx hy hxy hm hn heq
  exfalso
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact main_ordered hEven hBase2 hOddGen hx hlt hm hn heq
  · exact main_ordered hEven hBase2 hOddGen hy hgt hn hm heq.symm

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1
