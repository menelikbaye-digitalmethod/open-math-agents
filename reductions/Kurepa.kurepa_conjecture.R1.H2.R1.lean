import OMAReductions.R_Kurepa_kurepa_conjecture_R1

-- Reduction Kurepa.kurepa_conjecture.R1.H2.R1
-- of step Kurepa.kurepa_conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Wilson reflection, endpoint cancellation, and Kurepa–derangement identity in `ZMod p` for Kurepa.kurepa_conjecture.R1.H2

For every odd prime `p > 50000`:
1. **Wilson reflection identity (`factorial_reflect_mul`):** using `ZMod.wilsons_lemma`, induction on
   `k < p` proves `((p - 1 - k).factorial : ZMod p) * (k.factorial : ZMod p) = (-1 : ZMod p) ^ (k + 1)`.
2. **Reciprocal-factorial / derangement identity (`left_factorial_eq_neg_alt_sum`):** reindexing
   `∑ k ∈ Finset.range p, (k.factorial : ZMod p)` by `k ↦ p - 1 - k` yields
   `(left_factorial p : ZMod p) = - ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹`.
3. **Endpoint cancellation (`k = 0` and `k = p - 1`):** since `p` is odd, `(-1) ^ (p - 1) = 1` and
   `((p - 1)! : ZMod p)⁻¹ = (-1)⁻¹ = -1`, so the `k = 0` and `k = p - 1` terms cancel identically:
   `(left_factorial p : ZMod p) = - ∑ k ∈ Finset.Icc 1 (p - 2), (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹`.
4. **Mod-4 split:**
   - `H1`: nonvanishing of the interior alternating reciprocal-factorial sum for primes `p > 50000`
     with `p % 4 = 1`.
   - `H2`: nonvanishing of the interior alternating reciprocal-factorial sum for primes `p > 50000`
     with `p % 4 = 3`.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1

open Kurepa Finset

private theorem factorial_reflect_mul {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    ((p - 1 - k).factorial : ZMod p) * (k.factorial : ZMod p) = (-1 : ZMod p) ^ (k + 1) := by
  induction k with
  | zero =>
    simp [ZMod.wilsons_lemma]
  | succ m ih =>
    have hm : m < p := by omega
    have hih := ih hm
    have hstep : p - 1 - m = (p - 1 - (m + 1)) + 1 := by omega
    have hfac1 : ((p - 1 - m).factorial : ZMod p) =
        ((p - 1 - m : ℕ) : ZMod p) * ((p - 1 - (m + 1)).factorial : ZMod p) := by
      conv_lhs => rw [hstep, Nat.factorial_succ]
      rw [← hstep, Nat.cast_mul]
    have hneg : ((p - 1 - m : ℕ) : ZMod p) = -((m + 1 : ℕ) : ZMod p) := by
      have hsum : ((p - 1 - m : ℕ) : ZMod p) + ((m + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show p - 1 - m + (m + 1) = p by omega, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hsum
    have hmul : -(((p - 1 - (m + 1)).factorial : ZMod p) * ((m + 1).factorial : ZMod p)) =
        (-1 : ZMod p) ^ (m + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac1, hneg] at hih
      linear_combination hih
    calc ((p - 1 - (m + 1)).factorial : ZMod p) * ((m + 1).factorial : ZMod p)
        = -(-(((p - 1 - (m + 1)).factorial : ZMod p) * ((m + 1).factorial : ZMod p))) := by ring
      _ = -((-1 : ZMod p) ^ (m + 1)) := by rw [hmul]
      _ = (-1 : ZMod p) ^ (m + 1 + 1) := by rw [pow_succ]; ring

private theorem factorial_ne_zero_zmod {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k < p) :
    (k.factorial : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ k.factorial := (ZMod.natCast_eq_zero_iff _ p).mp h0
  have hle : p ≤ k := hp.dvd_factorial.mp hdvd
  omega

private theorem left_factorial_eq_neg_interior_sum {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (left_factorial p : ZMod p) =
      -(∑ k ∈ Finset.Icc 1 (p - 2), (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd; omega
  have href : (left_factorial p : ZMod p) =
      ∑ k ∈ Finset.range p, ((p - 1 - k).factorial : ZMod p) := by
    unfold left_factorial
    rw [Nat.cast_sum]
    exact (Finset.sum_range_reflect (fun k => (k.factorial : ZMod p)) p).symm
  have hterm : ∀ k ∈ Finset.range p,
      ((p - 1 - k).factorial : ZMod p) =
        -((-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) := by
    intro k hk
    have hlt : k < p := Finset.mem_range.mp hk
    have hne : (k.factorial : ZMod p) ≠ 0 := factorial_ne_zero_zmod hp hlt
    have hm := factorial_reflect_mul hlt
    have h1 : ((p - 1 - k).factorial : ZMod p) =
        (-1 : ZMod p) ^ (k + 1) * (k.factorial : ZMod p)⁻¹ := by
      calc ((p - 1 - k).factorial : ZMod p)
          = ((p - 1 - k).factorial : ZMod p) * (k.factorial : ZMod p) * (k.factorial : ZMod p)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
        _ = (-1 : ZMod p) ^ (k + 1) * (k.factorial : ZMod p)⁻¹ := by rw [hm]
    rw [h1, pow_succ]
    ring
  rw [href, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  congr 1
  have hsplit1 : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert]; omega
  have hsplit2 : Finset.range (p - 1) = insert 0 (Finset.Icc 1 (p - 2)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp)]
  have hlast_sign : (-1 : ZMod p) ^ (p - 1) = 1 := by
    have hev : Even (p - 1) := Nat.even_iff.mpr (by omega)
    exact hev.neg_one_pow
  have hlast_fac : (((p - 1).factorial : ZMod p))⁻¹ = -1 := by
    rw [ZMod.wilsons_lemma p]
    norm_num
  have hzero_term : (-1 : ZMod p) ^ 0 * ((0 : ℕ).factorial : ZMod p)⁻¹ = 1 := by simp
  rw [hlast_sign, hlast_fac, hzero_term]
  ring

/-- Nonvanishing of the interior alternating reciprocal-factorial sum for primes `p > 50000`
with `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, 50000 < p → p.Prime → p % 4 = 1 →
    (∑ k ∈ Finset.Icc 1 (p - 2), (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) ≠ 0

/-- Nonvanishing of the interior alternating reciprocal-factorial sum for primes `p > 50000`
with `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, 50000 < p → p.Prime → p % 4 = 3 →
    (∑ k ∈ Finset.Icc 1 (p - 2), (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) ≠ 0

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_R1.H2 := by
  intro h1 h3 p hp50 hp hmod
  have hzero : (left_factorial p : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_iff_mod_eq_zero.mpr hmod)
  rw [left_factorial_eq_neg_interior_sum hp (by omega), neg_eq_zero] at hzero
  have hodd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with hm1 | hm3
  · exact h1 p hp50 hp hm1 hzero
  · exact h3 p hp50 hp hm3 hzero

end OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1
