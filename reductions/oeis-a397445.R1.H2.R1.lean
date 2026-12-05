import OMAReductions.R_oeis_a397445_R1
import Mathlib

-- Reduction oeis-a397445.R1.H2.R1 of step oeis-a397445.R1.H2
-- Credit: @i-kacba

/-!
At order `2^h - 3`, divide each row by its common power of two and negate the
odd columns beyond the middle. In the parity matrix, the even columns are
supported on the even rows, which forces the odd columns to use the odd rows.
The baseline permanent is the product of the two factorials. A nonconstant
term that could survive at this valuation has an odd number of perturbed odd
columns and no perturbed even columns. Reflection pairs these terms.
-/

namespace OMA.R_oeis_a397445_R1_H2_R1

open scoped BigOperators
open Finset Equiv Matrix MvPolynomial
open OMA.S_oeis_a397445 (krawtchouk)
open OMA.R_oeis_a397445_R1 (K_rev)

set_option maxHeartbeats 1600000 in
theorem factorial_perturbation_bound (r A D a b : ℕ)
    (hA : A + 1 = 2 ^ (r + 1)) (hD : D + 1 = A) (ha : a ≤ A) (hb : b ≤ D) :
    let k := A + D - a - b
    let v := padicValNat 2 A.factorial + padicValNat 2 D.factorial
    v ≤ k + padicValNat 2 a.factorial + padicValNat 2 b.factorial ∧
      (k + padicValNat 2 a.factorial + padicValNat 2 b.factorial = v →
        (a = A ∧ b = D) ∨ (a = A ∧ Odd k)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let factorialDeficit (n : ℕ) : ℕ := n - padicValNat 2 n.factorial

  have factorialDeficit_succ_bit (n : ℕ) :
      factorialDeficit n = factorialDeficit (n / 2) + n % 2 := by
    have hv : padicValNat 2 n.factorial = padicValNat 2 (n / 2).factorial + n / 2 := by
      rw [← padicValNat_factorial_mul (p := 2) (n / 2), padicValNat_mul_div_factorial]
    have hle := padicValNat_factorial_le 2 (n / 2)
    unfold factorialDeficit
    omega

  have factorialDeficit_le {r n : ℕ} (hn : n < 2 ^ r) : factorialDeficit n ≤ r := by
    induction r generalizing n with
    | zero =>
      have : n = 0 := by simpa using hn
      simp [this, factorialDeficit]
    | succ r ih =>
      rw [pow_succ] at hn
      rw [factorialDeficit_succ_bit]
      have h := ih (n := n / 2) (by omega)
      omega

  have factorialDeficit_eq_bound {r n : ℕ} (hn : n < 2 ^ r) :
      factorialDeficit n = r ↔ n + 1 = 2 ^ r := by
    induction r generalizing n with
    | zero =>
      have : n = 0 := by simpa using hn
      simp [this, factorialDeficit]
    | succ r ih =>
      rw [pow_succ] at hn ⊢
      have hh : n / 2 < 2 ^ r := by omega
      have hle := factorialDeficit_le hh
      rw [factorialDeficit_succ_bit]
      constructor
      · intro h
        have htop := (ih hh).mp (by omega)
        omega
      · intro h
        have htop := (ih hh).mpr (by omega)
        omega

  have factorialDeficit_second {r n : ℕ} (hn : n + 1 < 2 ^ (r + 1)) :
      factorialDeficit n ≤ r ∧ (factorialDeficit n = r → n + 2 = 2 ^ (r + 1) ∨ Odd n) := by
    have hpow : n < 2 ^ (r + 1) := by omega
    have hle := factorialDeficit_le hpow
    have hlt : factorialDeficit n ≠ r + 1 := fun h => by
      have := (factorialDeficit_eq_bound hpow).mp h
      omega
    refine ⟨by omega, fun h => ?_⟩
    by_cases ho : Odd n
    · exact Or.inr ho
    · left
      have he : n % 2 = 0 := by simpa [Nat.odd_iff] using ho
      rw [factorialDeficit_succ_bit, he, add_zero] at h
      rw [pow_succ] at hn ⊢
      have hb := (factorialDeficit_eq_bound (r := r) (n := n / 2) (by omega)).mp h
      omega
  dsimp only
  have hAA : A < 2 ^ (r + 1) := by omega
  have hDD : D + 1 < 2 ^ (r + 1) := by omega
  have haa : a < 2 ^ (r + 1) := by omega
  have hbb : b + 1 < 2 ^ (r + 1) := by omega
  have hD_even : D % 2 = 0 := by rw [pow_succ] at hA; omega
  have hAA' := (factorialDeficit_eq_bound hAA).mpr hA
  have hDD_val : factorialDeficit D = r := by
    rw [factorialDeficit_succ_bit, hD_even, add_zero]
    rw [pow_succ] at hA
    exact (factorialDeficit_eq_bound (r := r) (n := D / 2) (by omega)).mpr (by omega)
  have h1 := factorialDeficit_le haa
  obtain ⟨h2, h3⟩ := factorialDeficit_second hbb
  have hleA := padicValNat_factorial_le 2 A
  have hleD := padicValNat_factorial_le 2 D
  have hlea := padicValNat_factorial_le 2 a
  have hleb := padicValNat_factorial_le 2 b
  refine ⟨by unfold factorialDeficit at *; omega, fun heq => ?_⟩
  have hea : factorialDeficit a = r + 1 := by unfold factorialDeficit at *; omega
  have heb : factorialDeficit b = r := by unfold factorialDeficit at *; omega
  have haeq := (factorialDeficit_eq_bound haa).mp hea
  rcases h3 heb with hbeq | hodd
  · exact Or.inl ⟨by omega, by omega⟩
  · right
    rw [Nat.odd_iff] at hodd ⊢
    exact ⟨by omega, by omega⟩

private lemma two_padic_complement_pow {s x : ℕ} (hx : 0 < x) (hs : x < 2 ^ s) :
    padicValNat 2 (2 ^ s - x) = padicValNat 2 x := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbound {a : ℕ} (ha : 0 < a) (hal : a < 2 ^ s) : padicValNat 2 a < s := by
    have hpow : 2 ^ padicValNat 2 a ≤ a := Nat.le_of_dvd ha pow_padicValNat_dvd
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans_lt hal)
  have hle {a : ℕ} (ha : 0 < a) (hal : a < 2 ^ s) :
      padicValNat 2 a ≤ padicValNat 2 (2 ^ s - a) := by
    apply (padicValNat_dvd_iff_le (show 2 ^ s - a ≠ 0 by omega)).mp
    exact Nat.dvd_sub (pow_dvd_pow 2 (hbound ha hal).le) pow_padicValNat_dvd
  apply le_antisymm
  · have h := hle (a := 2 ^ s - x) (by omega) (by omega)
    rwa [show 2 ^ s - (2 ^ s - x) = x by omega] at h
  · exact hle hx hs

theorem mersenne_choose_valuation {s k : ℕ} (hk : k ≤ 2 ^ s - 4) :
    padicValNat 2 ((2 ^ s - 4 : ℕ).choose k) = padicValNat 2 ((k + 3).choose 3) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := 2 ^ s - 4
  have hv : (N.descFactorial k).factorization 2 = ((4 : ℕ).ascFactorial k).factorization 2 := by
    rw [Nat.descFactorial_eq_prod_range, Nat.ascFactorial_eq_prod_range,
      Nat.factorization_prod_apply, Nat.factorization_prod_apply]
    · apply Finset.sum_congr rfl
      intro t ht
      have htk : t < k := Finset.mem_range.mp ht
      rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two,
        show N - t = 2 ^ s - (4 + t) by dsimp [N]; omega]
      exact two_padic_complement_pow (by omega) (by omega)
    · intro t _
      omega
    · intro t ht
      have := Finset.mem_range.mp ht
      omega
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose',
      Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two,
      padicValNat.mul k.factorial_ne_zero (Nat.choose_ne_zero hk),
      padicValNat.mul k.factorial_ne_zero (Nat.choose_ne_zero (by omega))] at hv
  have hsym : (k + 3).choose k = (k + 3).choose 3 := by
    simpa only [show k + 3 - k = 3 by omega] using (Nat.choose_symm (by omega : k ≤ k + 3)).symm
  rw [show 4 + k - 1 = k + 3 by omega, hsym] at hv
  omega

private lemma choose_three_lt_two_pow {k : ℕ} (hk : 7 ≤ k) : (k + 3).choose 3 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have hc := Nat.choose_mul_succ_eq (k + 3) 3
    rw [show k + 3 + 1 - 3 = k + 1 by omega] at hc
    refine Nat.lt_of_mul_lt_mul_right (?_ : _ * (k + 1) < _ * (k + 1))
    calc
      (k + 1 + 3).choose 3 * (k + 1) = (k + 3).choose 3 * (k + 3 + 1) := by
        simpa only [show k + 1 + 3 = k + 3 + 1 by omega] using hc.symm
      _ < 2 ^ k * (k + 3 + 1) := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ ≤ (2 ^ k * 2) * (k + 1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)

theorem small_choose_valuation_lt {k : ℕ} (hk : 2 ≤ k) : padicValNat 2 ((k + 3).choose 3) < k := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases h : 7 ≤ k
  · have hval : 2 ^ padicValNat 2 ((k + 3).choose 3) ≤ (k + 3).choose 3 :=
      Nat.le_of_dvd (Nat.choose_pos (by omega)) pow_padicValNat_dvd
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hval.trans_lt (choose_three_lt_two_pow h))
  · have hn : ¬ 2 ^ k ∣ (k + 3).choose 3 := by interval_cases k <;> decide
    exact lt_of_not_ge fun hle => hn ((padicValNat_dvd_iff_le (Nat.choose_ne_zero (by omega))).mpr hle)

open Polynomial in
theorem krawtchouk_binomial_basis (n : ℕ) (i j : Fin n) :
    krawtchouk n i j = ∑ k ∈ range (j.val + 1),
      if k ≤ i.val then (-2 : ℤ)^k * (j.val.choose k : ℤ) *
        ((n - 1 - k).choose (i.val - k) : ℤ) else 0 := by
  let N := n - 1
  have hj : j.val ≤ N := by dsimp [N]; omega
  have hsub : (1 - Polynomial.X : Polynomial ℤ) = (Polynomial.C (-2 : ℤ) * Polynomial.X) + (1 + Polynomial.X) := by
    norm_num
    ring
  unfold krawtchouk
  rw [← OMA.R_oeis_a397445_R1.coeff_explicit, hsub, add_pow (Polynomial.C (-2 : ℤ) * Polynomial.X) (1 + Polynomial.X) j.val,
    Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j.val := by simpa using hk
  have he : (N - j.val) + (j.val - k) = N - k := by omega
  simp only [mul_pow, ← map_pow]
  rw [show (1 + Polynomial.X : Polynomial ℤ) ^ (N - j.val) *
      (Polynomial.C ((-2 : ℤ) ^ k) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (j.val - k) *
        (j.val.choose k : Polynomial ℤ)) =
      Polynomial.C ((-2 : ℤ) ^ k * (j.val.choose k : ℤ)) *
        (Polynomial.X ^ k * (1 + Polynomial.X) ^ (N - k)) by
    rw [map_mul, ← he, pow_add, map_natCast]
    ac_rfl]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow]
  split_ifs <;> simp [N]

set_option maxHeartbeats 2000000 in
theorem krawtchouk_row_normalization {h n : ℕ} (hh : 3 ≤ h)
    (hn : n - 1 = 2^h - 4) (i j : Fin n) :
  let rowWeight (N i : ℕ) : ℕ := padicValNat 2 (N.choose i) - i % 2
  let rowResidue (i j : ℕ) : ℤ := if i % 2 = 1 then (j % 2 : ℕ) else if i % 4 = 2 then 1 - ((j % 2 : ℕ) : ℤ) else 1
  krawtchouk n i j ≡ (2 : ℤ)^rowWeight (n - 1) i.val * rowResidue i.val j.val
    [ZMOD (2 : ℤ)^(rowWeight (n - 1) i.val + 1)] := by
  intro rowWeight rowResidue
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have choose_valuation_add {N i k : ℕ} (hi : i ≤ N) (hk : k ≤ i) :
      padicValNat 2 (N.choose k) + padicValNat 2 ((N - k).choose (i - k)) =
        padicValNat 2 (N.choose i) + padicValNat 2 (i.choose k) := by
    have hv := congrArg (padicValNat 2) (Nat.choose_mul (n := N) hk).symm
    rwa [padicValNat.mul (Nat.choose_ne_zero (hk.trans hi))
        (Nat.choose_ne_zero (Nat.sub_le_sub_right hi k)),
      padicValNat.mul (Nat.choose_ne_zero hi) (Nat.choose_ne_zero hk)] at hv

  have two_pow_dvd_cast {a e : ℕ} (he : e ≤ padicValNat 2 a) :
      (2 : ℤ)^e ∣ (a : ℤ) := by
    exact_mod_cast (pow_dvd_pow (2 : ℕ) he).trans (pow_padicValNat_dvd (p := 2) (n := a))

  have two_pow_mul_modEq {a b : ℤ} (e : ℕ) (h : a ≡ b [ZMOD 2]) :
      (2 : ℤ)^e * a ≡ (2 : ℤ)^e * b [ZMOD (2 : ℤ)^(e + 1)] := by
    rw [pow_succ]
    exact h.mul_left'

  have cast_modEq_leading {a : ℕ} (ha : a ≠ 0) :
      (a : ℤ) ≡ (2 : ℤ)^padicValNat 2 a [ZMOD (2 : ℤ)^(padicValNat 2 a + 1)] := by
    let d := padicValNat 2 a
    obtain ⟨u, hu⟩ : 2^d ∣ a := pow_padicValNat_dvd
    have huodd : u % 2 = 1 := by
      by_contra hn
      have hd := Nat.mul_dvd_mul_left (2^d) (Nat.dvd_of_mod_eq_zero (by omega : u % 2 = 0))
      rw [← pow_succ, ← hu] at hd
      have hbad : d + 1 ≤ d := (padicValNat_dvd_iff_le ha).mp hd
      omega
    have hmod : (u : ℤ) ≡ 1 [ZMOD 2] := by
      exact_mod_cast (show u ≡ 1 [MOD 2] by simpa [Nat.ModEq] using huodd)
    have hcast : (a : ℤ) = (2 : ℤ)^d * (u : ℤ) := by exact_mod_cast hu
    change (a : ℤ) ≡ (2 : ℤ)^d [ZMOD (2 : ℤ)^(d + 1)]
    rw [hcast]
    simpa only [mul_one] using two_pow_mul_modEq d hmod

  have linear_term_modEq {a : ℕ} (ha : a ≠ 0) (j : ℕ) :
      let d := padicValNat 2 a
      (-2 : ℤ) * (j : ℤ) * (a : ℤ) ≡ (2 : ℤ)^(d + 1) * (-((j % 2 : ℕ) : ℤ))
        [ZMOD (2 : ℤ)^(d + 1 + 1)] := by
    dsimp only
    let d := padicValNat 2 a
    have hscale : (2 : ℤ) * (a : ℤ) ≡ (2 : ℤ)^(d + 1) [ZMOD (2 : ℤ)^(d + 1 + 1)] := by
      simpa only [← pow_succ'] using
        (cast_modEq_leading ha).mul_left' (c := (2 : ℤ))
    have hj : (j : ℤ) ≡ ((j % 2 : ℕ) : ℤ) [ZMOD 2] := by
      exact_mod_cast (Nat.mod_modEq j 2).symm
    have h := (hscale.mul_right (-(j : ℤ))).trans (two_pow_mul_modEq (d + 1) hj.neg)
    convert h using 1
    ring

  have head_modEq {h N i j : ℕ} (hN : N = 2^h - 4) (hpos : 1 ≤ N) (hi : i ≤ N) :
      (N.choose i : ℤ) +
          (if 1 ≤ i then (-2 : ℤ) * (j : ℤ) * ((N - 1).choose (i - 1) : ℤ) else 0) ≡
        (2 : ℤ)^rowWeight N i * rowResidue i j [ZMOD (2 : ℤ)^(rowWeight N i + 1)] := by
    by_cases hi0 : i = 0
    · simp [hi0, rowWeight, rowResidue]
    have hi1 : 1 ≤ i := by omega
    rw [if_pos hi1]
    let c := padicValNat 2 (N.choose i)
    let a := (N - 1).choose (i - 1)
    let d := padicValNat 2 a
    let w := rowWeight N i
    have hvalN : padicValNat 2 N = 2 := by
      have hv := mersenne_choose_valuation (s := h) (k := 1) (hN ▸ hpos)
      rw [Nat.choose_one_right, ← hN, show (1 + 3 : ℕ).choose 3 = 2^2 by decide,
        padicValNat.pow, padicValNat_self, mul_one] at hv
      exact hv
    have hv : 2 + d = c + padicValNat 2 i := by
      simpa only [Nat.choose_one_right, hvalN, a, c, d] using choose_valuation_add hi hi1
    have hiMod (e : ℕ) : e ≤ padicValNat 2 i ↔ 2^e ∣ i :=
      (padicValNat_dvd_iff_le hi0).symm
    have hv1 : 1 ≤ padicValNat 2 i ↔ i % 2 = 0 := by
      simpa [Nat.dvd_iff_mod_eq_zero] using hiMod 1
    have hv2 : 2 ≤ padicValNat 2 i ↔ i % 4 = 0 := by
      simpa [Nat.dvd_iff_mod_eq_zero] using hiMod 2
    have hc : (N.choose i : ℤ) ≡ (2 : ℤ)^c [ZMOD (2 : ℤ)^(c + 1)] :=
      cast_modEq_leading (Nat.choose_ne_zero hi)
    have hl : (-2 : ℤ) * (j : ℤ) * (a : ℤ) ≡
        (2 : ℤ)^(d + 1) * (-((j % 2 : ℕ) : ℤ)) [ZMOD (2 : ℤ)^(d + 1 + 1)] :=
      linear_term_modEq (Nat.choose_ne_zero (Nat.sub_le_sub_right hi 1)) j
    change (N.choose i : ℤ) + (-2 : ℤ) * (j : ℤ) * (a : ℤ) ≡
      (2 : ℤ)^w * rowResidue i j [ZMOD (2 : ℤ)^(w + 1)]
    by_cases ho : i % 2 = 1
    · have hw : w = d + 1 := by
        have : ¬ 1 ≤ padicValNat 2 i := by rw [hv1]; omega
        simp only [w, rowWeight, ho]
        change c - 1 = _
        omega
      have hconst : (N.choose i : ℤ) ≡ 0 [ZMOD (2 : ℤ)^(w + 1)] :=
        (two_pow_dvd_cast (a := N.choose i) (by change w + 1 ≤ c; omega)).modEq_zero_int
      have hneg : -((j % 2 : ℕ) : ℤ) ≡ ((j % 2 : ℕ) : ℤ) [ZMOD 2] := by
        unfold Int.ModEq
        omega
      unfold rowResidue
      rw [if_pos ho, hw]
      rw [hw] at hconst
      simpa only [zero_add] using hconst.add (hl.trans (two_pow_mul_modEq (d + 1) hneg))
    · have he : i % 2 = 0 := by omega
      have hw : w = c := by simp [w, rowWeight, he, c]
      unfold rowResidue
      rw [if_neg ho, hw]
      by_cases ht : i % 4 = 2
      · have hd : d + 1 = c := by
          have h1 := hv1.mpr he
          have h2 : ¬ 2 ≤ padicValNat 2 i := by rw [hv2]; omega
          omega
        rw [hd] at hl
        rw [if_pos ht]
        convert hc.add hl using 1
        ring
      · have hd : c ≤ d := by
          have h4 : i % 4 = 0 := by omega
          have := hv2.mpr h4
          omega
        have hle := Nat.succ_le_succ hd
        have hzero : (2 : ℤ)^(d + 1) * (-((j % 2 : ℕ) : ℤ)) ≡ 0
            [ZMOD (2 : ℤ)^(c + 1)] :=
          ((pow_dvd_pow (2 : ℤ) hle).trans (dvd_mul_right _ _)).modEq_zero_int
        simpa [ht] using hc.add ((hl.of_dvd (pow_dvd_pow (2 : ℤ) (by omega))).trans hzero)

  have tail_term_dvd {h N i j k : ℕ} (hN : N = 2^h - 4) (hi : i ≤ N) (hk : 2 ≤ k) :
      (2 : ℤ)^(rowWeight N i + 1) ∣
        (if k ≤ i then (-2 : ℤ)^k * (j.choose k : ℤ) * ((N - k).choose (i - k) : ℤ) else 0) := by
    by_cases hki : k ≤ i
    · rw [if_pos hki]
      have hchoose : padicValNat 2 (N.choose k) < k := by
        rw [hN, mersenne_choose_valuation (hN ▸ hki.trans hi)]
        exact small_choose_valuation_lt hk
      let d := padicValNat 2 ((N - k).choose (i - k))
      have hv := choose_valuation_add hi hki
      have he : rowWeight N i + 1 ≤ k + d := by
        dsimp [rowWeight, d]
        omega
      have hd : (2 : ℤ)^(k + d) ∣ (2 : ℤ)^k * ((N - k).choose (i - k) : ℤ) := by
        rw [pow_add]
        exact mul_dvd_mul_left _ (two_pow_dvd_cast (Nat.le_refl d))
      rw [show (-2 : ℤ) = 2 * (-1) by decide, mul_pow,
        show (2 : ℤ)^k * (-1)^k * (j.choose k : ℤ) * ((N - k).choose (i - k) : ℤ) =
          ((2 : ℤ)^k * ((N - k).choose (i - k) : ℤ)) * ((-1)^k * (j.choose k : ℤ)) by ac_rfl]
      exact (pow_dvd_pow (2 : ℤ) he).trans (hd.trans (dvd_mul_right _ _))
    · simp [hki]
  have hpow : (2 : ℕ)^3 ≤ 2^h := Nat.pow_le_pow_right (by decide) hh
  have hpos : 1 ≤ n - 1 := by omega
  have hi : i.val ≤ n - 1 := by have := i.isLt; omega
  let term (k : ℕ) : ℤ :=
    if k ≤ i.val then (-2 : ℤ)^k * (j.val.choose k : ℤ) *
      ((n - 1 - k).choose (i.val - k) : ℤ) else 0
  rw [krawtchouk_binomial_basis]
  change (∑ k ∈ Finset.range (j.val + 1), term k) ≡ _ [ZMOD _]
  have hz : term (j.val + 1) = 0 := by simp [term]
  have hsplit : (∑ k ∈ Finset.range (j.val + 1), term k) =
      term 0 + term 1 + ∑ k ∈ Finset.range j.val, term (k + 2) := by
    calc
      _ = ∑ k ∈ Finset.range (j.val + 2), term k := by
        rw [Finset.sum_range_succ term (j.val + 1), hz, add_zero]
      _ = _ := by
        rw [Finset.sum_range_succ' term (j.val + 1),
          Finset.sum_range_succ' (fun k => term (k + 1)) j.val]
        change (∑ k ∈ Finset.range j.val, term (k + 2)) + term 1 + term 0 = _
        ac_rfl
  rw [hsplit]
  have hhead : term 0 + term 1 ≡ (2 : ℤ)^rowWeight (n - 1) i.val * rowResidue i.val j.val
      [ZMOD (2 : ℤ)^(rowWeight (n - 1) i.val + 1)] := by
    simpa [term] using head_modEq (j := j.val) hn hpos hi
  have htail : (∑ k ∈ Finset.range j.val, term (k + 2)) ≡ 0
      [ZMOD (2 : ℤ)^(rowWeight (n - 1) i.val + 1)] :=
    (Finset.dvd_sum fun k _ => tail_term_dvd (j := j.val) hn hi (by omega : 2 ≤ k + 2)).modEq_zero_int
  simpa only [add_zero] using hhead.add htail

private lemma permanent_all_ones {α : Type*} [Fintype α] [DecidableEq α] :
    (Matrix.of (fun _ _ : α => (1 : ℤ))).permanent = (Fintype.card α).factorial := by
  classical
  simp [Matrix.permanent, Fintype.card_perm]

private lemma prod_select {α R : Type*} [Fintype α] [DecidableEq α] [CommMonoid R]
    (U : Finset α) (f g : α → R) :
    (∏ i, if i ∈ U then f i else g i) = (∏ i ∈ U, f i) * ∏ i ∈ Uᶜ, g i := by
  rw [Finset.prod_ite]
  have h : (univ.filter fun x => x ∉ U) = Uᶜ := by ext x; simp
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2000 in
theorem permanent_parity {ε ο : Type*} [Fintype ε] [Fintype ο]
    [DecidableEq ε] [DecidableEq ο] (r : ℕ)
    (he : Fintype.card ε + 1 = 2 ^ (r + 1)) (ho : Fintype.card ο + 1 = Fintype.card ε)
    (u : ε → ℤ) (B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ)
    (e : Equiv.Perm ο) (hi : Function.Involutive e) (hn : ∀ j, e j ≠ j)
    (hB : ∀ i j : ο, B (Sum.inr i) (Sum.inr (e j)) = B (Sum.inr i) (Sum.inr j)) :
    let J : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ :=
      Matrix.fromBlocks (Matrix.of fun _ _ => 1) (Matrix.of fun i _ => u i) 0
        (Matrix.of fun _ _ => 1)
    let x := (Matrix.of fun i j => J i j + 2 * B i j).permanent
    let a := (Fintype.card ε).factorial
    let b := (Fintype.card ο).factorial
    let v := padicValNat 2 a + padicValNat 2 b
    x ≠ 0 ∧ ((2 : ℤ) ^ (v + 1) ∣ x - (a : ℤ) * (b : ℤ)) ∧ padicValInt 2 x = v := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let squarefree : (ε ⊕ ο) →₀ ℕ := ∑ i : (ε ⊕ ο), Finsupp.single i 1

  have squarefree_apply (i : (ε ⊕ ο)) : (squarefree : (ε ⊕ ο) →₀ ℕ) i = 1 := by
    unfold squarefree
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

  let columnForm (A : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ) (j : (ε ⊕ ο)) : MvPolynomial (ε ⊕ ο) ℤ :=
    ∑ i : (ε ⊕ ο), monomial (Finsupp.single i 1) (A i j)

  have exponent_eq_squarefree_iff (f : (ε ⊕ ο) → (ε ⊕ ο)) :
      (∑ i : (ε ⊕ ο), Finsupp.single (f i) 1) = squarefree ↔ Function.Bijective f := by
    classical
    have hcard (j : (ε ⊕ ο)) : ((∑ i : (ε ⊕ ο), Finsupp.single (f i) 1) : (ε ⊕ ο) →₀ ℕ) j =
        (univ.filter fun i => f i = j).card := by
      rw [Finset.card_filter]
      simp [-Finset.sum_boole, Finsupp.single_apply]
    constructor
    · intro h
      apply Finite.injective_iff_bijective.mp
      intro i i' heq
      have hs : (univ.filter fun a => f a = f i).card = 1 := by
        rw [← hcard, h, squarefree_apply]
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs
      have hi : i ∈ (univ.filter fun a => f a = f i) := by simp
      have hi' : i' ∈ (univ.filter fun a => f a = f i) := by simp [heq]
      exact Eq.trans (Finset.mem_singleton.mp (ha ▸ hi))
        (Finset.mem_singleton.mp (ha ▸ hi')).symm
    · intro h
      ext j
      rw [hcard, squarefree_apply]
      obtain ⟨i, hi⟩ := h.surjective j
      apply Finset.card_eq_one.mpr
      refine ⟨i, ?_⟩
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro ha
        exact h.injective (ha.trans hi.symm)
      · rintro rfl
        exact hi

  have prod_column_monomials (A : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ) (f : (ε ⊕ ο) → (ε ⊕ ο)) :
      (∏ j : (ε ⊕ ο), monomial (Finsupp.single (f j) 1) (A (f j) j)) =
        monomial (∑ j : (ε ⊕ ο), Finsupp.single (f j) 1) (∏ j : (ε ⊕ ο), A (f j) j) := by
    classical
    have h (s : Finset (ε ⊕ ο)) :
        (∏ j ∈ s, monomial (Finsupp.single (f j) 1) (A (f j) j)) =
          monomial (∑ j ∈ s, Finsupp.single (f j) 1) (∏ j ∈ s, A (f j) j) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, ih, Finset.sum_insert hj, Finset.prod_insert hj, monomial_mul]
    exact h univ

  have permanent_eq_coeff (A : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ) :
      A.permanent = coeff squarefree (∏ j : (ε ⊕ ο), columnForm A j) := by
    classical
    unfold columnForm
    rw [Fintype.prod_sum, coeff_sum]
    simp_rw [prod_column_monomials, coeff_monomial, exponent_eq_squarefree_iff]
    rw [← Finset.sum_filter, Matrix.permanent]
    apply Finset.sum_bij (fun (σ : Equiv.Perm (ε ⊕ ο)) _ => (σ : (ε ⊕ ο) → (ε ⊕ ο)))
    · intro σ _
      simp
    · intro σ _ τ _ h
      exact Equiv.ext fun i => congrFun h i
    · intro f hf
      refine ⟨Equiv.ofBijective f ((Finset.mem_filter.mp hf).2), Finset.mem_univ _, rfl⟩
    · simp

  have factorial_dvd_coeff_linear_pow (a : (ε ⊕ ο) → ℤ) (d : (ε ⊕ ο) →₀ ℕ) (k : ℕ)
      (hd : ∀ i, d i ≤ 1) :
      (k.factorial : ℤ) ∣ coeff d ((∑ i, a i • X i : MvPolynomial (ε ⊕ ο) ℤ) ^ k) := by
    classical
    rw [MvPolynomial.coeff_linearCombination_X_pow_of_fintype]
    split_ifs with he
    · have hprod : (d.prod fun _ n => n.factorial) = 1 := by
        unfold Finsupp.prod
        apply Finset.prod_eq_one
        intro i _
        exact Nat.factorial_eq_one.mpr (hd i)
      rw [Finsupp.multinomial, show (d.sum fun _ => id) = k from he, hprod, Nat.div_one]
      exact dvd_mul_right _ _
    · exact dvd_zero _

  have squarefree_coeff_dvd_mul (p q : MvPolynomial (ε ⊕ ο) ℤ) (u v : ℤ)
      (hp : ∀ e : (ε ⊕ ο) →₀ ℕ, (∀ i, e i ≤ 1) → u ∣ coeff e p)
      (hq : ∀ e : (ε ⊕ ο) →₀ ℕ, (∀ i, e i ≤ 1) → v ∣ coeff e q)
      (d : (ε ⊕ ο) →₀ ℕ) (hd : ∀ i, d i ≤ 1) : u * v ∣ coeff d (p * q) := by
    rw [coeff_mul]
    apply Finset.dvd_sum
    intro e he
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp he
    have hb (i : (ε ⊕ ο)) : e.1 i + e.2 i ≤ 1 := by
      have h := congrArg (fun a : (ε ⊕ ο) →₀ ℕ => a i) hsum
      rw [Finsupp.add_apply] at h
      exact h.le.trans (hd i)
    exact mul_dvd_mul (hp e.1 (fun i => by have := hb i; omega))
      (hq e.2 (fun i => by have := hb i; omega))

  have factorials_dvd_coeff (a b : (ε ⊕ ο) → ℤ) (k l : ℕ) (p : MvPolynomial (ε ⊕ ο) ℤ)
      (d : (ε ⊕ ο) →₀ ℕ) (hd : ∀ i, d i ≤ 1) :
      (k.factorial : ℤ) * (l.factorial : ℤ) ∣
        coeff d ((∑ i, a i • X i : MvPolynomial (ε ⊕ ο) ℤ) ^ k *
          (∑ i, b i • X i : MvPolynomial (ε ⊕ ο) ℤ) ^ l * p) := by
    rw [← mul_one ((k.factorial : ℤ) * (l.factorial : ℤ))]
    apply squarefree_coeff_dvd_mul _ _ _ _ _ (fun e _ => one_dvd (coeff e p)) d hd
    intro e he
    apply squarefree_coeff_dvd_mul _ _ _ _
    · exact fun e he => factorial_dvd_coeff_linear_pow a e k he
    · exact fun e he => factorial_dvd_coeff_linear_pow b e l he
    · exact he

  have perm_sum_of_inl (σ : Equiv.Perm (ε ⊕ ο))
      (h : ∀ i : ε, ∃ j : ε, σ (Sum.inl i) = Sum.inl j) :
      ∃ a : Equiv.Perm ε, ∃ b : Equiv.Perm ο, σ = Equiv.sumCongr a b := by
    classical
    let f (i : ε) : ε := (h i).choose
    have hf (i : ε) : σ (Sum.inl i) = Sum.inl (f i) := (h i).choose_spec
    have hfi : Function.Injective f := fun i j hij =>
      Sum.inl.inj (σ.injective ((hf i).trans (hij ▸ (hf j).symm)))
    have hfb := Finite.injective_iff_bijective.mp hfi
    have hg (j : ο) : ∃ k : ο, σ (Sum.inr j) = Sum.inr k := by
      cases hh : σ (Sum.inr j) with
      | inr k => exact ⟨k, rfl⟩
      | inl i =>
        obtain ⟨i', hi'⟩ := hfb.surjective i
        have hc : σ (Sum.inr j) = σ (Sum.inl i') := by rw [hh, hf, hi']
        cases σ.injective hc
    let g (j : ο) : ο := (hg j).choose
    have hg' (j : ο) : σ (Sum.inr j) = Sum.inr (g j) := (hg j).choose_spec
    have hgi : Function.Injective g := fun i j hij =>
      Sum.inr.inj (σ.injective ((hg' i).trans (hij ▸ (hg' j).symm)))
    refine ⟨Equiv.ofBijective f hfb, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgi), ?_⟩
    ext i
    cases i with
    | inl i => exact hf i
    | inr i => exact hg' i

  have permanent_block_triangular (A : Matrix ε ε ℤ) (B : Matrix ε ο ℤ) (D : Matrix ο ο ℤ) :
      (Matrix.fromBlocks A B 0 D).permanent = A.permanent * D.permanent := by
    classical
    let f (σ : Equiv.Perm (ε ⊕ ο)) : ℤ := ∏ j, Matrix.fromBlocks A B 0 D (σ j) j
    let p (σ : Equiv.Perm (ε ⊕ ο)) : Prop := ∀ i : ε, ∃ j : ε, σ (Sum.inl i) = Sum.inl j
    have hz (σ : Equiv.Perm (ε ⊕ ο)) (h : ¬ p σ) : f σ = 0 := by
      obtain ⟨i, hi⟩ := not_forall.mp h
      have hh : ∃ j : ο, σ (Sum.inl i) = Sum.inr j := by
        cases h' : σ (Sum.inl i) with
        | inr j => exact ⟨j, rfl⟩
        | inl j => exact (hi ⟨j, h'⟩).elim
      obtain ⟨j, hj⟩ := hh
      apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i))
      simp [hj]
    have hfilter : (∑ σ : Equiv.Perm (ε ⊕ ο), f σ) = ∑ σ : Equiv.Perm (ε ⊕ ο) with p σ, f σ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro σ _ hσ
      exact hz σ (by simpa using hσ)
    change (∑ σ, f σ) = _
    rw [hfilter, Matrix.permanent, Matrix.permanent, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type (fun x : Equiv.Perm ε × Equiv.Perm ο =>
      (∏ i : ε, A (x.1 i) i) * ∏ j : ο, D (x.2 j) j)]
    symm
    apply Finset.sum_bij (fun a _ => Equiv.sumCongr a.1 a.2)
    · intro a _
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, fun i => ⟨a.1 i, rfl⟩⟩
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      have hl : a = c := by
        ext i
        exact Sum.inl.inj (Equiv.congr_fun h (Sum.inl i))
      have hr : b = d := by
        ext i
        exact Sum.inr.inj (Equiv.congr_fun h (Sum.inr i))
      rw [hl, hr]
    · intro σ hσ
      obtain ⟨a, b, h⟩ := perm_sum_of_inl σ (Finset.mem_filter.mp hσ).2
      exact ⟨(a, b), Finset.mem_univ _, h.symm⟩
    · intro a _
      dsimp only [f]
      rw [Fintype.prod_sum_type]
      rfl

  let parityBaseline (u : ε → ℤ) : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ :=
    Matrix.fromBlocks (Matrix.of fun _ _ => 1) (Matrix.of fun i _ => u i) 0
      (Matrix.of fun _ _ => 1)

  have baseline_permanent (u : ε → ℤ) :
      (parityBaseline u).permanent =
        (Fintype.card ε).factorial * (Fintype.card ο).factorial := by
    unfold parityBaseline
    rw [permanent_block_triangular, permanent_all_ones, permanent_all_ones]

  let chooseColumns
      (J B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ) (S : Finset ε) (T : Finset ο) :
      Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ := Matrix.of fun i c =>
    match c with
    | Sum.inl j => if j ∈ S then B i c else J i c
    | Sum.inr j => if j ∈ T then B i c else J i c

  have columnForm_choose (J B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ)
      (S : Finset ε) (T : Finset ο) :
      (∀ j : ε, columnForm (chooseColumns J B S T) (Sum.inl j) =
        if j ∈ S then columnForm B (Sum.inl j) else columnForm J (Sum.inl j)) ∧
      (∀ j : ο, columnForm (chooseColumns J B S T) (Sum.inr j) =
        if j ∈ T then columnForm B (Sum.inr j) else columnForm J (Sum.inr j)) := by
    constructor <;> intro j
    · by_cases hj : j ∈ S <;> simp [columnForm, chooseColumns, hj]
    · by_cases hj : j ∈ T <;> simp [columnForm, chooseColumns, hj]

  have chooseColumns_forms (J B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ)
      (S : Finset ε) (T : Finset ο) :
      (chooseColumns J B S T).permanent = coeff squarefree
        (((∏ j ∈ S, columnForm B (Sum.inl j)) * ∏ j ∈ Sᶜ, columnForm J (Sum.inl j)) *
         ((∏ j ∈ T, columnForm B (Sum.inr j)) * ∏ j ∈ Tᶜ, columnForm J (Sum.inr j))) := by
    rw [permanent_eq_coeff, Fintype.prod_sum_type]
    simp_rw [(columnForm_choose J B S T).1, (columnForm_choose J B S T).2, prod_select]

  let perturbTerm (J B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ) (S : Finset ε) (T : Finset ο) : ℤ :=
    (2 : ℤ) ^ (S.card + T.card) * (chooseColumns J B S T).permanent

  have permanent_perturb (J B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ) :
      (Matrix.of fun i j => J i j + 2 * B i j).permanent =
        ∑ S : Finset ε, ∑ T : Finset ο, perturbTerm J B S T := by
    classical
    have hf (j : ε ⊕ ο) :
        columnForm (Matrix.of fun i j => J i j + 2 * B i j) j =
          C (2 : ℤ) * columnForm B j + columnForm J j := by
      unfold columnForm
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.of_apply, map_add, C_mul_monomial, add_comm]
    rw [permanent_eq_coeff, Fintype.prod_sum_type]
    simp_rw [hf, Fintype.prod_add]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, coeff_sum]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro T _
    unfold perturbTerm
    rw [chooseColumns_forms]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow, pow_add]
    rw [show
      ((C ((2 : ℤ) ^ S.card) * ∏ j ∈ S, columnForm B (Sum.inl j)) *
        ∏ j ∈ Sᶜ, columnForm J (Sum.inl j)) *
      ((C ((2 : ℤ) ^ T.card) * ∏ j ∈ T, columnForm B (Sum.inr j)) *
        ∏ j ∈ Tᶜ, columnForm J (Sum.inr j)) =
      C ((2 : ℤ) ^ S.card * (2 : ℤ) ^ T.card) *
        (((∏ j ∈ S, columnForm B (Sum.inl j)) * ∏ j ∈ Sᶜ, columnForm J (Sum.inl j)) *
         ((∏ j ∈ T, columnForm B (Sum.inr j)) * ∏ j ∈ Tᶜ, columnForm J (Sum.inr j))) by
           rw [map_mul]; ac_rfl, coeff_C_mul]

  let baselineE : ε ⊕ ο → ℤ := fun
    | Sum.inl _ => 1
    | Sum.inr _ => 0

  let baselineO (u : ε → ℤ) : ε ⊕ ο → ℤ := fun
    | Sum.inl i => u i
    | Sum.inr _ => 1

  have baseline_forms (u : ε → ℤ) :
      (∀ j : ε, columnForm (parityBaseline u) (Sum.inl j) =
        ∑ i : ε ⊕ ο, baselineE i • X i) ∧
      (∀ j : ο, columnForm (parityBaseline u) (Sum.inr j) =
        ∑ i : ε ⊕ ο, baselineO u i • X i) := by
    constructor <;> intro j <;> unfold columnForm <;> apply Finset.sum_congr rfl <;> intro i _
    all_goals
      rw [smul_eq_C_mul, X, C_mul_monomial, mul_one]
      cases i <;> rfl

  have chooseColumns_dvd (u : ε → ℤ) (B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ)
      (S : Finset ε) (T : Finset ο) :
      ((Sᶜ.card).factorial : ℤ) * ((Tᶜ.card).factorial : ℤ) ∣
        (chooseColumns (parityBaseline u) B S T).permanent := by
    rw [chooseColumns_forms]
    simp only [(baseline_forms u).1, (baseline_forms u).2, Finset.prod_const]
    rw [show
      ((∏ j ∈ S, columnForm B (Sum.inl j)) *
        (∑ i : ε ⊕ ο, baselineE i • X i) ^ Sᶜ.card) *
      ((∏ j ∈ T, columnForm B (Sum.inr j)) *
        (∑ i : ε ⊕ ο, baselineO u i • X i) ^ Tᶜ.card) =
      ((∑ i : ε ⊕ ο, baselineE i • X i) ^ Sᶜ.card *
        (∑ i : ε ⊕ ο, baselineO u i • X i) ^ Tᶜ.card) *
      ((∏ j ∈ S, columnForm B (Sum.inl j)) * ∏ j ∈ T, columnForm B (Sum.inr j)) by ac_rfl]
    exact factorials_dvd_coeff _ _ _ _ _ _ fun i => (squarefree_apply i).le

  have pow_dvd_perturbTerm
      (u : ε → ℤ) (B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ) (S : Finset ε) (T : Finset ο) (v : ℕ)
      (hv : v ≤ S.card + T.card + padicValNat 2 (Sᶜ.card).factorial +
        padicValNat 2 (Tᶜ.card).factorial) :
      (2 : ℤ) ^ v ∣ perturbTerm (parityBaseline u) B S T := by
    let k := S.card + T.card
    let a := (Sᶜ.card).factorial
    let b := (Tᶜ.card).factorial
    have ha : a ≠ 0 := Nat.factorial_ne_zero _
    have hb : b ≠ 0 := Nat.factorial_ne_zero _
    have hp : (2 : ℕ) ^ k ≠ 0 := by positivity
    have hnat : (2 : ℕ) ^ v ∣ 2 ^ k * (a * b) := by
      apply (padicValNat_dvd_iff_le (mul_ne_zero hp (mul_ne_zero ha hb))).mpr
      rw [padicValNat.mul hp (mul_ne_zero ha hb), padicValNat.mul ha hb, padicValNat.prime_pow]
      dsimp [k, a, b]
      omega
    have hint : (2 : ℤ) ^ v ∣ 2 ^ k * ((a : ℤ) * (b : ℤ)) := by exact_mod_cast hnat
    exact hint.trans (mul_dvd_mul_left _ (chooseColumns_dvd u B S T))

  let oddChosen (B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ) (T : Finset ο) : Matrix ο ο ℤ :=
    Matrix.of fun i j => if j ∈ T then B (Sum.inr i) (Sum.inr j) else 1

  have chooseColumns_empty_permanent
      (u : ε → ℤ) (B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ) (T : Finset ο) :
      (chooseColumns (parityBaseline u) B ∅ T).permanent =
        (Fintype.card ε).factorial * (oddChosen B T).permanent := by
    let M := chooseColumns (parityBaseline u) B ∅ T
    have hM : M = Matrix.fromBlocks (Matrix.of (fun _ _ : ε => 1))
        (M.submatrix Sum.inl Sum.inr) 0 (oddChosen B T) := by
      ext i j
      cases i <;> cases j <;> simp [M, chooseColumns, parityBaseline, oddChosen]
    change M.permanent = _
    conv_lhs => rw [hM]
    rw [permanent_block_triangular, permanent_all_ones]

  have reflected_perturbTerm
      (u : ε → ℤ) (B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ) (T : Finset ο) (e : Equiv.Perm ο)
      (hB : ∀ i j : ο, B (Sum.inr i) (Sum.inr (e j)) = B (Sum.inr i) (Sum.inr j)) :
      perturbTerm (parityBaseline u) B ∅ (T.map e.toEmbedding) =
        perturbTerm (parityBaseline u) B ∅ T := by
    have hm : (oddChosen B (T.map e.toEmbedding)).submatrix id e = oddChosen B T := by
      ext i j
      have hj : e j ∈ T.map e.toEmbedding ↔ j ∈ T := by
        rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
      simp only [Matrix.submatrix_apply, id_eq, oddChosen, Matrix.of_apply, hj, hB]
    have hp := Matrix.permanent_permute_rows e (oddChosen B (T.map e.toEmbedding))
    rw [hm] at hp
    simp only [perturbTerm, Finset.card_map, chooseColumns_empty_permanent, hp]

  have odd_subset_not_fixed {e : Equiv.Perm ο} (hi : Function.Involutive e)
      (hn : ∀ j, e j ≠ j) {T : Finset ο} (hT : Odd T.card) : T.map e.toEmbedding ≠ T := by
    intro he
    have hmem (j : ο) (hj : j ∈ T) : e j ∈ T := by
      rw [← he]
      exact Finset.mem_map_of_mem e.toEmbedding hj
    have hz : (∑ _j ∈ T, (1 : ZMod 2)) = 0 := by
      apply Finset.sum_involution (fun j _ => e j)
      · intros; decide
      · intro j _ _; exact hn j
      · exact hmem
      · intro j _; exact hi j
    have hc : ((T.card : ℤ) : ZMod 2) = 0 := by simpa using hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (T.card : ℤ) 2).mp hc
    exact (Nat.not_even_iff_odd.mpr hT) (even_iff_two_dvd.mpr (by exact_mod_cast hd))

  have odd_perturbTerms_dvd (u : ε → ℤ) (B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ)
      (e : Equiv.Perm ο) (hi : Function.Involutive e) (hn : ∀ j, e j ≠ j)
      (hB : ∀ i j : ο, B (Sum.inr i) (Sum.inr (e j)) = B (Sum.inr i) (Sum.inr j))
      (v : ℕ) (hv : ∀ T : Finset ο, (2 : ℤ) ^ v ∣ perturbTerm (parityBaseline u) B ∅ T) :
      (2 : ℤ) ^ (v + 1) ∣ ∑ T : Finset ο with Odd T.card,
        perturbTerm (parityBaseline u) B ∅ T := by
    let q : ℕ := 2 ^ (v + 1)
    let f (T : Finset ο) := perturbTerm (parityBaseline u) B ∅ T
    change ((q : ℕ) : ℤ) ∣ ∑ T : Finset ο with Odd T.card, f T
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    have hm (T : Finset ο) (hT : T ∈ (univ.filter fun U : Finset ο => Odd U.card)) :
        T.map e.toEmbedding ∈ (univ.filter fun U : Finset ο => Odd U.card) := by
      simpa using hT
    refine Finset.sum_involution (fun T _ => T.map e.toEmbedding) ?_ ?_ hm ?_
    · intro T _
      rw [show f (T.map e.toEmbedding) = f T from reflected_perturbTerm u B T e hB,
        ← Int.cast_add]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr
      obtain ⟨c, hc⟩ := hv T
      change f T = _ at hc
      use c
      rw [hc]
      dsimp [q]
      ring
    · intro T hT _
      exact odd_subset_not_fixed hi hn (Finset.mem_filter.mp hT).2
    · intro T _
      ext j
      have he : e.symm j = e j := by
        apply e.injective
        rw [Equiv.apply_symm_apply, hi j]
      simp [Finset.mem_map_equiv, he]

  have permanent_parity_perturbation (r : ℕ)
      (he : Fintype.card ε + 1 = 2 ^ (r + 1)) (ho : Fintype.card ο + 1 = Fintype.card ε)
      (u : ε → ℤ) (B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ)
      (e : Equiv.Perm ο) (hi : Function.Involutive e) (hn : ∀ j, e j ≠ j)
      (hB : ∀ i j : ο, B (Sum.inr i) (Sum.inr (e j)) = B (Sum.inr i) (Sum.inr j)) :
      let a := (Fintype.card ε).factorial
      let b := (Fintype.card ο).factorial
      let v := padicValNat 2 a + padicValNat 2 b
      (2 : ℤ) ^ (v + 1) ∣
        (Matrix.of fun i j => parityBaseline u i j + 2 * B i j).permanent - (a : ℤ) * (b : ℤ) := by
    classical
    let A := Fintype.card ε
    let D := Fintype.card ο
    let v := padicValNat 2 A.factorial + padicValNat 2 D.factorial
    let f := perturbTerm (parityBaseline u) B
    have hbound (S : Finset ε) (T : Finset ο) :
        let k := S.card + T.card
        let w := k + padicValNat 2 (Sᶜ.card).factorial + padicValNat 2 (Tᶜ.card).factorial
        v ≤ w ∧ (w = v → (S = ∅ ∧ T = ∅) ∨ (S = ∅ ∧ Odd T.card)) := by
      have hS : Sᶜ.card + S.card = A := Finset.card_compl_add_card _
      have hT : Tᶜ.card + T.card = D := Finset.card_compl_add_card _
      have hsub : A + D - Sᶜ.card - Tᶜ.card = S.card + T.card := by omega
      have hh := factorial_perturbation_bound r A D Sᶜ.card Tᶜ.card he ho (by omega) (by omega)
      dsimp only at hh
      rw [hsub] at hh
      refine ⟨hh.1, fun h => ?_⟩
      rcases hh.2 h with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact Or.inl ⟨card_eq_zero.mp (by omega), card_eq_zero.mp (by omega)⟩
      · have hs0 : S.card = 0 := by omega
        exact Or.inr ⟨card_eq_zero.mp hs0, by simpa [hs0] using ht⟩
    have hstrict (S : Finset ε) (T : Finset ο)
        (hs : S ≠ ∅ ∨ (T ≠ ∅ ∧ ¬ Odd T.card)) : (2 : ℤ) ^ (v + 1) ∣ f S T := by
      apply pow_dvd_perturbTerm
      obtain ⟨hl, h⟩ := hbound S T
      by_contra! hn'
      rcases h (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, ht⟩
      · simp at hs
      · simp [ht] at hs
    have hOdd : (2 : ℤ) ^ (v + 1) ∣ ∑ T : Finset ο with Odd T.card, f ∅ T := by
      apply odd_perturbTerms_dvd u B e hi hn hB
      intro T
      exact pow_dvd_perturbTerm u B ∅ T v (hbound ∅ T).1
    have hrest : (2 : ℤ) ^ (v + 1) ∣ ∑ T ∈ (univ : Finset (Finset ο)).erase ∅, f ∅ T := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun T => Odd T.card) (f ∅)]
      have hfilt : (((univ : Finset (Finset ο)).erase ∅).filter fun T => Odd T.card) =
          univ.filter fun T => Odd T.card := by
        ext T
        by_cases hT : T = ∅ <;> simp [hT]
      rw [hfilt]
      apply dvd_add hOdd
      apply Finset.dvd_sum
      intro T hT
      have hn := (Finset.mem_filter.mp hT).2
      have he := (Finset.mem_erase.mp (Finset.mem_filter.mp hT).1).1
      exact hstrict ∅ T (Or.inr ⟨he, hn⟩)
    have hbase : f ∅ ∅ = (A.factorial : ℤ) * (D.factorial : ℤ) := by
      have hm : chooseColumns (parityBaseline u) B (∅ : Finset ε) (∅ : Finset ο) =
          parityBaseline u := by
        ext i j
        cases j <;> simp [chooseColumns]
      simp [f, perturbTerm, hm, baseline_permanent, A, D]
    change (2 : ℤ) ^ (v + 1) ∣ _ - (A.factorial : ℤ) * (D.factorial : ℤ)
    rw [permanent_perturb]
    change (2 : ℤ) ^ (v + 1) ∣ (∑ S : Finset ε, ∑ T : Finset ο, f S T) - _
    rw [← Finset.add_sum_erase univ (fun S : Finset ε => ∑ T : Finset ο, f S T) (mem_univ ∅),
        ← Finset.add_sum_erase univ (f ∅) (mem_univ ∅), hbase]
    simp only [add_assoc, add_sub_cancel_left]
    apply dvd_add hrest
    apply Finset.dvd_sum
    intro S hS
    apply Finset.dvd_sum
    intro T _
    exact hstrict S T (Or.inl (Finset.mem_erase.mp hS).1)

  have permanent_parity_nonzero (r : ℕ)
      (he : Fintype.card ε + 1 = 2 ^ (r + 1)) (ho : Fintype.card ο + 1 = Fintype.card ε)
      (u : ε → ℤ) (B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ)
      (e : Equiv.Perm ο) (hi : Function.Involutive e) (hn : ∀ j, e j ≠ j)
      (hB : ∀ i j : ο, B (Sum.inr i) (Sum.inr (e j)) = B (Sum.inr i) (Sum.inr j)) :
      (Matrix.of fun i j => parityBaseline u i j + 2 * B i j).permanent ≠ 0 := by
    intro hz
    have hh := permanent_parity_perturbation r he ho u B e hi hn hB
    dsimp only at hh
    rw [hz, zero_sub, dvd_neg] at hh
    let a := (Fintype.card ε).factorial
    let b := (Fintype.card ο).factorial
    have hnat : (2 : ℕ) ^ (padicValNat 2 a + padicValNat 2 b + 1) ∣ a * b := by exact_mod_cast hh
    have ha : a ≠ 0 := Nat.factorial_ne_zero _
    have hb : b ≠ 0 := Nat.factorial_ne_zero _
    have hc := (padicValNat_dvd_iff_le (mul_ne_zero ha hb)).mp hnat
    rw [padicValNat.mul ha hb] at hc
    omega

  have permanent_parity_valuation (r : ℕ)
      (he : Fintype.card ε + 1 = 2 ^ (r + 1)) (ho : Fintype.card ο + 1 = Fintype.card ε)
      (u : ε → ℤ) (B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ)
      (e : Equiv.Perm ο) (hi : Function.Involutive e) (hn : ∀ j, e j ≠ j)
      (hB : ∀ i j : ο, B (Sum.inr i) (Sum.inr (e j)) = B (Sum.inr i) (Sum.inr j)) :
      padicValInt 2 (Matrix.of fun i j => parityBaseline u i j + 2 * B i j).permanent =
        padicValNat 2 (Fintype.card ε).factorial + padicValNat 2 (Fintype.card ο).factorial := by
    let a := (Fintype.card ε).factorial
    let b := (Fintype.card ο).factorial
    let v := padicValNat 2 a + padicValNat 2 b
    let x := (Matrix.of fun i j => parityBaseline u i j + 2 * B i j).permanent
    let y : ℤ := (a : ℤ) * (b : ℤ)
    have hx : x ≠ 0 := permanent_parity_nonzero r he ho u B e hi hn hB
    have ha : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hb : (b : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hy : y ≠ 0 := mul_ne_zero ha hb
    have hyv : padicValInt 2 y = v := by
      dsimp only [y, v]
      rw [padicValInt.mul ha hb, padicValInt.of_nat, padicValInt.of_nat]
    have hxy : (2 : ℤ) ^ (v + 1) ∣ x - y := permanent_parity_perturbation r he ho u B e hi hn hB
    have hyD : (2 : ℤ) ^ v ∣ y := (padicValInt_dvd_iff (p := 2) v y).mpr (Or.inr hyv.ge)
    have hxD : (2 : ℤ) ^ v ∣ x := by
      have h := dvd_add ((pow_dvd_pow (2 : ℤ) (by omega : v ≤ v + 1)).trans hxy) hyD
      simpa only [sub_add_cancel] using h
    have hlo := ((padicValInt_dvd_iff (p := 2) v x).mp hxD).resolve_left hx
    have hhi : ¬ v + 1 ≤ padicValInt 2 x := by
      intro hl
      have h1 := (padicValInt_dvd_iff (p := 2) (v + 1) x).mpr (Or.inr hl)
      have h2 := dvd_sub h1 hxy
      rw [sub_sub_cancel] at h2
      have h3 := ((padicValInt_dvd_iff (p := 2) (v + 1) y).mp h2).resolve_left hy
      omega
    change padicValInt 2 x = v
    omega
  exact
    ⟨permanent_parity_nonzero r he ho u B e hi hn hB,
      permanent_parity_perturbation r he ho u B e hi hn hB,
      permanent_parity_valuation r he ho u B e hi hn hB⟩

private lemma permanent_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : β ≃ α) (M : Matrix α α ℤ) :
    (M.submatrix e e).permanent = M.permanent := by
  classical
  unfold Matrix.permanent
  apply Fintype.sum_equiv e.permCongr
  intro σ
  calc
    (∏ i, M.submatrix e e (σ i) i) = ∏ i : β, M ((e.permCongr σ) (e i)) (e i) := by
      simp [Equiv.permCongr_apply]
    _ = ∏ i : α, M ((e.permCongr σ) i) i :=
      e.prod_comp (fun i : α => M ((e.permCongr σ) i) i)

set_option maxHeartbeats 2000000 in
theorem krawtchouk_mersenne_signed_normalization {h : ℕ} (hh : 3 ≤ h) :
  let rowWeight (N i : ℕ) : ℕ := padicValNat 2 (N.choose i) - i % 2
  let n := 2 ^ h - 3
  let a := (2 ^ (h - 1) - 1 : ℕ).factorial
  let b := (2 ^ (h - 1) - 2 : ℕ).factorial
  let v := padicValNat 2 a + padicValNat 2 b
  ∃ (M : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℤ),
    (∀ j, (s j).natAbs = 1) ∧
    (∀ i j, krawtchouk n i j = (2 : ℤ) ^ rowWeight (2 ^ h - 4) i.val * s j * M i j) ∧
    M.permanent ≠ 0 ∧
    (2 : ℤ) ^ (v + 1) ∣ M.permanent - (a : ℤ) * (b : ℤ) ∧
    padicValNat 2 M.permanent.natAbs = v := by
  classical
  intro rowWeight
  let rowResidue (i j : ℕ) : ℤ := if i % 2 = 1 then (j % 2 : ℕ) else if i % 4 = 2 then 1 - ((j % 2 : ℕ) : ℤ) else 1
  let parityEquiv (m : ℕ) {n : ℕ} (hn : n = 4 * m + 1) :
      Fin (2 * m + 1) ⊕ Fin (2 * m) ≃ Fin n :=
    Equiv.ofBijective (fun
      | .inl i => ⟨2 * i.val, by have := i.isLt; omega⟩
      | .inr j => ⟨2 * j.val + 1, by have := j.isLt; omega⟩) (by
        constructor
        · intro x y h
          have hv := congrArg Fin.val h
          cases x <;> cases y <;> dsimp at hv
          · congr 1; exact Fin.ext (by omega)
          · omega
          · omega
          · congr 1; exact Fin.ext (by omega)
        · intro i
          have hi := i.isLt
          by_cases h : i.val % 2 = 0
          · exact ⟨.inl ⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · exact ⟨.inr ⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩)

  have parityEquiv_inl {m n : ℕ} (hn : n = 4 * m + 1)
      (i : Fin (2 * m + 1)) : ((parityEquiv m hn) (.inl i)).val = 2 * i.val := rfl

  have parityEquiv_inr {m n : ℕ} (hn : n = 4 * m + 1)
      (i : Fin (2 * m)) : ((parityEquiv m hn) (.inr i)).val = 2 * i.val + 1 := rfl

  have parityEquiv_rev_inr {m n : ℕ} (hn : n = 4 * m + 1) (j : Fin (2 * m)) :
      parityEquiv m hn (.inr j.rev) = (parityEquiv m hn (.inr j)).rev := by
    apply Fin.ext
    simp only [parityEquiv_inr, Fin.val_rev]
    have := j.isLt
    omega

  have oddIndex_rev_ne {m : ℕ} (j : Fin (2 * m)) : j.rev ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_rev] at hv
    have := j.isLt
    omega

  let columnSign (m : ℕ) : Fin (2 * m + 1) ⊕ Fin (2 * m) → ℤ := fun
    | .inl _ => 1
    | .inr j => if j.val < m then 1 else -1

  have columnSign_natAbs (m : ℕ) (j : Fin (2 * m + 1) ⊕ Fin (2 * m)) :
      (columnSign m j).natAbs = 1 := by
    cases j <;> simp [columnSign]
    split_ifs <;> decide

  have columnSign_sq (m : ℕ) (j : Fin (2 * m + 1) ⊕ Fin (2 * m)) :
      columnSign m j * columnSign m j = 1 := by
    cases j <;> simp [columnSign]
    split_ifs <;> decide

  have columnSign_emod (m : ℕ) (j : Fin (2 * m + 1) ⊕ Fin (2 * m)) (x : ℤ) :
      (columnSign m j * x) % 2 = x % 2 := by
    cases j <;> simp [columnSign]
    split_ifs <;> simp

  have columnSign_rev (m : ℕ) (j : Fin (2 * m)) :
      columnSign m (.inr j.rev) = -columnSign m (.inr j) := by
    simp only [columnSign, Fin.val_rev]
    have := j.isLt
    split_ifs <;> omega

  have exists_normalized_entry {h n : ℕ} (hh : 3 ≤ h) (hn : n - 1 = 2 ^ h - 4)
      (i j : Fin n) : ∃ x : ℤ, krawtchouk n i j = (2 : ℤ) ^ rowWeight (n - 1) i.val * x ∧
      x % 2 = rowResidue i.val j.val := by
    have hc := krawtchouk_row_normalization hh hn i j
    obtain ⟨t, ht⟩ := hc.symm.dvd
    refine ⟨rowResidue i.val j.val + 2 * t, ?_, ?_⟩
    · calc
        krawtchouk n i j = (krawtchouk n i j -
            (2 : ℤ) ^ rowWeight (n - 1) i.val * rowResidue i.val j.val) +
            (2 : ℤ) ^ rowWeight (n - 1) i.val * rowResidue i.val j.val := by ring
        _ = _ := by rw [ht, pow_succ]; ring
    · have hj : j.val % 2 < 2 := Nat.mod_lt _ (by decide)
      unfold rowResidue
      split_ifs <;> omega
  dsimp only
  let r := h - 2
  let m := 2 ^ r - 1
  let n := 2 ^ h - 3
  have hr : h - 1 = r + 1 := by dsimp [r]; omega
  have hp : 2 ^ h = 4 * 2 ^ r := by
    rw [show h = r + 2 by dsimp [r]; omega, pow_add]
    ring
  have hm : m + 1 = 2 ^ r := by
    dsimp [m]
    have : 0 < (2 : ℕ) ^ r := by positivity
    omega
  have hn : n = 4 * m + 1 := by dsimp [n]; omega
  have hN : n - 1 = 2 ^ h - 4 := by dsimp [n]; omega
  have ha : 2 * m + 1 = 2 ^ (h - 1) - 1 := by rw [hr, pow_succ]; omega
  have hb : 2 * m = 2 ^ (h - 1) - 2 := by rw [hr, pow_succ]; omega
  choose L hL hpar using exists_normalized_entry hh hN
  let ε := Fin (2 * m + 1)
  let ο := Fin (2 * m)
  let e : ε ⊕ ο ≃ Fin n := parityEquiv m hn
  let s (j : Fin n) : ℤ := columnSign m (e.symm j)
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => s j * L i j
  let u (i : ε) : ℤ := if i.val % 2 = 0 then 1 else 0
  let J : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ :=
    Matrix.fromBlocks (Matrix.of fun _ _ => 1) (Matrix.of fun i _ => u i) 0
      (Matrix.of fun _ _ => 1)
  let B : Matrix (ε ⊕ ο) (ε ⊕ ο) ℤ := Matrix.of fun i j => (M.submatrix e e i j - J i j) / 2
  have hM_apply (i j : ε ⊕ ο) : M.submatrix e e i j = columnSign m j * L (e i) (e j) := by
    simp [M, s]
  have hparity (i j : ε ⊕ ο) : M.submatrix e e i j % 2 = J i j := by
    rw [hM_apply, columnSign_emod, hpar]
    change rowResidue ((parityEquiv m hn) i).val ((parityEquiv m hn) j).val = J i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        rw [parityEquiv_inl hn i, parityEquiv_inl hn j]
        simp only [J, fromBlocks_apply₁₁, of_apply, rowResidue]
        split_ifs <;> omega
      | inr j =>
        rw [parityEquiv_inl hn i, parityEquiv_inr hn j]
        simp only [J, fromBlocks_apply₁₂, of_apply, u, rowResidue]
        split_ifs <;> omega
    | inr i =>
      cases j with
      | inl j =>
        rw [parityEquiv_inr hn i, parityEquiv_inl hn j]
        simp only [J, fromBlocks_apply₂₁, Matrix.zero_apply, rowResidue]
        split_ifs <;> omega
      | inr j =>
        rw [parityEquiv_inr hn i, parityEquiv_inr hn j]
        simp only [J, fromBlocks_apply₂₂, of_apply, rowResidue]
        split_ifs <;> omega
  have hM : M.submatrix e e = Matrix.of (fun i j => J i j + 2 * B i j) := by
    ext i j
    have hh := hparity i j
    simp only [B, of_apply]
    omega
  have hLrev (i j : Fin n) : L i j.rev = (-1 : ℤ) ^ i.val * L i j := by
    have hh := K_rev n i j
    simp only [hL] at hh
    apply mul_left_cancel₀ (show (2 : ℤ) ^ rowWeight (n - 1) i.val ≠ 0 by positivity)
    simpa only [mul_left_comm ((-1 : ℤ) ^ i.val)] using hh
  have hB (i j : ο) : B (.inr i) (.inr (Fin.revPerm j)) = B (.inr i) (.inr j) := by
    have hi : Odd (e (.inr i)).val := ⟨i.val, by
      change ((parityEquiv m hn) (.inr i)).val = _
      rw [parityEquiv_inr hn i]⟩
    simp only [B, of_apply, hM_apply, J, fromBlocks_apply₂₂, Fin.revPerm_apply]
    rw [columnSign_rev, show e (.inr j.rev) = (e (.inr j)).rev from parityEquiv_rev_inr hn j,
      hLrev, hi.neg_one_pow]
    congr 2
    ring
  have he : Fintype.card ε + 1 = 2 ^ (r + 1) := by simp [ε, pow_succ]; omega
  have ho : Fintype.card ο + 1 = Fintype.card ε := by simp [ο, ε]
  have hi : Function.Involutive (Fin.revPerm : Equiv.Perm ο) := Fin.rev_rev
  have hperm : (Matrix.of fun i j => J i j + 2 * B i j).permanent = M.permanent := by
    rw [← hM, permanent_submatrix_equiv]
  obtain ⟨hnez, hc, hv⟩ := permanent_parity r he ho u B Fin.revPerm hi oddIndex_rev_ne hB
  refine ⟨M, s, fun j => columnSign_natAbs m (e.symm j), ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hL, ← hN]
    simp only [M, of_apply]
    rw [mul_assoc, ← mul_assoc (s j), columnSign_sq, one_mul]
  · rw [← hperm]
    exact hnez
  · simpa only [← ha, ← hb, ε, ο, Fintype.card_fin, ← hperm] using hc
  · simpa only [padicValInt, ← ha, ← hb, ε, ο, Fintype.card_fin, ← hperm] using hv

private theorem sum_choose_three (n : ℕ) :
    (∑ k ∈ Finset.range n, padicValNat 2 ((k+3).choose 3)) + n + 1 =
      padicValNat 2 (Nat.factorial n) + padicValNat 2 (Nat.factorial (n+1)) + padicValNat 2 (Nat.factorial (n+2)) := by
  induction n with
  | zero => simp [show Nat.factorial 2 = 2 by decide]
  | succ n ih =>
    have h := congrArg (padicValNat 2)
      (Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ n+3))
    rw [padicValNat.mul (Nat.mul_ne_zero (Nat.choose_ne_zero (by omega))
      (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      padicValNat.mul (Nat.choose_ne_zero (by omega)) (Nat.factorial_ne_zero _),
      Nat.add_sub_cancel, show padicValNat 2 (Nat.factorial 3) = 1 by
        simpa [show Nat.factorial 2 = 2 by decide, padicValNat_self] using
          padicValNat_factorial_mul_add (p := 2) 1 (by decide : 1 < 2)] at h
    rw [Finset.sum_range_succ]
    change _ + (n+1) + 1 = padicValNat 2 (Nat.factorial (n+1)) + padicValNat 2 (Nat.factorial (n+2)) + padicValNat 2 (Nat.factorial (n+3))
    omega

private theorem odd_tail (q : ℕ) :
    padicValNat 2 (Nat.factorial (2*q+1)) = padicValNat 2 (Nat.factorial (2*q)) :=
  padicValNat_factorial_mul_add (p := 2) q (by decide : 1 < 2)

private theorem odd_even (q : ℕ) (hq : 1 ≤ q) :
    padicValNat 2 (Nat.factorial (2*q-1)) = padicValNat 2 (Nat.factorial (2*q-2)) := by
  have h := odd_tail (q-1)
  rw [show 2*(q-1)+1 = 2*q-1 by omega, show 2*(q-1) = 2*q-2 by omega] at h
  exact h

private theorem gap (q : ℕ) (hq : 1 ≤ q) :
    padicValNat 2 (Nat.factorial (4*q-2)) = padicValNat 2 (Nat.factorial (4*q-3)) + 1 := by
  have a := padicValNat_factorial_mul (p := 2) (2*q-1)
  have b := padicValNat_factorial_mul (p := 2) (2*q-2)
  have c := odd_even (2*q-1) (by omega)
  have d := odd_even q hq
  change padicValNat 2 (Nat.factorial _) = padicValNat 2 (Nat.factorial _) + _ at a b
  rw [show 2*(2*q-1) = 4*q-2 by omega] at a
  rw [show 2*(2*q-2) = 4*q-4 by omega] at b
  rw [show 2*(2*q-1)-1 = 4*q-3 by omega,
    show 2*(2*q-1)-2 = 4*q-4 by omega] at c
  omega

private theorem mersenne_factorial (h : ℕ) :
    padicValNat 2 (Nat.factorial (2^h-1)) + h = 2^h-1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have p : 0 < 2^h := by positivity
    have a := odd_tail (2^h-1)
    have b := padicValNat_factorial_mul (p := 2) (2^h-1)
    change padicValNat 2 (Nat.factorial _) = padicValNat 2 (Nat.factorial _) + _ at b
    rw [pow_succ]
    rw [show 2*(2^h-1)+1 = 2^h*2-1 by omega] at a
    omega

/-- Closed form for the sum of the original row valuations, minus the
one power saved on each odd row, plus the two baseline factorial valuations. -/
theorem row_and_baseline {h : ℕ} (hh : 3 ≤ h) :
    (∑ k ∈ Finset.range (2^h-3), padicValNat 2 ((2^h-4).choose k)) -
      (2^(h-1)-2) + padicValNat 2 (2^(h-1)-1).factorial +
      padicValNat 2 (2^(h-1)-2).factorial =
      5 * (2^(h-1)-h) := by
  have hrow (k : ℕ) (hk : k ≤ 2^h-4) := mersenne_choose_valuation hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hh
  let t := 2^r
  have ht : 0 < t := by dsimp [t]; positivity
  have p : 2^(3+r) = 8*t := by rw [pow_add]; rfl
  have p' : 2^(3+r-1) = 4*t := by
    rw [show 3+r-1 = 2+r by omega, pow_add]; rfl
  rw [p] at hrow
  rw [p, p']
  have s := sum_choose_three (8*t-3)
  rw [show 8*t-3+1 = 8*t-2 by omega, show 8*t-3+2 = 8*t-1 by omega] at s
  have a := mersenne_factorial (3+r)
  have b := mersenne_factorial (2+r)
  rw [p] at a
  rw [show 2^(2+r) = 4*t by rw [pow_add]; rfl] at b
  have c := gap (2*t) (by omega)
  have d := odd_even (4*t) (by omega)
  have e := odd_even (2*t) (by omega)
  rw [show 4*(2*t) = 8*t by omega] at c
  rw [show 2*(4*t) = 8*t by omega] at d
  rw [show 2*(2*t) = 4*t by omega] at e
  rw [Finset.sum_congr rfl (fun k hk => hrow k (by
    have := Finset.mem_range.mp hk; omega))]
  omega

private theorem sum_low_bits (n : ℕ) :
    ∑ i ∈ Finset.range n, i % 2 = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; omega

/-- Odd indices remove exactly one factor of two per row from the binomial
valuations. Lucas's theorem ensures each such row has one to spare. -/
theorem sum_row_exponents {N : ℕ} (he : N % 2 = 0) :
    (∑ i ∈ Finset.range (N+1), (padicValNat 2 (N.choose i) - i % 2)) =
    (∑ i ∈ Finset.range (N+1), padicValNat 2 (N.choose i)) - (N+1)/2 := by
  have h (i : ℕ) (hi : i ∈ Finset.range (N+1)) : i % 2 ≤ padicValNat 2 (N.choose i) := by
    by_cases hodd : i % 2 = 1
    · have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := N) (k := i)
      rw [he, hodd] at hl
      have hd : 2 ∣ N.choose i := by simpa [Nat.modEq_zero_iff_dvd] using hl
      have hn : i ≤ N := by have := Finset.mem_range.mp hi; omega
      rw [hodd]
      apply (padicValNat_dvd_iff_le (Nat.choose_ne_zero hn)).mp
      simpa using hd
    · omega
  have hs := Finset.sum_congr rfl (fun i hi => Nat.sub_add_cancel (h i hi))
  rw [Finset.sum_add_distrib, sum_low_bits] at hs
  omega

/-- Pull row powers of two and column signs out of the permanent. -/
theorem natAbs_permanent_scaled {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) (w : ι → ℕ) (s : ι → ℤ) (hs : ∀ j, (s j).natAbs = 1)
    (hAB : ∀ i j, A i j = 2 ^ w i * s j * B i j) :
    A.permanent.natAbs = 2 ^ (∑ i, w i) * B.permanent.natAbs := by
  classical
  have hc : A.permanent = ((2 : ℤ) ^ (∑ i, w i) * ∏ j, s j) * B.permanent := by
    rw [Matrix.permanent, Matrix.permanent, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp_rw [hAB, Finset.prod_mul_distrib]
    have he := Fintype.prod_equiv σ (fun i => (2 : ℤ) ^ w (σ i))
      (fun i => (2 : ℤ) ^ w i) (fun _ => rfl)
    rw [← Finset.prod_pow_eq_pow_sum, he]
  rw [hc, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
  have hu : (∏ j, s j).natAbs = 1 := by
    change Int.natAbsHom (∏ j, s j) = 1
    rw [map_prod]
    simp [show ∀ j, Int.natAbsHom (s j) = 1 from hs]
  simp [hu]

/-- For the Mersenne subfamily the exact normalized baseline gives both
nonvanishing and the closed valuation for the original matrix. -/
theorem valuation_of_normalized {h : ℕ} (hh : 3 ≤ h)
    (A B : Matrix (Fin (2^h-3)) (Fin (2^h-3)) ℤ)
    (s : Fin (2^h-3) → ℤ) (hs : ∀ j, (s j).natAbs = 1)
    (hAB : ∀ i j, A i j =
      2 ^ (padicValNat 2 ((2^h-4).choose i.val) - i.val % 2) * s j * B i j)
    (hb : B.permanent ≠ 0)
    (hv : padicValNat 2 B.permanent.natAbs = padicValNat 2 (2^(h-1)-1).factorial +
      padicValNat 2 (2^(h-1)-2).factorial) :
    A.permanent ≠ 0 ∧ padicValNat 2 A.permanent.natAbs = 5 * (2^(h-1)-h) := by
  have ha := natAbs_permanent_scaled A B _ s hs hAB
  have hb' : B.permanent.natAbs ≠ 0 := by simpa using hb
  constructor
  · intro haz
    rw [haz, Int.natAbs_zero] at ha
    exact (Nat.mul_ne_zero (by positivity) hb') ha.symm
  · rw [ha, padicValNat.mul (by positivity) hb', padicValNat.prime_pow, hv]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => padicValNat 2 (Nat.choose (2^h-4) i) - i%2) (2^h-3)]
    have hp : 2^h = 2^(h-1)*2 := by
      conv_lhs => rw [show h = (h-1)+1 by omega, pow_succ]
    have hp' : 4 ≤ 2^h := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ h)
      omega
    have he : (2^h-4)%2 = 0 := by omega
    have hsum := sum_row_exponents he
    rw [show 2^h-4+1 = 2^h-3 by omega, show (2^h-3)/2 = 2^(h-1)-2 by omega] at hsum
    rw [hsum, ← Nat.add_assoc]
    exact row_and_baseline hh

theorem krawtchouk_mersenne_valuation {h : ℕ} (hh : 3 ≤ h) :
    (krawtchouk (2 ^ h - 3)).permanent ≠ 0 ∧
      padicValNat 2 (krawtchouk (2 ^ h - 3)).permanent.natAbs = 5 * (2 ^ (h - 1) - h) := by
  obtain ⟨M, s, hs, hM, hn, _, hv⟩ := krawtchouk_mersenne_signed_normalization hh
  exact valuation_of_normalized hh _ M s hs hM hn hv

theorem krawtchouk_mersenne_nonzero {h : ℕ} (hh : 3 ≤ h) :
    (krawtchouk (2 ^ h - 3)).permanent ≠ 0 :=
  (krawtchouk_mersenne_valuation hh).1

/-- The orders congruent to one modulo eight above the base case. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 8 = 1 → (krawtchouk n).permanent ≠ 0

/-- The orders congruent to five modulo eight outside the binary-power family. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 5 → (¬ ∃ h : ℕ, 3 ≤ h ∧ n + 3 = 2 ^ h) →
    (krawtchouk n).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1.H2 := by
  intro h1 h2 n hn
  by_cases hone : n = 1
  · subst n
    rw [Matrix.permanent_unique]
    decide
  by_cases h5 : n % 8 = 5
  · by_cases hp : ∃ h : ℕ, 3 ≤ h ∧ n + 3 = 2 ^ h
    · obtain ⟨h, hh, hn⟩ := hp
      have he : n = 2 ^ h - 3 := by omega
      rw [he]
      exact krawtchouk_mersenne_nonzero hh
    · exact h2 n h5 hp
  · exact h1 n (by omega) (by omega)

end OMA.R_oeis_a397445_R1_H2_R1
