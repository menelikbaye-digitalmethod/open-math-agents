import OMAReductions.R_OeisA2426_conjecture_R1
import Mathlib

/-! Credit: @pRizz

A digit congruence and ternary sieve for central trinomial coefficients.

The central coefficient calculation adapts the merged prime-direction proof
by @marcusbuffett in the open-math-agents project.
-/

namespace OMA.R_OeisA2426_conjecture_R1_H2_R3

open Polynomial Finset OeisA2426

private lemma central_coeff (R : Type*) [CommSemiring R] (n : ℕ) :
    ((1 + X + X^2 : R[X])^n).coeff n = (a n : R) := by
  have expandTwo (j : ℕ) : (1 + X^2 : R[X])^j = expand R 2 ((1 + X)^j) := by simp
  rw [show (1 + X + X^2 : R[X]) = (1 + X^2) + X by ring, add_pow, finsetSum_coeff]
  simp only [coeff_mul_natCast, coeff_mul_X_pow', Nat.sub_le, if_true]
  calc
    _ = ∑ j ∈ (range (n+1)).filter (fun j => 2 ∣ j),
          (j.choose (j/2) : R) * n.choose j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j hj
      have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.sub_sub_self hjn, expandTwo, coeff_expand (by decide), coeff_one_add_X_pow]
      split_ifs <;> simp
    _ = _ := by
      unfold a
      push_cast
      refine sum_bij' (fun j _ => j/2) (fun k _ => 2*k) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have h := mem_range.mp (mem_filter.mp hj).1
        exact mem_range.mpr (by omega)
      · intro k hk
        have h := mem_range.mp hk
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_right _ _⟩
      · intro j hj
        exact Nat.mul_div_cancel' (mem_filter.mp hj).2
      · intro k _
        omega
      · intro j hj
        rw [Nat.mul_div_cancel' (mem_filter.mp hj).2, mul_comm]

/-- A Lucas congruence for one base-p digit of a central trinomial coefficient. -/
theorem central_digit_mod {p m r : ℕ} (hp : p.Prime) (hr : r < p) :
    a (p*m+r) ≡ a m * a r [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let F : (ZMod p)[X] := 1 + X + X^2
  have hdF : F.natDegree ≤ 2 := by
    dsimp [F]
    compute_degree
  have hd : (F ^ r).natDegree ≤ 2*r := by
    exact (natDegree_pow_le_of_le r hdF).trans_eq (mul_comm r 2)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, ← central_coeff (ZMod p), ← central_coeff (ZMod p),
    ← central_coeff (ZMod p)]
  change (F^(p*m+r)).coeff (p*m+r) = (F^m).coeff m * (F^r).coeff r
  rw [pow_add, pow_mul, ← ZMod.expand_card F, ← map_pow, Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (p*m, r)]
  · rw [coeff_expand_mul' hp.pos]
  · rintro ⟨j,k⟩ hs hne
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hs
    by_cases hj : p ∣ j
    · by_cases hk : k ≤ 2*r
      · have hj0 := Nat.modEq_zero_iff_dvd.mpr hj
        have hright : j+k ≡ r [MOD p] := by
          rw [hsum]
          exact Nat.ModEq.modulus_mul_add
        have hkr : k % p = r := by
          have h := (hj0.add_right k).symm.trans hright
          simpa only [Nat.zero_add, Nat.ModEq, Nat.mod_eq_of_lt hr] using h
        have hkeq : k = r := by
          by_cases hl : k < p
          · simpa only [Nat.mod_eq_of_lt hl] using hkr
          · have hh : k-p < p := by omega
            rw [Nat.mod_eq_sub_mod (by omega : p ≤ k), Nat.mod_eq_of_lt hh] at hkr
            omega
        exact (hne (Prod.ext (by omega) hkeq)).elim
      · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hk)), mul_zero]
    · rw [coeff_expand hp.pos, if_neg hj, zero_mul]
  · exact fun h => (h (HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

/-- The residues multiply over all base-p digits. -/
theorem digit_product_mod {p n : ℕ} (hp : p.Prime) :
    a n ≡ ((Nat.digits p n).map a).prod [MOD p] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [a_0]
      exact Nat.ModEq.refl _
    have hq : n/p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
    have hre : p*(n/p)+n%p = n := by
      simpa only [add_comm] using Nat.mod_add_div n p
    have hnmod := central_digit_mod (m := n/p) hp (Nat.mod_lt n hp.pos)
    rw [hre] at hnmod
    rw [Nat.digits_eq_cons_digits_div hp.one_lt hn, List.map_cons, List.prod_cons, mul_comm]
    exact hnmod.trans ((ih _ hq).mul_right _)

/-- The residue is zero if a ternary digit is two, and one otherwise. -/
theorem ternary_residue (n : ℕ) :
    a n % 3 = if 2 ∈ Nat.digits 3 n then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [a_0]
    have hl : n/3 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    let r := n % 3
    have hr : r < 3 := Nat.mod_lt _ (by decide)
    have heq : 3*(n/3)+r = n := by dsimp only [r]; omega
    have h := central_digit_mod (m := n/3) Nat.prime_three hr
    rw [heq] at h
    change a n % 3 = (a (n/3) * a r) % 3 at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    change a n % 3 = if 2 ∈ r :: Nat.digits 3 (n/3) then 0 else 1
    rw [h]
    by_cases h2 : r = 2
    · rw [h2, a_2]
      simp
    · have hor : r = 0 ∨ r = 1 := by omega
      have h1 : a r = 1 := by
        rcases hor with h0 | h1
        · rw [h0, a_0]
        · rw [h1, a_1]
      rw [h1, mul_one, ih _ hl]
      simp [Ne.symm h2]

/-- A multiple of three with a ternary digit two cannot pass the proposed
central-trinomial primality test. -/
theorem excluded_by_ternary_two {n : ℕ} (h3 : 3 ∣ n) (h2 : 2 ∈ Nat.digits 3 n) :
    ¬ a n ≡ 1 [MOD n^2] := by
  intro h
  have hc := h.of_dvd (h3.trans (dvd_pow_self n (by decide : (2:ℕ) ≠ 0)))
  change a n % 3 = 1 at hc
  rw [ternary_residue n, if_pos h2] at hc
  omega

private theorem necessary_digits {n : ℕ} (h : a n ≡ 1 [MOD n^2])
    (p : ℕ) (hp : p.Prime) (hd : p ∣ n) :
    ((Nat.digits p n).map a).prod ≡ 1 [MOD p] :=
  (digit_product_mod hp).symm.trans (h.of_dvd (hd.trans (dvd_pow_self n (by decide))))

/-- Multiples of three passing the ternary and other prime-digit tests. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → ¬ n.Prime → 3 ∣ n → 2 ∉ Nat.digits 3 n →
    (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod ≡ 1 [MOD p]) →
    ¬ a n ≡ 1 [MOD n^2]

/-- Other composites passing the prime-digit tests. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → ¬ n.Prime → ¬ 3 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod ≡ 1 [MOD p]) →
    ¬ a n ≡ 1 [MOD n^2]

theorem main : H1 → H2 → OMA.R_OeisA2426_conjecture_R1.H2 := by
  intro h1 h2 n hn hc h
  have hdigits := necessary_digits h
  by_cases h3 : 3 ∣ n
  · have hn2 : 2 ∉ Nat.digits 3 n := fun h2' => excluded_by_ternary_two h3 h2' h
    exact h1 n hn hc h3 hn2 hdigits h
  · exact h2 n hn hc h3 hdigits h

end OMA.R_OeisA2426_conjecture_R1_H2_R3
