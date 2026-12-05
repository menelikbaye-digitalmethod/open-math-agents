import OMAStatements.S_oeis_a185351
import Mathlib

/-!
Reduction oeis-a185351.R1 of A185351 (every sum of distinct perfect numbers is even).

Credit: @loopstudioapp

The statement says there is no odd perfect number. Touchard's residue argument is proved here.
Pair each divisor d of n with n / d. If n is 3 mod 4 (or 2 mod 3), then n is not a square, and
every pair sums to a multiple of 4 (or of 3). So sigma(n) = 2n would be divisible by 4 (or by 3),
which is impossible for odd n (or for n coprime to 3). If 3 divides n exactly once, then
sigma(3) = 4 divides sigma(n) = 2n, which is again impossible for odd n. So an odd perfect
number is 1 mod 12 or 9 mod 36. These two classes are the open steps H1 and H2.
-/

namespace OMA.R_oeis_a185351_R1

open OMA.S_oeis_a185351

/-- No odd perfect number is 1 mod 12. -/
def H1 : Prop := ∀ n : ℕ, IsPerfect n → Odd n → n % 12 = 1 → False

/-- No odd perfect number is 9 mod 36. -/
def H2 : Prop := ∀ n : ℕ, IsPerfect n → Odd n → n % 36 = 9 → False

lemma pair_dvd (n q : ℕ) (hn : 0 < n) (hq : ∀ d e : ℕ, d * e = n → q ∣ d + e)
    (hns : ∀ d : ℕ, d * d ≠ n) : q ∣ (Nat.divisors n).sum id := by
  classical
  have hsplit : (Nat.divisors n).sum id =
      ((Nat.divisors n).filter (fun d => d * d < n)).sum id +
      ((Nat.divisors n).filter (fun d => ¬ d * d < n)).sum id :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hbij : ((Nat.divisors n).filter (fun d => ¬ d * d < n)).sum id =
      ((Nat.divisors n).filter (fun d => d * d < n)).sum (fun d => n / d) := by
    symm
    apply Finset.sum_nbij' (fun d => n / d) (fun d => n / d)
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
      refine ⟨⟨Nat.div_dvd_of_dvd hdn, hn.ne'⟩, ?_⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
      have hde : d * (n / d) = n := Nat.mul_div_cancel' hdn
      intro h
      have : n / d ≤ d := by
        by_contra hc
        push_neg at hc
        have : d * d < d * (n / d) := Nat.mul_lt_mul_of_pos_left hc hd0
        have h2 : n / d * (n / d) < n := h
        nlinarith
      nlinarith
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
      refine ⟨⟨Nat.div_dvd_of_dvd hdn, hn.ne'⟩, ?_⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
      have hde : d * (n / d) = n := Nat.mul_div_cancel' hdn
      push_neg at hlt
      have hne : d * d ≠ n := hns d
      have hlt' : n < d * d := lt_of_le_of_ne hlt (Ne.symm hne)
      have : n / d < d := by
        by_contra hc
        push_neg at hc
        have : d * d ≤ d * (n / d) := Nat.mul_le_mul_left d hc
        omega
      have : n / d * (n / d) < d * (n / d) := Nat.mul_lt_mul_of_pos_right this
        (Nat.pos_of_ne_zero (by intro h0; rw [h0] at hde; omega))
      omega
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hn.ne'
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hn.ne'
    · intro d hd; rfl
  rw [hsplit, hbij, ← Finset.sum_add_distrib]
  apply Finset.dvd_sum
  intro d hd
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  exact hq d (n / d) (Nat.mul_div_cancel' hd.1.1)

lemma not_three_mod_four (n : ℕ) (hp : IsPerfect n) (ho : Odd n) : n % 4 ≠ 3 := by
  intro h3
  have hdvd : 4 ∣ (Nat.divisors n).sum id := by
    apply pair_dvd n 4 hp.1
    · intro d e hde
      subst hde
      have h := h3
      rw [Nat.mul_mod] at h
      have hd := Nat.mod_lt d (show 0 < 4 by norm_num)
      have he := Nat.mod_lt e (show 0 < 4 by norm_num)
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      interval_cases (d % 4) <;> interval_cases (e % 4) <;> simp_all
    · intro d hd
      have h := h3
      rw [← hd, Nat.mul_mod] at h
      have hd4 := Nat.mod_lt d (show 0 < 4 by norm_num)
      interval_cases (d % 4) <;> simp_all
  rw [hp.2] at hdvd
  obtain ⟨k, hk⟩ := ho
  omega

lemma not_two_mod_three (n : ℕ) (hp : IsPerfect n) : n % 3 ≠ 2 := by
  intro h2
  have hdvd : 3 ∣ (Nat.divisors n).sum id := by
    apply pair_dvd n 3 hp.1
    · intro d e hde
      subst hde
      have h := h2
      rw [Nat.mul_mod] at h
      have hd := Nat.mod_lt d (show 0 < 3 by norm_num)
      have he := Nat.mod_lt e (show 0 < 3 by norm_num)
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      interval_cases (d % 3) <;> interval_cases (e % 3) <;> simp_all
    · intro d hd
      have h := h2
      rw [← hd, Nat.mul_mod] at h
      have hd3 := Nat.mod_lt d (show 0 < 3 by norm_num)
      interval_cases (d % 3) <;> simp_all
  rw [hp.2] at hdvd
  omega

lemma sigma_eq (n : ℕ) : (Nat.divisors n).sum id = ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]; rfl

lemma nine_dvd (n : ℕ) (hp : IsPerfect n) (ho : Odd n) (h3 : 3 ∣ n) : 9 ∣ n := by
  by_contra h9
  obtain ⟨m, rfl⟩ := h3
  have hm : ¬ 3 ∣ m := by
    rintro ⟨k, rfl⟩; exact h9 ⟨k, by ring⟩
  have hcop : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm
  have hmul := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  have h3s : ArithmeticFunction.sigma 1 3 = 4 := by
    rw [ArithmeticFunction.sigma_one_apply]; decide
  have h2 := hp.2
  rw [sigma_eq, hmul, h3s] at h2
  obtain ⟨k, hk⟩ := ho
  omega

lemma odd_perfect_res (n : ℕ) (hp : IsPerfect n) (ho : Odd n) : n % 12 = 1 ∨ n % 36 = 9 := by
  have h4 := not_three_mod_four n hp ho
  have h3 := not_two_mod_three n hp
  have hodd : n % 2 = 1 := Nat.odd_iff.mp ho
  rcases Nat.lt_or_ge (n % 3) 1 with h | h
  · have h9 := nine_dvd n hp ho (Nat.dvd_of_mod_eq_zero (by omega))
    right; omega
  · left; omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a185351.main := by
  intro h1 h2 n hn
  obtain ⟨s, hs, rfl⟩ := hn
  apply Finset.even_sum
  intro m hm
  by_contra hne
  have ho : Odd m := Nat.not_even_iff_odd.mp hne
  rcases odd_perfect_res m (hs m hm) ho with h | h
  · exact h1 m (hs m hm) ho h
  · exact h2 m (hs m hm) ho h

end OMA.R_oeis_a185351_R1
