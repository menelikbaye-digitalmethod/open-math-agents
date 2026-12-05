import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R41

/-! Lower bound for the exponent of two when three does not divide a unitary perfect number. -/

namespace OMA.FreiBound

open R_Erdos1052_erdos_1052_R1
open R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

def ratio (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

/-- Product of the ratios for the next k integers 6j + 7, 6j + 13, and so on. -/
def bound (j : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => ratio (6 * j + 7) * bound (j + 1) k

theorem ratio_ge_one (q : ℕ) : 1 ≤ ratio q := by
  exact le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / (q : ℚ))

theorem ratio_anti {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : ratio y ≤ ratio x := by
  unfold ratio
  gcongr

theorem bound_ge_one (j k : ℕ) : 1 ≤ bound j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    exact one_le_mul_of_one_le_of_one_le (ratio_ge_one _) (ih _)

theorem ordered_bound (f : ℕ → ℕ) (S : Finset ℕ) (hinj : Set.InjOn f S)
    (hmod : ∀ p ∈ S, f p % 6 = 1) (j k : ℕ)
    (hj : ∀ p ∈ S, 6 * j + 7 ≤ f p) (hk : S.card ≤ k) :
    ∏ p ∈ S, ratio (f p) ≤ bound j k := by
  induction S using Finset.induction_on_min_value f generalizing j k with
  | empty => simpa using bound_ge_one j k
  | insert p S hp hmin ih =>
    have hmem := Finset.mem_insert_self p S
    have hlow := hj p hmem
    rw [Finset.card_insert_of_notMem hp] at hk
    cases k with
    | zero => omega
    | succ k =>
      have hstep : ∀ r ∈ S, 6 * (j + 1) + 7 ≤ f r := by
        intro r hr
        have hle := hmin r hr
        have hr' : r ∈ insert p S := Finset.mem_insert_of_mem hr
        have hne : f p ≠ f r := fun he => hp (hinj hmem hr' he ▸ hr)
        have hm := hmod r hr'
        omega
      rw [Finset.prod_insert hp, bound]
      apply mul_le_mul (ratio_anti (by omega) hlow) _ _ (le_trans zero_le_one (ratio_ge_one _))
      · apply ih (hinj.mono (by exact_mod_cast Finset.subset_insert p S))
          (fun r hr => hmod r (Finset.mem_insert_of_mem hr)) (j + 1) k hstep (by omega)
      · exact Finset.prod_nonneg fun r _ => le_trans zero_le_one (ratio_ge_one _)

set_option maxRecDepth 16000 in
theorem numeric_small : ratio (2^2) * bound 0 10 < 2 := by decide +kernel

set_option maxRecDepth 16000 in
theorem numeric_large : ratio (2^10) * bound 0 49 < 2 := by decide +kernel

theorem power_residue {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (p : ℕ) (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hleft : ¬ 3 ∣ p ^ n.factorization p := fun hd => h3 (hd.trans (Nat.ordProj_dvd n p))
  have hright : ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro hd
    have := dvd_two_mul_of_src h hp hd
    omega
  omega

theorem prod_ratio {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  have hn : 0 < (n : ℚ) := by exact_mod_cast h.2
  have hnum : ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)) = 2 * n := by
    exact_mod_cast prod_eq_two_mul h
  have hden : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = n := by
    exact_mod_cast prod_primeFactors_pow_self h.2.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, ((1 + ((p ^ n.factorization p : ℕ) : ℚ)) /
        ((p ^ n.factorization p : ℕ) : ℚ)) := by
          apply Finset.prod_congr rfl
          intro p hp
          have hpow : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by
            exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
          unfold ratio
          field_simp
          ring
    _ = 2 := by rw [Finset.prod_div_distrib, hnum, hden]; field_simp

theorem odd_bound {n k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n) (hk : padicValNat 2 n + 1 ≤ k) :
    ∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p) ≤ bound 0 k := by
  let S := n.primeFactors.erase 2
  let f := fun p => p ^ n.factorization p
  have hprime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hexp : ∀ p ∈ S, n.factorization p ≠ 0 := by
    intro p hp
    have := fact_pos (Finset.mem_of_mem_erase hp)
    omega
  have hmod : ∀ p ∈ S, f p % 6 = 1 := by
    intro p hp
    have hm := power_residue h h3 p (Finset.mem_of_mem_erase hp)
    have ho := Nat.odd_iff.mp (((hprime p hp).odd_of_ne_two (Finset.ne_of_mem_erase hp)).pow
      (n := n.factorization p))
    change p ^ n.factorization p % 6 = 1
    omega
  refine ordered_bound f S ?_ hmod 0 k ?_ ?_
  · intro p hp q hq he
    exact ((hprime p hp).pow_inj' (hprime q hq) (hexp p hp) (hexp q hq) he).1
  · intro p hp
    have hgt : 1 < f p := one_lt_pow₀ (hprime p hp).one_lt (hexp p hp)
    have := hmod p hp
    omega
  · exact (by simpa only [S, Finset.filter_ne'] using card_odd_primeFactors_le h :
      S.card ≤ padicValNat 2 n + 1).trans hk

end OMA.FreiBound

open OMA.FreiBound OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R41.H1 := by
  intro n h h3
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩
  have hmod := power_residue h h3 2 h2
  rw [fact2_eq] at hmod
  have hpar : padicValNat 2 n % 2 = 0 := by
    by_contra he
    have := pmod_two_odd (q := 2) (by decide) (show padicValNat 2 n % 2 = 1 by omega)
    omega
  refine ⟨Nat.even_iff.mpr hpar, ?_, fun p hp _ => power_residue h h3 p hp⟩
  by_contra hlt
  have hpos := fact_pos h2
  rw [fact2_eq] at hpos
  have hprod := prod_ratio h
  rw [← Finset.mul_prod_erase _ _ h2, fact2_eq] at hprod
  have hbound (m k : ℕ) (hm : m ≤ padicValNat 2 n) (hk : padicValNat 2 n + 1 ≤ k) :
      2 ≤ ratio (2^m) * bound 0 k := by
    rw [← hprod]
    apply mul_le_mul (ratio_anti (by positivity) (Nat.pow_le_pow_right (by decide) hm))
      (odd_bound h h3 hk) _ (le_trans zero_le_one (ratio_ge_one _))
    exact Finset.prod_nonneg fun p _ => le_trans zero_le_one (ratio_ge_one _)
  -- On each interval use its smallest exponent and its largest odd-factor count.
  by_cases hten : padicValNat 2 n < 10
  · exact (not_le_of_gt numeric_small) (hbound 2 10 (by omega) (by omega))
  · exact (not_le_of_gt numeric_large) (hbound 10 49 (by omega) (by omega))
