import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1
import Mathlib

/-!
Linear 2-adic budget. The right side `2 * (2 ^ a * c) * ∏ p ∈ S, p` has 2-adic valuation exactly `a + 1`, since `c`
and every member of `S` are odd. On the left, every odd prime `p` of `c` gives an even factor `1 + p ^ e`, every
member of `S` gives an even factor `1 + p`, and the `L` distinct chain primes `f 0 > ... > f (L - 1)` give factors
divisible by `32`. So `2 ^ (c.primeFactors.card + 4 * L + S.card)` divides `2 ^ (a + 1)` times an odd number.
-/

namespace OMA.P_Erdos1052_R2_H2_R3_H2_R3_H2_R2_H2_R1_H1

/-- Steps that strictly decrease give a strictly decreasing chain. -/
theorem chain_lt (L : ℕ) (f : ℕ → ℕ) (hdec : ∀ i < L, f (i + 1) < f i) :
    ∀ i j, i < j → j ≤ L → f j < f i := by
  intro i j hij hjL
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact (hdec j (by omega)).trans (ih h (by omega))
    · subst h
      exact hdec i (by omega)

/-- Each odd prime of `c` gives a factor `2` of the unitary divisor sum. -/
theorem pow_dvd_A (a c : ℕ) (hc : Odd c) :
    2 ^ c.primeFactors.card ∣
      ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact absurd hc (by decide)
  have hb0 : 2 ^ a * c ≠ 0 := by positivity
  have hsub : c.primeFactors ⊆ (2 ^ a * c).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left c (2 ^ a)) hb0
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have e : (2 : ℕ) ^ c.primeFactors.card = ∏ _p ∈ c.primeFactors, 2 := (Finset.prod_const 2).symm
  rw [e]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have hpodd : Odd p := hc.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  rw [← even_iff_two_dvd]
  exact odd_one.add_odd hpodd.pow

/-- The chain primes give `32` each and the other primes of `S` give `2` each. -/
theorem pow_dvd_B (L : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hf : ∀ i ≤ L, f i ∈ S) (h32 : ∀ i < L, 32 ∣ 1 + f i) (hdec : ∀ i < L, f (i + 1) < f i) :
    2 ^ (4 * L + S.card) ∣ ∏ p ∈ S, (1 + p) := by
  classical
  set T := (Finset.range L).image f with hT
  have hTS : T ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hf i (by rw [Finset.mem_range] at hi; omega)
  have hTcard : T.card = L := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd hij (chain_lt L f hdec i j h hj.le).ne'
    · exact absurd hij (chain_lt L f hdec j i h hi.le).ne
  have hg : ∀ p ∈ S, (if p ∈ T then 32 else 2) ∣ 1 + p := by
    intro p hp
    split_ifs with h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact h32 i (by simpa using hi)
    · have hodd : Odd p := (hS p hp).1.odd_of_ne_two (by have := (hS p hp).2; omega)
      rw [← even_iff_two_dvd]
      exact odd_one.add_odd hodd
  have hprod := Finset.prod_dvd_prod_of_dvd _ _ hg
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const] at hprod
  have hfil : S.filter (fun p => p ∈ T) = T := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hTS h, h⟩⟩
  rw [hfil, hTcard] at hprod
  have hcard := Finset.card_filter_add_card_filter_not (s := S) (fun p => p ∈ T)
  rw [hfil, hTcard] at hcard
  have e : 2 ^ (4 * L + S.card) = 32 ^ L * 2 ^ (S.filter (fun p => p ∉ T)).card := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [e]
  exact hprod

theorem budget : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1.H1 := by
  intro c a L S f hc ha hS hbal hf h32 hdec
  have hdvd := mul_dvd_mul (pow_dvd_A a c hc) (pow_dvd_B L S f hS hf h32 hdec)
  rw [hbal, ← pow_add,
    show 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by ring] at hdvd
  have hodd : Odd (c * ∏ p ∈ S, p) := by
    refine hc.mul (Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one ?_)
    intro p hp
    exact (hS p hp).1.odd_of_ne_two (by have := (hS p hp).2; omega)
  have hcop : Nat.Coprime (2 ^ (c.primeFactors.card + (4 * L + S.card))) (c * ∏ p ∈ S, p) :=
    (Nat.coprime_two_left.mpr hodd).pow_left _
  have h2 := hcop.dvd_of_dvd_mul_right hdvd
  rw [Nat.pow_dvd_pow_iff_le_right (by norm_num)] at h2
  omega

end OMA.P_Erdos1052_R2_H2_R3_H2_R3_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1.H1 :=
  OMA.P_Erdos1052_R2_H2_R3_H2_R3_H2_R2_H2_R1_H1.budget
