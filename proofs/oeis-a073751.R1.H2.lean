import OMAReductions.R_oeis_a073751_R1
import Mathlib

namespace A073751H2
open ArithmeticFunction

theorem sig_succ (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (e + 1)) = p * sigma 1 (p ^ e) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
    Finset.mul_sum]
  simp [pow_succ, mul_comm]

theorem sig_strictMono (p : ℕ) (hp : p.Prime) : StrictMono (fun e => sigma 1 (p ^ e)) := by
  apply strictMono_nat_of_lt_succ
  intro e
  simp only [sig_succ p e hp]
  have := hp.one_lt
  nlinarith

theorem rpow_pow (x : ℝ) (hx : 0 ≤ x) (e : ℕ) (s : ℝ) : ((x ^ e : ℝ)) ^ s = (x ^ s) ^ e := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]

/-- Core: a global maximizer `m` gives the two threshold inequalities at its exponent. -/
theorem core (ε : ℝ) (hε : 0 < ε) (m : ℕ) (hm : 1 ≤ m)
    (hmax : ∀ k : ℕ, 1 ≤ k →
      (sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (sigma 1 m : ℝ) / (m : ℝ) ^ (1 + ε))
    (p : ℕ) (hp : p.Prime) :
    1 ≤ ((p : ℝ) ^ (1 + ε) - p) * (sigma 1 (p ^ m.factorization p) : ℝ) ∧
    (1 ≤ m.factorization p →
      ((p : ℝ) ^ (1 + ε) - p) * (sigma 1 (p ^ (m.factorization p - 1)) : ℝ) ≤ 1) := by
  set a := m.factorization p
  set m' := m / p ^ a
  have hm0 : m ≠ 0 := by omega
  have hm' : 0 < m' := Nat.ordCompl_pos p hm0
  have hnd : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp hm0
  have hdec : p ^ a * m' = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : ∀ e, Nat.Coprime (p ^ e) m' := fun e =>
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
  set P : ℝ := (p : ℝ) ^ (1 + ε)
  set M : ℝ := (m' : ℝ) ^ (1 + ε)
  set S : ℕ → ℝ := fun e => (sigma 1 (p ^ e) : ℝ)
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hP : 0 < P := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hM : 0 < M := Real.rpow_pos_of_pos (by exact_mod_cast hm') _
  have hsm' : (0 : ℝ) < sigma 1 m' := by
    have : 0 < sigma 1 m' := by
      rw [sigma_apply]; exact Finset.sum_pos (fun d hd => by
        have := Nat.pos_of_mem_divisors hd; positivity) ⟨1, Nat.one_mem_divisors.mpr hm'.ne'⟩
    exact_mod_cast this
  set K : ℝ := (sigma 1 m' : ℝ) / M
  have hK : 0 < K := div_pos hsm' hM
  have hF : ∀ e, (sigma 1 (p ^ e * m') : ℝ) / ((p ^ e * m' : ℕ) : ℝ) ^ (1 + ε) =
      S e * K / P ^ e := by
    intro e
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop e)]
    push_cast
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), rpow_pow _ hp0]
    simp only [S, K, P, M]
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hcmp : ∀ e, S e * P ^ a ≤ S a * P ^ e := by
    intro e
    have h := hmax (p ^ e * m') (Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm'.ne'))
    rw [← hdec] at h
    rw [hF e, hF a, div_le_div_iff₀ (pow_pos hP _) (pow_pos hP _)] at h
    have h2 : (S e * P ^ a) * K ≤ (S a * P ^ e) * K := by nlinarith
    exact le_of_mul_le_mul_right h2 hK
  have hSs : ∀ e, S (e + 1) = p * S e + 1 := by
    intro e; simp only [S]; rw [sig_succ p e hp]; push_cast; ring
  constructor
  · have h := hcmp (a + 1)
    rw [hSs a, pow_succ] at h
    have hPa : 0 < P ^ a := pow_pos hP _
    have : (p * S a + 1) * P ^ a ≤ (S a * P) * P ^ a := by nlinarith
    have := le_of_mul_le_mul_right this hPa
    show 1 ≤ (P - p) * S a
    nlinarith
  · intro ha
    have h := hcmp (a - 1)
    have hP' : P ^ a = P ^ (a - 1) * P := by rw [← pow_succ]; congr 1; omega
    have hS' : S a = p * S (a - 1) + 1 := by rw [← hSs]; congr 1; omega
    rw [hP', hS'] at h
    have hPa : 0 < P ^ (a - 1) := pow_pos hP _
    have : (S (a - 1) * P) * P ^ (a - 1) ≤ (p * S (a - 1) + 1) * P ^ (a - 1) := by nlinarith
    have := le_of_mul_le_mul_right this hPa
    show (P - p) * S (a - 1) ≤ 1
    nlinarith

end A073751H2

open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a073751_R1.H2 := by
  intro ε hε m n hm hn hmax p hp
  have hmaxm : ∀ k : ℕ, 1 ≤ k →
      (sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (sigma 1 m : ℝ) / (m : ℝ) ^ (1 + ε) :=
    fun k hk => (hmax k hk).1
  have hmaxn : ∀ k : ℕ, 1 ≤ k →
      (sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε) :=
    fun k hk => (hmax k hk).2
  obtain ⟨m1, m2⟩ := A073751H2.core ε hε m hm hmaxm p hp
  obtain ⟨n1, n2⟩ := A073751H2.core ε hε n hn hmaxn p hp
  set a := m.factorization p
  set b := n.factorization p
  set c : ℝ := (p : ℝ) ^ (1 + ε) - p
  have hc : 0 < c := by
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have : (p : ℝ) ^ (1 : ℝ) < (p : ℝ) ^ (1 + ε) := Real.rpow_lt_rpow_of_exponent_lt h1 (by linarith)
    simp only [Real.rpow_one] at this
    simp only [c]; linarith
  have hmono := A073751H2.sig_strictMono p hp
  have lt_of : ∀ x y : ℕ, x < y → c * (sigma 1 (p ^ x) : ℝ) < c * (sigma 1 (p ^ y) : ℝ) := by
    intro x y hxy
    have : (sigma 1 (p ^ x) : ℝ) < (sigma 1 (p ^ y) : ℝ) := by exact_mod_cast hmono hxy
    exact mul_lt_mul_of_pos_left this hc
  have le_of : ∀ x y : ℕ, x ≤ y → c * (sigma 1 (p ^ x) : ℝ) ≤ c * (sigma 1 (p ^ y) : ℝ) := by
    intro x y hxy
    have : (sigma 1 (p ^ x) : ℝ) ≤ (sigma 1 (p ^ y) : ℝ) := by exact_mod_cast hmono.monotone hxy
    exact mul_le_mul_of_nonneg_left this hc.le
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push_neg at h
    have := lt_of b (a - 1) (by omega)
    have := m2 (by omega)
    linarith
  · by_contra h
    push_neg at h
    have := lt_of a (b - 1) (by omega)
    have := n2 (by omega)
    linarith
  · intro hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine ⟨a, le_antisymm ?_ m1⟩
      have := le_of a (b - 1) (by omega)
      have := n2 (by omega)
      linarith
    · refine ⟨b, le_antisymm ?_ n1⟩
      have := le_of b (a - 1) (by omega)
      have := m2 (by omega)
      linarith
