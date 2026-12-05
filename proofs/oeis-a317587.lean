import OMAStatements.S_oeis_a317587
import Mathlib

/-!
# OEIS A317587: disproof of the next-prime conjecture

AI-assisted (Claude). Credit: @timlantin

This refutes Thomas Ordowski's 2018 conjecture recorded in OEIS A317587 (if p is prime and a(p) is
odd, then a(p) is the next prime after p). The counterexample was found by our computer search on
2026-11-29:

  p = 198139 is prime and a(p) = 198151 = 19 * 10429, which is odd and composite.

Proof outline. Write N = p - 1 = 198138 and S(m) = sum_{k=1}^{N} k^(m-1).
* If d divides m, then S(m) mod d only depends on the residues k mod d, so it equals
  ((N+1)/d) * (sum over one full period) + (sum over the first (N+1) mod d residues), mod d.
  This is the computable function `chk`, which uses square-and-multiply powers (`pm`) and a
  balanced binary summation (`sumB`), and is evaluated by the kernel.
* For m = 198140, ..., 198150 the congruence S(m) = N (mod m) already fails modulo a small
  divisor d of m (d = 4, 3, 2, 11, 9, 5, 2, 3, 4, 7, 2).
* For m = 198151 it holds modulo 19 and modulo 10429, hence modulo 198151.
So the infimum defining a(198139) is 198151, which is odd and not prime.
-/

namespace OMA.P317587

/-- `pm d k f e` is `k ^ e % d` by repeated squaring, valid when `e < 2 ^ f`. -/
def pm (d k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % d
  | f + 1, e => (pm d k f (e / 2)) ^ 2 * k ^ (e % 2) % d

theorem pm_eq (d k : ℕ) : ∀ f e : ℕ, e < 2 ^ f → pm d k f e = k ^ e % d
  | 0, e, h => by
      have h0 : e = 0 := by simpa using h
      subst h0
      simp [pm]
  | f + 1, e, h => by
      have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
      have h3 : k ^ e = (k ^ (e / 2)) ^ 2 * k ^ (e % 2) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [pm, pm_eq d k f _ h2, h3]
      exact ((Nat.mod_modEq _ d).pow 2).mul_right _

/-- Sum of `pm d i 18 e` over `i` in `[lo, lo + 2 ^ f)` with `i < n`. -/
def sumB (d e n : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if lo < n then pm d lo 18 e else 0
  | f + 1, lo => sumB d e n f lo + sumB d e n f (lo + 2 ^ f)

theorem sumB_eq (d e n : ℕ) : ∀ f lo : ℕ, sumB d e n f lo =
    ∑ i ∈ Finset.range (2 ^ f), (if lo + i < n then pm d (lo + i) 18 e else 0)
  | 0, lo => by simp [sumB]
  | f + 1, lo => by
      rw [sumB, sumB_eq d e n f lo, sumB_eq d e n f (lo + 2 ^ f), pow_succ, mul_two,
        Finset.sum_range_add]
      simp only [add_assoc]

theorem sumB_range (d e n F : ℕ) (hn : n ≤ 2 ^ F) :
    sumB d e n F 0 = ∑ i ∈ Finset.range n, pm d i 18 e := by
  rw [sumB_eq]
  simp only [zero_add]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_periodic (g : ℕ → ℕ) (d : ℕ) : ∀ q r : ℕ,
    ∑ k ∈ Finset.range (q * d + r), g (k % d) =
      q * ∑ k ∈ Finset.range d, g (k % d) + ∑ k ∈ Finset.range r, g (k % d)
  | 0, r => by simp
  | q + 1, r => by
      rw [show (q + 1) * d + r = d + (q * d + r) by ring, Finset.sum_range_add]
      simp only [Nat.add_mod_left]
      rw [sum_periodic g d q r]
      ring

/-- The value of `(∑ k ∈ Icc 1 N, k ^ e) % d`, computed from one period of residues. -/
def chk (F d e N : ℕ) : ℕ :=
  ((N + 1) / d * sumB d e d F 0 + sumB d e ((N + 1) % d) F 0) % d

theorem key (F d e N : ℕ) (hd : 0 < d) (hF : d ≤ 2 ^ F) (he0 : e ≠ 0) (he : e < 2 ^ 18) :
    (∑ k ∈ Finset.Icc 1 N, k ^ e) % d = chk F d e N := by
  have hI : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have h1 : ∑ k ∈ Finset.Icc 1 N, k ^ e = ∑ k ∈ Finset.range (N + 1), k ^ e := by
    rw [hI, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ', zero_pow he0, add_zero,
      Nat.add_sub_cancel]
    exact Finset.sum_congr rfl (fun k _ => by rw [add_comm])
  have h2 : ∀ k : ℕ, k ^ e % d = pm d (k % d) 18 e := fun k =>
    (Nat.pow_mod k e d).trans (pm_eq d (k % d) 18 e he).symm
  have h3 := sum_periodic (fun r => pm d r 18 e) d ((N + 1) / d) ((N + 1) % d)
  rw [Nat.div_add_mod'] at h3
  have h4 : ∀ n : ℕ, n ≤ d →
      ∑ k ∈ Finset.range n, pm d (k % d) 18 e = sumB d e n F 0 := fun n hn => by
    rw [sumB_range d e n F (hn.trans hF)]
    exact Finset.sum_congr rfl (fun k hk => by
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hn)])
  simp only [h4 d le_rfl, h4 _ (Nat.mod_lt _ hd).le] at h3
  rw [h1, Finset.sum_nat_mod]
  simp only [h2]
  rw [h3]
  rfl

theorem not_cong (F d n m : ℕ)
    (h : (∑ k ∈ Finset.Icc 1 (n - 1), k ^ (m - 1)) ≡ n - 1 [MOD m])
    (hdm : d ∣ m := by norm_num) (hd : 0 < d := by norm_num) (hF : d ≤ 2 ^ F := by norm_num)
    (hm0 : m - 1 ≠ 0 := by norm_num) (hm : m - 1 < 2 ^ 18 := by norm_num)
    (hne : chk F d (m - 1) (n - 1) ≠ (n - 1) % d := by decide +kernel) : False := by
  have h' := Nat.ModEq.of_dvd hdm h
  unfold Nat.ModEq at h'
  rw [key F d (m - 1) (n - 1) hd hF hm0 hm] at h'
  exact hne h'

theorem cong_dvd (F d n m : ℕ) (hd : 0 < d := by norm_num) (hF : d ≤ 2 ^ F := by norm_num)
    (hm0 : m - 1 ≠ 0 := by norm_num) (hm : m - 1 < 2 ^ 18 := by norm_num)
    (heq : chk F d (m - 1) (n - 1) = (n - 1) % d := by decide +kernel) :
    (∑ k ∈ Finset.Icc 1 (n - 1), k ^ (m - 1)) ≡ n - 1 [MOD d] := by
  unfold Nat.ModEq
  rw [key F d (m - 1) (n - 1) hd hF hm0 hm]
  exact heq

/-- The set whose infimum is `a 198139`. -/
def S : Set ℕ :=
  {m : ℕ | 198139 < m ∧ (∑ k ∈ Finset.Icc 1 (198139 - 1), k ^ (m - 1)) ≡ 198139 - 1 [MOD m]}

theorem mem_S : (198151 : ℕ) ∈ S := by
  refine ⟨by norm_num, ?_⟩
  have h19 := cong_dvd 5 19 198139 198151
  have h10429 := cong_dvd 14 10429 198139 198151
  have hc : Nat.Coprime 19 10429 := by norm_num
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h19, h10429⟩

theorem S_lower : ∀ m : ℕ, m ∈ S → 198151 ≤ m := by
  rintro m ⟨hlt, hc⟩
  by_contra hcon
  have hm : m < 198151 := Nat.lt_of_not_le hcon
  interval_cases m
  · exact not_cong 2 4 198139 198140 hc
  · exact not_cong 2 3 198139 198141 hc
  · exact not_cong 1 2 198139 198142 hc
  · exact not_cong 4 11 198139 198143 hc
  · exact not_cong 4 9 198139 198144 hc
  · exact not_cong 3 5 198139 198145 hc
  · exact not_cong 1 2 198139 198146 hc
  · exact not_cong 2 3 198139 198147 hc
  · exact not_cong 2 4 198139 198148 hc
  · exact not_cong 3 7 198139 198149 hc
  · exact not_cong 1 2 198139 198150 hc

theorem a_eq : OMA.S_oeis_a317587.a 198139 = 198151 := by
  have hS : OMA.S_oeis_a317587.a 198139 = sInf S := rfl
  rw [hS]
  exact le_antisymm (Nat.sInf_le mem_S) (S_lower _ (Nat.sInf_mem ⟨_, mem_S⟩))

end OMA.P317587

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a317587.main) := by
  intro h
  have hp : Nat.Prime 198139 := by norm_num
  have hodd : Odd (OMA.S_oeis_a317587.a 198139) := by
    rw [OMA.P317587.a_eq]
    exact ⟨99075, by norm_num⟩
  have h1 := (h 198139 hp hodd).1
  rw [OMA.P317587.a_eq] at h1
  have h2 : ¬ Nat.Prime 198151 := by norm_num
  exact h2 h1
