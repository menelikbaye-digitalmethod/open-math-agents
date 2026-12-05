import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R5 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2
-- Credit: @ChristFollower873461

/-!
# a = 2 (mod 4), the sixteen remaining repeated primes: exactly one of 13 and 31 is a simple prime

The unitary perfect number n has one repeated odd prime z, one of 23, 37, 41, 53, 61, 71, 79, 83, 97,
137, 139, 157, 173, 199, 229, 331, and a = v2(n) is 2 mod 4. P is the set of simple odd primes.
Proved below for a >= 22, with the lemmas of the parent reduction:

* 13 and 31 are not both simple: 3, 5, 7, 13, 31 give 2.0327 > 2 (`kill_7_13_31`; 13 simple forces 7
  simple, since 13 + 1 = 2 * 7).
* 13 or 31 is simple (`core_out`). If neither is, then 61 and 103 are not simple either
  (61 + 1 = 2 * 31, 103 + 1 = 8 * 13), the kept parents of 7 are at least 181, and `table_master` gives
  the total (8/5)(8/7)(182/180)(128/127)(4064/4062)(2048/2047) times the leaves of z. The leaves weigh at
  most (1369/1366)(37/35) for z >= 37 (`table_finish`) and at most (529/526)(184/182) for z = 23, where
  45, 91 and 183 are not prime (`table_finish_skip`). Totals at most 1.9763.

So the step splits into two cases with a known small simple prime in each:
H1: 13 divides n and 31 does not.
H2: 31 divides n and 13 does not.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R5

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 table_master table_finish table_finish_skip kill_7_13_31)

/-- The step with 13 simple and 31 not simple. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    13 ∣ n → ¬ 31 ∣ n → padicValNat 2 n ≤ A

/-- The step with 31 simple and 13 not simple. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ¬ 13 ∣ n → 31 ∣ n → padicValNat 2 n ≤ A

/-- `a = 2 (mod 4)`: `13` and `31` are not both simple primes. -/
theorem core_in {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h13 : 13 ∈ P) (h31 : 31 ∈ P) : False := by
  obtain ⟨h3P, h5P, -, -⟩ := setup5 hP hz (by omega) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) h7z 13 h13 (by norm_num)
  exact kill_7_13_31 hP hz E h3P h5P h7 h13 h31

/-- `a = 2 (mod 4)`, `a ≥ 22`, `e ≥ 3`, `z = 23` or `z ≥ 37`: `13` or `31` is a simple prime. -/
theorem core_out {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz23 : z = 23 ∨ 37 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzP : z ∉ P) (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h13 : 13 ∉ P) (h31 : 31 ∉ P) : False := by
  classical
  obtain ⟨-, h5P, h5c, -⟩ := setup5 hP hz (by omega) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have h13z : (13 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  have h31z : (31 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  have c31 : 61 ∈ P → 31 ∈ P := fun h =>
    F1 31 (by norm_num) (by norm_num) h31z 61 h (by norm_num)
  have c13 : 103 ∈ P → 13 ∈ P := fun h =>
    F1 13 (by norm_num) (by norm_num) h13z 103 h (by norm_num)
  -- 13, 31, 61, 103 are not simple; kept parents of 7 at least 181, of 127 at least 4063
  have hT := table_master hP hz (by omega) E hzP h5P h5c
    (8 / 7 * (182 / 180)) 1 1 1 1 (128 / 127 * (4064 / 4062))
    ⟨by norm_num, fun _ =>
      ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h13, le_refl _⟩))⟩⟩
    ⟨le_refl _, fun h => absurd h h13⟩
    ⟨le_refl _, fun h => absurd h h31⟩
    ⟨le_refl _, fun h => absurd (c31 h) h31⟩
    ⟨le_refl _, fun h => absurd (c13 h) h13⟩
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
  rcases hz23 with rfl | h37
  · exact table_finish_skip (s := 3) hP hz (by norm_num)
      (fun k hk1 hk2 => by interval_cases k <;> norm_num) hm he (by norm_num) hT (by norm_num)
  · exact table_finish hP hz (by norm_num) h37 hm he (by norm_num) hT (by norm_num)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max 21 (max A1 A2), fun n h z hz hzl hS he h20 h28 h4 => ?_⟩
  by_cases hsmall : padicValNat 2 n ≤ 21
  · exact hsmall.trans (le_max_left _ _)
  have hz23 : z = 23 ∨ 37 ≤ z := by
    rcases hzl with hmem | ⟨h61, -, -⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> norm_num
    · right
      omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz2 : z ≠ 2 := ((hS z).mpr rfl).2.1
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS z).mpr rfl).2.2
  have hzP : z ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) := fun hmem =>
    (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self z)
  have mem : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z →
      (q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) ↔ q ∣ n) := by
    intro q hq hq2 hqz
    simp [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, hq, hq2, hqz, h.2.ne']
  have m13 := mem 13 (by norm_num) (by norm_num) (by omega)
  have m31 := mem 31 (by norm_num) (by norm_num) (by omega)
  by_cases d13 : 13 ∣ n
  · by_cases d31 : 31 ∣ n
    · exact (core_in hP hz (by omega) E h4 (m13.mpr d13) (m31.mpr d31)).elim
    · exact (h1 n h z hz hzl hS he h20 h28 h4 d13 d31).trans
        ((le_max_left A1 A2).trans (le_max_right 21 _))
  · by_cases d31 : 31 ∣ n
    · exact (h2 n h z hz hzl hS he h20 h28 h4 d13 d31).trans
        ((le_max_right A1 A2).trans (le_max_right 21 _))
    · exact (core_out hP hz hz23 E hzP h4 (by omega) (by omega) (fun hm => d13 (m13.mp hm))
        (fun hm => d31 (m31.mp hm))).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R5
