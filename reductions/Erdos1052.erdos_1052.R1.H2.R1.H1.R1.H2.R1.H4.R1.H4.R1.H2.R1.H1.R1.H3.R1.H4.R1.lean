import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4
-- Credit: @ChristFollower873461

/-!
# Repeated prime 19, a = 2 (mod 4): which of 7, 13, 31, 37 are simple primes

The unitary perfect number n has the single repeated odd prime 19, with exponent e, and a = v2(n) is
2 mod 4. Write P for the set of simple odd primes, so
  (2^a + 1)(1 + 19^e) prod_P (p + 1) = 2^(a+1) 19^e prod_P p.
Then 5 divides 2^a + 1, so 5 is simple, 3 is simple with source 5 + 1, and 3 weighs 8/5 (`setup5`).

Proved below for a >= 22 (`core19`), with the weights of `table_master`:
* 7 is simple. Otherwise the total is at most
  (8/5)(16/15)(64/63)(2048/2047)(361/358)(19/17) < 1.9553.
* If 13 is simple, then 31 and 37 are not: 3, 5, 7, 13, 31 give 2.0327 > 2 and
  3, 5, 7, 13, 37 give 2.0224 > 2 (`lower_kill`). Here 37 = 2 * 19 - 1 is the first leaf of 19.
* If 13 is not simple, then 31 or 37 is simple. Otherwise the kept parents of 7 are at least 181, the
  primes 31, 61, 103 drop out, and the leaves other than 37 weigh at most (361/358)(76/74)
  (`zleaves_except`, since 4 * 19 - 1 = 75 is not prime): total < 1.9321.

So three cases are left, each with more known about the small simple primes:
H1: 7 and 13 are simple, 31 and 37 are not.
H2: 7 and 31 are simple, 13 is not.
H3: 7 and 37 are simple, 13 and 31 are not.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 lower_kill table_master table_finish table_close kk_le kill_7_13_31 zleaves_except)

/-- 7 and 13 divide n, 31 and 37 do not. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    256 ∣ n.factorization 19 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → 13 ∣ n → ¬ 31 ∣ n → ¬ 37 ∣ n → padicValNat 2 n ≤ A

/-- 7 and 31 divide n, 13 does not. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    256 ∣ n.factorization 19 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → ¬ 13 ∣ n → 31 ∣ n → padicValNat 2 n ≤ A

/-- 7 and 37 divide n, 13 and 31 do not. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    256 ∣ n.factorization 19 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → ¬ 13 ∣ n → ¬ 31 ∣ n → 37 ∣ n → padicValNat 2 n ≤ A

/-- The simple primes among 7, 13, 31, 37 for the repeated prime 19, `a = 2 (mod 4)`, `a ≥ 22`. -/
theorem core19 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (hzP : 19 ∉ P) (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) :
    (7 ∈ P ∧ 13 ∈ P ∧ 31 ∉ P ∧ 37 ∉ P) ∨ (7 ∈ P ∧ 13 ∉ P ∧ 31 ∈ P) ∨
      (7 ∈ P ∧ 13 ∉ P ∧ 31 ∉ P ∧ 37 ∈ P) := by
  classical
  have hz : Nat.Prime 19 := by norm_num
  obtain ⟨h3P, h5P, h5c, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19 ^ e → c ∈ ({19} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have c7 : 13 ∈ P → 7 ∈ P := fun h =>
    F1 7 (by norm_num) (by norm_num) (by decide) 13 h (by norm_num)
  have c31 : 61 ∈ P → 31 ∈ P := fun h =>
    F1 31 (by norm_num) (by norm_num) (by decide) 61 h (by norm_num)
  have c13 : 103 ∈ P → 13 ∈ P := fun h =>
    F1 13 (by norm_num) (by norm_num) (by decide) 103 h (by norm_num)
  by_cases h7 : 7 ∈ P
  swap
  · -- 7 is not simple: default weights for 31 and 127, all leaves of 19
    exfalso
    exact table_finish hP hz (by norm_num) (le_refl 19) hm he (by norm_num)
      (table_master hP hz (by norm_num) E hzP h5P h5c 1 1 (16 / 15) (31 / 30) (52 / 51) (64 / 63)
        ⟨le_refl _, fun h => absurd h h7⟩
        ⟨le_refl _, fun h => absurd (c7 h) h7⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩)
      (by norm_num)
  by_cases h13 : 13 ∈ P
  · by_cases h31 : 31 ∈ P
    · exact (kill_7_13_31 hP hz E h3P h5P h7 h13 h31).elim
    · by_cases h37 : 37 ∈ P
      · -- 3, 5, 7, 13, 37 are too much
        exfalso
        refine lower_kill hP hz E (S := {3, 5, 7, 13, 37}) ?_ ?_
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
        · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
          norm_num
      · exact Or.inl ⟨h7, h13, h31, h37⟩
  · by_cases h31 : 31 ∈ P
    · exact Or.inr (Or.inl ⟨h7, h13, h31⟩)
    · by_cases h37 : 37 ∈ P
      · exact Or.inr (Or.inr ⟨h7, h13, h31, h37⟩)
      · -- 7 is simple and 13, 31, 37 are not: kept parents of 7 at least 181, leaves other than 37
        exfalso
        obtain ⟨L, hLP, hleaf, hmain⟩ := table_master hP hz (by norm_num) E hzP h5P h5c
          (8 / 7 * (182 / 180)) 1 1 1 1 (128 / 127 * (4064 / 4062))
          ⟨by norm_num, fun _ =>
            ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h13, le_refl _⟩))⟩⟩
          ⟨le_refl _, fun h => absurd h h13⟩
          ⟨le_refl _, fun h => absurd h h31⟩
          ⟨le_refl _, fun h => absurd (c31 h) h31⟩
          ⟨le_refl _, fun h => absurd (c13 h) h13⟩
          ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
        have hZ := zleaves_except (z := 19) (s := 2) (q0 := 37) hz (by norm_num)
          (fun k hk1 hk2 hp => by
            interval_cases k
            · norm_num
            · norm_num at hp)
          (fun x hx => hP x (hLP hx)) hleaf
        have hfil : (L.filter (fun x => 19 ∣ x + 1)).filter (fun x => ¬ x = 37) =
            L.filter (fun x => 19 ∣ x + 1) :=
          Finset.filter_true_of_mem fun x hx (h : x = 37) =>
            h37 (h ▸ hLP (Finset.mem_filter.mp hx).1)
        rw [hfil] at hZ
        exact table_close hm hmain (by positivity) (kk_le (by norm_num) (le_refl 19) he)
          (by norm_num)
          (Finset.prod_nonneg fun x hx =>
            B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le)
          hZ (by norm_num)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max 21 (max A1 (max A2 A3)), fun n h hS he h4 h20 h28 => ?_⟩
  by_cases hsmall : padicValNat 2 n ≤ 21
  · exact hsmall.trans (le_max_left _ _)
  have hz : Nat.Prime 19 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 19 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 19).mpr rfl).2.2
  have he3 : 3 ≤ n.factorization 19 := by
    obtain ⟨k, hk⟩ := he
    omega
  have hzP : 19 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ)) := fun hmem =>
    (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 19)
  have mem : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 19 →
      (q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ)) ↔ q ∣ n) := by
    intro q hq hq2 hq19
    simp [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, hq, hq2, hq19, h.2.ne']
  have m7 := mem 7 (by norm_num) (by norm_num) (by norm_num)
  have m13 := mem 13 (by norm_num) (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) (by norm_num) (by norm_num)
  have m37 := mem 37 (by norm_num) (by norm_num) (by norm_num)
  rcases core19 hP E hzP h4 (by omega) he3 with
    ⟨a7, a13, a31, a37⟩ | ⟨a7, a13, a31⟩ | ⟨a7, a13, a31, a37⟩
  · exact (h1 n h hS he h4 h20 h28 (m7.mp a7) (m13.mp a13) (fun hd => a31 (m31.mpr hd))
      (fun hd => a37 (m37.mpr hd))).trans ((le_max_left A1 _).trans (le_max_right 21 _))
  · exact (h2 n h hS he h4 h20 h28 (m7.mp a7) (fun hd => a13 (m13.mpr hd)) (m31.mp a31)).trans
      (((le_max_left A2 A3).trans (le_max_right A1 _)).trans (le_max_right 21 _))
  · exact (h3 n h hS he h4 h20 h28 (m7.mp a7) (fun hd => a13 (m13.mpr hd))
      (fun hd => a31 (m31.mpr hd)) (m37.mp a37)).trans
      (((le_max_right A2 A3).trans (le_max_right A1 _)).trans (le_max_right 21 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
