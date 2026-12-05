import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

/-! Exclude the valuation-39 class using the factor of F₃₉ found by Tapio Rajala.
The factor's successor and the successor of its forced prime child 43 are both divisible by 11.
The factor is checked by a Lucas primality certificate. -/

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1 (dvd_two_pow_two_pow_add_one)

private lemma pow_ne_one_of_dvd_pow {P : ℕ} (a : ZMod P) {q z k E R : ℕ} (hq : q.Prime)
    (hz : z.Prime) (hqx : q ∣ z ^ k) (hE : (P - 1) / z = E) (hR : a ^ E = ((R : ℕ) : ZMod P))
    (hne : ((R : ℕ) : ZMod P) ≠ 1) : a ^ ((P - 1) / q) ≠ 1 := by
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqx)
  rw [hE, hR]
  exact hne

private theorem primeFermatFactor : Nat.Prime 6300047635658008393597059073 := by
  refine lucas_primality 6300047635658008393597059073 (11 : ZMod 6300047635658008393597059073) ?_ ?_
  · rw [show 6300047635658008393597059073 - 1 = 6300047635658008393597059072 from by norm_num]
    reduce_mod_char
  · intro p hp hpDiv
    have fac : 6300047635658008393597059073 - 1 = [2 ^ 41, 3 ^ 1, 37 ^ 2, 216569 ^ 1, 3221017 ^ 1].prod := by norm_num
    rw [fac] at hpDiv
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hpDiv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_dvd_pow 11 (z := 2) (k := 41) hp (by norm_num) hpx
        (E := 3150023817829004196798529536) (R := 6300047635658008393597059072) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 3) (k := 1) hp (by norm_num) hpx
        (E := 2100015878552669464532353024) (R := 3586233197187097017599197334) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 37) (k := 2) hp (by norm_num) hpx
        (E := 170271557720486713340461056) (R := 4002738673630187920942536569) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 216569) (k := 1) hp (by norm_num) hpx
        (E := 29090255926092877529088) (R := 4537671661322467005288376893) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 3221017) (k := 1) hp (by norm_num) hpx
        (E := 1955918778341749948416) (R := 6265212372822250978344333901) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))

private theorem factor_divides_F39 : 6300047635658008393597059073 ∣ 2 ^ 2 ^ 39 + 1 := by
  apply dvd_two_pow_two_pow_add_one (by norm_num)
  rw [show (2 : ℕ) ^ 39 = 549755813888 from by norm_num,
      show 6300047635658008393597059073 - 1 = 6300047635658008393597059072 from by norm_num]
  push_cast
  reduce_mod_char

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2.H1 := by
  intro n hn hcore he hresidue
  have hn0 : n ≠ 0 := hn.2.ne'
  have hexp : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun hge =>
      hr3 ((hcore r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h3pf (by norm_num) hexp
  rw [he, ha] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  have hnotCore : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun h hc => h (Finset.mem_singleton.mp hc)
  obtain ⟨closed, seed, unique, _, _, _, _, _⟩ := facts hP hK balance
  have hodd : padicValNat 2 n % (2 * 2 ^ 39) = 2 ^ 39 := by
    rwa [show 2 * 2 ^ 39 = (2 : ℕ) ^ 40 from by norm_num]
  have hdiv := factor_divides_F39.trans (two_pow_add_one_dvd_of_odd_mul hodd)
  have hF := seed 6300047635658008393597059073 primeFermatFactor (by norm_num)
    (hnotCore (by norm_num)) hdiv
  have h43 := closed 43 (by norm_num) (by norm_num) (hnotCore (by norm_num))
    6300047635658008393597059073 hF (by norm_num)
  -- Both successors would supply 11, but every odd prime other than 3 has a single supplier.
  have e := unique 11 (by norm_num) (by norm_num) (hnotCore (by norm_num))
    6300047635658008393597059073 hF 43 h43 (by norm_num) (by norm_num)
  norm_num at e
