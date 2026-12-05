import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.PowMod


/-!
Reduction of the repeated-prime 17 step in Erdős problem 1052.

Let e be the exponent of 17. A factor of 17^d+1 propagates to 17^e+1
whenever e is an odd multiple of d. Direct prime factors and pairs of
distinct children of a forced simple prime eliminate all seven levels
from 11 to 17, and three additional higher levels. The low window also
excludes odd parts divisible by 3 or 5. The two surviving questions are
a bound on the exponent of 2 in the low window and a bound on the
number of distinct prime factors in the high window.

Credit for the 512 restriction belongs to PR 42756. The certificates
4169729 and 65537 were also recorded by @agentcarlosian in PR 56624.
The fixed-prime-count argument uses the merged formalization of the
Subbarao--Warren theorem. The target reduction is due to @ChristFollower873461.
-/

-- The unitary balance lemmas in this section are adapted from merged PR 42756,
-- by @przygodaas-cyber, including its attribution to @adammcarter.
namespace Unitary17Transfer
namespace Core1052

-- This auxiliary prime-factor observation is from Graham1052.exists_prime_mod3,
-- in the accepted Graham proof by @adammcarter (Erdos1052.erdos_1052.R1.H1).
theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

/-- Distinct simple prime divisors of n cannot both contribute 3 to the unitary sum
when 9 does not divide n. The displayed product is the standard unitary balance. -/
theorem single_source {n p q : ℕ} (hn : n ≠ 0)
    (bal : (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)) = 2 * n)
    (h9 : ¬ 9 ∣ n) (pp : p.Prime) (qq : q.Prime)
    (pd : p ∣ n) (qd : q ∣ n) (pe : n.factorization p = 1) (qe : n.factorization q = 1)
    (p3 : p % 3 = 2) (q3 : q % 3 = 2) : p = q := by
  by_contra pq
  let f : ℕ → ℕ := fun r => 1 + r ^ n.factorization r
  have pm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp, pd, hn⟩
  have qm : q ∈ n.primeFactors.erase p :=
    Finset.mem_erase.mpr ⟨Ne.symm pq, Nat.mem_primeFactors.mpr ⟨qq, qd, hn⟩⟩
  have hp3 : 3 ∣ f p := by simp only [f, pe, pow_one]; omega
  have hq3 : 3 ∣ f q := by simp only [f, qe, pow_one]; omega
  have h9' : 9 ∣ 2*n := by
    rw [← bal]
    change 9 ∣ ∏ r ∈ n.primeFactors, f r
    rw [← Finset.prod_erase_mul _ f pm]
    exact Nat.mul_dvd_mul (hq3.trans (Finset.dvd_prod_of_mem f qm)) hp3
  exact h9 (by omega)

/-- Every prime of an odd divisor C ≡ 1 mod 3, away from the unique repeated
odd prime z, is 1 mod 3. -/
theorem core_prime_one {n z C p : ℕ} (hn : n ≠ 0)
    (bal : (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)) = 2*n)
    (hz3 : z ≠ 3)
    (unique : ∀ r : ℕ, r.Prime → r ≠ 2 → r ^ 2 ∣ n → r = z)
    (hdiv : C ∣ n) (hodd : ¬ 2 ∣ C) (hzC : ¬ z ∣ C) (hc : C % 3 = 1)
    (hp : p.Prime) (hpC : p ∣ C) : p % 3 = 1 := by
  have h9 : ¬ 9 ∣ n := fun h => hz3 (unique 3 Nat.prime_three (by decide) h).symm
  have simple {r : ℕ} (hr : r.Prime) (hrC : r ∣ C) : n.factorization r = 1 := by
    have h0 := (hr.dvd_iff_one_le_factorization hn).mp (hrC.trans hdiv)
    by_contra h
    have hs := (hr.pow_dvd_iff_le_factorization hn).mpr (show 2 ≤ n.factorization r by omega)
    have eq := unique r hr (fun h => hodd (h ▸ hrC)) hs
    exact hzC (eq ▸ hrC)
  have hp0 : p % 3 ≠ 0 := by
    intro h
    have h3C := (Nat.dvd_of_mod_eq_zero h).trans hpC
    omega
  by_contra h
  have hp2 : p % 3 = 2 := by omega
  obtain ⟨w, hw⟩ := hpC
  have hw2 : w % 3 = 2 := by
    rw [hw, Nat.mul_mod, hp2] at hc
    omega
  obtain ⟨q, hq, hqw, hq2⟩ := exists_prime_mod3 w hw2
  have hwC : w ∣ C := hw ▸ dvd_mul_left _ _
  have hqC := hqw.trans hwC
  have eq := single_source hn bal h9 hp hq ((hw ▸ dvd_mul_right _ _).trans hdiv)
    (hqC.trans hdiv) (simple hp (hw ▸ dvd_mul_right _ _)) (simple hq hqC) hp2 hq2
  have hs : p ^ 2 ∣ n := by
    apply Dvd.dvd.trans _ hdiv
    rw [hw, pow_two]
    exact Nat.mul_dvd_mul_left _ (eq ▸ hqw)
  exact hzC ((unique p hp (fun h => hodd (h ▸ (hw ▸ dvd_mul_right _ _))) hs) ▸ (hw ▸ dvd_mul_right _ _))

/-- In an even exponent prime source, every odd prime divisor of z^e+1
is 1 mod 3, whenever z is the only repeated odd prime and z ≠ 3. -/
theorem even_source {n z p : ℕ} (hn : n ≠ 0)
    (bal : (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)) = 2*n)
    (hz : z.Prime) (hz2 : z ≠ 2) (hz3 : z ≠ 3) (hzn : z ∣ n)
    (unique : ∀ r : ℕ, r.Prime → r ≠ 2 → r ^ 2 ∣ n → r = z)
    (hev : 2 ∣ n.factorization z) (hp : p.Prime) (hp2 : p ≠ 2)
    (hps : p ∣ z ^ n.factorization z + 1) : p % 3 = 1 := by
  let e := n.factorization z
  let C := (z ^ e + 1) / 2
  have hzodd : ¬ 2 ∣ z := fun h => hz2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp h).symm
  have hznot3 : ¬ 3 ∣ z := fun h => hz3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hz).mp h).symm
  have hzsq : z^2 ≡ 1 [MOD 12] := by
    change z^2 % 12 = 1
    rw [pow_two, Nat.mul_mod]
    rcases (show z%12 = 1 ∨ z%12 = 5 ∨ z%12 = 7 ∨ z%12 = 11 by omega) with h|h|h|h <;> rw [h]
  obtain ⟨k,hk⟩ := hev
  have hze : z^e % 12 = 1 := by
    have h := hzsq.pow k
    simpa [e,hk,pow_mul,Nat.ModEq] using h
  have h2C : 2*C = z^e+1 := by dsimp [C]; omega
  have hCd : C ∣ n := by
    have hzmem := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn⟩
    have hfac := Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) hzmem
    rw [bal, add_comm, ← h2C] at hfac
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hfac
  have hzC : ¬ z ∣ C := by
    intro h
    have he : e ≠ 0 := by have := (hz.dvd_iff_one_le_factorization hn).mp hzn; dsimp [e]; omega
    have hd := h.trans (dvd_mul_left C 2)
    rw [h2C] at hd
    exact hz.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self z he)).mp hd)
  have hpC : p ∣ C := by
    have hp2C : p ∣ 2*C := by rw [h2C]; exact hps
    exact (hp.dvd_mul.mp hp2C).resolve_left (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  exact core_prime_one hn bal hz3 unique hCd (by omega) hzC (by omega) hp hpC

end Core1052
namespace Erdos1052PowerSources

/-- An exponent congruent to d modulo 2d is an odd multiple of d. -/
theorem lift_plus_factor {p z d e : ℕ} (he : e % (d*2) = d)
    (hp : p ∣ z^d + 1) : p ∣ z^e + 1 := by
  let q := e / (d*2)
  have h : e = d * (2*q+1) := by
    have hu := Nat.mod_add_div e (d*2)
    rw [he] at hu
    calc e = d + (d*2)*q := hu.symm
         _ = d*(2*q+1) := by ring
  rw [h, pow_mul]
  apply hp.trans
  have hodd : Odd (2*q+1) := ⟨q, rfl⟩
  simpa using hodd.nat_add_dvd_pow_add_pow (z^d) 1

theorem lift_two_power {p z k e : ℕ} (he : e % (2^(k+1)) = 2^k)
    (hp : p ∣ z^(2^k) + 1) : p ∣ z^e + 1 :=
  lift_plus_factor (by simpa only [pow_succ] using he) hp

/-- Two distinct contributors with an h-divisible local sum force a square h². -/
theorem square_from_sources (P : Finset ℕ) (F : ℕ → ℕ) {r q h : ℕ}
    (hr : r ∈ P) (hq : q ∈ P) (hne : q ≠ r) (hfr : h ∣ F r) (hfq : h ∣ F q) :
    h^2 ∣ ∏ i ∈ P, F i := by
  have hq' : q ∈ P.erase r := Finset.mem_erase.mpr ⟨hne,hq⟩
  rw [← Finset.mul_prod_erase P F hr, pow_two]
  exact Nat.mul_dvd_mul hfr (hfq.trans (Finset.dvd_prod_of_mem F hq'))

/-- Odd unitary parts with 3²∤n cannot have two distinct simple-prime sources of 3. -/
theorem unique_three_source {P : Finset ℕ} {n C r q : ℕ}
    (hbal : C * (∏ i ∈ P, (i+1)) = 2*n) (hn : ¬9 ∣ n)
    (hr : r ∈ P) (hq : q ∈ P) (hr3 : 3 ∣ r+1) (hq3 : 3 ∣ q+1) : q = r := by
  by_contra hne
  have h9 := square_from_sources P (·+1) hr hq hne hr3 hq3
  have h9' : 9 ∣ 2*n := hbal ▸ dvd_mul_of_dvd_right h9 C
  exact hn ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9')

theorem mem_from_rhs {P : Finset ℕ} {C T p : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (hbal : T = C * ∏ i ∈ P, i)
    (hp : p.Prime) (hcop : p.Coprime C) (hd : p ∣ T) : p ∈ P := by
  rw [hbal] at hd
  obtain ⟨x,hx,hdx⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp
    (hcop.dvd_of_dvd_mul_left hd)
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hP x hx)).mp hdx]

theorem no_square_rhs {P : Finset ℕ} {C T p : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (hbal : T = C * ∏ i ∈ P, i)
    (hp : p.Prime) (hcop : p.Coprime C) : ¬ p^2 ∣ T := by
  intro hd
  rw [hbal] at hd
  have hsf : Squarefree (∏ i ∈ P, i) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime (fun i hi j hj hij => ?_)
      (fun i hi => (hP i hi).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP i hi) (hP j hj)).mpr hij)
  exact Nat.squarefree_iff_prime_squarefree.mp hsf _ hp (by
    simpa only [pow_two] using (hcop.pow_left 2).dvd_of_dvd_mul_left hd)

theorem seed_in_P {P : Finset ℕ} {a z e r : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (E : (2^a+1)*(1+z^e)*(∏ i ∈ P, (i+1)) =
      2^(a+1)*z^e*(∏ i ∈ P,i))
    (hr : r.Prime) (h2 : r.Coprime 2) (hz : r.Coprime z) (hd : r ∣ z^e+1) : r ∈ P := by
  apply mem_from_rhs hP E hr ((h2.pow_right _).mul_right (hz.pow_right _))
  rw [Nat.add_comm] at hd
  exact (hd.mul_left _).mul_right _

theorem child_in_P {P : Finset ℕ} {a z e r q : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (E : (2^a+1)*(1+z^e)*(∏ i ∈ P, (i+1)) =
      2^(a+1)*z^e*(∏ i ∈ P,i))
    (hr : r ∈ P) (hq : q.Prime) (h2 : q.Coprime 2) (hz : q.Coprime z)
    (hd : q ∣ r+1) : q ∈ P := by
  apply mem_from_rhs hP E hq ((h2.pow_right _).mul_right (hz.pow_right _))
  exact (hd.trans (Finset.dvd_prod_of_mem (fun i => i+1) hr)).mul_left _

end Erdos1052PowerSources
namespace Core1052

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
theorem unitary_even_source {n z p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = z)
    (hz3 : z ≠ 3) (he : 2 ∣ n.factorization z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hps : p ∣ z ^ n.factorization z + 1) : p % 3 = 1 := by
  obtain ⟨hz,hz2,hsq⟩ := (huniq z).mpr rfl
  have hzdiv : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hsq
  exact even_source h.2.ne' (prod_eq_two_mul h) hz hz2 hz3 hzdiv
    (fun r hr h2 hd => (huniq r).mp ⟨hr,h2,hd⟩) he hp hp2 hps


end Core1052
namespace Erdos1052PowerSources

section
variable {P : Finset ℕ} {a z e : ℕ}
variable (hP : ∀ i ∈ P, i.Prime)
variable (E : (2^a+1)*(1+z^e)*(∏ i ∈ P, (i+1)) =
    2^(a+1)*z^e*(∏ i ∈ P, i))

include hP E in
private theorem three_source_conflict {r s : ℕ} (hz3 : Nat.Coprime 3 z)
    (hr : r ∈ P) (hs : s ∈ P) (hne : s ≠ r) (h3r : 3 ∣ r+1) (h3s : 3 ∣ s+1) : False := by
  apply no_square_rhs hP E Nat.prime_three
    (((by decide : Nat.Coprime 3 2).pow_right _).mul_right (hz3.pow_right _))
  exact (square_from_sources P (·+1) hr hs hne h3r h3s).mul_left _

include hP E in
/-- A seed with two distinct simple-prime children congruent to 2 modulo 3 is impossible. -/
theorem block_three_fork {d p r s : ℕ} (hz3 : Nat.Coprime 3 z)
    (hp2 : p.Coprime 2) (hpz : p.Coprime z) (hr2 : r.Coprime 2) (hrz : r.Coprime z)
    (hs2 : s.Coprime 2) (hsz : s.Coprime z) (hne : s ≠ r)
    (cert : p.Prime ∧ p ∣ z^d+1 ∧ r.Prime ∧ r ∣ p+1 ∧ s.Prime ∧ s ∣ p+1 ∧
      3 ∣ r+1 ∧ 3 ∣ s+1) : e % (d*2) ≠ d := by
  intro he
  obtain ⟨hp, hpd, hr, hrd, hs, hsd, h3r, h3s⟩ := cert
  have pm := seed_in_P hP E hp hp2 hpz (lift_plus_factor he hpd)
  have rm := child_in_P hP E pm hr hr2 hrz hrd
  have sm := child_in_P hP E pm hs hs2 hsz hsd
  exact three_source_conflict hP E hz3 rm sm hne h3r h3s
end

end Erdos1052PowerSources
namespace Erdos1052PowerSources

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

theorem impossible_seed {n d p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 17)
    (he : 2 ∣ n.factorization 17) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) (hs : p ∣ 17^d+1) :
    n.factorization 17 % (d*2) ≠ d := by
  intro hm
  have hh := Core1052.unitary_even_source h hu (by decide) he hp hp2 (lift_plus_factor hm hs)
  omega

theorem impossible_fork {n d p r s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 17)
    (hp2 : p.Coprime 2) (hpz : p.Coprime 17) (hr2 : r.Coprime 2) (hrz : r.Coprime 17)
    (hs2 : s.Coprime 2) (hsz : s.Coprime 17) (hne : s ≠ r)
    (cert : p.Prime ∧ p ∣ 17^d+1 ∧ r.Prime ∧ r ∣ p+1 ∧ s.Prime ∧ s ∣ p+1 ∧
      3 ∣ r+1 ∧ 3 ∣ s+1) : n.factorization 17 % (d*2) ≠ d := by
  obtain ⟨hz, hs⟩ := simple_of_unique_repeated h.2.ne' hu
  have hzpf := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17), hz, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf ((hu 17).mpr rfl).2.1 hs
  exact block_three_fork (fun i hi => (hP i hi).1) E (by decide)
    hp2 hpz hr2 hrz hs2 hsz hne cert

end Erdos1052PowerSources
end Unitary17Transfer

namespace Unitary17Levels

private theorem numeral_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : (c : ZMod p) ≠ 1 := by
  intro eq
  exact h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using eq))

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem prime_251 : Nat.Prime 251 := by norm_num

theorem prime_17783 : Nat.Prime 17783 := by norm_num

theorem prime_47459 : Nat.Prime 47459 := by norm_num

theorem prime_65537 : Nat.Prime 65537 := by norm_num

theorem prime_102551 : Nat.Prime 102551 := by norm_num

theorem prime_4169729 : Nat.Prime 4169729 := by
  refine lucas_primality 4169729 (3 : ZMod 4169729) ?_ (fun q hq hd => ?_)
  · rw [show 4169729-1 = 4169728 from by decide]
    reduce_mod_char
  · have eq : 4169729-1 = [2^13, 509^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4169729-1) / 2 = 2084864 from by decide]
      have val : (3 : ZMod 4169729) ^ 2084864 = ((4169728 : ℕ) : ZMod 4169729) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 509)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4169729-1) / 509 = 8192 from by decide]
      have val : (3 : ZMod 4169729) ^ 8192 = ((1460828 : ℕ) : ZMod 4169729) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)

theorem prime_167772161 : Nat.Prime 167772161 := by
  refine lucas_primality 167772161 (3 : ZMod 167772161) ?_ (fun q hq hd => ?_)
  · rw [show 167772161-1 = 167772160 from by decide]
    reduce_mod_char
  · have eq : 167772161-1 = [2^25, 5^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (167772161-1) / 2 = 83886080 from by decide]
      have val : (3 : ZMod 167772161) ^ 83886080 = ((167772160 : ℕ) : ZMod 167772161) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (167772161-1) / 5 = 33554432 from by decide]
      have val : (3 : ZMod 167772161) ^ 33554432 = ((124765 : ℕ) : ZMod 167772161) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)

theorem prime_330301441 : Nat.Prime 330301441 := by
  refine lucas_primality 330301441 (22 : ZMod 330301441) ?_ (fun q hq hd => ?_)
  · rw [show 330301441-1 = 330301440 from by decide]
    reduce_mod_char
  · have eq : 330301441-1 = [2^20, 3^2, 5^1, 7^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (330301441-1) / 2 = 165150720 from by decide]
      have val : (22 : ZMod 330301441) ^ 165150720 = ((330301440 : ℕ) : ZMod 330301441) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (330301441-1) / 3 = 110100480 from by decide]
      have val : (22 : ZMod 330301441) ^ 110100480 = ((237065193 : ℕ) : ZMod 330301441) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (330301441-1) / 5 = 66060288 from by decide]
      have val : (22 : ZMod 330301441) ^ 66060288 = ((161934030 : ℕ) : ZMod 330301441) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (330301441-1) / 7 = 47185920 from by decide]
      have val : (22 : ZMod 330301441) ^ 47185920 = ((241000771 : ℕ) : ZMod 330301441) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)

theorem prime_1778732237 : Nat.Prime 1778732237 := by
  refine lucas_primality 1778732237 (2 : ZMod 1778732237) ?_ (fun q hq hd => ?_)
  · rw [show 1778732237-1 = 1778732236 from by decide]
    reduce_mod_char
  · have eq : 1778732237-1 = [2^2, 17^1, 59^1, 443353^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1778732237-1) / 2 = 889366118 from by decide]
      have val : (2 : ZMod 1778732237) ^ 889366118 = ((1778732236 : ℕ) : ZMod 1778732237) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1778732237-1) / 17 = 104631308 from by decide]
      have val : (2 : ZMod 1778732237) ^ 104631308 = ((324838086 : ℕ) : ZMod 1778732237) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 59)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1778732237-1) / 59 = 30148004 from by decide]
      have val : (2 : ZMod 1778732237) ^ 30148004 = ((1301715404 : ℕ) : ZMod 1778732237) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 443353)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1778732237-1) / 443353 = 4012 from by decide]
      have val : (2 : ZMod 1778732237) ^ 4012 = ((490526507 : ℕ) : ZMod 1778732237) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)

theorem prime_17787322369 : Nat.Prime 17787322369 := by
  refine lucas_primality 17787322369 (7 : ZMod 17787322369) ?_ (fun q hq hd => ?_)
  · rw [show 17787322369-1 = 17787322368 from by decide]
    reduce_mod_char
  · have eq : 17787322369-1 = [2^16, 3^2, 53^1, 569^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17787322369-1) / 2 = 8893661184 from by decide]
      have val : (7 : ZMod 17787322369) ^ 8893661184 = ((17787322368 : ℕ) : ZMod 17787322369) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17787322369-1) / 3 = 5929107456 from by decide]
      have val : (7 : ZMod 17787322369) ^ 5929107456 = ((14628279288 : ℕ) : ZMod 17787322369) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17787322369-1) / 53 = 335609856 from by decide]
      have val : (7 : ZMod 17787322369) ^ 335609856 = ((5218309124 : ℕ) : ZMod 17787322369) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 569)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17787322369-1) / 569 = 31260672 from by decide]
      have val : (7 : ZMod 17787322369) ^ 31260672 = ((16432998269 : ℕ) : ZMod 17787322369) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)

theorem prime_52556480513 : Nat.Prime 52556480513 := by
  refine lucas_primality 52556480513 (3 : ZMod 52556480513) ?_ (fun q hq hd => ?_)
  · rw [show 52556480513-1 = 52556480512 from by decide]
    reduce_mod_char
  · have eq : 52556480513-1 = [2^14, 1709^1, 1877^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (52556480513-1) / 2 = 26278240256 from by decide]
      have val : (3 : ZMod 52556480513) ^ 26278240256 = ((52556480512 : ℕ) : ZMod 52556480513) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1709)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (52556480513-1) / 1709 = 30752768 from by decide]
      have val : (3 : ZMod 52556480513) ^ 30752768 = ((15887818696 : ℕ) : ZMod 52556480513) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1877)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (52556480513-1) / 1877 = 28000256 from by decide]
      have val : (3 : ZMod 52556480513) ^ 28000256 = ((4518443750 : ℕ) : ZMod 52556480513) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)

theorem prime_796870574081 : Nat.Prime 796870574081 := by
  refine lucas_primality 796870574081 (11 : ZMod 796870574081) ?_ (fun q hq hd => ?_)
  · rw [show 796870574081-1 = 796870574080 from by decide]
    reduce_mod_char
  · have eq : 796870574081-1 = [2^20, 5^1, 7^1, 21713^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (796870574081-1) / 2 = 398435287040 from by decide]
      have val : (11 : ZMod 796870574081) ^ 398435287040 = ((796870574080 : ℕ) : ZMod 796870574081) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (796870574081-1) / 5 = 159374114816 from by decide]
      have val : (11 : ZMod 796870574081) ^ 159374114816 = ((268026492089 : ℕ) : ZMod 796870574081) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (796870574081-1) / 7 = 113838653440 from by decide]
      have val : (11 : ZMod 796870574081) ^ 113838653440 = ((717078125253 : ℕ) : ZMod 796870574081) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 21713)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (796870574081-1) / 21713 = 36700160 from by decide]
      have val : (11 : ZMod 796870574081) ^ 36700160 = ((539026030632 : ℕ) : ZMod 796870574081) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)

theorem prime_1060999004161 : Nat.Prime 1060999004161 := by
  refine lucas_primality 1060999004161 (7 : ZMod 1060999004161) ?_ (fun q hq hd => ?_)
  · rw [show 1060999004161-1 = 1060999004160 from by decide]
    reduce_mod_char
  · have eq : 1060999004161-1 = [2^19, 3^2, 5^1, 44971^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1060999004161-1) / 2 = 530499502080 from by decide]
      have val : (7 : ZMod 1060999004161) ^ 530499502080 = ((1060999004160 : ℕ) : ZMod 1060999004161) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1060999004161-1) / 3 = 353666334720 from by decide]
      have val : (7 : ZMod 1060999004161) ^ 353666334720 = ((29339658037 : ℕ) : ZMod 1060999004161) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1060999004161-1) / 5 = 212199800832 from by decide]
      have val : (7 : ZMod 1060999004161) ^ 212199800832 = ((369724321740 : ℕ) : ZMod 1060999004161) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 44971)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1060999004161-1) / 44971 = 23592960 from by decide]
      have val : (7 : ZMod 1060999004161) ^ 23592960 = ((20921309265 : ℕ) : ZMod 1060999004161) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)

theorem prime_2131914391553 : Nat.Prime 2131914391553 := by
  refine lucas_primality 2131914391553 (3 : ZMod 2131914391553) ?_ (fun q hq hd => ?_)
  · rw [show 2131914391553-1 = 2131914391552 from by decide]
    reduce_mod_char
  · have eq : 2131914391553-1 = [2^29, 11^1, 19^2].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2131914391553-1) / 2 = 1065957195776 from by decide]
      have val : (3 : ZMod 2131914391553) ^ 1065957195776 = ((2131914391552 : ℕ) : ZMod 2131914391553) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2131914391553-1) / 11 = 193810399232 from by decide]
      have val : (3 : ZMod 2131914391553) ^ 193810399232 = ((1746869219185 : ℕ) : ZMod 2131914391553) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2131914391553-1) / 19 = 112206020608 from by decide]
      have val : (3 : ZMod 2131914391553) ^ 112206020608 = ((303964625956 : ℕ) : ZMod 2131914391553) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)

theorem seed_11 : 52556480513 ∣ (17:ℕ)^2048+1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  reduce_mod_char

theorem seed_12 : 4169729 ∣ (17:ℕ)^4096+1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  reduce_mod_char

theorem seed_13 : 65537 ∣ (17:ℕ)^8192+1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  reduce_mod_char

theorem seed_14 : 17787322369 ∣ (17:ℕ)^16384+1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  reduce_mod_char

theorem seed_16 : 1060999004161 ∣ (17:ℕ)^65536+1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  reduce_mod_char

theorem seed_17 : 330301441 ∣ (17:ℕ)^131072+1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  reduce_mod_char

theorem seed_19 : 796870574081 ∣ (17:ℕ)^524288+1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  reduce_mod_char

theorem seed_24 : 167772161 ∣ (17:ℕ)^16777216+1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  reduce_mod_char

theorem seed_26 : 2131914391553 ∣ (17:ℕ)^67108864+1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  reduce_mod_char

end Unitary17Levels

namespace Unitary17Level15

private theorem numeral_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : (c : ZMod p) ≠ 1 := by
  intro eq
  exact h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using eq))

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem prime_951618129101 : Nat.Prime 951618129101 := by
  refine lucas_primality 951618129101 (3 : ZMod 951618129101) ?_ (fun q hq hd => ?_)
  · rw [show 951618129101-1 = 951618129100 from by decide]
    reduce_mod_char
  · have eq : 951618129101-1 = [2^2, 5^2, 2953^1, 3222547^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (951618129101-1) / 2 = 475809064550 from by decide]
      have val : (3 : ZMod 951618129101) ^ 475809064550 = ((951618129100 : ℕ) : ZMod 951618129101) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (951618129101-1) / 5 = 190323625820 from by decide]
      have val : (3 : ZMod 951618129101) ^ 190323625820 = ((295779143431 : ℕ) : ZMod 951618129101) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2953)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (951618129101-1) / 2953 = 322254700 from by decide]
      have val : (3 : ZMod 951618129101) ^ 322254700 = ((3000900351 : ℕ) : ZMod 951618129101) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3222547)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (951618129101-1) / 3222547 = 295300 from by decide]
      have val : (3 : ZMod 951618129101) ^ 295300 = ((261324678104 : ℕ) : ZMod 951618129101) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)

theorem prime_9516181291009 : Nat.Prime 9516181291009 := by
  refine lucas_primality 9516181291009 (11 : ZMod 9516181291009) ?_ (fun q hq hd => ?_)
  · rw [show 9516181291009-1 = 9516181291008 from by decide]
    reduce_mod_char
  · have eq : 9516181291009-1 = [2^16, 3^1, 7^1, 6914543^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9516181291009-1) / 2 = 4758090645504 from by decide]
      have val : (11 : ZMod 9516181291009) ^ 4758090645504 = ((9516181291008 : ℕ) : ZMod 9516181291009) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9516181291009-1) / 3 = 3172060430336 from by decide]
      have val : (11 : ZMod 9516181291009) ^ 3172060430336 = ((4323855493269 : ℕ) : ZMod 9516181291009) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9516181291009-1) / 7 = 1359454470144 from by decide]
      have val : (11 : ZMod 9516181291009) ^ 1359454470144 = ((81061724169 : ℕ) : ZMod 9516181291009) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 6914543)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9516181291009-1) / 6914543 = 1376256 from by decide]
      have val : (11 : ZMod 9516181291009) ^ 1376256 = ((6264320479384 : ℕ) : ZMod 9516181291009) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact numeral_ne_one (by decide)

theorem seed_15 : 9516181291009 ∣ (17:ℕ)^32768+1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  reduce_mod_char

end Unitary17Level15

namespace Unitary17Levels
open Unitary17Transfer.Erdos1052PowerSources

theorem excluded_levels {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 17)
    (he : 2 ∣ n.factorization 17) :
    n.factorization 17 % 4096 ≠ 2048 ∧
    n.factorization 17 % 8192 ≠ 4096 ∧
    n.factorization 17 % 16384 ≠ 8192 ∧
    n.factorization 17 % 32768 ≠ 16384 ∧
    n.factorization 17 % 65536 ≠ 32768 ∧
    n.factorization 17 % 131072 ≠ 65536 ∧
    n.factorization 17 % 262144 ≠ 131072 ∧
    n.factorization 17 % 1048576 ≠ 524288 ∧
    n.factorization 17 % 33554432 ≠ 16777216 ∧
    n.factorization 17 % 134217728 ≠ 67108864 := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · exact impossible_seed (d := 2048) h hu he prime_52556480513 (by decide) (by decide) seed_11
  · exact impossible_seed (d := 4096) h hu he prime_4169729 (by decide) (by decide) seed_12
  · exact impossible_seed (d := 8192) h hu he prime_65537 (by decide) (by decide) seed_13
  · exact impossible_fork (d := 16384) h hu (by decide : Nat.Coprime 17787322369 2) (by decide)
      (by decide : Nat.Coprime 5 2) (by decide) (by decide : Nat.Coprime 1778732237 2)
      (by decide) (by decide)
      ⟨prime_17787322369, seed_14, prime_5, by decide, prime_1778732237, by decide, by decide, by decide⟩
  · exact impossible_fork (d := 32768) h hu (by decide : Nat.Coprime 9516181291009 2) (by decide)
      (by decide : Nat.Coprime 5 2) (by decide) (by decide : Nat.Coprime 951618129101 2)
      (by decide) (by decide)
      ⟨Unitary17Level15.prime_9516181291009, Unitary17Level15.seed_15, Unitary17Level15.prime_5, by decide, Unitary17Level15.prime_951618129101, by decide, by decide, by decide⟩
  · exact impossible_fork (d := 65536) h hu (by decide : Nat.Coprime 1060999004161 2) (by decide)
      (by decide : Nat.Coprime 47459 2) (by decide) (by decide : Nat.Coprime 102551 2)
      (by decide) (by decide)
      ⟨prime_1060999004161, seed_16, prime_47459, by decide, prime_102551, by decide, by decide, by decide⟩
  · exact impossible_fork (d := 131072) h hu (by decide : Nat.Coprime 330301441 2) (by decide)
      (by decide : Nat.Coprime 251 2) (by decide) (by decide : Nat.Coprime 17783 2)
      (by decide) (by decide)
      ⟨prime_330301441, seed_17, prime_251, by decide, prime_17783, by decide, by decide, by decide⟩
  · exact impossible_seed (d := 524288) h hu he prime_796870574081 (by decide) (by decide) seed_19
  · exact impossible_seed (d := 16777216) h hu he prime_167772161 (by decide) (by decide) seed_24
  · exact impossible_seed (d := 67108864) h hu he prime_2131914391553 (by decide) (by decide) seed_26

private theorem lift_level_11 {e : ℕ} (hd : 2048 ∣ e) (hr : e % 4096 ≠ 2048) :
    4096 ∣ e := by omega

private theorem lift_level_12 {e : ℕ} (hd : 4096 ∣ e) (hr : e % 8192 ≠ 4096) :
    8192 ∣ e := by omega

private theorem lift_level_13 {e : ℕ} (hd : 8192 ∣ e) (hr : e % 16384 ≠ 8192) :
    16384 ∣ e := by omega

private theorem lift_level_14 {e : ℕ} (hd : 16384 ∣ e) (hr : e % 32768 ≠ 16384) :
    32768 ∣ e := by omega

private theorem lift_level_15 {e : ℕ} (hd : 32768 ∣ e) (hr : e % 65536 ≠ 32768) :
    65536 ∣ e := by omega

private theorem lift_level_16 {e : ℕ} (hd : 65536 ∣ e) (hr : e % 131072 ≠ 65536) :
    131072 ∣ e := by omega

private theorem lift_level_17 {e : ℕ} (hd : 131072 ∣ e) (hr : e % 262144 ≠ 131072) :
    262144 ∣ e := by omega

theorem high_level_divisibility {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 17)
    (he : 2048 ∣ n.factorization 17) : 262144 ∣ n.factorization 17 := by
  obtain ⟨b11,b12,b13,b14,b15,b16,b17,_⟩ :=
    excluded_levels h hu (dvd_trans (by decide : 2 ∣ 2048) he)
  have d12 := lift_level_11 he b11
  have d13 := lift_level_12 d12 b12
  have d14 := lift_level_13 d13 b13
  have d15 := lift_level_14 d14 b14
  have d16 := lift_level_15 d15 b15
  have d17 := lift_level_16 d16 b16
  exact lift_level_17 d17 b17

end Unitary17Levels

namespace Unitary17Levels

/-- An odd divisor that is 2 modulo 3 contains a prime obstruction, without
requiring the divisor itself to be prime. -/
theorem composite_obstruction {n d D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (he : 2 ∣ n.factorization 17) (hodd : ¬ 2 ∣ D) (hres : D % 3 = 2)
    (hdiv : D ∣ 17 ^ d + 1) : n.factorization 17 % (d * 2) ≠ d := by
  obtain ⟨p, hp, hpD, hp3⟩ := Unitary17Transfer.Core1052.exists_prime_mod3 D hres
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hodd hpD
  exact Unitary17Transfer.Erdos1052PowerSources.impossible_seed hn hu he hp hp2 hp3 (hpD.trans hdiv)

/-- A short certificate for the 512-divisibility restriction established in PR 42756. -/
theorem first_divisibility {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (h32 : 32 ∣ n.factorization 17) : 512 ∣ n.factorization 17 := by
  have he := dvd_trans (by decide : 2 ∣ 32) h32
  have c32 := composite_obstruction (d := 32) (D := 1409) hn hu he (by decide) (by decide) (by decide +kernel)
  have c64 := composite_obstruction (d := 64) (D := 138497) hn hu he (by decide) (by decide) (by decide +kernel)
  have c128 := composite_obstruction (d := 128) (D := 3329) hn hu he (by decide) (by decide) (by decide +kernel)
  have c256 := composite_obstruction (d := 256) (D := 416420137483480695801857) hn hu he (by decide) (by decide) (by decide +kernel)
  have d64 : 64 ∣ n.factorization 17 := by omega
  have d128 : 128 ∣ n.factorization 17 := by omega
  have d256 : 256 ∣ n.factorization 17 := by omega
  omega

end Unitary17Levels



namespace Unitary17LowExponents

open Unitary17Transfer.Erdos1052PowerSources
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-- At binary valuation nine or ten the repeated exponent avoids both 3 and 5. -/
theorem no_three_or_five {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 17)
    (hd : 512 ∣ n.factorization 17) (hh : ¬ 2048 ∣ n.factorization 17) :
    ¬ 3 ∣ n.factorization 17 ∧ ¬ 5 ∣ n.factorization 17 := by
  have c3a := impossible_fork (d := 1536) (p := 166560769) (r := 5) (s := 24749) h hu
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by norm_num, by decide +kernel, by norm_num, by decide, by norm_num,
      by decide, by decide, by decide⟩
  have c3b := impossible_fork (d := 3072) (p := 12289) (r := 5) (s := 1229) h hu
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by norm_num, by decide +kernel, by norm_num, by decide, by norm_num,
      by decide, by decide, by decide⟩
  have c5b := impossible_seed (d := 5120) (p := 778241) h hu (by omega)
    (by norm_num) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hz, hs⟩ := simple_of_unique_repeated h.2.ne' hu
  have hzpf := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17), hz, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf ((hu 17).mpr rfl).2.1 hs
  have c5a : n.factorization 17 % (2560*2) ≠ 2560 := by
    intro hm
    have hr := seed_in_P (fun i hi => (hP i hi).1) E
      (by norm_num : Nat.Prime 138241) (by decide) (by decide)
      (lift_plus_factor hm (by decide +kernel : 138241 ∣ 17^2560+1))
    apply no_square_rhs (fun i hi => (hP i hi).1) E (by norm_num : Nat.Prime 13)
      (((by decide : Nat.Coprime 13 2).pow_right _).mul_right
        ((by decide : Nat.Coprime 13 17).pow_right _))
    exact ((by decide : 13^2 ∣ 138241 + 1).trans (Finset.dvd_prod_of_mem (fun i => i+1) hr)).mul_left _
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 512 3).mul_dvd_of_dvd_of_dvd hd hx
    change n.factorization 17 = 1536 * k at hk
    rw [hk] at c3a c3b
    change (1536 * k) % (1536 * 4) ≠ 1536 * 2 at c3b
    rw [Nat.mul_mod_mul_left] at c3a c3b
    have h4 : 4 ∣ k := by omega
    obtain ⟨j, hj⟩ := h4
    exact hh ⟨3 * j, by omega⟩
  · intro hx
    obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 512 5).mul_dvd_of_dvd_of_dvd hd hx
    change n.factorization 17 = 2560 * k at hk
    rw [hk] at c5a c5b
    change (2560 * k) % (2560 * 4) ≠ 2560 * 2 at c5b
    rw [Nat.mul_mod_mul_left] at c5a c5b
    have h4 : 4 ∣ k := by omega
    obtain ⟨j, hj⟩ := h4
    exact hh ⟨5 * j, by omega⟩

end Unitary17LowExponents


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1

/-- Bound the exponent of 2 when the exponent of 17 has 2-adic valuation 9 or 10. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    padicValNat 2 n % 8 = 4 →
    (∃ p ∈ ({5, 11, 23, 47} : Finset ℕ), p ∣ n) →
    512 ∣ n.factorization 17 → ¬ 2048 ∣ n.factorization 17 →
    ¬ 3 ∣ n.factorization 17 → ¬ 5 ∣ n.factorization 17 →
    padicValNat 2 n ≤ A

/-- Bound the number of distinct prime factors in the high-divisibility regime. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    padicValNat 2 n % 8 = 4 →
    (∃ p ∈ ({5, 11, 23, 47} : Finset ℕ), p ∣ n) →
    262144 ∣ n.factorization 17 →
    n.factorization 17 % 1048576 ≠ 524288 →
    n.factorization 17 % 33554432 ≠ 16777216 →
    n.factorization 17 % 134217728 ≠ 67108864 → n.primeFactors.card ≤ K

/-- Subbarao and Warren's fixed-count finiteness theorem yields a uniform bound
on the exponent of 2 for a bounded number of distinct prime factors. -/
theorem dyadic_bound_for_bounded_support (K : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K →
      padicValNat 2 n ≤ B := by
  have hf := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨B, hB⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨B, fun n hn hc => hB ?_⟩
  exact ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hc) ⟨hn, rfl⟩, rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨K, hK⟩
  obtain ⟨B, hB⟩ := dyadic_bound_for_bounded_support K
  refine ⟨max A B, ?_⟩
  intro n hn hu h32 ha hp
  have h32d := Nat.dvd_of_mod_eq_zero h32
  by_cases hdiv : 2048 ∣ n.factorization 17
  · have hbig := Unitary17Levels.high_level_divisibility hn hu hdiv
    obtain ⟨_, _, _, _, _, _, _, h19, h24, h26⟩ :=
      Unitary17Levels.excluded_levels hn hu (dvd_trans (by decide : 2 ∣ 32) h32d)
    exact (hB n hn (hK n hn hu ha hp hbig h19 h24 h26)).trans (le_max_right _ _)
  · have hs := Unitary17Levels.first_divisibility hn hu h32d
    obtain ⟨h3, h5⟩ := Unitary17LowExponents.no_three_or_five hn hu hs hdiv
    exact (hA n hn hu ha hp hs hdiv h3 h5).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1
