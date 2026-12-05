import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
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

theorem rule19 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (E : (2^a+1)*(1+19^e)*(∏ i ∈ P, (i+1)) =
      2^(a+1)*19^e*(∏ i ∈ P,i)) : e % 128 ≠ 64 := by
  intro he
  have h0 : 36097 ∣ 19^e+1 := lift_plus_factor (d := 64) he (by decide)
  have h1 := seed_in_P hP E (r := 36097) (by norm_num) (by decide) (by decide) h0
  have h2 := child_in_P hP E h1 (q := 18049) (by norm_num) (by decide) (by decide) (by decide)
  apply no_square_rhs hP E Nat.prime_five
    (((by decide : Nat.Coprime 5 2).pow_right _).mul_right ((by decide : Nat.Coprime 5 19).pow_right _))
  exact ((show 5^2 ∣ 18049+1 by decide).trans (Finset.dvd_prod_of_mem (fun i => i+1) h2)).mul_left _

theorem rule11 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (E : (2^a+1)*(1+11^e)*(∏ i ∈ P, (i+1)) =
      2^(a+1)*11^e*(∏ i ∈ P,i)) : e % 256 ≠ 128 := by
  intro he
  have h0 : 15361 ∣ 11^e+1 := lift_plus_factor (d := 128) he (by decide)
  have h1 := seed_in_P hP E (r := 15361) (by norm_num) (by decide) (by decide) h0
  have h2 := child_in_P hP E h1 (q := 7681) (by norm_num) (by decide) (by decide) (by decide)
  have hr := child_in_P hP E h2 (q := 23) (by norm_num) (by decide) (by decide) (by decide)
  have hq := child_in_P hP E h2 (q := 167) (by norm_num) (by decide) (by decide) (by decide)
  apply no_square_rhs hP E Nat.prime_three
    (((by decide : Nat.Coprime 3 2).pow_right _).mul_right ((by decide : Nat.Coprime 3 11).pow_right _))
  exact (square_from_sources P (·+1) (h := 3) hr hq (by decide) (by decide) (by decide)).mul_left _

theorem nineteen32 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (E : (2^a+1)*(1+19^e)*(∏ i ∈ P, (i+1)) =
      2^(a+1)*19^e*(∏ i ∈ P,i)) : e % 64 ≠ 32 := by
  intro he
  have h0 : 151681 ∣ 19^e+1 := lift_plus_factor (d := 32) he (by decide)
  have h1 := seed_in_P hP E (r := 151681) (by norm_num) (by decide) (by decide) h0
  have h2 := child_in_P hP E h1 (q := 149) (by norm_num) (by decide) (by decide) (by decide)
  apply no_square_rhs hP E Nat.prime_five
    (((by decide : Nat.Coprime 5 2).pow_right _).mul_right ((by decide : Nat.Coprime 5 19).pow_right _))
  exact ((show 5^2 ∣ 149+1 by decide).trans (Finset.dvd_prod_of_mem (fun i => i+1) h2)).mul_left _

theorem nineteen128 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (E : (2^a+1)*(1+19^e)*(∏ i ∈ P, (i+1)) =
      2^(a+1)*19^e*(∏ i ∈ P,i)) : e % 256 ≠ 128 := by
  intro he
  have h0 : 257 ∣ 19^e+1 := lift_plus_factor (d := 128) he (by decide)
  have h1 := seed_in_P hP E (r := 257) (by norm_num) (by decide) (by decide) h0
  have h2 := child_in_P hP E h1 (q := 43) (by norm_num) (by decide) (by decide) (by decide)
  have h3 := child_in_P hP E h2 (q := 11) (by norm_num) (by decide) (by decide) (by decide)
  apply no_square_rhs hP E Nat.prime_three
    (((by decide : Nat.Coprime 3 2).pow_right _).mul_right ((by decide : Nat.Coprime 3 19).pow_right _))
  exact (square_from_sources P (·+1) (h := 3) h1 h3 (by decide) (by decide) (by decide)).mul_left _

set_option maxRecDepth 8000 in
theorem nineteen256 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (E : (2^a+1)*(1+19^e)*(∏ i ∈ P, (i+1)) =
      2^(a+1)*19^e*(∏ i ∈ P,i)) : e % 512 ≠ 256 := by
  intro he
  have h0 : 23258113 ∣ 19^e+1 := lift_plus_factor (d := 256) he (by decide)
  have h1 := seed_in_P hP E (r := 23258113) (by norm_num) (by decide) (by decide) h0
  have h2 := child_in_P hP E h1 (q := 11) (by norm_num) (by decide) (by decide) (by decide)
  have h3 := child_in_P hP E h1 (q := 587) (by norm_num) (by decide) (by decide) (by decide)
  apply no_square_rhs hP E Nat.prime_three
    (((by decide : Nat.Coprime 3 2).pow_right _).mul_right ((by decide : Nat.Coprime 3 19).pow_right _))
  exact (square_from_sources P (·+1) (h := 3) h2 h3 (by decide) (by decide) (by decide)).mul_left _

theorem nineteen_dvd512 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (E : (2^a+1)*(1+19^e)*(∏ i ∈ P, (i+1)) =
      2^(a+1)*19^e*(∏ i ∈ P,i)) (he : 32 ∣ e) : 512 ∣ e := by
  have h5 := nineteen32 hP E
  have h6 := rule19 hP E
  have h7 := nineteen128 hP E
  have h8 := nineteen256 hP E
  omega

end Erdos1052PowerSources

namespace Core1052
-- Certificate construction follows the project's Lucas tests, by @adammcarter.
private theorem num_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : (c : ZMod p) ≠ 1 := by
  intro eq
  apply h
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using eq)

theorem prime_156901 : Nat.Prime 156901 := by
  refine lucas_primality 156901 (6 : ZMod 156901) ?_ (fun q hq hd => ?_)
  · rw [show 156901-1 = 156900 from by decide]
    reduce_mod_char
  · have eq : 156901-1 = [2^2, 3^1, 5^2, 523^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (156901-1) / 2 = 78450 from by decide]
      have val : (6 : ZMod 156901) ^ 78450 = ((156900 : ℕ) : ZMod 156901) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (156901-1) / 3 = 52300 from by decide]
      have val : (6 : ZMod 156901) ^ 52300 = ((78974 : ℕ) : ZMod 156901) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (156901-1) / 5 = 31380 from by decide]
      have val : (6 : ZMod 156901) ^ 31380 = ((54551 : ℕ) : ZMod 156901) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 523)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (156901-1) / 523 = 300 from by decide]
      have val : (6 : ZMod 156901) ^ 300 = ((124679 : ℕ) : ZMod 156901) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)

theorem prime_46146251 : Nat.Prime 46146251 := by
  refine lucas_primality 46146251 (6 : ZMod 46146251) ?_ (fun q hq hd => ?_)
  · rw [show 46146251-1 = 46146250 from by decide]
    reduce_mod_char
  · have eq : 46146251-1 = [2^1, 5^4, 19^1, 29^1, 67^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46146251-1) / 2 = 23073125 from by decide]
      have val : (6 : ZMod 46146251) ^ 23073125 = ((46146250 : ℕ) : ZMod 46146251) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46146251-1) / 5 = 9229250 from by decide]
      have val : (6 : ZMod 46146251) ^ 9229250 = ((35257773 : ℕ) : ZMod 46146251) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46146251-1) / 19 = 2428750 from by decide]
      have val : (6 : ZMod 46146251) ^ 2428750 = ((8443714 : ℕ) : ZMod 46146251) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46146251-1) / 29 = 1591250 from by decide]
      have val : (6 : ZMod 46146251) ^ 1591250 = ((9858143 : ℕ) : ZMod 46146251) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46146251-1) / 67 = 688750 from by decide]
      have val : (6 : ZMod 46146251) ^ 688750 = ((21239450 : ℕ) : ZMod 46146251) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)

theorem prime_316955440822738177 : Nat.Prime 316955440822738177 := by
  refine lucas_primality 316955440822738177 (5 : ZMod 316955440822738177) ?_ (fun q hq hd => ?_)
  · rw [show 316955440822738177-1 = 316955440822738176 from by decide]
    reduce_mod_char
  · have eq : 316955440822738177-1 = [2^8, 3^2, 19^1, 156901^1, 46146251^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (316955440822738177-1) / 2 = 158477720411369088 from by decide]
      have val : (5 : ZMod 316955440822738177) ^ 158477720411369088 = ((316955440822738176 : ℕ) : ZMod 316955440822738177) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (316955440822738177-1) / 3 = 105651813607579392 from by decide]
      have val : (5 : ZMod 316955440822738177) ^ 105651813607579392 = ((114895156567427293 : ℕ) : ZMod 316955440822738177) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (316955440822738177-1) / 19 = 16681865306459904 from by decide]
      have val : (5 : ZMod 316955440822738177) ^ 16681865306459904 = ((13061122014418244 : ℕ) : ZMod 316955440822738177) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq prime_156901).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (316955440822738177-1) / 156901 = 2020098283776 from by decide]
      have val : (5 : ZMod 316955440822738177) ^ 2020098283776 = ((137081535830275410 : ℕ) : ZMod 316955440822738177) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq prime_46146251).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (316955440822738177-1) / 46146251 = 6868498176 from by decide]
      have val : (5 : ZMod 316955440822738177) ^ 6868498176 = ((20192064351579514 : ℕ) : ZMod 316955440822738177) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)

theorem chain_11_64 : Nat.Prime 316955440822738177 ∧ 316955440822738177 ∣ 11^64+1 ∧
    Nat.Prime 251 ∧ 251 ∣ 316955440822738177+1 ∧ 9 ∣ 251+1 := by
  exact ⟨prime_316955440822738177, by decide +kernel, by norm_num, by decide +kernel, by decide⟩
end Core1052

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

/-- The prime 257 is 2 modulo 3 and divides 19^128+1.  It therefore
excludes every exponent of 19 congruent to 128 modulo 256. -/
theorem no_19_exp_128 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 19) :
    n.factorization 19 % 256 ≠ 128 := by
  intro hmod
  let a := n.factorization 19
  have hmul : a = 128 * (2*(a / 256)+1) := by dsimp [a]; omega
  have he : 2 ∣ a := by omega
  have base : 257 ∣ (19 : ℕ)^128 + 1 := by decide +kernel
  have ho : Odd (2*(a/256)+1) := ⟨a/256,rfl⟩
  have hhigh : (19:ℕ)^128 + 1 ∣ 19^a + 1 := by
    calc (19:ℕ)^128 + 1 ∣ (19^128)^(2*(a/256)+1) + 1^(2*(a/256)+1) :=
      ho.nat_add_dvd_pow_add_pow (19^128) 1
      _ = 19^a + 1 := by rw [one_pow, ← pow_mul, ← hmul]
  have hbad := unitary_even_source h huniq (by decide) he
    (by norm_num : Nat.Prime 257) (by decide) (base.trans hhigh)
  omega

end Core1052

namespace Core1052

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
theorem no_11_exp_64 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 11) :
    n.factorization 11 % 128 ≠ 64 := by
  intro hmod
  let e := n.factorization 11
  have hmul : e = 64 * (2*(e / 128)+1) := by dsimp [e]; omega
  have ho : Odd (2*(e/128)+1) := ⟨e/128,rfl⟩
  have hlift : (11:ℕ)^64 + 1 ∣ 11^e + 1 := by
    calc (11:ℕ)^64 + 1 ∣ (11^64)^(2*(e/128)+1) + 1^(2*(e/128)+1) :=
      ho.nat_add_dvd_pow_add_pow (11^64) 1
      _ = 11^e + 1 := by rw [one_pow, ← pow_mul, ← hmul]
  let P := 316955440822738177
  obtain ⟨hP, hbase, hq, hchild, htail⟩ := chain_11_64
  have hn := h.2.ne'
  have bal := prod_eq_two_mul h
  have src {r : ℕ} (hr : r.Prime) (hrd : r ∣ n) : 1+r^(n.factorization r) ∣ 2*n := by
    rw [← bal]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hr,hrd,hn⟩)
  have unscale {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (hrd : r ∣ 2*n) : r ∣ n :=
    (hr.dvd_mul.mp hrd).resolve_left (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  have simpExp {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (h11 : r ≠ 11) (hd : r ∣ n) :
      n.factorization r = 1 := by
    have h1 := (hr.dvd_iff_one_le_factorization hn).mp hd
    by_contra hne
    exact h11 ((huniq r).mp ⟨hr,h2,(hr.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
  obtain ⟨hz, _, hzs⟩ := (huniq 11).mpr rfl
  have hzdiv : 11 ∣ n := (dvd_pow_self 11 (by decide : 2 ≠ 0)).trans hzs
  have hsrc11 : 11^e+1 ∣ 2*n := by simpa [e, Nat.add_comm] using src hz hzdiv
  have hPn : P ∣ n := unscale hP (by decide) (hbase.trans (hlift.trans hsrc11))
  have eP : n.factorization P = 1 := simpExp hP (by decide) (by decide) hPn
  have hsrcP : P+1 ∣ 2*n := by simpa [eP, Nat.add_comm] using src (show P.Prime from hP) hPn
  have h251 : 251 ∣ n := unscale hq (by decide) (hchild.trans hsrcP)
  have eq251 : n.factorization 251 = 1 := simpExp hq (by decide) (by decide) h251
  have hsrc251 : 251+1 ∣ 2*n := by simpa [eq251, Nat.add_comm] using src hq h251
  have h9 := htail.trans hsrc251
  have hnine : 3^2 ∣ n := by omega
  have absurd := (huniq 3).mp ⟨Nat.prime_three, by decide, hnine⟩
  omega

end Core1052

namespace Core1052

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
open Erdos1052PowerSources

theorem unitary_11_dvd512 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h32 : 32 ∣ n.factorization 11) : 512 ∣ n.factorization 11 := by
  let e := n.factorization 11
  have heven : 2 ∣ e := dvd_trans (by decide : 2 ∣ 32) h32
  have block {d p : ℕ} (pr : p.Prime) (hp2 : p ≠ 2) (hp3 : p%3 = 2)
      (hb : p ∣ 11^d+1) : e % (d*2) ≠ d := by
    intro hr
    have hbad := unitary_even_source h hS (by decide) heven pr hp2 (lift_plus_factor hr hb)
    omega
  have m5 := block (d := 32) (p := 257) (by norm_num) (by decide) (by decide) (by decide +kernel)
  have m6 := no_11_exp_64 h hS
  have m8 := block (d := 256) (p := 15190529) (by norm_num) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 11),hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf ((hS 11).mpr rfl).2.1 hs
  have m7 := rule11 (fun p hp => (hP p hp).1) E
  dsimp [e] at m5 m8
  omega

end Core1052

namespace Erdos1052PowerSources

private theorem not_one_residue {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  exact h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

theorem prime2191178753 : Nat.Prime 2191178753 := by
  refine lucas_primality 2191178753 (3 : ZMod 2191178753) ?_ (fun q hq hd => ?_)
  · rw [show 2191178753 - 1 = 2191178752 by decide]
    reduce_mod_char
  · have hf : 2191178753 - 1 = [2^10,7^1,29^1,83^1,127^1].prod := by decide
    rw [hf] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2191178753 - 1)/2 = 1095589376 by decide]
      have hpow : (3 : ZMod 2191178753) ^ 1095589376 = ((2191178752 : ℕ) : ZMod 2191178753) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact not_one_residue (by decide)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2191178753 - 1)/7 = 313025536 by decide]
      have hpow : (3 : ZMod 2191178753) ^ 313025536 = ((120229695 : ℕ) : ZMod 2191178753) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact not_one_residue (by decide)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2191178753 - 1)/29 = 75557888 by decide]
      have hpow : (3 : ZMod 2191178753) ^ 75557888 = ((1332975504 : ℕ) : ZMod 2191178753) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact not_one_residue (by decide)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2191178753 - 1)/83 = 26399744 by decide]
      have hpow : (3 : ZMod 2191178753) ^ 26399744 = ((536449332 : ℕ) : ZMod 2191178753) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact not_one_residue (by decide)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2191178753 - 1)/127 = 17253376 by decide]
      have hpow : (3 : ZMod 2191178753) ^ 17253376 = ((554426059 : ℕ) : ZMod 2191178753) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact not_one_residue (by decide)

theorem nineteen_square_source {P : Finset ℕ} {a e q : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (E : (2^a+1)*(1+19^e)*(∏ i ∈ P, (i+1)) =
      2^(a+1)*19^e*(∏ i ∈ P,i)) (hq : q ∈ P) (hd : 9 ∣ q+1) : False := by
  apply no_square_rhs hP E Nat.prime_three
    (((by decide : Nat.Coprime 3 2).pow_right _).mul_right ((by decide : Nat.Coprime 3 19).pow_right _))
  exact (hd.trans (Finset.dvd_prod_of_mem (fun i => i+1) hq)).mul_left _

theorem nineteen_dvd4096 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (E : (2^a+1)*(1+19^e)*(∏ i ∈ P, (i+1)) =
      2^(a+1)*19^e*(∏ i ∈ P,i)) (he : 32 ∣ e) : 4096 ∣ e := by
  have h₀ := nineteen_dvd512 hP E he
  have h₉ : e%1024 ≠ 512 := by
    intro h
    have hd : 2191178753 ∣ 19^e+1 := lift_plus_factor (d := 512) h (by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char)
    have hq := seed_in_P hP E prime2191178753 (by decide) (by decide) hd
    exact nineteen_square_source hP E hq (by decide)
  have h₁₀ : e%2048 ≠ 1024 := by
    intro h
    have hd : 786433 ∣ 19^e+1 := lift_plus_factor (d := 1024) h (by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char)
    have hq := seed_in_P hP E (r := 786433) (by norm_num) (by decide) (by decide) hd
    have hc := child_in_P hP E hq (q := 35747) (by norm_num) (by decide) (by decide) (by decide)
    exact nineteen_square_source hP E hc (by decide)
  have h₁₁ : e%4096 ≠ 2048 := by
    intro h
    have hd : 286721 ∣ 19^e+1 := lift_plus_factor (d := 2048) h (by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char)
    have hq := seed_in_P hP E (r := 286721) (by norm_num) (by decide) (by decide) hd
    exact nineteen_square_source hP E hq (by decide)
  omega

end Erdos1052PowerSources

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

namespace Erdos1052PowerSources

/-- Transfer any obstruction proved from the balance to the precise unitary-perfect input. -/
theorem apply_balance_obstruction {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (R : ℕ → Prop) (caseproof : ∀ {P : Finset ℕ} {a e : ℕ},
      (∀ i ∈ P, i.Prime) →
      (2^a+1)*(1+z^e)*(∏ i ∈ P, (i+1)) = 2^(a+1)*z^e*(∏ i ∈ P, i) → R e) :
    R (n.factorization z) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf ((hS z).mpr rfl).2.1 hs
  exact caseproof (fun i hi => (hP i hi).1) E

theorem exclude19 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) :
    n.factorization 19 % 128 ≠ 64 :=
  apply_balance_obstruction h (by decide) hS (fun e => e % 128 ≠ 64) rule19

theorem exclude11 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) :
    n.factorization 11 % 256 ≠ 128 :=
  apply_balance_obstruction h (by decide) hS (fun e => e % 256 ≠ 128) rule11

theorem unitary_19_dvd512 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) :
    32 ∣ n.factorization 19 → 512 ∣ n.factorization 19 :=
  apply_balance_obstruction h (by decide) hS (fun e => 32 ∣ e → 512 ∣ e) nineteen_dvd512

theorem unitary_19_dvd4096 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) :
    32 ∣ n.factorization 19 → 4096 ∣ n.factorization 19 :=
  apply_balance_obstruction h (by decide) hS (fun e => 32 ∣ e → 4096 ∣ e) nineteen_dvd4096

end Erdos1052PowerSources

namespace Core1052
-- Certificate construction follows the project's Lucas tests, by @adammcarter.
private theorem k8_num_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : (c : ZMod p) ≠ 1 := by
  intro eq
  apply h
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using eq)

private theorem k8prime_93151 : Nat.Prime 93151 := by
  refine lucas_primality 93151 (3 : ZMod 93151) ?_ (fun q hq hd => ?_)
  · rw [show 93151-1 = 93150 from by decide]
    reduce_mod_char
  · have eq : 93151-1 = [2^1, 3^4, 5^2, 23^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (93151-1) / 2 = 46575 from by decide]
      have val : (3 : ZMod 93151) ^ 46575 = ((93150 : ℕ) : ZMod 93151) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (93151-1) / 3 = 31050 from by decide]
      have val : (3 : ZMod 93151) ^ 31050 = ((807 : ℕ) : ZMod 93151) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (93151-1) / 5 = 18630 from by decide]
      have val : (3 : ZMod 93151) ^ 18630 = ((15125 : ℕ) : ZMod 93151) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (93151-1) / 23 = 4050 from by decide]
      have val : (3 : ZMod 93151) ^ 4050 = ((18539 : ℕ) : ZMod 93151) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

private theorem k8prime_9315101 : Nat.Prime 9315101 := by
  refine lucas_primality 9315101 (2 : ZMod 9315101) ?_ (fun q hq hd => ?_)
  · rw [show 9315101-1 = 9315100 from by decide]
    reduce_mod_char
  · have eq : 9315101-1 = [2^2, 5^2, 93151^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9315101-1) / 2 = 4657550 from by decide]
      have val : (2 : ZMod 9315101) ^ 4657550 = ((9315100 : ℕ) : ZMod 9315101) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9315101-1) / 5 = 1863020 from by decide]
      have val : (2 : ZMod 9315101) ^ 1863020 = ((434888 : ℕ) : ZMod 9315101) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq k8prime_93151).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9315101-1) / 93151 = 100 from by decide]
      have val : (2 : ZMod 9315101) ^ 100 = ((6225120 : ℕ) : ZMod 9315101) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

private theorem k8prime_55890607 : Nat.Prime 55890607 := by
  refine lucas_primality 55890607 (3 : ZMod 55890607) ?_ (fun q hq hd => ?_)
  · rw [show 55890607-1 = 55890606 from by decide]
    reduce_mod_char
  · have eq : 55890607-1 = [2^1, 3^1, 9315101^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (55890607-1) / 2 = 27945303 from by decide]
      have val : (3 : ZMod 55890607) ^ 27945303 = ((55890606 : ℕ) : ZMod 55890607) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (55890607-1) / 3 = 18630202 from by decide]
      have val : (3 : ZMod 55890607) ^ 18630202 = ((53200357 : ℕ) : ZMod 55890607) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq k8prime_9315101).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (55890607-1) / 9315101 = 6 from by decide]
      have val : (3 : ZMod 55890607) ^ 6 = ((729 : ℕ) : ZMod 55890607) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

private theorem k8prime_40005155116033 : Nat.Prime 40005155116033 := by
  refine lucas_primality 40005155116033 (5 : ZMod 40005155116033) ?_ (fun q hq hd => ?_)
  · rw [show 40005155116033-1 = 40005155116032 from by decide]
    reduce_mod_char
  · have eq : 40005155116033-1 = [2^10, 3^1, 233^1, 55890607^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (40005155116033-1) / 2 = 20002577558016 from by decide]
      have val : (5 : ZMod 40005155116033) ^ 20002577558016 = ((40005155116032 : ℕ) : ZMod 40005155116033) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (40005155116033-1) / 3 = 13335051705344 from by decide]
      have val : (5 : ZMod 40005155116033) ^ 13335051705344 = ((2790893439542 : ℕ) : ZMod 40005155116033) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 233)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (40005155116033-1) / 233 = 171695944704 from by decide]
      have val : (5 : ZMod 40005155116033) ^ 171695944704 = ((16535135952866 : ℕ) : ZMod 40005155116033) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq k8prime_55890607).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (40005155116033-1) / 55890607 = 715776 from by decide]
      have val : (5 : ZMod 40005155116033) ^ 715776 = ((1252559755341 : ℕ) : ZMod 40005155116033) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

private theorem k8prime_39847 : Nat.Prime 39847 := by
  refine lucas_primality 39847 (5 : ZMod 39847) ?_ (fun q hq hd => ?_)
  · rw [show 39847-1 = 39846 from by decide]
    reduce_mod_char
  · have eq : 39847-1 = [2^1, 3^1, 29^1, 229^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (39847-1) / 2 = 19923 from by decide]
      have val : (5 : ZMod 39847) ^ 19923 = ((39846 : ℕ) : ZMod 39847) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (39847-1) / 3 = 13282 from by decide]
      have val : (5 : ZMod 39847) ^ 13282 = ((20906 : ℕ) : ZMod 39847) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (39847-1) / 29 = 1374 from by decide]
      have val : (5 : ZMod 39847) ^ 1374 = ((23386 : ℕ) : ZMod 39847) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 229)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (39847-1) / 229 = 174 from by decide]
      have val : (5 : ZMod 39847) ^ 174 = ((14146 : ℕ) : ZMod 39847) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

private theorem k8prime_398471 : Nat.Prime 398471 := by
  refine lucas_primality 398471 (13 : ZMod 398471) ?_ (fun q hq hd => ?_)
  · rw [show 398471-1 = 398470 from by decide]
    reduce_mod_char
  · have eq : 398471-1 = [2^1, 5^1, 39847^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (398471-1) / 2 = 199235 from by decide]
      have val : (13 : ZMod 398471) ^ 199235 = ((398470 : ℕ) : ZMod 398471) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (398471-1) / 5 = 79694 from by decide]
      have val : (13 : ZMod 398471) ^ 79694 = ((162699 : ℕ) : ZMod 398471) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq k8prime_39847).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (398471-1) / 39847 = 10 from by decide]
      have val : (13 : ZMod 398471) ^ 10 = ((276921 : ℕ) : ZMod 398471) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

private theorem k8prime_110569 : Nat.Prime 110569 := by
  refine lucas_primality 110569 (29 : ZMod 110569) ?_ (fun q hq hd => ?_)
  · rw [show 110569-1 = 110568 from by decide]
    reduce_mod_char
  · have eq : 110569-1 = [2^3, 3^1, 17^1, 271^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (110569-1) / 2 = 55284 from by decide]
      have val : (29 : ZMod 110569) ^ 55284 = ((110568 : ℕ) : ZMod 110569) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (110569-1) / 3 = 36856 from by decide]
      have val : (29 : ZMod 110569) ^ 36856 = ((16455 : ℕ) : ZMod 110569) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (110569-1) / 17 = 6504 from by decide]
      have val : (29 : ZMod 110569) ^ 6504 = ((100318 : ℕ) : ZMod 110569) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 271)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (110569-1) / 271 = 408 from by decide]
      have val : (29 : ZMod 110569) ^ 408 = ((100240 : ℕ) : ZMod 110569) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

private theorem k8prime_50198327 : Nat.Prime 50198327 := by
  refine lucas_primality 50198327 (5 : ZMod 50198327) ?_ (fun q hq hd => ?_)
  · rw [show 50198327-1 = 50198326 from by decide]
    reduce_mod_char
  · have eq : 50198327-1 = [2^1, 227^1, 110569^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (50198327-1) / 2 = 25099163 from by decide]
      have val : (5 : ZMod 50198327) ^ 25099163 = ((50198326 : ℕ) : ZMod 50198327) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 227)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (50198327-1) / 227 = 221138 from by decide]
      have val : (5 : ZMod 50198327) ^ 221138 = ((41870442 : ℕ) : ZMod 50198327) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq k8prime_110569).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (50198327-1) / 110569 = 454 from by decide]
      have val : (5 : ZMod 50198327) ^ 454 = ((18663889 : ℕ) : ZMod 50198327) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

theorem chain_13_256 : Nat.Prime 40005155116033 ∧ 40005155116033 ∣ 13^256+1 ∧
    Nat.Prime 398471 ∧ 398471 ∣ 40005155116033+1 ∧ Nat.Prime 50198327 ∧ 50198327 ∣ 40005155116033+1 ∧
    3 ∣ 398471+1 ∧ 3 ∣ 50198327+1 := by
  exact ⟨k8prime_40005155116033, by decide +kernel, k8prime_398471, by decide,
    k8prime_50198327, by decide, by decide, by decide⟩

private theorem k8prime_146477 : Nat.Prime 146477 := by
  refine lucas_primality 146477 (2 : ZMod 146477) ?_ (fun q hq hd => ?_)
  · rw [show 146477-1 = 146476 from by decide]
    reduce_mod_char
  · have eq : 146477-1 = [2^2, 11^1, 3329^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (146477-1) / 2 = 73238 from by decide]
      have val : (2 : ZMod 146477) ^ 73238 = ((146476 : ℕ) : ZMod 146477) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (146477-1) / 11 = 13316 from by decide]
      have val : (2 : ZMod 146477) ^ 13316 = ((108096 : ℕ) : ZMod 146477) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3329)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (146477-1) / 3329 = 44 from by decide]
      have val : (2 : ZMod 146477) ^ 44 = ((117244 : ℕ) : ZMod 146477) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

private theorem k8prime_6115414751 : Nat.Prime 6115414751 := by
  refine lucas_primality 6115414751 (19 : ZMod 6115414751) ?_ (fun q hq hd => ?_)
  · rw [show 6115414751-1 = 6115414750 from by decide]
    reduce_mod_char
  · have eq : 6115414751-1 = [2^1, 5^3, 167^1, 146477^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6115414751-1) / 2 = 3057707375 from by decide]
      have val : (19 : ZMod 6115414751) ^ 3057707375 = ((6115414750 : ℕ) : ZMod 6115414751) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6115414751-1) / 5 = 1223082950 from by decide]
      have val : (19 : ZMod 6115414751) ^ 1223082950 = ((2820634584 : ℕ) : ZMod 6115414751) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 167)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6115414751-1) / 167 = 36619250 from by decide]
      have val : (19 : ZMod 6115414751) ^ 36619250 = ((2596370914 : ℕ) : ZMod 6115414751) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq k8prime_146477).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6115414751-1) / 146477 = 41750 from by decide]
      have val : (19 : ZMod 6115414751) ^ 41750 = ((4389909166 : ℕ) : ZMod 6115414751) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

private theorem k8prime_150292432920577 : Nat.Prime 150292432920577 := by
  refine lucas_primality 150292432920577 (5 : ZMod 150292432920577) ?_ (fun q hq hd => ?_)
  · rw [show 150292432920577-1 = 150292432920576 from by decide]
    reduce_mod_char
  · have eq : 150292432920577-1 = [2^13, 3^1, 6115414751^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (150292432920577-1) / 2 = 75146216460288 from by decide]
      have val : (5 : ZMod 150292432920577) ^ 75146216460288 = ((150292432920576 : ℕ) : ZMod 150292432920577) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (150292432920577-1) / 3 = 50097477640192 from by decide]
      have val : (5 : ZMod 150292432920577) ^ 50097477640192 = ((56016727628818 : ℕ) : ZMod 150292432920577) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq k8prime_6115414751).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (150292432920577-1) / 6115414751 = 24576 from by decide]
      have val : (5 : ZMod 150292432920577) ^ 24576 = ((72388654544938 : ℕ) : ZMod 150292432920577) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

private theorem k8prime_5717 : Nat.Prime 5717 := by
  refine lucas_primality 5717 (2 : ZMod 5717) ?_ (fun q hq hd => ?_)
  · rw [show 5717-1 = 5716 from by decide]
    reduce_mod_char
  · have eq : 5717-1 = [2^2, 1429^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5717-1) / 2 = 2858 from by decide]
      have val : (2 : ZMod 5717) ^ 2858 = ((5716 : ℕ) : ZMod 5717) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1429)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5717-1) / 1429 = 4 from by decide]
      have val : (2 : ZMod 5717) ^ 4 = ((16 : ℕ) : ZMod 5717) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

private theorem k8prime_43721 : Nat.Prime 43721 := by
  refine lucas_primality 43721 (3 : ZMod 43721) ?_ (fun q hq hd => ?_)
  · rw [show 43721-1 = 43720 from by decide]
    reduce_mod_char
  · have eq : 43721-1 = [2^3, 5^1, 1093^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (43721-1) / 2 = 21860 from by decide]
      have val : (3 : ZMod 43721) ^ 21860 = ((43720 : ℕ) : ZMod 43721) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (43721-1) / 5 = 8744 from by decide]
      have val : (3 : ZMod 43721) ^ 8744 = ((532 : ℕ) : ZMod 43721) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1093)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (43721-1) / 1093 = 40 from by decide]
      have val : (3 : ZMod 43721) ^ 40 = ((25699 : ℕ) : ZMod 43721) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

private theorem k8prime_87443 : Nat.Prime 87443 := by
  refine lucas_primality 87443 (2 : ZMod 87443) ?_ (fun q hq hd => ?_)
  · rw [show 87443-1 = 87442 from by decide]
    reduce_mod_char
  · have eq : 87443-1 = [2^1, 43721^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (87443-1) / 2 = 43721 from by decide]
      have val : (2 : ZMod 87443) ^ 43721 = ((87442 : ℕ) : ZMod 87443) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq k8prime_43721).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (87443-1) / 43721 = 2 from by decide]
      have val : (2 : ZMod 87443) ^ 2 = ((4 : ℕ) : ZMod 87443) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact k8_num_ne_one (by decide)

theorem chain_17_256 : Nat.Prime 150292432920577 ∧ 150292432920577 ∣ 17^256+1 ∧
    Nat.Prime 5717 ∧ 5717 ∣ 150292432920577+1 ∧ Nat.Prime 87443 ∧ 87443 ∣ 150292432920577+1 ∧
    3 ∣ 5717+1 ∧ 3 ∣ 87443+1 := by
  exact ⟨k8prime_150292432920577, by decide +kernel, k8prime_5717, by decide,
    k8prime_87443, by decide, by decide, by decide⟩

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

private theorem prime_coprime_base {q z d : ℕ} (hq : q.Prime) (hd : d ≠ 0)
    (hqd : q ∣ z^d+1) : q.Coprime z := by
  apply hq.coprime_iff_not_dvd.mpr
  intro hqz
  exact hq.not_dvd_one ((Nat.dvd_add_right (hqz.trans (dvd_pow_self z hd))).mp hqd)

include hP E in
/-- If a 2 mod 3 seed prime has a cofactor which is 2 mod 3 after division by
twice the seed prime, there are either two different sources of 3, or a repeated
factor in the seed itself. Both contradict the unitary balance. -/
theorem block_two_mod_three_seed {d p : ℕ} (hd : d ≠ 0) (hp : p.Prime)
    (hp2 : p.Coprime 2) (hp3 : p % 3 = 2) (hz3 : Nat.Coprime 3 z)
    (hw : (2*p)*((z^d+1)/(2*p)) = z^d+1)
    (hwodd : ¬ 2 ∣ (z^d+1)/(2*p)) (hw3 : ((z^d+1)/(2*p)) % 3 = 2) :
    e % (d*2) ≠ d := by
  intro he
  let w := (z^d+1)/(2*p)
  have hw' : (2*p)*w = z^d+1 := hw
  obtain ⟨q,hq,hqw,hq3⟩ := Core1052.exists_prime_mod3 w hw3
  have hpd : p ∣ z^d+1 := hw' ▸ (dvd_mul_left p 2).mul_right w
  have hqd : q ∣ z^d+1 := hw' ▸ hqw.mul_left (2*p)
  have hpz := prime_coprime_base hp hd hpd
  have hq2 : q.Coprime 2 := by
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have eqtwo := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
    exact hwodd (show 2 ∣ w by simpa only [← eqtwo] using hqw)
  by_cases same : q = p
  · subst q
    have hsq : p^2 ∣ z^d+1 := by
      rw [← hw',pow_two]
      exact Nat.mul_dvd_mul (dvd_mul_left p 2) hqw
    have hsqe := lift_plus_factor he hsq
    rw [Nat.add_comm] at hsqe
    apply no_square_rhs hP E hp ((hp2.pow_right _).mul_right (hpz.pow_right _))
    exact (hsqe.mul_left _).mul_right _
  · have pm := seed_in_P hP E hp hp2 hpz (lift_plus_factor he hpd)
    have qm := seed_in_P hP E hq hq2 (prime_coprime_base hq hd hqd) (lift_plus_factor he hqd)
    exact three_source_conflict hP E hz3 pm qm same (by omega) (by omega)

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

theorem thirteen_dvd512 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (E : (2^a+1)*(1+13^e)*(∏ i ∈ P, (i+1)) =
      2^(a+1)*13^e*(∏ i ∈ P, i)) (he : 32 ∣ e) : 512 ∣ e := by
  have m32 := block_two_mod_three_seed hP E (d := 32) (p := 1601)
    (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m64 := block_two_mod_three_seed hP E (d := 64) (p := 257)
    (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m128 := block_three_fork hP E (d := 128) (p := 96769) (r := 5) (s := 9677)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by exact ⟨by norm_num, by decide +kernel, by norm_num, by decide, by norm_num, by decide, by decide, by decide⟩)
  have m256 := block_three_fork hP E (d := 256) (p := 40005155116033) (r := 398471) (s := 50198327)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) Core1052.chain_13_256
  omega

theorem unitary_13_dvd512 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 13)
    (h32 : 32 ∣ n.factorization 13) : 512 ∣ n.factorization 13 := by
  obtain ⟨hz, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 13), hz, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf ((hS 13).mpr rfl).2.1 hs
  exact thirteen_dvd512 (fun p hp => (hP p hp).1) E h32


theorem seventeen_dvd512 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ i ∈ P, i.Prime) (E : (2^a+1)*(1+17^e)*(∏ i ∈ P, (i+1)) =
      2^(a+1)*17^e*(∏ i ∈ P, i)) (he : 32 ∣ e) : 512 ∣ e := by
  have m32 := block_two_mod_three_seed hP E (d := 32) (p := 1409)
    (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m64 := block_two_mod_three_seed hP E (d := 64) (p := 138497)
    (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m128 := block_two_mod_three_seed hP E (d := 128) (p := 3329)
    (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m256 := block_three_fork hP E (d := 256) (p := 150292432920577) (r := 5717) (s := 87443)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) Core1052.chain_17_256
  omega

theorem unitary_17_dvd512 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (h32 : 32 ∣ n.factorization 17) : 512 ∣ n.factorization 17 := by
  obtain ⟨hz, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17), hz, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf ((hS 17).mpr rfl).2.1 hs
  exact seventeen_dvd512 (fun p hp => (hP p hp).1) E h32


end Erdos1052PowerSources

namespace Erdos1052PowerSources

/-- On the four-prime branch, a repeated-prime exponent divisible by 32
is divisible by 512, and is divisible by 4096 when the repeated prime is 19. -/
theorem exponent_sieve {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hz : z ∈ ({11, 13, 17, 19} : Finset ℕ))
    (h32 : 32 ∣ n.factorization z) :
    512 ∣ n.factorization z ∧ (z = 19 → 4096 ∣ n.factorization z) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨Core1052.unitary_11_dvd512 h hS h32, by omega⟩
  · exact ⟨unitary_13_dvd512 h hS h32, by omega⟩
  · exact ⟨unitary_17_dvd512 h hS h32, by omega⟩
  · have h4096 := unitary_19_dvd4096 h hS h32
    exact ⟨dvd_trans (by decide : 512 ∣ 4096) h4096, fun _ => h4096⟩

end Erdos1052PowerSources

/-
Subbarao–Warren's fixed-omega finiteness theorem is supplied by the first reduction.
Here P is the set of simple odd factors, D those supplied directly by the powers,
and P \ D those requiring a simple prime successor. The two counting questions
are left open. The preceding exponent sieve is proved unconditionally on this branch.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R3

/-- Every non-source simple prime is supplied by a strictly larger simple prime's successor. -/
theorem larger_supplier {n z p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hp : p ∈ n.primeFactors \ ({2,z} : Finset ℕ))
    (hroot : ¬ (p ∣ 2 ^ padicValNat 2 n + 1 ∨ p ∣ z ^ n.factorization z + 1)) :
    ∃ q ∈ n.primeFactors \ ({2,z} : Finset ℕ), p < q ∧ p ∣ q + 1 := by
  obtain ⟨hpf, hpex⟩ := Finset.mem_sdiff.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpf
  have hp2 : p ≠ 2 := fun eq => hpex (by simp [eq])
  have hb := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul h
  have hd : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [hb]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpf) _
  obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hd
  have hq2 : q ≠ 2 := by
    rintro rfl
    apply hroot
    exact Or.inl (by simpa [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hdiv)
  have hqz : q ≠ z := by
    rintro rfl
    exact hroot (Or.inr (by simpa [Nat.add_comm] using hdiv))
  have hs := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' hu).2 q hq hq2 hqz
  have hdq : p ∣ q + 1 := by simpa [hs, Nat.add_comm] using hdiv
  have hle : p ≤ q + 1 := Nat.le_of_dvd (by omega) hdq
  have hpo := hpp.eq_two_or_odd
  have hqo := (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd
  have hne : p ≠ q := by
    rintro rfl
    exact hpp.not_dvd_one ((Nat.dvd_add_right (dvd_refl _)).mp hdq)
  exact ⟨q, Finset.mem_sdiff.mpr ⟨hq, by simpa using And.intro hq2 hqz⟩, by omega, hdq⟩

/-- Bound how many simple primes divide at least one of the two power successors. -/
def H1 : Prop := ∃ K : ℕ, ∀ n z : ℕ,
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := n.primeFactors \ {2,z}
  let D := P.filter (fun p => p ∣ 2 ^ a + 1 ∨ p ∣ z ^ e + 1)
  (Erdos1052.IsUnitaryPerfect n ∧ z.Prime ∧ z ∈ ({11, 13, 17, 19} : Finset ℕ) ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
    512 ∣ e ∧ (z = 19 → 4096 ∣ e) ∧
    a % 6 ≠ 3 ∧ (z ≠ 11 → a % 10 ≠ 5) ∧
    (z ≠ 11 → z ≠ 43 → a % 14 ≠ 7) ∧
    a % 20 ≠ 10 ∧ (z ≠ 29 → a % 28 ≠ 14) ∧
    (z ≠ 17 → a % 8 ≠ 4) ∧
    (z ≠ 11 → z ≠ 43 → z ≠ 257 → a % 16 ≠ 8) ∧
    (z ≠ 743 → a % 4096 ≠ 2048) ∧
    (Odd a → ∀ d, d ∣ a →
        d % 6 = 1 ∨ (z % 3 = 2 ∧ z ∣ 2 ^ d + 1)) ∧
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23,
        25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ), a % 2 ^ (r + 1) ≠ 2 ^ r)) → D.card ≤ K

/-- With boundedly many direct factors, bound the number of simple primes dividing a larger simple prime's successor. -/
def H2 : Prop := ∀ K : ℕ, ∃ B : ℕ, ∀ n z : ℕ,
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := n.primeFactors \ {2,z}
  let D := P.filter (fun p => p ∣ 2 ^ a + 1 ∨ p ∣ z ^ e + 1)
  (Erdos1052.IsUnitaryPerfect n ∧ z.Prime ∧ z ∈ ({11, 13, 17, 19} : Finset ℕ) ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
    512 ∣ e ∧ (z = 19 → 4096 ∣ e) ∧
    a % 6 ≠ 3 ∧ (z ≠ 11 → a % 10 ≠ 5) ∧
    (z ≠ 11 → z ≠ 43 → a % 14 ≠ 7) ∧
    a % 20 ≠ 10 ∧ (z ≠ 29 → a % 28 ≠ 14) ∧
    (z ≠ 17 → a % 8 ≠ 4) ∧
    (z ≠ 11 → z ≠ 43 → z ≠ 257 → a % 16 ≠ 8) ∧
    (z ≠ 743 → a % 4096 ≠ 2048) ∧
    (Odd a → ∀ d, d ∣ a →
        d % 6 = 1 ∨ (z % 3 = 2 ∧ z ∣ 2 ^ d + 1)) ∧
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23,
        25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ), a % 2 ^ (r + 1) ≠ 2 ^ r)) → D.card ≤ K → (P.filter (fun p => ∃ q ∈ P, p < q ∧ p ∣ q + 1)).card ≤ B

theorem card_le_counts (n z : ℕ) (D : Finset ℕ) :
    n.primeFactors.card ≤ D.card + ((n.primeFactors \ {2,z}) \ D).card + 2 := by
  have hf := Finset.card_le_card_sdiff_add_card (s := n.primeFactors) (t := ({2,z} : Finset ℕ))
  have hs := Finset.card_le_card_sdiff_add_card (s := n.primeFactors \ {2,z}) (t := D)
  have hp : ({2,z} : Finset ℕ).card ≤ 2 := (Finset.card_insert_le 2 {z}).trans (by simp)
  omega

/-- Finiteness for a fixed number of prime factors bounds the valuations on every finite
union of such classes. The resulting bound is uniform over both source counts. -/
theorem valuation_bound_of_count (T : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ T →
      padicValNat 2 n ≤ A := by
  have hf := (Set.finite_Iic T).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, fun n hn hc => hA ?_⟩
  exact ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hc) ⟨hn, rfl⟩, rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩ h₂
  obtain ⟨B, hB⟩ := h₂ K
  obtain ⟨A, hA⟩ := valuation_bound_of_count (K + B + 2)
  refine ⟨A, ?_⟩
  intro n hn z hz hzmem huniq he32 h6 h10 h14 h20 h28 h8 h16 h4096 hodd horders
  have ⟨he, h19⟩ := Erdos1052PowerSources.exponent_sieve hn huniq hzmem (Nat.dvd_of_mod_eq_zero he32)
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := n.primeFactors \ {2,z}
  let D := P.filter (fun p => p ∣ 2 ^ a + 1 ∨ p ∣ z ^ e + 1)
  have hsrc : D.card ≤ K :=
    hK n z ⟨hn, hz, hzmem, huniq, he, h19, h6, h10, h14, h20, h28, h8, h16, h4096, hodd, horders⟩
  let Q := P.filter (fun p => ∃ q ∈ P, p < q ∧ p ∣ q + 1)
  have hsupplier : Q.card ≤ B :=
    hB n z ⟨hn, hz, hzmem, huniq, he, h19, h6, h10, h14, h20, h28, h8, h16, h4096, hodd, horders⟩ hsrc
  have hcover : P \ D ⊆ Q := by
    intro p hp
    obtain ⟨hpP, hpD⟩ := Finset.mem_sdiff.mp hp
    refine Finset.mem_filter.mpr ⟨hpP, larger_supplier hn huniq hpP ?_⟩
    exact fun hd => hpD (Finset.mem_filter.mpr ⟨hpP, hd⟩)
  have hother := (Finset.card_le_card hcover).trans hsupplier
  have hc : n.primeFactors.card ≤ D.card + (P \ D).card + 2 := card_le_counts n z D
  exact hA n hn (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R3
