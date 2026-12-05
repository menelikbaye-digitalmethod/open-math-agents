import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.NumberTheory.Multiplicity

/-!
Bounds for the branch in which five is simple and the exponent of three is twice an odd number.
The first two cases pin down the remaining source of three. In the large-exponent case, every
nontrivial divisor of the odd part forces a distinct prime of specified order and size.
-/

namespace SimpleFiveBalance
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

lemma balance {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : ¬ r ∣ 2) :
    (∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization r) = n.factorization r := by
  calc
    _ = (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization r :=
      (Nat.factorization_prod_apply (fun _ _ => by positivity)).symm
    _ = (2*n).factorization r := congrArg (fun x : ℕ => x.factorization r) (prod_eq_two_mul hn)
    _ = _ := by rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hr, zero_add]

lemma unique_unit {s : Finset ℕ} {f : ℕ → ℕ} (h : ∑ q ∈ s, f q = 1) :
    ∃ q ∈ s, f q = 1 ∧ ∀ p ∈ s, p ≠ q → f p = 0 := by
  obtain ⟨q,hq,hpos⟩ : ∃ q ∈ s, 0 < f q := by
    by_contra! hall
    have hz : ∑ q ∈ s, f q = 0 := Finset.sum_eq_zero fun q hq => Nat.eq_zero_of_le_zero (hall q hq)
    omega
  have hle := Finset.single_le_sum (fun p _ => Nat.zero_le (f p)) hq
  have hone : f q = 1 := by omega
  have er := Finset.sum_erase_add s f hq
  have hz : ∑ p ∈ s.erase q, f p = 0 := by omega
  refine ⟨q,hq,hone,?_⟩
  intro p hp hne
  have hb := Finset.single_le_sum (fun p _ => Nat.zero_le (f p)) (Finset.mem_erase.mpr ⟨hne,hp⟩)
  omega

/-- All copies of 5 in the unitary balance come from the 3-component. -/
theorem only_three_supplies_five {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∈ n.primeFactors) (hu : Odd u) (he : n.factorization 3 = 2*u)
    (h5 : n.factorization 5 = 1) :
    ∀ q ∈ n.primeFactors, q ≠ 3 → ¬ 5 ∣ 1 + q ^ n.factorization q := by
  have hd : 5 ∣ 1 + 3 ^ n.factorization 3 := by
    rw [he,pow_mul,add_comm]
    have hx : (3:ℕ)^2 + 1 ∣ ((3:ℕ)^2)^u + 1 := by
      simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow ((3:ℕ)^2) 1
    exact dvd_trans (by decide : 5 ∣ (3:ℕ)^2+1) hx
  have hp := (by decide : Nat.Prime 5).factorization_pos_of_dvd (by positivity) hd
  have hb := balance (r:=5) hn (by decide)
  rw [h5] at hb
  obtain ⟨t,ht,hval,hother⟩ := unique_unit hb
  have ht3 : t = 3 := by
    by_contra h
    exact hp.ne' (hother 3 h3 (Ne.symm h))
  subst t
  intro q hq hq3 div
  exact ((by decide : Nat.Prime 5).factorization_pos_of_dvd (by positivity) div).ne' (hother q hq hq3)

/-- When the 3-exponent equals two, there is exactly one 3-supplier besides the prime 5.
It supplies exactly one copy, so nine cannot divide its component. -/
theorem second_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : 5 ∈ n.primeFactors) (e5 : n.factorization 5 = 1) (e3 : n.factorization 3 = 2) :
    ∃ q ∈ n.primeFactors.erase 5, (1 + q ^ n.factorization q).factorization 3 = 1 ∧
      ¬ 9 ∣ 1 + q ^ n.factorization q ∧
      ∀ p ∈ n.primeFactors.erase 5, p ≠ q → ¬ 3 ∣ 1 + p ^ n.factorization p := by
  have hb := balance (r:=3) hn (by decide)
  have er := Finset.sum_erase_add n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 3) h5
  have v6 : (1 + 5:ℕ).factorization 3 = 1 := by
    change ((2:ℕ)*3).factorization 3 = 1
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, Nat.prime_three.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3:ℕ) ∣ 2),zero_add]
  rw [hb,e3,e5,pow_one,v6] at er
  have hsum : (∑ p ∈ n.primeFactors.erase 5, (1 + p ^ n.factorization p).factorization 3) = 1 := by omega
  obtain ⟨q,hq,hval,hother⟩ := unique_unit hsum
  refine ⟨q,hq,hval,?_,?_⟩
  · intro h9
    have hf := (Nat.factorization_le_iff_dvd (by decide : (9:ℕ) ≠ 0) (by positivity)).mpr h9 3
    rw [hval,show (9:ℕ).factorization 3 = 2 from Nat.factorization_pow_self (n:=2) Nat.prime_three] at hf
    exact (by decide : ¬(2:ℕ) ≤ 1) hf
  · intro p hp hne hdiv
    exact (Nat.prime_three.factorization_pos_of_dvd (by positivity) hdiv).ne' (hother p hp hne)

private lemma five_dvd_when_two_mod_four {q e : ℕ}
    (hq : q % 5 = 2 ∨ q % 5 = 3) (he : e % 4 = 2) : 5 ∣ 1 + q ^ e := by
  have sq : q ^ 2 % 5 = 4 := by
    rcases hq with h | h <;> rw [Nat.pow_mod, h] <;> decide
  have first : 5 ∣ q ^ 2 + 1 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, sq])
  have shape : e = 2 * (2 * (e/4) + 1) := by omega
  have odd : Odd (2 * (e/4) + 1) := ⟨_,rfl⟩
  have lift : q^2 + 1 ∣ (q^2)^(2*(e/4)+1) + 1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (q^2) 1
  rw [shape, pow_mul, add_comm]
  exact dvd_trans first lift

private lemma three_dvd_when_odd {q e : ℕ} (hq : q % 3 = 2) (he : e % 2 = 1) :
    3 ∣ 1 + q^e := by
  have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.pmod_two_odd hq he
  omega

/-- With an odd binary exponent, no odd component outside 5 can supply 3.
The simultaneous obstruction modulo 5 then forces two whole factors of 2
into the exponent of each indicated odd prime. -/
theorem fourth_power {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∈ n.primeFactors) (h5 : 5 ∈ n.primeFactors)
    (e3 : n.factorization 3 = 2) (e5 : n.factorization 5 = 1)
    (ha : Odd (padicValNat 2 n)) (hq : q ∈ n.primeFactors) (oddq : q ≠ 2)
    (m3 : q % 3 = 2) (m5 : q % 5 = 2 ∨ q % 5 = 3) :
    4 ∣ n.factorization q ∧ q ^ 4 ∣ n := by
  obtain ⟨t,ht,hval,hnine,others⟩ := second_supplier hn h5 e5 e3
  have mem2 : 2 ∈ n.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩⟩
  have twoDonates : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    apply three_dvd_when_odd (by decide : 2%3=2)
    rwa [Nat.factorization_def _ Nat.prime_two, ← Nat.odd_iff]
  have eq : t = 2 := by
    by_contra h
    exact others 2 mem2 (Ne.symm h) twoDonates
  subst t
  have nq5 : q ≠ 5 := by rintro rfl; norm_num at m5
  have nq3 : q ≠ 3 := by rintro rfl; norm_num at m3
  have even : n.factorization q % 2 = 0 := by
    have hn3 := others q (Finset.mem_erase.mpr ⟨nq5,hq⟩) oddq
    by_contra h
    exact hn3 (three_dvd_when_odd m3 (by omega))
  have hn5 := only_three_supplies_five (u:=1) hn h3 (by decide) (by simpa using e3) e5 q hq nq3
  have div : 4 ∣ n.factorization q := by
    by_contra h
    exact hn5 (five_dvd_when_two_mod_four m5 (by omega))
  have pos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hq
  exact ⟨div,(pow_dvd_pow q (by omega : 4 ≤ n.factorization q)).trans (Nat.ordProj_dvd n q)⟩


/-- The binary exponent in the exponent-two branch avoids five residues modulo twelve. -/
theorem dyadic_residues {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∈ n.primeFactors) (h5 : 5 ∈ n.primeFactors)
    (e3 : n.factorization 3 = 2) (e5 : n.factorization 5 = 1) :
    padicValNat 2 n % 12 ∈ ({0,1,4,5,7,8,11} : Finset ℕ) := by
  have b := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have mem2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,b,hn.2.ne'⟩
  have mem : 2 ∈ n.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by decide,mem2⟩
  have hno5 := only_three_supplies_five (u:=1) hn h3 (by decide) (by simpa using e3) e5 2 mem2 (by decide)
  have four : n.factorization 2 % 4 ≠ 2 :=
    fun h => hno5 (five_dvd_when_two_mod_four (Or.inl (by decide)) h)
  obtain ⟨t,ht,hval,hnine,hrest⟩ := second_supplier hn h5 e5 e3
  have no9 : ¬ 9 ∣ 1 + 2 ^ n.factorization 2 := by
    by_cases ht2 : t=2
    · simpa only [ht2] using hnine
    · exact fun h => hrest 2 mem (Ne.symm ht2) (dvd_trans (by decide : 3 ∣ 9) h)
  have six : n.factorization 2 % 6 ≠ 3 := by
    intro residue
    apply no9
    let k := n.factorization 2 / 6
    have he : n.factorization 2 = 3*(2*k+1) := by dsimp [k]; omega
    have ho : Odd (2*k+1) := ⟨_,rfl⟩
    have lift : (2:ℕ)^3 + 1 ∣ (2^3)^(2*k+1) + 1 := by
      simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow ((2:ℕ)^3) 1
    rw [he, pow_mul, add_comm]
    exact lift
  rw [← Nat.factorization_def _ Nat.prime_two]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end SimpleFiveBalance

namespace SimpleFiveBalance
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (pmod_one pmod_two_even pmod_two_odd fact_pos)

/-- The 3-source criterion from the parent modular computations, also used in
Erdos1052H1R2.three_dvd_one_add_pow_iff on the sibling branch. -/
private theorem donor_iff {q e : ℕ} (hp : q.Prime) (he : 0 < e) :
    3 ∣ 1 + q^e ↔ q % 3 = 2 ∧ e % 2 = 1 := by
  constructor
  · intro hd
    by_cases h3 : q = 3
    · subst q
      have h := dvd_pow_self 3 he.ne'
      omega
    have hn0 : q%3 ≠ 0 := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    rcases (by omega : q%3 = 1 ∨ q%3 = 2) with h1 | h2
    · have := pmod_one (e:=e) h1
      omega
    · refine ⟨h2,?_⟩
      by_contra h
      have := pmod_two_even (e:=e) h2 (by omega)
      omega
  · rintro ⟨hm,ho⟩
    have := pmod_two_odd hm ho
    omega

theorem donor_weight {q e : ℕ} (hp : q.Prime) (he : 0 < e) :
    (1+q^e).factorization 3 =
      if q%3 = 2 ∧ e%2 = 1 then (q+1).factorization 3 + e.factorization 3 else 0 := by
  split_ifs with h
  · letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hq : 3 ∣ q+1 := by omega
    have hq0 : ¬3∣q := by omega
    have hv := padicValNat.pow_add_pow (p:=3) (x:=q) (y:=1) (by decide) hq hq0 (Nat.odd_iff.mpr h.2)
    simpa only [Nat.add_comm 1 (q^e), Nat.factorization_def _ Nat.prime_three, one_pow] using hv
  · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => h ((donor_iff hp he).mp hd))

/-- For every unitary perfect number with five simple, the weighted 3-sources
other than five supply exactly the remaining 3-valuation. -/
theorem remaining_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : 5 ∈ n.primeFactors) (e5 : n.factorization 5=1) :
    (∑ q ∈ (n.primeFactors.erase 5).filter (fun q => q%3=2 ∧ n.factorization q%2=1),
      ((q+1).factorization 3 + (n.factorization q).factorization 3)) + 1 = n.factorization 3 := by
  have er := Finset.sum_erase_add n.primeFactors (fun p => (1+p^n.factorization p).factorization 3) h5
  have v6 : (1+5:ℕ).factorization 3=1 := by
    change ((2:ℕ)*3).factorization 3 = 1
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, Nat.prime_three.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3:ℕ) ∣ 2), zero_add]
  rw [balance hn (by decide : ¬(3:ℕ)∣2),e5,pow_one,v6] at er
  rw [Finset.sum_filter]
  convert er using 2
  apply Finset.sum_congr rfl
  intro q hq
  have hm := (Finset.mem_erase.mp hq).2
  exact (donor_weight (Nat.prime_of_mem_primeFactors hm) (fact_pos hm)).symm

/-- A supplier contributing just once determines sharp residue classes for
both its prime and its exponent. -/
theorem single_residues {q e : ℕ} (hp : q.Prime) (he : 0 < e)
    (hval : (1+q^e).factorization 3=1) :
    (q%9=2 ∨ q%9=5) ∧ (e%6=1 ∨ e%6=5) := by
  have hd : 3 ∣ 1+q^e := by
    by_contra h
    have hz := Nat.factorization_eq_zero_of_not_dvd h
    omega
  have hm := (donor_iff hp he).mp hd
  rw [donor_weight hp he,if_pos hm] at hval
  have hpos := Nat.prime_three.factorization_pos_of_dvd (by positivity : q+1 ≠ 0) (by omega : 3 ∣ q+1)
  have hn3 : ¬3∣e := by
    intro h
    have := Nat.prime_three.factorization_pos_of_dvd he.ne' h
    omega
  have hn9 : q%9≠8 := by
    intro h
    have le := (Nat.factorization_le_iff_dvd (by decide : (9:ℕ)≠0) (by positivity : q+1≠0)).mpr
      (by omega : 9∣q+1) 3
    rw [show (9:ℕ).factorization 3=2 from Nat.factorization_pow_self (n:=2) Nat.prime_three] at le
    omega
  omega

end SimpleFiveBalance
namespace SimpleFiveBalance
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

/-- When the exponent of two is even, the unique additional 3-supplier
is an odd prime in two possible classes modulo nine. -/
theorem even_exception {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∈ n.primeFactors) (h5 : 5 ∈ n.primeFactors)
    (e3 : n.factorization 3=2) (e5 : n.factorization 5=1) (ha : Even (padicValNat 2 n)) :
    4 ∣ padicValNat 2 n ∧ ∃ t ∈ n.primeFactors.erase 5,
      t ≠ 2 ∧ (t%9=2 ∨ t%9=5) ∧ (n.factorization t%6=1 ∨ n.factorization t%6=5) ∧
      (1+t^n.factorization t).factorization 3=1 ∧
      (∀ q ∈ n.primeFactors.erase 5, q≠t → ¬3∣1+q^n.factorization q) ∧
      (∀ q ∈ n.primeFactors, q≠t → q%3=2 → (q%5=2 ∨ q%5=3) →
        4 ∣ n.factorization q ∧ q^4 ∣ n) := by
  have residues := dyadic_residues hn h3 h5 e3 e5
  simp only [Finset.mem_insert,Finset.mem_singleton] at residues
  have hae := Nat.even_iff.mp ha
  refine ⟨by omega,?_⟩
  obtain ⟨t,ht,hv,_,other⟩ := second_supplier hn h5 e5 e3
  have hmem := (Finset.mem_erase.mp ht).2
  obtain ⟨hrt,het⟩ := single_residues (Nat.prime_of_mem_primeFactors hmem) (fact_pos hmem) hv
  have t2 : t ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def _ Nat.prime_two] at het
    omega
  refine ⟨t,ht,t2,hrt,het,hv,other,?_⟩
  intro q hq hneq hm hmod
  have hq5 : q≠5 := by rintro rfl; norm_num at hmod
  have hq3 : q≠3 := by rintro rfl; norm_num at hm
  have hn3 := other q (Finset.mem_erase.mpr ⟨hq5,hq⟩) hneq
  have hn5 := only_three_supplies_five (u:=1) hn h3 (by decide) (by simpa using e3) e5 q hq hq3
  have eve : n.factorization q % 2=0 := by
    by_contra h
    exact hn3 (three_dvd_when_odd hm (by omega))
  have d : 4∣n.factorization q := by
    by_contra h
    exact hn5 (five_dvd_when_two_mod_four hmod (by omega))
  have pos := fact_pos hq
  exact ⟨d,(pow_dvd_pow q (by omega : 4 ≤ n.factorization q)).trans (Nat.ordProj_dvd n q)⟩

end SimpleFiveBalance

/-
Prime-power layers in the component at 3 when its exponent is twice an odd integer.
The quotient and order argument adapts @Pixelstorm44's odd-exponent proof in
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.
-/

namespace SimpleFiveLayers

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem nonresidue_factor {a b : ℕ} (h : (a*b)%5 = 2 ∨ (a*b)%5 = 3) :
    (a%5 = 2 ∨ a%5 = 3) ∨ (b%5 = 2 ∨ b%5 = 3) := by
  by_cases ra : a%5 = 2 ∨ a%5 = 3
  · exact Or.inl ra
  right
  by_contra rb
  have ha : a%5 = 0 ∨ a%5 = 1 ∨ a%5 = 4 := by omega
  have hb : b%5 = 0 ∨ b%5 = 1 ∨ b%5 = 4 := by omega
  rw [Nat.mul_mod] at h
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> simp [ha,hb] at h

private theorem prime_nonresidue {v : ℕ} (hv : v % 5 = 2 ∨ v % 5 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ v ∧ (p%5 = 2 ∨ p%5 = 3) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    let a := v.minFac
    have hp : a.Prime := Nat.minFac_prime (by omega)
    have hd : a ∣ v := Nat.minFac_dvd v
    have eq : a * (v / a) = v := Nat.mul_div_cancel' hd
    rcases nonresidue_factor (a:=a) (b:=v/a) (eq.symm ▸ hv) with ha | hb
    · exact ⟨a,hp,hd,ha⟩
    · obtain ⟨q,hq,hqv,hq5⟩ := ih (v/a) (Nat.div_lt_self (by omega) hp.one_lt) hb
      exact ⟨q,hq,hqv.trans (Nat.div_dvd_of_dvd hd),hq5⟩

private theorem odd_lift {a b e : ℕ} (ho : Odd e) (hd : a ∣ e) :
    b ^ a + 1 ∣ b ^ e + 1 := by
  obtain ⟨k, rfl⟩ := hd
  have hk := ho.of_dvd_nat (dvd_mul_left k a)
  simpa [pow_mul] using hk.nat_add_dvd_pow_add_pow (b ^ a) 1

private theorem cast_neg_nine_pow {p a : ℕ} (ha : Odd a) :
    (-9 : ZMod p) ^ a = 1 ↔ p ∣ 9 ^ a + 1 := by
  rw [show (-9 : ZMod p) = -(9 : ZMod p) by rfl, ha.neg_pow]
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

private theorem order_three {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : Odd m)
    (hd : p ∣ 9^m+1) (hord : orderOf (-9 : ZMod p) = m) :
    orderOf (3 : ZMod p) = 4*m := by
  have hnine : (9 : ZMod p)^m = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have hs : ((3 : ZMod p)^m)^2 = -1 := by
    calc
      _ = ((3 : ZMod p)^2)^m := pow_right_comm _ _ _
      _ = (9 : ZMod p)^m := by norm_num
      _ = -1 := hnine
  have hsne : ((3 : ZMod p)^m)^2 ≠ 1 := by
    intro h
    have z : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hs - h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp z))
  have ord4 : orderOf ((3 : ZMod p)^m) = 2^(1+1) :=
    orderOf_eq_prime_pow (by simpa only [pow_one] using hsne)
      (by rw [show 2^(1+1) = 2*2 by decide, pow_mul,hs]; norm_num)
  have d4 : 4 ∣ orderOf (3 : ZMod p) := by
    have hdiv : orderOf ((3 : ZMod p)^m) ∣ orderOf (3 : ZMod p) := orderOf_pow_dvd m
    rwa [ord4] at hdiv
  have he : Even (orderOf (3 : ZMod p)) := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans d4)
  have dm : m ∣ orderOf (3 : ZMod p) := by
    rw [← hord, orderOf_dvd_iff_pow_eq_one, show (-9 : ZMod p) = -((3:ZMod p)^2) by norm_num,
      he.neg_pow, pow_right_comm, pow_orderOf_eq_one, one_pow]
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, show 4 = 2*2 by decide, pow_mul, hs]
    norm_num
  · exact (hm.coprime_two_left.pow_left 2).mul_dvd_of_dvd_of_dvd d4 dm

/-- Every odd prime-power layer yields a prime of exact order for both bases.
When the exponent prime is a nonsquare modulo five, the witness can also be chosen in a nonsquare class. -/
theorem layer {n u l j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 = 2*u)
    (hu : Odd u) (hu5 : ¬5 ∣ u) (hl : l.Prime) (hd : l^(j+1) ∣ u) :
    ∃ p : ℕ, p.Prime ∧ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧
      p ∣ 9 ^ (l^(j+1)) + 1 ∧ orderOf (-9 : ZMod p) = l^(j+1) ∧
      orderOf (3 : ZMod p) = 4*l^(j+1) ∧ 4*l^(j+1) ∣ p-1 ∧
      ((l%5 = 2 ∨ l%5 = 3) → (p%5 = 2 ∨ p%5 = 3)) := by
  have : Fact l.Prime := ⟨hl⟩
  have hlu : l ∣ u := (dvd_pow_self _ (Nat.succ_ne_zero j)).trans hd
  have hlo := hu.of_dvd_nat hlu
  let b := 9 ^ (l ^ j)
  obtain ⟨Q,hQ,hres⟩ := exists_quot_mod (z:=b) hlo
  have hb : 1 < b := Nat.one_lt_pow (pow_ne_zero _ hl.ne_zero) (by decide)
  have hbQ : b < b^l := by simpa using Nat.pow_lt_pow_right hb hl.one_lt
  have hQ1 : Q ≠ 1 := by rintro rfl; simp at hQ; omega
  have hmod : Q ≡ l [MOD b+1] := hres
  have h10 : 10 ∣ b+1 := by
    have h := (show Odd (l^j) from hlo.pow).nat_add_dvd_pow_add_pow 9 1
    simpa only [one_pow] using h
  have hQ5 : Q ≡ l [MOD 5] := Nat.ModEq.of_dvd ((by decide : 5 ∣ 10).trans h10) hmod
  obtain ⟨p,hp,hpQ,hpick⟩ :
      ∃ p : ℕ, p.Prime ∧ p ∣ Q ∧ ((l%5 = 2 ∨ l%5 = 3) → (p%5 = 2 ∨ p%5 = 3)) := by
    by_cases h : l%5 = 2 ∨ l%5 = 3
    · have hQclass : Q%5 = 2 ∨ Q%5 = 3 := by change Q%5 = l%5 at hQ5; rwa [hQ5]
      obtain ⟨r,hr,hrQ,hr5⟩ := prime_nonresidue hQclass
      exact ⟨r,hr,hrQ,fun _ => hr5⟩
    · obtain ⟨r,hr,hrQ⟩ := Nat.exists_prime_and_dvd hQ1
      exact ⟨r,hr,hrQ,fun hc => False.elim (h hc)⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    have notTwo := Nat.odd_iff.mp hlo
    have h2 := Nat.ModEq.of_dvd ((by decide : 2 ∣ 10).trans h10) hmod
    change Q%2 = l%2 at h2
    omega
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact hu5 (((hQ5.dvd_iff (dvd_refl 5)).mp hpQ).trans hlu)
  have big : p ∣ 9 ^ (l ^ (j+1)) + 1 := by
    rw [pow_succ l, pow_mul,Nat.add_comm,hQ]
    exact hpQ.trans (dvd_mul_left _ _)
  have hfin := (cast_neg_nine_pow (p:=p) (show Odd (l^(j+1)) from hlo.pow)).mpr big
  have hnot : ¬ (-9 : ZMod p) ^ l ^ j = 1 := by
    intro h
    have hpb : p ∣ b+1 := (cast_neg_nine_pow (show Odd (l^j) from hlo.pow)).mp h
    have hm := Nat.ModEq.of_dvd hpb hmod
    have hpl := (hm.dvd_iff (dvd_refl p)).mp hpQ
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hl).mp hpl
    rw [ZMod.pow_card_pow] at hfin
    have z : ((10 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -hfin
    have h10p : p ∣ 2*5 := (ZMod.natCast_eq_zero_iff 10 p).mp z
    rcases hp.dvd_mul.mp h10p with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h)
  have ho := orderOf_eq_prime_pow hnot hfin
  have ho3 := order_three hp2 (show Odd (l^(j+1)) from hlo.pow) big ho
  have hp3 : p ≠ 3 := by
    rintro rfl
    have hd9 : 3 ∣ 9 ^ l^(j+1) := dvd_pow (by decide : 3 ∣ 9) (pow_ne_zero _ hl.ne_zero)
    omega
  have hz : (3 : ZMod p) ≠ 0 := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)))
  have hd4 := ZMod.orderOf_dvd_card_sub_one hz
  rw [ho3] at hd4
  have comp : p ∣ 1 + 3 ^ n.factorization 3 := by
    rw [he,pow_mul,Nat.add_comm]
    exact big.trans (odd_lift hu hd)
  have hpn := dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src hn h3 comp)
  exact ⟨p,hp,Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩,hp2,hp3,hp5,big,ho,ho3,hd4,hpick⟩

/-- Different prime-power orders occupy distinct primes in any eligible set of witnesses. -/
private theorem count_in {u : ℕ} (A T : Finset ℕ) (hA : A ⊆ u.primeFactors)
    (witness : ∀ l ∈ A, ∀ j : ℕ, l^(j+1) ∣ u →
      ∃ p ∈ T, orderOf (-9 : ZMod p) = l^(j+1)) :
    (∑ l ∈ A, u.factorization l) ≤ T.card := by
  classical
  let D := A.sigma (fun l => Finset.range (u.factorization l))
  have layerAt (x : D) : ∃ p ∈ T, orderOf (-9 : ZMod p) = x.val.1^(x.val.2+1) := by
    obtain ⟨hmem,hj⟩ := Finset.mem_sigma.mp x.property
    have hl := Nat.prime_of_mem_primeFactors (hA hmem)
    have hu := (Nat.mem_primeFactors.mp (hA hmem)).2.2
    have hd := (hl.pow_dvd_iff_le_factorization hu).mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    exact witness _ hmem _ hd
  choose f hf ho using layerAt
  let g (x : D) : T := ⟨f x,hf x⟩
  have inj : Function.Injective g := by
    intro x y hxy
    have hxy' : f x = f y := congrArg Subtype.val hxy
    have px := Nat.prime_of_mem_primeFactors (hA (Finset.mem_sigma.mp x.property).1)
    have py := Nat.prime_of_mem_primeFactors (hA (Finset.mem_sigma.mp y.property).1)
    have xOrder := ho x
    rw [hxy',ho y] at xOrder
    obtain ⟨a,b⟩ := py.pow_inj px xOrder
    exact Subtype.ext (Sigma.ext a.symm (heq_of_eq b.symm))
  simpa [D,Finset.card_sigma] using Finset.card_le_card_of_injective inj

/-- Count the forced prime divisors of the 3-component, including a separate count
in the two nonsquare residue classes modulo 5. Each prime exceeds four times the
least prime divisor of u. -/
theorem count_layers {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3 ∈ n.primeFactors)
    (he : n.factorization 3 = 2*u) (hu : Odd u) (hu5 : ¬5 ∣ u) :
    let T := n.primeFactors.filter (fun p => p ≠ 5 ∧ p%4 = 1 ∧ 4*u.minFac < p ∧ p ∣ 9^u+1)
    (∑ l ∈ u.primeFactors, u.factorization l) ≤ T.card ∧
      (∑ l ∈ u.primeFactors.filter (fun l => l%5 = 2 ∨ l%5 = 3), u.factorization l) ≤
        (T.filter (fun p => p%5 = 2 ∨ p%5 = 3)).card := by
  classical
  let T := n.primeFactors.filter (fun p => p ≠ 5 ∧ p%4 = 1 ∧ 4*u.minFac < p ∧ p ∣ 9^u+1)
  have W (l : ℕ) (hl : l ∈ u.primeFactors) (j : ℕ) (hd : l^(j+1) ∣ u) :
      ∃ p ∈ T, orderOf (-9 : ZMod p) = l^(j+1) ∧
        ((l%5 = 2 ∨ l%5 = 3) → (p%5 = 2 ∨ p%5 = 3)) := by
    have hpl := Nat.prime_of_mem_primeFactors hl
    obtain ⟨p,hp,hpn,h2,h3p,h5,hcomp,ho,ho3,hdiv,hres⟩ := layer hn h3 he hu hu5 hpl hd
    have h4 : 4 ∣ p-1 := (dvd_mul_right 4 _).trans hdiv
    have p2 := hp.two_le
    have hmod : p%4=1 := by omega
    have hm := Nat.minFac_le_of_dvd hpl.two_le (Nat.dvd_of_mem_primeFactors hl)
    have mpos : 0 < l^(j+1) := pow_pos hpl.pos _
    have mlarge := Nat.le_of_dvd mpos (dvd_pow_self l (Nat.succ_ne_zero j))
    have bnd := Nat.le_of_dvd (by omega : 0 < p-1) hdiv
    have hbig : 4*u.minFac < p := by omega
    exact ⟨p,Finset.mem_filter.mpr ⟨hpn,h5,hmod,hbig,hcomp.trans (odd_lift hu hd)⟩,ho,hres⟩
  constructor
  · apply count_in (A:=u.primeFactors) (T:=T) (fun _ h => h)
    intro l hl j hd
    obtain ⟨p,hp,ho,_⟩ := W l hl j hd
    exact ⟨p,hp,ho⟩
  · apply count_in (A:=u.primeFactors.filter (fun l => l%5 = 2 ∨ l%5 = 3))
      (T:=T.filter (fun p => p%5 = 2 ∨ p%5 = 3)) (Finset.filter_subset ..)
    intro l hl j hd
    obtain ⟨hl,hl5⟩ := Finset.mem_filter.mp hl
    obtain ⟨p,hp,ho,hr⟩ := W l hl j hd
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,hr hl5⟩,ho⟩

end SimpleFiveLayers

/- Distinct primitive prime divisors in the even 3-exponent branch.

The imprimitive-prime lemma is from @sebastianbachmaier, merged PR #3563,
as restated by @JamesSlash in the merged proof of mo-383878. We apply it
to the positive base 3 and indices 4d for odd d>1. The separate argument
in characteristic two and the totient bound prove existence at every such index.
-/

namespace SimpleFiveAllDivisors
open Polynomial Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem imprimitive_prime (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  haveI := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  haveI : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith


/-- For odd d>1 there is a prime at which the multiplicative order of 3 is exactly 4d. -/
theorem primitive_three {d : ℕ} (ho : Odd d) (hd : 1 < d) :
    ∃ p : ℕ, p.Prime ∧ orderOf (3 : ZMod p) = 4*d := by
  let m := 4*d
  let C := eval (3:ℤ) (cyclotomic m ℤ)
  let N := C.natAbs
  have hm : 1 < m := by dsimp [m]; omega
  have low : 2 ^ m.totient < N := by
    have bound := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n:=m) (q:=3) hm (by decide)
    norm_num at bound
    exact bound
  have hN : 1 < N := lt_of_le_of_lt (Nat.one_le_two_pow) low
  have rootAt (p : ℕ) (hpC : (p:ℤ) ∣ C) :
      IsRoot (cyclotomic m (ZMod p)) (3 : ZMod p) := by
    rw [IsRoot.def]
    have h := cyclotomic.eval_apply (3:ℤ) m (Int.castRingHom (ZMod p))
    simp only [eq_intCast, Int.cast_ofNat] at h
    rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hpC
  have oddC : ¬ (2:ℤ) ∣ C := by
    intro hpC
    haveI : NeZero (d : ZMod 2) := ⟨by simpa only [Ne, ZMod.natCast_eq_zero_iff]
      using (Nat.not_even_iff_odd.mpr ho ∘ even_iff_two_dvd.mpr)⟩
    have root2 : IsRoot (cyclotomic (2^2*d) (ZMod 2)) (3 : ZMod 2) := rootAt 2 hpC
    have prim : IsPrimitiveRoot (3 : ZMod 2) d :=
      isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp root2
    have eq := prim.eq_orderOf
    rw [show (3:ZMod 2)=1 by decide, orderOf_one] at eq
    omega
  by_contra! none
  have bad (p : ℕ) (hp : p.Prime) (hpN : p ∣ N) :
      p ∣ m ∧ (∀ t, t.Prime → t ∣ m → t ≤ p) ∧ ¬ (p^2 ∣ N) := by
    have hpC : (p:ℤ) ∣ C := Int.natCast_dvd.mpr hpN
    have hpm : p ∣ m := by
      by_contra h
      letI : Fact p.Prime := ⟨hp⟩
      letI : NeZero (m : ZMod p) := ⟨by simpa only [Ne, ZMod.natCast_eq_zero_iff] using h⟩
      exact none p hp (isRoot_cyclotomic_iff.mp (rootAt p hpC)).eq_orderOf.symm
    have hp2 : p ≠ 2 := by rintro rfl; exact oddC (by exact_mod_cast hpC)
    obtain ⟨hmax,hex⟩ := imprimitive_prime 3 (by norm_num) m p (by omega) hp hp2 hpm hpC
    refine ⟨hpm,hmax,?_⟩
    intro hs
    apply hex
    have z : (↑(p^2):ℤ) ∣ C := Int.natCast_dvd.mpr hs
    exact_mod_cast z
  obtain ⟨p,hp,hpN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hpm,hmax,hex⟩ := bad p hp hpN
  have same {q : ℕ} (hq : q.Prime) (hqN : q ∣ N) : q=p := by
    obtain ⟨hqm,hqmax,_⟩ := bad q hq hqN
    exact le_antisymm (hmax q hq hqm) (hqmax p hp hpm)
  have eqN := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : N ≠ 0) same
  have eqe : N.factorization p = N.primeFactorsList.length := by
    conv_lhs => rw [eqN]
    simp [hp.factorization_pow]
  have e1 : N.factorization p ≤ 1 := by
    by_contra! contra
    exact hex ((hp.pow_dvd_iff_le_factorization (by omega)).mpr contra)
  have Nle : N ≤ p := by
    calc
      N = p ^ N.factorization p := by rwa [eqe]
      _ ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos e1
      _ = p := pow_one _
  have pphi := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < m)) (Nat.totient_dvd_of_dvd hpm)
  rw [Nat.totient_prime hp] at pphi
  have grow := Nat.lt_two_pow_self (n:=m.totient)
  omega

private theorem odd_lift {a b e : ℕ} (ho : Odd e) (hd : a ∣ e) :
    b ^ a + 1 ∣ b ^ e + 1 := by
  obtain ⟨k,rfl⟩ := hd
  have hk := ho.of_dvd_nat (dvd_mul_left k a)
  simpa [pow_mul] using hk.nat_add_dvd_pow_add_pow (b^a) 1

/-- The prime of order 4d divides the 3-component and hence divides n. -/
theorem divisor_prime {n u d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 = 2*u)
    (hu : Odd u) (hdu : d ∣ u) (hd : 1 < d) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ∣ 9^d+1 ∧
      p ∣ 9^u+1 ∧ orderOf (3 : ZMod p) = 4*d ∧ 4*d ∣ p-1 := by
  obtain ⟨p,hp,horder⟩ := primitive_three (hu.of_dvd_nat hdu) hd
  haveI : Fact p.Prime := ⟨hp⟩
  have hpow : (3 : ZMod p)^(4*d) = 1 := horder ▸ pow_orderOf_eq_one (3 : ZMod p)
  have hz : (3 : ZMod p) ≠ 0 := by
    intro eq; rw [eq,zero_pow (by omega : 4*d ≠ 0)] at hpow; exact zero_ne_one hpow
  have hdiv := ZMod.orderOf_dvd_card_sub_one hz
  rw [horder] at hdiv
  have large := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) hdiv
  have hp2 : p ≠ 2 := by omega
  have hnot : (3 : ZMod p)^(2*d) ≠ 1 := by
    intro h
    have dv := orderOf_dvd_of_pow_eq_one h
    rw [horder] at dv
    have := Nat.le_of_dvd (by omega : 0 < 2*d) dv
    omega
  have hs : ((3 : ZMod p)^(2*d))^2 = 1 := by
    rw [← pow_mul,show 2*d*2=4*d by omega,hpow]
  have hneg := (sq_eq_one_iff.mp hs).resolve_left hnot
  have hpd : p ∣ 9^d+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [show (9:ZMod p) = (3:ZMod p)^2 by norm_num, ←pow_mul, hneg, neg_add_cancel]
  have hpu := hpd.trans (odd_lift hu hdu)
  have comp : p ∣ 1 + 3 ^ n.factorization 3 := by rw [he,pow_mul,Nat.add_comm]; exact hpu
  have pn := dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src hn h3 comp)
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩,hp2,by omega,by omega,hpd,hpu,horder,hdiv⟩

/-- The nontrivial divisors of the odd half-exponent all require distinct primes. -/
theorem divisors_card {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∈ n.primeFactors) (he : n.factorization 3 = 2*u) (hu : Odd u) :
    u.divisors.card - 1 ≤ (n.primeFactors.filter (fun p =>
      p ≠ 5 ∧ p%4 = 1 ∧ 4*u.minFac < p ∧ p ∣ 9^u+1)).card := by
  classical
  let D := u.divisors.erase 1
  let T := n.primeFactors.filter (fun p => p ≠ 5 ∧ p%4 = 1 ∧ 4*u.minFac < p ∧ p ∣ 9^u+1)
  have W (d : D) : ∃ p ∈ T, orderOf (3 : ZMod p) = 4*d.val := by
    obtain ⟨hne,hmd⟩ := Finset.mem_erase.mp d.property
    obtain ⟨hd,un⟩ := Nat.mem_divisors.mp hmd
    have dp := Nat.pos_of_dvd_of_pos hd hu.pos
    have gt : 1 < d.val := by omega
    obtain ⟨p,hpn,h2,h3p,h5,hs,ht,ho,hdiv⟩ := divisor_prime hn h3 he hu hd gt
    have hp := (Nat.prime_of_mem_primeFactors hpn).two_le
    have h4 : 4 ∣ p-1 := (dvd_mul_right 4 _).trans hdiv
    have lb := Nat.le_of_dvd (by omega : 0 < p-1) hdiv
    have hmin := Nat.minFac_le_of_dvd gt hd
    exact ⟨p,Finset.mem_filter.mpr ⟨hpn,h5,by omega,by omega,ht⟩,ho⟩
  choose f hf ho using W
  let g (d : D) : T := ⟨f d,hf d⟩
  have inj : Function.Injective g := by
    intro d e h
    have same : f d = f e := congrArg Subtype.val h
    have hd := ho d
    rw [same,ho e] at hd
    exact Subtype.ext (by omega)
  have card := Finset.card_le_card_of_injective inj
  simpa only [D,T,Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr hu.pos.ne')] using card

end SimpleFiveAllDivisors

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
open Finset

/- Exponent two at three and odd binary exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    5 ∣ n → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    ((∑ q ∈ (n.primeFactors.erase 5).filter (fun q => q%3=2 ∧ n.factorization q%2=1),
      ((q+1).factorization 3 + (n.factorization q).factorization 3)) + 1 = n.factorization 3) →
    n.factorization 3=2 → Odd (padicValNat 2 n) →
    padicValNat 2 n % 12 ∈ ({1,5,7,11} : Finset ℕ) →
    (∀ q ∈ n.primeFactors.erase 5, q ≠ 2 → ¬3 ∣ 1+q^n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q%3=2 → (q%5=2 ∨ q%5=3) → 4 ∣ n.factorization q ∧ q^4 ∣ n) →
    padicValNat 2 n ≤ A

/- Exponent two at three and even binary exponent. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    5 ∣ n → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    ((∑ q ∈ (n.primeFactors.erase 5).filter (fun q => q%3=2 ∧ n.factorization q%2=1),
      ((q+1).factorization 3 + (n.factorization q).factorization 3)) + 1 = n.factorization 3) →
    n.factorization 3=2 → Even (padicValNat 2 n) →
    (4 ∣ padicValNat 2 n ∧ ∃ t ∈ n.primeFactors.erase 5,
      t ≠ 2 ∧ (t%9=2 ∨ t%9=5) ∧ (n.factorization t%6=1 ∨ n.factorization t%6=5) ∧
      (1+t^n.factorization t).factorization 3=1 ∧
      (∀ q ∈ n.primeFactors.erase 5, q≠t → ¬3∣1+q^n.factorization q) ∧
      (∀ q ∈ n.primeFactors, q≠t → q%3=2 → (q%5=2 ∨ q%5=3) →
        4 ∣ n.factorization q ∧ q^4 ∣ n)) →
    padicValNat 2 n ≤ A

/- Large odd part of the exponent of three, with primitive witnesses for all nontrivial divisors. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    5 ∣ n → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    ((∑ q ∈ (n.primeFactors.erase 5).filter (fun q => q%3=2 ∧ n.factorization q%2=1),
      ((q+1).factorization 3 + (n.factorization q).factorization 3)) + 1 = n.factorization 3) →
    ∀ u : ℕ, Odd u → n.factorization 3=2*u → 23 ≤ u →
    (∀ l ∈ ({3,5,7,11,13,17,19} : Finset ℕ), ¬ l ∣ u) →
    (∀ l j : ℕ, l.Prime → l^(j+1) ∣ u → ∃ p : ℕ, p.Prime ∧ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧
      p ∣ 9 ^ (l^(j+1)) + 1 ∧ orderOf (-9 : ZMod p) = l^(j+1) ∧
      orderOf (3 : ZMod p) = 4*l^(j+1) ∧ 4*l^(j+1) ∣ p-1 ∧
      ((l%5 = 2 ∨ l%5 = 3) → (p%5 = 2 ∨ p%5 = 3))) →
    (let T := n.primeFactors.filter (fun p => p ≠ 5 ∧ p%4 = 1 ∧ 4*u.minFac < p ∧ p ∣ 9^u+1)
    (∑ l ∈ u.primeFactors, u.factorization l) ≤ T.card ∧
      (∑ l ∈ u.primeFactors.filter (fun l => l%5 = 2 ∨ l%5 = 3), u.factorization l) ≤
        (T.filter (fun p => p%5 = 2 ∨ p%5 = 3)).card) →
    (∀ d : ℕ, d ∣ u → 1 < d → ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ∣ 9^d+1 ∧
      p ∣ 9^u+1 ∧ orderOf (3 : ZMod p) = 4*d ∧ 4*d ∣ p-1) →
    (u.divisors.card - 1 ≤ (n.primeFactors.filter (fun p =>
      p ≠ 5 ∧ p%4 = 1 ∧ 4*u.minFac < p ∧ p ∣ 9^u+1)).card) →
    padicValNat 2 n ≤ A

section

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1,oneOdd⟩ ⟨A2,oneEven⟩ ⟨A3,large⟩
  refine ⟨max (max A1 A2) A3,?_⟩
  intro n hn S hs hcard h3 hres h7 huExist h5 e5 hsource
  obtain ⟨u,hu,he,range,forbidden⟩ := huExist
  have mem3 : 3 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_three,?_,hn.2.ne'⟩
    exact (dvd_pow_self 3 (by decide : 2≠0)).trans (((hs 3).mp h3).2.2)
  have mem5 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,hn.2.ne'⟩
  have onlyFive := SimpleFiveBalance.only_three_supplies_five hn mem3 hu he e5
  have weights := SimpleFiveBalance.remaining_weight hn mem5 e5
  rcases range with rfl | big
  · have e3 : n.factorization 3=2 := by simpa using he
    by_cases ao : Odd (padicValNat 2 n)
    · have res := SimpleFiveBalance.dyadic_residues hn mem3 mem5 e3 e5
      simp only [Finset.mem_insert,Finset.mem_singleton] at res
      have oddRes : padicValNat 2 n % 12 ∈ ({1,5,7,11}:Finset ℕ) := by
        simp only [Finset.mem_insert,Finset.mem_singleton]
        have := Nat.odd_iff.mp ao
        omega
      have noOthers : ∀ q ∈ n.primeFactors.erase 5, q≠2 → ¬3∣1+q^n.factorization q := by
        obtain ⟨t,ht,hval,hnine,other⟩ := SimpleFiveBalance.second_supplier hn mem5 e5 e3
        have mem2 : 2 ∈ n.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by decide,
          Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
            OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩⟩
        have eo : n.factorization 2 % 2=1 := by rwa [Nat.factorization_def _ Nat.prime_two,←Nat.odd_iff]
        have power := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.pmod_two_odd (by decide : 2%3=2) eo
        have hd : 3 ∣ 1+2^n.factorization 2 := by omega
        have eq : t=2 := by
          by_contra h
          exact other 2 mem2 (Ne.symm h) hd
        simpa only [eq] using other
      exact (oneOdd n hn S hs hcard h3 hres h7 h5 e5 hsource onlyFive weights e3 ao oddRes noOthers (fun q hq => SimpleFiveBalance.fourth_power (q:=q) hn mem3 mem5 e3 e5 ao hq)).trans
        ((le_max_left A1 A2).trans (le_max_left _ _))
    · have ev : Even (padicValNat 2 n) := Nat.not_odd_iff_even.mp ao
      exact (oneEven n hn S hs hcard h3 hres h7 h5 e5 hsource onlyFive weights e3 ev
        (SimpleFiveBalance.even_exception hn mem3 mem5 e3 e5 ev)).trans
        ((le_max_right A1 A2).trans (le_max_left _ _))
  · have u5 : ¬5∣u := forbidden 5 (by decide)
    exact (large n hn S hs hcard h3 hres h7 h5 e5 hsource onlyFive weights u hu he big forbidden
      (fun l j hl hd => SimpleFiveLayers.layer hn mem3 he hu u5 (l:=l) (j:=j) hl hd)
      (SimpleFiveLayers.count_layers hn mem3 he hu u5)
      (fun d hd hgt => SimpleFiveAllDivisors.divisor_prime hn mem3 he hu (d:=d) hd hgt)
      (SimpleFiveAllDivisors.divisors_card hn mem3 he hu)).trans (le_max_right _ _)

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
