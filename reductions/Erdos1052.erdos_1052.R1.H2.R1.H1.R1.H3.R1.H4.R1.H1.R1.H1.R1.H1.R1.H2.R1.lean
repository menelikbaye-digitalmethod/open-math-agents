import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Two valuation obstructions to the 10169 source

The binary term cannot supply either 281 or 13121. The 10169 term has
valuation exactly one plus the valuation of its exponent at either prime.
If both exponent valuations are odd, three more repeated primes follow from
the larger odd multiples of 410. Otherwise every even exponent valuation
requires an odd contribution from a different source in the unitary product.
Both remaining uniform bounds are open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1

lemma prime_2274977 : Nat.Prime 2274977 := by
  apply lucas_primality 2274977 (3:ZMod 2274977) (by reduce_mod_char)
  intro q hq hd
  rw [show 2274977-1 = 2*2*2*2*2*11*23*281 by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 281)] at hd
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h) <;> subst q <;> reduce_mod_char <;> decide

lemma prime_303094469 : Nat.Prime 303094469 := by
  apply lucas_primality 303094469 (2:ZMod 303094469) (by reduce_mod_char)
  intro q hq hd
  rw [show 303094469-1 = 2*2*41*281*6577 by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 281), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 6577)] at hd
  rcases hd with ((((h|h)|h)|h)|h) <;> subst q <;> reduce_mod_char <;> decide

lemma prime_299106317 : Nat.Prime 299106317 := by
  apply lucas_primality 299106317 (2:ZMod 299106317) (by reduce_mod_char)
  intro q hq hd
  rw [show 299106317-1 = 2*2*41*139*13121 by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 139), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13121)] at hd
  rcases hd with ((((h|h)|h)|h)|h) <;> subst q <;> reduce_mod_char <;> decide

lemma prime_43249589 : Nat.Prime 43249589 := by
  apply lucas_primality 43249589 (3:ZMod 43249589) (by reduce_mod_char)
  intro q hq hd
  rw [show 43249589-1 = 2*2*31*41*47*181 by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 181)] at hd
  rcases hd with (((((h|h)|h)|h)|h)|h) <;> subst q <;> reduce_mod_char <;> decide

lemma prime_6766071484961 : Nat.Prime 6766071484961 := by
  apply lucas_primality 6766071484961 (3:ZMod 6766071484961) (by reduce_mod_char)
  intro q hq hd
  rw [show 6766071484961-1 = 2*2*2*2*2*5*1103*2591*14797 by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1103), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2591), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 14797)] at hd
  rcases hd with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h) <;> subst q <;> reduce_mod_char <;> decide

lemma prime_12112549 : Nat.Prime 12112549 := by
  apply lucas_primality 12112549 (6:ZMod 12112549) (by reduce_mod_char)
  intro q hq hd
  rw [show 12112549-1 = 2*2*3*7*41*3517 by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3517)] at hd
  rcases hd with (((((h|h)|h)|h)|h)|h) <;> subst q <;> reduce_mod_char <;> decide

lemma prime_3945413 : Nat.Prime 3945413 := by
  apply lucas_primality 3945413 (2:ZMod 3945413) (by reduce_mod_char)
  intro q hq hd
  rw [show 3945413-1 = 2*2*239*4127 by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 239), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4127)] at hd
  rcases hd with (((h|h)|h)|h) <;> subst q <;> reduce_mod_char <;> decide

lemma prime_3034598627299 : Nat.Prime 3034598627299 := by
  apply lucas_primality 3034598627299 (3:ZMod 3034598627299) (by reduce_mod_char)
  intro q hq hd
  rw [show 3034598627299-1 = 2*3*7*18313*3945413 by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 18313), Nat.prime_dvd_prime_iff_eq hq prime_3945413] at hd
  rcases hd with ((((h|h)|h)|h)|h) <;> subst q <;> reduce_mod_char <;> decide

lemma prime_167327768309266861 : Nat.Prime 167327768309266861 := by
  apply lucas_primality 167327768309266861 (2:ZMod 167327768309266861) (by reduce_mod_char)
  intro q hq hd
  rw [show 167327768309266861-1 = 2*2*3*5*919*3034598627299 by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 919), Nat.prime_dvd_prime_iff_eq hq prime_3034598627299] at hd
  rcases hd with (((((h|h)|h)|h)|h)|h) <;> subst q <;> reduce_mod_char <;> decide

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

theorem binary_excluded {a r : ℕ} (ha : a%820=410) (row : r=281 ∨ r=13121) : ¬ r∣1+2^a := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (1+2^a) r).mpr hd
  push_cast at hz
  have neg : (2:ZMod r)^a = -1 := by linear_combination hz
  rcases row with rfl|rfl
  · have pos : ((2:ZMod 281)^a)^35=1 := by
      rw [←pow_mul,show a*35=70*(a/2) by omega,pow_mul,show (2:ZMod 281)^70=1 by reduce_mod_char,one_pow]
    rw [neg] at pos
    exact (by decide : ¬ ((-1:ZMod 281)^35=1)) pos
  · have pos : ((2:ZMod 13121)^a)^2=-1 := by
      rw [←pow_mul,show a*2=328*(5*(a/820)+2)+164 by omega,pow_add,pow_mul,
        show (2:ZMod 13121)^328=1 by reduce_mod_char,one_pow,one_mul]
      reduce_mod_char
    rw [neg] at pos
    exact (by decide : ¬ ((-1:ZMod 13121)^2=-1)) pos

/-- The same valuation identity also accounts for the parity information at 821. -/
theorem source_valuation {e r : ℕ} (he : e%820=410) (row : r∈({281,821,13121}:Finset ℕ)) :
    (1+10169^e).factorization r=1+e.factorization r := by
  have enum : r=281 ∨ r=821 ∨ r=13121 := by simpa only [Finset.mem_insert,Finset.mem_singleton] using row
  have rp : r.Prime := by rcases enum with rfl|rfl|rfl <;> norm_num
  letI : Fact r.Prime := ⟨rp⟩
  have div : r∣10169^410+1 := by rcases enum with rfl|rfl|rfl <;> decide
  have sq : ¬ r^2∣10169^410+1 := by rcases enum with rfl|rfl|rfl <;> decide
  have v : padicValNat r (10169^410+1)=1 := by
    have nz : (10169:ℕ)^410+1≠0 := by positivity
    have lo := (padicValNat_dvd_iff_le (n:=1) nz).mp (by simpa using div)
    have hi := mt (padicValNat_dvd_iff_le (n:=2) nz).mpr sq
    omega
  let m := e/410
  have em : e=410*m := by dsimp [m]; omega
  have mp : m≠0 := by dsimp [m]; omega
  have mo : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have nr : ¬r∣10169^410 := fun d => (show ¬r∣10169 by rcases enum with rfl|rfl|rfl <;> decide) (rp.dvd_of_dvd_pow d)
  have away : ¬r∣410 := by rcases enum with rfl|rfl|rfl <;> decide
  have oddp : r≠2 := by omega
  have eq := padicValNat.pow_add_pow (p:=r) (x:=10169^410) (y:=1) (rp.odd_of_ne_two oddp) div nr mo
  rw [one_pow,v] at eq
  simpa only [Nat.factorization_def _ rp,em,pow_mul,add_comm 1 ((10169^410)^m),
      padicValNat.mul (by decide : (410:ℕ)≠0) mp,padicValNat.eq_zero_of_not_dvd away,zero_add] using eq

theorem forced {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (par : ∀q∈n.primeFactors, q%3=2 → n.factorization q%2=0)
    (a : padicValNat 2 n%820=410) (qm : 10169∈S) (e : n.factorization 10169%820=410) :
    43249589∈S ∧ 6766071484961∈S ∧ 12112549∣n ∧ 167327768309266861∣n := by
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have old := (hs 10169).mp qm
  have oldMem := Nat.mem_primeFactors.mpr ⟨old.1,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans old.2.2,hn.2.ne'⟩
  have bin : 1+2^410 ∣ 1+2^(n.factorization 2) := by rw [fact2_eq]; exact one_add_pow_dvd_of_odd_mul a
  have src : 1+10169^410 ∣ 1+10169^(n.factorization 10169) := one_add_pow_dvd_of_odd_mul e
  have pull {q t : ℕ} (pr : t.Prime) (nt : t ≠ 2) (mem : q∈n.primeFactors) (dvd : t∣1+q^(n.factorization q)) : t∣n :=
    dvd_of_dvd_two_mul (cop2 pr nt) (dvd_two_mul_of_src hn mem dvd)
  have repeated {t : ℕ} (prime : t.Prime) (nt : t≠2) (mod : t%3=2) (dvd : t∣n) : t∈S := by
    have tm := Nat.mem_primeFactors.mpr ⟨prime,dvd,hn.2.ne'⟩
    have vp := fact_pos tm
    have even := par t tm mod
    exact (hs t).mpr ⟨prime,nt,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  exact ⟨repeated prime_43249589 (by decide) (by decide)
    (pull prime_43249589 (by decide) two ((by decide : 43249589∣1+2^410).trans bin)),
    repeated prime_6766071484961 (by decide) (by decide)
    (pull prime_6766071484961 (by decide) oldMem ((by decide : 6766071484961∣1+10169^410).trans src)),
    pull prime_12112549 (by decide) two ((by decide : 12112549∣1+2^410).trans bin),
    pull prime_167327768309266861 (by decide) oldMem ((by decide : 167327768309266861∣1+10169^410).trans src)⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

theorem second_source {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (old : 10169∈n.primeFactors)
    (row : r=281 ∨ r=13121) (even : n.factorization r%2=0) (ha : padicValNat 2 n%820=410)
    (he : n.factorization 10169%820=410) (low : Even ((n.factorization 10169).factorization r)) :
    ∃ q ∈ n.primeFactors, q≠2 ∧ q≠10169 ∧ q≠r ∧
      Odd ((1+q^n.factorization q).factorization r) ∧ r∣1+q^n.factorization q := by
  have rp : r.Prime := by rcases row with rfl|rfl <;> norm_num
  let f := fun q => (1+q^n.factorization q).factorization r
  have eqn : n.factorization r = (2*n).factorization r := by
    have nd : ¬r∣2 := by rcases row with rfl|rfl <;> decide
    rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.coe_add,Pi.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
  have bal : n.factorization r = f 10169 + ∑ q∈n.primeFactors.erase 10169,f q := by
    rw [eqn,←prod_eq_two_mul hn,Nat.factorization_prod (g:=fun q => 1+q^n.factorization q)
      (S:=n.primeFactors) (fun q _ => Nat.ne_of_gt (Nat.add_pos_left Nat.zero_lt_one _)),Finsupp.finsetSum_apply]
    exact (Finset.add_sum_erase n.primeFactors f old).symm
  have oldv : f 10169 = 1+(n.factorization 10169).factorization r :=
    source_valuation he (by rcases row with rfl|rfl <;> decide)
  rw [oldv] at bal
  rw [Nat.even_iff] at low
  have odd : Odd (∑ q∈n.primeFactors.erase 10169,f q) := Nat.odd_iff.mpr (by omega)
  obtain ⟨q,hq⟩ := Finset.card_pos.mp ((Finset.odd_sum_iff_odd_card_odd f).mp odd).pos
  obtain ⟨mem,ho⟩ := Finset.mem_filter.mp hq
  obtain ⟨other,qm⟩ := Finset.mem_erase.mp mem
  have dvd : r ∣ 1+q^n.factorization q := by
    by_contra h; exact ho.pos.ne' (Nat.factorization_eq_zero_of_not_dvd h)
  refine ⟨q,qm,?_,other,?_,ho,dvd⟩
  · rintro rfl; rw [fact2_eq] at dvd; exact binary_excluded ha row dvd
  · rintro rfl
    have ep := fact_pos qm
    exact rp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self _ (by omega : n.factorization q≠0))).mpr dvd)

/-- An odd valuation of r in e makes 410*r divide e with odd cofactor. -/
theorem lift_factor {e r : ℕ} (he : e%820=410) (rp : r.Prime) (nr : ¬r∣410)
    (dv : r∣e) : 1+10169^(410*r)∣1+10169^e := by
  let m := e/410
  have em : e=410*m := by dsimp [m]; omega
  have mo : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  rw [em] at dv
  obtain ⟨u,hu⟩ := (rp.dvd_mul.mp dv).resolve_left nr
  rw [hu] at mo
  have uo := (Nat.odd_mul.mp mo).2
  have lift := Odd.nat_add_dvd_pow_add_pow (10169^(410*r)) 1 uo
  rw [one_pow,←pow_mul] at lift
  simpa only [em,hu,←Nat.mul_assoc,add_comm 1] using lift

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem modular_factor {q b t : ℕ} (h : (1:ZMod q)+(b:ZMod q)^t=0) : q ∣ 1+b^t :=
  (ZMod.natCast_eq_zero_iff _ q).mp (by push_cast; exact h)

theorem new_factors {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (par : ∀q∈n.primeFactors, q%3=2 → n.factorization q%2=0)
    (mem : 10169∈n.primeFactors) (he : n.factorization 10169%820=410) :
    (281∣n.factorization 10169 → 2274977∈S ∧ 303094469∈S) ∧
    (13121∣n.factorization 10169 → 299106317∈S) := by
  have repeated {q : ℕ} (pr : q.Prime) (nt : q≠2) (mod : q%3=2) (dvd : q∣1+10169^n.factorization 10169) : q∈S := by
    have qn := dvd_of_dvd_two_mul (cop2 pr nt) (dvd_two_mul_of_src hn mem dvd)
    have qm := Nat.mem_primeFactors.mpr ⟨pr,qn,hn.2.ne'⟩
    have pos := fact_pos qm
    have ev := par q qm mod
    exact (hs q).mpr ⟨pr,nt,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  constructor
  · intro h
    have lift := lift_factor he (by norm_num : Nat.Prime 281) (by decide) h
    have f : 2274977 ∣ 1+10169^(410*281) := modular_factor (by reduce_mod_char)
    have g : 303094469 ∣ 1+10169^(410*281) := modular_factor (by reduce_mod_char)
    exact ⟨repeated prime_2274977 (by decide) (by decide) (f.trans lift),
      repeated prime_303094469 (by decide) (by decide) (g.trans lift)⟩
  · intro h
    have lift := lift_factor he (by norm_num : Nat.Prime 13121) (by decide) h
    have f : 299106317 ∣ 1+10169^(410*13121) := modular_factor (by reduce_mod_char)
    exact repeated prime_299106317 (by decide) (by decide) (f.trans lift)

private lemma even_of_odd_next {x : ℕ} (h : Odd (1+x)) : Even x := by
  rw [Nat.odd_iff] at h
  exact Nat.even_iff.mpr (by omega)

private lemma odd_of_not_even {x : ℕ} (h : ¬ Even x) : Odd x := by
  rw [Nat.even_iff] at h
  exact Nat.odd_iff.mpr (by omega)

/-- Both exponent valuations are odd, forcing three additional repeated primes. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S → a % 820 = 410 → 821 ∈ S → 10169 ∈ S →
    181549 ∣ n → ¬ 821 ∣ a →
    v 10169 % 820 = 410 → Odd ((1 + 10169 ^ v 10169).factorization 821) →
    37 ∣ n → 101 ∈ S → 281 ∈ S → 4973 ∈ S → 13121 ∈ S →
    43249589∈S → 6766071484961∈S → 12112549∣n → 167327768309266861∣n →
    Even ((v 10169).factorization 821) →
    Odd ((v 10169).factorization 281) → Odd ((v 10169).factorization 13121) →
    281*13121 ∣ v 10169 → 2274977∈S → 303094469∈S → 299106317∈S → a ≤ A

/-- At least one exponent valuation is even, requiring another odd contributor. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S → a % 820 = 410 → 821 ∈ S → 10169 ∈ S →
    181549 ∣ n → ¬ 821 ∣ a →
    v 10169 % 820 = 410 → Odd ((1 + 10169 ^ v 10169).factorization 821) →
    37 ∣ n → 101 ∈ S → 281 ∈ S → 4973 ∈ S → 13121 ∈ S →
    43249589∈S → 6766071484961∈S → 12112549∣n → 167327768309266861∣n →
    Even ((v 10169).factorization 821) →
    (Even ((v 10169).factorization 281) ∨ Even ((v 10169).factorization 13121)) →
    (∀ r∈({281,13121}:Finset ℕ), Even ((v 10169).factorization r) →
      ∃ q∈n.primeFactors, q≠2 ∧ q≠10169 ∧ q≠r ∧ Odd ((1+q^v q).factorization r) ∧ r∣1+q^v q) →
    (281∣v 10169 → 2274977∈S ∧ 303094469∈S) →
    (13121∣v 10169 → 299106317∈S) → a ≤ A

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨B,left⟩ ⟨C,right⟩
  refine ⟨max B C,?_⟩
  intro n a v hn S hs card bad three big simple par seed sz suppliers a20 s5 s41 ha s821 s10169 d181 a821 he odd821 d37 s101 s281 s4973 s13121
  have data := (hs 10169).mp s10169
  have qm := Nat.mem_primeFactors.mpr ⟨data.1,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans data.2.2,hn.2.ne'⟩
  obtain ⟨f1,f2,f3,f4⟩ := forced hn hs par ha s10169 he
  have v821 := source_valuation (r:=821) he (by decide)
  have even821 : Even ((n.factorization 10169).factorization 821) :=
    even_of_odd_next (v821 ▸ odd821)
  obtain ⟨extra281,extra13121⟩ := new_factors hn hs par qm he
  have getDonor (r : ℕ) (mem : r∈({281,13121}:Finset ℕ)) (ev : Even ((n.factorization 10169).factorization r)) :
      ∃ q∈n.primeFactors, q≠2 ∧ q≠10169 ∧ q≠r ∧ Odd ((1+q^n.factorization q).factorization r) ∧ r∣1+q^n.factorization q := by
    have cases : r=281 ∨ r=13121 := by simpa using mem
    have rm : r∈S := by rcases cases with rfl|rfl <;> assumption
    have d := (hs r).mp rm
    have member := Nat.mem_primeFactors.mpr ⟨d.1,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans d.2.2,hn.2.ne'⟩
    have m : r%3=2 := by rcases cases with rfl|rfl <;> decide
    exact second_source hn qm cases (par r member m) ha he ev
  by_cases low : Even ((n.factorization 10169).factorization 281) ∨ Even ((n.factorization 10169).factorization 13121)
  · exact (right n hn S hs card bad three big simple par seed sz suppliers a20 s5 s41 ha s821 s10169 d181 a821 he odd821 d37 s101 s281 s4973 s13121 f1 f2 f3 f4 even821 low getDonor extra281 extra13121).trans (le_max_right ..)
  · simp only [not_or] at low
    have h1 : Odd ((n.factorization 10169).factorization 281) := odd_of_not_even low.1
    have h2 : Odd ((n.factorization 10169).factorization 13121) := odd_of_not_even low.2
    have div {r : ℕ} (odd : Odd ((n.factorization 10169).factorization r)) : r∣n.factorization 10169 := by
      by_contra no; exact odd.pos.ne' (Nat.factorization_eq_zero_of_not_dvd no)
    obtain ⟨x,y⟩ := extra281 (div h1)
    have z := extra13121 (div h2)
    have both := (show Nat.Coprime 281 13121 by decide).mul_dvd_of_dvd_of_dvd (div h1) (div h2)
    exact (left n hn S hs card bad three big simple par seed sz suppliers a20 s5 s41 ha s821 s10169 d181 a821 he odd821 d37 s101 s281 s4973 s13121 f1 f2 f3 f4 even821 h1 h2 both x y z).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
