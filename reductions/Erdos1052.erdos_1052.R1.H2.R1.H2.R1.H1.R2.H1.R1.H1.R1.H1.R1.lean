import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1

/-! Binary seed and incoming multiplicity restrictions for the odd-valuation linear supplier of 19. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1
-- Credit: @RubberDuckDebug316
-- The prior linear supplier branch and the odd-exponent test for a prime 3 modulo 4 are
-- @kumagi's #72898. The strengthened seed congruence is the classical Fermat factor condition.
-- The common ancestors supply the unitary prime balance and the admissibility bound 2100.

namespace OMA.NineteenOdd

theorem doubled_seed {p a t : ℕ} (pp : p.Prime) (p2 : 2 < p) (four : 4 ∣ a)
    (power : 2^t ∣ a) (seed : p ∣ 2^a+1) : 2^(t+2) ∣ p-1 := by
  let : Fact p.Prime := ⟨pp⟩
  have nz : (2 : ZMod p) ≠ 0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact (not_le_of_gt p2) (Nat.le_of_dvd (by decide) d)
  have neg : (-1 : ZMod p) ≠ 1 := by intro h; apply nz; linear_combination -h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr seed
  push_cast at hz
  have anti : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left hz
  obtain ⟨k, hk⟩ := four
  let x := (2 : ZMod p)^k
  have x4 : x^4 = -1 := by dsimp [x]; rw [← pow_mul, Nat.mul_comm, ← hk]; exact anti
  let y := x^3 - x
  have sq : y^2 = 2 := by
    calc y^2 = x^2*(x^4+1)-2*x^4 := by dsimp [y]; ring
         _ = 2 := by rw [x4]; ring
  obtain ⟨u, hu⟩ := power
  let w := y^u
  have wh : w^(2^(t+1)) = -1 := by
    calc w^(2^(t+1)) = (y^2)^a := by
           dsimp [w]
           rw [← pow_mul, ← pow_mul, hu, pow_succ]
           congr 1
           ring
         _ = -1 := by rw [sq]; exact anti
  have order := orderOf_eq_prime_pow (p := 2) (n := t+1)
    (show w^(2^(t+1)) ≠ 1 from wh.trans_ne neg)
    (show w^(2^((t+1)+1)) = 1 by rw [pow_succ, pow_mul, wh]; norm_num)
  have yn : y ≠ 0 := fun eq => nz (by rw [← sq, eq]; norm_num)
  rw [← order]
  exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero u yn)

theorem seed_modulus {p a : ℕ} (pp : p.Prime) (p2 : 2 < p) (h16 : 16 ∣ a)
    (seed : p ∣ 2^a + 1) (h3 : p%3=1) (h19 : p%19=18) :
    p%3648 = 3457 ∧ ∃ H : ℕ, p+1=38*H ∧ H%96=91 := by
  have d : 64 ∣ p-1 := doubled_seed (t := 4) pp p2 ((by decide : 4 ∣ 16).trans h16) h16 seed
  obtain ⟨v,hv⟩ := d
  have eq : p%3648=3457 := by omega
  refine ⟨eq,p/38+1,?_,?_⟩ <;> omega

end OMA.NineteenOdd

namespace OMA.NineteenOdd

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2 (prod_eq_two_mul_up)

theorem component_transfer {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (pp : p.Prime) (p2 : p ≠ 2) (d : p ∣ 1+q^n.factorization q) : p ∣ n := by
  have all := d.trans (Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) qm)
  rw [prod_eq_two_mul_up hn] at all
  exact (pp.dvd_mul.mp all).resolve_left (fun h => p2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left pp.ne_one))

theorem residual_prime {H : ℕ} (rem : H%4=3) : ∃ h : ℕ, h.Prime ∧ h ∣ H ∧ h%4=3 := by
  induction H using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p pp => exact ⟨p,pp,dvd_rfl,rem⟩
  | mul u v ihu ihv =>
    by_cases first : u%4=3
    · obtain ⟨p,pp,du,re⟩ := ihu first
      exact ⟨p,pp,du.mul_right v,re⟩
    · have last : v%4=3 := by
        rw [Nat.mul_mod] at rem
        have hu := Nat.mod_lt u (by decide : 0<4)
        have hv := Nat.mod_lt v (by decide : 0<4)
        interval_cases (u%4) <;> interval_cases (v%4) <;> omega
      obtain ⟨p,pp,dv,re⟩ := ihv last
      exact ⟨p,pp,dv.mul_left u,re⟩

theorem other_recipient {n z r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (zm : z∈n.primeFactors)
    (z2 : 2<z) (h16 : 16∣padicValNat 2 n) (seed : z∣2^padicValNat 2 n+1)
    (h3 : z%3=1) (h19 : z%19=18) (odd : Odd (n.factorization z))
    (single : ¬19^2∣1+z^n.factorization z) (rp : r.Prime) (r2 : 2<r) (rd : r∣2^padicValNat 2 n+1) :
    ∃ H h : ℕ, z+1=38*H ∧ H%96=91 ∧ h.Prime ∧ h∣H ∧ h%4=3 ∧ h∣n ∧ h≠19 ∧ h≠r ∧ h≠z ∧
      ¬h∣2^padicValNat 2 n+1 := by
  have zp := Nat.prime_of_mem_primeFactors zm
  obtain ⟨res,H,fac,modH⟩ := seed_modulus zp z2 h16 seed h3 h19
  have lin : z+1∣1+z^n.factorization z := by simpa [Nat.add_comm] using (odd.nat_add_dvd_pow_add_pow (x:=z) (y:=1))
  obtain ⟨h,hp,hd,hm⟩ := residual_prime (by omega : H%4=3)
  have dz : h∣z+1 := fac ▸ hd.mul_left 38
  have h2 : h≠2 := by omega
  have in_n := component_transfer hn zm hp h2 (dz.trans lin)
  have nineteen : h≠19 := by
    rintro rfl
    obtain ⟨v,hv⟩ := hd
    exact single ((show 19^2 ∣ z+1 from ⟨2*v, by rw [fac,hv]; ring⟩).trans lin)
  have cop (p : ℕ) (prime : p.Prime) (big : 2<p) (div : p∣2^padicValNat 2 n+1) : p%4=1 := by
    have d : 64∣p-1 := doubled_seed (t:=4) prime big ((by decide : 4∣16).trans h16) h16 div
    omega
  have r4 := cop r rp r2 rd
  have no : ¬h∣2^padicValNat 2 n+1 := fun d => (by omega : h%4≠1) (cop h hp (by have := hp.two_le; omega) d)
  exact ⟨H,h,fac,modH,hp,hd,hm,in_n,nineteen,by omega,by omega,no⟩

end OMA.NineteenOdd

namespace OMA.NineteenOdd

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2 (factorization_eq_one_of_notMem)

theorem incompatible_period {p a u : ℕ} (pp : p.Prime) (p2 : 2<p) (h16 : 16∣a)
    (odd : Odd u) (period : (2:ZMod p)^(16*u)=1) (seed : p∣2^a+1) : False := by
  let : Fact p.Prime := ⟨pp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr seed
  push_cast at hz
  have anti := eq_neg_of_add_eq_zero_left hz
  obtain ⟨k,hk⟩ := h16
  have unit : ((2:ZMod p)^a)^u = 1 := calc
    _ = ((2:ZMod p)^(16*u))^k := by rw [←pow_mul,←pow_mul,hk]; congr 1; ring
    _ = 1 := by rw [period,one_pow]
  have neg : (-1:ZMod p)=1 := by simpa only [anti,odd.neg_one_pow] using unit
  have zero : (2:ZMod p)=0 := by linear_combination -neg
  exact (not_le_of_gt p2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast zero)))

private theorem small_candidates {z : ℕ} (zp : z.Prime) (res : z%3648=3457) (small : z<138433)
    (seven : ¬7∣z+1) (nineteen : ¬19^2∣z+1) (four79 : ¬479∣z+1) :
    z=10753 ∨ z=14401 ∨ z=39937 ∨ z=120193 := by
  let divisors : List ℕ := [1,5,1,1,1,13,5,79,7,11,1,5,149,17,31,7,5,233,13,53,11,5,7,199,1,103,5,43,1,7,17,5,1,59,23,71,5]
  have sieve : ∀ k : Fin 37, let p := 3457 + 3648*k.val; let d := divisors.getD k.val 1
      ¬7∣p+1 → ¬19^2∣p+1 → ¬479∣p+1 → (1<d ∧ d<3457 ∧ d∣p) ∨
      p=10753 ∨ p=14401 ∨ p=39937 ∨ p=120193 := by decide
  have eq : 3457+3648*(z/3648)=z := by omega
  have out := sieve ⟨z/3648,by omega⟩
  dsimp only at out
  rw [eq] at out
  rcases out seven nineteen four79 with ⟨big,lt,dv⟩ | result
  · rcases (Nat.dvd_prime zp).mp dv with h | h <;> omega
  · exact result

theorem seed_floor {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (lower : ∀ q∈S,2100≤q)
    (class3 : ∀ q∈n.primeFactors, q≠2 → q≠3 → q≠5 → q∉S → q%3=1)
    (zm : z∈n.primeFactors) (h16 : 16∣padicValNat 2 n) (seed : z∣2^padicValNat 2 n+1)
    (h3 : z%3=1) (h19 : z%19=18) (odd : Odd (n.factorization z))
    (single : ¬19^2∣1+z^n.factorization z) (no7 : ¬7∣1+z^n.factorization z) :
    138433 ≤ z := by
  have zp := Nat.prime_of_mem_primeFactors zm
  have z2 : 2<z := by omega
  have res := (seed_modulus zp z2 h16 seed h3 h19).1
  have lin : z+1∣1+z^n.factorization z := by simpa [Nat.add_comm] using (odd.nat_add_dvd_pow_add_pow (x:=z) (y:=1))
  have outside (q : ℕ) (lt : q<2100) : q∉S := fun h => (not_le_of_gt lt) (lower q h)
  have absent (q : ℕ) (qp : q.Prime) (big : 5<q) (lt : q<2100) (other : q%3=2) : ¬q∣n := by
    intro d
    have mem := Nat.mem_primeFactors.mpr ⟨qp,d,hn.2.ne'⟩
    have val := class3 q mem (by omega) (by omega) (by omega) (outside q lt)
    omega
  have carry (q : ℕ) (qp : q.Prime) (q2 : q≠2) (d : q∣z+1) : q∣n := component_transfer hn zm qp q2 (d.trans lin)
  have child (q p : ℕ) (qp : q.Prime) (q2 : q≠2) (lt : q<2100) (qd : q∣n)
      (pp : p.Prime) (p2 : p≠2) (d : p∣q+1) : p∣n := by
    have exp := factorization_eq_one_of_notMem hn.2 hS qp q2 qd (outside q lt)
    apply component_transfer hn (Nat.mem_primeFactors.mpr ⟨qp,qd,hn.2.ne'⟩) pp p2
    simpa only [exp,pow_one,Nat.add_comm] using d
  by_contra! small
  have cs := small_candidates zp res small (fun h => no7 (h.trans lin)) (fun h => single (h.trans lin))
    (fun h => absent 479 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (carry 479 (by norm_num) (by norm_num) h))
  rcases cs with h | h | h | h
  · have present := carry 283 (by norm_num) (by norm_num) (by rw [h]; decide)
    exact absent 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (child 283 71 (by norm_num) (by norm_num) (by norm_num) present (by norm_num) (by norm_num) (by norm_num))
  · subst z
    exact incompatible_period zp z2 h16 (by norm_num : Odd 225) (by reduce_mod_char) seed
  · have present := carry 1051 (by norm_num) (by norm_num) (by rw [h]; decide)
    exact absent 263 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (child 1051 263 (by norm_num) (by norm_num) (by norm_num) present (by norm_num) (by norm_num) (by norm_num))
  · subst z
    exact incompatible_period zp z2 h16 (by norm_num : Odd 939) (by reduce_mod_char) seed

end OMA.NineteenOdd

namespace OMA.NineteenOdd

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2 (prod_eq_two_mul_up)

theorem squared_or_two {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ)
    {p : ℕ} (pp : p.Prime) (square : p^2 ∣ ∏ q ∈ S, f q) :
    (∃ q ∈ S, p^2 ∣ f q) ∨ ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧ p ∣ f q ∧ p ∣ f r := by
  classical
  have one := (dvd_pow_self p (by decide : 2 ≠ 0)).trans square
  obtain ⟨q, qm, hq⟩ := (pp.prime.dvd_finsetProd_iff _).mp one
  by_cases another : ∃ r ∈ S.erase q, p ∣ f r
  · obtain ⟨r, rm, hr⟩ := another
    exact Or.inr ⟨q,qm,r,Finset.mem_of_mem_erase rm,(Finset.ne_of_mem_erase rm).symm,hq,hr⟩
  · have cop := pp.coprime_iff_not_dvd.mpr (fun d => another ((pp.prime.dvd_finsetProd_iff _).mp d))
    have cop2 : (p^2).Coprime (∏ r ∈ S.erase q, f r) := cop.pow_left 2
    rw [← Finset.mul_prod_erase S f qm] at square
    exact Or.inl ⟨q, qm, cop2.dvd_of_dvd_mul_right square⟩

theorem nonseed_sources {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (zp : z.Prime)
    (zz : z^2 ∣ n) (no : ¬ z ∣ 2^padicValNat 2 n + 1) :
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z^2 ∣ 1+q^n.factorization q) ∨
    ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, q ≠ r ∧ q ≠ 2 ∧ r ≠ 2 ∧ q ≠ z ∧ r ≠ z ∧
      z ∣ 1+q^n.factorization q ∧ z ∣ 1+r^n.factorization r := by
  have zn := (dvd_pow_self z (by decide : 2 ≠ 0)).trans zz
  have others (q : ℕ) (d : z ∣ 1+q^n.factorization q) : q ≠ 2 ∧ q ≠ z := by
    constructor
    · rintro rfl
      rw [Nat.factorization_def n Nat.prime_two, add_comm] at d
      exact no d
    · rintro rfl
      have pos := zp.factorization_pos_of_dvd hn.2.ne' zn
      exact zp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self _ pos.ne')).mpr d)
  have square : z^2 ∣ ∏ q ∈ n.primeFactors, (1+q^n.factorization q) := by
    rw [prod_eq_two_mul_up hn]
    exact dvd_mul_of_dvd_right zz _
  rcases squared_or_two _ _ zp square with ⟨q, qm, qd⟩ | ⟨q,qm,r,rm,ne,qd,rd⟩
  · obtain ⟨qn,qz⟩ := others q ((dvd_pow_self z (by decide : 2 ≠ 0)).trans qd)
    exact Or.inl ⟨q,qm,qn,qz,qd⟩
  · exact Or.inr ⟨q,qm,r,rm,ne,(others q qd).1,(others r rd).1,(others q qd).2,(others r rd).2,qd,rd⟩

end OMA.NineteenOdd

namespace OMA.NineteenOdd

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2 (factorization_eq_one_of_notMem)

theorem simple_size {n z q k : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (zo : Odd z)
    (qm : q∈n.primeFactors) (qn : q≠2) (simple : q∉S) (d : z^k∣1+q^n.factorization q) :
    2*z^k ≤ q+1 := by
  have qp := Nat.prime_of_mem_primeFactors qm
  have qodd := qp.eq_two_or_odd'.resolve_left qn
  have exp := factorization_eq_one_of_notMem hn.2 hS qp qn (Nat.dvd_of_mem_primeFactors qm) simple
  rw [exp,pow_one,add_comm] at d
  obtain ⟨j,hj⟩ := d
  have qe := Nat.odd_iff.mp qodd
  have two : 2∣z^k*j := hj ▸ (show 2∣q+1 by omega)
  have no : ¬2∣z^k := by intro e; exact (Nat.not_even_iff_odd.mpr zo.pow) (even_iff_two_dvd.mpr e)
  have jd := (Nat.prime_two.dvd_mul.mp two).resolve_left no
  have nonzero : j≠0 := by intro eq; rw [eq,mul_zero] at hj; omega
  have ge : 2≤j := Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) jd
  rw [hj,mul_comm 2]
  exact Nat.mul_le_mul_left _ ge

end OMA.NineteenOdd

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1

open OMA.NineteenOdd
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1 (odd_power_for_three_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.RepeatedSourceCore (adm_ge_2100)

/-- The binary seed supplies a large linear nineteen supplier with an additional nonseed prime recipient. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2^padicValNat 2 n + 1) →
    z % 19 = 18 →
    Odd (padicValNat 2 (z + 1)) → z ∣ 2^padicValNat 2 n+1 → 138433 ≤ z → z%3648=3457 →
    (∃ r ∈ S, r ≠ z ∧ r%3=2 ∧ Even (n.factorization r) ∧ r ∣ 2^padicValNat 2 n+1 ∧
      ∃ H h : ℕ, z+1=38*H ∧ H%96=91 ∧ h.Prime ∧ h∣H ∧ h%4=3 ∧ h∣n ∧ h≠19 ∧ h≠r ∧ h≠z ∧
      ¬h∣2^padicValNat 2 n+1 ∧ ∀ q e : ℕ, h∣1+q^e → Odd e) → padicValNat 2 n ≤ A

/-- The full square comes from other odd components, with quantitative size constraints for simple suppliers. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2^padicValNat 2 n + 1) →
    z % 19 = 18 →
    Odd (padicValNat 2 (z + 1)) → (¬z ∣ 2^padicValNat 2 n+1) →
    ((∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z^2 ∣ 1+q^n.factorization q) ∨
      ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, q ≠ r ∧ q ≠ 2 ∧ r ≠ 2 ∧ q ≠ z ∧ r ≠ z ∧
      z ∣ 1+q^n.factorization q ∧ z ∣ 1+r^n.factorization r) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → ∀ k : ℕ, z^k ∣ 1+q^n.factorization q → 2*z^k ≤ q+1) →
    (z%4=3 → ∀ q e : ℕ, z∣1+q^e → Odd e) → padicValNat 2 n ≤ A

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨A,left⟩ ⟨B,right⟩
  refine ⟨max A B,?_⟩
  intro n hn ns S hS rank cap ha h16 d3 d5 d7 d19 n13 residue d31 d223 n433 n607 no7 z zm dz single z3 odd e19 another z19 bin
  obtain ⟨zp,zn,square⟩ := (hS z).mp zm
  have z2 : 2<z := lt_of_lt_of_le (by decide : 2<128) (rank z zm).1
  by_cases selected : z∣2^padicValNat 2 n+1
  · have zmem := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans square,hn.2.ne'⟩
    have lower := adm_ge_2100 (fun p hp => ⟨((hS p).mp hp).1,rank p hp⟩) cap
    have floor := seed_floor hn hS lower residue zmem h16 selected z3 z19 odd single (no7 z zm)
    have residueZ := (seed_modulus zp z2 h16 selected z3 z19).1
    apply le_trans (left n hn ns S hS rank cap ha h16 d3 d5 d7 d19 n13 residue d31 d223 n433 n607 no7 z zm dz single z3 odd e19 another z19 bin selected floor residueZ ?_) (le_max_left A B)
    obtain ⟨r,rm,rz,r3,re,rd⟩ := another
    have rp := ((hS r).mp rm).1
    have r2 : 2<r := lt_of_lt_of_le (by decide : 2<128) (rank r rm).1
    obtain ⟨H,h,fac,modH,hp,div,mod4,in_n,h19,hr,hz,nonseed⟩ :=
      other_recipient hn zmem z2 h16 selected z3 z19 odd single rp r2 rd
    exact ⟨r,rm,rz,r3,re,rd,H,h,fac,modH,hp,div,mod4,in_n,h19,hr,hz,nonseed,fun _ _ d => odd_power_for_three_mod_four hp mod4 d⟩
  · have sources := nonseed_sources hn zp square selected
    apply le_trans (right n hn ns S hS rank cap ha h16 d3 d5 d7 d19 n13 residue d31 d223 n433 n607 no7 z zm dz single z3 odd e19 another z19 bin selected sources ?_ ?_) (le_max_right A B)
    · intro q qm qn simple k d
      exact simple_size hn hS (zp.eq_two_or_odd'.resolve_left zn) qm qn simple d
    · exact fun mod4 _ _ d => odd_power_for_three_mod_four zp mod4 d

theorem restrictions (hyp : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1) : H1 ∧ H2 := by
  obtain ⟨A,all⟩ := hyp
  constructor <;> refine ⟨A,?_⟩ <;> intro n hn ns S hS rank cap ha h16 d3 d5 d7 d19 n13 residue d31 d223 n433 n607 no7 z zm dz single z3 odd e19 another z19 bin _ _ _ _ <;> exact all n hn ns S hS rank cap ha h16 d3 d5 d7 d19 n13 residue d31 d223 n433 n607 no7 z zm dz single z3 odd e19 another z19 bin

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1
