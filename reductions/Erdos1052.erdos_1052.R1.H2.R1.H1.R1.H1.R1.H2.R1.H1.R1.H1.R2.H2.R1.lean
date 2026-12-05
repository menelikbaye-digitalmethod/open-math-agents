import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2

/-!
# Prime divisors of the binary exponent when the odd component is three to the eleventh power

Let p be a prime congruent to two modulo three that divides the odd binary exponent a.
The factor 2^p+1 has its own set T of simple odd primes. The quotient of the product
of r+1 by the product of r over that set is at most 6561/4096. Splitting off T
also gives an integer balance with terminal factors two and three.

For p greater than 400, four possible balances have terminal factor 9^k for
1 ≤ k ≤ 4. The fifth has terminal factor 2187. Each remaining question involves
only the prime p and an ordinary finite set of primes. Both bounds remain open.
-/

-- Credit: @IBaklanov
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1

set_option maxHeartbeats 800000 in
/-- The width of this interval leaves five possible pairs of terminal exponents. -/
theorem prime_seed_spectrum {p u v : ℕ} (big : 7 ≤ p) (loV : 2 ≤ v) (hiV : v ≤ 8)
    (lower : 2^p+1 ≤ 2^u*3^v)
    (upper : 4096*(2^u*3^v) ≤ 6561*(2^p+1)) :
    (v=2 ∧ p-u=3) ∨ (v=4 ∧ p-u=6) ∨ (v=6 ∧ p-u=9) ∨
      (v=7 ∧ p-u=11) ∨ (v=8 ∧ p-u=12) := by
  have bp : 128 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0<2) big
  have clean : 8*(2^u*3^v) ≤ 13*2^p := by omega
  have nine : 9 ≤ 3^v := Nat.pow_le_pow_right (by decide : 0<3) loV
  have up : u ≤ p := by
    by_contra! h
    have mul := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) h.le) nine
    omega
  have split : 2^p = 2^u * 2^(p-u) := by rw [← pow_add, Nat.add_sub_of_le up]
  have low : 2^(p-u) < 3^v := by
    have strict : 2^u*2^(p-u) < 2^u*3^v := by rw [← split]; omega
    exact Nat.lt_of_mul_lt_mul_left strict
  have high : 8*3^v ≤ 13*2^(p-u) := by
    have scaled : 2^u*(8*3^v) ≤ 2^u*(13*2^(p-u)) := calc
      _ = 8*(2^u*3^v) := by ac_rfl
      _ ≤ 13*2^p := clean
      _ = _ := by rw [split]; ac_rfl
    exact Nat.le_of_mul_le_mul_left scaled (by positivity)
  have vbound : 3^v ≤ 6561 := Nat.pow_le_pow_right (by decide : 0<3) hiV
  have jbound : p-u < 13 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (show 2^(p-u) < 2^13 by omega)
  generalize p-u = j at low high jbound ⊢
  interval_cases v <;> interval_cases j <;> norm_num at *

/-- Any factor of a source has its own set of simple primes and its own divisor of the terminal product. -/
theorem isolate (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime ∧ 3 < p) {y z c : ℕ}
    (balance : y*z*(∏ p ∈ P, (p+1)) = c*(∏ p ∈ P, p)) :
    ∃ T ⊆ P, ∃ m, m ∣ c ∧ y*(∏ p ∈ T, (p+1)) = m*(∏ p ∈ T, p) := by
  classical
  induction P using Finset.strongInductionOn generalizing y z with
  | _ P ih =>
    by_cases ne : P.Nonempty
    · let q := P.max' ne
      let E := P.erase q
      have qm : q ∈ P := P.max'_mem ne
      have qr := (pr q qm).1
      have prior (p : ℕ) (hp : p ∈ E) := pr p (Finset.mem_of_mem_erase hp)
      have no : ¬ q ∣ ∏ p ∈ P, (p+1) := by
        intro h
        obtain ⟨p, pm, hd⟩ := (qr.prime.dvd_finsetProd_iff _).mp h
        have lt := Nat.le_of_dvd (Nat.succ_pos p) hd
        have maxp : p ≤ q := P.le_max' p pm
        have po := Nat.odd_iff.mp ((pr p pm).1.odd_of_ne_two (by have := (pr p pm).2; omega))
        have qo := Nat.odd_iff.mp (qr.odd_of_ne_two (by have := (pr q qm).2; omega))
        have eq : q=p := by omega
        rw [← eq] at hd
        exact qr.not_dvd_one (by simpa using Nat.dvd_sub hd (dvd_refl q))
      have right : q ∣ c*(∏ p ∈ P, p) :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) qm) c
      have hit := (qr.dvd_mul.mp (balance.symm ▸ right)).resolve_right no
      have eq : y*z*((∏ p ∈ E, (p+1))*(q+1)) = c*((∏ p ∈ E, p)*q) := by
        simpa only [E, Finset.prod_erase_mul _ _ qm] using balance
      rcases qr.dvd_mul.mp hit with yd | zd
      · obtain ⟨x,rfl⟩ := yd
        have b : (x*(q+1))*z*(∏ p ∈ E, (p+1)) = c*(∏ p ∈ E, p) := by
          apply Nat.eq_of_mul_eq_mul_right qr.pos
          calc
            _ = q*x*z*((∏ p ∈ E, (p+1))*(q+1)) := by ac_rfl
            _ = _ := eq
            _ = _ := by ac_rfl
        obtain ⟨T,sub,m,mc,small⟩ := ih E (Finset.erase_ssubset qm) prior b
        have fresh : q ∉ T := fun h => (Finset.ne_of_mem_erase (sub h)) rfl
        refine ⟨insert q T, Finset.insert_subset qm (sub.trans (Finset.erase_subset q P)), m, mc, ?_⟩
        rw [Finset.prod_insert fresh, Finset.prod_insert fresh]
        calc
          _ = q*(x*(q+1)*(∏ p ∈ T, (p+1))) := by ac_rfl
          _ = _ := by rw [small]; ac_rfl
      · obtain ⟨x,rfl⟩ := zd
        have b : y*(x*(q+1))*(∏ p ∈ E, (p+1)) = c*(∏ p ∈ E, p) := by
          apply Nat.eq_of_mul_eq_mul_right qr.pos
          calc
            _ = y*(q*x)*((∏ p ∈ E, (p+1))*(q+1)) := by ac_rfl
            _ = _ := eq
            _ = _ := by ac_rfl
        obtain ⟨T,sub,m,mc,small⟩ := ih E (Finset.erase_ssubset qm) prior b
        exact ⟨T,sub.trans (Finset.erase_subset q P),m,mc,small⟩
    · have emp := Finset.not_nonempty_iff_eq_empty.mp ne
      have eq : y*z=c := by simpa [emp] using balance
      exact ⟨∅,Finset.empty_subset _,y,eq ▸ dvd_mul_right y z,by simp⟩

/-- The gain from a subset of simple primes lies between one and the gain from all of them. -/
theorem subset_gain {Q T : Finset ℕ} (sub : T ⊆ Q) (pos : ∀ p ∈ Q, 0 < p) {y m b c : ℕ}
    (part : y*(∏ p ∈ T, (p+1)) = m*(∏ p ∈ T, p))
    (whole : b*(∏ p ∈ Q, (p+1)) = c*(∏ p ∈ Q, p)) : y ≤ m ∧ m*b ≤ c*y := by
  classical
  let D := fun S : Finset ℕ => ∏ p ∈ S, p
  let N := fun S : Finset ℕ => ∏ p ∈ S, (p+1)
  have gain (S : Finset ℕ) : D S ≤ N S := Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  have dn : D (Q \ T) * D T = D Q := Finset.prod_sdiff sub
  have nn : N (Q \ T) * N T = N Q := Finset.prod_sdiff sub
  change y*N T = m*D T at part
  change b*N Q = c*D Q at whole
  refine ⟨Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left y (gain T)).trans part.le)
    (Finset.prod_pos (fun p hp => pos p (sub hp))), ?_⟩
  have scaled : (m*b)*D Q ≤ (c*y)*D Q := calc
    _ = b*(m*D T)*D (Q \ T) := by rw [← dn]; ac_rfl
    _ = b*(y*N T)*D (Q \ T) := by rw [← part]
    _ ≤ b*(y*N T)*N (Q \ T) := Nat.mul_le_mul_left _ (gain _)
    _ = y*(b*N Q) := by rw [← nn]; ac_rfl
    _ = _ := by rw [whole]; ac_rfl
  exact Nat.le_of_mul_le_mul_right scaled (Finset.prod_pos pos)

theorem smooth_divisor {a m : ℕ} (dvd : m ∣ 2^a*3^8) :
    ∃ u v : ℕ, u ≤ a ∧ v ≤ 8 ∧ m=2^u*3^v := by
  obtain ⟨b,d,bd,dd,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨u,hu,eu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp bd
  obtain ⟨v,hv,ev⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dd
  exact ⟨u,v,hu,hv,by simpa [eu,ev] using eq⟩

theorem ternary_min {p u v : ℕ} {T : Finset ℕ} (odd : Odd p) (pm : p%3=2)
    (pr : ∀ q ∈ T, q.Prime ∧ 3<q)
    (eq : (2^p+1)*(∏ q ∈ T, (q+1)) = 2^u*3^v*(∏ q ∈ T, q)) : 2 ≤ v := by
  obtain ⟨d,s,dm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z:=2) odd
  change 1+2^p=3*d at s
  change d%3=p%3 at dm
  obtain ⟨r,rp,rd,rm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 d (dm.trans pm)
  have dSeed : d ∣ 2^p+1 := by rw [Nat.add_comm, s]; exact dvd_mul_left d 3
  have rSeed := rd.trans dSeed
  have r2 : r ≠ 2 := by
    rintro rfl
    have bin : 2 ∣ 2^p := dvd_pow_self _ (by intro h; subst p; contradiction)
    omega
  have r3 : r ≠ 3 := by omega
  have no2 : ¬r ∣ 2^u := fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h))
  have no3 : ¬r ∣ 3^v := fun h => r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp (rp.dvd_of_dvd_pow h))
  have inRight : r ∣ 2^u*3^v*(∏ q ∈ T, q) := eq ▸ dvd_mul_of_dvd_left rSeed _
  have inProd := (rp.dvd_mul.mp inRight).resolve_left (fun h => (rp.dvd_mul.mp h).elim no2 no3)
  obtain ⟨q,hq,dq⟩ := (rp.prime.dvd_finsetProd_iff _).mp inProd
  have rt : r ∈ T := ((Nat.prime_dvd_prime_iff_eq rp (pr q hq).1).mp dq) ▸ hq
  have first : 3 ∣ 2^p+1 := by rw [Nat.add_comm, s]; exact dvd_mul_right 3 d
  have second : 3 ∣ ∏ q ∈ T, (q+1) := (show 3 ∣ r+1 by omega).trans
    (Finset.dvd_prod_of_mem (fun i : ℕ => i+1) rt)
  have paid : 3^2 ∣ 2^u*3^v*(∏ q ∈ T, q) := eq ▸ mul_dvd_mul first second
  have free : Nat.Coprime (3^2) (2^u*(∏ q ∈ T, q)) := by
    apply Nat.Coprime.pow_left
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hd
    rcases Nat.prime_three.dvd_mul.mp hd with h | h
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    · obtain ⟨q,hq,dq⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
      have qq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q hq).1).mp dq
      have := (pr q hq).2
      omega
  rw [Nat.mul_right_comm] at paid
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1<3)).mp (free.dvd_of_dvd_mul_left paid)

-- The two lemmas that remove the six forced primes are from merged PR #35627.

open scoped BigOperators

/-- Prime divisors of the kernel and their successors force six fixed primes. -/
theorem forced_fixed {P : Finset ℕ}
    (step : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (seed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      c ∣ 1+3^11 → c ∈ P) :
    ({7,17,67,83,331,661} : Finset ℕ) ⊆ P := by
  have h67 := seed 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := seed 661 (by norm_num) (by decide) (by decide) (by decide)
  have h331 := step 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := step 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have h7 := step 7 (by norm_num) (by decide) (by decide) 83 h83 (by decide)
  have h17 := step 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  simp [Finset.insert_subset_iff, h7, h17, h67, h83, h331, h661]

/-- Strip the arithmetic contribution of the six forced primes from the balance. -/
theorem strip_eleven {a : ℕ} {P : Finset ℕ}
    (hF : ({7,17,67,83,331,661} : Finset ℕ) ⊆ P)
    (hbal : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^11*(∏ p ∈ P,p)) :
    (2^a+1)*8192*(∏ p ∈ P \ {7,17,67,83,331,661}, (p+1)) =
      2^(a+1)*6561*(∏ p ∈ P \ {7,17,67,83,331,661},p) := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at hbal
  have hnum : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), (p+1)) = 180778493952 := by decide
  have hden : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), p) = 144786913369 := by decide
  rw [hnum,hden] at hbal
  nlinarith only [hbal]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

/-- Cancel the six primes forced by the power of three. -/
theorem normalized {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (e : n.factorization 3=11)
    (large : 12 ≤ padicValNat 2 n) :
    ∃ Q : Finset ℕ, (∀ r ∈ Q, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) ∧
      (2^padicValNat 2 n+1)*(∏ r ∈ Q, (r+1)) = 2^(padicValNat 2 n-12)*3^8*(∏ r ∈ Q, r) := by
  let a := padicValNat 2 n
  have nz := good.2.ne'
  have ones : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr r2 r3
    have rp := Nat.prime_of_mem_primeFactors hr
    have pos := rp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun high => r3 ((only r).mp
      ⟨rp,r2,(rp.pow_dvd_iff_le_factorization nz).mpr high⟩)
    omega
  have three : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),nz⟩
  obtain ⟨prime,E⟩ := kernel_balance_one good three (by decide) ones
  rw [e, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have no3 : 3 ∉ P := by simp [P]
  obtain ⟨next,_,_,_,_,_,seed,_⟩ := facts prime (prime_dvd_prime_pow (e:=11) (by decide : Nat.Prime 3)) E
  have forced := forced_fixed next seed
  have stripped := strip_eleven forced E
  let Q := P \ {7,17,67,83,331,661}
  change (2^a+1)*8192*(∏ r ∈ Q, (r+1)) = 2^(a+1)*6561*(∏ r ∈ Q, r) at stripped
  refine ⟨Q, ?_, ?_⟩
  · intro r hr
    obtain ⟨hp,notF⟩ := Finset.mem_sdiff.mp hr
    have h := prime r hp
    have nr : r ≠ 3 := fun eq => no3 (eq ▸ hp)
    exact ⟨h.1,by have := h.1.two_le; have := h.2; omega,notF⟩
  · change (2^a+1)*(∏ r ∈ Q, (r+1)) = 2^(a-12)*3^8*(∏ r ∈ Q, r)
    have pw : 2^(a+1) = 8192*2^(a-12) := by
      rw [show a+1 = 13+(a-12) by dsimp [a]; omega, pow_add]
      rfl
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 8192 by decide)
    calc
      _ = (2^a+1)*8192*(∏ r ∈ Q, (r+1)) := by ac_rfl
      _ = _ := stripped
      _ = _ := by rw [pw]; norm_num1; ring

/-- Every large prime divisor of an admissible binary exponent satisfies one of five integer balances. -/
theorem local_profile {p a : ℕ} {Q : Finset ℕ} (a12 : 12 ≤ a) (ao : Odd a)
    (dp : p ∣ a) (p7 : 7 ≤ p) (pm : p%3=2)
    (pr : ∀ r ∈ Q, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (whole : (2^a+1)*(∏ r ∈ Q, (r+1)) = 2^(a-12)*3^8*(∏ r ∈ Q, r)) :
    ∃ (T : Finset ℕ) (u v : ℕ), (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) ∧
      (2^p+1)*(∏ r ∈ T, (r+1)) = 2^u*3^v*(∏ r ∈ T, r) ∧
      ((v=2 ∧ u+3=p) ∨ (v=4 ∧ u+6=p) ∨ (v=6 ∧ u+9=p) ∨
       (v=7 ∧ u+11=p) ∨ (v=8 ∧ u+12=p)) := by
  have po := ao.of_dvd_nat dp
  have dseed : 2^p+1 ∣ 2^a+1 := by
    obtain ⟨k,hk⟩ := dp
    have ko : Odd k := ao.of_dvd_nat (hk ▸ dvd_mul_left k p)
    rw [hk, pow_mul]
    simpa using ko.nat_add_dvd_pow_add_pow (2^p) 1
  obtain ⟨k,hk⟩ := dseed
  have split := whole
  rw [hk] at split
  obtain ⟨T,sub,m,md,part⟩ := isolate Q (fun r hr => ⟨(pr r hr).1,(pr r hr).2.1⟩) split
  obtain ⟨u,v,_,hv,rfl⟩ := smooth_divisor md
  have hT (r : ℕ) (hr : r ∈ T) := pr r (sub hr)
  have lowV := ternary_min po pm (fun r hr => ⟨(hT r hr).1,(hT r hr).2.1⟩) part
  obtain ⟨low,hi⟩ := subset_gain sub (fun r hr => (pr r hr).1.pos) part whole
  have bound : 4096*(2^u*3^v) ≤ 6561*(2^p+1) := by
    have pw : 4096*2^(a-12) = 2^a := by
      change 2^12*2^(a-12) = 2^a
      rw [← pow_add, Nat.add_sub_of_le a12]
    have scaled : (4096*(2^u*3^v))*2^(a-12) ≤ (6561*(2^p+1))*2^(a-12) := calc
      _ = (2^u*3^v)*(4096*2^(a-12)) := by ac_rfl
      _ = (2^u*3^v)*2^a := by rw [pw]
      _ ≤ (2^u*3^v)*(2^a+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := hi
      _ = _ := by norm_num1; ac_rfl
    exact Nat.le_of_mul_le_mul_right scaled (by positivity)
  have cases := prime_seed_spectrum p7 lowV hv low bound
  exact ⟨T,u,v,hT,part,by omega⟩

/-- Bound prime inputs whose squarefree support has two, four, six, or eight terminal threes. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 →
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r) → p ≤ B

/-- Bound the remaining prime inputs, whose squarefree support has seven terminal threes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-11)*2187*(∏ r ∈ T, r) → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.H2 := by
  rintro ⟨A,even⟩ ⟨B,seven⟩
  refine ⟨max 400 (max A B), ?_⟩
  intro n good only e odd large _ _ _ p member pm
  by_cases small : p ≤ 400
  · exact small.trans (le_max_left ..)
  have prime := Nat.prime_of_mem_primeFactorsList member
  have divides := Nat.dvd_of_mem_primeFactorsList member
  have twelve : 12 ≤ padicValNat 2 n := by omega
  obtain ⟨Q,pr,whole⟩ := normalized good only e twelve
  obtain ⟨T,u,v,allowed,part,cases⟩ := local_profile twelve (Nat.odd_iff.mpr odd)
    divides (by omega) pm pr whole
  have ev (k : ℕ) (kl : 1 ≤ k) (kh : k ≤ 4) (vk : v=2*k) (uk : u+3*k=p) : p ≤ A := by
    apply even p prime (by omega) pm k kl kh T allowed
    have shift : p-3*k=u := by omega
    have power : 9^k = 3^(2*k) := (pow_mul 3 2 k).symm
    simpa only [shift,power,← vk] using part
  have mA := (le_max_left A B).trans (le_max_right 400 (max A B))
  have mB := (le_max_right A B).trans (le_max_right 400 (max A B))
  rcases cases with h | h | h | h | h
  · exact (ev 1 (by decide) (by decide) (by omega) (by omega)).trans mA
  · exact (ev 2 (by decide) (by decide) (by omega) (by omega)).trans mA
  · exact (ev 3 (by decide) (by decide) (by omega) (by omega)).trans mA
  · apply le_trans (b := B) _ mB
    apply seven p prime (by omega) pm T allowed
    have shift : p-11=u := by omega
    simpa only [shift,← show 3^7=2187 by decide,← h.1] using part
  · exact (ev 4 (by decide) (by decide) (by omega) (by omega)).trans mA

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1
