import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1: exponent descent in the kernel {65537, q}.
-- Credit: @sarrazola
-- The descent and repeated-seed lemmas are those of the reduction in pull request 51096,
-- restated here because that module is not imported by this branch.

namespace OffSeedKernelDescent

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 prod_eq_two_mul)

theorem quotient_val {p x q c : ℕ} (hp : p.Prime) (odd : Odd p) (oq : Odd q)
    (hit : p ∣ x+1) (part : x^q+1 = (x+1)*c) : padicValNat p c = padicValNat p q := by
  let inst : Fact p.Prime := ⟨hp⟩
  have cp : c ≠ 0 := fun z => by rw [z,mul_zero] at part; omega
  have avoids : ¬ p ∣ x := fun d => hp.not_dvd_one ((Nat.dvd_add_right d).mp hit)
  have lte := padicValNat.pow_add_pow (x:=x) (y:=1) odd hit avoids oq
  rw [one_pow,part,padicValNat.mul (by omega) cp] at lte
  omega

theorem successor {x q : ℕ} (even : Even x) (xm : x%3=1) (hq : q.Prime)
    (oq : Odd q) (qm : q%3=2) (hit : q ∣ x+1) :
    ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ p ∣ x^q+1 ∧ ¬ p ∣ x+1 ∧ q ∣ p-1 ∧ q < p := by
  let inst : Fact q.Prime := ⟨hq⟩
  obtain ⟨c,prod⟩ := (show x+1 ∣ x^q+1 by simpa only [one_pow] using oq.nat_add_dvd_pow_add_pow x 1)
  have cp : c ≠ 0 := fun z => by rw [z,mul_zero] at prod; omega
  have one : padicValNat q c = 1 := (quotient_val hq oq oq hit prod).trans (padicValNat_self ..)
  have qd : q ∣ c := dvd_of_one_le_padicValNat one.ge
  obtain ⟨k,ck⟩ := qd
  have xp : x^q % 3 = 1 := by simpa only [Nat.ModEq,one_pow,Nat.one_mod] using (show x ≡ 1 [MOD 3] from xm).pow q
  have cc : c%3=1 := by
    have eq := congrArg (fun t : ℕ => t%3) prod
    change (x^q+1)%3=((x+1)*c)%3 at eq
    rw [Nat.add_mod (x^q) 1 3,xp,Nat.mul_mod (x+1) c 3,Nat.add_mod x 1 3,xm] at eq
    change 2 = (2*(c%3))%3 at eq
    omega
  have km : k%3=2 := by
    rw [ck,Nat.mul_mod,qm] at cc
    omega
  obtain ⟨p,hp,pk,pm⟩ := exists_prime_mod3 _ km
  have pc : p ∣ c := ck ▸ pk.trans (dvd_mul_left k q)
  have seed : p ∣ x^q+1 := prod ▸ pc.trans (dvd_mul_left c (x+1))
  have two : p ≠ 2 := fun z => ((even.pow_of_ne_zero oq.pos.ne').add_one).not_two_dvd_nat (z ▸ seed)
  have other : p ≠ q := by
    rintro rfl
    have squared : p^2 ∣ c := by rw [ck,pow_two]; exact Nat.mul_dvd_mul_left p pk
    have val := (padicValNat_dvd_iff_le cp).mp squared
    omega
  have exclude : ¬ p ∣ x+1 := by
    intro both
    let inst : Fact p.Prime := ⟨hp⟩
    have val := quotient_val hp (hp.odd_of_ne_two two) oq both prod
    have zero : padicValNat p q = 0 := padicValNat.eq_zero_of_not_dvd (fun d => other ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))
    have lo : 1 ≤ padicValNat p c := (padicValNat_dvd_iff_le cp).mp (show p^1 ∣ c by simpa using pc)
    omega
  let inst : Fact p.Prime := ⟨hp⟩
  have negpow : (-(x : ZMod p))^q = 1 := by
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr seed
    push_cast at z
    rw [oq.neg_pow]
    linear_combination -z
  have nontriv : -(x : ZMod p) ≠ 1 := by
    intro eq
    apply exclude
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    linear_combination -eq
  have order : orderOf (-(x : ZMod p)) = q := ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one negpow)).resolve_left
    (fun e => nontriv (orderOf_eq_one_iff.mp e))
  have nz : -(x : ZMod p) ≠ 0 := fun eq => by rw [eq,zero_pow oq.pos.ne'] at negpow; exact zero_ne_one negpow
  have divides : q ∣ p-1 := order ▸ ZMod.orderOf_dvd_card_sub_one nz
  exact ⟨p,hp,pm,seed,exclude,divides,by have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) divides; omega⟩


theorem repeated_of_seed {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (e5 : n.factorization 5 = 1) (h9 : ¬ 9 ∣ n)
    (hq : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5) (cm : q % 3 = 2)
    (seed : q ∣ 2 ^ padicValNat 2 n + 1) : q^2 ∣ n := by
  let f := fun p : ℕ => 1+p^n.factorization p
  have prod : (∏ p ∈ n.primeFactors, f p) = 2*n := prod_eq_two_mul h
  have two_mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,h.2.ne'⟩
  have qprod : q ∣ 2*n := by
    rw [← prod]
    apply dvd_trans _ (Finset.dvd_prod_of_mem f two_mem)
    simpa only [f, Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using seed
  have qn : q ∣ n := (hq.dvd_mul.mp qprod).resolve_left
    (fun d => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))
  by_contra no
  have hpos := hq.factorization_pos_of_dvd h.2.ne' qn
  have n2 : ¬ 2 ≤ n.factorization q := fun e => no ((hq.pow_dvd_iff_le_factorization h.2.ne').mpr e)
  have eq : n.factorization q = 1 := by omega
  have two : ({q,5} : Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset
    (Nat.mem_primeFactors.mpr ⟨hq,qn,h.2.ne'⟩)
    (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨by decide,h5,h.2.ne'⟩))
  have pair := Finset.prod_dvd_prod_of_subset _ _ f two
  rw [prod, Finset.prod_insert (by simpa using q5), Finset.prod_singleton] at pair
  have three : 3 ∣ 1+q := by omega
  have nine : 9 ∣ 2*n := by
    apply dvd_trans _ pair
    simpa only [f,eq,e5,pow_one] using Nat.mul_dvd_mul three (by decide : 3 ∣ 1+5)
  exact h9 ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left nine)


/-- The base x = 2^(16k) is even and is 1 modulo 3. -/
theorem base_good (k : ℕ) (kpos : 0 < k) : Even (2 ^ (16 * k)) ∧ 2 ^ (16 * k) % 3 = 1 := by
  refine ⟨(show Even (2:ℕ) by decide).pow_of_ne_zero (by omega), ?_⟩
  rw [pow_mul]
  simpa only [Nat.ModEq, one_pow, Nat.one_mod] using
    (show (2:ℕ) ^ 16 ≡ 1 [MOD 3] by decide).pow k

/-- For odd k, the Fermat prime 65537 = 2^16+1 divides 2^(16k)+1. -/
theorem fermat_hit (k : ℕ) (kodd : Odd k) : 65537 ∣ 2 ^ (16 * k) + 1 := by
  have d := kodd.nat_add_dvd_pow_add_pow (2 ^ 16) 1
  rw [one_pow, ← pow_mul] at d
  norm_num at d
  exact d

/-- The descent for the prime 65537 of the kernel. -/
theorem no_large (a q : ℕ) (qlt : q < 40422) (h32 : a % 32 = 16)
    (inS : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p % 3 = 2 → p ∣ 2 ^ a + 1 → p = 65537 ∨ p = q) :
    ¬ 65537 ∣ a / 16 := by
  have t16 : 16 * (a / 16) = a := Nat.mul_div_cancel' (by omega)
  have todd : a / 16 % 2 = 1 := by omega
  rintro ⟨k, hk⟩
  rw [hk] at t16 todd
  have kodd : Odd k := (Nat.odd_mul.mp (Nat.odd_iff.mpr todd)).2
  obtain ⟨ex, xm⟩ := base_good k kodd.pos
  have p65537 : Nat.Prime 65537 := by norm_num
  have o65537 : Odd 65537 := ⟨32768, by norm_num⟩
  have m65537 : 65537 % 3 = 2 := by norm_num
  obtain ⟨p, hp, pm, pd, -, -, plt⟩ := successor ex xm p65537 o65537 m65537 (fermat_hit k kodd)
  have e : 16 * k * 65537 = a := by
    calc 16 * k * 65537 = 16 * (65537 * k) := by ring
      _ = a := t16
  rw [← pow_mul, e] at pd
  have p2 : p ≠ 2 := by
    intro h
    rw [h] at plt
    norm_num at plt
  have p5 : p ≠ 5 := by
    intro h
    rw [h] at plt
    norm_num at plt
  rcases inS p hp p2 p5 pm pd with h | h
  · rw [h] at plt
    exact absurd plt (lt_irrefl _)
  · rw [h] at plt
    exact absurd (lt_trans plt qlt) (by norm_num)

/-- The descent for the second prime q of the kernel, when q is a seed prime. -/
theorem no_second (a q : ℕ) (qprime : q.Prime) (qlo : 2735 ≤ q) (qlt : q < 40422)
    (h32 : a % 32 = 16) (qm : q % 3 = 2) (qd : q ∣ 2 ^ a + 1)
    (inS : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p % 3 = 2 → p ∣ 2 ^ a + 1 → p = 65537 ∨ p = q) :
    ¬ q ∣ a / 16 := by
  have t16 : 16 * (a / 16) = a := Nat.mul_div_cancel' (by omega)
  have todd : a / 16 % 2 = 1 := by omega
  rintro ⟨k, hk⟩
  rw [hk] at t16 todd
  have kodd : Odd k := (Nat.odd_mul.mp (Nat.odd_iff.mpr todd)).2
  obtain ⟨ex, xm⟩ := base_good k kodd.pos
  have qodd : Odd q := qprime.odd_of_ne_two (by omega)
  have e : 16 * k * q = a := by
    calc 16 * k * q = 16 * (q * k) := by ring
      _ = a := t16
  have hit : q ∣ 2 ^ (16 * k) + 1 := by
    have := Fact.mk qprime
    have qd' : q ∣ (2 ^ (16 * k)) ^ q + 1 := by
      rw [← pow_mul, e]
      exact qd
    have h0 := (ZMod.natCast_eq_zero_iff _ q).mpr qd'
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at h0
    rw [ZMod.pow_card] at h0
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    exact h0
  obtain ⟨p, hp, pm, pd, -, qdiv, plt⟩ := successor ex xm qprime qodd qm hit
  rw [← pow_mul, e] at pd
  have p2 : p ≠ 2 := by omega
  have p5 : p ≠ 5 := by omega
  rcases inS p hp p2 p5 pm pd with h | h
  · subst h
    have q2 : q ∣ 2 ^ 16 := by
      norm_num at qdiv
      norm_num
      exact qdiv
    have := (Nat.prime_dvd_prime_iff_eq qprime Nat.prime_two).mp (qprime.dvd_of_dvd_pow q2)
    omega
  · omega

end OffSeedKernelDescent

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro q n hn S hS h3 h5 h48 h32 hq hSeq
  have pos : 0 < padicValNat 2 n := lt_of_lt_of_le (by decide) h48
  have two : 2 ∣ n := dvd_of_one_le_padicValNat pos
  have mem (p : ℕ) : p ∈ S ↔ p = 65537 ∨ p = q.val := by
    rw [hSeq]; simp only [Finset.mem_insert, Finset.mem_singleton]
  have small_out (p : ℕ) (hp : p.Prime) (p2 : p ≠ 2) (lo : p < 2735) (hd : p ∣ n) :
      n.factorization p = 1 := by
    have notS : p ∉ S := by
      rw [mem]; omega
    have nsq : ¬ p ^ 2 ∣ n := fun sq => notS ((hS p).mpr ⟨hp, p2, sq⟩)
    have lo1 := hp.factorization_pos_of_dvd hn.2.ne' hd
    have hi : ¬ 2 ≤ n.factorization p := fun le =>
      nsq ((hp.pow_dvd_iff_le_factorization hn.2.ne').mpr le)
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hi)) lo1
  have e5 : n.factorization 5 = 1 := small_out 5 (by norm_num) (by decide) (by decide) h5
  have e3 : n.factorization 3 = 1 := small_out 3 (by norm_num) (by decide) (by decide) h3
  have n9 : ¬ 9 ∣ n := fun h9 => by
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp (show 3 ^ 2 ∣ n by simpa using h9)
    omega
  have inS (p : ℕ) (hp : p.Prime) (p2 : p ≠ 2) (p5 : p ≠ 5) (pm : p % 3 = 2)
      (hd : p ∣ 2 ^ padicValNat 2 n + 1) : p = 65537 ∨ p = q.val :=
    (mem p).mp ((hS p).mpr ⟨hp, p2,
      OffSeedKernelDescent.repeated_of_seed hn two h5 e5 n9 hp p2 p5 pm hd⟩)
  have qprime : q.val.Prime := ((hS q.val).mp ((mem _).mpr (Or.inr rfl))).1
  exact ⟨OffSeedKernelDescent.no_large _ _ q.isLt h32 inS,
    fun qm qd => OffSeedKernelDescent.no_second _ _ qprime hq q.isLt h32 qm qd inS⟩
