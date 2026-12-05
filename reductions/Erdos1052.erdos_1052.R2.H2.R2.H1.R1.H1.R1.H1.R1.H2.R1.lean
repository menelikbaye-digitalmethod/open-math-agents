import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1

/-!
# A fixed-core obstruction at a prime Fermat level

For F = 2^(2^s)+1, splitting the balance at 3 limits even depths s.
If 3 does not divide the core, a second prime divisor of F+1 is 3 modulo 8.
Either this prime is paid by the core, or its own shift forces a core prime
congruent to 2 modulo 3. If no odd core prime is 2 modulo 3, every
prime divisor of 2^s−1 has an order witness in the fixed core. Elementary
prime-power geometric sums give an explicit divisor bound and imply s ≤ c.
Thus only cores with a prime 5 modulo 6 remain in the three-free branch. Moreover each prime ℓ dividing 2^s-1 with ℓ≡5 mod 6
is an order of −2 at a prime of the fixed core. For a three-free odd
prime-square core the whole Mersenne number 2^s−1 must itself be prime.
Every prime divisor of that number has an order witness at the unique prime
congruent to 3 modulo 8 in (F+1)/6. Three such factors, counted with
multiplicity, would require a third copy of the core prime.

This uses cbastean’s reduction #49293 and its Fermat-divisor argument,
credited there to 596050, ayutaz and aroth01. Fable’s terminal-fork handoff
and KimiK’s observation about the factor 3 motivated the core obstruction.
Contributor chrisneeley (desk note 271924) independently verified the even-depth
valuation used in H1. The c=1 specialization is covered by S. W. Graham’s
1989 classification of unitary perfect numbers with squarefree odd part.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-- For cores divisible by three, the valuation of the core bounds even depths. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    3 ∣ c → ∃ K T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a →
      S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      F.Prime → c < F →
      (∀ q k : ℕ, q.Prime → q ≠ 2 → 2 ≤ k → q ^ k ∣ F + 1 → q ^ k ∣ c) →
      (Even (padicValNat 2 a) → 2 + (padicValNat 2 a).factorization 3 ≤ c.factorization 3) →
      a = 2 ^ padicValNat 2 a

/-- For cores coprime to three, only odd depths and the core-prime order list remain. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ¬3 ∣ c → (∃ q ∈ c.primeFactors, q % 6 = 5) →
    ∃ K T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a →
      S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      F.Prime → c < F →
      (∀ q k : ℕ, q.Prime → q ≠ 2 → 2 ≤ k → q ^ k ∣ F + 1 → q ^ k ∣ c) →
      Odd (padicValNat 2 a) →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ % 6 = 5 → ℓ ∣ 2 ^ padicValNat 2 a - 1 →
        ∃ q ∈ c.primeFactors, q % 3 = 2 ∧ orderOf (-2 : ZMod q) = ℓ) →
      (∀ r : ℕ, r.Prime → c = r^2 → (2 ^ padicValNat 2 a - 1).Prime) →
      a = 2 ^ padicValNat 2 a

private lemma mul_val {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x*y).factorization 3 = x.factorization 3 + y.factorization 3 := by
  simp [Nat.factorization_mul hx hy]

private theorem odd_previous {a : ℕ} (ha : 5 ≤ a) (prime : (2^a+1).Prime) :
    Odd (a-1) := by
  have even : Even a := by
    by_contra hn
    have odd := Nat.not_even_iff_odd.mp hn
    have hd : 3 ∣ 2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp hd
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    omega
  obtain ⟨k,hk⟩ := even
  exact ⟨k-1, by omega⟩

/-- The exact cost of the Fermat shift in powers of three. -/
theorem seed_cost {a : ℕ} (ha : 5 ≤ a) (prime : (2^a+1).Prime) :
    (1+(2^a+1)).factorization 3 = 1 + (a-1).factorization 3 := by
  have odd := odd_previous ha prime
  have form : 1+(2^a+1) = 2*(2^(a-1)+1) := by
    have e : (a-1)+1=a := by omega
    have h := congrArg (fun j : ℕ => 2^j) e
    simp only [pow_succ] at h
    omega
  have lift := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
    (by decide) (by decide) (by decide) odd
  rw [form, mul_val (by decide) (by positivity)]
  simp only [Nat.factorization_def _ Nat.prime_three, one_pow] at *
  have two : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have three : padicValNat 3 (2+1) = 1 := padicValNat_self
  omega

/-- Add the valuations at three over both sides and remove the distinguished prime. -/
theorem balance_budget {a k c u : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : 0 < c) (hu : 0 < u) (primes : ∀ s ∈ S, s.Prime)
    (ht : 2^a+1 ∈ S)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s)) :
    u.factorization 3 + (1+(a-1).factorization 3) + (∑ s ∈ S.erase (2^a+1), (1+s).factorization 3) =
      c.factorization 3 + (if 3 ∈ S then 1 else 0) := by
  have nz : ∀ s ∈ S, s ≠ 0 := fun s hs => (primes s hs).ne_zero
  have sp : (∏ s ∈ S, s).factorization 3 = (if 3 ∈ S then 1 else 0) := by
    rw [Nat.factorization_prod_apply nz]
    calc
      _ = ∑ s ∈ S, (if s = 3 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [(primes s hs).factorization]
        by_cases h : s = 3 <;> simp [h]
      _ = _ := by simp
  have shifted : ∀ s ∈ S, 1+s ≠ 0 := by intros; omega
  have eq := congrArg (fun n : ℕ => n.factorization 3) bal
  have noTwo : (2*(2^k*c)).factorization 3 = c.factorization 3 := by
    rw [mul_val (by decide) (by positivity), mul_val (by positivity) hc.ne']
    simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
  rw [mul_val hu.ne' (Finset.prod_ne_zero_iff.mpr shifted),
    mul_val (by positivity) (Finset.prod_ne_zero_iff.mpr nz), noTwo, sp] at eq
  have sumShift : (∏ s ∈ S, (1+s)).factorization 3 = ∑ s ∈ S, (1+s).factorization 3 :=
    Nat.factorization_prod_apply shifted
  rw [sumShift, ← Finset.add_sum_erase S (fun s => (1+s).factorization 3) ht,
    seed_cost ha (primes _ ht)] at eq
  omega

/-- When the core is coprime to three, only the distinguished prime supplies three. -/
theorem core_free {a k c u : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : 0 < c) (hu : 0 < u) (primes : ∀ s ∈ S, s.Prime)
    (ht : 2^a+1 ∈ S) (h3c : ¬3 ∣ c)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s)) :
    3 ∈ S ∧ ¬3 ∣ u ∧ ¬3 ∣ a-1 ∧
      ∀ s ∈ S.erase (2^a+1), ¬3 ∣ 1+s := by
  have eq := balance_budget ha hc hu primes ht bal
  have vc : c.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3c
  rw [vc] at eq
  by_cases h3 : 3 ∈ S
  · simp only [h3, if_true, zero_add] at eq
    refine ⟨h3, ?_, ?_, ?_⟩
    · intro h
      have := Nat.prime_three.factorization_pos_of_dvd hu.ne' h
      change 0 < u.factorization 3 at this
      omega
    · intro h
      have := Nat.prime_three.factorization_pos_of_dvd (show a-1 ≠ 0 by omega) h
      change 0 < (a-1).factorization 3 at this
      omega
    · intro s hs h
      have step := Nat.prime_three.factorization_pos_of_dvd (show 1+s ≠ 0 by omega) h
      have inSum := Finset.single_le_sum (f := fun x : ℕ => (1+x).factorization 3) (fun _ _ => Nat.zero_le _) hs
      change 0 < (1+s).factorization 3 at step
      omega
  · simp only [h3, if_false, zero_add] at eq
    omega

private lemma paid_outside_support {a c u q x : ℕ} {S : Finset ℕ}
    (primes : ∀ s ∈ S, s.Prime) (hx : x ∈ S)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^a*c))*(∏ s ∈ S, s))
    (prime : q.Prime) (q2 : q ≠ 2) (outside : q ∉ S) (div : q ∣ 1+x) : q ∣ c := by
  have rhs := (div.trans (Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) hx)).mul_left u
  rw [bal] at rhs
  have notTwo : ¬q ∣ 2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have notS : ¬q ∣ ∏ s ∈ S, s := by
    intro h
    obtain ⟨s,hs,hd⟩ := (prime.prime.dvd_finsetProd_iff id).mp h
    exact outside (((Nat.prime_dvd_prime_iff_eq prime (primes s hs)).mp hd).symm ▸ hs)
  exact (prime.dvd_mul.mp ((prime.dvd_mul.mp ((prime.dvd_mul.mp rhs).resolve_right notS)).resolve_left notTwo)).resolve_left
    (fun h => notTwo (prime.dvd_of_dvd_pow h))

theorem forced_core_prime {a k c u q : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : 0 < c) (hu : 0 < u) (primes : ∀ s ∈ S, s.Prime)
    (ht : 2^a+1 ∈ S) (h3c : ¬3 ∣ c)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s))
    (hq : q.Prime) (hq2 : q ≠ 2) (residue : 3 ∣ 1+q)
    (shift : q ∣ 1+(2^a+1)) : q ∣ c := by
  have away : q ∉ S := by
    intro hqS
    have different : q ≠ 2^a+1 := by
      intro heq
      rw [← heq] at shift
      have h1 : q ∣ 1 := (Nat.dvd_add_left (dvd_refl q)).mp shift
      exact hq.not_dvd_one h1
    exact (core_free ha hc hu primes ht h3c bal).2.2.2 q
      (Finset.mem_erase.mpr ⟨different,hqS⟩) residue
  exact paid_outside_support primes ht bal hq hq2 away shift

theorem exponent_filter {a k c u d q : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : 0 < c) (hu : 0 < u) (primes : ∀ s ∈ S, s.Prime)
    (ht : 2^a+1 ∈ S) (h3c : ¬3 ∣ c)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s))
    (hd : d ∣ a-1) (hq : q.Prime) (hq2 : q ≠ 2) (residue : 3 ∣ 1+q)
    (small : q ∣ 2^d+1) : q ∣ c := by
  apply forced_core_prime ha hc hu primes ht h3c bal hq hq2 residue
  obtain ⟨j,hj⟩ := hd
  have odd := odd_previous ha (primes _ ht)
  rw [hj] at odd
  have div := (Nat.odd_mul.mp odd).2.nat_add_dvd_pow_add_pow (2^d) 1
  rw [one_pow, ← pow_mul, ← hj] at div
  have hpow : 2^a = 2^(a-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  obtain ⟨w,hw⟩ := small.trans div
  exact ⟨2*w, by rw [hpow]; nlinarith⟩

private lemma prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl p,hn⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨q,hq,hd,hm⟩ := ihx hx
      exact ⟨q,hq,dvd_mul_of_dvd_left hd _,hm⟩
    · have hy : y % 3 = 2 := by
        rw [Nat.mul_mod] at hn
        rcases (show x%3=0 ∨ x%3=1 by omega) with h | h
        · simp [h] at hn
        · simpa [h] using hn
      obtain ⟨q,hq,hd,hm⟩ := ihy hy
      exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hm⟩

private lemma order_neg_two {p ℓ : ℕ} (hp : p.Prime) (p3 : p≠3) (hl : ℓ.Prime)
    (odd : Odd ℓ) (div : p ∣ 2^ℓ+1) : orderOf (-2 : ZMod p)=ℓ := by
  have cd := (ZMod.natCast_eq_zero_iff (2^ℓ+1) p).mpr div
  push_cast at cd
  have po : (-2 : ZMod p)^ℓ=1 := by
    rw [odd.neg_pow]
    linear_combination -cd
  have neOne : (-2 : ZMod p) ≠ 1 := by
    intro eq
    have z : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -eq
    exact p3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp z))
  exact ((Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one po)).resolve_left
    (fun h => neOne (orderOf_eq_one_iff.mp h))

/-- Each prime ℓ ≡ 5 mod 6 in the exponent minus one occurs as an order at a fixed-core prime. -/
theorem finite_prime_filter {a k c u ℓ : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : 0 < c) (hu : 0 < u) (primes : ∀ s ∈ S, s.Prime)
    (ht : 2^a+1 ∈ S) (h3c : ¬3 ∣ c)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s))
    (hl : ℓ.Prime) (modSix : ℓ%6=5) (divides : ℓ ∣ a-1) :
    ∃ q, q.Prime ∧ q ∣ c ∧ q % 3 = 2 ∧ orderOf (-2 : ZMod q) = ℓ ∧ ℓ ∣ q-1 := by
  obtain ⟨j,hj⟩ : ∃ j, ℓ=6*j+5 := ⟨ℓ/6, by omega⟩
  have cyc : 2^ℓ ≡ 5 [MOD 9] := by
    rw [hj, pow_add, pow_mul]
    simpa using ((by decide : 2^6 ≡ 1 [MOD 9]).pow j).mul (by decide : 2^5 ≡ 5 [MOD 9])
  change 2^ℓ % 9 = 5 at cyc
  obtain ⟨q,hq,hdiv,hrem⟩ := prime_two_mod_three (n := (2^ℓ+1)/3) (by omega)
  have third : 3 ∣ 2^ℓ+1 := by omega
  have hd := hdiv.trans (Nat.div_dvd_of_dvd third)
  have hq2 : q ≠ 2 := by
    intro eq
    subst q
    have : 2 ∣ 2^ℓ := dvd_pow_self 2 hl.ne_zero
    omega
  have hq3 : q ≠ 3 := by omega
  have inCore := exponent_filter ha hc hu primes ht h3c bal divides hq hq2 (by omega) hd
  let : Fact q.Prime := ⟨hq⟩
  have exactOrder := order_neg_two hq hq3 hl (show Odd ℓ from ⟨3*j+2,by omega⟩) hd
  have nz : (-2 : ZMod q) ≠ 0 := by
    apply neg_ne_zero.mpr
    exact fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  exact ⟨q,hq,inCore,hrem,exactOrder,exactOrder ▸ ZMod.orderOf_dvd_card_sub_one nz⟩

theorem child_mod_eight {a q : ℕ} (ha : 5 ≤ a) (seedPrime : (2^a+1).Prime)
    (hq : q.Prime) (oddPrime : q ≠ 2) (child : q ∣ 1+(2^a+1)) :
    q%8=1 ∨ q%8=3 := by
  obtain ⟨k,hk⟩ := odd_previous ha seedPrime
  have expo : a = (k+1)+(k+1) := by omega
  let : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_neg_two_iff oddPrime).mp
  use (2 : ZMod q)^(k+1)
  have congr := (ZMod.natCast_eq_zero_iff (1+(2^a+1)) q).mpr child
  push_cast at congr
  rw [expo, pow_add] at congr
  linear_combination -congr

private lemma prime_not_one_mod_eight {n : ℕ} (nz : n ≠ 0) (res : n%8 ≠ 1) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p%8 ≠ 1 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl p,res⟩
  | mul x y ihx ihy =>
    by_cases hx : x%8=1
    · have hy : y%8 ≠ 1 := by
        intro h
        exact res (by rw [Nat.mul_mod,hx,h])
      obtain ⟨p,hp,hd,hm⟩ := ihy (right_ne_zero_of_mul nz) hy
      exact ⟨p,hp,dvd_mul_of_dvd_right hd _,hm⟩
    · obtain ⟨p,hp,hd,hm⟩ := ihx (left_ne_zero_of_mul nz) hx
      exact ⟨p,hp,dvd_mul_of_dvd_left hd _,hm⟩

private lemma third_of_seed {a : ℕ} (ha : 5≤a) (prime : (2^a+1).Prime)
    (prev : ¬3 ∣ a-1) : ∃ n : ℕ, 3*n=2^(a-1)+1 ∧
      1+(2^a+1)=6*n ∧ n%8=3 ∧ ¬3 ∣ n := by
  have val : (1+(2^a+1)).factorization 3=1 := by
    rw [seed_cost ha prime, show (a-1).factorization 3=0 from Nat.factorization_eq_zero_of_not_dvd prev]
  have notNine : ¬9 ∣ 1+(2^a+1) := by
    intro h
    have high := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity : 1+(2^a+1)≠0)).mp
      (show 3^2 ∣ 1+(2^a+1) from h)
    change 2 ≤ Nat.factorization _ 3 at high
    omega
  have three : 3 ∣ 1+(2^a+1) := by
    by_contra h
    have low : (1+(2^a+1)).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd h
    omega
  have sixteen : 16 ∣ 2^a := pow_dvd_pow 2 (show 4≤a by omega)
  obtain ⟨n,hn⟩ : 6 ∣ 1+(2^a+1) := by omega
  have e : 2^a = 2^(a-1)*2 := by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1≤a)]
  exact ⟨n,by omega,hn,by omega,by omega⟩

/-- Removing the single factor of three leaves another prime 3 modulo 8. -/
theorem second_three_mod_eight {a : ℕ} (ha : 5≤a) (prime : (2^a+1).Prime)
    (prev : ¬3 ∣ a-1) :
    ∃ p, p.Prime ∧ p≠3 ∧ p%8=3 ∧ p ∣ 1+(2^a+1) := by
  obtain ⟨n,_,hn,mod8,free⟩ := third_of_seed ha prime prev
  obtain ⟨p,hp,hd,bad⟩ := prime_not_one_mod_eight (n := n) (by omega) (by omega)
  have p2 : p≠2 := by rintro rfl; omega
  have p3 : p≠3 := by rintro rfl; omega
  have div := hd.trans (show n ∣ 1+(2^a+1) from ⟨6, by omega⟩)
  exact ⟨p,hp,p3,(child_mod_eight ha prime hp p2 div).resolve_left bad, div⟩

private lemma next_core_prime {a k c u p : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (primes : ∀ s ∈ S, s.Prime)
    (onlySeed : ∀ s ∈ S.erase (2^a+1), ¬3 ∣ 1+s)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s))
    (hp : p.Prime) (p3 : p≠3) (mod8 : p%8=3) (div : p ∣ 1+(2^a+1)) (inside : p ∈ S) :
    ∃ q, q.Prime ∧ q∣c ∧ q≠2 ∧ q%3=2 ∧ q∣1+p := by
  have p2 : p≠2 := by omega
  have pMod : p%3 ≠ 0 := by
    intro zero
    exact p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero zero)).symm
  have pSmall : p < 2^a+1 := by
    have six : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    have pdbl := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two p2)).mul_dvd_of_dvd_of_dvd
      (show 2 ∣ 1+(2^a+1) by omega) div
    have hle := Nat.le_of_dvd (by positivity) pdbl
    have big := Nat.pow_le_pow_right (by decide : 0<2) ha
    omega
  have no3 := onlySeed p (Finset.mem_erase.mpr ⟨pSmall.ne,inside⟩)
  have mod3 : p%3=1 := by omega
  let m := (1+p)/4
  have form : 1+p=4*m := by dsimp [m]; omega
  have m2 : m%3=2 := by omega
  obtain ⟨q,hq,hqd,qres⟩ := prime_two_mod_three m2
  have q2 : q≠2 := by rintro rfl; omega
  have qle := Nat.le_of_dvd (show 0 < m by omega) hqd
  have qs : q < 2^a+1 := by omega
  have qout : q ∉ S := fun hin => (onlySeed q (Finset.mem_erase.mpr ⟨qs.ne,hin⟩)) (by omega)
  have dq : q ∣ 1+p := hqd.trans ⟨4,by omega⟩
  exact ⟨q,hq,paid_outside_support primes inside bal hq q2 qout dq,q2,qres,dq⟩

/-- A second prime 3 modulo 8, or a factor of its next shift, must occur in the core. -/
theorem core_obstruction {a k c u : ℕ} {S : Finset ℕ}
    (ha : 5≤a) (hc : 0<c) (hu : 0<u) (primes : ∀ s ∈ S, s.Prime)
    (ht : 2^a+1 ∈ S) (h3c : ¬3 ∣ c)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s)) :
    ∃ q, q.Prime ∧ q ∣ c ∧ q≠2 ∧ (q%3=2 ∨ q%24=19) := by
  obtain ⟨_,_,prev,onlySeed⟩ := core_free ha hc hu primes ht h3c bal
  obtain ⟨p,hp,p3,mod8,div⟩ := second_three_mod_eight ha (primes _ ht) prev
  have p2 : p≠2 := by omega
  by_cases inside : p ∈ S
  · obtain ⟨q,hq,paid,q2,res,_⟩ := next_core_prime ha primes onlySeed bal hp p3 mod8 div inside
    exact ⟨q,hq,paid,q2,Or.inl res⟩
  · refine ⟨p,hp,paid_outside_support primes ht bal hp p2 inside div,p2,?_⟩
    have nonzero : p%3≠0 := fun hz => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero hz)).symm
    omega

private lemma core_budget {k u d m : ℕ} {S : Finset ℕ}
    (prime : d.Prime) (d2 : d≠2) (primes : ∀ s ∈ S, s.Prime) (outside : d ∉ S)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*d^2))*(∏ s ∈ S, s))
    (cost : d^m ∣ ∏ s ∈ S, (1+s)) : m ≤ 2 := by
  have eq := cost.mul_left u
  rw [bal] at eq
  have cop : d.Coprime (∏ s ∈ S,s) := Nat.coprime_prod_right_iff.mpr fun s hs =>
    (Nat.coprime_primes prime (primes s hs)).mpr (fun he => outside (he ▸ hs))
  have two := (Nat.coprime_primes prime Nat.prime_two).mpr d2
  have whole := ((two.mul_right (two.pow_right k)).mul_right cop).pow_left m
  apply (Nat.pow_dvd_pow_iff_le_right prime.one_lt).mp
  apply whole.dvd_of_dvd_mul_left
  simpa only [mul_assoc,mul_left_comm,mul_comm] using eq

private lemma budget {k u d : ℕ} {S : Finset ℕ}
    (prime : d.Prime) (d2 : d≠2) (primes : ∀ s ∈ S, s.Prime) (outside : d ∉ S)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*d^2))*(∏ s ∈ S, s)) :
    (S.filter (fun x => d ∣ 1+x)).card ≤ 2 := by
  let T := S.filter (fun x => d ∣ 1+x)
  have factors : d^T.card ∣ ∏ s ∈ T, (1+s) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun x hx => (Finset.mem_filter.mp hx).2
  have sub : T ⊆ S := Finset.filter_subset _ _
  exact core_budget prime d2 primes outside bal
    (factors.trans (Finset.prod_dvd_prod_of_subset _ _ _ sub))

private lemma paid_child {a k u p d : ℕ} {S : Finset ℕ}
    (ha : 5≤a) (primes : ∀ s ∈ S, s.Prime) (ht : 2^a+1 ∈ S)
    (onlySeed : ∀ s ∈ S.erase (2^a+1), ¬3 ∣ 1+s)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*d^2))*(∏ s ∈ S, s))
    (hd : d.Prime) (pd : p≠d) (hp : p.Prime) (p3 : p≠3) (mod8 : p%8=3) (div : p ∣ 1+(2^a+1)) :
    p ∈ S.filter (fun x => d ∣ 1+x) := by
  have p2 : p≠2 := by omega
  have inside : p ∈ S := by
    by_contra out
    exact pd ((Nat.prime_dvd_prime_iff_eq hp hd).mp (hp.dvd_of_dvd_pow
      (paid_outside_support primes ht bal hp p2 out div)))
  obtain ⟨q,hq,paid,_,_,dq⟩ := next_core_prime ha primes onlySeed bal hp p3 mod8 div inside
  have eq := (Nat.prime_dvd_prime_iff_eq hq hd).mp (hq.dvd_of_dvd_pow paid)
  exact Finset.mem_filter.mpr ⟨inside,eq ▸ dq⟩

private lemma no_square {a k u p d : ℕ} {S : Finset ℕ}
    (primes : ∀ s ∈ S, s.Prime) (ht : 2^a+1 ∈ S)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*d^2))*(∏ s ∈ S, s))
    (hd : d.Prime) (pd : p≠d) (hp : p.Prime) (mod8 : p%8=3) : ¬p^2 ∣ 1+(2^a+1) := by
  have hsquare := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.squarefree_support primes
  have two := (Nat.coprime_primes hp Nat.prime_two).mpr (show p≠2 by omega)
  have copCore := (Nat.coprime_primes hp hd).mpr pd
  have cop : p.Coprime (2*(2^k*d^2)) := two.mul_right ((two.pow_right k).mul_right (copCore.pow_right 2))
  intro hd
  have big := (hd.trans (Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) ht)).mul_left u
  rw [bal] at big
  exact Nat.squarefree_iff_prime_squarefree.mp hsquare p hp
    (by simpa only [pow_two] using (cop.pow_left 2).dvd_of_dvd_mul_left big)

private lemma unique_child {a k u n d : ℕ} {S : Finset ℕ}
    (ha : 5≤a) (primes : ∀ s ∈ S, s.Prime) (ht : 2^a+1 ∈ S) (hd : d.Prime) (d2 : d≠2) (outside : d ∉ S)
    (onlySeed : ∀ s ∈ S.erase (2^a+1), ¬3 ∣ 1+s)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*d^2))*(∏ s ∈ S, s))
    (hn : 1+(2^a+1)=6*n) (res : n%8=3) (free : ¬3 ∣ n)
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (dp : p∣n) (dr : r∣n)
    (pm : p%8=3) (rm : r%8=3) : p=r := by
  by_contra ne
  have nd : n ∣ 1+(2^a+1) := ⟨6,by omega⟩
  have small {x : ℕ} (dx : x∣n) : x < 2^a+1 := by
    have := Nat.le_of_dvd (show 0<n by omega) dx
    omega
  let f (x : ℕ) := if x=d then 2^a+1 else x
  have mem {x : ℕ} (hx : x.Prime) (dx : x∣n) (xm : x%8=3) :
      f x ∈ S.filter (fun i => d ∣ 1+i) := by
    by_cases xd : x=d
    · rw [show f x = 2^a+1 by simp [f,xd]]
      exact Finset.mem_filter.mpr ⟨ht,(xd ▸ dx : d∣n).trans nd⟩
    · simpa [f,xd] using paid_child ha primes ht onlySeed bal hd xd hx (fun eq => free (eq ▸ dx)) xm (dx.trans nd)
  have inj {x y : ℕ} (dx : x∣n) (dy : y∣n) (xy : x≠y) : f x ≠ f y := by
    have := small dx
    have := small dy
    dsimp [f]
    split_ifs <;> omega
  have once {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (dy : y∣n)
      (xm : x%8=3) (ym : y%8=3) (xy : x≠y) : ¬x^2∣n := by
    intro twice
    by_cases xd : x=d
    · subst x
      have yd := Ne.symm xy
      have ymem := paid_child ha primes ht onlySeed bal hd yd hy (fun eq => free (eq ▸ dy)) ym (dy.trans nd)
      obtain ⟨ys,pay⟩ := Finset.mem_filter.mp ymem
      have subset : ({2^a+1,y} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,ht,ys]
      have prod := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => 1+i) subset
      rw [Finset.prod_pair (small dy).ne'] at prod
      have cost : d^3 ∣ ∏ i ∈ S, (1+i) := (Nat.mul_dvd_mul (twice.trans nd) pay).trans prod
      have := core_budget hd d2 primes outside bal cost
      omega
    · exact no_square primes ht bal hd xd hx xm (twice.trans nd)
  obtain ⟨w,hw⟩ := ((Nat.coprime_primes hp hr).mpr ne).mul_dvd_of_dvd_of_dvd dp dr
  have wm : w%8=3 := by
    rw [hw, Nat.mul_mod, Nat.mul_mod p r, pm, rm] at res
    simpa using res
  obtain ⟨z,hz,dz,zm⟩ := prime_not_one_mod_eight (n := w) (by omega) (by omega)
  have dn := dz.trans (show w∣n from ⟨p*r,by rw [hw,mul_comm]⟩)
  have z2 : z≠2 := by rintro rfl; omega
  have z8 := (child_mod_eight ha (primes _ ht) hz z2 (dn.trans nd)).resolve_left zm
  have zp : z≠p := by
    rintro rfl
    obtain ⟨j,hj⟩ := dz
    apply once hz hr dr pm rm ne
    exact ⟨r*j,by rw [hw,hj,pow_two]; ring⟩
  have zr : z≠r := by
    rintro rfl
    obtain ⟨j,hj⟩ := dz
    apply once hz hp dp rm pm (Ne.symm ne)
    exact ⟨p*j,by rw [hw,hj,pow_two]; ring⟩
  have subset : ({f z,f p,f r} : Finset ℕ) ⊆ S.filter (fun x => d ∣ 1+x) := by
    simp [Finset.insert_subset_iff,mem hz dn z8,mem hp dp pm,mem hr dr rm]
  have bound := (Finset.card_le_card subset).trans (budget hd d2 primes outside bal)
  simp [inj dn dp zp,inj dn dr zr,inj dp dr ne] at bound

private lemma order_witness {a n ℓ : ℕ} (ha : 5≤a) (prime : (2^a+1).Prime)
    (hn : 3*n=2^(a-1)+1) (hs : 1+(2^a+1)=6*n) (free : ¬3∣n)
    (odd : Odd (a-1)) (hl : ℓ.Prime) (dl : ℓ∣a-1) :
    ∃ p : ℕ, p.Prime ∧ p∣n ∧ p%8=3 ∧ orderOf (-2 : ZMod p)=ℓ := by
  have l2 : ℓ≠2 := fun eq => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (eq ▸ dl))
  have ol := hl.odd_of_ne_two l2
  obtain ⟨j,hj⟩ := dl
  have oj : Odd j := by
    by_contra ho
    obtain ⟨i,hi⟩ := Nat.not_odd_iff_even.mp ho
    apply (Nat.not_even_iff_odd.mpr odd)
    exact ⟨ℓ*i, by rw [hj,hi,mul_add]⟩
  have sub := oj.nat_add_dvd_pow_add_pow (2^ℓ) 1
  rw [one_pow, ←pow_mul, ←hj, ←hn] at sub
  have three : 3∣2^ℓ+1 := by simpa using ol.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨m,hm⟩ := three
  rw [hm] at sub
  have dm := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) sub
  have lge := hl.two_le
  have eight : 8 ∣ 2^ℓ := pow_dvd_pow 2 (show 3≤ℓ by omega)
  have m8 : m%8=3 := by omega
  obtain ⟨p,hp,dp,bad⟩ := prime_not_one_mod_eight (n:=m) (by omega) (by omega)
  have dn := dp.trans dm
  have p2 : p≠2 := by rintro rfl; omega
  have p3 : p≠3 := fun eq => free (eq ▸ dn)
  have p8 := (child_mod_eight ha prime hp p2 (dn.trans ⟨6,by omega⟩)).resolve_left bad
  exact ⟨p,hp,dn,p8,order_neg_two hp p3 hl ol (dp.trans ⟨3,by omega⟩)⟩

private lemma mersenne_of_prime_power {s p e : ℕ} (hs : 2≤ s) (hp : p.Prime)
    (power : 2^s-1=p^e) : (2^s-1).Prime := by
  have four : 4 ∣ 2^s := pow_dvd_pow 2 hs
  have spos : 0 < 2^s := by positivity
  have pm : p^e%4=3 := by omega
  have odd : Odd e := by
    by_contra no
    obtain ⟨i,hi⟩ := Nat.not_odd_iff_even.mp no
    rw [hi,pow_add,Nat.mul_mod] at pm
    have small := Nat.mod_lt (p^i) (by decide : 0<4)
    interval_cases (p^i%4) <;> norm_num at pm
  have p2 : p≠2 := by
    rintro rfl
    have ep : e≠0 := by rintro rfl; norm_num at pm
    have : 2 ∣ 2^e := dvd_pow_self 2 ep
    omega
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two p2
  obtain ⟨i,hi⟩ := odd
  have sq : p^2 ≡ 1 [MOD 2*(p+1)] := by
    have eq : p^2=1+j*(2*(p+1)) := by rw [hj]; ring
    change p^2 % (2*(p+1)) = 1 % (2*(p+1))
    rw [eq, Nat.add_mul_mod_self_right]
  have me : p^e ≡ p [MOD 2*(p+1)] := by
    rw [show e=2*i+1 by omega, pow_succ, pow_mul]
    simpa using (sq.pow i).mul_right p
  have div : p+1 ∣ 2^s := by
    have := (show Odd e from ⟨i,hi⟩).nat_add_dvd_pow_add_pow p 1
    simpa [show p^e+1=2^s by omega] using this
  obtain ⟨t,ts,ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  have same : t=s := by
    by_contra uneq
    have hi2 : 2*(p+1) ∣ 2^s := by
      rw [ht, ←pow_succ']
      exact pow_dvd_pow 2 (by omega)
    have rem := me.add_right 1
    change (p^e+1) % (2*(p+1)) = (p+1) % (2*(p+1)) at rem
    rw [show p^e+1=2^s by omega, Nat.mod_eq_zero_of_dvd hi2, Nat.mod_eq_of_lt (by omega)] at rem
    omega
  rw [same] at ht
  rwa [show 2^s-1=p by omega]

/-- In a three-free odd prime-square core balance, a large full Fermat seed requires a Mersenne prime
at the preceding exponent. -/
theorem prime_square_predecessor {s k u d : ℕ} (freeCore : ¬3 ∣ d^2) {S : Finset ℕ} (ha : 5≤2^s) (hu : 0<u)
    (primes : ∀ x ∈ S, x.Prime) (ht : 2^(2^s)+1 ∈ S) (hd : d.Prime) (d2 : d≠2) (outside : d ∉ S)
    (bal : u * (∏ x ∈ S, (1+x)) = (2*(2^k*d^2))*(∏ x ∈ S, x)) :
    (2^s-1).Prime := by
  obtain ⟨_,_,prev,onlySeed⟩ := core_free ha (pow_pos hd.pos 2) hu primes ht freeCore bal
  obtain ⟨n,hn,shift,res,free⟩ := third_of_seed ha (primes _ ht) prev
  have hs : 2≤ s := by by_contra! small; interval_cases s <;> norm_num at ha
  have even : 2 ∣ 2^s := dvd_pow_self 2 (by omega)
  have odd : Odd (2^s-1) := ⟨(2^s-1)/2,by omega⟩
  let r := (2^s-1).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have dr : r∣2^s-1 := Nat.minFac_dvd _
  have witness {ℓ : ℕ} := @order_witness (2^s) n ℓ ha (primes _ ht) hn shift free odd
  obtain ⟨p,hp,dp,pm,ep⟩ := witness hr dr
  apply mersenne_of_prime_power hs hr
  apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
  intro ℓ hl dl
  obtain ⟨q,hq,dq,qm,eq⟩ := witness hl dl
  have same := unique_child ha primes ht hd d2 outside onlySeed bal shift res free hp hq dp dq pm qm
  subst q
  exact eq.symm.trans ep

/-- Each prime power dividing the exponent forces a larger prime in the
Mersenne number. This only uses the geometric sum for a prime-power index. -/
theorem prime_power_witness {t : ℕ} (ht : t.Prime) (e : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^(t^(e+1))-1 ∧ t^(e+1) ∣ p-1 := by
  let b : ℕ := 2^(t^e)
  let g := ∑ i ∈ Finset.range t, b^i
  have bbig : 1<b := one_lt_pow' (by decide) (pow_ne_zero _ ht.ne_zero)
  have gb : b≤g := by
    simpa [g] using Finset.single_le_sum (f:=fun i : ℕ => b^i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr ht.one_lt)
  obtain ⟨p,hp,pg⟩ := Nat.exists_prime_and_dvd (show g≠1 by omega)
  let : Fact p.Prime := ⟨hp⟩
  have prod : g*(b-1) = 2^(t^(e+1))-1 := by
    rw [pow_succ t e, pow_mul]
    exact geom_sum_mul_of_one_le bbig.le _
  have dp : p ∣ 2^(t^(e+1))-1 := prod ▸ dvd_mul_of_dvd_left pg _
  have cast := (ZMod.natCast_eq_zero_iff _ p).mpr dp
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide) : 1≤2^(t^(e+1))),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at cast
  have bigPow := sub_eq_zero.mp cast
  have distinct : p≠t := by
    rintro rfl
    rw [ZMod.pow_card_pow] at bigPow
    exact one_ne_zero (α := ZMod p) (by linear_combination bigPow)
  have prior : (2 : ZMod p)^(t^e) ≠ 1 := by
    intro one
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr pg
    change ((∑ i ∈ Finset.range t, b^i : ℕ) : ZMod p)=0 at z
    push_cast [b] at z
    simp [one] at z
    exact distinct ((Nat.prime_dvd_prime_iff_eq hp ht).mp ((ZMod.natCast_eq_zero_iff t p).mp z))
  obtain ⟨v,hv,ho⟩ := (Nat.dvd_prime_pow ht).mp (orderOf_dvd_of_pow_eq_one bigPow)
  have ve : v=e+1 := by
    by_contra ne
    exact prior (orderOf_dvd_iff_pow_eq_one.mp (ho ▸ pow_dvd_pow t (show v≤e by omega)))
  have two : (2 : ZMod p) ≠ 0 := by
    intro zero
    rw [zero,zero_pow (pow_ne_zero _ ht.ne_zero)] at bigPow
    exact zero_ne_one bigPow
  have divides := ZMod.orderOf_dvd_card_sub_one two
  rw [ho,ve] at divides
  exact ⟨p,hp,dp,divides⟩

/-- When the odd core has no prime 5 modulo 6, all exponent primes have
order witnesses in the core. The depth divides the product of their prime
orders minus one. This gives the uniform bound s ≤ c. -/
theorem depth_core_order_bound {s k c u : ℕ} {S : Finset ℕ}
    (ha : 5≤2^s) (hc : 0<c) (hu : 0<u) (primes : ∀ x ∈ S, x.Prime)
    (ht : 2^(2^s)+1 ∈ S) (three : ¬3 ∣ c)
    (noFive : ¬∃ q ∈ c.primeFactors, q%6=5)
    (bal : u * (∏ x ∈ S, (1+x)) = (2*(2^k*c))*(∏ x ∈ S, x)) :
    (s ∣ ∏ p ∈ c.primeFactors,
      (if (orderOf (-2 : ZMod p)).Prime then orderOf (-2 : ZMod p)-1 else 1)) ∧ s ≤ c := by
  obtain ⟨_,_,prev,onlySeed⟩ := core_free ha hc hu primes ht three bal
  obtain ⟨n,hn,shift,_,free⟩ := third_of_seed ha (primes _ ht) prev
  have witness {ℓ : ℕ} (hl : ℓ.Prime) (dl : ℓ ∣ 2^s-1) :
      ∃ p ∈ c.primeFactors, orderOf (-2 : ZMod p)=ℓ := by
    have odd := odd_previous ha (primes _ ht)
    obtain ⟨p,hp,dp,pm,order⟩ := order_witness ha (primes _ ht) hn shift free odd hl dl
    have ps : p ∣ 1+(2^(2^s)+1) := dp.trans ⟨6,by omega⟩
    have p2 : p≠2 := by omega
    have p3 : p≠3 := fun eq => free (eq ▸ dp)
    have out : p ∉ S := by
      intro inside
      obtain ⟨q,hq,paid,q2,res,_⟩ := next_core_prime ha primes onlySeed bal hp p3 pm ps inside
      obtain ⟨j,hj⟩ := hq.odd_of_ne_two q2
      exact noFive ⟨q,Nat.mem_primeFactors.mpr ⟨hq,paid,hc.ne'⟩,by omega⟩
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,paid_outside_support primes ht bal hp p2 out ps,hc.ne'⟩,order⟩
  let w (p : ℕ) := if (orderOf (-2 : ZMod p)).Prime then orderOf (-2 : ZMod p)-1 else 1
  have div : s ∣ ∏ p ∈ c.primeFactors, w p := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro t e hprime de
    cases e with
    | zero => simp
    | succ i =>
      obtain ⟨ℓ,hl,dl,step⟩ := prime_power_witness hprime i
      obtain ⟨p,hp,order⟩ := witness hl (dl.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 de))
      have exactWeight : w p = ℓ-1 := by simp [w,order,hl]
      exact step.trans (exactWeight ▸ Finset.dvd_prod_of_mem w hp)
  have pos (p : ℕ) : 0<w p := by
    dsimp [w]
    split_ifs with h
    · have := h.two_le
      omega
    · decide
  have bound : (∏ p ∈ c.primeFactors, w p) ≤ ∏ p ∈ c.primeFactors, p := by
    apply Finset.prod_le_prod'
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    let : NeZero p := ⟨prime.ne_zero⟩
    have le : orderOf (-2 : ZMod p) ≤ p := by simpa using (orderOf_le_card_univ (x := (-2 : ZMod p)))
    have := prime.two_le
    dsimp [w]
    split_ifs <;> omega
  exact ⟨div,((Nat.le_of_dvd (Finset.prod_pos (fun p _ => pos p)) div).trans bound).trans
    (Nat.le_of_dvd hc (Nat.prod_primeFactors_dvd c))⟩

-- uses note #271924
private theorem even_depth {s : ℕ} (hs : Even s) (hs0 : s ≠ 0) :
    (2^s-1).factorization 3 = 1 + s.factorization 3 := by
  obtain ⟨j,hj⟩ := hs
  have j0 : j ≠ 0 := by omega
  have poweq : 2^s=4^j := by rw [show s=2*j by omega, pow_mul]; rfl
  have vs : s.factorization 3 = j.factorization 3 := by
    rw [show s=2*j by omega, mul_val (by decide) j0]
    have zero : (2 : ℕ).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  have lte := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1)
    (by decide) (by decide) (by decide) (by decide) j0
  rw [poweq, vs]
  simp only [Nat.factorization_def _ Nat.prime_three, one_pow] at *
  have val3 : padicValNat 3 (4-1)=1 := padicValNat_self
  omega

private theorem prime_level {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hS : ∀ p ∈ S, p.Prime)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p))
    (prime : (2^(2^padicValNat 2 a)+1).Prime) (big : c < 2^(2^padicValNat 2 a)+1)
    (depth : 2 < padicValNat 2 a) :
    2^(2^padicValNat 2 a)+1 ∈ S ∧ 5≤2^padicValNat 2 a ∧
      0 < ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p) := by
  refine ⟨OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.seed_prime_mem ha hc hS bal prime (fun d => big.not_ge (Nat.le_of_dvd hc.pos d))
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.base_seed_dvd ha),?_,Finset.prod_pos (fun _ _ => by positivity)⟩
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 3 ≤ padicValNat 2 a by omega)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro threeCase freeCase c hc powerful
  by_cases three : 3 ∣ c
  · obtain ⟨K,T,h⟩ := threeCase c hc powerful three
    refine ⟨K,max T 2,?_⟩
    intro a S b u F ha card Klt depth sub primes bal prime big powers
    obtain ⟨ht,exp,nz⟩ := prime_level (by omega) hc (fun s hs => (primes s hs).1) bal prime big (by omega)
    have eq := balance_budget exp hc.pos nz (fun s hs => (primes s hs).1) ht bal
    have h3out : 3 ∉ S := fun hin =>
      (primes 3 hin).2 (dvd_mul_of_dvd_right three (2^a))
    simp only [h3out, if_false, add_zero] at eq
    apply h a S ha card Klt (by omega) sub primes bal prime big powers
    intro he
    have pay := even_depth he (by omega : padicValNat 2 a ≠ 0)
    change 2 + (padicValNat 2 a).factorization 3 ≤ c.factorization 3
    omega
  · by_cases admissible : ∃ q ∈ c.primeFactors, q%6=5
    · obtain ⟨K,T,h⟩ := freeCase c hc powerful three admissible
      refine ⟨K,max T 2,?_⟩
      intro a S b u F ha card Klt depth sub primes bal prime big powers
      obtain ⟨ht,exp,nz⟩ := prime_level (by omega) hc (fun s hs => (primes s hs).1) bal prime big (by omega)
      apply h a S ha card Klt (by omega) sub primes bal prime big powers
      · apply Nat.not_even_iff_odd.mp
        intro even
        have e := even_depth even (by omega : padicValNat 2 a ≠ 0)
        have prev := (core_free exp hc.pos nz (fun s hs => (primes s hs).1) ht three bal).2.2.1
        have zero : (2^padicValNat 2 a-1).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd prev
        omega
      · intro ℓ hl res div
        obtain ⟨q,hq,paid,hm,order,_⟩ := finite_prime_filter exp hc.pos nz
          (fun s hs => (primes s hs).1) ht three bal hl res div
        exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,paid,hc.pos.ne'⟩,hm,order⟩
      · intro r hr eq
        have r2 : r≠2 := by
          rintro rfl
          rw [eq] at hc
          exact (by decide : ¬ Odd (2^2 : ℕ)) hc
        have rd : r ∣ c := eq ▸ dvd_pow_self r (by decide : 2≠0)
        have out : r ∉ S := fun hin => (primes r hin).2 (dvd_mul_of_dvd_right rd (2^a))
        have bal' : u * (∏ x ∈ S, (1+x)) = (2*(2^a*c))*(∏ x ∈ S,x) := bal
        rw [eq] at bal'
        exact prime_square_predecessor (eq ▸ three) exp nz (fun s hs => (primes s hs).1)
          ht hr r2 out bal'
    · refine ⟨0,max 2 c,?_⟩
      intro a S b u F ha card Klt depth sub primes bal prime big powers
      obtain ⟨ht,exp,nz⟩ := prime_level (by omega) hc (fun s hs => (primes s hs).1) bal prime big (by omega)
      have le := depth_core_order_bound exp hc.pos nz (fun s hs => (primes s hs).1) ht three admissible bal
      have bound := le.2
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1
