import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

/-!
# Valuation balance for a repeated binary seed prime

At an odd seed divisor p, each base x contributing to the unitary divisor
product supplies v_p(x^(p-1)-1) + v_p(e_x) copies of p. The order detects
the contributing bases. With only exponent-one odd contributors, the
remaining multiplicity is the number of such bases plus the sum of the
valuations of their cofactors (r+1)/(2p). With no odd contributor, the
whole prime power comes from the binary seed.

It suffices in each case to bound half the order of 2 modulo p, since p
divides 2 raised to this half-order plus one.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H4
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1

/-- At an odd prime dividing a plus component, its multiplicity is the
Fermat-quotient contribution of the base plus the multiplicity of the exponent. -/
theorem plus_valuation {p x e : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hx : 1 < x) (he : 0 < e) (hd : p ∣ x^e+1) :
    padicValNat p (x^e+1) = padicValNat p (x^(p-1)-1) + padicValNat p e := by
  let _ : Fact p.Prime := ⟨hp⟩
  have pl := hp.two_le
  have pm : p-1 ≠ 0 := by omega
  have odd := hp.odd_of_ne_two h2
  have n2 : ¬ p ∣ 2 := fun h => h2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  have nx : ¬ p ∣ x := by
    intro h
    have hd' := h.trans (dvd_pow_self x he.ne')
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hd').mpr hd)
  have xf : p ∣ x^(p-1)-1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card hp (hp.coprime_iff_not_dvd.mpr nx).symm)
  have v : 1 < x^e := one_lt_pow₀ hx he.ne'
  have cle : x^e-1+1=x^e := by omega
  have split : x^(2*e)-1 = (x^e-1)*(x^e+1) := by
    rw [mul_comm 2 e,pow_mul]
    have := congrArg (fun z : ℕ => z^2) cle
    nlinarith [Nat.sub_add_cancel (show 1 ≤ (x^e)^2 by nlinarith)]
  have minus : ¬ p ∣ x^e-1 := by
    intro h
    apply n2
    have eq : x^e+1 = (x^e-1)+2 := by omega
    exact (Nat.dvd_add_iff_right h).mpr (eq ▸ hd)
  have vp : padicValNat p (x^(2*e)-1) = padicValNat p (x^e+1) := by
    rw [split,padicValNat.mul (by omega) (by positivity),
      padicValNat.eq_zero_of_not_dvd minus,zero_add]
  have npp (t : ℕ) : ¬p ∣ x^t := fun h => nx (hp.dvd_of_dvd_pow h)
  have l := padicValNat.pow_sub_pow (x := x^(2*e)) (y := 1) odd
    (one_lt_pow₀ hx (by omega)) (by rw [split]; exact dvd_mul_of_dvd_right hd _) (npp _) pm
  have r := padicValNat.pow_sub_pow (x := x^(p-1)) (y := 1) odd
    (one_lt_pow₀ hx pm) xf (npp _) (show 2*e ≠ 0 by omega)
  have prev : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  simp only [one_pow, ← pow_mul] at l r
  rw [Nat.mul_comm (2*e) (p-1),r,vp,padicValNat.eq_zero_of_not_dvd prev,
    padicValNat.mul (by decide) he.ne',padicValNat.eq_zero_of_not_dvd n2] at l
  omega

/-- A source is detected by its multiplicative order, with no exponentiation
required to modulus p². -/
theorem source_iff {p x e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    p ∣ x^e+1 ↔ orderOf (x : ZMod p) ∣ 2*e ∧ ¬orderOf (x : ZMod p) ∣ e := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  have cast : p ∣ x^e+1 ↔ (x : ZMod p)^e = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact add_eq_zero_iff_eq_neg
  rw [cast, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one, mul_comm 2 e, pow_mul]
  constructor
  · rintro h
    rw [h]
    exact ⟨by ring, ZMod.neg_one_ne_one⟩
  · rintro ⟨h,ne⟩
    exact (sq_eq_one_iff.mp h).resolve_left ne

theorem source_balance {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ 2^(padicValNat 2 n)+1) :
    let e := n.factorization
    let a := padicValNat 2 n
    let U := (n.primeFactors.erase 2).filter (fun r : ℕ =>
      orderOf (r : ZMod p) ∣ 2*e r ∧ ¬orderOf (r : ZMod p) ∣ e r)
    e p = padicValNat p (2^(p-1)-1) + padicValNat p a +
      ∑ r ∈ U, (padicValNat p (r^(p-1)-1) + padicValNat p (e r)) := by
  classical
  let e := n.factorization
  let F (r : ℕ) := 1 + r^e r
  have hpos {r} (hr : r ∈ n.primeFactors) : 0 < e r :=
    (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  have mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have eq2 : e 2 = padicValNat 2 n := Nat.factorization_def _ Nat.prime_two
  have bal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  change n.primeFactors.prod F = 2*n at bal
  have val := congrArg (fun y : ℕ => y.factorization p) bal
  rw [Nat.factorization_prod_apply (fun r _ => (by dsimp [F]; omega)),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply] at val
  have two : (2 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => h2 ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left hp.ne_one))
  have total : e p = (F 2).factorization p +
      ∑ r ∈ n.primeFactors.erase 2, (F r).factorization p := by
    rw [Finset.add_sum_erase _ (fun r => (F r).factorization p) mem]
    simpa [two,e] using val.symm
  have seed : (F 2).factorization p = padicValNat p (2^(p-1)-1) + padicValNat p (e 2) := by
    rw [Nat.factorization_def _ hp]
    dsimp only [F]
    rw [add_comm]
    exact plus_valuation hp h2 (by decide) (hpos mem) (eq2 ▸ hd)
  dsimp only
  rw [total,seed,eq2,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have rm := Finset.mem_of_mem_erase hr
  split_ifs with hs
  · rw [Nat.factorization_def _ hp]
    dsimp only [F]
    rw [add_comm]
    exact plus_valuation hp h2 (Nat.prime_of_mem_primeFactors rm).one_lt (hpos rm)
      ((source_iff hp h2).mpr hs)
  · exact Nat.factorization_eq_zero_of_not_dvd (fun d => hs ((source_iff hp h2).mp (by simpa [F,add_comm] using d)))

/-- The least binary exponent yielding minus one is half the order. -/
theorem half_order {p a : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (ha : 0 < a)
    (hd : p ∣ 2^a+1) :
    let o := orderOf (2 : ZMod p)
    a % o = o/2 ∧ p ∣ 2^(o/2)+1 := by
  let o := orderOf (2 : ZMod p)
  have phase : o ∣ 2*a ∧ ¬o ∣ a := by simpa [o] using (source_iff hp h2 (x := 2)).mp hd
  have op := Nat.pos_of_dvd_of_pos phase.1 (show 0 < 2*a by omega)
  have nz : a%o ≠ 0 := fun h => phase.2 (Nat.dvd_of_mod_eq_zero h)
  have lt := Nat.mod_lt a op
  have eq : 2*(a%o) % o = 0 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    exact Nat.mod_eq_zero_of_dvd phase.1
  obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero eq
  have t1 : t = 1 := by
    by_contra ne
    rcases Nat.eq_zero_or_pos t with rfl | pos
    · simp at ht; omega
    · have := Nat.mul_le_mul_left o (show 2 ≤ t by omega)
      omega
  have h : a%o=o/2 := by rw [t1,mul_one] at ht; omega
  refine ⟨h,?_⟩
  change p ∣ 2^(o/2)+1
  rw [← h, ← ZMod.natCast_eq_zero_iff] 
  push_cast
  rw [show (2 : ZMod p)^(a%o) = 2^a from pow_mod_orderOf _ _]
  simpa using (ZMod.natCast_eq_zero_iff _ p).mpr hd

theorem strip_seed {a p : ℕ} (hp : p.Prime) (pa : p ∣ a) (hd : p ∣ 2^a+1) :
    p ∣ 2^(a/p)+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at h
  rw [← Nat.div_mul_cancel pa, pow_mul, ZMod.pow_card] at h
  exact (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact h)

/-- The plus component of a simple odd source has an integral cofactor k.
Its congruence modulo three and its full p-part are both forced. -/
theorem simple_source {n p r q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (qs : q ∈ S) (unique : ∀ z ∈ n.primeFactors, z%3=2 → n.factorization z%2=1 → z=q)
    (hp : p.Prime) (p2 : p ≠ 2) (hr : r ∈ n.primeFactors.erase 2) (out : r ∉ S)
    (src : p ∣ r^n.factorization r+1) :
    let k := (r+1)/(2*p)
    n.factorization r = 1 ∧ r+1=2*p*k ∧ p*k ∣ n ∧ k%3=p%3 ∧
      padicValNat p (r^(p-1)-1) + padicValNat p (n.factorization r) = 1 + padicValNat p k := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r2,rm⟩ := Finset.mem_erase.mp hr
  have rp := Nat.prime_of_mem_primeFactors rm
  have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rm)
  have e1 : n.factorization r = 1 := by
    by_contra ne
    exact out ((spec r).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have hd : p ∣ r+1 := by simpa [e1] using src
  have hTwo : 2 ∣ r+1 := by
    have odd := rp.odd_of_ne_two r2
    obtain ⟨j,hj⟩ := odd
    exact ⟨j+1,by omega⟩
  have pair := ((Nat.coprime_primes Nat.prime_two hp).mpr p2.symm).mul_dvd_of_dvd_of_dvd hTwo hd
  let k := (r+1)/(2*p)
  have fac : r+1=2*p*k := (Nat.mul_div_cancel' pair).symm
  have comp : r+1 ∣ 2*n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn rm
      (by simp [e1,add_comm])
  have kd : p*k ∣ n := by
    rw [fac,mul_assoc] at comp
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp comp
  have modr : r%3=1 := by
    have n0 : r%3 ≠ 0 := by
      intro m
      have eq := ((Nat.dvd_prime rp).mp (Nat.dvd_of_mod_eq_zero m)).resolve_left (by decide : 3≠1)
      have p4 : p ∣ 2*2 := by simpa [← eq] using hd
      rcases hp.dvd_mul.mp p4 with h|h <;> exact p2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
    have n2 : r%3 ≠ 2 := by
      intro m
      exact out ((unique r rm m (by simp [e1])).symm ▸ qs)
    omega
  have mk : k%3=p%3 := by
    have m := congrArg (fun z : ℕ => z%3) fac
    change (r+1)%3 = (2*p*k)%3 at m
    rw [Nat.add_mod,modr,Nat.mul_mod (2*p) k, Nat.mul_mod 2 p] at m
    have l := Nat.mod_lt p (by decide : 0<3)
    have t := Nat.mod_lt k (by decide : 0<3)
    interval_cases p%3 <;> interval_cases k%3 <;> norm_num at *
  have kp : k ≠ 0 := by intro h; simp [h] at fac
  have vp := plus_valuation hp p2 rp.one_lt (by omega : 0 < n.factorization r) src
  rw [e1, pow_one,fac, padicValNat.mul (Nat.mul_ne_zero (by decide) hp.ne_zero) kp,
    padicValNat.mul (by decide) hp.ne_zero, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd (fun d => p2 (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left hp.ne_one))] at vp
  exact ⟨e1,fac,kd,mk,by rw [e1]; simpa using vp.symm⟩

/-- Only the seed supplies p, and p does not divide the seed exponent. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    e 3 = 1 → 8 ∣ a → 8 ≤ a →
    (a % 48 = 24 → 97 ∣ n ∧ 673 ∣ n) →
    (a % 32 = 16 → 65537 ∈ S ∧ e 65537 % 2 = 0) →
    (∃ q ∈ S, q % 3 = 2 ∧ e q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      e q % 3 ≠ 0 ∧ 5 ≤ e q ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → e q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ a + 1 → c = q ∨ c ∈ S) ∧
      (a % 16 = 8 → 257 = q ∨ 257 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ e q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ e p) →
    ∀ p ∈ S, p ∣ 2^a+1 →
    let U := (n.primeFactors.erase 2).filter (fun r : ℕ =>
      orderOf (r : ZMod p) ∣ 2*e r ∧ ¬orderOf (r : ZMod p) ∣ e r)
    U = ∅ → ¬p ∣ a → p^(e p) ∣ 2^(p-1)-1 → orderOf (2 : ZMod p) / 2 ≤ D

/-- Only the seed supplies p, and a smaller binary seed still contains p. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    e 3 = 1 → 8 ∣ a → 8 ≤ a →
    (a % 48 = 24 → 97 ∣ n ∧ 673 ∣ n) →
    (a % 32 = 16 → 65537 ∈ S ∧ e 65537 % 2 = 0) →
    (∃ q ∈ S, q % 3 = 2 ∧ e q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      e q % 3 ≠ 0 ∧ 5 ≤ e q ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → e q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ a + 1 → c = q ∨ c ∈ S) ∧
      (a % 16 = 8 → 257 = q ∨ 257 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ e q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ e p) →
    ∀ p ∈ S, p ∣ 2^a+1 →
    let U := (n.primeFactors.erase 2).filter (fun r : ℕ =>
      orderOf (r : ZMod p) ∣ 2*e r ∧ ¬orderOf (r : ZMod p) ∣ e r)
    U = ∅ → p ∣ a → p ∣ 2^(a/p)+1 →
    e p = padicValNat p (2^(p-1)-1) + padicValNat p a → orderOf (2 : ZMod p) / 2 ≤ D

/-- An odd prime of multiplicity at least two also supplies p. -/
def H3 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    e 3 = 1 → 8 ∣ a → 8 ≤ a →
    (a % 48 = 24 → 97 ∣ n ∧ 673 ∣ n) →
    (a % 32 = 16 → 65537 ∈ S ∧ e 65537 % 2 = 0) →
    (∃ q ∈ S, q % 3 = 2 ∧ e q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      e q % 3 ≠ 0 ∧ 5 ≤ e q ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → e q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ a + 1 → c = q ∨ c ∈ S) ∧
      (a % 16 = 8 → 257 = q ∨ 257 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ e q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ e p) →
    ∀ p ∈ S, p ∣ 2^a+1 →
    let U := (n.primeFactors.erase 2).filter (fun r : ℕ =>
      orderOf (r : ZMod p) ∣ 2*e r ∧ ¬orderOf (r : ZMod p) ∣ e r)
    (∃ r ∈ U, r ∈ S) →
    e p = padicValNat p (2^(p-1)-1) + padicValNat p a +
      ∑ r ∈ U, (padicValNat p (r^(p-1)-1) + padicValNat p (e r)) →
    orderOf (2 : ZMod p) / 2 ≤ D

/-- All odd contributors are simple, with their excess multiplicities recorded by their cofactors. -/
def H4 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    e 3 = 1 → 8 ∣ a → 8 ≤ a →
    (a % 48 = 24 → 97 ∣ n ∧ 673 ∣ n) →
    (a % 32 = 16 → 65537 ∈ S ∧ e 65537 % 2 = 0) →
    (∃ q ∈ S, q % 3 = 2 ∧ e q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      e q % 3 ≠ 0 ∧ 5 ≤ e q ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → e q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ a + 1 → c = q ∨ c ∈ S) ∧
      (a % 16 = 8 → 257 = q ∨ 257 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ e q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ e p) →
    ∀ p ∈ S, p ∣ 2^a+1 →
    let U := (n.primeFactors.erase 2).filter (fun r : ℕ =>
      orderOf (r : ZMod p) ∣ 2*e r ∧ ¬orderOf (r : ZMod p) ∣ e r)
    U.Nonempty → (∀ r ∈ U, r ∉ S) →
    (∀ r ∈ U, let k := (r+1)/(2*p)
      e r = 1 ∧ r+1=2*p*k ∧ p*k ∣ n ∧ k%3=p%3) →
    e p = padicValNat p (2^(p-1)-1) + padicValNat p a +
      U.card + ∑ r ∈ U, padicValNat p ((r+1)/(2*p)) → orderOf (2 : ZMod p) / 2 ≤ D

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
  classical
  rintro ⟨D₁,h₁⟩ ⟨D₂,h₂⟩ ⟨D₃,h₃⟩ ⟨D₄,h₄⟩
  let D := max (max D₁ D₂) (max D₃ D₄)
  refine ⟨2^D+1,?_⟩
  intro n hn S spec card bad three eight large cls48 cls32 special incoming p ps seed
  let a := padicValNat 2 n
  let e := n.factorization
  let U := (n.primeFactors.erase 2).filter (fun r : ℕ =>
    orderOf (r : ZMod p) ∣ 2*e r ∧ ¬orderOf (r : ZMod p) ∣ e r)
  obtain ⟨hp,p2,_⟩ := (spec p).mp ps
  have bal := source_balance hn hp p2 seed
  change e p = padicValNat p (2^(p-1)-1) + padicValNat p a +
    ∑ r ∈ U, (padicValNat p (r^(p-1)-1) + padicValNat p (e r)) at bal
  have short : orderOf (2 : ZMod p)/2 ≤ D := by
    dsimp only [D]
    by_cases empty : U = ∅
    · simp only [empty,Finset.sum_empty,add_zero] at bal
      by_cases pa : p ∣ a
      · have bound := h₂ n hn S spec card bad three eight large cls48 cls32 special incoming
          p ps seed empty pa (strip_seed hp pa seed) bal
        omega
      · have vf : e p = padicValNat p (2^(p-1)-1) := by
          simpa [padicValNat.eq_zero_of_not_dvd pa] using bal
        have div : p^(e p) ∣ 2^(p-1)-1 := by
          apply (padicValNat_dvd_iff_le_of_ne_one hp.ne_one _).mpr vf.le
          have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (show p-1 ≠ 0 by have := hp.two_le; omega)
          omega
        have bound := h₁ n hn S spec card bad three eight large cls48 cls32 special incoming
          p ps seed empty pa div
        omega
    · by_cases mixed : ∃ r ∈ U, r ∈ S
      · have bound := h₃ n hn S spec card bad three eight large cls48 cls32 special incoming
          p ps seed mixed bal
        omega
      · have out : ∀ r ∈ U, r ∉ S := by simpa using mixed
        have saved := special
        obtain ⟨q,qs,_,_,_,_,_,unique,_⟩ := saved
        have row (r : ℕ) (hr : r ∈ U) := simple_source hn spec qs unique hp p2
          (Finset.mem_filter.mp hr).1 (out r hr) ((source_iff hp p2).mpr (Finset.mem_filter.mp hr).2)
        have weights : (∑ r ∈ U, (padicValNat p (r^(p-1)-1) + padicValNat p (e r))) =
            ∑ r ∈ U, (1 + padicValNat p ((r+1)/(2*p))) :=
          Finset.sum_congr rfl fun r hr => (row r hr).2.2.2.2
        rw [weights,Finset.sum_add_distrib] at bal
        simp only [Finset.sum_const,smul_eq_mul,mul_one] at bal
        have bound := h₄ n hn S spec card bad three eight large cls48 cls32
          special
          incoming p ps seed (Finset.nonempty_iff_ne_empty.mpr empty) out
          (fun r hr => ⟨(row r hr).1,(row r hr).2.1,(row r hr).2.2.1,(row r hr).2.2.2.1⟩)
          (by simpa [Nat.add_assoc] using bal)
        omega
  exact (Nat.le_of_dvd (by positivity) (half_order hp p2 (by omega) seed).2).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) short) 1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
