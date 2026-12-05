import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1

/-! # Excluding a common factor of three in the asymmetric A056777 step

Write v for the odd part of the second endpoint. The remaining cases have
v = r^(2j) s^d, with both r and s different from 3. The product defect
x^2 - sigma(x) phi(x) supplies the quantitative condition in each step.
The four-divisible and pure-power cases are excluded as part of the proof.

The qualitative two-adic classification was proposed by @galkatz373 in
PR #118303. This file proves its needed arithmetic directly from the merged
parent and adds the exclusion of every common factor 3 and the size bound.
-/

open Finset ArithmeticFunction OeisA56777

open scoped ArithmeticFunction.sigma

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2

/-- The exactly twice-odd case, with n = 2u and second odd part u + 6. -/

def H1 : Prop :=
  ∀ u r s j d : ℕ, Odd u → ¬3 ∣ u →
    r.Prime → s.Prime → r ≠ s → 7 ≤ r → 11 ≤ s → r%4 = 3 → s%8 = 3 → 1 ≤ j → d%4 = 1 →
    u+6 = r^(2*j)*s^d → (u+6).totient = u.totient+12 → σ 1 (u+6) = σ 1 u+4 →
    3 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card →
    (∀ B J : ℕ, B^3 ≤ u → J ≤ r^(2*j+1) → J ≤ s^(d+1) →
      J*(B*u) ≤ 2*(u+6)^2+7*J*(u+6)) → False

/-- The odd case, with second endpoint u + 12. -/

def H2 : Prop :=
  ∀ u r s j d : ℕ, Odd u → ¬3 ∣ u →
    r.Prime → s.Prime → r ≠ s → 7 ≤ r → 11 ≤ s → r%4 = 3 → s%8 = 3 → 1 ≤ j → d%4 = 1 →
    u+12 = r^(2*j)*s^d → (u+12).totient = u.totient+12 → σ 1 (u+12) = σ 1 u+12 →
    3 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card →
    (∀ B J : ℕ, B^3 ≤ u → J ≤ r^(2*j+1) → J ≤ s^(d+1) →
      J*(B*u) ≤ 2*(u+12)^2+J*(u+12)) → False

theorem right_moduli {n : ℕ} (hn : n ≠ 0)
    (three : 3 ≤ (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card)
    (phi : (n+12).totient = n.totient+12) (sig : σ 1 (n+12) = σ 1 n+12) :
    (n+12).totient%8 = 4 ∧ σ 1 (n+12)%8 = 4 := by
  let S := n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)
  let f := fun p => p^(n.factorization p-1)*(p-1)
  have t : 2^S.card ∣ ∏ p ∈ S, f p := by
    rw [← prod_const]
    apply prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨mem,ne,_⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors mem
    have odd := pp.eq_two_or_odd.resolve_left ne
    have := pp.two_le
    exact dvd_mul_of_dvd_right (show 2 ∣ p-1 by omega) _
  have ph8 : 8 ∣ n.totient := by
    rw [Nat.totient_eq_prod_factorization hn]
    exact dvd_trans (pow_dvd_pow 2 three) (dvd_trans t (prod_dvd_prod_of_subset S n.primeFactors f (filter_subset _ _)))
  have sig8 : 8 ∣ σ 1 n := dvd_trans (pow_dvd_pow 2 three)
    (OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1.A056777Squarefree.two_pow_card_odd_exponents_dvd_sigma hn)
  omega

private theorem odd_single {w : ℕ} (odd : Odd w) (no : ¬4 ∣ w.totient) :
    w = 1 ∨ ∃ q l : ℕ, q.Prime ∧ w = q^(l+1) := by
  induction w using Nat.recOnPrimeCoprime with
  | zero => simp at odd
  | prime_pow q k pq =>
    cases k with
    | zero => simp
    | succ k => exact Or.inr ⟨q,k,pq,rfl⟩
  | coprime a b ha hb co _ _ =>
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp odd
    have a3 : 2 < a := by have := Nat.odd_iff.mp oa; omega
    have b3 : 2 < b := by have := Nat.odd_iff.mp ob; omega
    have ea := (Nat.totient_even a3).two_dvd
    have eb := (Nat.totient_even b3).two_dvd
    exact (no (Nat.totient_mul co ▸ mul_dvd_mul ea eb)).elim

private theorem coprime_twelve {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (p3 : p ≠ 3) : Nat.Coprime 12 p :=
  (((Nat.coprime_primes Nat.prime_two pp).mpr p2.symm).pow_left 2).mul_left
    ((Nat.coprime_primes Nat.prime_three pp).mpr p3.symm)

private theorem phi_mul_cap (b : ℕ) : ∀ m : ℕ, (m*b).totient ≤ m.totient*b := by
  induction b using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    intro m
    rw [Nat.mul_comm m p]
    by_cases d : p ∣ m
    · rw [Nat.totient_mul_of_prime_of_dvd hp d,Nat.mul_comm]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp d,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  | mul a b ha hb =>
    intro m
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact (hb _).trans (Nat.mul_le_mul_right b (ha _))

private theorem twelve_phi {m : ℕ} (hm : 12 ∣ m) (pos : 0 < m) (ph : m.totient%8 = 4) :
    3*m.totient = m := by
  have fac : m.primeFactors={2,3} := by
    ext q
    constructor
    · intro h
      simp only [mem_insert,mem_singleton]
      by_contra! bad
      have pq := Nat.prime_of_mem_primeFactors h
      have co := coprime_twelve pq bad.1 bad.2
      have d := co.mul_dvd_of_dvd_of_dvd hm (Nat.dvd_of_mem_primeFactors h)
      have odd := pq.eq_two_or_odd.resolve_left bad.1
      have d2 : 2 ∣ q-1 := by have := pq.two_le; omega
      have e8 : 8 ∣ (12*q).totient := by
        rw [Nat.totient_mul co,Nat.totient_prime pq,show Nat.totient 12 = 4 by decide]
        exact mul_dvd_mul (dvd_refl 4) d2
      have := e8.trans (Nat.totient_dvd_of_dvd d)
      omega
    · intro h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_trans (by decide : 2 ∣ 12) hm,pos.ne'⟩
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,dvd_trans (by decide : 3 ∣ 12) hm,pos.ne'⟩
  have h := Nat.totient_mul_prod_primeFactors m
  rw [fac] at h
  norm_num at h
  omega

private theorem no_twelve {n : ℕ} (d12 : 12 ∣ n) (pos : 0 < n) (ph : (n+12).totient%8 = 4)
    (jump : (n+12).totient = n.totient+12)
    (three : 3 ≤ (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card) : False := by
  let S := n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)
  change 3 ≤ S.card at three
  have two : 1 < (S.erase 3).card := by
    by_cases h : 3 ∈ S
    · have := card_erase_add_one h; omega
    · rw [erase_eq_of_notMem h]; omega
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp two
  have get (r : ℕ) (hr : r ∈ S.erase 3) : r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ∣ n := by
    obtain ⟨r3,h⟩ := mem_erase.mp hr
    obtain ⟨mem,r2,_⟩ := mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors mem,r2,r3,Nat.dvd_of_mem_primeFactors mem⟩
  obtain ⟨pp,p2,p3,pd⟩ := get p hp
  obtain ⟨pq,q2,q3,qd⟩ := get q hq
  have cp := coprime_twelve pp p2 p3
  have cq := (coprime_twelve pq q2 q3).mul_left ((Nat.coprime_primes pp pq).mpr ne)
  have dp := cp.mul_dvd_of_dvd_of_dvd d12 pd
  obtain ⟨x,sx⟩ := cq.mul_dvd_of_dvd_of_dvd dp qd
  have sh : n = 12*p*(q*x) := by rw [sx]; ring
  have upper := phi_mul_cap (q*x) (12*p)
  rw [← sh,Nat.totient_mul cp,show Nat.totient 12 = 4 by decide,Nat.totient_prime pp] at upper
  have exactm := twelve_phi (m:=n+12) (by omega) (by omega) ph
  have px : 0 < x := by
    by_contra! no
    have x0 : x = 0 := by omega
    rw [x0,mul_zero] at sx
    omega
  have q5 : 3 ≤ q := by have := pq.two_le; omega
  have qx : 3 ≤ q*x := by simpa using Nat.mul_le_mul q5 (show 1 ≤ x from px)
  have pred : p-1+1 = p := by have := pp.two_le; omega
  nlinarith only [exactm,jump,upper,sh,qx,congrArg (fun t : ℕ => t*(q*x)) pred]

private theorem sigma_add_phi (w : ℕ) : 2*w ≤ σ 1 w+w.totient := by
  by_cases hz : w = 0
  · simp [hz]
  have mem : w ∈ w.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hz⟩
  have a := Finset.sum_erase_add _ (fun d : ℕ => d) mem
  have b := Finset.sum_erase_add _ Nat.totient mem
  have c : ∑ d ∈ w.divisors.erase w, d.totient ≤ ∑ d ∈ w.divisors.erase w, d :=
    sum_le_sum fun d _ => Nat.totient_le d
  rw [Nat.sum_totient] at b
  rw [sigma_one_apply]
  omega

/-- Weighting the totient and divisor sum at a multiple of 8. -/

private theorem eight_weight {n : ℕ} (hn : n ≠ 0) (eight : 8 ∣ n) :
    15*n ≤ 4*σ 1 n+15*n.totient := by
  have e := (Nat.prime_two.pow_dvd_iff_le_factorization hn (k:=3)).mp eight
  obtain ⟨k,hk⟩ : ∃ k,n.factorization 2 = k+3 := ⟨n.factorization 2-3,by omega⟩
  let a := 2^(k+3)
  let w := n/a
  have split : a*w = n := by simpa [a,w,← hk] using Nat.ordProj_mul_ordCompl_eq_self n 2
  have co : a.Coprime w := by
    simpa [a,w,← hk] using (Nat.coprime_ordCompl Nat.prime_two hn).pow_left (n.factorization 2)
  have sa : 15*2^k ≤ σ 1 a := by
    dsimp [a]; rw [sigma_one_apply_prime_pow Nat.prime_two,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
    simp only [pow_succ]
    nlinarith only [Nat.zero_le (∑ i ∈ range k, 2^i)]
  have pa : a.totient = 4*2^k := by
    dsimp [a]; rw [Nat.totient_prime_pow_succ Nat.prime_two]; simp only [pow_succ]; ring
  rw [← split,isMultiplicative_sigma.map_mul_of_coprime co,Nat.totient_mul co,pa]
  have aw : a = 8*2^k := by dsimp [a]; simp only [pow_succ]; ring
  rw [aw] at sa ⊢
  nlinarith only [Nat.mul_le_mul_right (σ 1 w) sa,Nat.mul_le_mul_left (2^k) (sigma_add_phi w)]

private theorem sigma_geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p^e) * (p-1) + 1 = p^e*p := by
  have j := geom_sum_mul_add (p-1) (e+1)
  have h : p-1+1 = p := by have := hp.two_le; omega
  simpa only [h, ← sigma_one_apply_prime_pow hp, pow_succ] using j

private theorem sigma_upper {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (e : ℕ) :
    4 * σ 1 (p^e) ≤ 5*p^e := by
  have ge : p^e ≤ σ 1 (p^e) := by
    rw [sigma_one_apply_prime_pow hp,Finset.sum_range_succ]
    omega
  have eq := sigma_geom hp e
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ge
  have h : 4 ≤ p-1 := by omega
  have hp1 : p-1+1 = p := by omega
  nlinarith only [eq,ht,Nat.mul_le_mul_left t h,congrArg (fun x : ℕ => p^e*x) hp1,
    congrArg (fun x : ℕ => x*(p-1)) ht]

private theorem five_weight {q : ℕ} (pq : q.Prime) (q5 : 5 ≤ q) (k : ℕ) :
    28*σ 1 (q^(k+1))+30*(q^(k+1)).totient ≤ 60*q^(k+1) := by
  have sp : σ 1 (q^(k+1)) = σ 1 (q^k)+q^(k+1) := by
    rw [sigma_one_apply_prime_pow pq,sum_range_succ,←sigma_one_apply_prime_pow pq]
  rw [sp,Nat.totient_prime_pow_succ pq,pow_succ]
  have pred : q-1+1 = q := by omega
  nlinarith only [sigma_upper pq q5 k, Nat.mul_le_mul_left (q^k) q5,
    congrArg (fun x : ℕ => q^k*x) pred]

private theorem no_four {n : ℕ} (hn : 0 < n) (d4 : 4 ∣ n)
    (three : 3 ≤ (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card)
    (right : 1 ≤ ((n+12).primeFactors.filter fun p => p ≠ 2 ∧ Odd ((n+12).factorization p)).card)
    (phi : (n+12).totient = n.totient+12) (sig : σ 1 (n+12) = σ 1 n+12) : False := by
  have ⟨pm,_⟩ := right_moduli hn.ne' three phi sig
  obtain ⟨p,mem⟩ := Finset.card_pos.mp right
  obtain ⟨hp,ne,_⟩ := mem_filter.mp mem
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have n8 : ¬8 ∣ n+12 := by
    intro d
    have co : Nat.Coprime 8 p := ((Nat.coprime_primes Nat.prime_two pp).mpr ne.symm).pow_left 3
    have cd := co.mul_dvd_of_dvd_of_dvd d pd
    have ev : 2 ∣ p-1 := by have := pp.eq_two_or_odd.resolve_left ne; have := pp.two_le; omega
    have x : 8 ∣ (8*p).totient := by
      rw [Nat.totient_mul co,show Nat.totient 8 = 4 by decide,Nat.totient_prime pp]
      exact mul_dvd_mul (dvd_refl 4) ev
    have := x.trans (Nat.totient_dvd_of_dvd cd)
    omega
  let v := (n+12)/4
  have sh : 4*v = n+12 := by dsimp [v]; omega
  have ov : Odd v := by rw [Nat.odd_iff]; dsimp [v]; omega
  have co : Nat.Coprime 4 v := ov.coprime_two_left.pow_left 2
  have pf : (n+12).totient = 2*v.totient := by rw [← sh,Nat.totient_mul co]; rfl
  have sf : σ 1 (n+12) = 7*σ 1 v := by rw [← sh,isMultiplicative_sigma.map_mul_of_coprime co]; rfl
  have no4 : ¬4 ∣ v.totient := by omega
  rcases odd_single ov no4 with v1|⟨q,k,pq,pow⟩
  · rw [v1] at sh; omega
  have dq : q ∣ v := pow ▸ dvd_pow_self _ (by omega)
  have oq := Nat.odd_iff.mp (ov.of_dvd_nat dq)
  by_cases q3 : q = 3
  · subst q
    have d12 : 12 ∣ n := by omega
    exact no_twelve d12 hn pm phi three
  · have q5 : 5 ≤ q := by have := pq.two_le; omega
    have eight : 8 ∣ n := by omega
    have wt := eight_weight hn.ne' eight
    have up := five_weight pq q5 k
    rw [← pow] at up
    omega

private theorem odd_shape_at_three {v : ℕ} (odd : Odd v) (dvd : 3 ∣ v)
    (phi : v.totient%8 = 4) (sig : σ 1 v%8 = 4) :
    (∃ q k l : ℕ, q.Prime ∧ 7 ≤ q ∧ 1 ≤ k ∧ v = 3^(k+1)*q^(l+1)) ∨
    (∃ q j : ℕ, q.Prime ∧ 7 ≤ q ∧ 1 ≤ j ∧ v = q^(2*j)*3) := by
  have hn := odd.pos.ne'
  have ep := Nat.prime_three.factorization_pos_of_dvd hn dvd
  obtain ⟨k,hk⟩ : ∃ k,v.factorization 3 = k+1 := ⟨v.factorization 3-1,by omega⟩
  let a := 3^(k+1)
  let w := v/a
  have split : a*w = v := by simpa [a,w,← hk] using Nat.ordProj_mul_ordCompl_eq_self v 3
  have cp : Nat.Coprime 3 w := by simpa [w,a,← hk] using Nat.coprime_ordCompl Nat.prime_three hn
  have co : a.Coprime w := cp.pow_left _
  have ow : Odd w := odd.of_dvd_nat ⟨a,by rw [← split,Nat.mul_comm]⟩
  have ph : v.totient = 3^k*2*w.totient := by
    rw [← split,Nat.totient_mul co]; dsimp [a]; rw [Nat.totient_prime_pow_succ Nat.prime_three]
  have no : ¬4 ∣ w.totient := by
    intro h
    have hv : 8 ∣ v.totient := by
      rw [ph,Nat.mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl 2) h) _
    omega
  rcases odd_single ow no with one|⟨q,l,pq,wp⟩
  · rw [one,Nat.totient_one,mul_one] at ph
    obtain ⟨t,ht⟩ := (show Odd (3^k) from (by decide : Odd 3).pow)
    omega
  have dq : q ∣ w := wp ▸ dvd_pow_self _ (by omega)
  have qodd := Nat.odd_iff.mp (ow.of_dvd_nat dq)
  have q3 : q ≠ 3 := by rintro rfl; exact Nat.prime_three.coprime_iff_not_dvd.mp cp dq
  have q5 : q ≠ 5 := by
    rintro rfl
    apply no
    rw [wp,Nat.totient_prime_pow_succ pq]
    exact dvd_mul_left _ _
  have q7 : 7 ≤ q := by have := pq.two_le; omega
  have sh : v = 3^(k+1)*q^(l+1) := by rw [← split,wp]
  by_cases z : k = 0
  · subst k
    have sg : σ 1 v = 4*σ 1 w := by rw [← split,isMultiplicative_sigma.map_mul_of_coprime co,show σ 1 a = 4 by decide]
    have par := OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1.A056777Parity.geom_odd_mod_two qodd (l+1+1)
    rw [wp,sigma_one_apply_prime_pow pq] at sg
    have ev : l+1 = 2*((l+1)/2) := by omega
    exact Or.inr ⟨q,(l+1)/2,pq,q7,by omega,by rw [← ev]; simpa [Nat.mul_comm] using sh⟩
  · exact Or.inl ⟨q,k,l,pq,q7,by omega,sh⟩

/-- The product defect on a prime power is exactly the previous power. -/

private theorem power_identity {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p^(k+1)) * (p^(k+1)).totient + p^k = (p^(k+1))^2 := by
  rw [Nat.totient_prime_pow_succ hp]
  have eq := congrArg (fun x : ℕ => x*p^k) (sigma_geom hp (k+1))
  try dsimp only at eq
  simp only [pow_succ] at eq ⊢
  nlinarith only [eq]

private theorem loss_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : ((p^(k+1))^2 - σ 1 (p^(k+1)) * Nat.totient (p^(k+1))) = p^k := by
  have := power_identity hp k
  omega

private theorem product_bound (u : ℕ) : σ 1 u * u.totient ≤ u^2 := by
  induction u using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    cases e with
    | zero => simp
    | succ k => have := power_identity hp k; omega
  | coprime a b _ _ hc ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc]
    calc
      _ = (σ 1 a*a.totient)*(σ 1 b*b.totient) := by ring
      _ ≤ a^2*b^2 := Nat.mul_le_mul ha hb
      _ = _ := by ring

private theorem loss_eq (n : ℕ) : σ 1 n*n.totient+(n^2 - σ 1 n * Nat.totient n) = n^2 := by
  have := product_bound n
  omega

private theorem loss_mul {a b : ℕ} (co : a.Coprime b) :
    ((a*b)^2 - σ 1 (a*b) * Nat.totient (a*b)) = (a^2 - σ 1 a * Nat.totient a)*b^2 + (σ 1 a*a.totient)*(b^2 - σ 1 b * Nat.totient b) := by
  have z := loss_eq (a*b)
  nth_rw 1 [isMultiplicative_sigma.map_mul_of_coprime co] at z
  nth_rw 1 [Nat.totient_mul co] at z
  have x := congrArg (fun t : ℕ => t*b^2) (loss_eq a)
  have y := congrArg (fun t : ℕ => (σ 1 a*a.totient)*t) (loss_eq b)
  nlinarith only [x,y,z]

private theorem loss_mul_le {a b : ℕ} (co : a.Coprime b) :
    ((a*b)^2 - σ 1 (a*b) * Nat.totient (a*b)) ≤ (a^2 - σ 1 a * Nat.totient a)*b^2 + a^2*(b^2 - σ 1 b * Nat.totient b) := by
  rw [loss_mul co]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right ((b^2 - σ 1 b * Nat.totient b)) (product_bound a)) _

private theorem nine_bounds {q k l : ℕ} (hq : q.Prime) (q7 : 7 ≤ q) (k1 : 1 ≤ k) :
    let v := 3^(k+1)*q^(l+1)
    16*(v^2 - σ 1 v * Nat.totient v) ≤ v^2 ∧ σ 1 v ≤ 2*v := by
  dsimp only
  let a := 3^(k+1)
  let b := q^(l+1)
  have hne : 3 ≠ q := by omega
  have co : a.Coprime b :=
    ((Nat.coprime_primes Nat.prime_three hq).mpr hne).pow_left _ |>.pow_right _
  have da : (a^2 - σ 1 a * Nat.totient a) = 3^k := loss_pp Nat.prime_three k
  have db : (b^2 - σ 1 b * Nat.totient b) = q^l := loss_pp hq l
  have low3 : 3 ≤ 3^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) k1
  have pa : 27*(a^2 - σ 1 a * Nat.totient a) ≤ a^2 := by
    rw [da]; dsimp [a]; rw [pow_succ 3 k]
    nlinarith only [Nat.mul_le_mul_right (3^k) low3]
  have lowq : 1 ≤ q^l := Nat.one_le_pow _ _ hq.pos
  have pb : 49*(b^2 - σ 1 b * Nat.totient b) ≤ b^2 := by
    rw [db]; dsimp [b]; rw [pow_succ q l]
    have j : 49 ≤ q*q := by nlinarith only [Nat.mul_le_mul q7 q7]
    have t := Nat.mul_le_mul j lowq
    nlinarith only [Nat.mul_le_mul_right (q^l) t]
  have z := loss_mul_le co
  constructor
  · change 16*((a*b)^2 - σ 1 (a*b) * Nat.totient (a*b)) ≤ (a*b)^2
    nlinarith only [Nat.mul_le_mul_right (b^2) pa,Nat.mul_le_mul_left (a^2) pb,z]
  · change σ 1 (a*b) ≤ 2*(a*b)
    rw [isMultiplicative_sigma.map_mul_of_coprime co]
    have sa : 2*σ 1 a ≤ 3*a := by
      have z := sigma_geom Nat.prime_three (k+1)
      change σ 1 a*2+1 = a*3 at z
      omega
    have sb : 4*σ 1 b ≤ 5*b := sigma_upper hq (by omega) (l+1)
    have z := Nat.mul_le_mul sa sb
    nlinarith only [z]

private theorem common_three {u : ℕ} (hu : u%3 = 0) (hn : u%9 ≠ 0) :
    u^2 ≤ 9*(u^2 - σ 1 u * Nat.totient u) := by
  let w := u/3
  have s : 3*w = u := by dsimp [w]; omega
  have nw : ¬3 ∣ w := by dsimp [w]; omega
  have co := Nat.prime_three.coprime_iff_not_dvd.mpr nw
  have h := loss_mul co
  have l : (3^2 - σ 1 3 * Nat.totient 3) = 1 := by decide
  rw [l] at h
  rw [← s]
  nlinarith only [h, Nat.zero_le ((σ 1 3*Nat.totient 3)*(w^2 - σ 1 w * Nat.totient w))]

private theorem nine_large {u h s v : ℕ} (hu : 729 ≤ u) (shape : u+h = v) (nine : v%9 = 0)
    (steps : (h = 12 ∧ s = 12) ∨ (h = 6 ∧ s = 4))
    (phi : v.totient = u.totient+12) (sig : σ 1 v = σ 1 u+s)
    (up : 16*(v^2 - σ 1 v * Nat.totient v) ≤ v^2) (sv : σ 1 v ≤ 2*v) : False := by
  have div3 : u%3 = 0 := by rcases steps with a|a <;> omega
  have ndiv9 : u%9 ≠ 0 := by rcases steps with a|a <;> omega
  have lo := common_three div3 ndiv9
  have eu := loss_eq u
  have ev := loss_eq v
  nth_rw 1 [phi] at ev
  nth_rw 1 [sig] at ev
  have tot := Nat.totient_le u
  have big := Nat.mul_le_mul_left u hu
  subst v
  rcases steps with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    nlinarith only [lo,up,sv,sig,tot,hu,big,eu,ev]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem small_nine_twelve : ∀ i : Fin 40, let u := 18*i.val+15
    ¬ ((u+12).totient = u.totient+12 ∧ σ 1 (u+12) = σ 1 u+12) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem small_nine_six : ∀ i : Fin 41, let u := 18*i.val+3
    ¬ ((u+6).totient = u.totient+12 ∧ σ 1 (u+6) = σ 1 u+4) := by
  decide +kernel

private theorem nine_small {u h s : ℕ} (small : u < 729) (odd : Odd u) (nine : (u+h)%9 = 0)
    (steps : (h = 12 ∧ s = 12) ∨ (h = 6 ∧ s = 4))
    (phi : (u+h).totient = u.totient+12) (sig : σ 1 (u+h) = σ 1 u+s) : False := by
  obtain ⟨j,hj⟩ := odd
  rcases steps with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · let i : Fin 40 := ⟨u/18,by omega⟩
    have eq : 18*i.val+15 = u := by dsimp [i]; omega
    have no := small_nine_twelve i
    dsimp only at no
    rw [eq] at no
    exact no ⟨phi,sig⟩
  · let i : Fin 41 := ⟨u/18,by omega⟩
    have eq : 18*i.val+3 = u := by dsimp [i]; omega
    have no := small_nine_six i
    dsimp only at no
    rw [eq] at no
    exact no ⟨phi,sig⟩

/-- When 9 divides the right odd part, 3 divides the left part exactly once. -/

private theorem nine_exclude {u h s q k l : ℕ} (odd : Odd u) (hq : q.Prime) (q7 : 7 ≤ q)
    (k1 : 1 ≤ k) (shape : u+h = 3^(k+1)*q^(l+1))
    (steps : (h = 12 ∧ s = 12) ∨ (h = 6 ∧ s = 4))
    (phi : (u+h).totient = u.totient+12) (sig : σ 1 (u+h) = σ 1 u+s) : False := by
  have div : 9 ∣ u+h := by
    rw [shape]
    exact dvd_mul_of_dvd_left (show 3^2 ∣ 3^(k+1) from pow_dvd_pow _ (by omega)) _
  have nine := Nat.mod_eq_zero_of_dvd div
  by_cases large : 729 ≤ u
  · have ⟨a,b⟩ := nine_bounds hq q7 k1 (l:=l)
    rw [← shape] at a b
    exact nine_large large rfl nine steps phi sig a b
  · exact nine_small (by omega) odd nine steps phi sig

/-- Weighting the totient and divisor sum at a multiple of 9. -/

private theorem nine_weight {u : ℕ} (hu : u ≠ 0) (nine : 9 ∣ u) :
    52*u ≤ 18*σ 1 u+39*u.totient := by
  have e := (Nat.prime_three.pow_dvd_iff_le_factorization hu (k:=2)).mp nine
  obtain ⟨k,hk⟩ : ∃ k, u.factorization 3 = k+2 := ⟨u.factorization 3-2,by omega⟩
  let a := 3^(k+2)
  let w := u/a
  have shape : a*w = u := by simpa [a,w,← hk] using Nat.ordProj_mul_ordCompl_eq_self u 3
  have co : a.Coprime w := by
    simpa [a,w,← hk] using (Nat.coprime_ordCompl Nat.prime_three hu).pow_left (u.factorization 3)
  have sa : 13*3^k ≤ σ 1 a := by
    dsimp [a]; rw [sigma_one_apply_prime_pow Nat.prime_three,
      sum_range_succ,sum_range_succ,sum_range_succ]
    simp only [pow_succ]
    nlinarith only [Nat.zero_le (∑ i ∈ Finset.range k, 3^i)]
  have phia : a.totient = 6*3^k := by
    dsimp [a]; rw [Nat.totient_prime_pow_succ Nat.prime_three, pow_succ 3 k]
    omega
  rw [← shape,isMultiplicative_sigma.map_mul_of_coprime co,Nat.totient_mul co,phia]
  have aw : a = 9*3^k := by dsimp [a]; simp only [pow_succ]; ring
  rw [aw] at sa ⊢
  nlinarith only [Nat.mul_le_mul_right (σ 1 w) sa,
    Nat.mul_le_mul_left (3^k) (sigma_add_phi w)]

private theorem seven_weight {r : ℕ} (pr : r.Prime) (r7 : 7 ≤ r) (k : ℕ) :
    6*σ 1 (r^(k+1))+7*(r^(k+1)).totient ≤ 13*r^(k+1) := by
  have sz : 6*σ 1 (r^k) ≤ 7*r^k := by
    have ge : r^k ≤ σ 1 (r^k) := by rw [sigma_one_apply_prime_pow pr,sum_range_succ]; omega
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ge
    have h : 6 ≤ r-1 := by omega
    have rr : r-1+1 = r := by omega
    nlinarith only [sigma_geom pr k,ht,Nat.mul_le_mul_left t h,
      congrArg (fun x : ℕ => r^k*x) rr,congrArg (fun x : ℕ => x*(r-1)) ht]
  have sp : σ 1 (r^(k+1)) = σ 1 (r^k)+r^(k+1) := by
    rw [sigma_one_apply_prime_pow pr,sum_range_succ,← sigma_one_apply_prime_pow pr]
  rw [sp,Nat.totient_prime_pow_succ pr,pow_succ]
  have h : r-1+1 = r := by omega
  nlinarith only [sz,congrArg (fun x : ℕ => r^k*x) h]

/-- Exclude the odd case with right endpoint three times a prime square power. -/

private theorem odd_three {u r j : ℕ} (pr : r.Prime) (r7 : 7 ≤ r) (j1 : 1 ≤ j)
    (shape : u+12 = r^(2*j)*3) (phi : (u+12).totient = u.totient+12)
    (sig : σ 1 (u+12) = σ 1 u+12) : False := by
  have nr : ¬3 ∣ r := by
    intro h; have t := pr.eq_one_or_self_of_dvd 3 h; omega
  have mod1 : r^(2*j)%3 = 1 := by
    have x : r^2%3 = 1 := by
      rw [Nat.pow_mod]
      have h : r%3 = 1 ∨ r%3 = 2 := by omega
      rcases h with h|h <;> rw [h] <;> decide
    rw [pow_mul,Nat.pow_mod,x,one_pow]; decide
  have nine : 9 ∣ u := by omega
  have big : 49 ≤ r^(2*j) := by
    exact (Nat.pow_le_pow_left r7 2).trans (Nat.pow_le_pow_right pr.pos (by omega))
  have wg := nine_weight (u:=u) (by omega) nine
  obtain ⟨k,hk⟩ : ∃ k, 2*j = k+1 := ⟨2*j-1,by omega⟩
  rw [hk] at shape
  have co : (r^(k+1)).Coprime 3 :=
    ((Nat.coprime_primes pr Nat.prime_three).mpr (by omega)).pow_left _
  rw [shape,isMultiplicative_sigma.map_mul_of_coprime co,show σ 1 3 = 4 by decide] at sig
  rw [shape,Nat.totient_mul co,show Nat.totient 3 = 2 by decide] at phi
  have w := seven_weight pr r7 k
  omega

private theorem two_odd_factors {u w : ℕ} (uw : 3*w = u) (hw : 0 < w)
    (three : 3 ≤ (u.primeFactors.filter fun q => Odd (u.factorization q)).card) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ∣ w ∧ q ∣ w ∧ Odd (w.factorization p) := by
  classical
  let S := u.primeFactors.filter fun q => Odd (u.factorization q)
  change 3 ≤ S.card at three
  have c : 1 < (S.erase 3).card := by
    by_cases h : 3 ∈ S
    · have := card_erase_add_one h; omega
    · rw [erase_eq_of_notMem h]; omega
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp c
  have get (a : ℕ) (ha : a ∈ S.erase 3) : a.Prime ∧ a ∣ w ∧ Odd (w.factorization a) := by
    obtain ⟨ne,hs⟩ := mem_erase.mp ha
    obtain ⟨mem,od⟩ := mem_filter.mp hs
    have pp := Nat.prime_of_mem_primeFactors mem
    have co := (Nat.coprime_primes pp Nat.prime_three).mpr ne
    have dw : a ∣ w := co.dvd_of_dvd_mul_left (by rw [uw]; exact Nat.dvd_of_mem_primeFactors mem)
    have eq : u.factorization a = w.factorization a := by
      rw [← uw,Nat.factorization_mul (by decide) hw.ne',Finsupp.add_apply,
        Nat.prime_three.factorization,Finsupp.single_eq_of_ne ne,zero_add]
    exact ⟨pp,dw,eq ▸ od⟩
  obtain ⟨pp,pd,po⟩ := get p hp
  obtain ⟨pq,qd,qo⟩ := get q hq
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨p,q,pp,pq,h,pd,qd,po⟩
  · exact ⟨q,p,pq,pp,h,qd,pd,qo⟩

private theorem small_gap_tight {r k w : ℕ} (pr : r.Prime) (r7 : 7 ≤ r) (w7 : 7 ≤ w)
    (shape : w+2 = r^(k+1)) (phi : (r^(k+1)).totient = w.totient+6)
    (sig : σ 1 (r^(k+1)) = σ 1 w+1) : (w^2 - σ 1 w * Nat.totient w) < 5*w := by
  let R := r^(k+1)
  have cap : 6*σ 1 R ≤ 7*R := by
    have ge : R ≤ σ 1 R := by dsimp [R]; rw [sigma_one_apply_prime_pow pr,sum_range_succ]; omega
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ge
    have h : 6 ≤ r-1 := by omega
    have rr : r-1+1 = r := by omega
    have eq : σ 1 R*(r-1)+1 = R*r := sigma_geom pr (k+1)
    nlinarith only [eq,ht,Nat.mul_le_mul_left t h,
      congrArg (fun x : ℕ => R*x) rr,congrArg (fun x : ℕ => x*(r-1)) ht]
  have ph : R.totient+r^k = R := by
    dsimp [R]; rw [Nat.totient_prime_pow_succ pr,pow_succ]
    have h : r-1+1 = r := by omega
    nlinarith only [congrArg (fun x : ℕ => r^k*x) h]
  have eq := power_identity pr k
  change σ 1 R*R.totient+r^k = R^2 at eq
  change R.totient = w.totient+6 at phi
  change σ 1 R = σ 1 w+1 at sig
  change w+2 = R at shape
  rw [phi,sig,← shape] at eq
  rw [sig,← shape] at cap
  nlinarith only [eq,loss_eq w,ph,shape,phi,cap,w7]

private theorem tight_cofactor {p k c : ℕ} (pp : p.Prime) (hc : 0 < c)
    (co : (p^(k+1)).Coprime c) (tight : ((p^(k+1)*c)^2 - σ 1 (p^(k+1)*c) * Nat.totient (p^(k+1)*c)) < 5*(p^(k+1)*c)) : c < 5*p := by
  rw [loss_mul co,loss_pp pp,pow_succ p k] at tight
  by_contra! h
  have pos : 0 < p^k*c := Nat.mul_pos (pow_pos pp.pos _) hc
  have t := Nat.mul_le_mul_left (p^k*c) h
  nlinarith only [tight,t,Nat.zero_le ((σ 1 (p^k*p)*(p^k*p).totient)*(c^2 - σ 1 c * Nat.totient c))]

/-- A small defect and two distinct odd-exponent primes force a squarefree semiprime. -/

private theorem tight_semiprime {w p q : ℕ} (hw : 0 < w) (h2 : ¬2 ∣ w) (h3 : ¬3 ∣ w)
    (pp : p.Prime) (pq : q.Prime) (lt : p < q) (dp : p ∣ w) (dq : q ∣ w)
    (op : Odd (w.factorization p)) (tight : (w^2 - σ 1 w * Nat.totient w) < 5*w) :
    w = p*q := by
  have p5 : 5 ≤ p := by
    have z := pp.two_le
    have p2 : p ≠ 2 := fun e => h2 (e ▸ dp)
    have p3 : p ≠ 3 := fun e => h3 (e ▸ dp)
    have p4 : p ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ pp)
    omega
  have ep := pp.factorization_pos_of_dvd hw.ne' dp
  obtain ⟨k,hk⟩ : ∃ k, w.factorization p = k+1 := ⟨w.factorization p-1,by omega⟩
  let a := p^(k+1)
  let c := w/a
  have split : a*c = w := by simpa [a,c,← hk] using Nat.ordProj_mul_ordCompl_eq_self w p
  have co : a.Coprime c := by
    simpa [a,c,← hk] using (Nat.coprime_ordCompl pp hw.ne').pow_left (w.factorization p)
  have cp : 0 < c := Nat.pos_of_ne_zero (fun e => hw.ne' (by simpa [e] using split.symm))
  have low := tight_cofactor pp cp co (by rwa [split])
  have qa : q.Coprime a := ((Nat.coprime_primes pq pp).mpr (by omega)).pow_right _
  have qdc : q ∣ c := qa.dvd_of_dvd_mul_left (by rwa [split])
  obtain ⟨t,ht⟩ := qdc
  have dt : t ∣ w := by rw [← split,ht]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have t5 : t < 5 := by
    by_contra! no
    have m := Nat.mul_le_mul_left q no
    omega
  have t1 : t = 1 := by
    have n2 : t ≠ 2 := fun e => h2 (e ▸ dt)
    have n3 : t ≠ 3 := fun e => h3 (e ▸ dt)
    have n4 : t ≠ 4 := fun e => h2 (dvd_trans (by decide : 2 ∣ 4) (e ▸ dt))
    have tp : t ≠ 0 := by rintro rfl; simp at ht; omega
    omega
  rw [t1,mul_one] at ht
  rw [ht] at split co low
  have cpow : 0 < a := pow_pos pp.pos _
  have qc : (q^(0+1)).Coprime a := by simpa using co.symm
  have flip : q^(0+1)*a = w := by simpa [Nat.mul_comm] using split
  have a5 := tight_cofactor pq cpow qc (by rwa [flip])
  have a25 : a < 25*p := by omega
  have exp1 : k+1 = 1 := by
    by_contra no
    rw [hk] at op
    have hodd := Nat.odd_iff.mp op
    have ge : 3 ≤ k+1 := by omega
    have powge : p^3 ≤ a := Nat.pow_le_pow_right pp.pos ge
    have sq : 25 ≤ p^2 := Nat.pow_le_pow_left p5 2
    nlinarith only [Nat.mul_le_mul_right p sq,powge,a25]
  simpa [a,exp1] using split.symm

private theorem semiprime_excess {w p q : ℕ} (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q)
    (shape : w = p*q) : σ 1 w+w.totient = 2*w+2 := by
  have sp (m : ℕ) (pm : m.Prime) : σ 1 m = m+1 := by
    simpa [sum_range_succ,Nat.add_comm] using sigma_one_apply_prime_pow (i:=1) pm
  have co := (Nat.coprime_primes pp pq).mpr ne
  rw [shape,isMultiplicative_sigma.map_mul_of_coprime co,Nat.totient_mul co,
    sp p pp,sp q pq,Nat.totient_prime pp,Nat.totient_prime pq]
  have hp : p-1+1 = p := by have := pp.two_le; omega
  have hq : q-1+1 = q := by have := pq.two_le; omega
  nlinarith only [congrArg (fun x : ℕ => x*(q-1)) hp,congrArg (fun x : ℕ => p*x) hq,hp,hq]

private theorem sigma_mod_prime {r : ℕ} (pr : r.Prime) (k : ℕ) :
    σ 1 (r^(k+1))%r = 1 := by
  rw [sigma_one_apply_prime_pow pr,sum_range_succ']
  simp only [pow_zero,pow_succ',← Finset.mul_sum]
  simp [Nat.add_mod,Nat.mod_eq_of_lt pr.one_lt]

/-- After removing a common factor 3, the two jumps are 6 and 1. -/

private theorem even_three {u r j : ℕ} (odd : Odd u) (pr : r.Prime) (r7 : 7 ≤ r) (j1 : 1 ≤ j)
    (shape : u+6 = r^(2*j)*3) (phi : (u+6).totient = u.totient+12)
    (sig : σ 1 (u+6) = σ 1 u+4)
    (three : 3 ≤ (u.primeFactors.filter fun q => Odd (u.factorization q)).card) : False := by
  have nr : ¬3 ∣ r := by intro h; have := pr.eq_one_or_self_of_dvd 3 h; omega
  have mod1 : r^(2*j)%3 = 1 := by
    have x : r^2%3 = 1 := by
      rw [Nat.pow_mod]
      have h : r%3 = 1 ∨ r%3 = 2 := by omega
      rcases h with h|h <;> rw [h] <;> decide
    rw [pow_mul,Nat.pow_mod,x,one_pow]; decide
  have big : 49 ≤ r^(2*j) :=
    (Nat.pow_le_pow_left r7 2).trans (Nat.pow_le_pow_right pr.pos (by omega))
  let w := u/3
  have uw : 3*w = u := by dsimp [w]; omega
  have sw : w+2 = r^(2*j) := by omega
  have w7 : 7 ≤ w := by omega
  have h3 : ¬3 ∣ w := by omega
  have h2 : ¬2 ∣ w := by obtain ⟨a,ha⟩ := odd; omega
  have co := Nat.prime_three.coprime_iff_not_dvd.mpr h3
  have cor := ((Nat.coprime_primes pr Nat.prime_three).mpr (by omega)).pow_left (2*j)
  rw [shape,Nat.totient_mul cor,← uw,Nat.totient_mul co, show Nat.totient 3 = 2 by decide] at phi
  rw [shape,isMultiplicative_sigma.map_mul_of_coprime cor,← uw,isMultiplicative_sigma.map_mul_of_coprime co,
    show σ 1 3 = 4 by decide] at sig
  have ph : (r^(2*j)).totient = w.totient+6 := by omega
  have sg : σ 1 (r^(2*j)) = σ 1 w+1 := by omega
  obtain ⟨k,hk⟩ : ∃ k, 2*j = (k+1)+1 := ⟨2*j-2,by omega⟩
  obtain ⟨p,q,hp,hq,lt,dp,dq,op⟩ := two_odd_factors uw (by omega) three
  rw [hk] at ph sg sw
  have tight := small_gap_tight pr r7 w7 sw ph sg
  have sem := tight_semiprime (by omega) h2 h3 hp hq lt dp dq op tight
  have he := semiprime_excess hp hq lt.ne sem
  have final : σ 1 (r^(k+1+1))+(r^(k+1+1)).totient = 2*r^(k+1+1)+5 := by omega
  have mod := congrArg (fun x : ℕ => x%r) final
  have hm1 := sigma_mod_prime pr (k+1)
  rw [Nat.totient_prime_pow_succ pr] at mod
  have dvd1 : r ∣ r^(k+1)*(r-1) := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have dvd2 : r ∣ 2*r^(k+1+1) := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  change (_+_)%r = (_+_)%r at mod
  rw [Nat.add_mod,Nat.add_mod (2*_ ) 5,hm1,Nat.mod_eq_zero_of_dvd dvd1,Nat.mod_eq_zero_of_dvd dvd2,
    Nat.mod_eq_of_lt (show 5 < r by omega)] at mod
  simp only [zero_add,add_zero,Nat.mod_eq_of_lt (show 5 < r by omega),Nat.mod_eq_of_lt pr.one_lt] at mod
  omega

private theorem at_most_two {v : ℕ} (odd : Odd v) (n8 : ¬8 ∣ v.totient) :
    v = 1 ∨ (∃ p k : ℕ, p.Prime ∧ v = p^(k+1)) ∨
    ∃ r q k l : ℕ, r.Prime ∧ q.Prime ∧ r ≠ q ∧ v = r^(k+1)*q^(l+1) := by
  induction v using Nat.recOnPrimeCoprime with
  | zero => simp at odd
  | prime_pow p k pp =>
    cases k with
    | zero => simp
    | succ k => exact Or.inr (Or.inl ⟨p,k,pp,rfl⟩)
  | coprime a b ha hb co _ _ =>
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp odd
    have ea := (Nat.totient_even (show 2 < a by have := Nat.odd_iff.mp oa; omega)).two_dvd
    have eb := (Nat.totient_even (show 2 < b by have := Nat.odd_iff.mp ob; omega)).two_dvd
    rw [Nat.totient_mul co] at n8
    have na : ¬4 ∣ a.totient := fun d => n8 (mul_dvd_mul d eb)
    have nb : ¬4 ∣ b.totient := fun d => n8 (mul_dvd_mul ea d)
    obtain one|⟨p,k,pp,pa⟩ := odd_single oa na
    · omega
    obtain one|⟨q,l,pq,qb⟩ := odd_single ob nb
    · omega
    subst a; subst b
    have ne : p ≠ q := by
      rintro rfl
      have d := co.coprime_dvd_left (dvd_pow_self p (show k+1 ≠ 0 by omega))
      exact pp.coprime_iff_not_dvd.mp d (dvd_pow_self _ (by omega))
    exact Or.inr (Or.inr ⟨p,q,k,l,pp,pq,ne,rfl⟩)

/-- The smallest of at least three full prime-power components supplies a lower bound. -/

private theorem defect_scale {u B : ℕ} (large : B^3 ≤ u) (hc : 3 ≤ u.primeFactors.card) :
    σ 1 u*u.totient + B*u ≤ u^2 := by
  classical
  have hn : u ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨p,hp,hmin⟩ := exists_min_image u.primeFactors (fun q => q^u.factorization q)
    (card_pos.mp (by omega))
  have pp := Nat.prime_of_mem_primeFactors hp
  have he := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k,hk⟩ : ∃ k, u.factorization p = k+1 := ⟨u.factorization p-1,by omega⟩
  let b := p^(k+1)
  let w := u / b
  have split : b*w = u := by simpa [b,w,← hk] using Nat.ordProj_mul_ordCompl_eq_self u p
  have co : b.Coprime w := by
    simpa [b,w,← hk] using (Nat.coprime_ordCompl pp hn).pow_left (u.factorization p)
  have bp : 0 < b := pow_pos pp.pos _
  have bound : b^3 ≤ u := calc
    _ ≤ b^u.primeFactors.card := Nat.pow_le_pow_right bp hc
    _ = ∏ _q ∈ u.primeFactors, b := by simp
    _ ≤ ∏ q ∈ u.primeFactors, q^u.factorization q := by
      apply Finset.prod_le_prod'
      simpa [b,← hk] using hmin
    _ = u := (Nat.prod_primeFactors_pow_factorization hn).symm
  have sq : b^2 ≤ w := by
    apply Nat.le_of_mul_le_mul_left (c:=b)
    · nlinarith only [bound,split]
    · exact bp
  have bw : B*b ≤ w := by
    by_cases h : B ≤ b
    · nlinarith only [Nat.mul_le_mul_right b h,sq]
    · have sc := Nat.mul_le_mul_left B (Nat.mul_le_mul (show b ≤ B by omega) (show b ≤ B by omega))
      apply Nat.le_of_mul_le_mul_left (c:=b) _ bp
      nlinarith only [sc,large,split]
  have mult := Nat.mul_le_mul_left (σ 1 b*b.totient) (product_bound w)
  have pw : σ 1 b*b.totient + p^k = b^2 := power_identity pp k
  have one : 1 ≤ p^k := Nat.one_le_pow _ _ pp.pos
  have m1 := Nat.mul_le_mul_right (w^2) one
  have m2 := congrArg (fun x : ℕ => x*w^2) pw
  have m3 := Nat.mul_le_mul_right w bw
  rw [← split, isMultiplicative_sigma.map_mul_of_coprime co, Nat.totient_mul co]
  try dsimp only at m2
  nlinarith only [mult,m1,m2,m3]

private theorem defect_lower {u : ℕ} (large : 729 ≤ u) (hc : 3 ≤ u.primeFactors.card) :
    σ 1 u*u.totient + 9*u ≤ u^2 := defect_scale (B:=9) large hc

private theorem exclude_odd_power {u p e h s : ℕ} (pp : p.Prime) (hp : p%8 = 5) (he : e%2 = 1) (h3 : 3 ≤ e)
    (shape : u+h = p^e) (steps : (h = 12 ∧ s = 12) ∨ (h = 6 ∧ s = 4))
    (phi : (u+h).totient = u.totient+12) (sig : σ 1 (u+h) = σ 1 u+s)
    (three : 3 ≤ u.primeFactors.card) : False := by
  have h5 : 5 ≤ p := by omega
  have hp0 := pp.pos
  have hle : h ≤ 12 := by rcases steps with a|a <;> omega
  by_cases large : 729 ≤ u
  · obtain ⟨k,rfl⟩ : ∃ k, e = k+1 := ⟨e-1,by omega⟩
    have low := defect_lower large three
    have ident := power_identity pp k
    have geom := sigma_upper pp h5 (k+1)
    rw [← shape,phi,sig] at ident
    rw [← shape,sig] at geom
    have pk : 5*p^k ≤ u+h := by
      rw [shape,pow_succ]
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right (p^k) h5
    have tot := Nat.totient_le u
    rcases steps with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> nlinarith only [ident,geom,low,pk,tot,large]
  · have p3 := Nat.pow_le_pow_right hp0 h3
    have pp5 : p = 5 := by
      by_contra ne
      have gt : 13 ≤ p := by omega
      have cmp := Nat.pow_le_pow_left gt 3
      omega
    subst p
    have eq : e = 3 := by
      by_contra ne
      have gt : 5 ≤ e := by omega
      have cmp := Nat.pow_le_pow_right (by decide : 0 < 5) gt
      omega
    subst e
    rcases steps with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have : u = 113 := by omega
      subst u
      rw [(show Nat.Prime 113 by decide).primeFactors] at three
      simp at three
    · have : u = 119 := by omega
      subst u
      rw [show 119 = 7*17 by decide, Nat.primeFactors_mul (by decide) (by decide),
        (show Nat.Prime 7 by decide).primeFactors, (show Nat.Prime 17 by decide).primeFactors] at three
      norm_num at three

private theorem reject_single {u h z p k : ℕ} (pp : p.Prime) (shape : u+h = p^(k+1)) (ov : Odd (u+h))
    (pm : (u+h).totient%8 = 4) (sm : σ 1 (u+h)%8 = 4)
    (steps : (h = 12 ∧ z = 12) ∨ (h = 6 ∧ z = 4)) (phi : (u+h).totient = u.totient+12)
    (sig : σ 1 (u+h) = σ 1 u+z) (three : 3 ≤ u.primeFactors.card) : False := by
  have op := ov.of_dvd_nat (shape ▸ dvd_pow_self p (show k+1 ≠ 0 by omega))
  have mp := Nat.odd_iff.mp op
  have ep : (k+1)%2 = 1 := by
    rw [shape,sigma_one_apply_prime_pow pp] at sm
    have := OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1.A056777Parity.geom_odd_mod_two mp (k+1+1)
    omega
  have km : (p^k* (p-1))%8 = 4 := by simpa [shape,Nat.totient_prime_pow_succ pp] using pm
  have c : Nat.Coprime 4 (p^k) := (op.pow.coprime_two_left).pow_left 2
  have d4 : 4 ∣ p-1 := c.dvd_of_dvd_mul_left (by omega)
  have nd8 : ¬8 ∣ p-1 := by intro d; have := dvd_mul_of_dvd_right d (p^k); omega
  have hp8 : p%8 = 5 := by have := pp.two_le; omega
  have k3 : 3 ≤ k+1 := by
    by_contra! small
    have e : k = 0 := by omega
    subst k
    rw [shape,sigma_one_apply_prime_pow pp] at sm
    simp [sum_range_succ] at sm
    omega
  exact exclude_odd_power pp hp8 ep k3 shape steps phi sig three

private theorem phi_fraction {p L : ℕ} (pr : p.Prime) (h : L+1 ≤ p) (k : ℕ) :
    L*p^(k+1) ≤ (L+1)*(p^(k+1)).totient := by
  rw [Nat.totient_prime_pow_succ pr,pow_succ]
  have eq : p-1+1 = p := by have := pr.two_le; omega
  have t : L*p ≤ (L+1)*(p-1) := by
    nlinarith only [h,eq,congrArg (fun x : ℕ => L*x) eq]
  nlinarith only [Nat.mul_le_mul_right (p^k) t]

private theorem three_quarters {r q : ℕ} (pr : r.Prime) (pq : q.Prime) (ne : r ≠ q) (r7 : 7 ≤ r) (q7 : 7 ≤ q)
    (r4 : r%4 = 3) (q4 : q%4 = 3) (k l : ℕ) :
    3*(r^(k+1)*q^(l+1)) ≤ 4*(r^(k+1)*q^(l+1)).totient := by
  have co := ((Nat.coprime_primes pr pq).mpr ne).pow_left (k+1) |>.pow_right (l+1)
  rw [Nat.totient_mul co]
  by_cases q11 : 11 ≤ q
  · nlinarith only [Nat.mul_le_mul (phi_fraction (L:=6) pr r7 k) (phi_fraction (L:=10) pq q11 l)]
  · have r11 : 11 ≤ r := by omega
    nlinarith only [Nat.mul_le_mul (phi_fraction (L:=10) pr r11 k) (phi_fraction (L:=6) pq q7 l)]

private theorem small_excess {v : ℕ} (pos : 0 < v) (lo : 3*v ≤ 4*v.totient) :
    12*(σ 1 v+v.totient) ≤ 25*v := by
  apply Nat.le_of_mul_le_mul_right (c:=v.totient) _ (Nat.totient_pos.mpr pos)
  have hi : 3*v.totient ≤ 4*v := by have := Nat.totient_le v; omega
  have b := product_bound v
  zify at lo hi b ⊢
  nlinarith only [b,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

private theorem scaled_pp {p : ℕ} (pp : p.Prime) (k : ℕ) :
    p^(k+2)*((p^(k+1))^2 - σ 1 (p^(k+1)) * Nat.totient (p^(k+1))) = (p^(k+1))^2 := by
  rw [loss_pp pp]
  simp only [pow_succ]
  ring

private theorem scaled_pair {r q k l J : ℕ} (pr : r.Prime) (pq : q.Prime) (ne : r ≠ q)
    (jr : J ≤ r^(k+2)) (jq : J ≤ q^(l+2)) :
    let v := r^(k+1)*q^(l+1)
    J*(v^2 - σ 1 v * Nat.totient v) ≤ 2*v^2 := by
  dsimp only
  let a := r^(k+1)
  let b := q^(l+1)
  have co : a.Coprime b := ((Nat.coprime_primes pr pq).mpr ne).pow_left _ |>.pow_right _
  have ra : J*(a^2 - σ 1 a * Nat.totient a) ≤ a^2 := (Nat.mul_le_mul_right ((a^2 - σ 1 a * Nat.totient a)) jr).trans_eq (scaled_pp pr k)
  have qb : J*(b^2 - σ 1 b * Nat.totient b) ≤ b^2 := (Nat.mul_le_mul_right ((b^2 - σ 1 b * Nat.totient b)) jq).trans_eq (scaled_pp pq l)
  change J*((a*b)^2 - σ 1 (a*b) * Nat.totient (a*b)) ≤ 2*(a*b)^2
  nlinarith only [Nat.mul_le_mul_right (b^2) ra, Nat.mul_le_mul_right (a^2) qb,
    Nat.mul_le_mul_left J (loss_mul_le co)]

private theorem sharp_screen {u h z r q k l B J : ℕ} (pr : r.Prime) (pq : q.Prime) (ne : r ≠ q)
    (r7 : 7 ≤ r) (q7 : 7 ≤ q) (r4 : r%4 = 3) (q4 : q%4 = 3)
    (jr : J ≤ r^(k+2)) (jq : J ≤ q^(l+2)) (shape : u+h = r^(k+1)*q^(l+1))
    (steps : (h = 12 ∧ z = 12) ∨ (h = 6 ∧ z = 4))
    (phi : (u+h).totient = u.totient+12) (sig : σ 1 (u+h) = σ 1 u+z)
    (three : 3 ≤ u.primeFactors.card) (cube : B^3 ≤ u) :
    J*(B*u) ≤ 2*(u+h)^2+(13-h)*J*(u+h) := by
  have low := defect_scale cube three
  have lo := three_quarters pr pq ne r7 q7 r4 q4 k l
  rw [← shape] at lo
  have pos : 0 < u+h := by rcases steps with a|a <;> omega
  have sp := small_excess pos lo
  have up := scaled_pair pr pq ne jr jq
  dsimp only at up
  rw [← shape] at up
  have eq := loss_eq (u+h)
  nth_rw 1 [phi] at eq
  nth_rw 1 [sig] at eq
  have aux : B*u ≤ ((u+h)^2 - σ 1 (u+h) * Nat.totient (u+h))+(13-h)*(u+h) := by
    rcases steps with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num at * <;> nlinarith only [low,eq,sp,sig,phi,lo]
  nlinarith only [up,Nat.mul_le_mul_left J aux]

private theorem remaining_pair {u h z : ℕ} (ou : Odd u) (ov : Odd (u+h))
    (steps : (h = 12 ∧ z = 12) ∨ (h = 6 ∧ z = 4)) (pm : (u+h).totient%8 = 4) (sm : σ 1 (u+h)%8 = 4)
    (phi : (u+h).totient = u.totient+12) (sig : σ 1 (u+h) = σ 1 u+z)
    (oddthree : 3 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card) :
    ∃ r q k l : ℕ, r.Prime ∧ q.Prime ∧ r ≠ q ∧ 7 ≤ r ∧ 7 ≤ q ∧ r%4 = 3 ∧ q%4 = 3 ∧
      u+h = r^(k+1)*q^(l+1) ∧ ¬3 ∣ u ∧
      ∀ B J : ℕ, B^3 ≤ u → J ≤ r^(k+2) → J ≤ q^(l+2) → J*(B*u) ≤ 2*(u+h)^2+(13-h)*J*(u+h) := by
  have three := oddthree.trans (card_filter_le _ _)
  have no3 : ¬3 ∣ u+h := by
    intro div
    rcases odd_shape_at_three ov div pm sm with ⟨q,k,l,pq,q7,k1,shape⟩|⟨q,j,pq,q7,j1,shape⟩
    · exact nine_exclude ou pq q7 k1 shape steps phi sig
    · rcases steps with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact odd_three pq q7 j1 shape phi sig
      · exact even_three ou pq q7 j1 shape phi sig oddthree
  rcases at_most_two ov (by omega) with one|⟨p,k,pp,shape⟩|⟨r,q,k,l,pr,pq,ne,shape⟩
  · have hh : 6 ≤ h := by rcases steps with a|a <;> omega
    omega
  · exact (reject_single pp shape ov pm sm steps phi sig three).elim
  · have dr : r ∣ u+h := by rw [shape]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have dq : q ∣ u+h := by rw [shape]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have mr := Nat.odd_iff.mp (ov.of_dvd_nat dr)
    have mq := Nat.odd_iff.mp (ov.of_dvd_nat dq)
    have co := ((Nat.coprime_primes pr pq).mpr ne).pow_left (k+1) |>.pow_right (l+1)
    have phieq : (u+h).totient = (r^k*(r-1))*(q^l*(q-1)) := by
      rw [shape,Nat.totient_mul co,Nat.totient_prime_pow_succ pr,Nat.totient_prime_pow_succ pq]
    have r4 : r%4 = 3 := by
      by_contra bad
      have a : 4 ∣ r-1 := by have := pr.two_le; omega
      have b : 2 ∣ q-1 := by have := pq.two_le; omega
      have dvd := mul_dvd_mul (dvd_mul_of_dvd_right a (r^k)) (dvd_mul_of_dvd_right b (q^l))
      omega
    have q4 : q%4 = 3 := by
      by_contra bad
      have a : 2 ∣ r-1 := by have := pr.two_le; omega
      have b : 4 ∣ q-1 := by have := pq.two_le; omega
      have dvd := mul_dvd_mul (dvd_mul_of_dvd_right a (r^k)) (dvd_mul_of_dvd_right b (q^l))
      omega
    have r3 : r ≠ 3 := fun e => no3 (e ▸ dr)
    have q3 : q ≠ 3 := fun e => no3 (e ▸ dq)
    have r7 : 7 ≤ r := by omega
    have q7 : 7 ≤ q := by omega
    have nu : ¬3 ∣ u := by rcases steps with a|a <;> omega
    exact ⟨r,q,k,l,pr,pq,ne,r7,q7,r4,q4,shape,nu,fun _ _ cube jr jq =>
      sharp_screen pr pq ne r7 q7 r4 q4 jr jq shape steps phi sig three cube⟩

private theorem square_four (q : ℕ) (h : q%4 = 3) (m : ℕ) : q^(2*m)%8 = 1 := by
  have x : q^2%8 = 1 := by
    rw [Nat.pow_mod]
    have c : q%8 = 3 ∨ q%8 = 7 := by omega
    rcases c with c|c <;> rw [c] <;> decide
  rw [pow_mul,Nat.pow_mod,x,one_pow]; decide

private theorem geom_pairs (q : ℕ) (h : q%4 = 3) (m : ℕ) :
    (∑ i ∈ range (2*m),q^i)%8 = (m*(1+q))%8 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega,sum_range_succ,sum_range_succ,pow_succ q (2*m)]
    have eq := square_four q h m
    have s := Nat.ModEq.add (Nat.ModEq.add (show Nat.ModEq 8 _ _ from ih)
      (show Nat.ModEq 8 (q^(2*m)) 1 from eq)) (Nat.ModEq.mul_right q (show Nat.ModEq 8 (q^(2*m)) 1 from eq))
    rw [show (m+1)*(1+q) = m*(1+q)+1+1*q by ring]
    exact s

private theorem odd_sigma_facts {q e : ℕ} (pq : q.Prime) (q4 : q%4 = 3) (odd : e%2 = 1) :
    4 ∣ σ 1 (q^e) ∧ (¬8 ∣ σ 1 (q^e) → q%8 = 3 ∧ e%4 = 1) := by
  let m := (e+1)/2
  have eq : e+1 = 2*m := by dsimp [m]; omega
  have z : σ 1 (q^e)%8 = (m*(1+q))%8 := by rw [sigma_one_apply_prime_pow pq,eq]; exact geom_pairs q q4 m
  have d4 : 4 ∣ 1+q := by omega
  have x := dvd_mul_of_dvd_right d4 m
  constructor
  · omega
  · intro no
    have q8 : q%8 = 3 := by
      by_contra bad
      have t : 8 ∣ 1+q := by omega
      have := dvd_mul_of_dvd_right t m
      omega
    have d : ¬2 ∣ m := by
      intro even
      have := mul_dvd_mul even d4
      omega
    exact ⟨q8,by omega⟩

private theorem exponent_order {r q a b : ℕ} (pr : r.Prime) (pq : q.Prime) (r4 : r%4 = 3) (q4 : q%4 = 3)
    (sm : (σ 1 (r^a)*σ 1 (q^b))%8 = 4) :
    (a%2 = 0 ∧ b%4 = 1 ∧ q%8 = 3) ∨ (b%2 = 0 ∧ a%4 = 1 ∧ r%8 = 3) := by
  have even_sig (p e : ℕ) (pp : p.Prime) (p4 : p%4 = 3) (he : e%2 = 0) : Odd (σ 1 (p^e)) := by
    rw [Nat.odd_iff,sigma_one_apply_prime_pow pp]
    induction e with
    | zero => simp
    | succ e _ =>
      have od : p%2 = 1 := by omega
      have f (k : ℕ) : (∑ i ∈ range k,p^i)%2 = k%2 := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [sum_range_succ,Nat.add_mod,ih,Nat.pow_mod,od,one_pow]
          omega
      rw [f]; omega
  have snr : ¬8 ∣ σ 1 (r^a) := by intro d; have := dvd_mul_of_dvd_left d (σ 1 (q^b)); omega
  have snq : ¬8 ∣ σ 1 (q^b) := by intro d; have := dvd_mul_of_dvd_right d (σ 1 (r^a)); omega
  by_cases ao : a%2 = 1
  · have ar := odd_sigma_facts pr r4 ao
    have be : b%2 = 0 := by
      by_contra bad
      have bs := odd_sigma_facts pq q4 (show b%2 = 1 by omega)
      have d := mul_dvd_mul ar.1 bs.1
      omega
    exact Or.inr ⟨be,(ar.2 snr).2,(ar.2 snr).1⟩
  · have ae : a%2 = 0 := by omega
    have bo : b%2 = 1 := by
      by_contra bad
      have x := (even_sig r a pr r4 ae).mul (even_sig q b pq q4 (by omega))
      have := Nat.odd_iff.mp x
      omega
    have bs := (odd_sigma_facts pq q4 bo).2 snq
    exact Or.inl ⟨ae,bs.2,bs.1⟩

private theorem finish_odd_part {u h z : ℕ} (ou : Odd u) (ov : Odd (u+h))
    (steps : (h = 12 ∧ z = 12) ∨ (h = 6 ∧ z = 4)) (pm : (u+h).totient%8 = 4) (sm : σ 1 (u+h)%8 = 4)
    (phi : (u+h).totient = u.totient+12) (sig : σ 1 (u+h) = σ 1 u+z)
    (three : 3 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card)
    (h1 : H1) (h2 : H2) : False := by
  obtain ⟨r,s,k,l,pr,ps,ne,r7,s7,r4,s4,shape,nu,cut⟩ := remaining_pair ou ov steps pm sm phi sig three
  have co := ((Nat.coprime_primes pr ps).mpr ne).pow_left (k+1) |>.pow_right (l+1)
  have smp := sm
  rw [shape,isMultiplicative_sigma.map_mul_of_coprime co] at smp
  have finish (r s a b : ℕ) (pr : r.Prime) (ps : s.Prime) (ne : r ≠ s)
      (r7 : 7 ≤ r) (s7 : 7 ≤ s) (r4 : r%4 = 3) (s8 : s%8 = 3) (a1 : 1 ≤ a) (ae : a%2 = 0) (b4 : b%4 = 1)
      (v : u+h = r^a*s^b)
      (test : ∀ B J : ℕ, B^3 ≤ u → J ≤ r^(a+1) → J ≤ s^(b+1) → J*(B*u) ≤ 2*(u+h)^2+(13-h)*J*(u+h)) : False := by
    let j:=a/2
    have eq : a = 2*j := by dsimp [j]; omega
    have j1 : 1 ≤ j := by omega
    have s11 : 11 ≤ s := by omega
    rw [eq] at test v
    rcases steps with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h2 u r s j b ou nu pr ps ne r7 s11 r4 s8 j1 b4 v phi sig three (by simpa using test)
    · exact h1 u r s j b ou nu pr ps ne r7 s11 r4 s8 j1 b4 v phi sig three (by simpa using test)
  rcases exponent_order pr ps r4 s4 smp with ⟨ak,bl,s8⟩|⟨bl,ak,r8⟩
  · exact finish r s (k+1) (l+1) pr ps ne r7 s7 r4 s8 (by omega) ak bl shape cut
  · exact finish s r (l+1) (k+1) ps pr ne.symm s7 r7 s4 r8 (by omega) bl ak
      (shape.trans (Nat.mul_comm _ _)) (fun B J cube js jr => cut B J cube jr js)

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1.H2 := by
  classical
  intro h1 h2 n ha _ _ _ three right _
  obtain ⟨_,hn,phi,sig⟩ := ha
  have hn0 : n ≠ 0 := by omega
  obtain ⟨pm,sm⟩ := right_moduli hn0 three phi sig
  by_cases d4 : 4 ∣ n
  · exact no_four (by omega) d4 three right phi sig
  by_cases d2 : 2 ∣ n
  · let u := n/2
    have ou : Odd u := by rw [Nat.odd_iff]; dsimp [u]; omega
    have ov : Odd (u+6) := by rw [Nat.odd_iff]; have := Nat.odd_iff.mp ou; omega
    have sh : n = 2*u := by dsimp [u]; omega
    have sv : n+12 = 2*(u+6) := by omega
    have u0 := ou.pos.ne'
    have sub : (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)) ⊆
        (u.primeFactors.filter fun p => Odd (u.factorization p)) := by
      intro p mem
      obtain ⟨m,p2,op⟩ := mem_filter.mp mem
      have pp := Nat.prime_of_mem_primeFactors m
      have co := (Nat.coprime_primes pp Nat.prime_two).mpr p2
      have dp : p ∣ u := co.dvd_of_dvd_mul_left (sh ▸ Nat.dvd_of_mem_primeFactors m)
      have eq : n.factorization p = u.factorization p := by
        rw [sh,Nat.factorization_mul (by decide) u0,Finsupp.add_apply,Nat.prime_two.factorization,
          Finsupp.single_eq_of_ne p2,zero_add]
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,dp,u0⟩,eq ▸ op⟩
    rw [sv,Nat.totient_two_mul_of_odd ov,sh,Nat.totient_two_mul_of_odd ou] at phi
    rw [sv,Nat.totient_two_mul_of_odd ov] at pm
    rw [sv,isMultiplicative_sigma.map_mul_of_coprime ov.coprime_two_left,
      sh,isMultiplicative_sigma.map_mul_of_coprime ou.coprime_two_left,show σ 1 2 = 3 by decide] at sig
    rw [sv,isMultiplicative_sigma.map_mul_of_coprime ov.coprime_two_left,show σ 1 2 = 3 by decide] at sm
    exact finish_odd_part ou ov (Or.inr ⟨rfl,rfl⟩) pm (by omega) phi (by omega)
      (three.trans (card_le_card sub)) h1 h2
  · have ou : Odd n := by rw [Nat.odd_iff]; omega
    have ov : Odd (n+12) := by rw [Nat.odd_iff]; omega
    have sub : (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)) ⊆
        (n.primeFactors.filter fun p => Odd (n.factorization p)) := by
      intro p hp
      obtain ⟨m,_,o⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨m,o⟩
    exact finish_odd_part ou ov (Or.inl ⟨rfl,rfl⟩) pm sm phi sig (three.trans (card_le_card sub)) h1 h2

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2
