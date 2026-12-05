import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1

/-!
# Fixed progressions for simultaneous Mersenne divisors

Split the odd prime indices by divisibility into the binary exponent a. A set
of indices of product d either forces distinct coprime factors of the binary
component on the progression d*t, or fixes its residue modulo (2^d-1)^2 on
an invertible progression. Finite maxima recover a cutoff-dependent threshold.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H1.R1.H1
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1

/-- Removing the common factor x+1 from odd prime levels. -/

private theorem block_eq {x r : ℕ} (hr : Odd r) :
    (x+1)*((x^r+1)/(x+1)) = x^r+1 := by
  exact Nat.mul_div_cancel' (by simpa using hr.nat_add_dvd_pow_add_pow x 1)

private theorem coprime_blocks {x r s : ℕ} (hr : Odd r) (hs : Odd s)
    (hrs : r.Coprime s) : (((x^r+1)/(x+1))).Coprime (((x^s+1)/(x+1))) := by
  let g := Nat.gcd (x^r+1) (x^s+1)
  have step {j : ℕ} (hj : Odd j) (hd : g ∣ x^j+1) :
      orderOf (-(x : ZMod g)) ∣ j := by
    have e := (ZMod.natCast_eq_zero_iff _ g).mpr hd
    push_cast at e
    apply orderOf_dvd_of_pow_eq_one
    rw [hj.neg_pow]
    linear_combination -e
  have dor := step hr (Nat.gcd_dvd_left _ _)
  have dos := step hs (Nat.gcd_dvd_right _ _)
  have both := Nat.dvd_gcd dor dos
  rw [hrs.gcd_eq_one, Nat.dvd_one] at both
  have one := orderOf_eq_one_iff.mp both
  have div : g ∣ x+1 := (ZMod.natCast_eq_zero_iff _ g).mp (by push_cast; linear_combination -one)
  dsimp [g] at div
  rw [← block_eq hr, ← block_eq hs, Nat.gcd_mul_left] at div
  apply Nat.dvd_one.mp
  apply Nat.dvd_of_mul_dvd_mul_left (k := x+1) (by omega)
  simpa using div

private theorem distinct_coprime {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hne : r ≠ s) : r.Coprime s :=
  hr.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hr hs).mp hd)

/-- The product of the separate, pairwise coprime quotients divides the binary component. -/
private theorem blocks_in_component (T : Finset ℕ) (valid : (∀ r ∈ T, r.Prime ∧ Odd r ∧ (mersenne r).Prime)) {t : ℕ} :
    (∏ r ∈ T, (((2^t)^r+1)/(2^t+1))) ∣ (((2^t)^((∏ r ∈ T, r))+1)/(2^t+1)) := by
  let d := (∏ r ∈ T, r)
  have odd : Odd d := Finset.prod_induction _ Odd (fun _ _ h k => h.mul k)
    (by decide) (fun r hr => (valid r hr).2.1)
  refine Finset.prod_dvd_of_isRelPrime (fun r hr s hs ne =>
    Nat.coprime_iff_isRelPrime.mp (coprime_blocks (valid r hr).2.1 (valid s hs).2.1
      (distinct_coprime (valid r hr).1 (valid s hs).1 ne))) ?_
  intro r hr
  have rd : r ∣ d := Finset.dvd_prod_of_mem id hr
  obtain ⟨u,hu⟩ := rd
  have ou : Odd u := odd.of_dvd_nat (hu ▸ dvd_mul_left u r)
  apply Nat.dvd_of_mul_dvd_mul_left (k := 2^t+1) (by positivity)
  rw [block_eq (valid r hr).2.1, block_eq odd, hu, pow_mul]
  simpa using ou.nat_add_dvd_pow_add_pow ((2^t)^r) 1

private theorem binary_divides {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2^(padicValNat 2 n)+1 ∣ n := by
  have nz := hn.2.ne'
  have hfac := Nat.factorization_def n Nat.prime_two
  have mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac]
    omega
  have hd := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) mem
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn, hfac, Nat.add_comm 1] at hd
  apply Nat.Coprime.dvd_of_dvd_mul_left _ hd
  apply Nat.Coprime.symm
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  have htwo : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self _ ha.ne'
  omega

/-- First-order expansion of the binary component on a fixed residue class. -/
private theorem lift_progression (d t b : ℕ) :
    2^(b+d*t)+1 ≡ 2^b*(1+t*(2^d-1))+1 [MOD (2^d-1)^2] := by
  let m := 2^d-1
  have hbase : 2^d = 1+m := by dsimp [m]; have := Nat.one_le_pow d 2 two_pos; omega
  have lin : ∀ j : ℕ, (1+m)^j ≡ 1+j*m [MOD m^2] := by
    intro j
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      rw [pow_succ]
      refine (ih.mul_right (1+m)).trans ?_
      rw [show (1+j*m)*(1+m) = (1+(j+1)*m) + j*(m^2) by ring]
      simp [Nat.ModEq]
  change 2^(b+d*t)+1 ≡ 2^b*(1+t*m)+1 [MOD m^2]
  rw [pow_add, pow_mul, hbase]
  exact ((lin t).mul_left _).add_right 1

private theorem odd_pow_add_one_int (z : ℤ) (k : ℕ) :
    (z + 1) ^ 2 ∣ z ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * (z + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨z ^ 2 * c + ((2 * (k : ℤ) + 1) * (z - 1) - 1), ?_⟩
    push_cast
    linear_combination z ^ 2 * hc

private theorem exists_quot_mod {z e : ℕ} (he : Odd e) :
    ∃ Q : ℕ, 1 + z ^ e = (z + 1) * Q ∧ Q % (z + 1) = e % (z + 1) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨Q, hQ⟩ := Odd.nat_add_dvd_pow_add_pow z 1 (n := 2 * k + 1) ⟨k, rfl⟩
  rw [one_pow] at hQ
  refine ⟨Q, by linarith, ?_⟩
  obtain ⟨c, hc⟩ := odd_pow_add_one_int (z : ℤ) k
  have hQ' : ((z : ℤ)) ^ (2 * k + 1) + 1 = ((z : ℤ) + 1) * Q := by exact_mod_cast hQ
  have hz1 : ((z : ℤ) + 1) ≠ 0 := by positivity
  have h2 : (Q : ℤ) - (2 * (k : ℤ) + 1) = ((z : ℤ) + 1) * c := by
    apply mul_left_cancel₀ hz1
    linear_combination hc - hQ'
  have h3 : (Q : ℤ) ≡ ((2 * k + 1 : ℕ) : ℤ) [ZMOD ((z + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-c, by push_cast; linarith⟩
  exact Int.natCast_modEq_iff.mp h3

/-- Each prime level has a prime of exact order r for the negative base. -/
private theorem witness {x r : ℕ} (hx : 4 ≤ x) (pr : r.Prime) (odd : Odd r) :
    ∃ q, q.Prime ∧ q ∣ ((x^r+1)/(x+1)) ∧ orderOf (-(x : ZMod q)) = r ∧ 2*r ∣ q-1 := by
  let : Fact r.Prime := ⟨pr⟩
  let Q := ((x^r+1)/(x+1))
  have eqQ : (x+1)*Q = x^r+1 := block_eq odd
  have growth (j : ℕ) : (j+2)*(x+1) < x^(j+2)+1 := by
    induction j with
    | zero =>
      simp only [Nat.zero_add, pow_two]
      nlinarith [Nat.mul_le_mul hx hx, Nat.mul_le_mul_left x hx]
    | succ j ih =>
      have z : 1 ≤ x^(j+2) := Nat.one_le_pow _ _ (by omega)
      rw [show j+1+2 = (j+2)+1 by omega, pow_succ]
      nlinarith [Nat.mul_le_mul_left (x^(j+2)) hx, Nat.mul_le_mul_left (x+1) (show 2 ≤ j+2 by omega)]
  have size : r < Q := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le pr.two_le
    have h := growth u
    rw [show u+2 = r by omega, ← eqQ, Nat.mul_comm r] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have Q0 : Q ≠ 0 := by omega
  obtain ⟨v,hv,modv⟩ := exists_quot_mod (z := x) odd
  have ev : v = Q := Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1) (by omega)
  subst v
  have old {q : ℕ} (pq : q.Prime) (hq : q ∣ Q) (hd : q ∣ x+1) : q = r :=
    (Nat.prime_dvd_prime_iff_eq pq pr).mp (((Nat.ModEq.of_dvd hd modv).dvd_iff (dvd_refl q)).mp hq)
  have fresh : ∃ q, q.Prime ∧ q ∣ Q ∧ ¬q ∣ x+1 := by
    by_contra! none
    obtain ⟨q,pq,hq⟩ := Nat.exists_prime_and_dvd (show Q ≠ 1 by have := pr.two_le; omega)
    obtain rfl := old pq hq (none q pq hq)
    have seed := none q pq hq
    have lift := padicValNat.pow_add_pow (p:=q) (x:=x) (y:=1) odd seed
      (fun h => pq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr seed)) odd
    rw [one_pow,←eqQ,padicValNat.mul (by omega) Q0,padicValNat_self] at lift
    obtain ⟨w,hw⟩ := hq
    have w1 : w ≠ 1 := by rintro rfl; simp at hw; omega
    obtain ⟨s,ps,hs⟩ := Nat.exists_prime_and_dvd w1
    have sq : s ∣ Q := hw ▸ dvd_mul_of_dvd_right hs q
    obtain rfl := old ps sq (none s ps sq)
    have square : s^2 ∣ Q := by rw [hw,pow_two]; exact Nat.mul_dvd_mul_left s hs
    have := (padicValNat_dvd_iff_le Q0).mp square
    omega
  obtain ⟨q,pq,hq,newq⟩ := fresh
  let : Fact q.Prime := ⟨pq⟩
  have hd : q ∣ x^r+1 := eqQ ▸ dvd_mul_of_dvd_right hq (x+1)
  have z := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at z
  have ep : (-(x : ZMod q))^r=1 := by rw [odd.neg_pow]; linear_combination -z
  have ord : orderOf (-(x : ZMod q)) = r := orderOf_eq_prime ep (by
    intro h; apply newq; apply (ZMod.natCast_eq_zero_iff _ q).mp; push_cast; linear_combination -h)
  have nz : -(x : ZMod q) ≠ 0 := by
    intro h; rw [h,zero_pow pr.ne_zero] at ep; exact zero_ne_one ep
  have dv := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at dv
  have q2 : q ≠ 2 := by rintro rfl; norm_num at dv; exact pr.ne_one dv
  have d2 : 2 ∣ q-1 := by have := Nat.odd_iff.mp (pq.odd_of_ne_two q2); have := pq.two_le; omega
  exact ⟨q,pq,hq,ord,(Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd d2 dv⟩

private theorem binary_congruence {q a : ℕ} (pq : q.Prime) (q2 : q ≠ 2)
    (ha : 16 ∣ a) (hd : q ∣ 2^a+1) : 32 ∣ q-1 := by
  let : Fact q.Prime := ⟨pq⟩
  obtain ⟨u, rfl⟩ := ha
  let w := (2 : ZMod q)^u
  have z := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at z
  have minus : w^16 = -1 := by
    dsimp [w]; rw [← pow_mul, Nat.mul_comm u]; linear_combination z
  have two : (2 : ZMod q) ≠ 0 := by
    intro h
    exact q2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have stop : w^(2^4 : ℕ) ≠ 1 := by
    change w^16 ≠ 1
    rw [minus]; intro h; apply two; linear_combination -h
  have endp : w^(2^(4+1) : ℕ) = 1 := by
    change w^(16*2) = 1
    rw [pow_mul, minus]; norm_num
  have ord := orderOf_eq_prime_pow stop endp
  have h := ZMod.orderOf_dvd_card_sub_one (pow_ne_zero u two)
  change orderOf w ∣ q-1 at h
  rwa [ord] at h

/-- Distinct indices force distinct primes, since the order of a fixed residue
at a fixed prime is unique. The binary component gives the additional factor 32. -/

private theorem all_witnesses {a t n : ℕ} (T : Finset ℕ) (vt : (∀ r ∈ T, r.Prime ∧ Odd r ∧ (mersenne r).Prime))
    (et : a=t*(∏ r ∈ T, r)) (a16 : 16 ∣ a) (pos : 0<a) (binary : 2^a+1 ∣ n) :
    (∀ r ∈ T, ∃ q, q.Prime ∧ q ∣ n ∧ q ∣ (((2^t)^r+1)/(2^t+1)) ∧
      orderOf (-((2^t : ℕ) : ZMod q)) = r ∧ 32*r ∣ q-1) := by
  have od : Odd ((∏ r ∈ T, r)) := Finset.prod_induction _ Odd (fun _ _ u v => u.mul v)
    (by decide) (fun r hr => (vt r hr).2.1)
  have t2 : 2 ≤ t := by
    by_contra! small
    rcases (show t=0 ∨ t=1 by omega) with h | h
    · simp [h] at et; omega
    · simp [h] at et
      rw [← et] at od
      have := Nat.odd_iff.mp od
      omega
  have hx : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0<2) t2
  intro r hr
  obtain ⟨q,pq,hq,order,twor⟩ := witness hx (vt r hr).1 (vt r hr).2.1
  have all := Nat.mul_dvd_mul_left (2^t+1) (blocks_in_component T vt (t := t))
  rw [block_eq od, ← pow_mul, ← et] at all
  have qd : q ∣ 2^a+1 := (hq.trans (Finset.dvd_prod_of_mem (fun r => ((2^t)^r+1)/(2^t+1)) hr)).trans
    ((dvd_mul_left _ _).trans all)
  have q2 : q ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (by decide : 0 < 2-1) twor
    have := (vt r hr).1.two_le
    omega
  have c : (32 : ℕ).Coprime r := by
    simpa using (Nat.coprime_two_left.mpr (vt r hr).2.1).pow_left 5
  exact ⟨q,pq,qd.trans binary,hq,order,c.mul_dvd_of_dvd_of_dvd (binary_congruence pq q2 a16 qd)
    ((dvd_mul_left r 2).trans twor)⟩

/-- A fixed set of odd Mersenne indices dividing the binary exponent.
Each prime level supplies a distinct prime divisor of n congruent to one modulo 32r. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ T : Finset ℕ, T.card = k+1 → (∀ r ∈ T, r.Prime ∧ Odd r ∧ (mersenne r).Prime) → ∃ A : ℕ,
    ∀ (n : ℕ) (S : Finset ℕ) (t : ℕ),
    let a := padicValNat 2 n
    (Erdos1052.IsUnitaryPerfect n ∧
      ¬ Squarefree (n / 2 ^ a) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 ∧
      4 ∣ a ∧
      3 ∣ n ∧
      5 ∣ n ∧
      7 ∣ n ∧
      19 ∣ n ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
      16 ∣ a ∧
      a % 64 ≠ 32 ∧
      31 ∣ n ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) ∧
      223 ∣ n ∧
      607 ∣ n ∧
      3967 ∣ n ∧
      48 ≤ a ∧
      ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 ∧
      (8191 ∣ n ∨ 7933 ∣ n)) → (∀ r ∈ T, n.factorization (mersenne r) = 1) → a = t * (∏ r ∈ T, r) →
    ((2^t+1) * ∏ r ∈ T, (((2^t)^r+1)/(2^t+1))) ∣ n → (∀ r ∈ T, ∃ q, q.Prime ∧ q ∣ n ∧ q ∣ (((2^t)^r+1)/(2^t+1)) ∧
      orderOf (-((2^t : ℕ) : ZMod q)) = r ∧ 32*r ∣ q-1) → a ≤ A

/-- One fixed invertible residue b for a fixed index product d.
The two neighboring factors of 2^a avoid the entire repunit 2^d-1,
and the binary component has a prescribed lift modulo its square. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ T : Finset ℕ, T.card = k+1 → (∀ r ∈ T, r.Prime ∧ Odd r ∧ (mersenne r).Prime) →
    ∀ b < (∏ r ∈ T, r), b.Coprime ((∏ r ∈ T, r)) → ∃ A : ℕ,
    ∀ (n : ℕ) (S : Finset ℕ) (t : ℕ),
    let a := padicValNat 2 n
    (Erdos1052.IsUnitaryPerfect n ∧
      ¬ Squarefree (n / 2 ^ a) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 ∧
      4 ∣ a ∧
      3 ∣ n ∧
      5 ∣ n ∧
      7 ∣ n ∧
      19 ∣ n ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
      16 ∣ a ∧
      a % 64 ≠ 32 ∧
      31 ∣ n ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) ∧
      223 ∣ n ∧
      607 ∣ n ∧
      3967 ∣ n ∧
      48 ≤ a ∧
      ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 ∧
      (8191 ∣ n ∨ 7933 ∣ n)) → (∀ r ∈ T, n.factorization (mersenne r) = 1) → a = b + (∏ r ∈ T, r)*t →
    (2^(2*a)-1).Coprime (2^(∏ r ∈ T, r)-1) →
    2^(a)+1 ≡ 2^b*(1+t*(2^(∏ r ∈ T, r)-1))+1 [MOD (2^(∏ r ∈ T, r)-1)^2] →
    a ≤ A

section

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1.H1 := by
  classical
  rintro ⟨k,hk⟩ ⟨j,hj⟩
  refine ⟨k+j+1, fun L => ?_⟩
  let idx := fun p : ℕ => (p+1).factorization 2
  let U := (Finset.range (L+1)).image idx
  let F := fun T : Finset ℕ => if h : T.card = k+1 ∧ (∀ r ∈ T, r.Prime ∧ Odd r ∧ (mersenne r).Prime) then
    (hk T h.1 h.2).choose else 0
  let G := fun (T : Finset ℕ) (b : ℕ) =>
    if h : (T.card = j+1 ∧ (∀ r ∈ T, r.Prime ∧ Odd r ∧ (mersenne r).Prime)) ∧ b < (∏ r ∈ T, r) ∧ b.Coprime ((∏ r ∈ T, r)) then
      (hj T h.1.1 h.1.2 b h.2.1 h.2.2).choose else 0
  let cap := fun T : Finset ℕ => max (F T) ((Finset.range ((∏ r ∈ T, r))).sup (G T))
  refine ⟨U.powerset.sup cap, ?_⟩
  intro n hn hnonsq S hS hlarge hbudget h4 h3 h5 h7 h19 hsup h16 h64 h31 hsmall h223 h607 h3967 h48 hthin hbranch high
  have he : (Erdos1052.IsUnitaryPerfect n ∧
      ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 ∧
      4 ∣ padicValNat 2 n ∧
      3 ∣ n ∧
      5 ∣ n ∧
      7 ∣ n ∧
      19 ∣ n ∧
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
      16 ∣ padicValNat 2 n ∧
      padicValNat 2 n % 64 ≠ 32 ∧
      31 ∣ n ∧
      (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) ∧
      223 ∣ n ∧
      607 ∣ n ∧
      3967 ∣ n ∧
      48 ≤ padicValNat 2 n ∧
      ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 ∧
      (8191 ∣ n ∨ 7933 ∣ n)) := ⟨hn,hnonsq,hS,hlarge,hbudget,h4,h3,h5,h7,h19,hsup,h16,h64,h31,hsmall,h223,h607,h3967,h48,hthin,hbranch⟩
  clear hnonsq hS hlarge hbudget h4 h3 h5 h7 h19 hsup h64 h31 hsmall h223 h607 h3967 hthin hbranch
  let a := padicValNat 2 n
  let P := (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ L)).filter
    (fun p => p+1 = 2^(idx p))
  change P.card ≤ k+j+1
  have dataP {p : ℕ} (hp : p ∈ P) : p.Prime ∧ n.factorization p = 1 ∧ p ≤ L ∧ mersenne (idx p) = p := by
    obtain ⟨h,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨pn,_,hf,hl⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors pn,hf,hl,by change 2^(idx p)-1 = p; rw [← hm]; exact Nat.add_sub_cancel _ _⟩
  let I := P.image idx
  have eqCard : I.card = P.card := Finset.card_image_of_injOn (by
    intro p hp q hq heq
    rw [← (dataP hp).2.2.2, ← (dataP hq).2.2.2, heq])
  have memU : I ⊆ U := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr ⟨p,Finset.mem_range.mpr (Nat.lt_succ_of_le (dataP hp).2.2.1),rfl⟩
  let J := I.erase 2
  have cardJ : I.card ≤ J.card+1 := by
    by_cases h : 2 ∈ I
    · exact (Finset.card_erase_add_one h).symm.le
    · simp [J, Finset.erase_eq_of_notMem h]
  have get {T : Finset ℕ} (ht : T ⊆ J) : (∀ r ∈ T, r.Prime ∧ Odd r ∧ (mersenne r).Prime) ∧ (∀ r ∈ T, n.factorization (mersenne r) = 1) ∧ T ∈ U.powerset := by
    have each {r : ℕ} (hr : r ∈ T) : r.Prime ∧ Odd r ∧ (mersenne r).Prime ∧ n.factorization (mersenne r) = 1 := by
      obtain ⟨not2,hrI⟩ := Finset.mem_erase.mp (ht hr)
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hrI
      obtain ⟨pp,hf,_,hm⟩ := dataP hp
      have prime : (mersenne (idx p)).Prime := by rw [hm]; exact pp
      exact ⟨prime.of_mersenne,prime.of_mersenne.odd_of_ne_two not2,prime,by rw [hm]; exact hf⟩
    exact ⟨fun _ h => ⟨(each h).1,(each h).2.1,(each h).2.2.1⟩,
      fun _ h => (each h).2.2.2, Finset.mem_powerset.mpr (ht.trans ((Finset.erase_subset 2 I).trans memU))⟩
  let R := J.filter (fun r => r ∣ a)
  let C := J.filter (fun r => ¬r ∣ a)
  have rBound : R.card ≤ k := by
    by_contra! bad
    obtain ⟨T,ht,ct⟩ := Finset.exists_subset_card_eq (show k+1 ≤ R.card from bad)
    obtain ⟨vt,ot,ut⟩ := get (ht.trans (Finset.filter_subset _ _))
    have da : (∏ r ∈ T, r) ∣ a := Finset.prod_dvd_of_isRelPrime
      (fun r hr s hs ne => Nat.coprime_iff_isRelPrime.mp (distinct_coprime (vt r hr).1 (vt s hs).1 ne))
      (fun r hr => (Finset.mem_filter.mp (ht hr)).2)
    obtain ⟨t,et⟩ := da
    rw [Nat.mul_comm] at et
    have od : Odd ((∏ r ∈ T, r)) := Finset.prod_induction _ Odd (fun _ _ u v => u.mul v)
      (by decide) (fun r hr => (vt r hr).2.1)
    have hd := Nat.mul_dvd_mul_left (2^t+1) (blocks_in_component T vt (t := t))
    rw [block_eq od, ← pow_mul, ← et] at hd
    have apos : 0 < a := lt_of_lt_of_le (by decide : 0 < 48) h48
    have bin := binary_divides hn apos
    have nBound := (hk T ct vt).choose_spec n S t he ot et (hd.trans bin) (all_witnesses T vt et h16 apos bin)
    have f : F T = (hk T ct vt).choose := dif_pos ⟨ct,vt⟩
    have le : F T ≤ U.powerset.sup cap := (le_max_left _ _).trans (Finset.le_sup (f := cap) ut)
    rw [← f] at nBound
    exact high.not_ge (nBound.trans le)
  have cBound : C.card ≤ j := by
    by_contra! bad
    obtain ⟨T,ht,ct⟩ := Finset.exists_subset_card_eq (show j+1 ≤ C.card from bad)
    obtain ⟨vt,ot,ut⟩ := get (ht.trans (Finset.filter_subset _ _))
    let d := (∏ r ∈ T, r)
    have dp : 0 < d := Finset.prod_pos fun r hr => (vt r hr).1.pos
    have cop : d.Coprime a := Nat.coprime_prod_left_iff.mpr fun r hr =>
      (vt r hr).1.coprime_iff_not_dvd.mpr ((Finset.mem_filter.mp (ht hr)).2)
    have odd : Odd d := Finset.prod_induction _ Odd (fun _ _ u v => u.mul v)
      (by decide) (fun r hr => (vt r hr).2.1)
    let b := a%d
    have bSmall : b < d := Nat.mod_lt _ dp
    have cb : b.Coprime d := by
      change Nat.gcd (a%d) d = 1
      rw [← Nat.gcd_rec]; exact cop.gcd_eq_one
    have eqA := (Nat.mod_add_div a d).symm
    have sep : (2^(2*a)-1).Coprime (2^d-1) := by
      change Nat.gcd (2^(2*a)-1) (2^d-1) = 1
      rw [Nat.pow_sub_one_gcd_pow_sub_one, ((Nat.coprime_two_left.mpr odd).mul_left cop.symm).gcd_eq_one]
      decide
    have lift := lift_progression d (a/d) b
    change 2^(a%d+d*(a/d))+1 ≡ _ [MOD _] at lift
    rw [Nat.mod_add_div] at lift
    have nBound := (hj T ct vt b bSmall cb).choose_spec n S (a/d) he ot eqA sep lift
    have g : G T b = (hj T ct vt b bSmall cb).choose := dif_pos ⟨⟨ct,vt⟩,bSmall,cb⟩
    have le1 : G T b ≤ (Finset.range d).sup (G T) := Finset.le_sup (Finset.mem_range.mpr bSmall)
    have le2 : (Finset.range d).sup (G T) ≤ U.powerset.sup cap :=
      (le_max_right _ _).trans (Finset.le_sup (f := cap) ut)
    rw [← g] at nBound
    exact high.not_ge (nBound.trans (le1.trans le2))
  have count : R.card+C.card = J.card := Finset.card_filter_add_card_filter_not _
  rw [← eqCard]
  exact cardJ.trans (Nat.add_le_add_right (count ▸ Nat.add_le_add rBound cBound) 1)

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1
