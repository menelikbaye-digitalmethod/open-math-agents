import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3_H1_R1

/-! Let a and e be the exponents of 2 and 19. This split uses the distribution of the factors of 19
among the simple-prime successors, separately from the support search in PR 81896.

When 64 ≤ e and a ≤ 2e, put T = 19^(e/2−1). Above the binary seed, the large simple primes
must divide 19^e+1 or a larger successor. If two successors supply T each, the product over
this range gives an integer strictly between 361 and 362. A separate chain argument at the
half-exponent rules out even a single successor supplying 19^(e/2). Thus two contributions of one
force at least three further suppliers. The small binary case with e<64 already gives a≤64.
The unitary product identities and the growth of simple-prime successors are from the merged
ancestor reductions. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3_H1_R1_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le kernel_balance_one mod_four_of_dvd_one_add_pow_even)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Candidates whose binary exponent exceeds twice the exponent of 19. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ padicValNat 2 n →
    ¬ 13 ∣ n →
    (∃ C ∈ ([{7, 31, 37, 61, 73}, {7, 31, 37, 61, 127}, {7, 31, 37, 61, 151},
      {7, 31, 37, 73, 127}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → 2*n.factorization 19 < padicValNat 2 n → padicValNat 2 n ≤ A

/-- In the remaining regime, the admitted nineteen-adic contributions must be dispersed. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ padicValNat 2 n →
    ¬ 13 ∣ n →
    (∃ C ∈ ([{7, 31, 37, 61, 73}, {7, 31, 37, 61, 127}, {7, 31, 37, 61, 151},
      {7, 31, 37, 73, 127}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → padicValNat 2 n ≤ 2*n.factorization 19 → 64 ≤ n.factorization 19 →
    (let D := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 19 ∧ 19 ∣ p+1)
     (∀ p ∈ D, (p+1).factorization 19 < n.factorization 19/2) ∧
     (∀ p ∈ D, ∀ q ∈ D, 19^(n.factorization 19/2-1) ∣ p+1 → 19^(n.factorization 19/2-1) ∣ q+1 → p=q) ∧
     (∀ x ∈ D, ∀ y ∈ D, x ≠ y → (x+1).factorization 19=1 → (y+1).factorization 19=1 → 5 ≤ D.card)) →
    padicValNat 2 n ≤ A

theorem not_square_source {T p : ℕ} (large : 5 ≤ T) (residue : T % 4 = 1)
    (odd : p % 2 = 1) (near : (∃ b c : ℕ, 0 < c ∧ c < b ∧ b % 2 = 0 ∧ p+c = T*b)) : ¬ p ∣ T^2+1 := by
  obtain ⟨b, c, hc, hcb, evenB, relation⟩ := near
  rintro ⟨s, hs⟩
  have evenSquare : (T^2+1) % 2 = 0 := by
    have hT : T % 2 = 1 := by omega
    rw [Nat.add_mod, pow_two, Nat.mul_mod, hT]
  have hs2 : 2 ≤ s := by
    by_contra! low
    interval_cases s
    · simp at hs
    · simp only [mul_one] at hs
      rw [hs] at evenSquare
      omega
  have identity : T * (s*b) = T*T + (s*c+1) := by
    calc T * (s*b) = (p+c)*s := by rw [relation]; ring
         _ = T*T + (s*c+1) := by rw [add_mul, ← hs]; ring
  have divSum : T ∣ T*T + (s*c+1) := ⟨s*b, identity.symm⟩
  have divLast : T ∣ s*c+1 := (Nat.dvd_add_iff_right (dvd_mul_right T T)).mpr divSum
  obtain ⟨d, hd⟩ := divLast
  have sb : s*b = T+d := Nat.eq_of_mul_eq_mul_left (by omega : 0<T) (by rw [mul_add, identity, hd])
  have sep := Nat.mul_le_mul_left s (show c+1 ≤ b by omega)
  rw [Nat.mul_add, Nat.mul_one] at sep
  have d1 : d = 1 := by
    by_cases zero : d = 0
    · subst d; simp at hd
    by_contra neq
    have d2 : 2 ≤ d := by omega
    have growth : T+d ≤ T*d := by
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 2 ≤ T by omega)
      obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le d2
      rw [hu,hv]
      nlinarith
    omega
  subst d
  simp only [mul_one] at hd
  have s2 : s = 2 := by omega
  subst s
  omega

theorem starts {T p : ℕ} (hT : T % 4 = 1) (odd : p % 2 = 1) (divides : T ∣ p+1) : (∃ b c : ℕ, 0 < c ∧ c < b ∧ b % 2 = 0 ∧ p+c = T*b) := by
  obtain ⟨b, hb⟩ := divides
  have mod2 : T % 2 = 1 := by omega
  have evenB : b % 2 = 0 := by
    calc b % 2 = (T*b) % 2 := by rw [Nat.mul_mod,mod2,one_mul,Nat.mod_mod]
         _ = (p+1) % 2 := by rw [hb]
         _ = 0 := by omega
  have pos : 0 < b := by
    by_contra! zero
    have hb0 : b = 0 := by omega
    simp [hb0] at hb
  exact ⟨b, 1, by decide, by omega, evenB, hb⟩

theorem propagates {T p q : ℕ} (near : (∃ b c : ℕ, 0 < c ∧ c < b ∧ b % 2 = 0 ∧ p+c = T*b)) (hp : p.Prime) (p2 : p ≠ 2)
    (hq : q.Prime) (q2 : q ≠ 2) (divides : p ∣ q+1) : (∃ b c : ℕ, 0 < c ∧ c < b ∧ b % 2 = 0 ∧ q+c = T*b) := by
  obtain ⟨b,c,hc,hcb,evenB,relation⟩ := near
  have growth := two_mul_le hp p2 hq q2 divides
  obtain ⟨k,hk⟩ := divides
  have k2 : 2 ≤ k := by
    by_contra! low
    have := hp.two_le
    interval_cases k <;> simp_all <;> omega
  refine ⟨k*b,k*c+1,by omega,?_,?_,?_⟩
  · have sep := Nat.mul_le_mul_left k (show c+1 ≤ b by omega)
    rw [Nat.mul_add,Nat.mul_one] at sep
    omega
  · rw [Nat.mul_mod,evenB,mul_zero,Nat.zero_mod]
  · calc q+(k*c+1) = (q+1)+k*c := by ring
         _ = k*(p+c) := by rw [hk]; ring
         _ = T*(k*b) := by rw [relation]; ring

theorem reaches_binary_factor {a T : ℕ} {P : Finset ℕ} (large : 5 ≤ T) (residue : T % 4 = 1)
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+T^2)*(∏ p ∈ P, (p+1)) = 2^(a+1)*T^2*(∏ p ∈ P,p))
    {q : ℕ} (hq : q ∈ P) (contribution : T ∣ q+1) : ∃ r ∈ P, q ≤ r ∧ r ∣ 2^a+1 := by
  classical
  let S := P.filter fun p => q ≤ p ∧ (∃ b c : ℕ, 0 < c ∧ c < b ∧ b % 2 = 0 ∧ p+c = T*b)
  have start : q ∈ S := mem_filter.mpr ⟨hq, le_rfl, starts residue
    (Nat.odd_iff.mp ((primes q hq).1.odd_of_ne_two (primes q hq).2)) contribution⟩
  let r := S.max' ⟨q,start⟩
  obtain ⟨hr,qr,near⟩ := mem_filter.mp (S.max'_mem ⟨q,start⟩)
  have rp := primes r hr
  have rhs : r ∣ 2^(a+1)*T^2*(∏ p ∈ P,p) := (dvd_prod_of_mem (fun p : ℕ => p) hr).mul_left _
  rw [← balance] at rhs
  rcases rp.1.dvd_mul.mp rhs with seeds | shifted
  · rcases rp.1.dvd_mul.mp seeds with binary | square
    · exact ⟨r,hr,qr,binary⟩
    · exact False.elim (not_square_source large residue (Nat.odd_iff.mp (rp.1.odd_of_ne_two rp.2)) near
        (by simpa [add_comm] using square))
  · obtain ⟨p,hp,supplies⟩ := (Prime.dvd_finsetProd_iff rp.1.prime _).mp shifted
    obtain ⟨pp,p2⟩ := primes p hp
    have twice := two_mul_le rp.1 rp.2 pp p2 supplies
    have rise : r < p := by have := rp.1.two_le; omega
    have later : p ∈ S := mem_filter.mpr ⟨hp, qr.trans rise.le, propagates near rp.1 rp.2 pp p2 supplies⟩
    exact False.elim ((not_lt_of_ge (Finset.le_max' S p later)) rise)

theorem nineteen_supplier {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 19) (four : 4 ∣ n.factorization 19)
    (prime : q.Prime) (q2 : q ≠ 2) (q19 : q ≠ 19) (qd : q ∣ n)
    (contribution : 19^(n.factorization 19/2) ∣ q+1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ q ≤ r ∧ r ∣ 2^padicValNat 2 n+1 := by
  have hz : Nat.Prime 19 := by decide
  obtain ⟨dz,simple⟩ := simple_of_unique_repeated h.2.ne' single
  obtain ⟨primes,balance⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,dz,h.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({19} : Finset ℕ))
  have qP : q ∈ P := by simp [P, Nat.mem_primeFactors,h.2.ne',prime,q2,q19,qd]
  have positive := hz.factorization_pos_of_dvd h.2.ne' dz
  obtain ⟨u,hu⟩ := four
  let T := 19^(n.factorization 19/2)
  have half : n.factorization 19/2 = 2*u := by omega
  have square : 19^n.factorization 19 = T^2 := by
    rw [show n.factorization 19 = (n.factorization 19/2)*2 by omega, pow_mul]
  have size : 5 ≤ T := (by decide : 5 ≤ 19^1).trans (Nat.pow_le_pow_right (by decide : 0<19) (by omega))
  have residue : T % 4 = 1 := by
    change 19^(n.factorization 19/2)%4 = 1
    rw [half,pow_mul,Nat.pow_mod]
    norm_num
  rw [square] at balance
  obtain ⟨r,hr,rise,binary⟩ := reaches_binary_factor size residue primes balance qP contribution
  exact ⟨r,(primes r hr).1,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hr).1),rise,binary⟩

theorem half_exponent_bound {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 19) (four : 4 ∣ n.factorization 19)
    (prime : q.Prime) (q2 : q ≠ 2) (q19 : q ≠ 19) (qd : q ∣ n)
    (contribution : 19^(n.factorization 19/2) ∣ q+1) :
    2 * n.factorization 19 < padicValNat 2 n := by
  obtain ⟨r, _, _, qr, source⟩ := nineteen_supplier h single four prime q2 q19 qd contribution
  have rle := Nat.le_of_dvd (Nat.succ_pos _) source
  have block := Nat.le_of_dvd (Nat.succ_pos _) contribution
  have d19 := (dvd_pow_self 19 (by decide : 2 ≠ 0)).trans ((single 19).mpr rfl).2.2
  have pos := (by decide : Nat.Prime 19).factorization_pos_of_dvd h.2.ne' d19
  obtain ⟨u, hu⟩ := four
  obtain ⟨j,hj⟩ : ∃ j, n.factorization 19/2 = j+1 := ⟨n.factorization 19/2-1,by omega⟩
  have gap : 16^(j+1)+2 < 19^(j+1) := by
    have compare := Nat.pow_le_pow_left (by decide : 16 ≤ 19) j
    have one : 1 ≤ (19 : ℕ)^j := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (19 : ℕ)) j)
    rw [pow_succ,pow_succ]
    omega
  by_contra! small
  have compare := Nat.pow_le_pow_right (by decide : 0<2) small
  have binaryPower : 2^(2*n.factorization 19) = 16^(j+1) := by
    rw [show 2*n.factorization 19 = 4*(j+1) by omega, pow_mul]
    norm_num
  rw [binaryPower] at compare
  rw [hj] at block
  omega

theorem required_exponent {a e : ℕ} {P : Finset ℕ} (evenA : Even a) (epos : 0 < e)
    (balance : (2^a+1)*(1+19^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*19^e*(∏ q ∈ P, q)) :
    e ≤ ∑ q ∈ P, (q+1).factorization 19 := by
  have prime : Nat.Prime 19 := by decide
  have notBinary : ¬ 19 ∣ 2^a+1 := by
    intro hd
    have shifted : 19 ∣ 1 + 2^a := by rwa [Nat.add_comm 1]
    have eq := mod_four_of_dvd_one_add_pow_even (p := 2) prime (by decide) evenA shifted
    norm_num at eq
  have notRepeated : ¬ 19 ∣ 1+19^e := by
    intro hd
    have shifted : 19 ∣ 19^e+1 := by simpa [add_comm] using hd
    exact (by decide : ¬ 19 ∣ 1) ((Nat.dvd_add_iff_right (dvd_pow_self 19 epos.ne')).mpr shifted)
  have cop : Nat.Coprime 19 ((2^a+1)*(1+19^e)) :=
    prime.coprime_iff_not_dvd.mpr fun hd => (prime.dvd_mul.mp hd).elim notBinary notRepeated
  have whole : 19^e ∣ (2^a+1)*(1+19^e)*(∏ q ∈ P, (q+1)) := by
    rw [balance]
    exact (dvd_mul_left (19^e) (2^(a+1))).mul_right _
  have part := (cop.pow_left e).dvd_of_dvd_mul_left whole
  have nonzero : (∏ q ∈ P, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero q
  have bound := (prime.pow_dvd_iff_le_factorization nonzero).mp part
  rwa [Nat.factorization_prod_apply (g := fun q : ℕ => q+1) (fun q _ => Nat.succ_ne_zero q)] at bound

theorem no_integer_in_tail {m z : ℕ} {δ R : ℚ} (deltaPos : 0 < δ) (deltaSmall : δ ≤ 1/10000)
    (lower : 1 ≤ R) (upper : R ≤ (10001/10000 : ℚ)^m)
    (binary : 2^m ≤ z) (identity : (z : ℚ) = (361+δ)*R) : False := by
  let H : ℚ := 10001/10000
  have zUpper : (z : ℚ) ≤ (361+1/10000)*H^m := by
    rw [identity]
    exact mul_le_mul (by linarith) upper (by linarith) (by norm_num)
  have scale : (3/2:ℚ)^m * H^m ≤ 2^m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num [H]) (by norm_num [H]) m
  have budget : (3/2:ℚ)^m ≤ 361+1/10000 := by
    by_contra! bad
    have positive : 0 < H^m := pow_pos (by norm_num [H]) _
    have overBudget := mul_lt_mul_of_pos_right bad positive
    have powers : (2:ℚ)^m ≤ z := by exact_mod_cast binary
    exact (not_lt_of_ge (scale.trans (powers.trans zUpper))) overBudget
  have few : m ≤ 14 := by
    by_contra! many
    have growth := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) (show 15 ≤ m by omega)
    exact (not_lt_of_ge (growth.trans budget)) (by norm_num)
  have upperInt : (z:ℚ) < 362 := by
    have powers := pow_le_pow_right₀ (by norm_num [H] : (1:ℚ) ≤ H) few
    exact lt_of_le_of_lt (zUpper.trans (mul_le_mul_of_nonneg_left powers (by norm_num))) (by norm_num [H])
  have lowerInt : (361:ℚ) < z := by
    rw [identity]
    have growth := mul_le_mul_of_nonneg_left lower (show 0 ≤ 361+δ by linarith)
    linarith only [growth,deltaPos]
  have hi : z < 362 := by exact_mod_cast upperInt
  have lo : 361 < z := by exact_mod_cast lowerInt
  omega

theorem excludes_tail {U : Finset ℕ} {B : ℕ} (big : 10000 ≤ B)
    (high : ∀ q ∈ U, 10000 ≤ q) :
    ¬ (2^U.card*B*(∏ q ∈ U, q)) ∣ (361*B+1)*(∏ q ∈ U, (q+1)) := by
  rintro ⟨w, hw⟩
  let z := 2^U.card*w
  have numeratorPos : 0 < (361*B+1)*(∏ q ∈ U, (q+1)) :=
    Nat.mul_pos (Nat.succ_pos _) (Finset.prod_pos fun q _ => Nat.succ_pos q)
  have wpos : 0 < w := by
    by_contra! low
    have w0 : w=0 := by omega
    rw [hw,w0,mul_zero] at numeratorPos
    omega
  have natIdentity : (361*B+1)*(∏ q ∈ U, (q+1)) = B*(∏ q ∈ U, q)*z := by
    rw [hw]; dsimp [z]; ring
  have ratIdentity := congrArg (Nat.cast : ℕ → ℚ) natIdentity
  push_cast at ratIdentity
  have bpos : 0 < (B:ℚ) := by exact_mod_cast (show 0 < B by omega)
  have denominator : 0 < ∏ q ∈ U, (q:ℚ) := Finset.prod_pos fun q hq => by
    have := high q hq
    exact_mod_cast (show 0 < q by omega)
  let R : ℚ := ∏ q ∈ U, ((q:ℚ)+1)/(q:ℚ)
  have identity : (z:ℚ) = (361+1/(B:ℚ))*R := by
    dsimp only [R]
    rw [Finset.prod_div_distrib]
    field_simp [bpos.ne',denominator.ne'] <;> nlinarith only [ratIdentity]
  have lower : 1 ≤ R := by
    apply Finset.one_le_prod
    intro q hq
    have qlo : (10000:ℚ) ≤ q := by exact_mod_cast high q hq
    apply (le_div_iff₀ (by linarith : (0:ℚ)<q)).mpr
    linarith
  have upper : R ≤ (10001/10000:ℚ)^U.card := by
    calc ∏ q ∈ U, ((q:ℚ)+1)/(q:ℚ) ≤ ∏ _ ∈ U, (10001/10000:ℚ) := by
           refine Finset.prod_le_prod (fun q _ => by positivity) fun q hq => ?_
           have qlo : (10000:ℚ) ≤ q := by exact_mod_cast high q hq
           apply (div_le_iff₀ (by linarith : (0:ℚ)<q)).mpr
           linarith
         _ = _ := by simp [div_pow]
  exact no_integer_in_tail (by positivity : 0<1/(B:ℚ))
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast big)) lower upper
    (Nat.le_mul_of_pos_right _ wpos) identity

theorem exponent_estimates {a e : ℕ} (evenE : Even e) (large : 64 ≤ e) (small : a ≤ 2*e) :
    let T := 19^(e/2-1)
    10002 ≤ T ∧ (2^a+1)+1 < T ∧ 19^e = 361*T^2 := by
  obtain ⟨u,hu⟩ := evenE
  let j := e/2-32
  have half : e/2=32+j := by dsimp [j]; omega
  have power : 2^(2*e) = 16^32*16^j := by
    calc 2^(2*e) = 2^(4*(32+j)) := by congr 1; omega
         _ = 16^32*16^j := by rw [pow_mul, pow_add]; norm_num
  have upper := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) small
  have base : 16^32+3 ≤ (19:ℕ)^31 := by decide +kernel
  have increase := Nat.pow_le_pow_left (by decide : (16:ℕ)≤19) j
  have comparison := Nat.mul_le_mul base increase
  have positive : 0 < (16:ℕ)^j := pow_pos (by decide) _
  have exp : e/2-1=31+j := by omega
  refine ⟨Nat.le_trans (by decide : 10002≤19^4) (Nat.pow_le_pow_right (by decide) (by omega)), ?_, ?_⟩
  · change (2:ℕ)^a+1+1 < 19^(e/2-1)
    rw [exp, pow_add]
    rw [power] at upper
    rw [Nat.add_mul] at comparison
    omega
  · change 19^e=361*(19^(e/2-1))^2
    calc 19^e = 19^((e/2-1)*2+2) := by congr 1; omega
         _ = _ := by rw [pow_add,pow_mul]; ring

/-- For primes above the binary seed, all incoming factors come from the other seed or a larger prime. -/
theorem no_two_high_successors {k A M : ℕ} {P : Finset ℕ} (large : 10002 ≤ 19^k) (apos : 0 < A) (below : A+1 < 19^k)
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : A*(361*(19^k)^2+1)*(∏ p ∈ P, (p+1)) = M*(∏ p ∈ P,p))
    {q r : ℕ} (hq : q ∈ P) (hr : r ∈ P) (dq : 19^k ∣ q+1) (dr : 19^k ∣ r+1) : q=r := by
  by_contra neq
  let T := 19^k
  let U := P.filter fun p => T ≤ p+1
  let S := ∏ p ∈ U, (p+1)
  let W := (361*T^2+1)*S
  change 10002 ≤ T at large
  have high (p : ℕ) (hp : p ∈ U) : 10000 ≤ p := by
    have cutoff := (mem_filter.mp hp).2
    omega
  have simple (p : ℕ) (hp : p ∈ U) := primes p (mem_filter.mp hp).1
  have qU : q ∈ U := mem_filter.mpr ⟨hq, Nat.le_of_dvd (Nat.succ_pos _) dq⟩
  have rU : r ∈ U := mem_filter.mpr ⟨hr, Nat.le_of_dvd (Nat.succ_pos _) dr⟩
  have oddDivisors : (∏ p ∈ U, p) ∣ W := by
    apply Finset.prod_primes_dvd W (fun p hp => (simple p hp).1.prime)
    intro p hp
    have cutoff := (mem_filter.mp hp).2
    change A+1 < T at below
    have pr := (simple p hp).1
    have src : p ∣ M*(∏ i ∈ P,i) := (dvd_prod_of_mem (fun i : ℕ => i) (mem_filter.mp hp).1).mul_left _
    rw [←balance] at src
    rcases pr.dvd_mul.mp src with seeds | shifted
    · rcases pr.dvd_mul.mp seeds with binary | other
      · have bound := Nat.le_of_dvd apos binary
        omega
      · exact other.mul_right _
    · obtain ⟨s,hs,edge⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp shifted
      have twice := two_mul_le pr (simple p hp).2 (primes s hs).1 (primes s hs).2 edge
      have su : s ∈ U := mem_filter.mpr ⟨hs, by omega⟩
      exact (edge.trans (dvd_prod_of_mem (fun i : ℕ => i+1) su)).mul_left _
  have twos : 2^U.card ∣ S := by
    have each (p : ℕ) (hp : p ∈ U) : 2 ∣ p+1 := by
      have odd := Nat.odd_iff.mp ((simple p hp).1.odd_of_ne_two (simple p hp).2)
      omega
    simpa [S] using prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p : ℕ => p+1) each
  have sub : ({q,r} : Finset ℕ) ⊆ U := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have pair : (q+1)*(r+1) ∣ S := by
    simpa [S,prod_pair neq] using prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) sub
  have blocks : T^2 ∣ S := by simpa only [pow_two] using (Nat.mul_dvd_mul dq dr).trans pair
  have disjoint : Nat.Coprime (2^U.card) (T^2) :=
    ((((by decide : Nat.Coprime 2 19).pow_left U.card).pow_right k).pow_right 2)
  have supplied : 2^U.card*T^2 ∣ W := (disjoint.mul_dvd_of_dvd_of_dvd twos blocks).mul_left _
  have independent : Nat.Coprime (2^U.card*T^2) (∏ p ∈ U,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have pr := (simple p hp).1
    have size := high p hp
    have c2 := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
    have c19 := (Nat.coprime_primes (by decide : Nat.Prime 19) pr).mpr (by omega)
    exact (c2.pow_left _).mul_left ((c19.pow_left k).pow_left 2)
  have all := independent.mul_dvd_of_dvd_of_dvd supplied oddDivisors
  have bigBlock : 10000 ≤ T^2 := (by omega : 10000≤T).trans (Nat.le_self_pow (by decide) T)
  exact excludes_tail bigBlock high all

theorem unique_near_half {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 19)
    (evenE : Even (n.factorization 19)) (large : 64 ≤ n.factorization 19)
    (small : padicValNat 2 n ≤ 2*n.factorization 19)
    (qSimple : q.Prime ∧ q ≠ 2 ∧ q ≠ 19 ∧ q ∣ n)
    (rSimple : r.Prime ∧ r ≠ 2 ∧ r ≠ 19 ∧ r ∣ n)
    (dq : 19^(n.factorization 19/2-1) ∣ q+1) (dr : 19^(n.factorization 19/2-1) ∣ r+1) : q=r := by
  obtain ⟨d19, simple⟩ := simple_of_unique_repeated h.2.ne' single
  obtain ⟨primes, balance⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),d19,h.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  obtain ⟨size,cutoff,square⟩ := exponent_estimates evenE large small
  have seed : 1+19^n.factorization 19 = 361*(19^(n.factorization 19/2-1))^2+1 := by
    rw [square, Nat.add_comm 1]
  rw [seed] at balance
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({19} : Finset ℕ))
  have inP (p : ℕ) (hp : p.Prime ∧ p ≠ 2 ∧ p ≠ 19 ∧ p ∣ n) : p ∈ P := by
    rcases hp with ⟨pr,odd,other,divides⟩
    simp [P, Nat.mem_primeFactors, h.2.ne', pr, odd, other, divides]
  exact no_two_high_successors size (Nat.succ_pos _) cutoff primes balance (inP q qSimple) (inP r rSimple) dq dr

theorem count_five {D : Finset ℕ} {v : ℕ → ℕ} {e x y : ℕ} (large : 64 ≤ e)
    (budget : e ≤ ∑ p ∈ D, v p) (cap : ∀ p ∈ D, v p ≤ e/2-1)
    (unique : ∀ p ∈ D, ∀ q ∈ D, e/2-1 ≤ v p → e/2-1 ≤ v q → p=q)
    (hx : x ∈ D) (hy : y ∈ D) (distinct : x ≠ y) (vx : v x = 1) (vy : v y = 1) : 5 ≤ D.card := by
  by_contra! few
  let R := (D.erase x).erase y
  have keep : y ∈ D.erase x := mem_erase.mpr ⟨distinct.symm,hy⟩
  have room : R.card ≤ 2 := by
    have a := card_erase_add_one hx
    have b := card_erase_add_one keep
    change R.card+1 = _ at b
    omega
  have inD {p : ℕ} (hp : p ∈ R) : p ∈ D := mem_of_mem_erase (mem_of_mem_erase hp)
  have mass : e ≤ (∑ p ∈ R, v p)+2 := by
    have a := sum_erase_add (f:=v) D hx
    have b := sum_erase_add (f:=v) (D.erase x) keep
    change (∑ p ∈ R, v p) + v y = _ at b
    omega
  have exactlyTwo : R.card = 2 := by
    by_contra diff
    have one : R.card ≤ 1 := by omega
    have limited : (∑ p ∈ R, v p) ≤ R.card*(e/2-1) := by
      simpa using (sum_le_sum (fun p hp => cap p (inD hp)) : (∑ p ∈ R, v p) ≤ ∑ _ ∈ R, (e/2-1))
    have maximum := Nat.mul_le_mul_right (e/2-1) one
    simp only [one_mul] at maximum
    omega
  obtain ⟨p,q,ne,pair⟩ := card_eq_two.mp exactlyTwo
  have hp : p ∈ D := inD (by rw [pair]; simp)
  have hq : q ∈ D := inD (by rw [pair]; simp)
  rw [pair, sum_pair ne] at mass
  have vp := cap p hp
  have vq := cap q hq
  exact ne (unique p hp q hq (by omega) (by omega))

theorem five_suppliers {n x y : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=19) (four : 4 ∣ n.factorization 19)
    (evenA : Even (padicValNat 2 n)) (large : 64 ≤ n.factorization 19) (small : padicValNat 2 n ≤ 2*n.factorization 19)
    (hx : x ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 19 ∧ 19 ∣ p+1))) (hy : y ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 19 ∧ 19 ∣ p+1))) (distinct : x≠y)
    (vx : (x+1).factorization 19=1) (vy : (y+1).factorization 19=1) : 5 ≤ ((n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 19 ∧ 19 ∣ p+1))).card := by
  let e := n.factorization 19
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({19} : Finset ℕ))
  have hz : Nat.Prime 19 := by decide
  obtain ⟨d19, rest⟩ := simple_of_unique_repeated h.2.ne' single
  obtain ⟨primes,balance⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,d19,h.2.ne'⟩) (by decide) rest
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have eqD : (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 19 ∧ 19 ∣ p+1)) = P.filter (fun q => 19 ∣ q+1) := by
    ext q; simp [P, and_assoc, and_left_comm, and_comm]
  have info (q : ℕ) (hq : q ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 19 ∧ 19 ∣ p+1))) : q.Prime ∧ q ≠ 2 ∧ q ≠ 19 ∧ q ∣ n := by
    obtain ⟨pf,q2,q19,_⟩ := mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors pf,q2,q19,Nat.dvd_of_mem_primeFactors pf⟩
  have mass : e ≤ ∑ q ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 19 ∧ 19 ∣ p+1)), (q+1).factorization 19 := by
    have required : e ≤ ∑ q ∈ P, (q+1).factorization 19 := required_exponent evenA (by dsimp [e]; omega) balance
    rw [eqD]
    have same : (∑ q ∈ P.filter (fun p => 19 ∣ p+1), (q+1).factorization 19) = ∑ q ∈ P, (q+1).factorization 19 := by
      apply sum_subset (filter_subset _ _)
      intro q hp missing
      exact Nat.factorization_eq_zero_of_not_dvd fun d => missing (mem_filter.mpr ⟨hp,d⟩)
    rwa [same]
  have evenE : Even e := by obtain ⟨u,hu⟩ := four; exact ⟨2*u,by dsimp [e]; omega⟩
  apply count_five large mass _ _ hx hy distinct vx vy
  · intro q hq
    obtain ⟨pr,q2,q19,dq⟩ := info q hq
    by_contra! tooLarge
    have block := (hz.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr
      (show e/2 ≤ (q+1).factorization 19 by omega)
    exact (not_lt_of_ge small) (half_exponent_bound h single four pr q2 q19 dq block)
  · intro q hq r hr qlarge rlarge
    exact unique_near_half h single evenE large small (info q hq) (info r hr)
      ((hz.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr qlarge)
      ((hz.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr rlarge)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3_H1_R1.H2 := by
  rintro ⟨A, highBound⟩ ⟨B, lowBound⟩
  refine ⟨max 64 (max A B), ?_⟩
  intro n h single e32 h20 h28 h4 notThree not13 core
  by_cases small : padicValNat 2 n ≤ 2*n.factorization 19
  · by_cases large : 64 ≤ n.factorization 19
    · apply le_trans (lowBound n h single e32 h20 h28 h4 notThree not13 core small large ?_)
        ((le_max_right A B).trans (le_max_right _ _))
      let D := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 19 ∧ 19 ∣ p+1)
      have four : 4 ∣ n.factorization 19 := (by decide : 4 ∣ 32).trans (Nat.dvd_of_mod_eq_zero e32)
      have evenE : Even (n.factorization 19) := ⟨n.factorization 19/2,by omega⟩
      have evenA : Even (padicValNat 2 n) := ⟨padicValNat 2 n/2,by omega⟩
      have info (p : ℕ) (hp : p ∈ D) : p.Prime ∧ p ≠ 2 ∧ p ≠ 19 ∧ p ∣ n := by
        obtain ⟨pf,p2,p19,_⟩ := Finset.mem_filter.mp hp
        exact ⟨Nat.prime_of_mem_primeFactors pf,p2,p19,Nat.dvd_of_mem_primeFactors pf⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨pr,p2,p19,pn⟩ := info p hp
        by_contra! heavy
        have block := ((by decide : Nat.Prime 19).pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr heavy
        exact small.not_gt (half_exponent_bound h single four pr p2 p19 pn block)
      · intro p hp q hq dp dq
        exact unique_near_half h single evenE large small (info p hp) (info q hq) dp dq
      · intro x hx y hy xy vx vy
        exact five_suppliers h single four evenA large small hx hy xy vx vy
    · have bound : padicValNat 2 n ≤ 64 := by omega
      exact bound.trans (le_max_left _ _)
  · exact (highBound n h single e32 h20 h28 h4 notThree not13 core (by omega)).trans
      ((le_max_left A B).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3_H1_R1_H2_R2
