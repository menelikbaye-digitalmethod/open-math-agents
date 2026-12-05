import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3
import Mathlib

/-! The failed product bound puts the least repeated odd prime in an explicit window.
In the binary-square case, a factor of the binary exponent can be stripped unless
the prime satisfies the base-two Wieferich congruence. Otherwise an odd supplier
is larger than the least prime. Its cofactor or multiplicative order is restricted. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R3.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R3.H1
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R3

/-- When the product test fails, the least member is in a quadratic search
window. Bernoulli's inequality bounds the product of the reciprocal factors. -/
theorem least_in_window (S : Finset ℕ) (hk : 2 ≤ S.card)
    (bad : ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)) :
    ∃ z ∈ S, (∀ p ∈ S, z ≤ p) ∧ 4*(z+1) < 2101*S.card*(S.card+3) := by
  classical
  have ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let z := S.min' ne
  have zm : z ∈ S := Finset.min'_mem _ _
  have least : ∀ p ∈ S, z ≤ p := fun p hp => Finset.min'_le _ _ hp
  refine ⟨z, zm, least, ?_⟩
  by_contra! large
  apply bad
  have crude : 2101 * S.card * 1 ≤ 2101*S.card*(S.card+3) :=
    Nat.mul_le_mul_left _ (by omega)
  have size (p : ℕ) (hp : p ∈ S) : 128 ≤ p ∧ S.card+3 ≤ p := by
    have := least p hp
    omega
  refine ⟨size, ?_⟩
  let k : ℚ := S.card
  have kpos : 0 < k := by dsimp [k]; exact_mod_cast (show 0 < S.card by omega)
  let d : ℚ := 4/(2101*k)
  have mul_d : 2101*k*d=4 := by dsimp [d]; field_simp
  have k2 : (2:ℚ) ≤ k := by dsimp [k]; exact_mod_cast hk
  have dp : 0 < d := by dsimp [d]; positivity
  have d1 : d < 1 := (div_lt_one (by positivity : 0 < 2101*k)).mpr (by linarith)
  have factor (p : ℕ) (hp : p ∈ S) :
      ((p:ℚ)+1)/((p:ℚ)-2-k) ≤ 1/(1-d) := by
    have hnat := large.trans (Nat.mul_le_mul_left 4 (Nat.succ_le_succ (least p hp)))
    have hr : 2101*k*(k+3) ≤ 4*((p:ℚ)+1) := by dsimp [k]; exact_mod_cast hnat
    have dc : 0 < (p:ℚ)-2-k := by
      have hh : k+3 ≤ (p:ℚ) := by dsimp [k]; exact_mod_cast (size p hp).2
      linarith
    apply (div_le_div_iff₀ dc (by linarith : 0 < 1-d)).mpr
    have step : k+3 ≤ ((p:ℚ)+1)*d := by
      dsimp [d]
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2101*k)]
      linarith only [hr, mul_comm (k+3) (2101*k), mul_comm ((p:ℚ)+1) 4]
    linarith
  have prod := Finset.prod_le_prod (g := fun _ : ℕ => 1/(1-d))
    (fun p (hp : p ∈ S) => div_nonneg (by positivity : 0 ≤ (p:ℚ)+1)
      (by have hh : k+3 ≤ (p:ℚ) := by dsimp [k]; exact_mod_cast (size p hp).2
          linarith : 0 ≤ (p:ℚ)-2-k)) factor
  simp only [Finset.prod_const, one_div, inv_pow] at prod
  change _ ≤ (2101:ℚ)/2097
  apply prod.trans
  have bern := one_add_mul_le_pow (a := -d) (by linarith : -2 ≤ -d) S.card
  change 1+k*(-d) ≤ (1 + -d)^S.card at bern
  rw [← sub_eq_add_neg] at bern
  have low : (2097:ℚ)/2101 ≤ (1-d)^S.card := by linarith
  rw [← one_div, div_le_div_iff₀ (by positivity : 0 < (1-d)^S.card) (by norm_num)]
  linarith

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

theorem strip_seed {a p : ℕ} (hp : p.Prime) (pa : p ∣ a) (hd : p ∣ 2^a+1) :
    p ∣ 2^(a/p)+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at h
  rw [← Nat.div_mul_cancel pa, pow_mul, ZMod.pow_card] at h
  exact (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact h)

/- A finite Wieferich test on the only possible residue class modulo four. -/
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1600000 in
private theorem wieferich_table : ((List.range 4096).all (fun j =>
    let z := 4*j+1
    decide (z ≤ 1 ∨ 2^(z-1) % (z*z) ≠ 1 ∨ z=1093))) = true := by decide +kernel

private theorem seed_table : ((List.range 1092).all (fun r =>
    decide ((2^r+1)%1093 ≠ 0 ∨ (2^r+1)%5=0 ∧ (2^r+1)%29=0))) = true := by decide +kernel

private theorem seed_period (a m : ℕ) (h : 2^1092 ≡ 1 [MOD m]) :
    (2^a+1)%m = (2^(a%1092)+1)%m := by
  apply Nat.ModEq.add_right
  calc
    2^a = 2^(a%1092)*(2^1092)^(a/1092) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2^(a%1092)*1^(a/1092) [MOD m] := (h.pow _).mul_left _
    _ = 2^(a%1092) := by simp

/-- The exceptional binary source must exceed the finite window. The only
Wieferich candidate in it forces both 5 and 29 into the binary component,
but at most one of these smaller primes can lie outside the repeated set. -/
theorem exceptional_large {a z q : ℕ} {S : Finset ℕ} (zp : z.Prime)
    (z2 : z ≠ 2) (least : ∀ r ∈ S, z ≤ r) (even : a%2=0)
    (seed : z ∣ 2^a+1) (lift : z^2 ∣ 2^(z-1)-1)
    (classify : ∀ c, c.Prime → c%3=2 → c ∣ 2^a+1 → c=q ∨ c∈S) :
    16384 ≤ z := by
  by_contra! small
  have mod4 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3.two_order zp z2
    (p := 2) (e := a) (by
      rintro rfl
      have d : z ∣ 2 := by simpa using seed
      exact z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp d))
    (by simpa [add_comm] using seed) 1 (by simpa using Nat.dvd_of_mod_eq_zero even)
  change 4 ∣ z-1 at mod4
  obtain ⟨j,eq⟩ := mod4
  have zpos := zp.two_le
  have rep : 4*j+1=z := by omega
  have tab := (List.all_eq_true.mp wieferich_table) j (List.mem_range.mpr (by omega))
  dsimp only at tab
  rw [decide_eq_true_eq,rep] at tab
  have zlt : 1 < z*z := by nlinarith
  have powcong := (Nat.modEq_iff_dvd' (show 1 ≤ 2^(z-1) by exact Nat.one_le_pow _ _ (by decide))).mpr lift
  change 1%(z^2) = 2^(z-1)%(z^2) at powcong
  rw [pow_two, Nat.mod_eq_of_lt zlt] at powcong
  have eqz : z = 1093 := by rcases tab with h|h|h <;> omega
  rw [eqz] at seed least
  have tb := (List.all_eq_true.mp seed_table) (a%1092)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [decide_eq_true_eq] at tb
  have residues := tb.resolve_left (by
    rw [← seed_period a 1093 (by decide +kernel)]
    exact not_not.mpr (Nat.mod_eq_zero_of_dvd seed))
  have five := classify 5 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero
    ((seed_period a 5 (by decide +kernel)).trans residues.1))
  have twentynine := classify 29 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero
    ((seed_period a 29 (by decide +kernel)).trans residues.2))
  rcases five with h|h <;> rcases twentynine with g|g
  · omega
  · have := least _ g; omega
  · have := least _ h; omega
  · have := least _ h; omega


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 0 ∧
        ∀ t : ℕ, 2^t ∣ n.factorization p → 2^(t+1) ∣ q-1)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ z ∈ S, (∀ r ∈ S, z ≤ r) → 4*(z+1) < 2101*S.card*(S.card+3) →
    z^2 ∣ 2^(padicValNat 2 n)+1 → z ∣ padicValNat 2 n → z ∣ 2^((padicValNat 2 n)/z)+1 →
    (padicValNat 2 n)/z ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 0 ∧
        ∀ t : ℕ, 2^t ∣ n.factorization p → 2^(t+1) ∣ q-1)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ z ∈ S, (∀ r ∈ S, z ≤ r) → 4*(z+1) < 2101*S.card*(S.card+3) →
    z^2 ∣ 2^(padicValNat 2 n)+1 → ¬ z ∣ padicValNat 2 n → z^2 ∣ 2^(z-1)-1 → 16384 ≤ z → 5 ≤ S.card →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 0 ∧
        ∀ t : ℕ, 2^t ∣ n.factorization p → 2^(t+1) ∣ q-1)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ z ∈ S, (∀ r ∈ S, z ≤ r) → 4*(z+1) < 2101*S.card*(S.card+3) →
    ¬ (z^2 ∣ 2^(padicValNat 2 n)+1) → ∀ p ∈ n.primeFactors, n.factorization p = 1 →
    ∀ k : ℕ, 0 < k → p+1 = 2*z*k → z*k ∣ n → 2*z ≤ p+1 →
    (3 ∣ k ↔ p%3=2) → ¬9 ∣ k → padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 0 ∧
        ∀ t : ℕ, 2^t ∣ n.factorization p → 2^(t+1) ∣ q-1)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ z ∈ S, (∀ r ∈ S, z ≤ r) → 4*(z+1) < 2101*S.card*(S.card+3) →
    ¬ (z^2 ∣ 2^(padicValNat 2 n)+1) → ∀ p ∈ S, z < p → z ∣ 1+p^n.factorization p →
    (orderOf (p : ZMod z) ∣ 2*n.factorization p ∧ ¬orderOf (p : ZMod z) ∣ n.factorization p) →
    (∀ t : ℕ, 2^t ∣ n.factorization p → 2^(t+1) ∣ z-1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3.H1 := by
  classical
  rintro ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩ ⟨E,hE⟩
  refine ⟨max (max ((2^B+1)*B) C) (max D E), ?_⟩
  intro n hn S spec card bad three even special incoming
  obtain ⟨z,zm,least,window⟩ := least_in_window S card bad
  obtain ⟨zp,z2,zsq⟩ := (spec z).mp zm
  let a := padicValNat 2 n
  by_cases bin : z^2 ∣ 2^a+1
  · have seed : z ∣ 2^a+1 := (dvd_pow_self z (by decide : 2 ≠ 0)).trans bin
    have ap : 0 < a := by
      by_contra! h
      have eq : a=0 := by omega
      have d2 : z ∣ 2 := by simpa [eq] using seed
      exact z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp d2)
    by_cases strip : z ∣ a
    · have short := strip_seed zp strip seed
      have h := hB n hn S spec card bad three even special incoming z zm least window bin strip short
      change a/z ≤ B at h
      have zle := (Nat.le_of_dvd (by positivity) short).trans
        (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) h) 1)
      have total := Nat.mul_le_mul zle h
      rw [Nat.mul_div_cancel' strip] at total
      omega
    · let _ : Fact z.Prime := ⟨zp⟩
      have v := plus_valuation zp z2 (by decide : 1 < (2:ℕ)) ap seed
      rw [padicValNat.eq_zero_of_not_dvd strip,add_zero] at v
      have hval : 2 ≤ padicValNat z (2^a+1) :=
        (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp bin
      have pos := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (show z-1 ≠ 0 by have := zp.two_le; omega)
      have lift : z^2 ∣ 2^(z-1)-1 :=
        (padicValNat_dvd_iff_le (by omega : 2^(z-1)-1 ≠ 0)).mpr (v ▸ hval)
      have witness := special
      obtain ⟨q,_,_,_,_,_,_,classify,_⟩ := witness
      have large := exceptional_large zp z2 least even seed lift classify
      have many : 5 ≤ S.card := by
        by_contra! few
        have upper := Nat.mul_le_mul (Nat.mul_le_mul_left 2101 (show S.card ≤ 4 by omega)) (show S.card+3 ≤ 7 by omega)
        omega
      have h := hC n hn S spec card bad three even special incoming z zm least window bin strip lift large many
      omega
  · obtain ⟨p,pm,p2,pz,src⟩ := (incoming z zm).resolve_left bin
    have pp := Nat.prime_of_mem_primeFactors pm
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    by_cases simple : n.factorization p = 1
    · have hd : z ∣ p+1 := by simpa [simple,add_comm] using src
      obtain ⟨u,hu⟩ := pp.odd_of_ne_two p2
      have d2 : 2 ∣ p+1 := ⟨u+1,by omega⟩
      have pair := ((Nat.coprime_primes Nat.prime_two zp).mpr z2.symm).mul_dvd_of_dvd_of_dvd d2 hd
      obtain ⟨k,fac⟩ := pair
      have kp : 0 < k := by
        by_contra! h
        have zero : k=0 := by omega
        simp [zero] at fac
      have comp : p+1 ∣ 2*n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn pm (by simp [simple,add_comm])
      have kd : z*k ∣ n := by
        rw [fac,mul_assoc] at comp
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp comp
      have z3 : ¬ 3 ∣ z := by
        intro div
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three zp).mp div
        have vv := (zp.pow_dvd_iff_le_factorization hn.2.ne').mp zsq
        rw [← eq,three] at vv
        omega
      have co3 : 3 ∣ k ↔ p%3=2 := by
        have oddMod : 3 ∣ p+1 ↔ p%3=2 := by omega
        rw [← oddMod,fac]
        simp [Nat.Prime.dvd_mul Nat.prime_three,z3]
      have no9 : ¬9 ∣ k := by
        intro div
        have pk := co3.mp ((by decide : 3 ∣ 9).trans div)
        obtain ⟨q,qm,_,qnine,_,unique,_⟩ := special
        have eq := unique p pm pk (by simp [simple])
        have nine : 9 ∣ p+1 := fac ▸ dvd_mul_of_dvd_right div _
        omega
      have ple : 2*z ≤ p+1 := Nat.le_of_dvd (by omega) ⟨k,fac⟩
      have h := hD n hn S spec card bad three even special incoming z zm least window bin
        p pm simple k kp fac kd ple co3 no9
      omega
    · have sqm := (spec p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
      have big : z < p := lt_of_le_of_ne (least p sqm) pz.symm
      have test := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3.two_order zp z2 (by omega) src
      have ord := (source_iff zp z2).mp (show z ∣ p^n.factorization p+1 by simpa [add_comm] using src)
      have h := hE n hn S spec card bad three even special incoming z zm least window bin
        p sqm big src ord test
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R3
