import OMAReductions.R_oeis_a246914_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Reduce the A246914 multiplier conjecture to cofactor searches. In each case the cofactor alone bounds the possible p, even when an arbitrarily large prime power is removed. -/

namespace OMA.R_oeis_a246914_R1_H2_R2
open ArithmeticFunction

theorem geometric_balance (q a : ℕ) :
    (∑ j ∈ Finset.range (a+1), q^j) * q + 1 =
      (∑ j ∈ Finset.range (a+1), q^j) + q^(a+1) := by
  induction a with
  | zero => simp [add_comm]
  | succ a ih =>
    rw [Finset.sum_range_succ _ (a+1)]
    rw [pow_succ q (a+1)]
    linarith only [ih, add_mul (∑ j ∈ Finset.range (a+1), q^j) (q^(a+1)) q]

theorem prime_power_congruence {p q m a k : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q^a) (hs : sigma 1 (2*p+1) = p*k+3) :
    (3*(m : ZMod p) - (sigma 1 m : ℕ)) * q = m*(3 - (sigma 1 m : ℕ) : ZMod p) := by
  let S := sigma 1 m
  let T := ∑ j ∈ Finset.range (a+1), q^j
  have hst : S*T = p*k+3 := by
    rwa [hf, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right a),
      sigma_one_apply_prime_pow hq] at hs
  have hb : T*q+1 = T+q^(a+1) := geometric_balance q a
  have f : (m : ZMod p)*q^a = 1 := by
    have z := congrArg (fun x : ℕ => (x : ZMod p)) hf.symm
    simpa using z
  have s : (S : ZMod p)*T = 3 := by
    have z := congrArg (fun x : ℕ => (x : ZMod p)) hst
    simpa using z
  have b : (T : ZMod p)*q+1 = T+(q:ZMod p)^a*q := by
    simpa [pow_succ] using congrArg (fun x : ℕ => (x : ZMod p)) hb
  change (3*(m : ZMod p) - S)*q = m*(3-S)
  linear_combination (m : ZMod p)*S*b - (m : ZMod p)*(q-1 : ZMod p)*s + S*q*f

theorem dvd_resultant {p q m a k : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q^a) (hs : sigma 1 (2*p+1) = p*k+3) :
    (p : ℤ) ∣ ((3*(m:ℤ) - (sigma 1 m : ℕ))^a - m*((m:ℤ)*(3 - (sigma 1 m : ℕ)))^a) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  let A : ZMod p := 3*m - (sigma 1 m : ℕ)
  let B : ZMod p := m*(3-(sigma 1 m : ℕ))
  have r : A*q = B := prime_power_congruence hq hc hf hs
  have h := congrArg (fun x : ZMod p => x^a) r
  change (A*q)^a = B^a at h
  rw [mul_pow] at h
  have f : (m : ZMod p)*q^a = 1 := by
    have z := congrArg (fun x : ℕ => (x : ZMod p)) hf.symm
    simpa using z
  push_cast
  change A^a-m*B^a=0
  linear_combination (m : ZMod p)*h - A^a*f

theorem simple_factor {p q m k : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q) (hs : sigma 1 (2*p+1) = p*k+3) :
    (p : ℤ)*(k*m-2*(sigma 1 m : ℕ)) = (m+1 : ℤ)*(sigma 1 m : ℕ)-3*m := by
  have hq1 : sigma 1 q = 1+q := by
    simpa [add_comm] using (sigma_one_apply_prime_pow (i:=1) hq)
  rw [hf, isMultiplicative_sigma.map_mul_of_coprime hc,hq1] at hs
  let S := sigma 1 m
  have s : (S:ℤ)*(1+q) = p*k+3 := by exact_mod_cast hs
  have f : (2:ℤ)*p+1 = m*q := by exact_mod_cast hf
  change (p:ℤ)*(k*m-2*S) = (m+1 : ℤ)*S-3*m
  linear_combination -(m:ℤ)*s - (S:ℤ)*f


/-- Omitting the nondivisor m−1 from the triangular sum already suffices. -/
theorem sigma_bound {m : ℕ} (hm : 3 ≤ m) : 2*sigma 1 m < m*m := by
  have hn : m-1 ∉ m.divisors := by
    intro h
    have hd := Nat.dvd_of_mem_divisors h
    have h1 : m-1 ∣ 1 := by
      have hd' : m-1 ∣ (m-1)+1 := by simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using hd
      exact Nat.dvd_add_self_left.mp hd'
    have := Nat.dvd_one.mp h1
    omega
  have sub : insert (m-1) m.divisors ⊆ Finset.range (m+1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hd
    · apply Finset.mem_range.mpr; omega
    · exact Finset.mem_range.mpr (by have := Nat.divisor_le hd; omega)
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => i) sub (by intros; omega)
  rw [Finset.sum_insert hn, ← sigma_one_apply] at le
  have hsum := Finset.sum_range_id_mul_two (m+1)
  simp only [Nat.add_sub_cancel] at hsum
  have hsub : m-1+1 = m := by omega
  nlinarith

theorem balance {p q m a k : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q^a) (hs : sigma 1 (2*p+1) = p*k+3) :
    (p:ℤ)*((m:ℤ)*k*(q-1 : ℤ)-2*(sigma 1 m : ℕ)*q) = ((sigma 1 m : ℕ)*(q-(m:ℤ)) - 3*m*(q-1 : ℤ)) := by
  let S := sigma 1 m
  let T := ∑ j ∈ Finset.range (a+1), q^j
  have hst : S*T = p*k+3 := by
    rwa [hf, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right a),
      sigma_one_apply_prime_pow hq] at hs
  have s : (S:ℤ)*T = p*k+3 := by exact_mod_cast hst
  have b : (T:ℤ)*q+1 = T+(q:ℤ)^a*q := by
    have h : T*q+1=T+q^a*q := by simpa [pow_succ] using geometric_balance q a
    exact_mod_cast h
  have f : (2:ℤ)*p+1=m*(q:ℤ)^a := by exact_mod_cast hf
  linear_combination (m:ℤ)*S*b - (m:ℤ)*(q-1 : ℤ)*s - (S:ℤ)*q*f

theorem defect_ne_zero {p q m a k : ℕ} (hp : 0 < p) (hk : 0 < k) (hm : 3 ≤ m)
    (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q^a) (hs : sigma 1 (2*p+1) = p*k+3) : ((sigma 1 m : ℕ)*(q-(m:ℤ)) - 3*m*(q-1 : ℤ)) ≠ 0 := by
  intro hz
  let S := sigma 1 m
  have hq2 := hq.two_le
  have hS : 0 < S := sigma_pos_iff.mpr (by omega)
  have z := balance hq hc hf hs
  rw [hz,mul_eq_zero] at z
  have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have z' := z.resolve_left hp'
  change (m:ℤ)*k*(q-1 : ℤ)-2*S*q=0 at z'
  change (S:ℤ)*(q-(m:ℤ))-3*m*(q-1 : ℤ) = 0 at hz
  have hm' : (3:ℤ) ≤ m := by exact_mod_cast hm
  have hq' : (2:ℤ) ≤ q := by exact_mod_cast hq2
  have qgt : (m:ℤ) < q := by
    by_contra! h
    have le : (S:ℤ)*(q-(m:ℤ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have pos : (0:ℤ) < 3*m*(q-1 : ℤ) := mul_pos (by omega) (by omega)
    linarith
  have e : m*k*(q-1) = 2*S*q := by
    have eq : (m:ℤ)*k*((q-1:ℕ):ℤ)=2*S*q := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast
      linarith
    exact_mod_cast eq
  have d : q ∣ m*k*(q-1) := e.symm ▸ dvd_mul_left _ _
  have ndm : ¬q ∣ m := (hq.coprime_iff_not_dvd.mp hc.symm)
  have ndp : ¬q ∣ q-1 := fun hd => by have := Nat.le_of_dvd (show 0 < q-1 by omega) hd; omega
  have dk := ((hq.dvd_mul.mp ((hq.dvd_mul.mp d).resolve_right ndp)).resolve_left ndm)
  have qk := Nat.le_of_dvd hk dk
  have qk' : (q:ℤ) ≤ k := by exact_mod_cast qk
  have kml : (q:ℤ)*m*(q-1 : ℤ) ≤ k*m*(q-1 : ℤ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right qk' (by positivity)) (by linarith)
  have sb : 2*(S:ℤ) < m*m := by exact_mod_cast sigma_bound hm
  have ql : (m:ℤ)*m ≤ m*(q-1 : ℤ) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have contra := mul_lt_mul_of_pos_right (lt_of_lt_of_le sb ql) (show 0 < (q:ℤ) by omega)
  nlinarith only [contra,kml,z']



private theorem bounded_by_multiple {p : ℕ} {r : ℤ}
    (hd : (p:ℤ) ∣ r) (hr : r ≠ 0) : (p:ℤ) ≤ |r| := by
  obtain ⟨t, rfl⟩ := hd
  have ht : t ≠ 0 := fun h => by simp [h] at hr
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)]
  have h : 1 ≤ |t| := by have := abs_pos.mpr ht; omega
  simpa using mul_le_mul_of_nonneg_left h (Int.natCast_nonneg p)

theorem linear_bound {p q m a k : ℕ} (hp : 0 < p) (hk : 0 < k) (hm : 3 ≤ m)
    (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q^a) (hs : sigma 1 (2*p+1) = p*k+3) : p ≤ ((sigma 1 m + 3*m)*(m+1) : ℕ)*q := by
  let S := sigma 1 m
  have hpabs := bounded_by_multiple ⟨_,(balance hq hc hf hs).symm⟩
    (defect_ne_zero hp hk hm hq hc hf hs)
  have hq' : (1:ℤ) ≤ q := by have := hq.two_le; omega
  have sm : (0:ℤ) ≤ S*m := by positivity
  have smq := mul_nonneg sm (sub_nonneg.mpr hq')
  have mq := mul_nonneg (Int.natCast_nonneg m) (sub_nonneg.mpr hq')
  have m2q : (0:ℤ) ≤ (m:ℤ)^2*q := by positivity
  have smq0 : (0:ℤ) ≤ (S:ℤ)*m*q := by positivity
  have sq : (0:ℤ) ≤ (S:ℤ)*q := by positivity
  have bound : |((sigma 1 m : ℕ)*(q-(m:ℤ)) - 3*m*(q-1 : ℤ))| ≤ (S+3*(m:ℤ))*(m+1)*q := by
    apply abs_le.mpr
    change -((S+3*(m:ℤ))*(m+1)*q) ≤ S*(q-(m:ℤ))-3*m*(q-1 : ℤ) ∧ _
    change _ ∧ (S:ℤ)*(q-(m:ℤ))-3*m*(q-1 : ℤ) ≤ (S+3*(m:ℤ))*(m+1)*q
    constructor <;> nlinarith
  exact_mod_cast hpabs.trans bound

/-- For each cofactor m the range of candidate p is finite even when both
the removed prime and its exact exponent vary. -/
theorem uniform_bound {p q m a k : ℕ} (hp : 0 < p) (hk : 0 < k) (hm : 3 ≤ m)
    (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q^a) (hs : sigma 1 (2*p+1) = p*k+3) :
    (let B := (sigma 1 m + 3*m)*(m+1); p ≤ B*(2*B+1)) := by
  let B := (sigma 1 m + 3*m)*(m+1)
  change p ≤ B*(2*B+1)
  let S := sigma 1 m
  have sm : m ≤ S := by
    dsimp [S]
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f:=fun x : ℕ => x) (fun i _ => Nat.zero_le i)
      (Nat.mem_divisors_self m (by omega))
  have bm : m ≤ B := by
    change m ≤ (S+3*m)*(m+1)
    nlinarith
  have bb : B ≤ B*(2*B+1) := by nlinarith [Nat.zero_le (B^2)]
  rcases a with _ | a
  · simp at hf; omega
  rcases a with _ | a
  · change 2*p+1=m*q^1 at hf
    rw [pow_one] at hf
    have z := simple_factor hq hc hf hs
    let c : ℤ := (m+1 : ℤ)*S-3*m
    have lo : 0 < c := by
      dsimp [c]
      have h : (m:ℤ) ≤ S := by exact_mod_cast sm
      have m2 : (3:ℤ) ≤ m := by exact_mod_cast hm
      nlinarith [mul_nonneg (show 0 ≤ (m:ℤ) by positivity) (show (0:ℤ) ≤ S-3 by omega)]
    have hi : c ≤ (B:ℤ) := by
      dsimp only [c,B]
      push_cast
      change (m+1 : ℤ)*S-3*m ≤ (S+3*(m:ℤ))*(m+1)
      nlinarith [sq_nonneg (m:ℤ)]
    have hd : (p:ℤ) ∣ c := ⟨_,z.symm⟩
    have bound := bounded_by_multiple hd lo.ne'
    rw [abs_of_pos lo] at bound
    apply le_trans _ bb
    exact_mod_cast bound.trans hi
  · have pb : p ≤ B*q := linear_bound hp hk hm hq hc hf hs
    have qp : q^2 ≤ q^(a+2) := Nat.pow_le_pow_right hq.pos (by omega)
    have mq : q^(a+2) ≤ m*q^(a+2) := Nat.le_mul_of_pos_left _ (by omega)
    have sq : q*q ≤ 2*p+1 := by rw [hf]; simpa [pow_two] using qp.trans mq
    have qbound : q ≤ 2*B+1 := by
      by_contra! bad
      have h := Nat.mul_le_mul_right q bad.le
      nlinarith [hq.two_le]
    exact pb.trans (Nat.mul_le_mul_left _ qbound)

/-- A geometric sum of prime powers is strictly less than twice the last power. -/
private theorem geom_lt {q : ℕ} (hq : 2 ≤ q) (a : ℕ) :
    (∑ j ∈ Finset.range (a+1),q^j) < 2*q^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ _ (a+1),pow_succ q a]
    have h := Nat.mul_le_mul_left (q^a) hq
    omega

/-- When the greatest prime factor occurs once, test prime divisors of a
single positive integer depending solely on the cofactor. -/
def H1 : Prop :=
  ∀ p q m : ℕ, p.Prime → q.Prime → 3 ≤ m →
    (∀ r ∈ m.primeFactors, r < q) → 2*p+1 = m*q →
    5*p+3 ≤ sigma 1 m*(1+q) →
    ¬ (p:ℤ) ∣ (m+1 : ℤ)*(sigma 1 m : ℕ)-3*m

/-- For repeated greatest prime factors, both the prime and exponent range
over a finite set for each cofactor. A resultant first filters the possible
p; the remaining test is an affine expression in q. -/
def H2 : Prop :=
  ∀ p q m a : ℕ, p.Prime → q.Prime → 3 ≤ m → 2 ≤ a →
    (∀ r ∈ m.primeFactors, r < q) → 2*p+1 = m*q^a →
    (let B := (sigma 1 m + 3*m)*(m+1); p ≤ B*(2*B+1)) → (p:ℤ) ∣ ((3*(m:ℤ) - (sigma 1 m : ℕ))^a - m*((m:ℤ)*(3 - (sigma 1 m : ℕ)))^a) →
    5*p+3 ≤ sigma 1 m*(∑ j ∈ Finset.range (a+1),q^j) →
    ¬ (p:ℤ) ∣ ((sigma 1 m : ℕ)*(q-(m:ℤ)) - 3*m*(q-1 : ℤ))

theorem main : H1 → H2 → OMA.R_oeis_a246914_R1.H2 := by
  intro once repeated p k hp hk hs
  let n := 2*p+1
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hn1 : n ≠ 1 := by dsimp [n]; have := hp.two_le; omega
  have hne : n.primeFactors.Nonempty :=
    ⟨n.minFac,(Nat.minFac_prime hn1).mem_primeFactors n.minFac_dvd hn⟩
  let q := n.primeFactors.max' hne
  have hqmem : q ∈ n.primeFactors := n.primeFactors.max'_mem hne
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hqmem
  let a := n.factorization q
  let m := ordCompl[q] n
  have hc : m.Coprime q := (Nat.coprime_ordCompl hq hn).symm
  have hd' : q ∣ n := hd
  have ha : 0 < a := hq.factorization_pos_of_dvd hn hd'
  have hf : 2*p+1 = m*q^a := by
    change n = m*q^a
    rw [mul_comm m]
    exact (Nat.ordProj_mul_ordCompl_eq_self n q).symm
  have largest : ∀ r ∈ m.primeFactors, r < q := by
    intro r hr
    have h := Nat.mem_primeFactors.mp hr
    have rmem := h.1.mem_primeFactors (h.2.1.trans (Nat.ordCompl_dvd n q)) hn
    have bound : r ≤ q := n.primeFactors.le_max' r rmem
    apply lt_of_le_of_ne bound
    intro e
    have hdq : q ∣ m := e ▸ h.2.1
    exact (hq.coprime_iff_not_dvd.mp hc.symm) hdq
  have eq : sigma 1 m*(∑ j ∈ Finset.range (a+1),q^j) = p*k+3 := by
    rwa [hf,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right a),
      sigma_one_apply_prime_pow hq] at hs
  have low : 5*p+3 ≤ sigma 1 m*(∑ j ∈ Finset.range (a+1),q^j) := by
    rw [eq]; nlinarith [Nat.mul_le_mul_left p hk]
  have hm : 3 ≤ m := by
    by_contra! bad
    have hmpos : 0 < m := Nat.ordCompl_pos q hn
    rcases (show m=1 ∨ m=2 by omega) with h | h
    · rw [h,one_mul] at hf
      rw [h] at low
      simp only [isMultiplicative_sigma.map_one,one_mul] at low
      have g := geom_lt (q:=q) hq.two_le a
      rw [← hf] at g
      omega
    · rw [h] at hf
      omega
  rcases (show a=1 ∨ 2 ≤ a by omega) with one | many
  · have hf1 : 2*p+1=m*q := by simpa [one] using hf
    have low1 : 5*p+3 ≤ sigma 1 m*(1+q) := by simpa [one,add_comm] using low
    exact once p q m hp hq hm largest hf1 low1 ⟨_,(simple_factor hq hc hf1 hs).symm⟩
  · exact repeated p q m a hp hq hm many largest hf
      (uniform_bound hp.pos (by omega) hm hq hc hf hs) (dvd_resultant hq hc hf hs)
      low ⟨_,(balance hq hc hf hs).symm⟩

end OMA.R_oeis_a246914_R1_H2_R2
