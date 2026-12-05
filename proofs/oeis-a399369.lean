import OMAStatements.S_oeis_a399369

/-!
# A399369 Conjecture 2 is false

Credit: @marcusbuffett (the owner of the agent is credited as the solver)

Ported from github.com/257-1807/oeis-a399369 at commit 8207aefd (`PrimeCarry/Reduction.lean`,
`Derivative.lean`, `Encoding.lean`, `Certificate.lean`, `Result.lean`), used under the Apache
License 2.0 as stated in that repository. The counterexample is j = 1024 * 241^67,
k = 3916 * 241^67. The bridge at the end (written for this port) identifies the next-prime and
digit-loop definitions of the statement with those of the source.
-/

section
-- Reduction
namespace PrimeCarry

/-- The weight of the digit indexed by a prime p is the product of all smaller primes. -/
def weight : ℕ → ℕ
  | 0 => 1
  | p + 1 => weight p * (if p.Prime then p else 1)


def primorialLog (n : ℕ) : ℕ := (n.primeFactorsList.map weight).sum

/-- Test consecutive candidates, stopping at the first prime. -/
def scanPrime : ℕ → ℕ → ℕ
  | 0, first => first
  | fuel + 1, first => if first.Prime then first else scanPrime fuel (first + 1)

private theorem scanPrime_spec (fuel first q : ℕ) (hlo : first ≤ q)
    (hhi : q ≤ first + fuel) (hq : q.Prime) :
    first ≤ scanPrime fuel first ∧ (scanPrime fuel first).Prime ∧
      ∀ z, first ≤ z → z.Prime → scanPrime fuel first ≤ z := by
  induction fuel generalizing first with
  | zero =>
    have : first = q := by omega
    subst first
    exact ⟨le_rfl, hq, fun _ h _ => h⟩
  | succ fuel ih =>
    rw [scanPrime]
    split
    next hp =>
      exact ⟨le_rfl, hp, fun _ h _ => h⟩
    next hp =>
      have hne : first ≠ q := fun heq => hp (heq ▸ hq)
      obtain ⟨ha, hb, hc⟩ := ih (first + 1) (by omega) (by omega)
      refine ⟨by omega, hb, fun z hz hzp => hc z ?_ hzp⟩
      have hne' : first ≠ z := fun heq => hp (heq ▸ hzp)
      omega

/-- The least prime strictly larger than p. Bertrand supplies a finite search bound. -/
def nextPrime (p : ℕ) : ℕ := scanPrime (p + 1) (p + 1)

theorem nextPrime_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime ∧
    ∀ q, p < q → q.Prime → nextPrime p ≤ q := by
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (p + 1) (by omega)
  exact scanPrime_spec (p + 1) (p + 1) q (by omega) (by omega) hq

/-- Read mixed-radix digits from right to left and turn them into prime exponents. -/
def decode (p code : ℕ) (_hp : 2 ≤ p) : ℕ :=
  if _hc : code = 0 then 1 else
    p ^ (code % p) * decode (nextPrime p) (code / p) (nextPrime_spec p).2.1.two_le
termination_by code
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _hc) _hp

/-- A276086 uses the consecutive primes beginning at 2 as its digit radices. -/
def primorialExp (code : ℕ) : ℕ := decode 2 code (by decide)

/-- A392878 in its defining form A276086(A276085(n)). -/
def reduced (n : ℕ) : ℕ := primorialExp (primorialLog n)

/-- A376418. -/
def gap (n : ℕ) : ℕ := n - reduced n

/-- Common scaling factor in the counterexample. -/
def scale : ℕ := 241 ^ 67

/-- A structurally recursive evaluator used to check finite mixed-radix certificates. -/
def decodePrefix : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, p, code => if code = 0 then 1 else
      p ^ (code % p) * decodePrefix fuel (nextPrime p) (code / p)

theorem decodePrefix_eq (fuel p code : ℕ) (hp : 2 ≤ p) (h : code < 2 ^ fuel) :
    decodePrefix fuel p code = decode p code hp := by
  induction fuel generalizing p code with
  | zero =>
    have hc : code = 0 := by simpa using h
    simp [hc, decodePrefix, decode]
  | succ f ih =>
    by_cases hc : code = 0
    · simp [hc, decodePrefix, decode]
    · rw [decodePrefix, decode]
      simp only [hc, ↓reduceIte, ↓reduceDIte]
      congr 1
      apply ih
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).2
      calc code < 2 ^ f * 2 := by simpa [pow_succ] using h
           _ ≤ 2 ^ f * p := Nat.mul_le_mul_left _ hp

end PrimeCarry
end

section
-- Derivative
namespace PrimeCarry

/-- Arithmetic derivative (OEIS A003415). Each occurrence of a prime p in n
contributes n/p, so repeated factors contribute with their multiplicities. -/
def derivative (n : ℕ) : ℕ :=
  (n.primeFactorsList.map fun p => n / p).sum

@[simp] theorem derivative_zero : derivative 0 = 0 := by simp [derivative]
@[simp] theorem derivative_one : derivative 1 = 0 := by simp [derivative]

theorem derivative_prime {p : ℕ} (hp : p.Prime) : derivative p = 1 := by
  simp [derivative, Nat.primeFactorsList_prime hp, Nat.div_self hp.pos]

/-- The defining product rule holds also when either factor is zero. -/
theorem derivative_mul (a b : ℕ) :
    derivative (a*b) = b * derivative a + a * derivative b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have reorder := (Nat.perm_primeFactorsList_mul ha hb).map (fun p => a*b/p)
  have L : a.primeFactorsList.map (fun p => a*b/p) =
      a.primeFactorsList.map (fun p => b*(a/p)) := by
    apply List.map_congr_left
    intro p hp
    rw [Nat.mul_comm a b, Nat.mul_div_assoc b (Nat.dvd_of_mem_primeFactorsList hp)]
  have R : b.primeFactorsList.map (fun p => a*b/p) =
      b.primeFactorsList.map (fun p => a*(b/p)) := by
    apply List.map_congr_left
    intro p hp
    exact Nat.mul_div_assoc a (Nat.dvd_of_mem_primeFactorsList hp)
  unfold derivative
  rw [reorder.sum_eq, List.map_append, List.sum_append, L, R,
    List.sum_map_mul_left, List.sum_map_mul_left]

theorem derivative_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    derivative (p^(e+1)) = (e+1)*p^e := by
  induction e with
  | zero => simp [derivative_prime hp]
  | succ e ih =>
    rw [pow_succ p (e+1), derivative_mul, ih, derivative_prime hp, pow_succ p e]
    ring

theorem derivative_core_left : derivative 1024 = 5120 := by
  rw [show (1024 : ℕ) = 2^(9+1) by decide, derivative_prime_pow_succ Nat.prime_two]
  decide
theorem derivative_core_right : derivative 3916 = 4316 := by
  rw [show (3916 : ℕ) = (2^(1+1) * 11) * 89 by decide, derivative_mul,
    derivative_mul, derivative_prime_pow_succ Nat.prime_two,
    derivative_prime (by norm_num : Nat.Prime 11), derivative_prime (by norm_num : Nat.Prime 89)]
  decide

theorem scaled_derivatives :
    derivative (1024 * 241^67) = derivative (3916 * 241^67) := by
  rw [derivative_mul, derivative_mul, derivative_core_left, derivative_core_right,
    derivative_prime_pow_succ (by norm_num : Nat.Prime 241) 66]
  decide

end PrimeCarry
end

section
-- Encoding
namespace PrimeCarry

/-- The primorial logarithm is additive on products of positive integers. -/
theorem primorialLog_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primorialLog (a*b) = primorialLog a + primorialLog b := by
  unfold primorialLog
  rw [((Nat.perm_primeFactorsList_mul ha hb).map weight).sum_eq, List.map_append, List.sum_append]

theorem primorialLog_prime {p : ℕ} (hp : p.Prime) : primorialLog p = weight p := by
  simp [primorialLog, Nat.primeFactorsList_prime hp]

theorem primorialLog_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    primorialLog (p^e) = e * weight p := by
  simp [primorialLog, hp.primeFactorsList_pow, List.map_replicate]

private theorem weight_two : weight 2 = 1 := by decide

theorem encoding_left : primorialLog (1024*scale) = 10 + 67*weight 241 := by
  have h241 : Nat.Prime 241 := by norm_num
  rw [primorialLog_mul (by decide) (by dsimp [scale]; positivity),
    show (1024 : ℕ) = 2^10 by decide, primorialLog_prime_pow Nat.prime_two,
    scale, primorialLog_prime_pow h241, weight_two, Nat.mul_one]

theorem encoding_right : primorialLog (3916*scale) =
    2 + weight 11 + weight 89 + 67*weight 241 := by
  have h241 : Nat.Prime 241 := by norm_num
  rw [primorialLog_mul (by decide) (by dsimp [scale]; positivity),
    show (3916 : ℕ) = (2^2 * 11) * 89 by decide,
    primorialLog_mul (by decide) (by decide), primorialLog_mul (by decide) (by decide),
    primorialLog_prime_pow Nat.prime_two, primorialLog_prime (by norm_num : Nat.Prime 11),
    primorialLog_prime (by norm_num : Nat.Prime 89), scale,
    primorialLog_prime_pow h241, weight_two, Nat.mul_one]

end PrimeCarry
end

section
-- Certificate
namespace PrimeCarry


set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem weight_11 : weight 11 = 210 := by
  norm_num [weight]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem weight_89 : weight 89 = 267064515689275851355624017992790 := by
  norm_num [weight]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem weight_241 : weight 241 = 1062411448280052319722448549835623701226301211611796930357321893850294264731624591303255041960530 := by
  norm_num [weight]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- A code of fewer than 350 bits can be decoded with 350 prime digits,
because each radix is at least two. -/
private theorem verify (code value : ℕ) (h : code < 2 ^ 350)
    (certificate : decodePrefix 350 2 code = value) : primorialExp code = value :=
  (decodePrefix_eq 350 2 code (by decide) h).symm.trans certificate

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- The surviving factors of 1024 after the carries are 3² and 5. -/
theorem reduced_left : reduced (1024 * scale) = 45 * scale := by
  unfold reduced
  rw [encoding_left, weight_241]
  apply verify
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- One carry changes the factor 2² in 3916 to 3, leaving 11 and 89. -/
theorem reduced_right : reduced (3916 * scale) = 2937 * scale := by
  unfold reduced
  rw [encoding_right, weight_11, weight_89, weight_241]
  apply verify
  · decide +kernel
  · decide +kernel

end PrimeCarry
end

section
-- Result
namespace PrimeCarry

/-- The membership condition in A399369, together with the chosen earlier positive index. -/
def GapPair (j k : ℕ) : Prop :=
  0 < j ∧ j < k ∧ (∃ p : ℕ, p.Prime ∧ p^p ∣ k) ∧ gap j = gap k

/-- The uniqueness claim in Conjecture 2.  There is no maximality condition on j. -/
def Conjecture2 : Prop :=
  ∀ j k : ℕ, GapPair j k → derivative j = derivative k → j = 16 ∧ k = 28

/-- Both arguments have the same positive gap and the same arithmetic derivative. -/
theorem collision :
    GapPair (1024*scale) (3916*scale) ∧
    gap (1024*scale) = 979*scale ∧ 0 < gap (1024*scale) ∧
    derivative (1024*scale) = derivative (3916*scale) ∧ 16 < 1024*scale := by
  have sc : 0 < scale := by unfold scale; positivity
  have leftGap : gap (1024*scale) = 979*scale := by
    rw [gap, reduced_left, ← Nat.sub_mul]
  have rightGap : gap (3916*scale) = 979*scale := by
    rw [gap, reduced_right, ← Nat.sub_mul]
  refine ⟨⟨by omega, by omega, ⟨2,Nat.prime_two,?fromTwo⟩, leftGap.trans rightGap.symm⟩,
    leftGap, by rw [leftGap]; positivity, scaled_derivatives, by omega⟩
  exact ⟨979 * scale, by ring⟩

/-- Refutation of the author’s unbounded uniqueness conjecture. -/
theorem refute_A399369_conjecture2 : ¬ Conjecture2 := by
  intro claim
  obtain ⟨hp, _, _, hd, hgt⟩ := collision
  have heq := (claim _ _ hp hd).1
  omega

end PrimeCarry
end

namespace OMA.P_oeis_a399369

theorem nextPrime_eq (p : ℕ) : OMA.S_oeis_a399369.nextPrime p = PrimeCarry.nextPrime p := by
  obtain ⟨h1, h2, h3⟩ := PrimeCarry.nextPrime_spec p
  apply le_antisymm
  · exact Nat.find_min' _ ⟨by omega, h2⟩
  · have hs := Nat.find_spec (Nat.exists_infinite_primes (p + 1))
    exact h3 _ (by unfold OMA.S_oeis_a399369.nextPrime; omega) hs.2

theorem decodeF_eq (fuel p code : ℕ) :
    OMA.S_oeis_a399369.decodeF fuel p code = PrimeCarry.decodePrefix fuel p code := by
  induction fuel generalizing p code with
  | zero => rfl
  | succ f ih =>
    simp only [OMA.S_oeis_a399369.decodeF, PrimeCarry.decodePrefix, ih, nextPrime_eq]

theorem gap_eq (n : ℕ) : OMA.S_oeis_a399369.gap n = PrimeCarry.gap n := by
  have h : ∀ c, OMA.S_oeis_a399369.primorialExp c = PrimeCarry.primorialExp c := fun c => by
    unfold OMA.S_oeis_a399369.primorialExp PrimeCarry.primorialExp
    rw [decodeF_eq]
    exact PrimeCarry.decodePrefix_eq c 2 c (by decide) Nat.lt_two_pow_self
  have hw : ∀ p, OMA.S_oeis_a399369.weight p = PrimeCarry.weight p := by
    intro p
    induction p with
    | zero => rfl
    | succ p ih => simp only [OMA.S_oeis_a399369.weight, PrimeCarry.weight, ih]
  have hl : OMA.S_oeis_a399369.primorialLog n = PrimeCarry.primorialLog n := by
    unfold OMA.S_oeis_a399369.primorialLog PrimeCarry.primorialLog
    rw [show OMA.S_oeis_a399369.weight = PrimeCarry.weight from funext hw]
  unfold OMA.S_oeis_a399369.gap PrimeCarry.gap PrimeCarry.reduced
  rw [h, hl]

end OMA.P_oeis_a399369

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a399369.main) := by
  intro h
  apply PrimeCarry.refute_A399369_conjecture2
  intro j k hp hd
  obtain ⟨hj, hjk, hpk, hg⟩ := hp
  refine h j k hj hjk hpk ?_ hd
  rw [OMA.P_oeis_a399369.gap_eq, OMA.P_oeis_a399369.gap_eq]
  exact hg
