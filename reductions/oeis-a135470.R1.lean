import OMAStatements.S_oeis_a135470

namespace OMA.R_oeis_a135470_R1
open OMA.S_oeis_a135470 ArithmeticFunction

/-- Exclude odd composite numbers of sufficiently large divisor sum after removing prime powers. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → Odd n →
  (∀ p k : ℕ, p.Prime → 3 ≤ p → n ≠ p^k) →
  3*n+n.divisors.card ≤ 2*sigma 1 n → ¬n ∣ 2*sigma 1 n-n.divisors.card

/-- Unbounded prime values in the explicit family. -/
def H2 : Prop := ∀ B : ℕ, ∃ a p : ℕ, B ≤ a ∧ 2 ≤ a ∧ 5 ≤ p ∧ p.Prime ∧ p+a+2=2^(a+1)

lemma abundance {n : ℕ} (h : IsTerm n) : 3*n+n.divisors.card ≤ 2*sigma 1 n := by
  obtain ⟨hn,hc,t,ht⟩ := h
  have hn' : n ≠ 0 := by omega
  have factor := Nat.minFac_prime (show n ≠ 1 by omega)
  have proper : n.minFac ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨Nat.minFac_dvd n,(Nat.not_prime_iff_minFac_lt hn).mp hc⟩
  have card : 1 < n.properDivisors.card := Finset.one_lt_card.mpr
    ⟨1,Nat.one_mem_properDivisors_iff_one_lt.mpr hn,_,proper,factor.one_lt.ne⟩
  have tcard : n.divisors.card = n.properDivisors.card+1 := by
    rw [← Nat.cons_self_properDivisors hn', Finset.card_cons]
  have tsum : n.properDivisors.card ≤ ∑ d ∈ n.properDivisors, d := by
    simpa using (Finset.sum_le_sum (fun d hd => Nat.pos_of_mem_properDivisors hd) :
      (∑ _ ∈ n.properDivisors, 1) ≤ ∑ d ∈ n.properDivisors, d)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at ht ⊢
  have high : 2*n < n*t := by omega
  have qt : 3 ≤ t := by
    by_contra! low
    have := Nat.mul_le_mul_left n (show t ≤ 2 by omega)
    omega
  have := Nat.mul_le_mul_left n qt
  omega

lemma prime_power_bound {p : ℕ} (hp : p.Prime) (big : 3 ≤ p) (k : ℕ) :
    2*sigma 1 (p^k) < 3*p^k := by
  rw [sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have step : 3*p^k ≤ p^(k+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ big
    omega

/-- For high enough odd prime cofactor the only possible quotient is four. -/
lemma cofactor_criterion {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (large : 5 ≤ p) :
    IsTerm (2^a*p) ↔ p+a+2=2^(a+1) := by
  let D := 2^a
  have four : 4 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have expbound : a+1 ≤ D := a.lt_two_pow_self
  have cop : Nat.Coprime D p := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by intro hd; rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega)).pow_left _
  have cp : p.divisors.card = 2 := by simp [hp.divisors,hp.one_lt.ne]
  have cd : D.divisors.card = a+1 := by rw [← sigma_zero_apply]; exact sigma_zero_apply_prime_pow Nat.prime_two
  have sp : sigma 1 p = p+1 := by simp [sigma_one_apply,hp.divisors,hp.one_lt.ne,add_comm]
  have sd : sigma 1 D + 1 = 2*D := by
    simp only [D,sigma_one_apply_prime_pow Nat.prime_two,Nat.geomSum_eq (by decide : 2 ≤ 2),
      Nat.reduceSub, Nat.div_one, pow_succ']
    omega
  let E := 2*sigma 1 (D*p)-(D*p).divisors.card
  have identity : E+2*p+2*(a+2) = 4*(D*p)+4*D := by
    dsimp only [E]
    rw [isMultiplicative_sigma.map_mul_of_coprime cop,cop.card_divisors_mul,cp,cd,sp]
    have enough : (a+1)*2 ≤ 2*(sigma 1 D*(p+1)) := by nlinarith
    have cancel := Nat.sub_add_cancel enough
    nlinarith [congrArg (· * p) sd]
  have lo : 3*(D*p) < E := by nlinarith [Nat.mul_le_mul_right p four]
  have hi : E < 5*(D*p) := by nlinarith [Nat.mul_le_mul_left D large]
  change IsTerm (D*p) ↔ p+a+2=2^(a+1)
  rw [pow_succ']
  change IsTerm (D*p) ↔ p+a+2=2*D
  constructor
  · rintro ⟨_,_,t,ht⟩
    change E=D*p*t at ht
    have below : t < 5 := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_left (D*p) h]
    have above : 3 < t := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_left (D*p) h]
    have : t=4 := by omega
    subst t
    omega
  · intro eqn
    refine ⟨by nlinarith [Nat.mul_le_mul_right p four], Nat.not_prime_mul (by omega) (by omega),4,?_⟩
    change E=D*p*4
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a135470.main := by
  intro exclude primes
  constructor
  · intro n h
    by_contra no
    have odd := Nat.not_even_iff_odd.mp no
    have bound := abundance h
    apply exclude n h.1 h.2.1 odd _ bound h.2.2
    rintro p k hp big rfl
    have := prime_power_bound hp big k
    omega
  · apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨a,p,ha,two,five,hp,eqn⟩ := primes B
    refine ⟨2^a*p,(cofactor_criterion two hp five).mpr eqn,?_⟩
    have hpow := a.lt_two_pow_self
    nlinarith [Nat.mul_le_mul_left (2^a) (show 1 ≤ p by omega)]

end OMA.R_oeis_a135470_R1
