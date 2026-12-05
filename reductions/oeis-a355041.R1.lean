import OMAStatements.S_oeis_a355041

/-! Jianing Song conjectured that no prime index occurs in OEIS A355041.
The Catalan recurrence gives a signed product of Kummer carry counts. At odd k,
write B=(2^k+1)/3 and C_(2^k−1)=BD. Splitting the coprime factors of
(2^((k+1)/2)−1)(2^((k+1)/2)+1) gives τ(C_(2^k))>4τ(D) for k≥23.
The comparison follows whenever the denominator multiplier increases the divisor
count by at most four, in particular for prime or semiprime B. Remaining
squarefree B have at least three distinct primes congruent to 1 modulo 2k.
A repeated prime factor of B must be a base-two Wieferich prime. Both
remaining inequalities involve only the powers of two, small quotients, and
the factorizations of their adjacent integers. The Catalan parity induction
adapts the checked proof of A120069. Source: https://oeis.org/A355041 . -/

namespace A355041Support.Structure

lemma catalan_ratio (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom (n + 1), ← succ_mul_catalan_eq_centralBinom n] at h
  apply (mul_left_cancel₀ (a := n + 1) (by positivity))
  nlinarith only [h]

lemma catalan_ne_zero (n : ℕ) : catalan n ≠ 0 := by
  have h := succ_mul_catalan_eq_centralBinom n
  have hp := Nat.centralBinom_pos n
  intro hz
  simp [hz] at h
  omega

lemma catalan_valuation (n : ℕ) :
    padicValNat 2 (catalan n) + padicValNat 2 (n + 1).factorial = n := by
  induction n with
  | zero => simp [catalan_zero]
  | succ n ih =>
    have hr := congrArg (padicValNat 2) (catalan_ratio n)
    have hodd : ¬ 2 ∣ 2 * n + 1 := by omega
    rw [padicValNat.mul (by omega) (catalan_ne_zero _),
      padicValNat.mul (by positivity) (catalan_ne_zero _),
      padicValNat.mul (by decide) (by omega),
      padicValNat.eq_zero_of_not_dvd hodd, padicValNat.self (by decide)] at hr
    rw [Nat.factorial_succ (n + 1), padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    change padicValNat 2 (catalan (n + 1)) +
      (padicValNat 2 (n + 2) + padicValNat 2 (n + 1).factorial) = n + 1
    omega

lemma catalan_odd_at_mersenne (k : ℕ) : Odd (catalan (2^k-1)) := by
  have h := catalan_valuation (2^k-1)
  have H := sub_one_mul_padicValNat_factorial (p := 2) (2^k)
  have eig := Nat.digits_base_pow_mul (k := k) (by decide : 1 < 2) (by decide : 0 < 1)
  simp only [mul_one] at eig
  rw [eig] at H
  simp at H
  have p : 0 < 2^k := by positivity
  rw [Nat.sub_add_cancel (by omega)] at h
  have z : padicValNat 2 (catalan (2^k-1)) = 0 := by omega
  have nd := (padicValNat.eq_zero_iff.mp z).resolve_left (by decide)
  have := catalan_ne_zero (2^k-1)
  rw [Nat.odd_iff]
  omega

open Finset

lemma cardinal_on (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hS : n.primeFactors ⊆ S) :
    n.divisors.card = ∏ p ∈ S, (n.factorization p + 1) := by
  rw [← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
      ArithmeticFunction.isMultiplicative_sigma hn, Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_subset_one_on_sdiff hS
  · intro p hp
    have h : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hp).2
    simp [h]
  · intro p hp
    rw [ArithmeticFunction.sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]

end A355041Support.Structure

namespace A355041Support.Carry
open Finset

/-- Kummer's carries under doubling are exactly the odd quotients. -/
lemma carry_iff_odd_quotient (n q : ℕ) (hq : 0 < q) :
    q ≤ n % q + n % q ↔ Odd ((2 * n) / q) := by
  rw [two_mul, Nat.add_div hq, Nat.odd_iff]
  split_ifs <;> omega

/-- Kummer's theorem, written using the parities of the successive quotients of 2n. -/
theorem central_exponent (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p (2*n) < b) :
    n.centralBinom.factorization p =
      ((Ico 1 b).filter fun j => Odd ((2*n)/p^j)).card := by
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (by simpa [two_mul] using hb)]
  congr 1
  ext j
  simp only [Finset.mem_filter, ← two_mul]
  exact and_congr_right fun _ => by simpa only [two_mul] using carry_iff_odd_quotient n (p^j) (pow_pos hp.pos j)

/-- The exact divisor-count ratio cancels primes outside the multiplier. -/
theorem count_product (m d : ℕ) (hm : m ≠ 0) (hd : d ≠ 0) :
    (m*d).divisors.card * (∏ p ∈ m.primeFactors, (d.factorization p + 1)) =
      d.divisors.card * ∏ p ∈ m.primeFactors, (m.factorization p + d.factorization p + 1) := by
  let S := m.primeFactors ∪ d.primeFactors
  have hs : m.primeFactors ⊆ S := Finset.subset_union_left
  have hs' : d.primeFactors ⊆ S := Finset.subset_union_right
  rw [A355041Support.Structure.cardinal_on (m*d) (mul_ne_zero hm hd) S (by simp [S, Nat.primeFactors_mul hm hd]),
    A355041Support.Structure.cardinal_on d hd S hs', Nat.factorization_mul hm hd]
  simp only [Finsupp.add_apply]
  rw [← Finset.prod_sdiff hs, ← Finset.prod_sdiff hs]
  have e : (∏ p ∈ S \ m.primeFactors, (m.factorization p + d.factorization p + 1)) =
      ∏ p ∈ S \ m.primeFactors, (d.factorization p + 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have z : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hp).2
    simp [z]
  rw [e]; ring



end A355041Support.Carry

namespace A355041Support.Growth
open Finset

/-- Gain in the divisor count upon multiplication by a fixed integer. -/

lemma product_linear {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1+f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self _ _)
    have tail (i) (hi : i ∈ s) : 0 ≤ f i := hf i (Finset.mem_insert_of_mem hi)
    have prod := ih tail
    have sum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg tail
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_nonneg hfa (show 0 ≤ (∏ i ∈ s, (1+f i)) - 1 by linarith)]

/-- A prime-by-prime bound on the old exponents gives a lower bound for the entire gain. -/
theorem gain_lower (a d y : ℕ) (ha : a≠0) (hy : 1<y)
    (bound : ∀ p ∈ a.primeFactors, p^(d.factorization p+1)≤y) :
    1 + Real.log a / Real.log y ≤ (fun a d : ℕ => ∏ p ∈ a.primeFactors, (1 + (a.factorization p : ℝ)/(d.factorization p+1 : ℝ))) a d := by
  have ly : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast hy)
  have weight (p : ℕ) (hp : p ∈ a.primeFactors) :
      ((a.factorization p : ℝ)*Real.log p) / Real.log y ≤
        (a.factorization p : ℝ)/(d.factorization p + 1 : ℝ) := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have cast_bound : (p:ℝ)^(d.factorization p+1)≤(y:ℝ) := by exact_mod_cast bound p hp
    have h := Real.log_le_log (pow_pos (Nat.cast_pos.mpr pp.pos) _) cast_bound
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
    apply (div_le_div_iff₀ ly (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤(a.factorization p : ℝ) by positivity)]
  have factor : ∏ p ∈ a.primeFactors, (p:ℝ)^(a.factorization p) = (a:ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization ha).symm
  have log_factor : Real.log (a:ℝ) = ∑ p ∈ a.primeFactors, (a.factorization p : ℝ)*Real.log p := by
    rw [←factor,Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))]
    simp only [Real.log_pow]
  rw [log_factor,Finset.sum_div]
  exact (add_le_add (le_refl (1:ℝ)) (Finset.sum_le_sum weight)).trans
    (product_linear _ _ fun _ _ => by positivity)

lemma gain_mul (a b d : ℕ) (ha : a≠0) (hb : b≠0) (co : a.Coprime b) :
    (fun a d : ℕ => ∏ p ∈ a.primeFactors, (1 + (a.factorization p : ℝ)/(d.factorization p+1 : ℝ))) (a*b) d = (fun a d : ℕ => ∏ p ∈ a.primeFactors, (1 + (a.factorization p : ℝ)/(d.factorization p+1 : ℝ))) a d * (fun a d : ℕ => ∏ p ∈ a.primeFactors, (1 + (a.factorization p : ℝ)/(d.factorization p+1 : ℝ))) b d := by
  try dsimp only
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union co.disjoint_primeFactors]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro p hp
    have z : b.factorization p=0 := Finsupp.notMem_support_iff.mp
      (fun h => Finset.disjoint_left.mp co.disjoint_primeFactors hp h)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,z,add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    have z : a.factorization p=0 := Finsupp.notMem_support_iff.mp
      (fun h => Finset.disjoint_left.mp co.disjoint_primeFactors h hp)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,z,zero_add]

lemma twelfth_bound (y t a : ℕ) (ht : 4096≤t) (hyt : y≤t^2) (hta : t≤4*a) :
    y^5≤a^12 := by
  have ha : 1024≤a := by omega
  have h : 4^10≤a^2 := (show 4^10≤1024^2 by decide).trans (Nat.pow_le_pow_left ha 2)
  calc
    _ ≤ (t^2)^5 := Nat.pow_le_pow_left hyt 5
    _ = t^10 := by rw [←pow_mul]
    _ ≤ (4*a)^10 := Nat.pow_le_pow_left hta 10
    _ = 4^10*a^10 := mul_pow _ _ _
    _ ≤ a^2*a^10 := Nat.mul_le_mul_right _ h
    _ = _ := by rw [←pow_add]

theorem two_factor_gain (a b d y t : ℕ) (co : a.Coprime b)
    (hy : 1<y) (ht : 4096≤t) (hyt : y≤t^2) (ha : t≤4*a) (hb : t≤4*b)
    (ba : ∀ p ∈ a.primeFactors, p^(d.factorization p+1) ≤ y)
    (bb : ∀ p ∈ b.primeFactors, p^(d.factorization p+1) ≤ y) :
    2 < (fun a d : ℕ => ∏ p ∈ a.primeFactors, (1 + (a.factorization p : ℝ)/(d.factorization p+1 : ℝ))) (a*b) d := by
  have component (c : ℕ) (hc : t≤4*c) (bc : ∀ p ∈ c.primeFactors, p^(d.factorization p+1) ≤ y) :
      (17:ℝ)/12 ≤ (fun a d : ℕ => ∏ p ∈ a.primeFactors, (1 + (a.factorization p : ℝ)/(d.factorization p+1 : ℝ))) c d := by
    have cp : 0<c := by omega
    have yp : 0<y := by omega
    have logpos : 0 < Real.log (y:ℝ) := Real.log_pos (by exact_mod_cast hy)
    have power : (y:ℝ)^5≤(c:ℝ)^12 := by exact_mod_cast twelfth_bound y t c ht hyt hc
    have logpow := Real.log_le_log (pow_pos (Nat.cast_pos.mpr yp) _) power
    simp only [Real.log_pow] at logpow
    norm_num at logpow
    have lr : (5:ℝ)/12 ≤ Real.log c/Real.log y := (le_div_iff₀ logpos).mpr (by linarith)
    linarith [gain_lower c d y cp.ne' hy bc]
  rw [gain_mul a b d (by omega) (by omega) co]
  have h1 := component a ha ba
  have h2 := component b hb bb
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

end A355041Support.Growth

namespace A355041Support.Digits
open Finset

/-- The units column produces no carry when an odd prime divides 2n+1. -/
lemma first_quotient_even (n p : ℕ) (hp : p.Prime) (hd : p ∣ 2*n+1) :
    Even ((2*n)/p) := by
  obtain ⟨m,hm⟩ := hd
  have mpos : 0 < m := by by_contra! h; simp [show m=0 by omega] at hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero mpos.ne'
  have odd : Odd (p*(b+1)) := hm ▸ (show Odd (2*n+1) from ⟨n,rfl⟩)
  have ob := (Nat.odd_mul.mp odd).2
  rw [Nat.odd_iff] at ob
  rw [Nat.mul_succ] at hm
  have pp := hp.pos
  have identity : 2*n=p-1 + b*p := by rw [mul_comm b p]; omega
  rw [identity,Nat.add_mul_div_right _ _ pp,Nat.div_eq_of_lt (by omega),zero_add,Nat.even_iff]
  omega

theorem prime_power_le_double (n p : ℕ) (hp : p.Prime) (hd : p ∣ 2*n+1) (small : p≤2*n) :
    p^(n.centralBinom.factorization p+1) ≤ 2*n := by
  have valuation := A355041Support.Carry.central_exponent p n _ hp (Nat.lt_succ_self _)
  let L := Nat.log p (2*n)
  have lp : 0<L := Nat.log_pos hp.one_lt small
  have base := first_quotient_even n p hp hd
  have subset : ((Ico 1 (L+1)).filter fun j => Odd ((2*n)/p^j)) ⊆ Icc 2 L := by
    intro j hj
    obtain ⟨bounds,odd⟩ := Finset.mem_filter.mp hj
    obtain ⟨one,top⟩ := Finset.mem_Ico.mp bounds
    have ne : j≠1 := by rintro rfl; simp only [pow_one] at odd; exact Nat.not_even_iff_odd.mpr odd base
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have bound := Finset.card_le_card subset
  rw [Nat.card_Icc] at bound
  change n.centralBinom.factorization p = ((Ico 1 (L+1)).filter fun j => Odd ((2*n)/p^j)).card at valuation
  calc
    _ ≤ p^L := Nat.pow_le_pow_right hp.pos (by omega)
    _ ≤ 2*n := Nat.pow_log_le_self _ (by have := hp.pos; omega)

theorem prime_power_le (n p : ℕ) (hp : p.Prime) (hd : p ∣ 2*n+1) :
    p^(n.centralBinom.factorization p+1) ≤ 2*n+1 := by
  have maxp := Nat.le_of_dvd (by omega : 0<2*n+1) hd
  have valuation := A355041Support.Carry.central_exponent p n _ hp (Nat.lt_succ_self _)
  by_cases small : p≤2*n
  · exact (prime_power_le_double n p hp hd small).trans (by omega)
  · have hz : Nat.log p (2*n)=0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
    rw [hz] at valuation
    simp at valuation
    simpa [valuation] using maxp

end A355041Support.Digits

namespace A355041Support.Card
open Finset
open A355041Support.Growth
open A355041Support.Structure


/-- A real expression for the ratio keeps the old Catalan factor out of all computations. -/
theorem card_gain (m d : ℕ) (hm : m≠0) (hd : d≠0) :
    ((m*d).divisors.card : ℝ) = d.divisors.card * (fun a d : ℕ => ∏ p ∈ a.primeFactors, (1 + (a.factorization p : ℝ)/(d.factorization p+1 : ℝ))) m d := by
  have cross := A355041Support.Carry.count_product m d hm hd
  have eq : ((m*d).divisors.card : ℝ) * (∏ p ∈ m.primeFactors, ((d.factorization p : ℝ)+1)) =
      (d.divisors.card : ℝ) * ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + (d.factorization p : ℝ) +1) := by
    exact_mod_cast cross
  have conn (p : ℕ) : 1 + (m.factorization p : ℝ)/(d.factorization p+1 : ℝ) =
      ((m.factorization p : ℝ) + (d.factorization p : ℝ)+1)/(d.factorization p+1 : ℝ) := by
    field_simp
    ring
  try dsimp only
  simp_rw [conn]
  rw [Finset.prod_div_distrib,←mul_div_assoc]
  exact (eq_div_iff (by positivity)).mpr eq

end A355041Support.Card

namespace A355041Support.Neighbor
open Finset
open A355041Support.Structure


/-- The Catalan denominator at a Mersenne index has no odd prime factor. -/
theorem old_exponent (k p : ℕ) (hp : p.Prime) :
    (catalan (2^k-1)).factorization p = (fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p := by
  try dsimp only
  split_ifs with eq
  · subst p
    exact Nat.factorization_eq_zero_of_not_dvd
      (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr (catalan_odd_at_mersenne k)))
  let n := 2^k-1
  have np : n+1 = 2^k := by
    dsimp [n]
    apply Nat.sub_add_cancel
    exact Nat.succ_le_of_lt (by positivity)
  have nd : ¬p ∣ n+1 := by
    rw [np]
    intro dv
    exact eq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow dv))
  have central := A355041Support.Carry.central_exponent p n _ hp (Nat.lt_succ_self _)
  rw [← succ_mul_catalan_eq_centralBinom, Nat.factorization_mul (by omega) (catalan_ne_zero _),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd nd, zero_add] at central
  try dsimp only
  simp only [Nat.add_sub_cancel]
  exact central

/-- Balancing numerator and denominator before taking valuations allows shared primes. -/
theorem balance (k p : ℕ) :
    (catalan (2^k)).factorization p + (2^k+1).factorization p =
      (catalan (2^k-1)).factorization p + (2 * (2*(2^k-1)+1)).factorization p := by
  have p2 : 0<2^k := by positivity
  have h := congrArg (fun z : ℕ => z.factorization p) (catalan_ratio (2^k-1))
  rw [show 2^k-1+2=2^k+1 by omega, show 2^k-1+1=2^k by omega] at h
  simp only [Nat.factorization_mul (by omega : 2^k+1≠0) (catalan_ne_zero _),
    Nat.factorization_mul (by positivity : 2*(2*(2^k-1)+1)≠0) (catalan_ne_zero _),
    Finsupp.add_apply] at h
  omega

/-- All primes outside the specified support cancel in a ratio of divisor counts. -/
theorem cancel_outside (v w : ℕ) (hv : v≠0) (hw : w≠0) (s : Finset ℕ)
    (same : ∀ p, p ∉ s → v.factorization p = w.factorization p) :
    v.divisors.card * (∏ p ∈ s, (w.factorization p+1)) =
      w.divisors.card * ∏ p ∈ s, (v.factorization p+1) := by
  let u := s ∪ (v.primeFactors ∪ w.primeFactors)
  have su : s ⊆ u := Finset.subset_union_left
  have sv : v.primeFactors ⊆ u := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  have sw : w.primeFactors ⊆ u := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  rw [cardinal_on v hv u sv, cardinal_on w hw u sw, ← Finset.prod_sdiff su, ← Finset.prod_sdiff su]
  have outside : (∏ p ∈ u \ s, (v.factorization p + 1)) =
      ∏ p ∈ u \ s, (w.factorization p + 1) :=
    Finset.prod_congr rfl fun p hp => by rw [same p (Finset.mem_sdiff.mp hp).2]
  rw [outside]
  ring

/-- Use any prime support on which the multipliers have been factored. -/
theorem selected_ratio (k : ℕ) (s : Finset ℕ)
    (pr : ∀ p ∈ s, Nat.Prime p)
    (incA : (2*(2*(2^k-1)+1)).primeFactors ⊆ s) (incB : (2^k+1).primeFactors ⊆ s) :
    (catalan (2^k)).divisors.card * (∏ p ∈ s, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p+1)) =
      (catalan (2^k-1)).divisors.card *
        ∏ p ∈ s, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p + (2*(2*(2^k-1)+1)).factorization p -
          (2^k+1).factorization p + 1) := by
  have h := cancel_outside _ _ (catalan_ne_zero (2^k)) (catalan_ne_zero (2^k-1)) s (by
    intro p hp
    have za : (2*(2*(2^k-1)+1)).factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (fun h => hp (incA h))
    have zb : (2^k+1).factorization p = 0 := Finsupp.notMem_support_iff.mp (fun h => hp (incB h))
    simpa only [za,zb,add_zero] using balance k p)
  have before : (∏ p ∈ s, ((catalan (2^k-1)).factorization p+1)) =
      ∏ p ∈ s, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p+1) :=
    Finset.prod_congr rfl fun p hp => by rw [old_exponent k p (pr p hp)]
  have after : (∏ p ∈ s, ((catalan (2^k)).factorization p+1)) =
      ∏ p ∈ s, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p + (2*(2*(2^k-1)+1)).factorization p -
        (2^k+1).factorization p+1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have eq := balance k p
    rw [old_exponent k p (pr p hp)] at eq
    omega
  simpa only [before,after] using h

end A355041Support.Neighbor

namespace A355041Support.Neighbor
open Finset


/-- The comparison can be checked using only the two neighboring powers and their prime factors. -/
theorem compare_iff (k : ℕ) :
    (catalan (2^k-1)).divisors.card ≤ (catalan (2^k)).divisors.card ↔
      (fun k : ℕ => ∏ p ∈ (fun k : ℕ => ((fun k : ℕ => 2*(2*(2^k-1)+1)) k).primeFactors ∪ ((fun k : ℕ => 2^k+1) k).primeFactors) k, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p+1)) k ≤ (fun k : ℕ => ∏ p ∈ (fun k : ℕ => ((fun k : ℕ => 2*(2*(2^k-1)+1)) k).primeFactors ∪ ((fun k : ℕ => 2^k+1) k).primeFactors) k, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p + ((fun k : ℕ => 2*(2*(2^k-1)+1)) k).factorization p - ((fun k : ℕ => 2^k+1) k).factorization p + 1)) k := by
  have cross := selected_ratio k ((fun k : ℕ => ((fun k : ℕ => 2*(2*(2^k-1)+1)) k).primeFactors ∪ ((fun k : ℕ => 2^k+1) k).primeFactors) k) (by
    intro p hp
    rcases Finset.mem_union.mp hp with hn | hd <;> exact Nat.prime_of_mem_primeFactors ‹_›)
    Finset.subset_union_left Finset.subset_union_right
  change (catalan (2^k)).divisors.card * (fun k : ℕ => ∏ p ∈ (fun k : ℕ => ((fun k : ℕ => 2*(2*(2^k-1)+1)) k).primeFactors ∪ ((fun k : ℕ => 2^k+1) k).primeFactors) k, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p+1)) k =
    (catalan (2^k-1)).divisors.card * (fun k : ℕ => ∏ p ∈ (fun k : ℕ => ((fun k : ℕ => 2*(2*(2^k-1)+1)) k).primeFactors ∪ ((fun k : ℕ => 2^k+1) k).primeFactors) k, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p + ((fun k : ℕ => 2*(2*(2^k-1)+1)) k).factorization p - ((fun k : ℕ => 2^k+1) k).factorization p + 1)) k at cross
  have oldpos : 0 < (fun k : ℕ => ∏ p ∈ (fun k : ℕ => ((fun k : ℕ => 2*(2*(2^k-1)+1)) k).primeFactors ∪ ((fun k : ℕ => 2^k+1) k).primeFactors) k, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p+1)) k := Finset.prod_pos fun _ _ => Nat.succ_pos _
  have cardinal : 0 < (catalan (2^k-1)).divisors.card := Finset.card_pos.mpr
    ⟨1,Nat.one_mem_divisors.mpr (A355041Support.Structure.catalan_ne_zero _)⟩
  constructor
  · intro h
    have hp := Nat.mul_le_mul_right ((fun k : ℕ => ∏ p ∈ (fun k : ℕ => ((fun k : ℕ => 2*(2*(2^k-1)+1)) k).primeFactors ∪ ((fun k : ℕ => 2^k+1) k).primeFactors) k, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p+1)) k) h
    rw [cross] at hp
    exact Nat.le_of_mul_le_mul_left hp cardinal
  · intro h
    have hp := Nat.mul_le_mul_left (catalan (2^k-1)).divisors.card h
    rw [←cross] at hp
    exact Nat.le_of_mul_le_mul_right hp oldpos

end A355041Support.Neighbor

namespace A355041Support.Wagstaff

/-- The factor three removed from `2^k+1` has multiplicity exactly one for primes `k≥5`. -/
theorem three_free (k : ℕ) (hk : k.Prime) (large : 5≤k) : ¬ 3 ∣ (2^k+1)/3 := by
  have odd := hk.odd_of_ne_two (by omega)
  have nd : ¬3 ∣ k := fun h => (by omega : 3 ≠ k) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hk).mp h)
  have dv : 3 ∣ 2^k+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  have lift := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide) (by decide) (by decide) odd
  rw [one_pow,padicValNat.eq_zero_of_not_dvd nd,add_zero] at lift
  intro bad
  have squared : 3^2 ∣ 2^k+1 := by
    rw [←Nat.mul_div_cancel' dv]
    simpa [pow_two] using mul_dvd_mul_left 3 bad
  have h := (padicValNat_dvd_iff_le (by positivity : 2^k+1≠0)).mp squared
  rw [lift] at h
  norm_num [padicValNat_self] at h

/-- Every prime factor of the reduced Wagstaff number is 1 modulo `2k`. -/
theorem factor_congruence (k q : ℕ) (hk : k.Prime) (large : 5≤k) (hq : q.Prime)
    (dvd : q ∣ (2^k+1)/3) : 2*k ∣ q-1 := by
  have ok := hk.odd_of_ne_two (by omega)
  have three : 3 ∣ 2^k+1 := by simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow 2 1
  have raw := dvd.trans (Nat.div_dvd_of_dvd three)
  have q2 : q≠2 := by
    rintro rfl
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne_zero
    rw [pow_succ] at raw
    omega
  have q3 : q≠3 := fun he => three_free k hk large (he ▸ dvd)
  let : Fact q.Prime := ⟨hq⟩
  let : Fact k.Prime := ⟨hk⟩
  have z : (2:ZMod q)^k+1=0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2^k+1) q).mpr raw
  have zn : (-2 : ZMod q)^k=1 := by rw [ok.neg_pow]; linear_combination -z
  have nonone : (-2 : ZMod q)≠1 := by
    intro e
    have zero : (3:ZMod q)=0 := by linear_combination -e
    have h : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using zero)
    exact q3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)
  have nonzero : (-2:ZMod q)≠0 := by
    intro ze
    have := (ZMod.natCast_eq_zero_iff 2 q).mp (show ((2:ℕ):ZMod q)=0 by simpa using ze)
    exact q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have ord : orderOf (-2 : ZMod q)=k := orderOf_eq_prime zn nonone
  have kd : k ∣ q-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nonzero
  have oq := hq.odd_of_ne_two q2
  have divtwo : 2 ∣ q-1 := by rw [Nat.odd_iff] at oq; omega
  exact (Nat.coprime_two_left.mpr ok).mul_dvd_of_dvd_of_dvd divtwo kd

/-- A repeated Wagstaff prime factor is a base-two Wieferich prime. -/
theorem wieferich_of_repeated (k q : ℕ) (hk : k.Prime) (large : 5≤k) (hq : q.Prime)
    (dvd : q^2 ∣ (2^k+1)/3) : 2*k ∣ q-1 ∧ q^2 ∣ 2^(q-1)-1 := by
  have odd := hk.odd_of_ne_two (by omega)
  have three : 3 ∣ 2^k+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  have h := factor_congruence k q hk large hq ((dvd_pow_self q (by decide : 2≠0)).trans dvd)
  have raw := dvd.trans (Nat.div_dvd_of_dvd three)
  have id : 2^(2*k)-1 = (2^k+1)*(2^k-1) := by
    rw [Nat.mul_comm 2 k, pow_mul]
    simpa using Nat.pow_two_sub_pow_two (2^k) 1
  refine ⟨h,(show q^2 ∣ 2^(2*k)-1 from ?_).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 h)⟩
  rw [id]
  exact dvd_mul_of_dvd_left raw _

end A355041Support.Wagstaff

namespace A355041Support.Wagstaff
open Finset A355041Support.Structure

/-- At odd indices the common factor of the Catalan recurrence is exactly three. -/
theorem normalized (k : ℕ) (hk : Odd k) :
    ∃ a b d : ℕ, 2^k+1=3*b ∧ 2*(2^k-1)+1=3*a ∧
      Odd (a*d) ∧ catalan (2^k-1)=b*d ∧ catalan (2^k)=2*(a*d) := by
  have three : 3 ∣ 2^k+1 := by simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨b,hb⟩ := three
  have pk : 0<2^k := by positivity
  have bp : 0<b := by omega
  let a := 2*b-1
  have ha : 2*(2^k-1)+1 = 3*a := by dsimp [a]; omega
  have bo : Odd b := by
    obtain ⟨j,hj⟩ := hk
    rw [hj,pow_succ] at hb
    rw [Nat.odd_iff]
    omega
  have ab : b.Coprime a := by
    apply Nat.coprime_of_dvd
    intro p pp bdiv adiv
    have one := Nat.dvd_sub (dvd_mul_of_dvd_right bdiv 2) adiv
    rw [show 2*b-a=1 by dsimp [a]; omega] at one
    exact pp.not_dvd_one one
  have co : b.Coprime (2*a) := Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_two_right.mpr bo,ab⟩
  have ratio := catalan_ratio (2^k-1)
  rw [show 2^k-1+2=2^k+1 by omega,show 2^k-1+1=2^k by omega,hb,ha] at ratio
  have e : b*catalan (2^k)=2*a*catalan (2^k-1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    calc
      _ = (3*b)*catalan (2^k) := by ring
      _ = 2*(3*a)*catalan (2^k-1) := ratio
      _ = _ := by ring
  have bd : b ∣ catalan (2^k-1) := co.dvd_of_dvd_mul_left (e ▸ dvd_mul_right _ _)
  obtain ⟨d,hd⟩ := bd
  have do' : Odd d := (Nat.odd_mul.mp (hd ▸ catalan_odd_at_mersenne k)).2
  have ao : Odd a := by rw [Nat.odd_iff]; dsimp [a]; omega
  refine ⟨a,b,d,hb,ha,Nat.odd_mul.mpr ⟨ao,do'⟩,hd,?_⟩
  apply Nat.eq_of_mul_eq_mul_left bp
  rw [e,hd]
  ring

/-- The two neighboring factors of the square remain coprime after removing three. -/
theorem split_square (t a : ℕ) (ht : 4096≤t) (even : Even t) (eq : t^2=3*a+1) :
    ∃ u v : ℕ, a=u*v ∧ u.Coprime v ∧ t≤4*u ∧ t≤4*v := by
  have id : (t-1)*(t+1)=3*a := by
    have diff : t^2-1 = (t+1)*(t-1) := by simpa using Nat.pow_two_sub_pow_two t 1
    rw [mul_comm,←diff,eq]; omega
  have co : (t-1).Coprime (t+1) := by
    apply Nat.coprime_of_dvd
    intro p pp pleft pright
    have two := Nat.dvd_sub pright pleft
    rw [show t+1-(t-1)=2 by omega] at two
    have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp two
    subst p
    rw [Nat.even_iff] at even
    omega
  have byThree : 3 ∣ (t-1)*(t+1) := by rw [id]; exact dvd_mul_right 3 a
  rcases Nat.prime_three.dvd_mul.mp byThree with le | ri
  · obtain ⟨w,hw⟩ := le
    have wd : w ∣ t-1 := hw ▸ dvd_mul_left w 3
    refine ⟨w,t+1,?_,co.of_dvd_left wd,by omega,by omega⟩
    rw [hw] at id
    nlinarith
  · obtain ⟨w,hw⟩ := ri
    have wd : w ∣ t+1 := hw ▸ dvd_mul_left w 3
    refine ⟨t-1,w,?_,co.of_dvd_right wd,by omega,by omega⟩
    rw [hw] at id
    nlinarith

/-- The square splitting guarantees a gain exceeding two in the odd numerator. -/
theorem large_growth (k a b d : ℕ) (hk : Odd k) (hlarge : 23≤k)
    (ha : 2*(2^k-1)+1=3*a) (od : Odd (a*d)) (old : catalan (2^k-1)=b*d) :
    2*d.divisors.card < (a*d).divisors.card := by
  obtain ⟨h,kh⟩ := hk
  let t := 2^(h+1)
  let n := 2^k-1
  let y := 2*n+1
  have eqp : t^2=2^(k+1) := by dsimp [t]; rw [←pow_mul]; congr 1; omega
  have ek : 0<2^k := by positivity
  have subs : t^2=y+1 := by rw [eqp,pow_succ]; dsimp [y,n]; omega
  have ht : 4096≤t := by
    change 2^12≤2^(h+1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have et : Even t := by dsimp [t]; rw [pow_succ]; exact even_iff_two_dvd.mpr (dvd_mul_left _ _)
  obtain ⟨u,v,uv,co,lu,lv⟩ := split_square t a ht et (by rw [subs]; change 2*(2^k-1)+1+1=3*a+1; rw [ha])
  have hv0 : d≠0 := by rintro rfl; simp at od
  have cb0 := (Nat.centralBinom_pos n).ne'
  have divides : d ∣ n.centralBinom := by
    rw [←succ_mul_catalan_eq_centralBinom,show catalan n=b*d from old]
    exact (dvd_mul_left d b).trans (dvd_mul_left _ _)
  have vle := (Nat.factorization_le_iff_dvd hv0 cb0).mpr divides
  have power (p : ℕ) (prime : p.Prime) (dvd : p ∣ y) : p^(d.factorization p+1)≤y :=
    (Nat.pow_le_pow_right prime.pos (Nat.add_le_add_right (vle p) 1)).trans
      (A355041Support.Digits.prime_power_le n p prime dvd)
  have ud : u ∣ y := by change u ∣ 2*(2^k-1)+1; rw [ha,uv]; exact (dvd_mul_right u v).trans (dvd_mul_left _ _)
  have vd : v ∣ y := by change v ∣ 2*(2^k-1)+1; rw [ha,uv]; exact (dvd_mul_left v u).trans (dvd_mul_left _ _)
  have pk : 2^3≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
  have grow := A355041Support.Growth.two_factor_gain u v d y t co (by dsimp [y,n]; omega) ht
    (by omega) lu lv
    (fun p hp => power p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans ud))
    (fun p hp => power p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans vd))
  rw [←uv] at grow
  have card := A355041Support.Card.card_gain a d (by omega) hv0
  have dpos : (0:ℝ)<d.divisors.card := by exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hv0⟩)
  exact_mod_cast (show (2:ℝ)*d.divisors.card<(a*d).divisors.card by nlinarith)

/-- Song's prime-index comparison is strict whenever the reduced denominator has at most four divisors. -/
theorem four_divisors (k : ℕ) (hk : Odd k) (hlarge : 23≤k)
    (few : ((2^k+1)/3).divisors.card≤4) :
    (catalan (2^k-1)).divisors.card < (catalan (2^k)).divisors.card := by
  obtain ⟨a,b,d,hb,ha,od,old,new⟩ := normalized k hk
  rw [hb,Nat.mul_div_cancel_left _ (by decide : 0<3)] at few
  have strict := large_growth k a b d hk hlarge ha od old
  rw [old,new,(Nat.coprime_two_left.mpr od).card_divisors_mul]
  have compare : (b*d).divisors.card ≤ b.divisors.card*d.divisors.card := by
    rw [Nat.divisors_mul]; exact Finset.card_mul_le
  norm_num [Nat.prime_two.divisors]
  nlinarith [Nat.mul_le_mul_right d.divisors.card few]

end A355041Support.Wagstaff

namespace A355041Support.Wagstaff
open Finset A355041Support.Neighbor A355041Support.Structure

theorem prime_denominator (k : ℕ) (odd : Odd k) (prime : ((2^k+1)/3).Prime) :
    (catalan (2^k-1)).divisors.card ≤ (catalan (2^k)).divisors.card := by
  obtain ⟨a,b,d,e,_,od,old,new⟩ := normalized k odd
  rw [e,Nat.mul_div_cancel_left _ (by decide : 0<3)] at prime
  have db : b.divisors.card=2 := by rw [prime.divisors]; simp [prime.ne_one.symm]
  have cb : (b*d).divisors.card ≤ b.divisors.card*d.divisors.card := by
    rw [Nat.divisors_mul]; exact Finset.card_mul_le
  have cd := Finset.card_le_card (Nat.divisors_subset_of_dvd (Odd.pos od).ne' (dvd_mul_left d a))
  rw [old,new,(Nat.coprime_two_left.mpr od).card_divisors_mul]
  rw [db] at cb
  norm_num [Nat.prime_two.divisors]
  omega

theorem small_indices (k : ℕ) (prime : k.Prime) (hk : k<23) :
    (catalan (2^k-1)).divisors.card ≤ (catalan (2^k)).divisors.card := by
  by_cases two : k=2
  · subst k
    decide +kernel
  apply prime_denominator k (prime.odd_of_ne_two two)
  interval_cases k <;> norm_num at *

theorem squarefree_count (b : ℕ) (sq : Squarefree b) : b.divisors.card = 2^b.primeFactors.card := by
  rw [cardinal_on b sq.ne_zero b.primeFactors (Finset.Subset.rfl)]
  have one (p : ℕ) (hp : p ∈ b.primeFactors) : b.factorization p = 1 := by
    have pos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd sq.ne_zero (Nat.dvd_of_mem_primeFactors hp)
    have le := sq.natFactorization_le_one p
    omega
  calc
    _ = ∏ _p ∈ b.primeFactors, (2:ℕ) := Finset.prod_congr rfl fun p hp => by rw [one p hp]
    _ = _ := Finset.prod_const _

/-- Neither of the classical base-two Wieferich primes can occur above prime index 19. -/
theorem exclude_known_wieferich (k q : ℕ) (hk : k.Prime) (large : 23≤k)
    (congruent : 2*k ∣ q-1) : q≠1093 ∧ q≠3511 := by
  have kd : k ∣ q-1 := (dvd_mul_left k 2).trans congruent
  have avoids (m : ℕ) (hm : 0 < m) (bound : m≤13) : ¬ k ∣ m := fun dv => by
    have := Nat.le_of_dvd hm dv
    omega
  constructor <;> rintro rfl
  · change k ∣ 1092 at kd
    rw [show 1092=2*2*3*7*13 by decide] at kd
    simp only [hk.dvd_mul,avoids 2 (by decide) (by decide),avoids 3 (by decide) (by decide),
      avoids 7 (by decide) (by decide),avoids 13 (by decide) (by decide),or_self] at kd
  · change k ∣ 3510 at kd
    rw [show 3510=2*3*3*3*5*13 by decide] at kd
    simp only [hk.dvd_mul,avoids 2 (by decide) (by decide),avoids 3 (by decide) (by decide),
      avoids 5 (by decide) (by decide),avoids 13 (by decide) (by decide),or_self] at kd

/-- Signed contribution of the denominator, computed without constructing either Catalan number. -/

theorem four_loss (k : ℕ) (hk : Odd k) (hlarge : 23≤k)
    (low : (fun k : ℕ => ∏ p ∈ ((2^k+1)/3).primeFactors, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p + 1)) k ≤ 4*(fun k : ℕ => let b := (2^k+1)/3; ∏ p ∈ b.primeFactors, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p - b.factorization p + 1)) k) :
    (catalan (2^k-1)).divisors.card < (catalan (2^k)).divisors.card := by
  obtain ⟨a,b,d,hb,ha,od,old,new⟩ := normalized k hk
  have bp : b ≠ 0 := by intro e; simp [e] at hb
  have dp : d ≠ 0 := by rintro rfl; simp at od
  have ex (p : ℕ) (hp : p ∈ b.primeFactors) :
      (fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p = b.factorization p+d.factorization p := by
    rw [←old_exponent k p (Nat.prime_of_mem_primeFactors hp),old,
      Nat.factorization_mul bp dp,Finsupp.add_apply]
  dsimp only at low
  rw [hb,Nat.mul_div_cancel_left _ (by decide : 0<3)] at low
  have dn : (∏ p ∈ b.primeFactors, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p - b.factorization p + 1)) =
      ∏ p ∈ b.primeFactors, (d.factorization p+1) := Finset.prod_congr rfl fun p hp => by rw [ex p hp]; omega
  have nm : (∏ p ∈ b.primeFactors, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p + 1)) =
      ∏ p ∈ b.primeFactors, (b.factorization p+d.factorization p+1) :=
    Finset.prod_congr rfl fun p hp => by rw [ex p hp]
  rw [dn,nm] at low
  have h := Nat.mul_le_mul_left d.divisors.card low
  rw [←A355041Support.Carry.count_product b d bp dp] at h
  rw [show d.divisors.card*(4*(∏ p ∈ b.primeFactors, (d.factorization p+1))) =
       (4*d.divisors.card)*(∏ p ∈ b.primeFactors, (d.factorization p+1)) by ring] at h
  have oldBound := Nat.le_of_mul_le_mul_right h (Finset.prod_pos fun _ _ => Nat.succ_pos _)
  have strict := large_growth k a b d hk hlarge ha od old
  rw [old,new,(Nat.coprime_two_left.mpr od).card_divisors_mul]
  norm_num [Nat.prime_two.divisors]
  omega

end A355041Support.Wagstaff

namespace OMA.R_oeis_a355041_R1

open Finset A355041Support.Wagstaff A355041Support.Neighbor

/-- The squarefree obstruction requires at least three distinct prime factors, each 1 modulo 2k. -/
def H1 : Prop := ∀ k : ℕ, k.Prime → 23≤k →
  let y := 2*(2^k-1)
  let a := 2*(y+1)
  let c := 2^k+1
  let b := c/3
  let s := a.primeFactors ∪ c.primeFactors
  let old (p : ℕ) := if p=2 then 0 else ((Finset.Icc 1 (Nat.log p y)).filter fun j => Odd (y/p^j)).card
  let lossNum := ∏ p ∈ b.primeFactors, (old p+1)
  let lossDen := ∏ p ∈ b.primeFactors, (old p-b.factorization p+1)
  Squarefree b → 3≤b.primeFactors.card → (∀ q ∈ b.primeFactors, 2*k ∣ q-1) →
    4*lossDen < lossNum →
    (∏ p ∈ s, (old p+1)) ≤ ∏ p ∈ s, (old p+a.factorization p-c.factorization p+1)

/-- A repeated factor yields a base-two Wieferich prime with a specified order constraint. -/
def H2 : Prop := ∀ k q : ℕ, k.Prime → 23≤k →
  let y := 2*(2^k-1)
  let a := 2*(y+1)
  let c := 2^k+1
  let b := c/3
  let s := a.primeFactors ∪ c.primeFactors
  let old (p : ℕ) := if p=2 then 0 else ((Finset.Icc 1 (Nat.log p y)).filter fun j => Odd (y/p^j)).card
  let lossNum := ∏ p ∈ b.primeFactors, (old p+1)
  let lossDen := ∏ p ∈ b.primeFactors, (old p-b.factorization p+1)
  4<b.divisors.card → 4*lossDen < lossNum → q.Prime → q^2 ∣ b →
    2*k ∣ q-1 → q^2 ∣ 2^(q-1)-1 → q≠1093 → q≠3511 →
    (∏ p ∈ s, (old p+1)) ≤ ∏ p ∈ s, (old p+a.factorization p-c.factorization p+1)

theorem reduce (hs : H1) (hr : H2) (k : ℕ) (hk : k.Prime) :
    (catalan (2^k-1)).divisors.card ≤ (catalan (2^k)).divisors.card := by
  by_cases small : k<23
  · exact small_indices k hk small
  let b := (2^k+1)/3
  have large : 23≤k := by omega
  by_cases few : b.divisors.card≤4
  · exact (four_divisors k (hk.odd_of_ne_two (by omega)) large few).le
  by_cases low : (fun k : ℕ => ∏ p ∈ ((2^k+1)/3).primeFactors, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p + 1)) k ≤ 4*(fun k : ℕ => let b := (2^k+1)/3; ∏ p ∈ b.primeFactors, ((fun k p : ℕ => if p=2 then 0 else (fun m p : ℕ => ((Finset.Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card) (2*(2^k-1)+1) p) k p - b.factorization p + 1)) k
  · exact (four_loss k (hk.odd_of_ne_two (by omega)) large low).le
  apply (A355041Support.Neighbor.compare_iff k).mpr
  by_cases sq : Squarefree b
  · have count := squarefree_count b sq
    have many : 3≤b.primeFactors.card := by
      by_contra! smallSupport
      have bound := Nat.pow_le_pow_right (by decide : 0<2) (show b.primeFactors.card≤2 by omega)
      omega
    exact hs k hk large sq many (fun q hq => factor_congruence k q hk (by omega)
      (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)) (Nat.lt_of_not_ge low)
  · rw [Nat.squarefree_iff_prime_squarefree] at sq
    push_neg at sq
    obtain ⟨q,hq,dv⟩ := sq
    have qsq : q^2∣b := by simpa [pow_two] using dv
    obtain ⟨congruent,wieferich⟩ := wieferich_of_repeated k q hk (by omega) hq qsq
    obtain ⟨ne1093,ne3511⟩ := exclude_known_wieferich k q hk large congruent
    exact hr k q hk large (Nat.lt_of_not_ge few) (Nat.lt_of_not_ge low) hq qsq congruent wieferich ne1093 ne3511

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355041.main := by
  exact reduce

end OMA.R_oeis_a355041_R1
