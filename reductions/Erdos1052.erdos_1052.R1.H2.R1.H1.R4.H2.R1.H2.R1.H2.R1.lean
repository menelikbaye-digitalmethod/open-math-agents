import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1

/-!
# Large prime divisors outside the binary component

Let `n` be unitary perfect, `a = v₂(n)` and `s = 2^a+1`. Once `a` is large,
odd primes that do not divide `s` and exceed `L*(a+1)` supply at least the
fraction `d/(d+1)` of the `a+1` factors of two in the unitary divisor-sum
equation, for any fixed `L,d`. This includes repeated prime divisors.

OortCloudd proved concentration outside `s` without a size cutoff in
`R4.H1.R2.H2.R3`; the prime-power shift inequality below is from that file.
The shifted-prime estimate `sparse_binary_cost` and its two auxiliary lemmas
are from Acelogic's `R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R2.H1.R1`.
Combining the two estimates at the exponent scale removes small outside
primes even if they occur to arbitrarily high powers.

The odd part of `n` also equals `s*b` with `s^k ≤ C_k*b^(k+1)` for every `k`.
This follows by multiplying the odd parts of the successors of primes in `s`.
In fact the radical of the large primes outside `s` alone satisfies the same
lower bound, by applying the Mersenne-product estimate from `R1.H2.R1`.
The two open steps bound the shares supplied by large simple and repeated
outside primes separately, each strictly below one half up to an additive constant.
The product balance and the fixed-support-size finiteness theorem used here
are due to Subbarao and Warren, as formalized by adammcarter.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R1

open Finset

private theorem seed_not_seven {p a : ℕ} (hp : p.Prime) (hit : p ∣ 2^a+1) : p%8 ≠ 7 := by
  intro seven
  let : Fact p.Prime := ⟨hp⟩
  have square := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inr seven)
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at zero
  have minus : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left zero
  have negSquare : IsSquare (-1 : ZMod p) := minus ▸ square.pow a
  exact ZMod.exists_sq_eq_neg_one_iff.mp negSquare (by omega)

theorem seed_successor_two_part {p a : ℕ} (hp : p.Prime) (hit : p ∣ 2^a+1) (e : ℕ) :
    (1+p^e).factorization 2 ≤ 2 := by
  by_contra! large
  have eight : 8 ∣ 1+p^e := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
    (show 3 ≤ (1+p^e).factorization 2 by omega)
  by_cases two : p = 2
  · subst p
    rcases e with _ | e
    · norm_num at eight
    · rw [pow_succ] at eight
      omega
  have no7 := seed_not_seven hp hit
  have notNeg : (p : ZMod 8) ≠ -1 := by
    intro eq
    have seven : (p : ZMod 8) = (7 : ℕ) := eq.trans (by decide)
    exact no7 ((ZMod.natCast_eq_natCast_iff p 7 8).mp seven)
  have square : (p : ZMod 8)^2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two two
    rw [hk]
    push_cast
    exact (by decide : ∀ x : ZMod 8, (2*x+1)^2=1) _
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr eight
  push_cast at zero
  have minus : (p : ZMod 8)^e = -1 := eq_neg_of_add_eq_zero_right zero
  have reduce : (p : ZMod 8)^e = (p : ZMod 8)^(e%2) := by
    conv_lhs => rw [← Nat.div_add_mod e 2, pow_add, pow_mul, square, one_pow, one_mul]
  rw [reduce] at minus
  rcases Nat.mod_two_eq_zero_or_one e with h | h
  · rw [h, pow_zero] at minus
    exact (by decide : (1 : ZMod 8) ≠ -1) minus
  · exact notNeg (by simpa only [h, pow_one] using minus)

/-- The exponential loss per distinct prime factor is bounded by an arbitrarily
small power of the integer, uniformly in its factorization. -/
theorem prime_card_loss (k : ℕ) : ∃ C : ℕ, ∀ t : ℕ, t ≠ 0 →
    (4^t.primeFactors.card)^k ≤ C*t := by
  let A := 4^k
  refine ⟨A^A, fun t nonzero => ?_⟩
  let small := t.primeFactors.filter (fun p => p < A)
  let big := t.primeFactors.filter (fun p => ¬p < A)
  have card : small.card ≤ A := by
    exact (Finset.card_le_card (show small ⊆ range A from fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans_eq
      (card_range A)
  have pos : 0 < A := by dsimp [A]; positivity
  have lo : A^small.card ≤ A^A := Nat.pow_le_pow_right pos card
  have hi : A^big.card ≤ ∏ p ∈ big, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => Nat.le_of_not_gt (mem_filter.mp hp).2
  have whole : (∏ p ∈ big, p) ∣ t := (Finset.prod_dvd_prod_of_subset _ _ _
    (filter_subset ..)).trans (Nat.prod_primeFactors_dvd t)
  have split := Finset.card_filter_add_card_filter_not (s := t.primeFactors) (p := fun p => p<A)
  change small.card + big.card = t.primeFactors.card at split
  calc
    _ = A^t.primeFactors.card := by dsimp [A]; rw [← pow_mul, ← pow_mul, Nat.mul_comm _ k]
    _ = A^small.card*A^big.card := by rw [← split,pow_add]
    _ ≤ _ := Nat.mul_le_mul lo (hi.trans (Nat.le_of_dvd nonzero.bot_lt whole))

/-- The first odd successor factors multiply to a divisor of `b`. In
particular the entire binary source is at most `4^ω(s)` times `b`. -/
theorem source_export {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (aPos : 0 < padicValNat 2 n) :
    let a := padicValNat 2 n
    let s := 2^a+1
    let m := n / 2^a
    s ∣ m →
    let b := m/s
    let T := ∏ p ∈ s.primeFactors, ordCompl[2] (1+p^n.factorization p)
    T ∣ b ∧ s ≤ 4^s.primeFactors.card*T := by
  intro a s m seedDiv b T
  have n0 := perfect.2.ne'
  have fa : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat aPos, n0⟩
  have sOdd : Odd s := (Nat.even_pow.mpr ⟨even_two, aPos.ne'⟩).add_one
  have s0 := sOdd.pos.ne'
  have split : s*b = m := Nat.mul_div_cancel' seedDiv
  have mn : m ∣ n := Nat.div_dvd_of_dvd pow_padicValNat_dvd
  have sn : s ∣ n := seedDiv.trans mn
  have inclusion : s.primeFactors ⊆ n.primeFactors.erase 2 := by
    intro p hp
    refine mem_erase.mpr ⟨?_, Nat.primeFactors_mono sn n0 hp⟩
    rintro rfl
    exact sOdd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  let odd : ℕ →* ℕ :=
    { toFun := fun t => ordCompl[2] t
      map_one' := by simp
      map_mul' := fun x y => Nat.ordCompl_mul x y 2 }
  have balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul perfect
  rw [← Finset.mul_prod_erase _ _ h2, fa, add_comm 1 (2^a)] at balance
  have oddEq := congrArg odd balance
  rw [map_mul, map_prod] at oddEq
  have smap : odd s = s := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd s Nat.prime_two).mpr
    (Or.inr sOdd.not_two_dvd_nat)
  have rhs : odd (2*n) = m := by
    change ordCompl[2] (2^1*n) = n/2^a
    rw [Nat.ordCompl_self_pow_mul n 1 Nat.prime_two]
    exact congrArg (fun j => n/2^j) fa
  change odd s * (∏ p ∈ n.primeFactors.erase 2, odd (1+p^n.factorization p)) = odd (2*n) at oddEq
  rw [smap, rhs, ← split] at oddEq
  have full := Nat.eq_of_mul_eq_mul_left sOdd.pos oddEq
  refine ⟨?_, ?_⟩
  · rw [← full]
    apply Finset.prod_dvd_prod_of_subset _ _ _ inclusion
  · have each (p : ℕ) (hp : p ∈ s.primeFactors) :
        p^s.factorization p ≤ 4*odd (1+p^n.factorization p) := by
      have fac := (Nat.factorization_le_iff_dvd s0 n0).mpr sn p
      have monotone := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos fac
      have v := seed_successor_two_part (a := a) (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp) (n.factorization p)
      have bound := Nat.pow_le_pow_right Nat.zero_lt_two v
      have eq := Nat.ordProj_mul_ordCompl_eq_self (1+p^n.factorization p) 2
      change 2^(1+p^n.factorization p).factorization 2 * odd (1+p^n.factorization p) = _ at eq
      have le := Nat.mul_le_mul_right (odd (1+p^n.factorization p)) bound
      exact monotone.trans ((Nat.le_add_left _ _).trans (eq ▸ le))
    have product := Finset.prod_le_prod' each
    rw [← Nat.prod_primeFactors_pow_factorization s0, Finset.prod_mul_distrib, Finset.prod_const] at product
    exact product

/-- For every `k`, `b^(k+1)` dominates `s^k` up to a constant depending
only on `k`. In particular no fixed sublinear power of `s` can bound `b`
along a family with unbounded binary exponent. -/
theorem quotient_growth (k : ℕ) : ∃ C : ℕ, ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    let a := padicValNat 2 n
    let s := 2^a+1
    let m := n/2^a
    s ∣ m → s^k ≤ C*(m/s)^(k+1) := by
  obtain ⟨C, loss⟩ := prime_card_loss (k+1)
  refine ⟨C, ?_⟩
  intro n hn ha a s m d
  obtain ⟨dT, exportBound⟩ := source_export hn ha d
  have hm : m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn.2 pow_padicValNat_dvd) (by positivity)).ne'
  have hs : 0 < s := Nat.succ_pos _
  have hb : 0 < m/s := Nat.div_pos (Nat.le_of_dvd hm.bot_lt d) hs
  have bound : s ≤ 4^s.primeFactors.card*(m/s) := exportBound.trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hb dT))
  have power := Nat.pow_le_pow_left bound (k+1)
  rw [mul_pow] at power
  have final := power.trans (Nat.mul_le_mul_right ((m/s)^(k+1)) (loss s hs.ne'))
  rw [pow_succ] at final
  exact Nat.le_of_mul_le_mul_right (by simpa only [mul_right_comm C s] using final) hs

-- Prime-power shift comparison from OortCloudd.
private lemma shifted_weight_le {p e : ℕ} (po : Odd p) :
    (p^e+1).factorization 2 ≤ (p+1).factorization 2 := by
  have one : 1 ≤ (p+1).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p+1≠0)).mp
    (by obtain ⟨i,hi⟩ := po; omega)
  rcases Nat.even_or_odd' e with ⟨k,eq|eq⟩
  · have od := po.pow (n:=k)
    obtain ⟨j,hj⟩ := od
    have not4 : ¬4∣p^e+1 := by
      rw [eq,pow_mul',pow_two,hj]
      intro d; rcases d with ⟨t,ht⟩
      have h2 : 4*(j*j+j)+2=4*t := by nlinarith only [ht]
      omega
    have bound : (p^e+1).factorization 2<2 := by
      by_contra! high
      exact not4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p^e+1≠0)).mpr high)
    omega
  · have oddFactor (k : ℕ) : ∃t, p^(2*k+1)+1=(p+1)*(2*t+1) := by
      induction k with
      | zero => exact ⟨0,by simp⟩
      | succ k ih =>
        obtain ⟨t,ht⟩ := ih
        obtain ⟨j,hj⟩ := po
        refine ⟨t+p^(2*k+1)*j,?_⟩
        rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
        nlinarith only [ht,congrArg (fun x : ℕ => p^(2*k+1)*(p+1)*x) hj]
    obtain ⟨t,ht⟩ := oddFactor k
    rw [eq,ht,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣2*t+1),add_zero]

-- Shifted-prime cutoff and Chebyshev estimate from Acelogic.
/-- Split the total binary cost of distinct successors at height h. Only
successors divisible by 2^h contribute to the excess, and after division
they are distinct positive integers at most (P+1)/2^h. -/
theorem cutoff (S : Finset ℕ) (P h : ℕ) (hP : ∀ q ∈ S, q ≤ P) :
    ∑ q ∈ S, (q+1).factorization 2 ≤ h * S.card + (P+1)/2^h := by
  classical
  let B : ℕ := 2^h
  let T := S.filter (fun q => B ∣ q+1)
  let g := fun q : ℕ => (q+1)/B - 1
  have hpB : 0 < B := by dsimp [B]; positivity
  have quotient (q : ℕ) (hd : B ∣ q+1) : 0 < (q+1)/B :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpB
  have hg (q : ℕ) (hd : B ∣ q+1) : g q + 1 = (q+1)/B := by
    have := quotient q hd
    dsimp [g]
    omega
  have decompose (q : ℕ) :
      (q+1).factorization 2 ≤ h + (if B ∣ q+1 then (g q+1).factorization 2 else 0) := by
    by_cases hd : B ∣ q+1
    · rw [if_pos hd,hg q hd]
      have val := congrArg (fun x : ℕ => x.factorization 2) (Nat.mul_div_cancel' hd)
      change (B*((q+1)/B)).factorization 2 = (q+1).factorization 2 at val
      rw [Nat.factorization_mul hpB.ne' (quotient q hd).ne',Finsupp.add_apply,
        show B.factorization 2 = h from Nat.factorization_pow_self Nat.prime_two] at val
      omega
    · rw [if_neg hd,add_zero]
      exact le_of_lt (lt_of_not_ge (fun hle => hd ((Nat.prime_two.pow_dvd_iff_le_factorization
        (by omega : q+1≠0)).mpr hle)))
  have hsum := Finset.sum_le_sum (s := S) (fun q _ => decompose q)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.sum_filter] at hsum
  have hinj : Set.InjOn g (T : Set ℕ) := by
    intro x hx y hy heq
    have hxD := (Finset.mem_filter.mp (show x ∈ T from hx)).2
    have hyD := (Finset.mem_filter.mp (show y ∈ T from hy)).2
    have hdq : (x+1)/B = (y+1)/B := by rw [← hg x hxD,← hg y hyD,heq]
    have he := congrArg (B * ·) hdq
    rw [Nat.mul_div_cancel' hxD,Nat.mul_div_cancel' hyD] at he
    omega
  have hsub : T.image g ⊆ Finset.range ((P+1)/B) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hqS,hd⟩ := Finset.mem_filter.mp hq
    have hle := Nat.div_le_div_right (Nat.add_le_add_right (hP q hqS) 1) (c := B)
    have := hg q hd
    exact Finset.mem_range.mpr (by omega)
  have htail := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (x+1).factorization 2)
    hsub (by intros; positivity)
  rw [Finset.sum_image hinj] at htail
  rw [← Nat.factorization_prod_apply (S := range ((P+1)/B)) (g := fun x => x+1) (by intros; omega),
    ← Nat.factorial_eq_prod_range_add_one] at htail
  have hfac := Nat.factorization_factorial_le_div_pred Nat.prime_two ((P+1)/B)
  norm_num at hfac
  change (∑ q ∈ S, (q+1).factorization 2) ≤ S.card*h + ∑ q ∈ T, (g q+1).factorization 2 at hsum
  change (∑ q ∈ T, (g q+1).factorization 2) ≤ _ at htail
  rw [Nat.mul_comm S.card h] at hsum
  exact hsum.trans (Nat.add_le_add_left (htail.trans hfac) _)

open Filter in
theorem sparse_count (L : ℕ) : ∃ N : ℕ, ∀ P ≥ N, L * Nat.primeCounting P ≤ P := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  obtain ⟨y,hy⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop
    ((L+1 : ℝ)*(Real.log 4+1)))
  obtain ⟨N,hN⟩ := exists_nat_ge (max x y)
  refine ⟨N,fun P hP => ?_⟩
  have large : max x y ≤ (P : ℝ) := hN.trans (by exact_mod_cast hP)
  have pc := hx (P : ℝ) ((le_max_left ..).trans large)
  have lg := hy (P : ℝ) ((le_max_right ..).trans large)
  rw [Nat.floor_natCast] at pc
  have hp : 0 < Real.log 4+1 := by positivity
  have pos : 0 < Real.log (P : ℝ) := lt_of_lt_of_le (by positivity) lg
  have hpcount := (le_div_iff₀ pos).mp pc
  have large_log := mul_le_mul_of_nonneg_left lg (by positivity : (0 : ℝ) ≤ Nat.primeCounting P)
  have out : (L : ℝ)*Nat.primeCounting P ≤ P := by
    apply le_of_mul_le_mul_left (a := Real.log 4+1) _ hp
    nlinarith [show (0 : ℝ) ≤ Nat.primeCounting P by positivity]
  exact_mod_cast out

/-- The binary cost of any set of shifted primes below P is o(P), in a
quantified integer form that leaves room for the ternary seed. -/
theorem sparse_binary_cost (D : ℕ) : ∃ N : ℕ, ∀ P ≥ N, ∀ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ q ≤ P) →
    D * (3 + ∑ q ∈ S, (q+1).factorization 2) < P - 1 := by
  let h := 4*D+1
  obtain ⟨N,hN⟩ := sparse_count (4*D*h)
  refine ⟨max N (12*D+8),?_⟩
  intro P hP S hS
  have sub : S ⊆ Nat.primesLE P := fun q hq => Nat.mem_primesLE.mpr (hS q hq).symm
  have hcard := Finset.card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  have a := cutoff S P h (fun q hq => (hS q hq).2)
  have small := (Nat.mul_le_mul_left (4*D*h) hcard).trans (hN P (by omega))
  have hpow : 4*D ≤ 2^h := (show 4*D ≤ h by dsimp [h]; omega).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have tail := (Nat.mul_le_mul_right ((P+1)/2^h) hpow).trans (Nat.mul_div_le (P+1) (2^h))
  have both := Nat.mul_le_mul_left (4*D) a
  rw [Nat.mul_add,← Nat.mul_assoc] at both
  have hp : 12*D+8 ≤ P := by omega
  have total := both.trans (Nat.add_le_add small tail)
  rw [Nat.mul_assoc] at total
  rw [Nat.mul_add]
  omega

private theorem seed_card_scale (k : ℕ) : ∃ C : ℕ, ∀ a : ℕ,
    k*(2*(2^a+1 : ℕ).primeFactors.card) ≤ a+1+C := by
  obtain ⟨C, loss⟩ := prime_card_loss k
  refine ⟨C, fun a => ?_⟩
  let s := 2^a+1
  have small : s ≤ 2^(a+1) := by
    dsimp [s]
    rw [pow_succ]
    have := Nat.one_le_pow a 2 (by decide)
    omega
  have powers : 2^(k*(2*s.primeFactors.card)) ≤ 2^(a+1+C) := calc
    _ = (4^s.primeFactors.card)^k := by
      rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm k, Nat.mul_assoc]
    _ ≤ C*s := loss s (Nat.succ_ne_zero _)
    _ ≤ 2^C*2^(a+1) := Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) small
    _ = _ := by rw [← pow_add, Nat.add_comm C]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powers

/-- The `v₂(q+1)` contribution of primes below any fixed multiple of `a+1`
is `o(a+1)`, uniformly over the set of primes. -/
private theorem small_shift_scale (L k : ℕ) : ∃ C : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
    (∀ q ∈ T, q.Prime ∧ q ≤ L*(a+1)) →
    k*(∑ q ∈ T, (q+1).factorization 2) ≤ a+1+C := by
  obtain ⟨N, bound⟩ := sparse_binary_cost ((L+1)*k)
  refine ⟨N, fun a T primes => ?_⟩
  let P := (L+1)*(a+1+N)
  have big : N ≤ P := (Nat.le_add_left N _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos L))
  have cutoff_le : L*(a+1) ≤ P := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_add_right _ _)
  have h := bound P big T (fun q hq => ⟨(primes q hq).1, (primes q hq).2.trans cutoff_le⟩)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos L)
  calc
    (L+1)*(k*(∑ q ∈ T, (q+1).factorization 2))
        ≤ ((L+1)*k)*(3+∑ q ∈ T, (q+1).factorization 2) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.le_add_left _ 3)
    _ ≤ P := by omega

/-- The sum of the successor valuations over all odd prime bases is exactly `a+1`. -/
private theorem total_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) :
    (∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization 2) =
      padicValNat 2 n+1 := by
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn.2.ne'⟩
  have eq := congrArg (fun t : ℕ => t.factorization 2)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (by intros; omega), ← Finset.add_sum_erase _ _ h2,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_def n Nat.prime_two] at eq
  have odd := (Nat.even_pow.mpr ⟨even_two, ha.ne'⟩).add_one
  have zero : (1+2^padicValNat 2 n).factorization 2 = 0 := by
    rw [Nat.add_comm]
    exact Nat.factorization_eq_zero_of_not_dvd odd.not_two_dvd_nat
  rw [zero, zero_add, Nat.Prime.factorization_self Nat.prime_two, Nat.add_comm] at eq
  exact eq

/-- Primes dividing the binary component, together with all odd primes below
a fixed linear cutoff, supply a sublinear number of factors of two. -/
theorem discarded_weight (L k : ℕ) : ∃ C : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let T := (n.primeFactors.erase 2).filter fun p => p ∣ 2^a+1 ∨ p ≤ L*(a+1)
    k*(∑ p ∈ T, (1+p^n.factorization p).factorization 2) ≤ a+1+C := by
  obtain ⟨C₁, seedBound⟩ := seed_card_scale (2*k)
  obtain ⟨C₂, smallBound⟩ := small_shift_scale L (2*k)
  refine ⟨C₁+C₂, ?_⟩
  intro n a T
  let s := 2^a+1
  let w := fun p : ℕ => (1+p^n.factorization p).factorization 2
  let I := T.filter (fun p => p ∣ s)
  let J := T.filter (fun p => ¬p ∣ s)
  have inside (p : ℕ) (h : p ∈ T) : p.Prime ∧ p ≠ 2 :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (mem_filter.mp h).1),
      (mem_erase.mp (mem_filter.mp h).1).1⟩
  have sub : I ⊆ s.primeFactors := by
    intro p hp
    obtain ⟨m,d⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(inside p m).1, d, Nat.succ_ne_zero _⟩
  have seed : (∑ p ∈ I, w p) ≤ 2*s.primeFactors.card := calc
    _ ≤ ∑ _p ∈ I, 2 := Finset.sum_le_sum fun p hp =>
      seed_successor_two_part (a := a) (inside p (mem_filter.mp hp).1).1 (mem_filter.mp hp).2 _
    _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 (Finset.card_le_card sub)
  have low (p : ℕ) (hp : p ∈ J) : p.Prime ∧ p ≤ L*(a+1) := by
    obtain ⟨m,notSeed⟩ := mem_filter.mp hp
    exact ⟨(inside p m).1, ((mem_filter.mp m).2).resolve_left notSeed⟩
  have shifted : (∑ p ∈ J, w p) ≤ ∑ p ∈ J, (p+1).factorization 2 := by
    apply Finset.sum_le_sum
    intro p hp
    have data := inside p (mem_filter.mp hp).1
    simpa only [w, add_comm 1] using
      (shifted_weight_le (e := n.factorization p) (data.1.odd_of_ne_two data.2))
  have left := (Nat.mul_le_mul_left (2*k) seed).trans (seedBound a)
  have right := (Nat.mul_le_mul_left (2*k) shifted).trans (smallBound a J low)
  have split : (∑ p ∈ I, w p) + (∑ p ∈ J, w p) = ∑ p ∈ T, w p :=
    Finset.sum_filter_add_sum_filter_not T _ w
  change k*(∑ p ∈ T, w p) ≤ _
  rw [← split, Nat.mul_add]
  rw [Nat.mul_assoc] at left right
  omega

/-- For any prescribed fraction `d/(d+1)` and scale `L`, all sufficiently
large binary exponents obtain that fraction from prime bases above `L*(a+1)`
which do not divide `2^a+1`. -/
theorem large_outside_concentration (L d : ℕ) : ∃ A : ℕ, ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    let a := padicValNat 2 n
    let F := (n.primeFactors.erase 2).filter fun p => ¬p ∣ 2^a+1 ∧ L*(a+1) < p
    A ≤ a → d*(a+1) ≤ (d+1)*(∑ p ∈ F, (1+p^n.factorization p).factorization 2) := by
  obtain ⟨C, small⟩ := discarded_weight L (2*(d+1))
  refine ⟨C, ?_⟩
  intro n hn ha a F big
  let P := n.primeFactors.erase 2
  let w := fun p : ℕ => (1+p^n.factorization p).factorization 2
  let T := P.filter fun p => p ∣ 2^a+1 ∨ p ≤ L*(a+1)
  have split : (∑ p ∈ T, w p) + (∑ p ∈ F, w p) = a+1 := by
    have h := Finset.sum_filter_add_sum_filter_not P (fun p => p ∣ 2^a+1 ∨ p ≤ L*(a+1)) w
    simpa only [not_or, Nat.not_le, T, F, P, w] using h.trans (total_weight hn ha)
  have bound : 2*((d+1)*(∑ p ∈ T, w p)) ≤ a+1+C := by
    simpa only [← Nat.mul_assoc] using small n
  have product := congrArg ((d+1)*·) split
  rw [Nat.mul_add] at product
  change d*(a+1) ≤ (d+1)*(∑ p ∈ F, w p)
  nlinarith only [product, bound, big]

/-- The *squarefree product* of large outside primes, even counting each
repeated prime only once, satisfies `s^k ≤ C*R^(k+1)`. Only the Mersenne
primes can have a dyadic successor part exceeding their base. -/
theorem large_outside_radical (L k : ℕ) : ∃ C : ℕ, ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    let a := padicValNat 2 n
    let F := (n.primeFactors.erase 2).filter fun p => ¬p ∣ 2^a+1 ∧ L*(a+1) < p
    (2^a+1)^k ≤ C*(∏ p ∈ F, p)^(k+1) := by
  obtain ⟨C, small⟩ := discarded_weight L (k+1)
  refine ⟨2^C*2^(k+1), ?_⟩
  intro n hn ha a F
  let P := n.primeFactors.erase 2
  let T := P.filter fun p => p ∣ 2^a+1 ∨ p ≤ L*(a+1)
  let w := fun p : ℕ => (1+p^n.factorization p).factorization 2
  let R := ∏ p ∈ F, p
  have split : (∑ p ∈ T, w p)+(∑ p ∈ F, w p)=a+1 := by
    have h := Finset.sum_filter_add_sum_filter_not P (fun p => p ∣ 2^a+1 ∨ p ≤ L*(a+1)) w
    simpa only [not_or, Nat.not_le, T, F, P, w] using h.trans (total_weight hn ha)
  have bound : (k+1)*(∑ p ∈ T, w p) ≤ a+1+C := small n
  have scaled := congrArg ((k+1)*·) split
  rw [Nat.mul_add, Nat.add_mul k 1 (a+1), one_mul] at scaled
  have exponents : k*(a+1) ≤ C+(k+1)*(∑ p ∈ F, w p) := by omega
  have base (p : ℕ) (hp : p ∈ F) : p ∈ n.primeFactors ∧ p ≠ 2 := by
    obtain ⟨h, _⟩ := mem_filter.mp hp
    exact ⟨(mem_erase.mp h).2, (mem_erase.mp h).1⟩
  have pointwise (p : ℕ) (hp : p ∈ F) : 2^w p ≤ p+1 := by
    have pr := Nat.prime_of_mem_primeFactors (base p hp).1
    have wle : w p ≤ (p+1).factorization 2 := by
      simpa only [w,Nat.add_comm 1] using
        (shifted_weight_le (e := n.factorization p) (pr.odd_of_ne_two (base p hp).2))
    exact (Nat.pow_le_pow_right Nat.zero_lt_two wle).trans (Nat.ordProj_le 2 (by omega))
  let M := F.filter (fun p => p < 2^w p)
  let Z := F.filter (fun p => ¬p < 2^w p)
  let β := fun p : ℕ => ((p : ℚ)+1)/p
  have prime (p : ℕ) (hp : p ∈ M) := Nat.prime_of_mem_primeFactors (base p (mem_filter.mp hp).1).1
  have shape (p : ℕ) (hp : p ∈ M) : p+1 = 2^w p :=
    le_antisymm (mem_filter.mp hp).2 (pointwise p (mem_filter.mp hp).1)
  have weight (p : ℕ) (hm : p ∈ M) : 0 < β p ∧ β p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
    have pos : (1 : ℚ) < p := by exact_mod_cast (prime p hm).one_lt
    refine ⟨by dsimp [β]; positivity, ?_⟩
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have tail := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.mersenne_bound β M prime
    (fun p hp => ⟨w p, shape p hp⟩) weight (by norm_num [β])
  have two : (∏ p ∈ M, β p) ≤ (2 : ℚ) := tail.trans (by norm_num [β])
  have nonzero : (0 : ℚ) < ∏ p ∈ M, (p : ℚ) := Finset.prod_pos
    fun p hp => by exact_mod_cast (prime p hp).pos
  simp only [β, Finset.prod_div_distrib] at two
  have natM : (∏ p ∈ M, (p+1)) ≤ 2*∏ p ∈ M, p := by
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    exact (div_le_iff₀ nonzero).mp two
  have mBound : (∏ p ∈ M, 2^w p) ≤ 2*∏ p ∈ M, p := by
    rwa [Finset.prod_congr rfl (fun p hp => (shape p hp).symm)]
  have zBound : (∏ p ∈ Z, 2^w p) ≤ ∏ p ∈ Z, p := Finset.prod_le_prod'
    fun p hp => Nat.le_of_not_gt (mem_filter.mp hp).2
  have splitProd (f : ℕ → ℕ) : (∏ p ∈ M, f p)*(∏ p ∈ Z, f p) = ∏ p ∈ F, f p :=
    Finset.prod_filter_mul_prod_filter_not F _ f
  have radical : 2^(∑ p ∈ F, w p) ≤ 2*R := by
    have val := Nat.mul_le_mul mBound zBound
    rw [splitProd, Nat.mul_assoc, splitProd] at val
    simpa only [Finset.prod_pow_eq_pow_sum] using val
  have sBound : 2^a+1 ≤ 2^(a+1) := by
    rw [pow_succ]
    have := Nat.one_le_pow a 2 (by decide)
    omega
  calc
    _ ≤ (2^(a+1))^k := Nat.pow_le_pow_left sBound _
    _ = 2^(k*(a+1)) := by rw [← pow_mul, Nat.mul_comm k]
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two exponents
    _ = 2^C*(2^(∑ p ∈ F, w p))^(k+1) := by rw [pow_add, ← pow_mul, Nat.mul_comm (k+1)]
    _ ≤ 2^C*(2*R)^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left radical _)
    _ = _ := by rw [mul_pow, Nat.mul_assoc]

private theorem add_two_gaps {a u x y k l C B E : ℕ}
    (partition : u+x+y=a+1) (small : 2*(2*k+1)*(2*l+1)*u ≤ a+1+C)
    (first : (2*k+1)*x ≤ k*(a+1)+B) (second : (2*l+1)*y ≤ l*(a+1)+E) :
    a ≤ C+2*(2*l+1)*B+2*(2*k+1)*E := by
  have hx := Nat.mul_le_mul_left (2*(2*l+1)) first
  have hy := Nat.mul_le_mul_left (2*(2*k+1)) second
  have eq := congrArg (fun t => 2*(2*k+1)*(2*l+1)*t) partition
  nlinarith only [hx, hy, eq, small, Nat.zero_le (k*a), Nat.zero_le (l*a), Nat.zero_le k, Nat.zero_le l]

/-- Two sets of large outside primes cannot both stay a fixed distance below
half of the budget along an unbounded sequence. Each set may use its own
cutoff, deficit and additive constant. -/
theorem exponent_bound_of_two_tails (L₁ L₂ k l B E : ℕ) : ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    let a := padicValNat 2 n
    let F := fun L : ℕ => (n.primeFactors.erase 2).filter fun p => ¬p ∣ 2^a+1 ∧ L*(a+1) < p
    let w := fun p : ℕ => (1+p^n.factorization p).factorization 2
    (2*k+1)*(∑ p ∈ (F L₁).filter (fun p => p ∉ S), w p) ≤ k*(a+1)+B →
    (2*l+1)*(∑ p ∈ (F L₂).filter (fun p => p ∈ S), w p) ≤ l*(a+1)+E → a ≤ A := by
  classical
  let L := max L₁ L₂
  obtain ⟨C, small⟩ := discarded_weight L (2*(2*k+1)*(2*l+1))
  refine ⟨C+2*(2*l+1)*B+2*(2*k+1)*E, ?_⟩
  intro n S hn ha a F w h₁ h₂
  let P := n.primeFactors.erase 2
  let T := P.filter fun p => p ∣ 2^a+1 ∨ p ≤ L*(a+1)
  have mono {K : ℕ} (le : K ≤ L) : F L ⊆ F K := by
    intro p hp
    obtain ⟨base, outside, large⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨base, outside, (Nat.mul_le_mul_right (a+1) le).trans_lt large⟩
  have compare (K : ℕ) (le : K ≤ L) (Q : ℕ → Prop) [DecidablePred Q] :
      (∑ p ∈ (F L).filter Q, w p) ≤ ∑ p ∈ (F K).filter Q, w p :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset_filter Q (mono le))
  have split : (∑ p ∈ T, w p)+(∑ p ∈ F L, w p)=a+1 := by
    have h := Finset.sum_filter_add_sum_filter_not P (fun p => p ∣ 2^a+1 ∨ p ≤ L*(a+1)) w
    simpa only [not_or, Nat.not_le, T, F, P, w] using h.trans (total_weight hn ha)
  have parts := Finset.sum_filter_add_sum_filter_not (F L) (fun p => p ∉ S) w
  simp only [not_not] at parts
  exact add_two_gaps (by rw [Nat.add_assoc, parts, split]) (small n)
    ((Nat.mul_le_mul_left _ (compare L₁ (le_max_left ..) (fun p => p ∉ S))).trans h₁)
    ((Nat.mul_le_mul_left _ (compare L₂ (le_max_right ..) (fun p => p ∈ S))).trans h₂)

private theorem bounded_odd_part (A : ℕ) : ∃ M : ℕ, ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → padicValNat 2 n ≤ A → n/2^padicValNat 2 n ≤ M := by
  have finite := (Set.finite_Iic (A+2)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨M, bound⟩ := finite.bddAbove
  refine ⟨M, fun {n} hn ha => (Nat.div_le_self ..).trans (bound ?_)⟩
  exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr
    ((OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn).trans (Nat.add_le_add_right ha 2))) ⟨hn,rfl⟩

/-- The simple primes above a linear cutoff and outside the binary component
supply less than half the two-adic budget, with a uniform margin and additive error. -/
def H1 : Prop := ∃ L k B : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
  let a := padicValNat 2 n
  let F := (n.primeFactors.erase 2).filter fun p => ¬p ∣ 2^a+1 ∧ L*(a+1) < p
  Erdos1052.IsUnitaryPerfect n → a < n/2^a → ¬ Squarefree (n/2^a) →
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
  ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
    ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097) →
  0 < a → 2^a+1 ∣ n/2^a →
  (2*k+1)*(∑ p ∈ F.filter (fun p => p ∉ S), (p+1).factorization 2) ≤ k*(a+1)+B

/-- The repeated primes satisfy their own strict half-budget estimate.
Only their actual successor valuations enter. -/
def H2 : Prop := ∃ L k B : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
  let a := padicValNat 2 n
  let F := (n.primeFactors.erase 2).filter fun p => ¬p ∣ 2^a+1 ∧ L*(a+1) < p
  Erdos1052.IsUnitaryPerfect n → a < n/2^a → ¬ Squarefree (n/2^a) →
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
  ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
    ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097) →
  0 < a → 2^a+1 ∣ n/2^a →
  (2*k+1)*(∑ p ∈ F.filter (fun p => p ∈ S), (1+p^n.factorization p).factorization 2) ≤ k*(a+1)+B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1.H2 := by
  rintro ⟨L₁,k,B,h₁⟩ ⟨L₂,l,E,h₂⟩
  obtain ⟨A, cap⟩ := exponent_bound_of_two_tails L₁ L₂ k l B E
  obtain ⟨M, bound⟩ := bounded_odd_part A
  refine ⟨M, ?_⟩
  intro n hn less nonsq S kernel bad ha seed
  apply bound hn
  apply cap n S hn ha _ (h₂ n S hn less nonsq kernel bad ha seed)
  apply le_trans _ (h₁ n S hn less nonsq kernel bad ha seed)
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro p hp
  have base := (mem_filter.mp (mem_filter.mp hp).1).1
  have prime := Nat.prime_of_mem_primeFactors (mem_erase.mp base).2
  simpa only [Nat.add_comm 1] using (shifted_weight_le (e := n.factorization p)
    (prime.odd_of_ne_two (mem_erase.mp base).1))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R1
