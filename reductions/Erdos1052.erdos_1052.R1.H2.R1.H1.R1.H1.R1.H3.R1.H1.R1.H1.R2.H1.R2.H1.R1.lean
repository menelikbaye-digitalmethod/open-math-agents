import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2
import Mathlib

/-!
# Sparse binary budget for the largest binary-seed prime

Credit: @Acelogic.

For simple primes q at most P, the binary valuations of q+1 sum to at most
h·π(P) + floor((P+1)/2^h). Above height h, the divided successors are distinct
positive integers whose product divides the factorial of that floor. Chebyshev's
prime-counting estimate then makes the shift budget sublinear in P.

In the single-repeated-prime branch, this proves the assigned first-occurrence
bound whenever the index of 2 modulo P is bounded in advance. For the remaining
high-index primes, the two hypotheses control the binary height of the order
and, at bounded height, its odd part. All residue exclusions of the parent are retained.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2_H1_R1


open Finset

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

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2
  (binary_budget factor_three_seed)

/-- Extract the simple shifts from the unitary-divisor balance. -/
theorem ordinary_balance {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (big : ∀ q ∈ n.primeFactors, q ≤ P) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≤ P) ∧
      (2^(padicValNat 2 n)+1)*(1+3^(n.factorization 3))*(∏ q ∈ S, (q+1)) =
        2^(padicValNat 2 n+1)*3^(n.factorization 3)*(∏ q ∈ S,q) := by
  have n0 := hn.2.ne'
  have sq := ((rep 3).mpr rfl).2.2
  have mem3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : (2 : ℕ) ≠ 0)).trans sq,n0⟩
  have simple : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → n.factorization q = 1 := by
    intro q hq h2 h3
    have pr := Nat.prime_of_mem_primeFactors hq
    have pos := pr.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hq)
    by_contra! h
    exact h3 ((rep q).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization n0).mpr (by omega)⟩)
  let S := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  obtain ⟨primes,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
    hn mem3 (by decide) simple
  refine ⟨S,fun q hq => ⟨(primes q hq).1,big q (mem_of_mem_erase (mem_filter.mp hq).1)⟩,?_⟩
  simpa only [Nat.factorization_def n Nat.prime_two] using bal

theorem shifted_cost {a e : ℕ} {S : Finset ℕ}
    (bal : (2^a+1)*(1+3^e)*(∏ q ∈ S, (q+1)) = 2^(a+1)*3^e*(∏ q ∈ S,q)) :
    a+1 ≤ 3 + ∑ q ∈ S, (q+1).factorization 2 := by
  by_cases ha : a = 0
  · omega
  have zero : (2^a+1).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have := dvd_pow_self 2 ha
    omega
  have rhs : 2^(a+1) ∣ (2^a+1)*(1+3^e)*(∏ q ∈ S,(q+1)) := by
    rw [bal]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have nz : (∏ q ∈ S, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intros; omega)
  have vc := (Nat.prime_two.pow_dvd_iff_le_factorization
    (show (2^a+1)*(1+3^e)*(∏ q ∈ S,(q+1)) ≠ 0 by positivity)).mp rhs
  rw [Nat.factorization_mul (by positivity) nz,Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply,Finsupp.add_apply,zero,Nat.factorization_prod_apply (by intros; omega)] at vc
  have vt := factor_three_seed e
  omega

theorem first_order_bound {P a : ℕ} (hp : 5 ≤ P) (hd : P ∣ 2^a+1) :
    orderOf (2 : ZMod P) ≤ 2*a := by
  have ha : a ≠ 0 := by
    rintro rfl
    norm_num at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod P)^a = -1 := by linear_combination hz
  have hpow : (2 : ZMod P)^(2*a) = 1 := by rw [Nat.mul_comm,pow_mul,hneg]; ring
  exact Nat.le_of_dvd (by positivity) (orderOf_dvd_of_pow_eq_one hpow)

/-- Any fixed upper bound on the multiplicative index makes the first-occurrence
conclusion of the assigned step unconditional. -/
theorem bounded_index_first (D : ℕ) : ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) → 5 ∣ n →
    ∀ P ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ P) →
    P ∣ 2^(padicValNat 2 n)+1 → P-1 ≤ D*orderOf (2 : ZMod P) →
    ∃ j ≤ K, P ∣ 2^j+1 := by
  obtain ⟨N,upper⟩ := sparse_binary_cost (2*D)
  refine ⟨N+2,?_⟩
  intro n hn rep five P _ big seed index
  have large := big 5 (Nat.mem_primeFactors.mpr ⟨by decide,five,hn.2.ne'⟩)
  obtain ⟨S,primes,bal⟩ := ordinary_balance hn rep big
  have budget := binary_budget S (fun q hq => (primes q hq).2) bal
  refine ⟨padicValNat 2 n,?_,seed⟩
  by_cases h : N ≤ P
  · have limit := upper P h S primes
    have vc := Nat.mul_le_mul_left (2*D) (shifted_cost bal)
    have od := Nat.mul_le_mul_left D (first_order_bound large seed)
    have small := vc.trans_lt limit
    nlinarith only [index,od,small]
  · omega

/-- At sufficiently high multiplicative index, bound the power of two in the order. -/
def H1 : Prop := ∃ D T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ p ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ p) →
    p ∣ 2^(padicValNat 2 n)+1 → ¬ p ∣ 3^(n.factorization 3)+1 →
    D * orderOf (2 : ZMod p) < p-1 → (orderOf (2 : ZMod p)).factorization 2 ≤ T

/-- At bounded binary height, control the odd part of the order on the high-index branch. -/
def H2 : Prop := ∀ T : ℕ, ∃ D B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ p ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ p) →
    p ∣ 2^(padicValNat 2 n)+1 → ¬ p ∣ 3^(n.factorization 3)+1 →
    D * orderOf (2 : ZMod p) < p-1 → (orderOf (2 : ZMod p)).factorization 2 ≤ T →
    ordCompl[2] (orderOf (2 : ZMod p)) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2.H1 := by
  rintro ⟨D,T,height⟩ odds
  obtain ⟨C,B,hodd⟩ := odds T
  obtain ⟨K,low⟩ := bounded_index_first (max D C)
  refine ⟨max K (2^T * B),?_⟩
  intro n hn rep five e r3 r2 p hp hmax seed other
  by_cases small : p-1 ≤ max D C * orderOf (2 : ZMod p)
  · obtain ⟨j,hj,hd⟩ := low n hn rep five p hp hmax seed small
    exact ⟨j,hj.trans (le_max_left ..),hd⟩
  let o := orderOf (2 : ZMod p)
  have high : max D C * o < p-1 := lt_of_not_ge small
  have aboveD : D*o < p-1 := (Nat.mul_le_mul_right o (le_max_left ..)).trans_lt high
  have aboveC : C*o < p-1 := (Nat.mul_le_mul_right o (le_max_right ..)).trans_lt high
  have binary := height n hn rep five e r3 r2 p hp hmax seed other aboveD
  have odd := hodd n hn rep five e r3 r2 p hp hmax seed other aboveC binary
  have ho : o ≤ 2^T * B := by
    calc o = 2^(o.factorization 2)*ordCompl[2] o := (Nat.ordProj_mul_ordCompl_eq_self o 2).symm
         _ ≤ 2^T * B := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) binary) odd
  have o0 : o ≠ 0 := by
    have size := hmax 5 (Nat.mem_primeFactors.mpr ⟨by decide,five,hn.2.ne'⟩)
    have ha : padicValNat 2 n ≠ 0 := by
      intro h
      rw [h,pow_zero] at seed
      have := Nat.le_of_dvd (by decide : 0 < 1+1) seed
      omega
    have hz := (ZMod.natCast_eq_zero_iff ..).mpr seed
    push_cast at hz
    have neg : (2 : ZMod p)^padicValNat 2 n = -1 := by linear_combination hz
    have pp : (2 : ZMod p)^(padicValNat 2 n * 2) = 1 := by rw [pow_mul,neg]; ring
    exact (Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one pp) (by positivity)).ne'
  refine ⟨padicValNat 2 n % o, (Nat.mod_lt _ (Nat.pos_of_ne_zero o0)).le.trans (ho.trans (le_max_right ..)),?_⟩
  apply (ZMod.natCast_eq_zero_iff ..).mp
  have zero := (ZMod.natCast_eq_zero_iff ..).mpr seed
  push_cast at zero ⊢
  simpa only [o,pow_mod_orderOf] using zero

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2_H1_R1
