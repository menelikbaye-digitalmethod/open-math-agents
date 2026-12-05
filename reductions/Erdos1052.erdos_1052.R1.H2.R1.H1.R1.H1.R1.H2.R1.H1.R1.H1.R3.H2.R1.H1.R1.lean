import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R1
import Mathlib

/-!
The balance forces 5 even when 11 is available. Compare the maximal charged-leaf
product with the exact balance, using the Graham path weights and the ternary
budget. In the prime-exponent case the root spacing also forces a lower bound
on the product over nonroots. The three remaining cases distinguish 11 as a
root, a shared supplier of 5 and 11, and separate suppliers.
-/

-- Credit: @Qwer2077

namespace OMA.EightBalanceFive

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen one_add_le_B mersenne_bound two_pow_of_no_odd_prime prime_dvd_prime_pow)

private theorem ternary_budget {a : ℕ} {Q : Finset ℕ}
    (primes : ∀ q ∈ Q, q.Prime ∧ 3 < q)
    (E : (2^a+1)*8192*(∏ p ∈ Q,(p+1)) = 2^(a+1)*6561*(∏ p ∈ Q,p)) :
    ∑ q ∈ Q,(q+1).factorization 3 ≤ 8 := by
  have nz : ∀ p ∈ Q,p≠0 := fun p hp => (primes p hp).1.ne_zero
  have shifts : ∀ p ∈ Q,p+1≠0 := by simp
  have div : (∏ p ∈ Q,(p+1)) ∣ 2^(a+1)*6561*(∏ p ∈ Q,p) := E ▸ dvd_mul_left _ _
  have rhs_pos : 2^(a+1)*6561*(∏ p ∈ Q,p) ≠ 0 :=
    mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr nz)
  have bound := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr shifts) rhs_pos).mpr div 3
  have n3 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (primes q hq).1).mp d
      have := (primes q hq).2
      omega)
  have ntwo : (2^(a+1)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => by
      exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow d))
  have n6561 : (6561 : ℕ).factorization 3 = 8 := by decide +kernel
  rw [Nat.factorization_prod_apply shifts, Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz),
    Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply nz, ntwo, n6561, sum_eq_zero n3] at bound
  simpa using bound

set_option maxRecDepth 8192 in
private theorem small_charged {q : ℕ} (bound : q ≤ 214) (hp : q.Prime) (large : 3 < q)
    (h5 : q ≠ 5) (h17 : q ≠ 17) (charged : 3 ∣ q+1)
    (smooth : ∀ p ∈ (q+1).primeFactors,p=2 ∨ p=3) :
    q ∈ ({11,23,47,53,71,107,191} : Finset ℕ) := by
  have check : ∀ t : Fin 215, t.val.Prime → 3 < t.val → t.val ≠ 5 → t.val ≠ 17 →
      3 ∣ t.val+1 → (∀ p ∈ (t.val+1).primeFactors,p=2 ∨ p=3) →
      t.val ∈ ({11,23,47,53,71,107,191} : Finset ℕ) := by decide +kernel
  exact check ⟨q,by omega⟩ hp large h5 h17 charged smooth

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem finite_cap :
    let candidates : Finset ℕ := {11,23,47,53,71,107,191}
    let cost : ℕ → ℕ := fun q => (q+1).factorization 3
    ∀ S ⊆ candidates, (∑ q ∈ S,cost q) ≤ 8 →
      (∏ q ∈ S, (((q:ℚ)+1)/(q-1))) * (5047/5000 : ℚ)^(8-∑ q ∈ S,cost q) ≤
        839808/575575 := by
  intro candidates cost S sub cost_bound
  have check : ∀ U ∈ candidates.powerset, (∑ q ∈ U,cost q) ≤ 8 →
      (∏ q ∈ U, (((q:ℚ)+1)/(q-1))) * (5047/5000 : ℚ)^(8-∑ q ∈ U,cost q) ≤
        839808/575575 := by decide +kernel
  exact check S (mem_powerset.mpr sub) cost_bound

/-- The six-prime exclusion forces 5 as well as the previously found 11. -/
theorem force_five {a : ℕ} {Q : Finset ℕ} (ha : 10 ≤ a)
    (primes : ∀ q ∈ Q, q.Prime ∧ 3 < q)
    (no_seven : 7 ∉ Q) (no_seventeen : 17 ∉ Q)
    (E : (2^a+1)*8192*(∏ p ∈ Q,(p+1)) = 2^(a+1)*6561*(∏ p ∈ Q,p)) :
    5 ∈ Q := by
  classical
  by_contra no_five
  let w : ℕ → ℚ := fun q => if q = 3 ∨ q = 7 then 1 else ((q:ℚ)+1)/(q-1)
  have wQ (q : ℕ) (hq : q ∈ Q) : w q = ((q:ℚ)+1)/(q-1) := by
    have h3 := (primes q hq).2
    have h7 : q ≠ 7 := fun he => no_seven (he ▸ hq)
    simp [w, show q ≠ 3 by omega, h7]
  have wpos (q : ℕ) (hq : q ∈ Q) : 0 < w q := by
    have h3 : (3:ℚ) < q := by exact_mod_cast (primes q hq).2
    rw [wQ q hq]
    exact div_pos (by linarith) (by linarith)
  have hP : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(primes p hp).1, by have := (primes p hp).2; omega⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (e := 8) Nat.prime_three
  obtain ⟨L,hL,leaves,lower⟩ := master_gen hP hK (by decide) E w
    (fun q hq => by
      rw [wQ q hq]
      exact ⟨one_add_le_B (primes q hq).1.two_le, le_rfl⟩)
    (fun _ _ c hc _ _ impossible => (impossible (wQ c hc)).elim)
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have tsub : T ⊆ Q := (filter_subset _ _).trans hL
  have budget : ∑ q ∈ T,(q+1).factorization 3 ≤ 8 :=
    (sum_le_sum_of_subset_of_nonneg tsub (fun _ _ _ => Nat.zero_le _)).trans (ternary_budget primes E)
  have smooth (q : ℕ) (hq : q ∈ L) : ∀ p ∈ (q+1).primeFactors, p=2 ∨ p=3 := by
    intro p hp
    by_cases h2 : p=2
    · exact Or.inl h2
    · exact Or.inr (mem_singleton.mp (leaves q hq p (Nat.prime_of_mem_primeFactors hp)
        h2 (Nat.dvd_of_mem_primeFactors hp)))
  have mer (q : ℕ) (hq : q ∈ M) : ∃ k,q+1=2^k := by
    obtain ⟨hl,without⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c cp c2 dc
    exact without ((mem_singleton.mp (leaves q hl c cp c2 dc)) ▸ dc)
  have mer_bound : (∏ q ∈ M,w q) ≤ (32/30 : ℚ)*(128/126)*(2048/2047) := by
    have hq (q : ℕ) (hq : q ∈ M) : q ∈ Q := hL (mem_filter.mp hq).1
    have := mersenne_bound w M (fun q h => (primes q (hq q h)).1) mer
      (fun q h => ⟨wpos q (hq q h), (wQ q (hq q h)).le⟩) (by norm_num [w])
    norm_num [w] at this ⊢
    exact this
  let S := T.filter (· ≤ 214)
  let V := T \ S
  let cost : ℕ → ℕ := fun q => (q+1).factorization 3
  have sub : S ⊆ T := filter_subset _ _
  have vf (q : ℕ) (hq : q ∈ V) : q ∈ T ∧ 214 < q := by
    obtain ⟨ht,nh⟩ := mem_sdiff.mp hq
    exact ⟨ht, lt_of_not_ge (fun h => nh (mem_filter.mpr ⟨ht,h⟩))⟩
  have small : S ⊆ ({11,23,47,53,71,107,191} : Finset ℕ) := by
    intro q hq
    obtain ⟨ht,limit⟩ := mem_filter.mp hq
    have hqQ := tsub ht
    obtain ⟨hp,large⟩ := primes q hqQ
    exact small_charged limit hp large (fun e => no_five (e ▸ hqQ)) (fun e => no_seventeen (e ▸ hqQ))
      (mem_filter.mp ht).2 (smooth q (mem_filter.mp ht).1)
  have cards : V.card ≤ ∑ q ∈ V,cost q := by
    have h := sum_le_sum (s := V) (f := fun _ => 1) (g := cost) (fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp (vf q hq).1).2)
    simpa using h
  have total := sum_sdiff (f := cost) sub
  change (∑ q ∈ V,cost q) + (∑ q ∈ S,cost q) = ∑ q ∈ T,cost q at total
  change ∑ q ∈ T,cost q ≤ 8 at budget
  have small_budget : (∑ q ∈ S,cost q) ≤ 8 := by omega
  have tail_budget : V.card ≤ 8 - ∑ q ∈ S,cost q := by omega
  have vcap : (∏ q ∈ V,w q) ≤ (5047/5000 : ℚ)^V.card := by
    rw [← prod_const (s := V)]
    apply prod_le_prod
    · exact fun q hq => (wpos q (tsub (vf q hq).1)).le
    · intro q hq
      rw [wQ q (tsub (vf q hq).1)]
      have h : (215:ℚ) ≤ q := by exact_mod_cast (Nat.succ_le_of_lt (vf q hq).2)
      rw [div_le_iff₀ (by linarith)]
      linarith
  have tbound : (∏ q ∈ T,w q) ≤ (839808/575575 : ℚ) := by
    have split := prod_sdiff (f := w) sub
    have weq : (∏ q ∈ S,w q) = ∏ q ∈ S,(((q:ℚ)+1)/(q-1)) :=
      prod_congr rfl (fun q hq => wQ q (tsub (sub hq)))
    have snonneg : 0 ≤ ∏ q ∈ S,w q :=
      prod_nonneg fun q hq => (wpos q (tsub (sub hq))).le
    rw [← split, mul_comm]
    calc
      _ ≤ (∏ q ∈ S,w q)*(5047/5000 : ℚ)^(8-∑ q ∈ S,cost q) :=
        mul_le_mul_of_nonneg_left (vcap.trans (pow_le_pow_right₀ (by norm_num) tail_budget)) snonneg
      _ ≤ _ := by rw [weq]; exact finite_cap S small small_budget
  have eq : (∏ q ∈ T,w q)*(∏ q ∈ M,w q) = ∏ q ∈ L,w q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at lower
  have powlb : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)] at *
    field_simp
    linarith
  have mnonneg : 0 ≤ ∏ q ∈ M,w q :=
    prod_nonneg fun q hq => (wpos q (hL (mem_filter.mp hq).1)).le
  have tnonneg : 0 ≤ ∏ q ∈ T,w q :=
    prod_nonneg fun q hq => (wpos q (tsub hq)).le
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*((∏ q ∈ T,w q)*(∏ q ∈ M,w q)) ≤
        (1025/1024)*(8192/6561)*((839808/575575)*((32/30)*(128/126)*(2048/2047))) := by gcongr
    _ < 2 := by norm_num
  exact (not_lt_of_ge lower) upper


theorem five_not_in_seed {a : ℕ} (odd : Odd a) : ¬ 5 ∣ 2^a+1 := by
  intro dvd
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at z
  have period : (2 : ZMod 5)^a = (2 : ZMod 5)^(a%4) := by
    conv_lhs => rw [← Nat.mod_add_div a 4]
    rw [pow_add, pow_mul, show (2:ZMod 5)^4 = 1 by decide, one_pow, mul_one]
  have modcases : a%4=1 ∨ a%4=3 := by
    obtain ⟨k,hk⟩ := odd
    omega
  rw [period] at z
  rcases modcases with h | h
  · rw [h] at z
    exact (by decide : (2 : ZMod 5)^1+1 ≠ 0) z
  · rw [h] at z
    exact (by decide : (2 : ZMod 5)^3+1 ≠ 0) z

theorem supplier {a r : ℕ} {Q : Finset ℕ} (pr : r.Prime) (hr : r ∈ Q)
    (outside : ¬ r ∣ 2^a+1) (kernel : ¬ r ∣ 8192)
    (E : (2^a+1)*8192*(∏ p ∈ Q,(p+1)) = 2^(a+1)*6561*(∏ p ∈ Q,p)) :
    ∃ p ∈ Q, r ∣ p+1 := by
  have d : r ∣ 2^(a+1)*6561*(∏ p ∈ Q,p) :=
    (dvd_prod_of_mem id hr).trans (dvd_mul_left _ _)
  rw [← E] at d
  have first : ¬ r ∣ (2^a+1)*8192 := fun h =>
    (pr.dvd_mul.mp h).elim outside kernel
  have shift := (pr.dvd_mul.mp d).resolve_left first
  exact (pr.prime.dvd_finsetProd_iff (fun p => p+1)).mp shift

end OMA.EightBalanceFive

namespace OMA.PrimeIndexRoots

open Finset

theorem order_and_stride {a q : ℕ} (ha : a.Prime) (hq : q.Prime) (large : 3 < q)
    (divides : q ∣ 2^a+1) : orderOf (2 : ZMod q) = 2*a ∧ 2*a ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (2 < q) := ⟨by omega⟩
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr divides
  push_cast at z
  have neg : (2 : ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left z
  have twice : (2 : ZMod q)^(2*a) = 1 := by
    rw [Nat.mul_comm, pow_mul, neg]
    norm_num
  have ord_dvd := orderOf_dvd_of_pow_eq_one twice
  have not_a : ¬ orderOf (2 : ZMod q) ∣ a := fun d =>
    ZMod.neg_one_ne_one (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp d))
  have not_two : ¬ orderOf (2 : ZMod q) ∣ 2 := by
    intro d
    have h : (2 : ZMod q)^2 = 1 := orderOf_dvd_iff_pow_eq_one.mp d
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination h
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) large)
      ((ZMod.natCast_eq_zero_iff 3 q).mp h3)
  have ord : orderOf (2 : ZMod q) = 2*a := by
    obtain ⟨x,y,dx,dy,eq⟩ := Nat.dvd_mul.mp ord_dvd
    rcases (Nat.dvd_prime Nat.prime_two).mp dx with rfl | rfl
    · exact (not_a (by rw [← eq, one_mul]; exact dy)).elim
    rcases (Nat.dvd_prime ha).mp dy with rfl | rfl
    · exact (not_two (by rw [← eq, mul_one])).elim
    · exact eq.symm
  have two_ne : (2 : ZMod q) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < q)
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h))
  exact ⟨ord, ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one two_ne)⟩

private theorem root_stride {a q : ℕ} (ha : a.Prime)
    (hq : q ∈ (2^a+1).primeFactors.filter (3 < ·)) :
    ∃ t : ℕ, 0 < t ∧ q = 2*a*t+1 := by
  obtain ⟨mem,large⟩ := mem_filter.mp hq
  obtain ⟨t,e⟩ := (order_and_stride ha (Nat.prime_of_mem_primeFactors mem) large
    (Nat.dvd_of_mem_primeFactors mem)).2
  have positive : 0 < t := by
    by_contra! ht
    have : t = 0 := by omega
    rw [this,mul_zero] at e
    omega
  exact ⟨t,positive, by omega⟩

theorem root_count {a k : ℕ} (ha : a.Prime) (kpos : 0 < k) (hsize : 2^k ≤ 2*a+1) :
    ((2^a+1).primeFactors.filter (3 < ·)).card ≤ a/k := by
  let R := (2^a+1).primeFactors.filter (3 < ·)
  have prod_dvd : (∏ q ∈ R,q) ∣ 2^a+1 :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
  have small (q : ℕ) (hq : q ∈ R) : 2^k ≤ q := by
    obtain ⟨t,ht,eq⟩ := root_stride ha hq
    have hq' : 2*a ≤ 2*a*t := by simpa using Nat.mul_le_mul_left (2*a) (by omega : 1≤t)
    omega
  have pow_le : 2^(k*R.card) ≤ 2^a+1 := by
    calc
      _ = ∏ _q ∈ R, (2:ℕ)^k := by rw [prod_const, pow_mul]
      _ ≤ ∏ q ∈ R, q := prod_le_prod' small
      _ ≤ _ := Nat.le_of_dvd (by positivity) prod_dvd
  have top : (2:ℕ)^a+1 < 2^(a+1) := by
    have hpos : 1 < (2:ℕ)^a := one_lt_pow₀ (by decide) ha.ne_zero
    rw [pow_succ]
    omega
  have strict : k*R.card < a+1 :=
    (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).lt_iff_lt.mp (pow_le.trans_lt top)
  change R.card ≤ a/k
  exact (Nat.le_div_iff_mul_le kpos).mpr (by rw [Nat.mul_comm]; omega)

/-- The root sum is bounded by the harmonic sum at the available cardinality. -/
theorem root_reciprocals {a k : ℕ} (ha : a.Prime) (kpos : 0 < k) (hsize : 2^k ≤ 2*a+1) :
    (∑ q ∈ (2^a+1).primeFactors.filter (3 < ·), ((q : ℕ) : ℚ)⁻¹) ≤ harmonic (a/k)/(2*a) := by
  let R := (2^a+1).primeFactors.filter (3 < ·)
  let f := R.orderEmbOfFin rfl
  have fm (i : Fin R.card) : f i ∈ R := R.orderEmbOfFin_mem rfl i
  have rank (i : ℕ) (hi : i < R.card) : 2*a*(i+1)+1 ≤ f ⟨i,hi⟩ := by
    induction i with
    | zero =>
      obtain ⟨t,ht,eq⟩ := root_stride ha (fm ⟨0,hi⟩)
      have h := Nat.mul_le_mul_left (2*a) (by omega : 1≤t)
      simpa only [zero_add] using (show 2*a*1+1 ≤ f ⟨0,hi⟩ by omega)
    | succ i ih =>
      let j0 : Fin R.card := ⟨i,by omega⟩
      let j1 : Fin R.card := ⟨i+1,hi⟩
      have step : f j0 < f j1 := f.strictMono (by change i < i+1; omega)
      obtain ⟨u,_,eq0⟩ := root_stride ha (fm j0)
      obtain ⟨v,_,eq1⟩ := root_stride ha (fm j1)
      have huv : u < v := by
        by_contra! h
        have b := Nat.mul_le_mul_left (2*a) h
        omega
      have ih' : 2*a*(i+1)+1 ≤ f j0 := ih j0.isLt
      have cap : i+1 ≤ u := by
        by_contra! h
        have strict := Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos (by decide : 0 < 2) ha.pos)
        omega
      have enough := Nat.mul_le_mul_left (2*a) (by omega : i+1+1 ≤ v)
      change 2*a*(i+1+1)+1 ≤ f j1
      omega
  have ra : (0:ℚ) < a := by exact_mod_cast ha.pos
  have rsum : (∑ q ∈ R, (q:ℚ)⁻¹) = ∑ i : Fin R.card, ((f i : ℕ) : ℚ)⁻¹ := by
    calc
      _ = ∑ q ∈ univ.map f.toEmbedding, (q:ℚ)⁻¹ := by
        exact congrArg (fun s : Finset ℕ => ∑ q ∈ s, (q:ℚ)⁻¹)
          (show univ.map f.toEmbedding = R from map_orderEmbOfFin_univ _ _).symm
      _ = _ := sum_map _ _ _
  have pt (i : Fin R.card) : ((f i : ℕ) : ℚ)⁻¹ ≤ (2*(a:ℚ))⁻¹*((↑(i.val+1) : ℚ)⁻¹) := by
    have lo : 2*a*(i.val+1) ≤ f i := by
      have hf : 2*a*(i.val+1)+1 ≤ f i := rank i.val i.isLt
      exact (Nat.le_succ _).trans hf
    have entry : (2:ℚ)*a*(↑(i.val+1):ℚ) ≤ f i := by exact_mod_cast lo
    have h := inv_anti₀ (by positivity : (0:ℚ) < 2*a*(↑(i.val+1):ℚ)) entry
    simpa only [mul_inv] using h
  have hharm :
      (∑ i : Fin R.card, (2*(a:ℚ))⁻¹*((↑(i.val+1):ℚ)⁻¹)) = harmonic R.card/(2*a) := by
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => (↑(i+1):ℚ)⁻¹)]
    simp [harmonic, div_eq_mul_inv, mul_comm]
  have hR : R.card ≤ a/k := root_count ha kpos hsize
  have hm : harmonic R.card ≤ harmonic (a/k) := by
    unfold harmonic
    exact sum_le_sum_of_subset_of_nonneg (range_mono hR) (fun _ _ _ => by positivity)
  change (∑ q ∈ R, (q:ℚ)⁻¹) ≤ _
  rw [rsum]
  exact ((sum_le_sum fun i _ => pt i).trans_eq hharm).trans
    (div_le_div_of_nonneg_right hm (by positivity))


private theorem harmonic_tail {n : ℕ} (hn : 8 ≤ n) :
    harmonic n ≤ 761/280+((n:ℚ)-8)/9 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have step : (∑ j ∈ range m, (↑(8+j+1):ℚ)⁻¹) ≤ (m:ℚ)/9 := by
    calc
      _ ≤ ∑ _j ∈ range m, (9:ℚ)⁻¹ := by
        apply sum_le_sum
        intro j _
        apply inv_anti₀ (by norm_num : (0:ℚ) < 9)
        exact_mod_cast (show 9 ≤ 8+j+1 by omega)
      _ = _ := by simp [div_eq_mul_inv]
  unfold harmonic
  rw [sum_range_add]
  push_cast
  have first : (∑ i ∈ range 8, ((i:ℚ)+1)⁻¹) = 761/280 := by
    norm_num [sum_range_succ]
  rw [first]
  push_cast at step
  linarith

theorem root_mass_le_hundredth {a : ℕ} (ha : a.Prime) (h269 : 269 ≤ a) :
    (∑ q ∈ (2^a+1).primeFactors.filter (3 < ·), ((q:ℕ):ℚ)⁻¹) ≤ 1/100 := by
  have from_order := root_reciprocals (k := 9) ha (by decide) (by norm_num; omega)
  refine from_order.trans ?_
  have ht : 8 ≤ a/9 := (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr (by omega)
  have bound := harmonic_tail ht
  have alarge : (269:ℚ) ≤ a := by exact_mod_cast h269
  have count : (↑(a/9) : ℚ)*9 ≤ a := by exact_mod_cast Nat.div_mul_le_self a 9
  apply (div_le_iff₀ (by positivity : (0:ℚ) < 2*a)).mpr
  linarith

private theorem reciprocal_product (s : Finset ℕ) (x : ℕ → ℚ)
    (nn : ∀ i ∈ s, 0 ≤ x i) :
    (1 - ∑ i ∈ s,x i)*(∏ i ∈ s,(1+x i)) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s absent ih =>
    rw [sum_insert absent, prod_insert absent]
    have xa := nn a (mem_insert_self _ _)
    have rest := fun i h => nn i (mem_insert_of_mem h)
    have positive : 0 ≤ ∏ i ∈ s, (1+x i) := prod_nonneg fun i hi => by linarith [rest i hi]
    have hsum : 0 ≤ ∑ i ∈ s, x i := sum_nonneg rest
    have shift : (1-(x a+∑ i ∈ s,x i))*(1+x a) ≤ 1-∑ i ∈ s,x i := by
      nlinarith only [mul_nonneg xa (add_nonneg xa hsum)]
    calc
      _ = ((1-(x a+∑ i ∈ s,x i))*(1+x a))*(∏ i ∈ s,(1+x i)) := by ring
      _ ≤ (1-∑ i ∈ s,x i)*(∏ i ∈ s,(1+x i)) := mul_le_mul_of_nonneg_right shift positive
      _ ≤ 1 := ih rest

/-- The primes outside the binary seed already account for almost the whole factor 6561/4096. -/
theorem nonroot_abundancy {a : ℕ} (ha : a.Prime) (large : 269 ≤ a)
    {Q : Finset ℕ} (primes : ∀ q ∈ Q, q.Prime)
    (roots : (2^a+1).primeFactors.filter (3 < ·) ⊆ Q)
    (balance : (2^a+1)*8192*(∏ q ∈ Q,(q+1)) = 2^(a+1)*6561*(∏ q ∈ Q,q)) :
    (317/200 : ℚ) ≤ ∏ q ∈ Q \ (2^a+1).primeFactors.filter (3 < ·),
      (1 + ((q:ℕ):ℚ)⁻¹) := by
  let R := (2^a+1).primeFactors.filter (3 < ·)
  let f := fun q : ℕ => 1 + (q:ℚ)⁻¹
  have fpos : ∀ q, 0 ≤ f q := by intro q; dsimp [f]; positivity
  have rd := root_mass_le_hundredth ha large
  have rt : (99/100 : ℚ)*(∏ q ∈ R, f q) ≤ 1 := by
    have recip := reciprocal_product R (fun q => (q:ℚ)⁻¹) (fun q _ => by positivity)
    exact (mul_le_mul_of_nonneg_right (by dsimp [R]; linarith only [rd])
      (prod_nonneg fun q _ => fpos q)).trans recip
  have cast := congrArg (Nat.cast : ℕ → ℚ) balance
  push_cast at cast
  rw [pow_succ] at cast
  have pdiv : (∏ q ∈ Q,f q) =
      (∏ q ∈ Q, ((q:ℚ)+1))/(∏ q ∈ Q, (q:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine prod_congr rfl fun q hq => ?_
    have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast (primes q hq).ne_zero
    dsimp [f]
    field_simp
  have prodpos : 0 < ∏ q ∈ Q, (q:ℚ) := prod_pos fun q hq => by exact_mod_cast (primes q hq).pos
  have rate : (∏ q ∈ Q, f q) = (6561/4096 : ℚ)*2^a/(2^a+1) := by
    rw [pdiv, div_eq_div_iff (ne_of_gt prodpos) (by positivity)]
    linear_combination cast / 8192
  have power : (4096:ℚ) ≤ 2^a := by
    calc
      _ = (2:ℚ)^12 := by norm_num
      _ ≤ _ := pow_right_mono₀ (by norm_num : (1:ℚ) ≤ 2) (by omega)
  have abund : (6561/4097 : ℚ) ≤ ∏ q ∈ Q,f q := by
    rw [rate, le_div_iff₀ (by positivity)]
    linarith only [power]
  have per : (99/100 : ℚ) * (∏ q ∈ Q,f q) ≤ ∏ q ∈ Q \ R, f q := by
    have split := prod_sdiff (f := f) roots
    calc
      _ = (∏ q ∈ Q \ R, f q) * ((99/100 : ℚ) * (∏ q ∈ R, f q)) := by rw [← split]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left rt (prod_nonneg fun q _ => fpos q) |>.trans_eq (mul_one _)
  have low : (317/200 : ℚ) ≤ (99/100 : ℚ)*(6561/4097) := by norm_num
  exact low.trans ((mul_le_mul_of_nonneg_left abund (by norm_num)).trans per)

end OMA.PrimeIndexRoots

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R1_H1_R1

/-- The case where 11 is a root. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → Odd a →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11 ∈ Q →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    padicValNat 3 a + (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 3 →
    3 ≤ roots.card → 5 ∈ Q →
    (a.Prime → (317/200 : ℚ) ≤ ∏ q ∈ Q \ roots, (1+((q:ℕ):ℚ)⁻¹)) →
    11 ∈ roots → (∃ p ∈ Q, 5 ∣ p+1) → a ≤ A

/-- The case where one prime supplies both 5 and 11. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → Odd a →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11 ∈ Q →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    padicValNat 3 a + (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 3 →
    3 ≤ roots.card → 5 ∈ Q →
    (a.Prime → (317/200 : ℚ) ≤ ∏ q ∈ Q \ roots, (1+((q:ℕ):ℚ)⁻¹)) →
    11 ∉ roots → (∃ p ∈ Q, 110 ∣ p+1) → a ≤ A

/-- The case where 5 and 11 have separate suppliers. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → Odd a →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11 ∈ Q →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    padicValNat 3 a + (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 3 →
    3 ≤ roots.card → 5 ∈ Q →
    (a.Prime → (317/200 : ℚ) ≤ ∏ q ∈ Q \ roots, (1+((q:ℕ):ℚ)⁻¹)) →
    11 ∉ roots → (¬ ∃ p ∈ Q, 110 ∣ p+1) →
    (∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ 5 ∣ p+1 ∧ 11 ∣ q+1) → a ≤ A

open OMA.EightBalanceFive OMA.PrimeIndexRoots
open Finset Function

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro a large odd roots Q dis eleven balance sieve counted many
  have primes (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 3 < q :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a q hq
  have five : 5 ∈ Q := force_five (by omega) primes
    (fun h => Finset.disjoint_left.mp dis h (by decide))
    (fun h => Finset.disjoint_left.mp dis h (by decide)) balance
  have donor_five := supplier (by decide : Nat.Prime 5) five
    (five_not_in_seed odd) (by decide) balance
  have large_index : 269 ≤ a := by
    by_contra! small
    have absent : a ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) := by
      intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
    exact sieve a (by omega) (by omega) absent (Nat.mod_eq_of_lt (by omega))
  let step := fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·))
  have grow (n : ℕ) : roots ⊆ step^[n] roots := by
    induction n with
    | zero => exact Subset.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  have mass : a.Prime → (317/200 : ℚ) ≤ ∏ q ∈ Q \ roots, (1+((q:ℕ):ℚ)⁻¹) := by
    intro prime
    exact nonroot_abundancy prime large_index (fun q hq => (primes q hq).1) (grow (a+1)) balance
  by_cases source : 11 ∈ roots
  · exact (hA a large odd dis eleven balance sieve counted many five mass source donor_five).trans
      (le_max_left _ _)
  by_cases shared : ∃ p ∈ Q, 110 ∣ p+1
  · exact (hB a large odd dis eleven balance sieve counted many five mass source shared).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have outside : ¬ 11 ∣ 2^a+1 := by
    intro hd
    exact source (mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨by decide, hd, by positivity⟩, by decide⟩)
  obtain ⟨p,hp,h5⟩ := donor_five
  obtain ⟨q,hq,h11⟩ := supplier (by decide : Nat.Prime 11) eleven outside (by decide) balance
  have separate : p ≠ q := by
    intro equality
    subst q
    have pq : 55 ∣ p+1 := (by decide : Nat.Coprime 5 11).mul_dvd_of_dvd_of_dvd h5 h11
    have oddP := (primes p hp).1.odd_of_ne_two (by have := (primes p hp).2; omega)
    have two : 2 ∣ p+1 := even_iff_two_dvd.mp oddP.add_one
    exact shared ⟨p,hp,(by decide : Nat.Coprime 2 55).mul_dvd_of_dvd_of_dvd two pq⟩
  exact (hC a large odd dis eleven balance sieve counted many five mass source shared
    ⟨p,hp,q,hq,separate,h5,h11⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R1_H1_R1
