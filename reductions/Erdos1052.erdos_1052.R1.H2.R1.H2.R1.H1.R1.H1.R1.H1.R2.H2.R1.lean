import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2
/-!
The branch of the unitary-perfect-number problem with 223 and 607 has a
repeated odd prime p at most two million that does not divide the Fermat
number F_r, where r = v₂(v₂(n)). This holds for all allowed r and all
multiplicities. We certify the small Fermat divisors using their orders and
a finite range computation. The product of their possible contributions
and the tail of at most 44 primes is less than the required 5001/5000.

For each of finitely many such p, the two remaining problems concern
different sources of its valuation. When p divides the even base's unitary
factor, the odd part of v₂(n) has a fixed nontrivial divisor, and r ≤ 19.
Otherwise the odd bases other than p must supply its whole prime power.
We use the order and balance lemmas from the parent reduction (PR #43217).
-/
-- Credit: @sarrazola

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main


private theorem certificate {s K r b : ℕ} (hs : s = 2^(r+1)) (rangeBound : 2000000 < s*K+1)
    (table : ((List.range K).all fun j => decide
      (2100 ≤ s*j+1 → (s*j+1) ∣ Nat.fermatNumber r → s*j+1=b ∨ s*j+1=974849)) = true)
    (k : ℕ) (hk : 2100 ≤ 2^(r+1)*k+1 ∧ 2^(r+1)*k+1 ≤ 2000000)
    (root : (2^(r+1)*k+1) ∣ Nat.fermatNumber r) :
    2^(r+1)*k+1=b ∨ 2^(r+1)*k+1=974849 := by
  subst s
  have bound : k < K := by
    by_contra! ge
    have := Nat.mul_le_mul_left (2^(r+1)) ge
    omega
  exact (of_decide_eq_true (List.all_eq_true.mp table k (List.mem_range.mpr bound))) hk.1 root

theorem small_fermat_factor {r p : ℕ} (hr : 4 ≤ r) (hp : p.Prime) (lo : 2100 ≤ p)
    (hi : p ≤ 2000000) (hit : p ∣ Nat.fermatNumber r) :
    p = (if r=4 then 65537 else if r=6 then 274177 else if r=11 then 319489 else 114689) ∨
    p = 974849 := by
  have ord := DonorBalance.order_dvd hp (by omega : 2 < p) (dvd_refl (2^r)) hit
  have cap := Nat.le_of_dvd (by omega : 0 < p-1) ord
  have rhi : r ≤ 19 := by
    by_contra! large
    have : (2:ℕ)^21 ≤ 2^(r+1) := pow_le_pow_right₀ (by decide) (by omega)
    norm_num at this
    omega
  obtain ⟨k, mul⟩ := ord
  have eq : p = 2^(r+1)*k+1 := by omega
  rw [eq] at lo hi hit ⊢
  have hk := And.intro lo hi
  have root := hit
  clear lo hi eq mul hp cap hit
  interval_cases r
  · exact certificate (s := 32) (K := 62501) (r := 4) (b := 65537)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 64) (K := 31251) (r := 5) (b := 114689)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 128) (K := 15626) (r := 6) (b := 274177)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 256) (K := 7813) (r := 7) (b := 114689)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 512) (K := 3907) (r := 8) (b := 114689)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 1024) (K := 1954) (r := 9) (b := 114689)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 2048) (K := 977) (r := 10) (b := 114689)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 4096) (K := 489) (r := 11) (b := 319489)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 8192) (K := 245) (r := 12) (b := 114689)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 16384) (K := 123) (r := 13) (b := 114689)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 32768) (K := 62) (r := 14) (b := 114689)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 65536) (K := 31) (r := 15) (b := 114689)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 131072) (K := 16) (r := 16) (b := 114689)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 262144) (K := 8) (r := 17) (b := 114689)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 524288) (K := 4) (r := 18) (b := 114689)
      (by decide) (by decide) (by decide +kernel) k hk root
  · exact certificate (s := 1048576) (K := 2) (r := 19) (b := 114689)
      (by decide) (by decide) (by decide +kernel) k hk root

/-- A repeated prime outside the entire Fermat factor is uniformly bounded,
including when all the primes in its mandatory residue class are very large. -/
theorem bounded_external {r : ℕ} (S : Finset ℕ) (hr : 4 ≤ r)
    (primes : ∀ p ∈ S, p.Prime ∧ 2100 ≤ p) (card : S.card ≤ 44)
    (weight : 5001/5000 < ∏ p ∈ S, (1+5/(p:ℚ))) :
    ∃ p ∈ S, p ≤ 2000000 ∧ ¬ p ∣ Nat.fermatNumber r := by
  classical
  by_contra! covers
  let b : ℕ := if r=4 then 65537 else if r=6 then 274177 else if r=11 then 319489 else 114689
  have hb : 65537 ≤ b ∧ b < 974849 := by dsimp [b]; split_ifs <;> decide
  let T := S.filter fun p => 2000000 < p
  have sub : S ⊆ insert b (insert 974849 T) := by
    intro p hp
    by_cases small : p ≤ 2000000
    · rcases small_fermat_factor hr (primes p hp).1 (primes p hp).2 small (covers p hp small) with e | e
      · change p = b at e
        exact e ▸ Finset.mem_insert_self ..
      · simp [e]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp,by omega⟩))
  let f := fun p : ℕ => 1 + 5/(p:ℚ)
  have cmp : (∏ p ∈ S, f p) ≤ ∏ p ∈ insert b (insert 974849 T), f p :=
    Finset.prod_le_prod_of_subset_of_one_le sub (fun _ _ => by dsimp [f]; positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  have bnot : b ∉ insert 974849 T := by
    simp only [Finset.mem_insert, T, Finset.mem_filter]
    omega
  have other : 974849 ∉ T := by simp [T]
  rw [Finset.prod_insert bnot, Finset.prod_insert other] at cmp
  have tail : (∏ p ∈ T, f p) ≤ (1+5/2000000 : ℚ)^44 := by
    calc
      _ ≤ ∏ _p ∈ T, (1+5/2000000 : ℚ) := by
        apply Finset.prod_le_prod (fun _ _ => by dsimp [f]; positivity)
        intro p hp
        have lo := (Finset.mem_filter.mp hp).2
        exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (show (2000000:ℚ) ≤ p by exact_mod_cast lo.le)) 1
      _ = (1+5/2000000 : ℚ)^T.card := Finset.prod_const ..
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ((Finset.card_filter_le ..).trans card)
  have fb : f b ≤ 1+5/65537 := add_le_add_right (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (show (65537:ℚ) ≤ b by exact_mod_cast hb.1)) 1
  have upper : (∏ p ∈ S, f p) ≤ (1+5/65537) * ((1+5/974849)*(1+5/2000000)^44) := by
    apply cmp.trans
    exact mul_le_mul fb (mul_le_mul_of_nonneg_left tail (by norm_num [f]))
      (by dsimp [f]; positivity) (by norm_num)
  exact (not_lt_of_ge (upper.trans (by norm_num))) weight

def H1 : Prop :=
  ∀ z r p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    p ∣ 2^a+1 → r ≤ 19 →
    let d := orderOf (-((2 : ZMod p)^(2^r)))
    1 < d → Odd d → d ∣ p-1 → d ∣ a/2^r → (a/2^r)/d ≤ K

def H2 : Prop :=
  ∀ z r p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    ¬ p ∣ 2^a+1 →
    p^n.factorization p ∣ ∏ b ∈ (n.primeFactors.erase 2).erase p, (1+b^n.factorization b) →
    a/2^r ≤ K

/-- A seed divisor outside the Fermat factor contributes a nontrivial, fixed
odd divisor to the odd part of the exponent. -/
theorem order_descent {a r p : ℕ} (apos : a ≠ 0) (rank : padicValNat 2 a = r)
    (prime : p.Prime) (lo : 2100 ≤ p) (cap : p ≤ 2000000)
    (seed : p ∣ 2^a+1) (off : ¬ p ∣ Nat.fermatNumber r) :
    let d := orderOf (-((2 : ZMod p)^(2^r)))
    r ≤ 19 ∧ 1 < d ∧ Odd d ∧ d ∣ p-1 ∧ d ∣ a/2^r := by
  let inst : Fact p.Prime := ⟨prime⟩
  let t := a/2^r
  have divides : 2^r ∣ a := rank ▸ pow_padicValNat_dvd
  have mult : 2^r*t=a := Nat.mul_div_cancel' divides
  have odd : Odd t := Nat.not_even_iff_odd.mp (fun e => by
    have no := Nat.not_dvd_ordCompl Nat.prime_two apos
    rw [Nat.factorization_def a Nat.prime_two,rank] at no
    exact no (even_iff_two_dvd.mp e))
  let x := -((2 : ZMod p)^(2^r))
  have power : x^t=1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ p).mpr seed
    push_cast at zero
    rw [show x= -((2:ZMod p)^(2^r)) from rfl,odd.neg_pow,←pow_mul,mult]
    linear_combination -zero
  have nontriv : x ≠ 1 := by
    intro one
    apply off
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    change (((2^(2^r)+1 : ℕ) : ZMod p)) = 0
    push_cast
    dsimp [x] at one
    linear_combination -one
  have nz : x ≠ 0 := fun e => by rw [e,zero_pow odd.pos.ne'] at power; exact zero_ne_one power
  have dt := orderOf_dvd_of_pow_eq_one power
  have dp := ZMod.orderOf_dvd_card_sub_one nz
  have positive : 0 < orderOf x := Nat.pos_of_dvd_of_pos dt odd.pos
  have ne : orderOf x ≠ 1 := fun e => nontriv (orderOf_eq_one_iff.mp e)
  have rankBound : 2^(r+1) ≤ p-1 := TwoRepeated.order_bound prime (by omega) divides seed
  have rb : r ≤ 19 := by
    by_contra! high
    have : (2:ℕ)^21 ≤ 2^(r+1) := pow_le_pow_right₀ (by decide) (by omega)
    norm_num at this
    omega
  exact ⟨rb,lt_of_le_of_ne positive (Ne.symm ne), Odd.of_dvd_nat odd dt,dp,dt⟩

/-- When the even prime-power factor misses p, the odd bases other than p
must fund its entire power, including its multiplicity. -/
theorem odd_supply {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (two : 2 ∣ n)
    (prime : p.Prime) (pn : p ∣ n) (p2 : p ≠ 2) (miss : ¬ p ∣ 2^padicValNat 2 n+1) :
    p^n.factorization p ∣ ∏ b ∈ (n.primeFactors.erase 2).erase p, (1+b^n.factorization b) := by
  classical
  let f := fun b : ℕ => 1+b^n.factorization b
  have prod := prod_eq_two_mul perfect
  have tm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,perfect.2.ne'⟩
  have pm := Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨prime,pn,perfect.2.ne'⟩⟩
  have copTwo : p.Coprime (f 2) := prime.coprime_iff_not_dvd.mpr (by
    simpa only [f,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using miss)
  have pos := prime.factorization_pos_of_dvd perfect.2.ne' pn
  have base : p ∣ p^n.factorization p := dvd_pow_self _ pos.ne'
  have copSelf : p.Coprime (f p) := prime.coprime_iff_not_dvd.mpr (fun h =>
    prime.not_dvd_one ((Nat.dvd_add_left base).mp h))
  have all : p^n.factorization p ∣ ∏ b ∈ n.primeFactors, f b :=
    prod ▸ (Nat.ordProj_dvd n p).trans (dvd_mul_left n 2)
  rw [← Finset.mul_prod_erase n.primeFactors f tm,← Finset.mul_prod_erase _ f pm] at all
  exact (copSelf.pow_left _).dvd_of_dvd_mul_left ((copTwo.pow_left _).dvd_of_dvd_mul_left all)

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.H2 := by
  classical
  intro h1 h2 z r
  choose F hF using h1 z r
  choose G hG using h2 z r
  let U := (Finset.range 2000001).sup F
  let V := (Finset.range 2000001).sup G
  refine ⟨max (U*2000000) V,?_⟩
  intro n perfect nsq S spec low upper _ h3 h5 h7 h19 _ h16 residue h31 small h223 h607
    apos weight card zm least zlo zhi rank
  dsimp only
  intro dpos dsub evenD dcard twelve four pair
  let a := padicValNat 2 n
  have apos0 : padicValNat 2 n ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 48) apos).ne'
  have hr : 4 ≤ r := rank ▸ (padicValNat_dvd_iff_le apos0).mp
    (show 2^4 ∣ padicValNat 2 n from h16)
  have restricted (q : ℕ) (hq : q.Prime) (qn : q ∣ n) (ql : q < 2100) :
      q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using small q hq qn ql
  obtain ⟨p,pm,cap,off⟩ := bounded_external S hr (fun q hq => ⟨((spec q).mp hq).1,zlo.trans (least q hq)⟩) card weight
  obtain ⟨hp,p2,squared⟩ := (spec p).mp pm
  have pmem : p ∈ Finset.range 2000001 := Finset.mem_range.mpr (by omega)
  by_cases seed : p ∣ 2^a+1
  · obtain ⟨rb,gt,odd,dp,dt⟩ := order_descent (a:=a) apos0
      rank hp (zlo.trans (least p pm)) cap seed off
    let d := orderOf (-((2 : ZMod p)^(2^r)))
    have smaller := hF p n perfect S spec nsq low upper h3 h5 h7 h19 h31 h223 h607 restricted
      h16 residue apos rank weight card zm least zlo zhi pm cap off seed rb gt odd dp dt
    have capD : d ≤ 2000000 := (Nat.le_of_dvd (by have := hp.one_lt; omega : 0 < p-1) dp).trans (by omega)
    have capU : F p ≤ U := Finset.le_sup pmem
    calc a/2^r = ((a/2^r)/d)*d := (Nat.div_mul_cancel dt).symm
         _ ≤ U*2000000 := Nat.mul_le_mul (smaller.trans capU) capD
         _ ≤ _ := le_max_left _ _
  · have two : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans apos)
    have pn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans squared
    have oddProd := odd_supply perfect two hp pn p2 seed
    have bound := hG p n perfect S spec nsq low upper h3 h5 h7 h19 h31 h223 h607 restricted
      h16 residue apos rank weight card zm least zlo zhi pm cap off seed oddProd
    exact bound.trans ((show G p ≤ V from Finset.le_sup pmem).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1
