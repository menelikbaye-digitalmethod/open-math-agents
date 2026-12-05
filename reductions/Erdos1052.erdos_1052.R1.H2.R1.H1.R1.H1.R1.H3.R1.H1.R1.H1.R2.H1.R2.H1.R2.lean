import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2
import Mathlib

/-!
For the largest prime P supplied by the binary seed, let o be the order of 2 and
D=(P-1)/o. Cutting off the binary valuations at log₂(8D)+1 gives an explicit
lower bound on D in terms of P and its prime-counting function. This applies even
to D varying with P. Moreover P is non-Wieferich and does not divide the binary
exponent. It suffices to bound prime support and prime multiplicities of o/2
under these restrictions; raising 2 to o/2 already gives minus one.
Chebyshev therefore gives an unconditional logarithmic lower bound on the index
times its binary logarithm for all sufficiently large P.
The cutoff and balance lemmas are from @Acelogic's merged PR 55266. The
valuation and square criterion are from @cbastean's SquareSupplier module.
-/
-- uses note #261835
-- uses note #262178
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2_H1_R2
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

theorem valuation {b e r : ℕ} (hb : 1 < b) (he : 0 < e) (hr : r.Prime) (hro : r ≠ 2)
    (hs : r ∣ b^e+1) :
    (b^e+1).factorization r = (b^(r-1)-1).factorization r + e.factorization r := by
  let : Fact r.Prime := ⟨hr⟩
  have hodd := hr.odd_of_ne_two hro
  have hcop : Nat.Coprime b r := (hr.coprime_iff_not_dvd.mpr fun h =>
    hr.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self b he.ne'))).mp hs)).symm
  have hflt : r ∣ b^(r-1)-1 := by
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hr] at h
    exact h.symm.dvd'
  have hbig : 1 < b^(r-1) := Nat.one_lt_pow (by have := hr.two_le; omega) hb
  have h1 := padicValNat.pow_sub_pow (x:=b^(r-1)) (y:=1) hodd hbig hflt
    (hr.coprime_iff_not_dvd.mp (hcop.symm.pow_right _)) he.ne'
  simp only [one_pow] at h1
  let x := b^e
  have hx : 1 < x := Nat.one_lt_pow he.ne' hb
  obtain ⟨j,hj⟩ := hr.even_sub_one hro
  have hjr : ¬ r ∣ j := by
    intro hd
    have hjpos : 0 < j := by have := hr.two_le; omega
    have := Nat.le_of_dvd hjpos hd
    omega
  have hdif : x^2-1 = (x+1)*(x-1) := by
    simpa [Nat.mul_comm] using Nat.pow_two_sub_pow_two x 1
  have hpq : r ∣ x^2-1 := by rw [hdif]; exact dvd_mul_of_dvd_left hs _
  have hx2 : 1 < x^2 := one_lt_pow₀ hx (by decide)
  have hpcop : Nat.Coprime r (x^2) := (hcop.symm.pow_right e).pow_right 2
  have h2 := padicValNat.pow_sub_pow (x:=x^2) (y:=1) hodd hx2 hpq
    (hr.coprime_iff_not_dvd.mp hpcop) (show j ≠ 0 by have := hr.two_le; omega)
  have hshift : ¬ r ∣ x-1 := by
    intro hd
    have h2r : r ∣ 2 := by
      have heq : (x+1) - (x-1) = 2 := by omega
      rw [←heq]
      exact Nat.dvd_sub hs hd
    exact hro ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2r)
  rw [one_pow,hdif,padicValNat.mul (Nat.succ_ne_zero _) (by omega),
    padicValNat.eq_zero_of_not_dvd hshift,padicValNat.eq_zero_of_not_dvd hjr,add_zero,add_zero] at h2
  have hsame : ((x^2)^j) = (b^(r-1))^e := by
    dsimp [x]
    simp only [←pow_mul,hj]
    congr 1
    ring
  rw [hsame] at h2
  simpa only [Nat.factorization_def _ hr] using h2.symm.trans h1

theorem square_iff {b e r : ℕ} (hb : 1 < b) (he : 0 < e) (hr : r.Prime) (hro : r ≠ 2)
    (hs : r ∣ b^e+1) :
    r^2 ∣ b^e+1 ↔ r ∣ e ∨ r^2 ∣ b^(r-1)-1 := by
  have v := valuation hb he hr hro hs
  have bpos : 1 < b^(r-1) := Nat.one_lt_pow (by have := hr.two_le; omega) hb
  have hc : Nat.Coprime b r := (hr.coprime_iff_not_dvd.mpr fun h =>
    hr.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self b he.ne'))).mp hs)).symm
  have hv : r ∣ b^(r-1)-1 := by
    have h := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hr] at h
    exact h.symm.dvd'
  have v0 := hr.factorization_pos_of_dvd (show b^(r-1)-1 ≠ 0 by omega) hv
  rw [hr.pow_dvd_iff_le_factorization (show b^e+1 ≠ 0 from Nat.succ_ne_zero _),
    hr.pow_dvd_iff_le_factorization (show b^(r-1)-1 ≠ 0 by omega),hr.dvd_iff_one_le_factorization he.ne']
  have := hr.two_le
  omega





/-- Count the last dyadic layers using the log of the index. -/
theorem quantitative_cost {P a D count W : ℕ}
    (h1 : P - 1 ≤ D * (2*a)) (h2 : a+1 ≤ 3+W)
    (h3 : W ≤ (Nat.log 2 (8*D)+1)*count + (P+1)/2^(Nat.log 2 (8*D)+1)) :
    3*P ≤ 16*D + 8*D*((Nat.log 2 (8*D)+1)*count) + 5 := by
  let h := Nat.log 2 (8*D)+1
  have hpow : 8*D < 2^h := Nat.lt_pow_succ_log_self (by decide) (8*D)
  change W ≤ h*count+(P+1)/2^h at h3
  have hQmul : 2^h*((P+1)/2^h) ≤ P+1 := Nat.mul_div_le (P+1) (2^h)
  generalize (P+1)/2^h = Q at h3 hQmul
  have hDQ : 8*D*Q ≤ P+1 := (Nat.mul_le_mul hpow.le le_rfl).trans hQmul
  have ha : a ≤ 2+h*count+Q := by omega
  have h4 : D*(2*a) ≤ D*(2*(2+h*count+Q)) :=
    Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl ha)
  rw [show D*(2*(2+h*count+Q)) = 4*D+2*(D*(h*count))+2*(D*Q) by ring] at h4
  rw [show 8*D*Q = 8*(D*Q) by ring] at hDQ
  change 3*P ≤ 16*D + 8*D*(h*count) + 5
  rw [Nat.mul_assoc 8 D]
  omega




theorem half_order_hit {P a : ℕ} (prime : P.Prime) (large : 5 ≤ P)
    (seed : P ∣ 2^a + 1) :
    P ∣ 2^(orderOf (2 : ZMod P) / 2) + 1 := by
  let : Fact P.Prime := ⟨prime⟩
  let o := orderOf (2 : ZMod P)
  have n2 : (2 : ZMod P) ≠ 0 := by
    intro hz
    have hd : P ∣ 2 := (ZMod.natCast_eq_zero_iff ..).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have od : o ∣ P-1 := ZMod.orderOf_dvd_card_sub_one n2
  have op : 0 < o := Nat.pos_of_dvd_of_pos od (by omega)
  let r := a % o
  have small : r < o := Nat.mod_lt _ op
  have h0 := (ZMod.natCast_eq_zero_iff ..).mpr seed
  push_cast at h0
  have hr0 : (2 : ZMod P)^r + 1 = 0 := by
    simpa only [r,o,pow_mod_orderOf] using h0
  have hrseed : P ∣ 2^r + 1 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast
    exact hr0
  have rp : 0 < r := by
    by_contra! no
    rw [show r=0 by omega] at hrseed
    norm_num at hrseed
    have := Nat.le_of_dvd (by decide : 0 < 2) hrseed
    omega
  have hd : o ∣ 2*r := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm,pow_mul,show (2 : ZMod P)^r = -1 from eq_neg_of_add_eq_zero_left hr0]
    norm_num
  obtain ⟨k,hk⟩ := hd
  have kk : k = 1 := by
    by_contra hn
    rcases k with _ | _ | k
    · simp at hk; omega
    · contradiction
    · have high := Nat.mul_le_mul_left o (show 2 ≤ k+2 by omega)
      have bad : o*2 ≤ 2*r := hk.symm ▸ high
      omega
  have half : o / 2 = r := by simp [kk] at hk; omega
  change P ∣ 2^(o / 2) + 1
  rwa [half]



/-- Every ordinary largest seed prime has a non-Wieferich lift. -/
theorem seed_lift {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (prime : P.Prime) (large : 5 ≤ P) (seed : P ∣ 2^(padicValNat 2 n)+1) :
    ¬ P ∣ padicValNat 2 n ∧ ¬ P^2 ∣ 2^(P-1)-1 := by
  have n0 := hn.2.ne'
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,n0⟩
  have apos : 0 < padicValNat 2 n := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors m2)
  have cap : ¬ P^2 ∣ 2^(padicValNat 2 n)+1 := by
    intro hd
    have hf : P^2 ∣ 1+2^n.factorization 2 := by
      simpa only [Nat.factorization_def _ Nat.prime_two,add_comm] using hd
    have hq : P^2 ∣ 2*n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      exact hf.trans (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) m2)
    have co : Nat.Coprime P 2 := prime.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    have hn2 := (co.pow_left 2).dvd_of_dvd_mul_left hq
    have three := (rep P).mp ⟨prime,by omega,hn2⟩
    omega
  have eqv := square_iff (b:=2) (by decide) apos prime (by omega) seed
  exact ⟨fun he => cap (eqv.mpr (.inl he)), fun hw => cap (eqv.mpr (.inr hw))⟩

/-- A pointwise lower bound for the index, valid uniformly even when it varies with P. -/
theorem index_necessary {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (prime : P.Prime) (large : 5 ≤ P) (big : ∀ q ∈ n.primeFactors, q ≤ P)
    (seed : P ∣ 2^(padicValNat 2 n)+1) :
    let D := (P-1) / orderOf (2 : ZMod P)
    3*P ≤ 16*D+8*D*((Nat.log 2 (8*D)+1)*Nat.primeCounting P)+5 := by
  let : Fact P.Prime := ⟨prime⟩
  let D := (P-1)/orderOf (2 : ZMod P)
  have two : (2 : ZMod P) ≠ 0 := by
    intro hz
    have hd : P ∣ 2 := (ZMod.natCast_eq_zero_iff ..).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have orderDvd := ZMod.orderOf_dvd_card_sub_one two
  have idx : P-1 ≤ D*(2*padicValNat 2 n) := calc
    P-1 = D*orderOf (2 : ZMod P) := (Nat.div_mul_cancel orderDvd).symm
    _ ≤ _ := Nat.mul_le_mul_left D (first_order_bound large seed)
  obtain ⟨S,ps,bal⟩ := ordinary_balance hn rep big
  have sub : S ⊆ Nat.primesLE P := fun q hq => Nat.mem_primesLE.mpr (ps q hq).symm
  have card := Finset.card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at card
  let h := Nat.log 2 (8*D)+1
  have upper := cutoff S P h fun q hq => (ps q hq).2
  exact quantitative_cost idx (shifted_cost bal) (upper.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left h card) _))


theorem dvd_product_of_prime_power_bounds {t : ℕ} (S : Finset ℕ) (e : ℕ → ℕ)
    (support : ∀ p, p.Prime → p ∣ t → p ∈ S)
    (val : ∀ p ∈ S, ¬ p ^ (e p + 1) ∣ t) :
    t ∣ ∏ p ∈ S, p ^ e p := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hpS := support p hp ((dvd_pow_self p hk.ne').trans hpk)
    have hke : k ≤ e p := by
      by_contra hlt
      exact val p hpS ((pow_dvd_pow p (Nat.succ_le_of_lt (not_le.mp hlt))).trans hpk)
    exact (pow_dvd_pow p hke).trans (Finset.dvd_prod_of_mem (fun q => q ^ e q) hpS)


open Filter in
/-- In particular the index times its binary logarithm must grow at least
proportionally to the natural logarithm of the largest prime. -/
theorem log_index_obstruction : ∃ N : ℕ, ∀ P ≥ N, ∀ D : ℕ,
    3*P ≤ 16*D+8*D*((Nat.log 2 (8*D)+1)*Nat.primeCounting P)+5 →
    Real.log (P : ℝ) ≤ 12*(Real.log 4+1)*(D : ℝ)*(Nat.log 2 (8*D)+1 : ℕ) := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  obtain ⟨N,hN⟩ := exists_nat_ge x
  refine ⟨max N 5,?_⟩
  intro P large D screen
  let h := Nat.log 2 (8*D)+1
  have five : 5 ≤ P := (le_max_right ..).trans large
  have bound := hx (P : ℝ) (hN.trans (by exact_mod_cast (le_max_left N 5).trans large))
  rw [Nat.floor_natCast] at bound
  have logpos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < P by omega))
  have piPos : 1 ≤ Nat.primeCounting P := by
    have q : 2 ∈ Nat.primesLE P := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_pos.mpr ⟨2,q⟩
  have hp : 1 ≤ h*Nat.primeCounting P := Nat.mul_pos (by dsimp [h]; omega) piPos
  have base : D ≤ D*(h*Nat.primeCounting P) := by simpa using Nat.mul_le_mul_left D hp
  change 3*P ≤ 16*D+8*D*(h*Nat.primeCounting P)+5 at screen
  rw [Nat.mul_assoc 8 D] at screen
  have simple : P ≤ (12*D*h)*Nat.primeCounting P := by
    rw [Nat.mul_assoc (12*D),Nat.mul_assoc 12 D]
    omega
  have casted : (P:ℝ) ≤ (12*(D:ℝ)*h)*Nat.primeCounting P := by exact_mod_cast simple
  have both : (P:ℝ)*Real.log P ≤ (12*(D:ℝ)*h)*((Real.log 4+1)*P) := calc
    _ ≤ ((12*(D:ℝ)*h)*Nat.primeCounting P)*Real.log P :=
      mul_le_mul_of_nonneg_right casted logpos.le
    _ = (12*(D:ℝ)*h)*(Nat.primeCounting P*Real.log P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ logpos).mp bound) (by positivity)
  apply le_of_mul_le_mul_left (a := (P:ℝ)) _ (by positivity)
  change (P:ℝ)*Real.log P ≤ (P:ℝ)*(12*(Real.log 4+1)*D*h)
  calc
    _ ≤ _ := both
    _ = _ := by ring

/-- Which primes can divide the first exponent. -/
def H1 : Prop :=
  ∃ S : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    p ∣ 2^(padicValNat 2 n)+1 → ¬ p ∣ 3^(n.factorization 3)+1 → let D := (p-1)/orderOf (2 : ZMod p)
    3*p ≤ 16*D+8*D*((Nat.log 2 (8*D)+1)*Nat.primeCounting p)+5 →
    (¬ p ∣ padicValNat 2 n) → (¬ p^2 ∣ 2^(p-1)-1) → 
    ∀ l : ℕ, l.Prime → l ∣ (orderOf (2 : ZMod p) / 2) → l ∈ S

/-- How many times any given prime may divide the first exponent. -/
def H2 : Prop :=
  ∀ l : ℕ, l.Prime → ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    p ∣ 2^(padicValNat 2 n)+1 → ¬ p ∣ 3^(n.factorization 3)+1 → let D := (p-1)/orderOf (2 : ZMod p)
    3*p ≤ 16*D+8*D*((Nat.log 2 (8*D)+1)*Nat.primeCounting p)+5 →
    (¬ p ∣ padicValNat 2 n) → (¬ p^2 ∣ 2^(p-1)-1) → 
    ¬ l^(b+1) ∣ (orderOf (2 : ZMod p) / 2)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2.H1 := by
  classical
  rintro ⟨S,hs⟩ hv
  let b := fun l : ℕ => if hp : l.Prime then (hv l hp).choose else 0
  let T := S.filter Nat.Prime
  refine ⟨∏ l ∈ T, l^b l, ?_⟩
  intro n hn rep five e re ra p hp big seed exclusive
  have prime := Nat.prime_of_mem_primeFactors hp
  have large := big 5 (Nat.mem_primeFactors.mpr ⟨by decide,five,hn.2.ne'⟩)
  have idx := index_necessary hn rep prime large big seed
  obtain ⟨ea,nw⟩ := seed_lift hn rep prime large seed
  have supp := hs n hn rep five e re ra p hp big seed exclusive idx ea nw
  have divis := dvd_product_of_prime_power_bounds T b
    (fun l hl hd => Finset.mem_filter.mpr ⟨supp l hl hd,hl⟩) (by
      intro l hl
      have hprime := (Finset.mem_filter.mp hl).2
      simpa only [b,dif_pos hprime] using
        (hv l hprime).choose_spec n hn rep five e re ra p hp big seed exclusive idx ea nw)
  have pos : 0 < ∏ l ∈ T, l^b l := Finset.prod_pos (fun l hl =>
    pow_pos (Finset.mem_filter.mp hl).2.pos _)
  exact ⟨_,Nat.le_of_dvd pos divis,half_order_hit prime large seed⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2_H1_R2
