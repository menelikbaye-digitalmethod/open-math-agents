import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-!
# The factor chain starting at 5523481

If both successive components have odd exponents, 2761741 forces 83 and 131
into the repeated-prime set. LTE determines when a further odd supplier is
required for each. At the first even exponent, the full 2-part restricts every
odd prime supplied by that component, and the first three layers force specific
repeated primes. The remaining hypotheses are the uniform bounds in these cases.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @dotneet

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R3

private theorem prime_5523481 : Nat.Prime 5523481 := by norm_num
private theorem prime_2761741 : Nat.Prime 2761741 := by norm_num
private theorem prime_69101897 : Nat.Prime 69101897 := by norm_num

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src fact_pos fact2_eq)

private theorem transfers {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hr : r.Coprime 2)
    (hd : r ∣ 1 + q ^ n.factorization q) : r ∣ n :=
  dvd_of_dvd_two_mul hr (dvd_two_mul_of_src hn hq hd)

private theorem odd_edge {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (he : n.factorization q % 2 = 1)
    (hr : r.Coprime 2) (hd : r ∣ 1 + q) : r ∣ n := by
  apply transfers hn hq hr
  apply hd.trans
  simpa only [pow_one] using one_add_pow_dvd_of_odd_mul (z := q) (e0 := 1) he

/-- In the even branch, every odd prime paid by this component must lie in
a residue class determined by the full 2-part of its exponent. -/
private theorem even_source {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hq : q ∈ n.primeFactors) (hfour : q % 4 = 1) (heven : n.factorization q % 2 ≠ 1) :
    q ∈ S ∧ ∃ k m : ℕ, 1 ≤ k ∧ Odd m ∧ n.factorization q = 2^k * m ∧
      (∃ r, Nat.Prime r ∧ r ≠ 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      ∀ r, Nat.Prime r → r ≠ 2 → r ∣ 1 + q ^ n.factorization q →
        r ∣ n ∧ 2 ^ (k+1) ∣ r-1 := by
  have prime := Nat.prime_of_mem_primeFactors hq
  have pos := fact_pos hq
  have qbig := prime.two_le
  have q2 : q ≠ 2 := by rintro rfl; contradiction
  refine ⟨(hS _).mpr ⟨prime, q2, (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩, ?_⟩
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt pos)
  have hk : 1 ≤ k := by
    by_contra! zero
    have k0 : k=0 := by omega
    simp only [k0,pow_zero,one_mul] at he
    exact heven (he ▸ Nat.odd_iff.mp hm)
  refine ⟨k,m,hk,hm,he,?_,?_⟩
  · let b := 1 + q ^ n.factorization q
    have mod4 : b % 4 = 2 := by
      dsimp only [b]; rw [Nat.add_mod,Nat.pow_mod,hfour,one_pow]; decide
    have leq : q ≤ q ^ n.factorization q := by
      simpa using pow_le_pow_right₀ (by omega : 1 ≤ q) pos
    have big : 2 < b := by dsimp [b]; omega
    obtain ⟨r,prime,dvdHalf⟩ := Nat.exists_prime_and_dvd (show b / 2 ≠ 1 by omega)
    have doub : 2 * (b / 2) = b := by omega
    exact ⟨r,prime,fun h => (show ¬ 2 ∣ b/2 by omega) (h ▸ dvdHalf),
      (show r ∣ b by rw [← doub]; exact dvd_mul_of_dvd_right dvdHalf 2)⟩
  · intro r pr ne dvd
    refine ⟨transfers hn hq (cop2 pr ne) dvd,?_⟩
    have div : r ∣ (q^m)^(2^k) + 1 := by
      rw [← pow_mul,Nat.mul_comm m,← he,add_comm]
      exact dvd
    obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt pr ne div
    refine ⟨j,?_⟩
    rw [hj]; simp [Nat.mul_comm]

private theorem repeated_of_mod {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (par : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    (pr : p.Prime) (ne : p ≠ 2) (res : p % 3 = 2) (dvd : p ∣ n) :
    p ∈ S := by
  have mp := Nat.mem_primeFactors.mpr ⟨pr,dvd,hn.2.ne'⟩
  have pos := fact_pos mp
  have ev := par p mp res
  exact (hS _).mpr ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

/-- An odd local valuation must be matched by a second odd valuation at a
different component when the total exponent of the target prime is even. -/
private theorem other_odd_source {n b p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hb : b ∈ n.primeFactors) (hp : p.Prime) (hp2 : p ≠ 2)
    (ev : n.factorization p % 2 = 0)
    (hv : Odd ((1+b^n.factorization b).factorization p)) :
    ∃ q ∈ n.primeFactors, q ≠ b ∧ Odd ((1+q^n.factorization q).factorization p) ∧
      p ∣ 1+q^n.factorization q := by
  classical
  let f := fun q => (1+q^n.factorization q).factorization p
  have pn : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have bal : n.factorization p = f b + ∑ q ∈ n.primeFactors.erase b, f q := by
    have eqn : n.factorization p = (2*n).factorization p := by
      rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.coe_add,Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd pn,zero_add]
    rw [eqn,← prod_eq_two_mul hn,Nat.factorization_prod (g:=fun q => 1+q^n.factorization q)
      (S:=n.primeFactors) (fun q _ => Nat.ne_of_gt (Nat.add_pos_left Nat.zero_lt_one _)),Finsupp.finsetSum_apply]
    exact (Finset.add_sum_erase _ f hb).symm
  have hv' := Nat.odd_iff.mp hv
  have hfb : f b % 2 = 1 := hv'
  have odd : Odd (∑ q ∈ n.primeFactors.erase b, f q) := Nat.odd_iff.mpr (by omega)
  obtain ⟨q,hq⟩ := Finset.card_pos.mp ((Finset.odd_sum_iff_odd_card_odd f).mp odd).pos
  obtain ⟨mem, val⟩ := Finset.mem_filter.mp hq
  obtain ⟨ne,qm⟩ := Finset.mem_erase.mp mem
  refine ⟨q,qm,ne,val,?_⟩
  by_contra nd
  exact val.pos.ne' (Nat.factorization_eq_zero_of_not_dvd nd)

/-- The valuation at the fixed donor is 1 plus the valuation of its exponent
for both endpoints 83 and 131, since each divides 2761742 exactly once. -/
private theorem donor_val {p e : ℕ} (hp : p = 83 ∨ p = 131) (he : Odd e) :
    (1+2761741^e).factorization p = 1 + e.factorization p := by
  have pr : p.Prime := by rcases hp with rfl | rfl <;> decide
  let : Fact p.Prime := ⟨pr⟩
  have p2 : p ≠ 2 := by rcases hp with rfl|rfl <;> decide
  have dv : p ∣ 2761741+1 := by rcases hp with rfl|rfl <;> decide
  have v : padicValNat p (2761741+1) = 1 := by
    have low := (padicValNat_dvd_iff_le (by decide : 2761741+1 ≠ 0)).mp
      (show p^1 ∣ 2761741+1 by simpa using dv)
    have high := mt (padicValNat_dvd_iff_le (n:=2) (by decide : 2761741+1≠0)).mpr
      (show ¬p^2 ∣ 2761741+1 by rcases hp with rfl|rfl <;> decide)
    omega
  have lte := padicValNat.pow_add_pow (p:=p) (x:=2761741) (y:=1) (Nat.odd_iff.mpr (pr.eq_two_or_odd.resolve_left p2)) dv
    (by rcases hp with rfl|rfl <;> decide) he
  rw [one_pow,v] at lte
  rw [Nat.factorization_def _ pr, Nat.factorization_def _ pr, Nat.add_comm 1]
  exact lte

private theorem exponent_odd {p q e : ℕ} (pr : p.Prime) (res : p%4=3)
    (dvd : p ∣ 1+q^e) : Odd e := by
  let : Fact p.Prime := ⟨pr⟩
  by_contra ho
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp ho
  have cast := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at cast
  have neg : (q : ZMod p)^e = -1 := by linear_combination cast
  rw [hk,pow_add,←sq] at neg
  have criterion := ZMod.exists_sq_eq_neg_one_iff.mp (show IsSquare (-1 : ZMod p) from ⟨_, by simpa [sq] using neg.symm⟩)
  omega

private theorem table_data {q k : ℕ} (hq : q = 5523481 ∨ q = 2761741)
    (hk : 1 ≤ k) (hi : k ≤ 3) :
    let r : ℕ := if k = 3 then 17 else if q = 5523481 then (if k = 1 then 293 else 89)
      else if k = 1 then 269 else 69101897
    Nat.Prime r ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ 1+q^(2^k) := by
  dsimp only
  rcases hq with rfl | rfl <;> interval_cases k <;>
    (refine ⟨?_, by decide, by decide, by decide +kernel⟩;
     first | exact prime_69101897 | norm_num)

private theorem even_case {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (par : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    (hwhich : q = 5523481 ∨ q = 2761741) (hq : q ∈ n.primeFactors)
    (heven : n.factorization q % 2 ≠ 1) :
    q ∈ S ∧ ∃ k m : ℕ, 1 ≤ k ∧ Odd m ∧ n.factorization q = 2^k * m ∧
      (k ≤ 3 → (if k = 3 then 17 else if q = 5523481 then (if k = 1 then 293 else 89)
          else if k = 1 then 269 else 69101897) ∈ S) ∧
      (∃ r, Nat.Prime r ∧ r ≠ 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      ∀ r, Nat.Prime r → r ≠ 2 → r ∣ 1 + q ^ n.factorization q →
        r ∣ n ∧ 2^(k+1) ∣ r-1 := by
  obtain ⟨qs,k,m,hk,hm,he,has,allr⟩ := even_source hn hS hq
    (by rcases hwhich with rfl|rfl <;> decide) heven
  refine ⟨qs,k,m,hk,hm,he,?_,has,allr⟩
  intro hi
  obtain ⟨pr,ne,res,dvd⟩ := table_data hwhich hk hi
  have block : 1 + q ^ (2^k) ∣ 1 + q ^ n.factorization q := by
    rw [he,pow_mul]
    simpa only [one_pow] using (hm.nat_add_dvd_pow_add_pow (x:=1) (y:=q^(2^k)))
  exact repeated_of_mod hn hS par pr ne res (transfers hn hq (cop2 pr ne) (dvd.trans block))

private theorem odd_succ_of_even_mod {v : ℕ} (h : v%2=0) : Odd (1+v) :=
  Nat.odd_iff.mpr (by omega)

private theorem one_mod_three {q v : ℕ} (h3 : ¬3∣q)
    (even : q%3=2 → v%2=0) (odd : Odd v) : q%3=1 := by
  have := Nat.odd_iff.mp odd
  omega

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1+5^v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    ¬9161 ∣ v 5 → a % 4580=2290 → 2749 ∣ n → 5523481 ∣ n → (2749 ∈ S ∨ 11 ∈ S) →
    (∃ q, (q = 5523481 ∨ (q = 2761741 ∧ v 5523481 % 2 = 1)) ∧ q ∈ S ∧
      ∃ k m : ℕ, 1 ≤ k ∧ Odd m ∧ v q = 2^k * m ∧
        (k ≤ 3 → (if k = 3 then 17 else if q = 5523481 then (if k = 1 then 293 else 89)
          else if k = 1 then 269 else 69101897) ∈ S) ∧
        (∃ r, Nat.Prime r ∧ r ≠ 2 ∧ r ∣ 1 + q ^ v q) ∧
        ∀ r, Nat.Prime r → r ≠ 2 → r ∣ 1 + q ^ v q → r ∣ n ∧ 2^(k+1) ∣ r-1) → a ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1+5^v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    ¬9161 ∣ v 5 → a % 4580=2290 → 2749 ∣ n → 5523481 ∣ n → (2749 ∈ S ∨ 11 ∈ S) →
    v 5523481 % 2 = 1 → v 2761741 % 2 = 1 → 83 ∈ S → 131 ∈ S → 127 ∣ n →
    (∀ p, (p = 83 ∨ p = 131) → (v 2761741).factorization p % 2 = 0 →
      ∃ q ∈ n.primeFactors, q ≠ 2761741 ∧ q % 3 = 1 ∧ Odd (v q) ∧
        Odd ((1+q^v q).factorization p) ∧ p ∣ 1+q^v q) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n _ _ hn S hS hc hbad h3 ha hs par hseed hcard hsource h20 h5 h41 h820
    h41source h5exp h13 h9161 h5low h4580 hd2749 hbig hsplit
  have xprime : Nat.Prime 5523481 := prime_5523481
  have yprime : Nat.Prime 2761741 := prime_2761741
  have hx := Nat.mem_primeFactors.mpr ⟨xprime,hbig,hn.2.ne'⟩
  have hA' := hA n hn S hS hc hbad h3 ha hs par hseed hcard hsource h20 h5 h41 h820
    h41source h5exp h13 h9161 h5low h4580 hd2749 hbig hsplit
  have hB' := hB n hn S hS hc hbad h3 ha hs par hseed hcard hsource h20 h5 h41 h820
    h41source h5exp h13 h9161 h5low h4580 hd2749 hbig hsplit
  by_cases ox : n.factorization 5523481 % 2 = 1
  · have ys := odd_edge hn hx ox (by decide : Nat.Coprime 2761741 2) (by decide)
    have hy := Nat.mem_primeFactors.mpr ⟨yprime,ys,hn.2.ne'⟩
    by_cases oy : n.factorization 2761741 % 2 = 1
    · have edge {p : ℕ} (cop : p.Coprime 2) (dv : p ∣ 1+2761741) : p ∣ n :=
        odd_edge hn hy oy cop dv
      have hd83 := edge (by decide : Nat.Coprime 83 2) (by decide)
      have hd131 := edge (by decide : Nat.Coprime 131 2) (by decide)
      have s83 := repeated_of_mod hn hS par (by decide : Nat.Prime 83) (by decide) (by decide) hd83
      have s131 := repeated_of_mod hn hS par (by decide : Nat.Prime 131) (by decide) (by decide) hd131
      apply (le_max_right A B).trans'
      apply hB' ox oy s83 s131 (edge (by decide : Nat.Coprime 127 2) (by decide))
      intro p hp ep
      have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
      have p2 : p ≠ 2 := by rcases hp with rfl|rfl <;> decide
      have p3 : p % 3 = 2 := by rcases hp with rfl|rfl <;> decide
      have pm : p ∈ n.primeFactors := by
        apply Nat.mem_primeFactors.mpr
        exact ⟨pp,by rcases hp with rfl|rfl <;> assumption,hn.2.ne'⟩
      have val := donor_val hp (Nat.odd_iff.mpr oy)
      have odd : Odd ((1+2761741^n.factorization 2761741).factorization p) := by
        rw [val]; exact odd_succ_of_even_mod ep
      obtain ⟨q,qm,qne,qval,qd⟩ := other_odd_source hn hy pp p2 (par p pm p3) odd
      have qe := exponent_odd pp (by rcases hp with rfl|rfl <;> decide) qd
      have qmod : q % 3 = 1 := by
        have not3 : ¬3∣q := fun h => h3 (h.trans (Nat.dvd_of_mem_primeFactors qm))
        exact one_mod_three not3 (par q qm) qe
      exact ⟨q,qm,qne,qmod,qe,qval,qd⟩
    · exact (hA' ⟨2761741,Or.inr ⟨rfl,ox⟩,even_case hn hS par (Or.inr rfl) hy oy⟩).trans
        (le_max_left A B)
  · exact (hA' ⟨5523481,Or.inl rfl,even_case hn hS par (Or.inl rfl) hx ox⟩).trans
      (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R3
