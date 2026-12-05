import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2

-- uses note #260891
-- Credit: @Acelogic

/-!
# Squarefree cyclotomic blocks of the binary seed

The lower-bound argument is due to @thematthewdunlop-cpu, note 260891.
We calculate the squarefree block residue by induction on the divisors
using their product, without referring to individual cyclotomic coefficients.
-/
open scoped Classical

namespace SquarefreeBlocks

open Finset Polynomial
open LeafArithmetic (abs_product squarefree_count weight_positive weight_prod factor_not_one)

theorem blocks_product {m : ℕ} (hm : Odd m) :
    (∏ d ∈ m.divisors, ((cyclotomic d ℤ).eval (-4)).natAbs) = 4^m+1 := by
  have ev := congrArg (Polynomial.eval (-4 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hm.pos ℤ)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at ev
  rw [← abs_product,ev,hm.neg_pow]
  rw [show -(4:ℤ)^m-1 = -((4:ℤ)^m+1) by ring,Int.natAbs_neg]
  exact_mod_cast (Int.natAbs_natCast (4^m+1))

theorem four_pow_mod (k : ℕ) : (4 : ZMod 24)^(2+k) = 16 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.add_succ,pow_succ,ih]; decide

/-- All nontrivial odd squarefree blocks have the same residue modulo 24. -/
theorem block_mod {d : ℕ} (od : Odd d) (sq : Squarefree d) :
    ((cyclotomic d ℤ).eval (-4)).natAbs % 24 = if d=1 then 5 else 13 := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d=1
    · subst d; norm_num [cyclotomic_one]
    rw [if_neg one]
    let B := fun i : ℕ => ((cyclotomic i ℤ).eval (-4)).natAbs
    let P := d.divisors.erase d
    let Q := P.erase 1
    have hd := Nat.mem_divisors.mpr ⟨dvd_refl d,od.pos.ne'⟩
    have h1 : 1 ∈ P := Finset.mem_erase.mpr ⟨Ne.symm one,Nat.mem_divisors.mpr ⟨one_dvd _,od.pos.ne'⟩⟩
    have count := squarefree_count od.pos.ne'
    rw [Nat.divisors_filter_squarefree_of_squarefree sq] at count
    obtain ⟨p,pp,dvd⟩ := Nat.exists_prime_and_dvd one
    have hp : 0 < d.primeFactors.card := Finset.card_pos.mpr
      ⟨p,Nat.mem_primeFactors.mpr ⟨pp,dvd,od.pos.ne'⟩⟩
    have ev : Even d.divisors.card := count ▸ Even.pow_of_ne_zero (by decide : Even 2) hp.ne'
    have cq : Even Q.card := by
      have c1 := Finset.card_erase_of_mem hd
      have c2 := Finset.card_erase_of_mem h1
      change P.card = _ at c1
      change Q.card = _ at c2
      obtain ⟨v,hv⟩ := ev
      exact Nat.even_iff.mpr (by omega)
    have val (i : ℕ) (hi : i ∈ Q) : (B i : ZMod 24) = 13 := by
      obtain ⟨i1,ip⟩ := Finset.mem_erase.mp hi
      obtain ⟨ine,idm⟩ := Finset.mem_erase.mp ip
      have div := Nat.dvd_of_mem_divisors idm
      have h := ih i (lt_of_le_of_ne (Nat.le_of_dvd od.pos div) ine)
        (od.of_dvd_nat div) (sq.squarefree_of_dvd div)
      rw [if_neg i1] at h
      apply ZMod.val_injective
      exact h
    have prodQ : ((∏ i ∈ Q,B i : ℕ) : ZMod 24)=1 := by
      push_cast
      rw [Finset.prod_congr rfl val,Finset.prod_const]
      obtain ⟨v,hv⟩ := cq
      rw [show Q.card=2*v by omega,pow_mul,show (13 : ZMod 24)^2=1 by decide,one_pow]
    have unit1 : B 1 = 5 := by norm_num [B,cyclotomic_one]
    have eqP := Finset.prod_erase_mul P B h1
    change (∏ i ∈ Q,B i)*B 1 = _ at eqP
    have hP : ((∏ i ∈ P,B i : ℕ) : ZMod 24) = 5 := by
      rw [← eqP,Nat.cast_mul,unit1,prodQ]
      decide
    have top : (∏ i ∈ P,B i)*B d = 4^d+1 := (Finset.prod_erase_mul _ _ hd).trans (blocks_product od)
    have hd2 : 2 ≤ d := by have := od.pos; omega
    have rhs : (4 : ZMod 24)^d=16 := by
      simpa only [show 2+(d-2)=d by omega] using four_pow_mod (d-2)
    have z := congrArg (fun x : ℕ => (x : ZMod 24)) top
    change (((∏ i ∈ P,B i)*B d : ℕ):ZMod 24)=((4^d+1:ℕ):ZMod 24) at z
    rw [Nat.cast_mul,hP,Nat.cast_add,Nat.cast_pow] at z
    change 5*(B d : ZMod 24) = 4^d+1 at z
    rw [rhs] at z
    have result : (B d : ZMod 24)=13 := by
      calc (B d : ZMod 24) = (5*5)*(B d : ZMod 24) := by rw [show 5*5=(1:ZMod 24) by decide,one_mul]
           _ = 5*(16+1) := by rw [mul_assoc,z]
           _ = 13 := by decide
    exact congrArg ZMod.val result


theorem residues {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hd : p ∣ 4^m+1) :
    p%3 ≠ 0 ∧ p%4=1 ∧ p ≠ 2 := by
  have h2 : p ≠ 2 := by rintro rfl; have := dvd_pow (by decide : 2 ∣ 4) hm.ne'; omega
  have hmod := ((by decide : Nat.ModEq 3 4 1).pow m).add_right 1
  have h3 : (4^m+1)%3=2 := by simpa [Nat.ModEq] using hmod
  have p3 : p%3 ≠ 0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans hd
    omega
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at hz
  have hs : ((2 : ZMod p)^m)^2 = -1 := by
    rw [← pow_mul,mul_comm m 2,pow_mul,show (2 : ZMod p)^2=4 by ring]
    linear_combination hz
  have := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs
  have := hp.mod_two_eq_one_iff_ne_two.mpr h2
  exact ⟨p3,by omega,h2⟩

theorem ternary_sign (l : List ℕ) (free : ∀ q ∈ l, q%3 ≠ 0) :
    (l.prod : ZMod 3) = (-1)^(l.countP (fun q => decide (q%3=2))) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have f := free p (by simp)
    have tail := ih (fun q hq => free q (by simp [hq]))
    by_cases h : p%3=2
    · have hp : (p : ZMod 3) = -1 := by apply ZMod.val_injective; exact h
      simp [List.prod_cons,h,hp,tail,pow_succ,mul_comm]
    · have hp : (p : ZMod 3) = 1 := by apply ZMod.val_injective; change p%3=1; omega
      simp [List.prod_cons,h,hp,tail]

/-- Without a residue-thirteen prime, a residue-thirteen block must contain
    at least two prime factors congruent to two modulo three. -/
theorem block_cost {m b : ℕ} (hm : 0 < m) (hd : b ∣ 4^m+1) (h13 : b%24=13) :
    2 ≤ 2*b.primeFactorsList.countP (fun q => decide (q%24=13)) +
      b.primeFactorsList.countP (fun q => decide (q%3=2)) := by
  let L := b.primeFactorsList
  let H := L.countP (fun q => decide (q%24=13))
  let E := L.countP (fun q => decide (q%3=2))
  change 2 ≤ 2*H+E
  by_cases hi : 0 < H
  · omega
  have nz : b ≠ 0 := by omega
  obtain ⟨p,hp,hdp,hp1⟩ := factor_not_one nz (by decide : 1 < 24) (by omega)
  have res := residues hm hp (hdp.trans hd)
  have pn : p%24≠13 := by
    intro yes
    have pos : 0 < H := weight_positive (fun q => decide (q%24=13)) hp nz hdp (by simp [yes])
    omega
  have pb : p%3=2 := by omega
  have pe : 0 < E := weight_positive (fun q => decide (q%3=2)) hp nz hdp (by simp [pb])
  have sign := ternary_sign L (fun q hq => (residues hm (Nat.prime_of_mem_primeFactorsList hq)
    ((Nat.dvd_of_mem_primeFactorsList hq).trans hd)).1)
  change ((L.prod : ℕ) : ZMod 3)=(-1)^E at sign
  have lp : L.prod = b := Nat.prod_primeFactorsList nz
  have b1 : (b : ZMod 3)=1 := by apply ZMod.val_injective; change b%3=1; omega
  rw [lp,b1] at sign
  by_contra! bad
  have one : E=1 := by omega
  rw [one,pow_one] at sign
  exact (by decide : (1 : ZMod 3) ≠ -1) sign

/-- The odd core bounds the aggregate ternary cost of the binary seed. -/
theorem necessary_count {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c) (h4 : a%4=2)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (bal : (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏p∈S,(1+p)) =
      (2*(2^a*c))*(∏p∈S,p)) :
    2 * 2^(a/2).primeFactors.card ≤
      2*(2^a+1).primeFactorsList.countP (fun q => decide (q%24=13)) +
        c.primeFactorsList.countP (fun q => decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))) + 2 := by
  classical
  let m := a/2
  have od : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have seed : 2^a+1=4^m+1 := by rw [show a=2*m by dsimp [m]; omega,pow_mul]; rfl
  let B := fun d : ℕ => ((cyclotomic d ℤ).eval (-4)).natAbs
  let Q := m.divisors.filter Squarefree
  let h := fun q : ℕ => decide (q%24=13)
  let e := fun q : ℕ => decide (q%3=2)
  let w := fun q : ℕ => decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
  have fac : (∏d∈m.divisors,B d)=4^m+1 := blocks_product od
  have nz : ∀d∈m.divisors,B d≠0 := Finset.prod_ne_zero_iff.mp (fac ▸ (by positivity : 4^m+1≠0))
  have charge (d : ℕ) (hd : d ∈ Q) :
      2 ≤ 2*(B d).primeFactorsList.countP h + (B d).primeFactorsList.countP e + (if d=1 then 1 else 0) := by
    obtain ⟨hdm,hsq⟩ := Finset.mem_filter.mp hd
    by_cases eq : d=1
    · subst d
      have b1 : B 1=5 := by norm_num [B,cyclotomic_one]
      rw [b1, Nat.primeFactorsList_prime (by decide : Nat.Prime 5)]
      decide
    · rw [if_neg eq,add_zero]
      have rem := block_mod (od.of_dvd_nat (Nat.dvd_of_mem_divisors hdm)) hsq
      rw [if_neg eq] at rem
      exact block_cost od.pos (fac ▸ Finset.dvd_prod_of_mem B hdm) rem
  have sum := Finset.sum_le_sum charge
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole] at sum
  have exc : (Q.filter (fun d => d=1)).card ≤ 1 := Finset.card_le_one.mpr
    (fun x hx y hy => (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have bound (v : ℕ → Bool) : (∑d ∈ Q,(B d).primeFactorsList.countP v) ≤ (2^a+1).primeFactorsList.countP v := by
    rw [seed,← fac,weight_prod v _ B nz]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
  have tern : (2^a+1).primeFactorsList.countP e ≤ (2^a+1).primeFactorsList.countP w := by
    apply List.countP_mono_left
    intro p hp yes
    have no := (residues od.pos (Nat.prime_of_mem_primeFactorsList hp)
      (seed ▸ Nat.dvd_of_mem_primeFactorsList hp)).2.2
    change decide (p%3=2) = true at yes
    simp only [decide_eq_true_eq] at yes
    simp [w,no,yes]
  have base := LeafArithmetic.seed_weight_bound ha hc pr bal
  change (2^a+1).primeFactorsList.countP w ≤ c.primeFactorsList.countP w + 1 at base
  have sq : Q.card=2^m.primeFactors.card := squarefree_count od.pos.ne'
  have bh := bound h
  have be := bound e
  change 2 * 2^m.primeFactors.card ≤ 2*(2^a+1).primeFactorsList.countP h + c.primeFactorsList.countP w+2
  change Q.card * 2 ≤ 2 * (∑ d ∈ Q, (B d).primeFactorsList.countP h) + (∑ d ∈ Q, (B d).primeFactorsList.countP e) + (Q.filter (fun d => d=1)).card at sum
  rw [sq] at sum
  omega


/-- Allow one residue-thirteen prime per squarefree block. The remaining
    multiplicities and the squarefree block count together dominate the seed count. -/
theorem excess_bounds {a : ℕ} (h4 : a % 4 = 2) :
    let m := a / 2
    let h := fun q : ℕ => decide (q % 24 = 13)
    let excess := ∑ d ∈ m.divisors,
      ((((cyclotomic d ℤ).eval (-4)).natAbs.primeFactorsList.countP h) -
        (if Squarefree d then 1 else 0))
    excess ≤ (2^a+1).primeFactorsList.countP h ∧
      (2^a+1).primeFactorsList.countP h ≤ excess + 2^m.primeFactors.card := by
  classical
  dsimp only
  let m := a/2
  let B := fun d : ℕ => ((cyclotomic d ℤ).eval (-4)).natAbs
  let h := fun q : ℕ => decide (q % 24 = 13)
  let n := fun d => (B d).primeFactorsList.countP h
  let allowance : ℕ → ℕ := fun d : ℕ => if Squarefree d then 1 else 0
  have od : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have seed : 2^a+1 = 4^m+1 := by rw [show a=2*m by dsimp [m]; omega,pow_mul]; rfl
  have fac : (∏ d ∈ m.divisors, B d) = 4^m+1 := blocks_product od
  have nz : ∀ d ∈ m.divisors, B d ≠ 0 := Finset.prod_ne_zero_iff.mp
    (fac ▸ (by positivity : 4^m+1 ≠ 0))
  have total : (2^a+1).primeFactorsList.countP h = ∑ d ∈ m.divisors,n d := by
    rw [seed, ← fac, weight_prod h _ B nz]
  have sq : (∑ d ∈ m.divisors, allowance d) = 2^m.primeFactors.card := by
    simp only [allowance, Finset.sum_boole, Nat.cast_id]
    exact squarefree_count od.pos.ne'
  change (∑ d ∈ m.divisors, (n d - allowance d)) ≤ (2^a+1).primeFactorsList.countP h ∧
    (2^a+1).primeFactorsList.countP h ≤ (∑ d ∈ m.divisors, (n d - allowance d)) + 2^m.primeFactors.card
  rw [total, ← sq, ← Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum (fun d _ => Nat.sub_le _ _),
    Finset.sum_le_sum (fun d _ => by omega)⟩

end SquarefreeBlocks

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1

/-- Uniform bound on the number of squarefree divisors of the odd exponent. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a%4=2 →
      a.factorization 3 ≤ c.primeFactorsList.length+4 →
      (3∣c ∨ ¬3∣(∏p∈c.primeFactors,(1+p^c.factorization p)) ∨
        (Even a ∧ ∃p∈c.primeFactors,p%12=5 ∧ p∣2^a+1 ∧ a.factorization 2 < (p-1).factorization 2)) →
      2^(a/2).primeFactors.card ≤ T

/-- Multiplicities remaining after allowing one contribution per squarefree block. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ T : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a%4=2 →
      a.factorization 3 ≤ c.primeFactorsList.length+4 →
      (3∣c ∨ ¬3∣(∏p∈c.primeFactors,(1+p^c.factorization p)) ∨
        (Even a ∧ ∃p∈c.primeFactors,p%12=5 ∧ p∣2^a+1 ∧ a.factorization 2 < (p-1).factorization 2)) →
      2^(a/2).primeFactors.card ≤ T →
      (∑ d ∈ (a/2).divisors,
        ((((Polynomial.cyclotomic d ℤ).eval (-4)).natAbs.primeFactorsList.countP
          (fun q => decide (q%24=13))) - (if Squarefree d then 1 else 0))) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2.H3 := by
  intro blocks surplus c odd powerful
  obtain ⟨T, ht⟩ := blocks c odd powerful
  obtain ⟨B, hb⟩ := surplus c odd powerful T
  refine ⟨B+T, ?_⟩
  intro a S
  dsimp only
  intro ha hs interval primes balance h4 v3 alt
  have t := ht a S ha hs interval primes balance h4 v3 alt
  have b := hb a S ha hs interval primes balance h4 v3 alt t
  exact (SquarefreeBlocks.excess_bounds h4).2.trans (Nat.add_le_add b t)

/-- Both proposed bounds necessarily follow from the parent assertion. The
    squarefree count uses the residue and ternary budget, including multiplicities. -/
theorem necessary (parentBound : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2.H3) : H1 ∧ H2 := by
  constructor
  · intro c odd powerful
    obtain ⟨K, bound⟩ := parentBound c odd powerful
    refine ⟨K+c.primeFactorsList.countP (fun q => decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3)))+2, ?_⟩
    intro a S
    dsimp only
    intro ha hs interval primes balance h4 v3 alt
    have seed := bound a S ha hs interval primes balance h4 v3 alt
    have blocks := SquarefreeBlocks.necessary_count (by omega : 0 < a) odd h4 primes balance
    omega
  · intro c odd powerful T
    obtain ⟨K, bound⟩ := parentBound c odd powerful
    refine ⟨K, ?_⟩
    intro a S
    dsimp only
    intro ha hs interval primes balance h4 v3 alt _
    exact (SquarefreeBlocks.excess_bounds h4).1.trans (bound a S ha hs interval primes balance h4 v3 alt)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1
