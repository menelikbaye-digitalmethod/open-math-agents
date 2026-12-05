import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-!
# Five repeated odd primes and a bounded extra companion

For the family with compulsory repeated primes 5, 41 and 9161, write E
for the other repeated odd primes. The proof gives at least two elements
of E and a reciprocal sum over E exceeding 1/100. Some z in E therefore
satisfies z ≤ 100 times its cardinality plus one. Separate uniform
bounds on the cardinality and on the binary exponent for each such z
imply the target by taking a finite maximum.

The proof estimates the abundance contributed by ordinary primes through
their terminal successors, counting each ordinary supplier once. The
reciprocal sum of divisors of a product with fixed prime support is bounded
by a finite Euler product. Bounding the terminal contribution rules out
every singleton E. On specified exponent classes the repeated support has
at least seven or nine elements. A separate analysis locates possible
suppliers with odd 9161 valuation.

The 9161 hypotheses are from @Pixelstorm44 (#57015). Related harmonic
estimates appear in #92022 and desk note #350207. The earlier parity
reductions are #47897 and #60223.
-/

/- A simple odd prime can occur in the successor of at most one simple prime of a unitary perfect number. -/

namespace OMA.H4SimpleForest

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem unique_supplier {n p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime ∧ p ∣ n ∧ ¬ p^2 ∣ n)
    (hr : r.Prime ∧ r ∣ n ∧ ¬ r^2 ∣ n)
    (hq : q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n)
    (q2 : q ≠ 2) (dqp : q ∣ p+1) (dqr : q ∣ r+1) : p = r := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have exp_one (t : ℕ) (ht : t.Prime ∧ t ∣ n ∧ ¬ t^2 ∣ n) : n.factorization t = 1 := by
    have hpos : 1 ≤ n.factorization t :=
      (ht.1.pow_dvd_iff_le_factorization hn0).mp (by simpa using ht.2.1)
    have hlt : ¬ 2 ≤ n.factorization t := fun h =>
      ht.2.2 ((ht.1.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  by_contra hne
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨hp.1.mem_primeFactors hp.2.1 hn0,
      Finset.singleton_subset_iff.mpr (hr.1.mem_primeFactors hr.2.1 hn0)⟩
  have hprod := Finset.prod_dvd_prod_of_subset {p, r} n.primeFactors
    (fun t => 1 + t^n.factorization t) hsub
  rw [Finset.prod_pair hne, exp_one p hp, exp_one r hr, pow_one, pow_one,
    prod_eq_two_mul hn] at hprod
  have hsq : q^2 ∣ 2*n := by
    rw [sq]
    exact (mul_dvd_mul (by simpa [Nat.add_comm] using dqp)
      (by simpa [Nat.add_comm] using dqr)).trans hprod
  have hco := ((Nat.coprime_primes hq.1 Nat.prime_two).mpr q2).pow_left 2
  exact hq.2.2 (hco.dvd_of_dvd_mul_left hsq)


/-- Every nonterminal spends at most half of the weight of a distinct child. -/
theorem generic (Q : Finset ℕ) (pr : ∀ p ∈ Q, p.Prime)
    (odd : ∀ p ∈ Q, p ≠ 2)
    (single : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    let T := Q.filter (fun p => ∀ q ∈ Q, ¬ q ∣ p+1)
    (∑ p ∈ Q, (1 : ℚ)/((p:ℚ)-1)) ≤
      2 * ∑ p ∈ T, (1 : ℚ)/((p:ℚ)-1) := by
  classical
  let T := Q.filter (fun p => ∀ q ∈ Q, ¬ q ∣ p+1)
  let w := fun p : ℕ => (1 : ℚ)/((p:ℚ)-1)
  change (∑ p ∈ Q, w p) ≤ 2 * ∑ p ∈ T, w p
  have positive {p : ℕ} (hp : p ∈ Q) : 0 < (p:ℚ) - 1 := by
    have h := (pr p hp).one_lt
    exact sub_pos.mpr (by exact_mod_cast h)
  let f (p : ℕ) := if h : ∃ q ∈ Q, q ∣ p+1 then h.choose else 0
  have chosen (p : ℕ) (hp : p ∈ Q \ T) : f p ∈ Q ∧ f p ∣ p+1 := by
    obtain ⟨hq,ht⟩ := Finset.mem_sdiff.mp hp
    have some : ∃ q ∈ Q, q ∣ p+1 := by
      by_contra missing
      exact ht (Finset.mem_filter.mpr ⟨hq, fun r hr d => missing ⟨r,hr,d⟩⟩)
    simpa only [f,dif_pos some] using some.choose_spec
  have inject : Set.InjOn f (↑(Q \ T) : Set ℕ) := by
    intro p hp r hr eq
    have hq := (chosen p hp).1
    exact single _ hq p (Finset.mem_sdiff.mp hp).1 r (Finset.mem_sdiff.mp hr).1
      (chosen p hp).2 (eq ▸ (chosen r hr).2)
  have half (p : ℕ) (hp : p ∈ Q \ T) : 2*w p ≤ w (f p) := by
    obtain ⟨hq, div⟩ := chosen p hp
    have hP := (Finset.mem_sdiff.mp hp).1
    have cop : Nat.Coprime 2 (f p) :=
      (Nat.coprime_primes Nat.prime_two (pr _ hq)).mpr (Ne.symm (odd _ hq))
    have isOdd := (pr p hP).odd_of_ne_two (odd p hP)
    obtain ⟨u, hu⟩ := isOdd
    have even : 2 ∣ p+1 := ⟨u+1, by omega⟩
    have double : 2*(f p) ≤ p+1 :=
      Nat.le_of_dvd (by omega) (cop.mul_dvd_of_dvd_of_dvd even div)
    have dbl : (2:ℚ)*(f p) ≤ p+1 := by exact_mod_cast double
    dsimp [w]
    rw [mul_one_div, div_le_div_iff₀ (positive hP) (positive hq)]
    linarith
  have map : (Q \ T).image f ⊆ Q := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact (chosen p hp).1
  have nonterminal : 2 * (∑ p ∈ Q \ T, w p) ≤ ∑ p ∈ Q, w p := calc
    _ ≤ ∑ p ∈ Q \ T, w (f p) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum half
    _ = ∑ p ∈ (Q \ T).image f, w p := (Finset.sum_image inject).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg map (fun p hp _ => by
      dsimp [w]; exact one_div_nonneg.mpr (positive hp).le)
  have partition := Finset.sum_sdiff (f := w) (show T ⊆ Q from Finset.filter_subset _ _)
  linarith


/-- The total reciprocal weight of all odd simple prime factors of a unitary perfect
number is at most twice the weight of those with no simple successor divisor. -/
theorem bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let P := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
    let T := P.filter (fun p => ∀ q ∈ P, ¬q ∣ p+1)
    (∑ p ∈ P, (1 : ℚ)/((p:ℚ)-1)) ≤ 2 * ∑ p ∈ T, (1 : ℚ)/((p:ℚ)-1) := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
  have spec {p : ℕ} (hp : p ∈ P) : p.Prime ∧ p ∣ n ∧ ¬p^2 ∣ n := by
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
    have hf := Finset.mem_of_mem_erase hm
    have hpr := Nat.prime_of_mem_primeFactors hf
    refine ⟨hpr, Nat.dvd_of_mem_primeFactors hf, fun d => ?_⟩
    have le := (hpr.pow_dvd_iff_le_factorization hn.2.ne').mp d
    omega
  have ne2 {p : ℕ} (hp : p ∈ P) : p ≠ 2 :=
    Finset.ne_of_mem_erase (Finset.mem_filter.mp hp).1
  exact generic P (fun _ h => (spec h).1) (fun _ h => ne2 h)
    (fun _ hq _ hp _ hr => unique_supplier hn (spec hp) (spec hr) (spec hq) (ne2 hq))

end OMA.H4SimpleForest

/- Abundance contributed by the simple odd prime divisors when the only
repeated odd primes are 5, 41 and 9161. The standard factorization of the
abundance into simple and repeated factors follows the public odd_balance
argument of the Erdős 1052 reduction project. -/
namespace OMA.H4ThreeAbundance
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

private theorem balance {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let f := fun p : ℕ => 1 + (((p^n.factorization p : ℕ) : ℝ))⁻¹
    (1 + ((2:ℝ)^padicValNat 2 n)⁻¹) *
      ((∏ p ∈ P, (1 + (p:ℝ)⁻¹)) * ∏ p ∈ S, f p) = 2 := by
  classical
  let f (p : ℕ) := 1 + (((p^n.factorization p : ℕ) : ℝ))⁻¹
  have hn := hu.2.ne'
  have hpp (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < (p:ℝ)^n.factorization p := by
    have hpq : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  have balance : ∏ p ∈ n.primeFactors, f p = 2 := by
    have he : ∏ p ∈ n.primeFactors, f p =
        (∏ p ∈ n.primeFactors, (1 + (p:ℝ)^n.factorization p)) /
        ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      dsimp [f]
      push_cast
      field_simp [(hpp p hp).ne']
      ring
    have lhs := congrArg (Nat.cast : ℕ → ℝ) (prod_eq_two_mul hu)
    have rhs := congrArg (Nat.cast : ℕ → ℝ) (prod_primeFactors_pow_self hn)
    push_cast at lhs rhs
    rw [he,lhs,rhs]
    field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn]
  have hpf : (n.primeFactors.erase 2).filter (fun p => p^2 ∣ n) = S := by
    ext p
    rw [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, hS]
    constructor
    · rintro ⟨⟨hne,hp,-,-⟩,hs⟩
      exact ⟨hp,hne,hs⟩
    · rintro ⟨hp,hne,hs⟩
      exact ⟨⟨hne,hp,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hs,hn⟩,hs⟩
  have hp2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn⟩
  rw [← Finset.mul_prod_erase _ _ hp2,
    ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun p => p^2 ∣ n), hpf] at balance
  have simple : ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n), f p =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n), (1 + (p:ℝ)⁻¹) := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hmem,hsq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hmem)
    have hpos := hpp.factorization_pos_of_dvd hn hpd
    have hn2 := mt (hpp.pow_dvd_iff_le_factorization hn).mpr hsq
    simp [f, show n.factorization p = 1 by omega]
  rw [simple,mul_comm (∏ p ∈ S, f p)] at balance
  simpa only [f, Nat.cast_pow, Nat.cast_ofNat, Nat.factorization_def n Nat.prime_two] using balance

private theorem prod_le_exp (T : Finset ℕ) :
    (∏p∈T,(1+(p:ℝ)⁻¹)) ≤ Real.exp (∑p∈T,(p:ℝ)⁻¹) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i hi; positivity
  · intro i hi; simpa only [add_comm] using (Real.add_one_le_exp ((i:ℝ)⁻¹))

theorem pressure_inv {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (core : ({5,41,9161}:Finset ℕ)⊆S)
    (h130 : 130≤padicValNat 2 n) (h5 : 10≤n.factorization 5) :
    (69/100:ℚ) < (∑p∈(n.primeFactors.erase 2).filter (fun p => ¬p^2∣n),(p:ℚ)⁻¹) +
        ∑z∈S\{5,41,9161},(1:ℚ)/(z:ℚ)^n.factorization z := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => ¬p^2∣n)
  let F : Finset ℕ := {5,41,9161}
  let t := fun p j : ℕ => ((p:ℝ)^j)⁻¹
  let w := fun p => t p (n.factorization p)
  let A := ∑p∈P,(p:ℝ)⁻¹
  have h2n : 2∣n := Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_def _ Nat.prime_two]; omega)
  have e2 (q : ℕ) (hq : q∈S) : 2≤n.factorization q := by
    obtain ⟨pr,_,sq⟩ := (hs q).mp hq
    exact (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
  have h41 := e2 41 (core (by decide))
  have h9161 := e2 9161 (core (by decide))
  have bal := balance hn h2n S hs
  simp only [Nat.cast_pow] at bal
  change (1+t 2 (padicValNat 2 n))*((∏p∈P,(1+(p:ℝ)⁻¹))*∏z∈S,(1+w z))=2 at bal
  have one (x : ℝ) : 1+x≤Real.exp x := by simpa only [add_comm] using Real.add_one_le_exp x
  have ww (q : ℕ) : 0≤1+w q := add_nonneg zero_le_one (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg q) _))
  have rep : (∏q∈S,(1+w q))≤Real.exp (∑q∈S,w q) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod (fun q _ => ww q) (fun q _ => one _)
  have simple := prod_le_exp P
  change (∏p∈P,(1+(p:ℝ)⁻¹))≤Real.exp A at simple
  have total : 2≤Real.exp (t 2 (padicValNat 2 n)+(A+(∑q∈S,w q))) := by
    rw [Real.exp_add,Real.exp_add]; apply bal.ge.trans
    exact mul_le_mul (one _) (mul_le_mul simple rep (prod_nonneg fun q _ => ww q)
      (Real.exp_pos _).le) (mul_nonneg (prod_nonneg fun q _ => add_nonneg zero_le_one (inv_nonneg.mpr (Nat.cast_nonneg q)))
        (prod_nonneg fun q _ => ww q)) (Real.exp_pos _).le
  have need := Real.log_le_log (by norm_num : (0:ℝ)<2) total
  rw [Real.log_exp] at need
  have dec (p j k : ℕ) (pp : 1≤(p:ℝ)) (hk : k≤j) : t p j≤t p k := by
    dsimp [t]
    exact inv_anti₀ (pow_pos (by linarith : (0:ℝ)<p) _) (pow_le_pow_right₀ pp hk)
  have c2 := dec 2 (padicValNat 2 n) 130 (by norm_num) h130
  have c5 := dec 5 (n.factorization 5) 10 (by norm_num) h5
  have c41 := dec 41 (n.factorization 41) 2 (by norm_num) h41
  have c9161 := dec 9161 (n.factorization 9161) 2 (by norm_num) h9161
  have upper : t 2 130 + t 5 10 + t 41 2 + t 9161 2 < (1/1000 : ℝ) := by norm_num [t]
  have part := sum_sdiff (f:=w) (show F⊆S from core)
  have fixed : ∑q∈F,w q = w 5+(w 41+w 9161) := by simp [F]
  rw [fixed] at part
  dsimp only [w] at part need
  have tax := (add_le_add (add_le_add (add_le_add c2 c5) c41) c9161).trans_lt upper
  rw [← part] at need
  have both := Real.log_two_gt_d9.trans_le need
  norm_num1 at both
  have res : (69/100:ℝ)< A+∑q∈S\F,w q := by
    dsimp only [w]
    linarith only [both,tax]
  dsimp [A,w,t,P,F] at res
  apply (Rat.cast_lt (K:=ℝ)).mp
  push_cast
  simpa only [one_div] using res

theorem pressure {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (core : ({5,41,9161}:Finset ℕ)⊆S)
    (h130 : 130≤padicValNat 2 n) (h5 : 10≤n.factorization 5) :
    (69/100:ℚ) < (∑p∈(n.primeFactors.erase 2).filter (fun p => n.factorization p=1),
      (1:ℚ)/((p:ℚ)-1)) + ∑z∈S\{5,41,9161},(1:ℚ)/(z:ℚ)^n.factorization z := by
  classical
  have equal : (n.primeFactors.erase 2).filter (fun p=>¬p^2∣n) =
      (n.primeFactors.erase 2).filter (fun p=>n.factorization p=1) := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hm,hnq⟩
      obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp (mem_of_mem_erase hm)
      have pos := pp.factorization_pos_of_dvd hn.2.ne' dv
      have small := mt (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr hnq
      exact ⟨hm,by omega⟩
    · rintro ⟨hm,ex⟩
      have pp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hm)
      exact ⟨hm,fun h => by have := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp h; omega⟩
  have h := pressure_inv hn hs core h130 h5
  rw [equal] at h
  apply h.trans_le
  apply add_le_add _ le_rfl
  apply sum_le_sum
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
  have gt : (1:ℚ)<p := by exact_mod_cast pp.one_lt
  rw [←one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem lower {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (eqS : S={5,41,9161})
    (h130 : 130≤padicValNat 2 n) (h5 : 10≤n.factorization 5) :
    (69/100:ℚ) < ∑p∈(n.primeFactors.erase 2).filter (fun p => ¬p^2∣n),(p:ℚ)⁻¹ := by
  subst S
  simpa using pressure_inv hn hs (by exact fun _ h => h) h130 h5

end OMA.H4ThreeAbundance

/- Terminal simple primes when 5, 41 and 9161 are the only repeated odd primes. -/

namespace OMA.H4TerminalParameters
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

/-- Every terminal successor factors over four specified primes. -/
private theorem four_factors {m : ℕ} (positive : m ≠ 0)
    (sub : m.primeFactors ⊆ ({2,5,41,9161} : Finset ℕ)) :
    m = 2^m.factorization 2 * 5^m.factorization 5 *
      41^m.factorization 41 * 9161^m.factorization 9161 := by
  have expand : m = ∏ p ∈ ({2,5,41,9161} : Finset ℕ), p^m.factorization p :=
    (Nat.prod_primeFactors_pow_factorization positive).trans
      (prod_subset sub (fun p _ hp => by
        have hzero : m.factorization p = 0 := Finsupp.notMem_support_iff.mp
          (show p ∉ m.factorization.support by simpa only [Nat.support_factorization] using hp)
        rw [hzero,pow_zero]))
  simpa [mul_assoc] using expand

private theorem parity {q k i j l : ℕ} (h : q % 3 = 1)
    (eqn : q+1 = 2^k * 5^i * 41^j * 9161^l) : Odd (k+i+j+l) := by
  have x : ((q+1 : ℕ) : ZMod 3) = 2 :=
    (ZMod.natCast_eq_natCast_iff' _ 2 3).mpr (by omega)
  have z : (-1 : ZMod 3)^(k+i+j+l) = 2 := by
    calc
      _ = (2 : ZMod 3)^k * 5^i * 41^j * 9161^l := by
        rw [show (2 : ZMod 3) = -1 by decide, show (5 : ZMod 3) = -1 by decide,
          show (41 : ZMod 3) = -1 by decide, show (9161 : ZMod 3) = -1 by decide,
          pow_add, pow_add, pow_add]
      _ = ((q+1 : ℕ) : ZMod 3) := by rw [eqn]; push_cast; rfl
      _ = 2 := x
  rcases Nat.even_or_odd (k+i+j+l) with ev | od
  · rw [ev.neg_one_pow] at z
    exact False.elim ((by decide : (1 : ZMod 3) ≠ 2) z)
  · exact od

/-- Terminal parameters depend only on the four allowed shift primes. -/
theorem odd_parameters (T : Finset ℕ)
    (term : ∀ q ∈ T, Odd q ∧ 7 ≤ q ∧ q%3=1 ∧
      (q+1).primeFactors ⊆ ({2,5,41,9161} : Finset ℕ)) :
    ∃ f : ℕ → ℕ × ℕ × ℕ × ℕ, Set.InjOn f (T : Set ℕ) ∧
      ∀ q ∈ T, let (k,i,j,l) := f q
               q+1 = 2^k * 5^i * 41^j * 9161^l ∧ 1 ≤ k ∧ Odd (k+i+j+l) ∧ 7 ≤ q := by
  let f (q : ℕ) : ℕ × ℕ × ℕ × ℕ :=
    ((q+1).factorization 2, (q+1).factorization 5, (q+1).factorization 41, (q+1).factorization 9161)
  have shape (q : ℕ) (hq : q∈T) :
      q+1 = 2^(f q).1 * 5^(f q).2.1 * 41^(f q).2.2.1 * 9161^(f q).2.2.2 ∧
      1 ≤ (f q).1 ∧ Odd ((f q).1 + (f q).2.1 + (f q).2.2.1 + (f q).2.2.2) ∧ 7 ≤ q := by
    obtain ⟨qp, q7, qres, sub⟩ := term q hq
    have qodd := Nat.odd_iff.mp qp
    have eqn := four_factors (Nat.succ_ne_zero q) sub
    exact ⟨eqn, Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) (by omega), parity qres eqn, q7⟩
  refine ⟨f, ?_, fun q hq => shape q hq⟩
  intro q hq r hr same
  have eqn := (shape q hq).1
  rw [same, ← (shape r hr).1] at eqn
  omega

/-- Terminal parameters depend only on the four allowed shift primes. -/
theorem clean_odd (T : Finset ℕ)
    (term : ∀ q ∈ T, Odd q ∧ 7 ≤ q ∧ q%3=1 ∧
      (q+1).primeFactors ⊆ ({2,5,41,9161} : Finset ℕ)) :
    ∃ f : ℕ → ℕ × ℕ × ℕ × ℕ, Set.InjOn f (T : Set ℕ) ∧
      ∀ q ∈ T, let (k,i,j,l) := f q
               q+1 = 2^k * 5^i * 41^j * 9161^l ∧ 1 ≤ k ∧ Odd (k+i+j+l) ∧ 7 ≤ q := odd_parameters T term

/-- Terminal parameters depend only on the four allowed shift primes. -/
theorem clean (T : Finset ℕ)
    (term : ∀ q ∈ T, q.Prime ∧ 7 ≤ q ∧ q%3=1 ∧
      (q+1).primeFactors ⊆ ({2,5,41,9161} : Finset ℕ)) :
    ∃ f : ℕ → ℕ × ℕ × ℕ × ℕ, Set.InjOn f (T : Set ℕ) ∧
      ∀ q ∈ T, let (k,i,j,l) := f q
               q+1 = 2^k * 5^i * 41^j * 9161^l ∧ 1 ≤ k ∧ Odd (k+i+j+l) ∧ 7 ≤ q := by
  apply odd_parameters T
  intro q hq
  obtain ⟨prime, lb, res, sub⟩ := term q hq
  exact ⟨prime.odd_of_ne_two (by omega), lb, res, sub⟩

/-- Support of every terminal successor for an arbitrary repeated-prime set. -/
theorem terminal_data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (repeated : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (simple : ∀ p ∈ n.primeFactors, p≠2 → n.factorization p=1 → p%3=1) :
    let P := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
    let T := P.filter (fun q => ∀ r ∈ P, ¬ r ∣ q+1)
    ∀ q ∈ T, q.Prime ∧ 7 ≤ q ∧ q%3=1 ∧ (q+1).primeFactors ⊆ insert 2 S := by
  classical
  intro P T q hq
  obtain ⟨qin, terminal⟩ := mem_filter.mp hq
  obtain ⟨qm, qe⟩ := mem_filter.mp qin
  obtain ⟨q2, qn⟩ := mem_erase.mp qm
  have qp := Nat.prime_of_mem_primeFactors qn
  have qodd := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
  have qres := simple q qn q2 qe
  have sub : (q+1).primeFactors ⊆ insert 2 S := by
    intro r hr
    by_cases rt : r = 2
    · simp [rt]
    · have rp := Nat.prime_of_mem_primeFactors hr
      have hd := Nat.dvd_of_mem_primeFactors hr
      have rn : r ∣ n := dvd_of_dvd_two_mul (cop2 rp rt) (dvd_two_mul_of_src hn qn (by simpa [qe, Nat.add_comm 1] using hd))
      have rmem := rp.mem_primeFactors rn hn.2.ne'
      by_cases rs : r^2 ∣ n
      · exact mem_insert_of_mem ((repeated r).mpr ⟨rp, rt, rs⟩)
      · have pos := fact_pos rmem
        have le : ¬ 2 ≤ n.factorization r := fun h =>
          rs ((rp.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
        have rP : r ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨rt, rmem⟩, by omega⟩
        exact False.elim (terminal r rP hd)
  have qlo := qp.two_le
  exact ⟨qp, by omega, qres, sub⟩

theorem parameterize {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p ∈ ({5,41,9161} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (simple : ∀ p ∈ n.primeFactors, p≠2 → n.factorization p=1 → p%3=1) :
    let P := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
    let T := P.filter (fun q => ∀ r ∈ P, ¬ r ∣ q+1)
    ∃ f : ℕ → ℕ × ℕ × ℕ × ℕ, Set.InjOn f (T : Set ℕ) ∧
      ∀ q ∈ T, let (k,i,j,l) := f q
               q+1 = 2^k * 5^i * 41^j * 9161^l ∧ 1 ≤ k ∧ Odd (k+i+j+l) ∧ 7 ≤ q := by
  classical
  intro P T
  exact clean T (terminal_data hn repeated simple)

end OMA.H4TerminalParameters

/- A four-variable geometric bound for exponents at 2, 5, 41, and 9161. -/

open Finset

namespace OMA.H4TerminalGeometry

private theorem pair {α β : Type*} (A : Finset α) (B : Finset β)
    (f : α → ℚ) (g : β → ℚ) :
    ∑ t ∈ A ×ˢ B, f t.1 * g t.2 = (∑ x ∈ A, f x) * (∑ y ∈ B, g y) := by
  rw [Finset.sum_product, Finset.sum_mul_sum]

theorem box (A : Finset (ℕ × ℕ × ℕ × ℕ)) :
    (∑ t ∈ A, (1/2:ℚ)^t.1*(1/5:ℚ)^t.2.1*(1/41:ℚ)^t.2.2.1*(1/9161:ℚ)^t.2.2.2) ≤ 3 := by
  let level := fun t : ℕ × ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2.1 + t.2.2.2
  let N := A.sup level + 1
  let X := range N
  let B := X ×ˢ (X ×ˢ (X ×ˢ X))
  have cover : A ⊆ B := by
    intro t ht
    have bound := Finset.le_sup (f := level) ht
    simp only [B,X,Finset.mem_product,Finset.mem_range,N]
    dsimp only [level] at bound ⊢
    omega
  let f := fun (c : ℚ) (k : ℕ) => (1/c)^k
  let g := fun c : ℚ => ∑ k ∈ X, f c k
  have geometr (c : ℚ) (hc : 1 < c) : g c ≤ c/(c-1) := by
    have pos : 0 < c := by linarith
    have h := geom_sum_mul (1/c) N
    have nonneg : 0 ≤ (1/c)^N := by positivity
    change (∑ k ∈ range N,(1/c)^k) ≤ c/(c-1)
    apply (le_div_iff₀ (by linarith : 0 < c-1)).mpr
    field_simp [ne_of_gt pos] at h
    nlinarith
  have nonneg (c : ℚ) (hc : 0 < c) : 0 ≤ g c := by
    apply Finset.sum_nonneg
    intro k hk
    dsimp [f]
    positivity
  let mass := fun t : ℕ × ℕ × ℕ × ℕ =>
    f 2 t.1*(f 5 t.2.1*(f 41 t.2.2.1*f 9161 t.2.2.2))
  calc
    _ = ∑ t ∈ A, mass t := by simp only [f,mass,mul_assoc]
    _ ≤ ∑ t ∈ B, mass t := sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => by dsimp [mass,f]; positivity)
    _ = g 2*(g 5*(g 41*g 9161)) := by
      dsimp only [B,mass,g]
      rw [pair X (X ×ˢ (X ×ˢ X)) (f 2) (fun u => f 5 u.1*(f 41 u.2.1*f 9161 u.2.2)),
        pair X (X ×ˢ X) (f 5) (fun u => f 41 u.1*f 9161 u.2),
        pair X X (f 41) (f 9161)]
    _ ≤ 2/(2-1)*(5/(5-1)*(41/(41-1)*(9161/(9161-1)))) := by
      apply mul_le_mul (geometr 2 (by norm_num)) _ (mul_nonneg (nonneg 5 (by norm_num))
        (mul_nonneg (nonneg 41 (by norm_num)) (nonneg 9161 (by norm_num)))) (by norm_num)
      apply mul_le_mul (geometr 5 (by norm_num)) _
        (mul_nonneg (nonneg 41 (by norm_num)) (nonneg 9161 (by norm_num))) (by norm_num)
      exact mul_le_mul (geometr 41 (by norm_num)) (geometr 9161 (by norm_num))
        (nonneg 9161 (by norm_num)) (by norm_num)
    _ ≤ 3 := by norm_num

end OMA.H4TerminalGeometry

namespace OMA.H4TerminalEstimate

open Finset

private theorem translated {A : Finset (ℕ × ℕ × ℕ × ℕ)}
    (u : ℕ × ℕ × ℕ × ℕ) (lo : ∀t∈A,u≤t) :
    let g := fun t : ℕ × ℕ × ℕ × ℕ =>
      (1/2:ℚ)^t.1*(1/5:ℚ)^t.2.1*(1/41:ℚ)^t.2.2.1*(1/9161:ℚ)^t.2.2.2
    (∑t∈A,g t) ≤ 3*g u := by
  classical
  intro g
  have restore (t) (ht:t∈A) : t-u+u=t := tsub_add_cancel_of_le (lo t ht)
  have inj : Set.InjOn (fun t => t-u) (A:Set _) := by
    intro t ht z hz eq
    exact (restore t ht).symm.trans ((congrArg (·+u) eq).trans (restore z hz))
  have mult (s t : ℕ × ℕ × ℕ × ℕ) : g (s+t)=g s*g t := by
    rcases s with ⟨s,i,j,l⟩
    rcases t with ⟨t,x,y,z⟩
    dsimp [g]
    simp only [pow_add]
    ring
  calc
    (∑t∈A,g t) = ∑t∈A,g (t-u)*g u := sum_congr rfl (fun t ht => by
      rw [←mult,restore t ht])
    _ = (∑t∈A.image (fun t => t-u),g t)*g u := by
      rw [sum_mul,sum_image (fun i hi j hj eq => inj hi hj eq)]
    _ ≤ 3*g u := mul_le_mul_of_nonneg_right (H4TerminalGeometry.box _) (by dsimp [g]; positivity)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem finite_head :
    let H := ((range 12) ×ˢ ((range 5) ×ˢ ((range 2) ×ˢ ({0} : Finset ℕ)))).filter
      (fun t => 1≤t.1 ∧ (t.1+t.2.1+t.2.2.1)%2=1 ∧ 8≤2^t.1*5^t.2.1*41^t.2.2.1)
    (∑t∈H, (1:ℚ)/((2:ℚ)^t.1*5^t.2.1*41^t.2.2.1*9161^t.2.2.2-2)) ≤ 327/1000 := by
  decide +kernel

private theorem parameter_sum (A : Finset (ℕ × ℕ × ℕ × ℕ))
    (spec : ∀t∈A, 1≤t.1 ∧ Odd (t.1+t.2.1+t.2.2.1+t.2.2.2) ∧
      8≤2^t.1*5^t.2.1*41^t.2.2.1*9161^t.2.2.2) :
    (∑t∈A, (1:ℚ)/((2:ℚ)^t.1*5^t.2.1*41^t.2.2.1*9161^t.2.2.2-2)) ≤ 1/3 := by
  classical
  let V := fun t : ℕ × ℕ × ℕ × ℕ => (2:ℚ)^t.1*5^t.2.1*41^t.2.2.1*9161^t.2.2.2
  let W := fun t : ℕ × ℕ × ℕ × ℕ => (1:ℚ)/(V t-2)
  let g := fun t : ℕ × ℕ × ℕ × ℕ =>
    (1/2:ℚ)^t.1*(1/5:ℚ)^t.2.1*(1/41:ℚ)^t.2.2.1*(1/9161:ℚ)^t.2.2.2
  let B := A.filter (fun t => t.1<12)
  let C := B.filter (fun t => t.2.1<5)
  let D := C.filter (fun t => t.2.2.1<2)
  let F := D.filter (fun t => t.2.2.2<1)
  let H := ((range 12) ×ˢ ((range 5) ×ˢ ((range 2) ×ˢ ({0} : Finset ℕ)))).filter
    (fun t => 1≤t.1 ∧ (t.1+t.2.1+t.2.2.1)%2=1 ∧ 8≤2^t.1*5^t.2.1*41^t.2.2.1)
  have headSub : F⊆H := by
    rintro ⟨k,i,j,l⟩ h
    obtain ⟨hD,hl⟩ := mem_filter.mp h
    obtain ⟨hC,hj⟩ := mem_filter.mp hD
    obtain ⟨hB,hi⟩ := mem_filter.mp hC
    obtain ⟨hA,hk⟩ := mem_filter.mp hB
    have lz : l=0 := by change l<1 at hl; omega
    subst l
    obtain ⟨pos,odd,large⟩ := spec _ hA
    apply mem_filter.mpr
    refine ⟨by simpa only [mem_product,mem_range,mem_singleton] using
      (show k<12 ∧ i<5 ∧ j<2 ∧ (0:ℕ)=0 from ⟨hk,hi,hj,rfl⟩),pos,?_,?_⟩
    · simpa using Nat.odd_iff.mp odd
    · simpa using large
  have head : (∑t∈F,W t) ≤ 327/1000 := by
    refine (sum_le_sum_of_subset_of_nonneg headSub ?_).trans finite_head
    intro t ht _
    obtain ⟨grid,_,_,large⟩ := mem_filter.mp ht
    obtain ⟨_,_,_,lz⟩ := (show t.1<12 ∧ t.2.1<5 ∧ t.2.2.1<2 ∧ t.2.2.2=0 by
      simpa only [mem_product,mem_range,mem_singleton] using grid)
    have hv : (8:ℚ) ≤ V t := by
      dsimp [V]
      rw [lz,pow_zero,mul_one]
      exact_mod_cast large
    exact div_nonneg (by norm_num) (by linarith : 0≤V t-2)
  have bound {t} (ht:t∈A) : W t ≤ (4/3)*g t := by
    have eight : 8≤V t := by
      dsimp [V]
      exact_mod_cast (spec t ht).2.2
    have ident : g t = 1/V t := by simp [g,V,one_div,mul_inv_rev]; ring
    rw [ident]
    dsimp [W]
    field_simp [show 0<V t by linarith,show 0<V t-2 by linarith]
    linarith
  have tail (U : Finset (ℕ × ℕ × ℕ × ℕ)) (sub : U⊆A) (u : ℕ × ℕ × ℕ × ℕ)
      (lo : ∀t∈U,u≤t) : (∑t∈U,W t) ≤ 4*g u := by
    calc
      (∑t∈U,W t) ≤ ∑t∈U,(4/3)*g t := sum_le_sum fun t ht => bound (sub ht)
      _ = (4/3)*(∑t∈U,g t) := (mul_sum ..).symm
      _ ≤ (4/3)*(3*g u) := mul_le_mul_of_nonneg_left (translated u lo) (by norm_num)
      _ = _ := by ring
  have tK := tail (A.filter (fun t=>¬t.1<12)) (filter_subset _ _) (12,0,0,0) (by
    intro t ht; exact ⟨Nat.le_of_not_gt (mem_filter.mp ht).2, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)
  have tI := tail (B.filter (fun t=>¬t.2.1<5)) ((filter_subset _ _).trans (filter_subset _ _)) (0,5,0,0) (by
    intro t ht; exact ⟨Nat.zero_le _,Nat.le_of_not_gt (mem_filter.mp ht).2,Nat.zero_le _, Nat.zero_le _⟩)
  have tJ := tail (C.filter (fun t=>¬t.2.2.1<2)) ((filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))) (0,0,2,0) (by
    intro t ht; exact ⟨Nat.zero_le _,Nat.zero_le _, Nat.le_of_not_gt (mem_filter.mp ht).2, Nat.zero_le _⟩)
  have tL := tail (D.filter (fun t=>¬t.2.2.2<1)) ((filter_subset _ _).trans ((filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _)))) (0,0,0,1) (by
    intro t ht; exact ⟨Nat.zero_le _,Nat.zero_le _, Nat.zero_le _,Nat.le_of_not_gt (mem_filter.mp ht).2⟩)
  have sK := sum_filter_add_sum_filter_not A (fun t=>t.1<12) W
  have sI := sum_filter_add_sum_filter_not B (fun t=>t.2.1<5) W
  have sJ := sum_filter_add_sum_filter_not C (fun t=>t.2.2.1<2) W
  have sL := sum_filter_add_sum_filter_not D (fun t=>t.2.2.2<1) W
  change (∑t∈B,W t)+_= _ at sK
  change (∑t∈C,W t)+_= _ at sI
  change (∑t∈D,W t)+_= _ at sJ
  change (∑t∈F,W t)+_= _ at sL
  change (∑ t∈A,W t) ≤ 1/3
  rw [show 4*g (12,0,0,0)=1/1024 by norm_num [g]] at tK
  rw [show 4*g (0,5,0,0)=4/3125 by norm_num [g]] at tI
  rw [show 4*g (0,0,2,0)=4/1681 by norm_num [g]] at tJ
  rw [show 4*g (0,0,0,1)=4/9161 by norm_num [g]] at tL
  linarith only [sK,sI,sJ,sL,tK,tI,tJ,tL,head]

theorem terminal_sum (T : Finset ℕ) (f : ℕ → ℕ × ℕ × ℕ × ℕ)
    (inj : Set.InjOn f (T:Set ℕ)) (spec : ∀q∈T,
      let (k,i,j,l) := f q
      q+1=2^k*5^i*41^j*9161^l ∧ 1≤k ∧ Odd (k+i+j+l) ∧ 7≤q) :
    (∑q∈T,(1:ℚ)/((q:ℚ)-1)) ≤ 1/3 := by
  classical
  let W := fun t : ℕ × ℕ × ℕ × ℕ =>
    (1:ℚ)/((2:ℚ)^t.1*5^t.2.1*41^t.2.2.1*9161^t.2.2.2-2)
  have h := parameter_sum (T.image f) (by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    obtain ⟨k,i,j,l,eq⟩ : ∃k i j l,f q=(k,i,j,l) := ⟨_,_,_,_,rfl⟩
    have hs := spec q hq
    rw [eq] at hs ⊢
    obtain ⟨val,pos,odd,large⟩ := hs
    exact ⟨pos,odd,by change 8≤2^k*5^i*41^j*9161^l; omega⟩)
  calc
    (∑q∈T,(1:ℚ)/((q:ℚ)-1)) = ∑q∈T,W (f q) := by
      apply sum_congr rfl
      intro q hq
      obtain ⟨k,i,j,l,eq⟩ : ∃k i j l,f q=(k,i,j,l) := ⟨_,_,_,_,rfl⟩
      have hs := spec q hq
      rw [eq] at hs ⊢
      obtain ⟨val,_,_,_⟩ := hs
      have cast : (q:ℚ)+1=(2:ℚ)^k*5^i*41^j*9161^l := by exact_mod_cast val
      dsimp [W]
      rw [←cast]
      congr 1
      ring
    _ = ∑t∈T.image f,W t := (sum_image (fun i hi j hj eq => inj hi hj eq)).symm
    _ ≤ _ := h

end OMA.H4TerminalEstimate

/- A lower bound on the reciprocal contributions which must come from primes
outside the three compulsory repeated odd prime bases. -/
namespace OMA.H4FourthPressure

open Finset

theorem split {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (core : ({5,41,9161}:Finset ℕ)⊆S)
    (ha : 130≤padicValNat 2 n) (h5 : 10≤n.factorization 5)
    (simple : ∀p∈n.primeFactors,p≠2 → n.factorization p=1 → p%3=1)
    (cap : ∀C:Finset ℕ, (∀q∈C,q.Prime ∧ 7≤q ∧ q%3=1 ∧
        (q+1).primeFactors⊆({2,5,41,9161}:Finset ℕ)) →
        (∑q∈C,(1:ℚ)/((q:ℚ)-1)) ≤ 303/1000) :
    let P := (n.primeFactors.erase 2).filter (fun p=>n.factorization p=1)
    let T := P.filter (fun q=>∀r∈P, ¬r∣q+1)
    let D := T.filter (fun q=>¬(q+1).primeFactors⊆({2,5,41,9161}:Finset ℕ))
    let E := S\{5,41,9161}
    (21/250:ℚ)<2*(∑q∈D,(1:ℚ)/((q:ℚ)-1)) + ∑z∈E,(1:ℚ)/(z:ℚ)^n.factorization z := by
  classical
  intro P T D E
  let F : Finset ℕ := {2,5,41,9161}
  let C := T.filter (fun q=>(q+1).primeFactors⊆F)
  let w (p:ℕ) := (1:ℚ)/((p:ℚ)-1)
  have data := OMA.H4TerminalParameters.terminal_data hn hs simple
  have clean : (∑q∈C,w q) ≤ 303/1000 := by
    apply cap C
    intro q hq
    obtain ⟨t,support⟩ := mem_filter.mp hq
    obtain ⟨prime,large,residue,_⟩ := data q t
    exact ⟨prime,large,residue,support⟩
  have partition : (∑q∈C,w q)+(∑q∈D,w q)=∑q∈T,w q :=
    sum_filter_add_sum_filter_not T (fun q=>(q+1).primeFactors⊆F) w
  have forest : (∑p∈P,w p) ≤ 2*∑q∈T,w q := OMA.H4SimpleForest.bound hn
  have pressure : (69/100:ℚ)< (∑p∈P,w p) + ∑z∈E,(1:ℚ)/(z:ℚ)^n.factorization z :=
    OMA.H4ThreeAbundance.pressure hn hs core ha h5
  change (21/250:ℚ)<2*(∑q∈D,w q) + ∑z∈E,(1:ℚ)/(z:ℚ)^n.factorization z
  linarith only [clean,partition,forest,pressure]

theorem extra_large {n z : ℕ} {S : Finset ℕ}
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (no3 : ¬3∣n)
    (hz : z∈S\{5,41,9161}) : 7≤z := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp hz
  obtain ⟨p,n2,sq⟩ := (hs z).mp mem
  have nd : z∣n := (dvd_pow_self z (by decide : 2≠0)).trans sq
  have n5 : z≠5 := by rintro rfl; exact out (by decide)
  have n3 : z≠3 := by rintro rfl; exact no3 nd
  have lo := p.two_le
  by_contra! h
  interval_cases z <;> norm_num at *

theorem extra_weight {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (no3 : ¬3∣n) :
    let E := S\{5,41,9161}
    (∑z∈E,(1:ℚ)/(z:ℚ)^n.factorization z) ≤ (∑z∈E,(1:ℚ)/((z:ℚ)-1))/7 := by
  intro E
  rw [Finset.sum_div]
  apply sum_le_sum
  intro z hz
  have lo := extra_large hs no3 hz
  have loq : (7:ℚ)≤z := by exact_mod_cast lo
  obtain ⟨p,_,sq⟩ := (hs z).mp (mem_sdiff.mp hz).1
  have two : 2≤n.factorization z := (p.pow_dvd_iff_le_factorization hn.2.ne').mp sq
  have pow : (z:ℚ)^2 ≤ (z:ℚ)^n.factorization z := pow_le_pow_right₀ (by linarith) two
  rw [div_div]
  apply one_div_le_one_div_of_le (mul_pos (by linarith) (by norm_num))
  nlinarith only [pow,mul_nonneg (show 0≤(z:ℚ) by positivity) (sub_nonneg.mpr loq)]

end OMA.H4FourthPressure

/- A finite Euler product bounding the sum of the reciprocals of all divisors. -/

namespace OMA.SmoothDivisorEuler
open Finset

theorem bound {N : ℕ} (hN : 0<N) (F : Finset ℕ) (pf : ∀p∈F,p.Prime)
    (support : N.primeFactors⊆F) :
    (∑d∈N.divisors,(1:ℚ)/(d:ℚ)) ≤ ∏p∈F,(1+1/((p:ℚ)-1)) := by
  have nQ : (0:ℚ)<N := by exact_mod_cast hN
  have numerator : (∑d∈N.divisors,((N/d : ℕ) : ℚ)) =
      ∏p∈N.primeFactors,∑k∈range (N.factorization p+1),(p:ℚ)^k := by
    exact_mod_cast (Nat.sum_div_divisors N id).trans (Nat.sum_divisors hN.ne')
  have denominator : (N:ℚ) = ∏p∈N.primeFactors,(p:ℚ)^N.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hN.ne'
  have near (p : ℕ) (hp : p∈F) : (1:ℚ)<p := by exact_mod_cast (pf p hp).one_lt
  have per (p e : ℕ) (hp : p∈F) :
      (∑k∈range (e+1),(p:ℚ)^k)/(p:ℚ)^e ≤ 1+1/((p:ℚ)-1) := by
    have h1 := near p hp
    have hD : 0<(p:ℚ)-1 := by linarith
    have hp0 : (p:ℚ)≠0 := by linarith
    have geom := geom_sum_mul (p:ℚ) (e+1)
    calc
      _ ≤ ((p:ℚ)^(e+1)/((p:ℚ)-1))/(p:ℚ)^e := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply (le_div_iff₀ hD).mpr
        linarith only [geom]
      _ = _ := by rw [pow_succ]; field_simp; ring
  have factor (p : ℕ) (hp : p∈F) : 1≤1+1/((p:ℚ)-1) := by
    have h := near p hp
    have d : 0<(p:ℚ)-1 := by linarith
    linarith [one_div_pos.mpr d]
  calc
    _ = (∑d∈N.divisors,((N/d : ℕ) : ℚ))/(N:ℚ) := by
      rw [sum_div]
      apply sum_congr rfl
      intro d hd
      have dQ : (0:ℚ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by exact_mod_cast dQ.ne')]
      field_simp
    _ = ∏p∈N.primeFactors,(∑k∈range (N.factorization p+1),(p:ℚ)^k)/(p:ℚ)^N.factorization p := by
      rw [numerator,denominator,prod_div_distrib]
    _ ≤ ∏p∈N.primeFactors,(1+1/((p:ℚ)-1)) := prod_le_prod
      (fun p _ => by positivity) (fun p hp => per p _ (support hp))
    _ ≤ _ := prod_le_prod_of_subset_of_one_le support
      (fun p hp => zero_le_one.trans (factor p (support hp))) (fun p hp _ => factor p hp)

end OMA.SmoothDivisorEuler

/- Reciprocal mass of terminal successors with a prime divisor outside the four fixed bases. -/

namespace OMA.H4TerminalEuler
open Finset

theorem from_divisors
    (euler : ∀ {N : ℕ}, 0<N → ∀ F : Finset ℕ, (∀p∈F,p.Prime) → N.primeFactors⊆F →
      (∑d∈N.divisors,(1:ℚ)/(d:ℚ)) ≤ ∏p∈F,(1+1/((p:ℚ)-1)))
    (S T : Finset ℕ) (no2 : 2∉S) (prime : ∀p∈S,p.Prime) (large : ∀q∈T,7≤q)
    (term : ∀q∈T,(q+1).primeFactors⊆insert 2 S) :
    (∑q∈T.filter (fun q => ¬(q+1).primeFactors⊆({2,5,41,9161}:Finset ℕ)),
      (1:ℚ)/((q:ℚ)-1)) ≤
    4*((∏p∈S \ ({5,41,9161}:Finset ℕ),(1+1/((p:ℚ)-1)))-1) := by
  classical
  let C := ({2,5,41,9161}:Finset ℕ)
  let E := S \ ({5,41,9161}:Finset ℕ)
  let Q := T.filter (fun q => ¬(q+1).primeFactors⊆C)
  let part (F : Finset ℕ) (q : ℕ) := ∏p∈F,p^(q+1).factorization p
  let common (F : Finset ℕ) := ∏q∈Q,part F q
  have pc : ∀ p ∈ C,p.Prime := by
    intro p hp
    simp only [C, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  have pe (p : ℕ) (hp : p∈E) : p.Prime := prime p (mem_sdiff.mp hp).1
  have dis : Disjoint C E := by
    apply Finset.disjoint_left.mpr
    intro p hc he
    obtain ⟨mem,notmem⟩ := mem_sdiff.mp he
    rcases mem_insert.mp (show p∈insert 2 ({5,41,9161}:Finset ℕ) from hc) with rfl|rest
    · exact no2 mem
    · exact notmem rest
  have cover {q : ℕ} (hq : q∈Q) : (q+1).primeFactors⊆C∪E := by
    intro p hp
    rcases mem_insert.mp (term q (mem_filter.mp hq).1 hp) with rfl|ps
    · exact mem_union_left _ (by decide : 2∈C)
    by_cases z : p∈({5,41,9161}:Finset ℕ)
    · exact mem_union_left _ (mem_insert_of_mem z)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ps,z⟩)
  have factor {q : ℕ} (hq : q∈Q) : part C q*part E q=q+1 := by
    have extended : (∏p∈(q+1).primeFactors,p^(q+1).factorization p)=
        ∏p∈C∪E,p^(q+1).factorization p := by
      apply prod_subset (cover hq)
      intro p hp absent
      have pr := (mem_union.mp hp).elim (pc p) (pe p)
      have nd : ¬p∣q+1 := fun h => absent (Nat.mem_primeFactors.mpr ⟨pr,h,Nat.succ_ne_zero q⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd nd,pow_zero]
    rw [prod_union dis] at extended
    exact extended.symm.trans (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)).symm
  have partPos {F : Finset ℕ} (good : ∀p∈F,p.Prime) (q : ℕ) : 0<part F q :=
    prod_pos (fun p hp => Nat.pow_pos (good p hp).pos)
  have pos {F : Finset ℕ} (good : ∀p∈F,p.Prime) : 0<common F :=
    prod_pos (fun q _ => partPos good q)
  have supported {F : Finset ℕ} (good : ∀p∈F,p.Prime) : (common F).primeFactors⊆F := by
    intro r hr
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨q,_,dr⟩ := ((Nat.prime_iff.mp rp).dvd_finsetProd_iff (part F)).mp rd
    obtain ⟨p,hp,dp⟩ := ((Nat.prime_iff.mp rp).dvd_finsetProd_iff
      (fun p : ℕ => p^(q+1).factorization p)).mp dr
    have eq := (Nat.prime_dvd_prime_iff_eq rp (good p hp)).mp (rp.dvd_of_dvd_pow dp)
    exact eq ▸ hp
  have dirty {q : ℕ} (hq : q∈Q) : part E q≠1 := by
    have fail : ¬(q+1).primeFactors⊆C := (mem_filter.mp hq).2
    obtain ⟨p,pq,nc⟩ := Finset.not_subset.mp fail
    have em : p∈E := (mem_union.mp (cover hq pq)).resolve_left nc
    have pp := pe p em
    have v := pp.factorization_pos_of_dvd (Nat.succ_ne_zero q) (Nat.dvd_of_mem_primeFactors pq)
    have div : p∣part E q := (dvd_pow_self p v.ne').trans
      (dvd_prod_of_mem (fun p : ℕ => p^(q+1).factorization p) em)
    intro eq
    rw [eq] at div
    exact pp.not_dvd_one div
  let A := (common C).divisors
  let B := (common E).divisors.erase 1
  let f (q : ℕ) := (part C q, part E q)
  let w (u : ℕ×ℕ) : ℚ := (1/(u.1:ℚ))*(1/(u.2:ℚ))
  have inject : Set.InjOn f ↑Q := by
    intro x hx y hy eq
    have same := congrArg (fun u : ℕ×ℕ => u.1*u.2) eq
    change part C x*part E x=part C y*part E y at same
    rw [factor hx,factor hy] at same
    omega
  have imageSub : Q.image f ⊆ A ×ˢ B := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_prod_of_mem (part C) hq,(pos pc).ne'⟩,
      mem_erase.mpr ⟨dirty hq,Nat.mem_divisors.mpr ⟨dvd_prod_of_mem (part E) hq,(pos pe).ne'⟩⟩⟩
  have rectangle : (∑q∈Q,(1:ℚ)/((q:ℚ)+1)) ≤
      (∑x∈A,(1:ℚ)/(x:ℚ))*(∑y∈B,(1:ℚ)/(y:ℚ)) := by
    calc
      _ = ∑q∈Q,w (f q) := by
        apply sum_congr rfl
        intro q hq
        have eq : (part C q:ℚ)*(part E q:ℚ)=(q:ℚ)+1 := by exact_mod_cast factor hq
        dsimp only [w,f]
        rw [one_div_mul_one_div,eq]
      _ = ∑u∈Q.image f,w u := (sum_image inject).symm
      _ ≤ ∑u∈A ×ˢ B,w u := sum_le_sum_of_subset_of_nonneg imageSub
        (fun u _ _ => by dsimp [w]; positivity)
      _ = _ := by rw [sum_product,sum_mul_sum]
  have cBound : (∑x∈A,(1:ℚ)/(x:ℚ))≤3 :=
    (euler (pos pc) C pc (supported pc)).trans (by decide +kernel)
  have unit : 1∈(common E).divisors := Nat.mem_divisors.mpr ⟨one_dvd _,(pos pe).ne'⟩
  have both : (∑y∈B,(1:ℚ)/(y:ℚ))+1=∑y∈(common E).divisors,(1:ℚ)/(y:ℚ) := by
    simpa [B] using sum_erase_add (common E).divisors (fun y : ℕ => (1:ℚ)/(y:ℚ)) unit
  have eBound := euler (pos pe) E pe (supported pe)
  have without : (∑y∈B,(1:ℚ)/(y:ℚ))≤(∏p∈E,(1+1/((p:ℚ)-1)))-1 := by linarith
  have high := rectangle.trans (mul_le_mul cBound without
    (sum_nonneg (fun _ _ => by positivity)) (by norm_num : (0:ℚ)≤3))
  have ratio : (∑q∈Q,(1:ℚ)/((q:ℚ)-1)) ≤ (4/3:ℚ)*(∑q∈Q,(1:ℚ)/((q:ℚ)+1)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have lb : (7:ℚ)≤q := by exact_mod_cast large q (mem_filter.mp hq).1
    have u : 0<(q:ℚ)-1 := by linarith
    have v : 0<(q:ℚ)+1 := by positivity
    rw [mul_one_div]
    apply (div_le_div_iff₀ u v).mpr
    linarith
  change (∑q∈Q,(1:ℚ)/((q:ℚ)-1))≤4*((∏p∈E,(1+1/((p:ℚ)-1)))-1)
  linarith

theorem bound (S T : Finset ℕ) (no2 : 2∉S) (prime : ∀p∈S,p.Prime) (large : ∀q∈T,7≤q)
    (term : ∀q∈T,(q+1).primeFactors⊆insert 2 S) :
    (∑q∈T.filter (fun q => ¬(q+1).primeFactors⊆({2,5,41,9161}:Finset ℕ)),
      (1:ℚ)/((q:ℚ)-1)) ≤
    4*((∏p∈S \ ({5,41,9161}:Finset ℕ),(1+1/((p:ℚ)-1)))-1) :=
  from_divisors SmoothDivisorEuler.bound S T no2 prime large term

end OMA.H4TerminalEuler

/- A lower bound for the weight of the additional repeated primes. -/

namespace OMA.H4ExtraWeight

/-- A finite product of 1+x is bounded in terms of the sum of its nonnegative increments. -/
theorem product_control {ι : Type*} (E : Finset ι) (w : ι → ℚ)
    (hw : ∀ z ∈ E, 0 ≤ w z) :
    (1-∑ z ∈ E, w z)*(∏ z ∈ E, (1+w z)) ≤ 1 := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert z E outside ih =>
    have hz : 0 ≤ w z := hw z (Finset.mem_insert_self z E)
    have rest : ∀ t ∈ E, 0 ≤ w t := fun t ht => hw t (Finset.mem_insert_of_mem ht)
    have sum0 := Finset.sum_nonneg rest
    have prod0 : 0 ≤ ∏ t ∈ E, (1+w t) :=
      Finset.prod_nonneg (fun t ht => by linarith [rest t ht])
    have step : (1 - (w z + ∑ t ∈ E, w t)) * (1+w z) ≤ 1 - ∑ t ∈ E, w t := by
      nlinarith [mul_nonneg hz sum0, sq_nonneg (w z)]
    rw [Finset.sum_insert outside, Finset.prod_insert outside, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right step prod0).trans (ih rest)

/-- A gap of at least 1/50 forces a core prime below 500 times
the number of candidates. -/
theorem small_prime (E : Finset ℕ) (large : ∀ z ∈ E, 2 ≤ z)
    (gap : (1:ℚ)/50 <
      8*((∏ z ∈ E, (1+1/((z:ℚ)-1)))-1) + ∑ z ∈ E, 1/((z:ℚ)-1)) :
    (1:ℚ)/499 < (∑ z ∈ E, 1/((z:ℚ)-1)) ∧ ∃ z ∈ E, z < 500*E.card := by
  classical
  let w := fun z : ℕ => (1:ℚ)/((z:ℚ)-1)
  let A := ∑ z ∈ E, w z
  let P := ∏ z ∈ E, (1+w z)
  have pos (z : ℕ) (hz : z∈E) : 0 < (z:ℚ)-1 := by
    have : 1 < z := by have := large z hz; omega
    exact sub_pos.mpr (by exact_mod_cast this)
  have nn : ∀ z ∈ E, 0 ≤ w z := fun z hz => one_div_nonneg.mpr (pos z hz).le
  have pn : 0 ≤ P := Finset.prod_nonneg (fun z hz => by linarith [nn z hz])
  have product : (1-A)*P ≤ 1 := product_control E w nn
  change 1/50 < 8*(P-1)+A at gap
  have mass : (1:ℚ)/499 < A := by
    by_contra! small
    have bad := mul_nonneg (sub_nonneg.mpr small) pn
    nlinarith
  refine ⟨mass, ?_⟩
  by_contra! outside
  have nz : 0 < E.card := by
    by_contra! zero
    have empty : E = ∅ := Finset.card_eq_zero.mp (by omega)
    norm_num [A,empty] at mass
  have cd : 0 < (E.card : ℚ) := by exact_mod_cast nz
  have summand (z : ℕ) (hz : z ∈ E) : w z ≤ 1 / (499*(E.card:ℚ)) := by
    have hbound := outside z hz
    have le : 499*E.card+1 ≤ z := by omega
    have cq : (499:ℚ)*E.card+1 ≤ z := by exact_mod_cast le
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have cap : A ≤ (1:ℚ)/499 := calc
    _ ≤ ∑ z ∈ E, 1 / (499*(E.card:ℚ)) := Finset.sum_le_sum summand
    _ = 1/499 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
  exact (not_lt_of_ge cap) mass

/-- The weighted terminal gap forces a core prime at most 100 times
the number of candidates. -/
theorem small_prime100 (E : Finset ℕ) (large : ∀ z ∈ E, 7 ≤ z)
    (gap : (21:ℚ)/250 <
      8*((∏ z ∈ E, (1+1/((z:ℚ)-1)))-1) + (∑ z ∈ E, 1/((z:ℚ)-1))/7) :
    (1:ℚ)/100 < (∑ z ∈ E, 1/((z:ℚ)-1)) ∧ ∃ z ∈ E, z < 100*E.card+1 := by
  classical
  let w := fun z : ℕ => (1:ℚ)/((z:ℚ)-1)
  let A := ∑ z ∈ E, w z
  let P := ∏ z ∈ E, (1+w z)
  have pos (z : ℕ) (hz : z∈E) : 0 < (z:ℚ)-1 := by
    have : 1 < z := by have := large z hz; omega
    exact sub_pos.mpr (by exact_mod_cast this)
  have nn : ∀ z ∈ E, 0 ≤ w z := fun z hz => one_div_nonneg.mpr (pos z hz).le
  have pn : 0 ≤ P := Finset.prod_nonneg (fun z hz => by linarith [nn z hz])
  have product : (1-A)*P ≤ 1 := product_control E w nn
  change 21/250 < 8*(P-1)+A/7 at gap
  have mass : (1:ℚ)/100 < A := by
    by_contra! small
    have bad := mul_nonneg (sub_nonneg.mpr small) pn
    nlinarith
  refine ⟨mass, ?_⟩
  by_contra! outside
  have nz : 0 < E.card := by
    by_contra! zero
    have empty : E = ∅ := Finset.card_eq_zero.mp (by omega)
    norm_num [A,empty] at mass
  have cd : 0 < (E.card : ℚ) := by exact_mod_cast nz
  have summand (z : ℕ) (hz : z ∈ E) : w z ≤ 1 / (100*(E.card:ℚ)) := by
    have hbound := outside z hz
    have le : 100*E.card+1 ≤ z := by omega
    have cq : (100:ℚ)*E.card+1 ≤ z := by exact_mod_cast le
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have cap : A ≤ (1:ℚ)/100 := calc
    _ ≤ ∑ z ∈ E, 1 / (100*(E.card:ℚ)) := Finset.sum_le_sum summand
    _ = 1/100 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
  exact (not_lt_of_ge cap) mass

end OMA.H4ExtraWeight

/- A fourth repeated odd prime of controlled size in the 9161 branch. -/
namespace OMA.H4Fourth
open Finset

theorem from_clean
    (cap : ∀C:Finset ℕ, (∀q∈C,q.Prime ∧ 7≤q ∧ q%3=1 ∧
        (q+1).primeFactors⊆({2,5,41,9161}:Finset ℕ)) →
        (∑q∈C,(1:ℚ)/((q:ℚ)-1)) ≤ 303/1000)
    {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (core : ({5,41,9161}:Finset ℕ)⊆S)
    (ha : 130≤padicValNat 2 n) (h5 : 10≤n.factorization 5)
    (simple : ∀p∈n.primeFactors,p≠2 → n.factorization p=1 → p%3=1) (no3 : ¬3∣n) :
    let E := S\{5,41,9161}
    (1/100:ℚ)<(∑z∈E,(1:ℚ)/((z:ℚ)-1)) ∧ ∃z∈E,z≤100*E.card+1 := by
  classical
  intro E
  let P := (n.primeFactors.erase 2).filter (fun p=>n.factorization p=1)
  let T := P.filter (fun q=>∀r∈P, ¬r∣q+1)
  let D := T.filter (fun q=>¬(q+1).primeFactors⊆({2,5,41,9161}:Finset ℕ))
  let w (p:ℕ) := (1:ℚ)/((p:ℚ)-1)
  have spec := OMA.H4TerminalParameters.terminal_data hn hs simple
  have no2 : 2∉S := fun mem => ((hs 2).mp mem).2.1 rfl
  have clean := OMA.H4FourthPressure.split hn hs core ha h5 simple cap
  change (21/250:ℚ)<2*(∑q∈D,w q) + ∑z∈E,(1:ℚ)/(z:ℚ)^n.factorization z at clean
  have dirty := OMA.H4TerminalEuler.bound S T no2 (fun p hp=>(hs p|>.mp hp).1)
    (fun q hq=>(spec q hq).2.1) (fun q hq=>(spec q hq).2.2.2)
  change (∑q∈D,w q) ≤ 4*((∏p∈E,(1+w p))-1) at dirty
  have wt := OMA.H4FourthPressure.extra_weight hn hs no3
  change (∑z∈E,(1:ℚ)/(z:ℚ)^n.factorization z) ≤ (∑z∈E,w z)/7 at wt
  have gap : (21/250:ℚ)<8*((∏p∈E,(1+w p))-1)+(∑z∈E,w z)/7 := by
    linarith only [clean,dirty,wt]
  obtain ⟨mass,z,hz,small⟩ := OMA.H4ExtraWeight.small_prime100 E
    (fun _ h=>OMA.H4FourthPressure.extra_large hs no3 h) gap
  exact ⟨mass,z,hz,small.le⟩

end OMA.H4Fourth

/- Remove the composite values counted by the terminal geometric series. -/

namespace OMA.H4TerminalEstimate

open Finset

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- Composite values in the geometric estimate cannot be prime terminals. -/
theorem clean_prime_sum (T : Finset ℕ)
    (term : ∀ q ∈ T, q.Prime ∧ 7 ≤ q ∧ q%3=1 ∧
      (q+1).primeFactors ⊆ ({2,5,41,9161} : Finset ℕ)) :
    (∑ q ∈ T, (1:ℚ)/((q:ℚ)-1)) ≤ 303/1000 := by
  classical
  let C : Finset ℕ := {49,319,511,655,799,1639,2047,2623,3199,6559,7999}
  have cert : ∀q∈C, ¬q.Prime ∧ Odd q ∧ 7≤q ∧ q%3=1 ∧
      (q+1).primeFactors ⊆ ({2,5,41,9161}:Finset ℕ) := by
    decide +kernel
  have weight : (1/3-303/1000:ℚ) ≤ ∑q∈C,(1:ℚ)/((q:ℚ)-1) := by decide +kernel
  have dis : Disjoint T C := disjoint_left.mpr (fun _ hT hC => (cert _ hC).1 (term _ hT).1)
  obtain ⟨f,inj,spec⟩ := H4TerminalParameters.clean_odd (T∪C) (by
    intro q hq
    rcases mem_union.mp hq with hT|hC
    · obtain ⟨pr,low,cls,sub⟩ := term q hT
      exact ⟨pr.odd_of_ne_two (by omega),low,cls,sub⟩
    · exact (cert q hC).2)
  have upper := terminal_sum (T∪C) f inj spec
  rw [sum_union dis] at upper
  linarith

end OMA.H4TerminalEstimate

namespace OMA.H4Fourth
open Finset

theorem actual {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (core : ({5,41,9161}:Finset ℕ)⊆S)
    (ha : 130≤padicValNat 2 n) (h5 : 10≤n.factorization 5)
    (simple : ∀p∈n.primeFactors,p≠2 → n.factorization p=1 → p%3=1) (no3 : ¬3∣n) :
    let E := S\{5,41,9161}
    (1/100:ℚ)<(∑z∈E,(1:ℚ)/((z:ℚ)-1)) ∧ ∃z∈E,z≤100*E.card+1 :=
  from_clean OMA.H4TerminalEstimate.clean_prime_sum hn hs core ha h5 simple no3

end OMA.H4Fourth

/- The forest estimate excludes a singleton additional support whenever its
terminal reciprocal mass is too small to supply the unitary divisor sum. -/
namespace OMA.H4FifthCore

open Finset

theorem combine {n c : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (core : ({5,41,9161}:Finset ℕ)⊆S) (ha : 130≤padicValNat 2 n) (h5 : 10≤n.factorization 5)
    (one : S\{5,41,9161}={c})
    (cap : let P := (n.primeFactors.erase 2).filter (fun p=>n.factorization p=1)
       let T := P.filter (fun q=>∀r∈P, ¬r∣q+1)
       2*(∑q∈T,(1:ℚ)/((q:ℚ)-1))+(1:ℚ)/(c:ℚ)^2≤69/100) : False := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p=>n.factorization p=1)
  let T := P.filter (fun q=>∀r∈P, ¬r∣q+1)
  let w (p:ℕ) := (1:ℚ)/((p:ℚ)-1)
  have pressure := OMA.H4ThreeAbundance.pressure hn hs core ha h5
  rw [one, sum_singleton] at pressure
  change (69/100:ℚ)<(∑p∈P,w p)+(1:ℚ)/(c:ℚ)^n.factorization c at pressure
  have forest : (∑p∈P,w p) ≤ 2*∑q∈T,w q := OMA.H4SimpleForest.bound hn
  change 2*(∑q∈T,w q)+(1:ℚ)/(c:ℚ)^2≤69/100 at cap
  have mem : c∈S\{5,41,9161} := one.symm ▸ mem_singleton_self c
  obtain ⟨pr,_,sq⟩ := (hs c).mp (mem_sdiff.mp mem).1
  have two := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
  have pos : (0:ℚ)<c := by exact_mod_cast pr.pos
  have floor : (1:ℚ)≤c := by exact_mod_cast pr.one_le
  have reciprocal : (1:ℚ)/(c:ℚ)^n.factorization c≤(1:ℚ)/(c:ℚ)^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ floor two)
  linarith only [pressure,forest,cap,reciprocal]

theorem from_cases {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (core : ({5,41,9161}:Finset ℕ)⊆S)
    (ha : 130≤padicValNat 2 n) (h5 : 10≤n.factorization 5)
    (simple : ∀p∈n.primeFactors,p≠2 → n.factorization p=1 → p%3=1) (no3 : ¬3∣n)
    (eleven : S=insert 11 ({5,41,9161}:Finset ℕ) → False)
    (cap : ∀ (c : ℕ) (T : Finset ℕ), c.Prime → 7≤c → c≠11 → c∉({2,5,41,9161}:Finset ℕ) →
       (∀q∈T,q.Prime ∧ 7≤q ∧ q%3=1 ∧ q≠c ∧
          (q+1).primeFactors⊆insert c ({2,5,41,9161}:Finset ℕ)) →
       2*(∑q∈T,(1:ℚ)/((q:ℚ)-1))+(1:ℚ)/(c:ℚ)^2≤69/100) :
    2≤(S\{5,41,9161}).card ∧ 5≤S.card := by
  classical
  let F : Finset ℕ := {5,41,9161}
  let E := S\F
  obtain ⟨_,z,hz,_⟩ := OMA.H4Fourth.actual hn hs core ha h5 simple no3
  have pos : 0<E.card := card_pos.mpr ⟨z,hz⟩
  have size : 2≤E.card := by
    by_contra! less
    obtain ⟨c,one⟩ := card_eq_one.mp (by omega : E.card=1)
    have cm : c∈E := one.symm ▸ mem_singleton_self c
    obtain ⟨mem,out⟩ := mem_sdiff.mp cm
    obtain ⟨pr,n2,sq⟩ := (hs c).mp mem
    have c7 := OMA.H4FourthPressure.extra_large hs no3 cm
    have ce : c∉({2,5,41,9161}:Finset ℕ) := by
      change c∉insert 2 F
      simpa only [mem_insert,not_or] using And.intro n2 out
    have eqn : S=insert c F := by
      ext p
      constructor
      · intro h
        by_cases hf:p∈F
        · exact mem_insert_of_mem hf
        · have hE : p∈E := mem_sdiff.mpr ⟨h,hf⟩
          rw [one, mem_singleton] at hE
          exact mem_insert.mpr (Or.inl hE)
      · intro h
        rcases mem_insert.mp h with rfl|hf
        · exact mem
        · exact core hf
    by_cases same:c=11
    · subst c
      exact eleven eqn
    let P := (n.primeFactors.erase 2).filter (fun p=>n.factorization p=1)
    let T := P.filter (fun q=>∀r∈P, ¬r∣q+1)
    have data := OMA.H4TerminalParameters.terminal_data hn hs simple
    apply combine hn hs core ha h5 one
    apply cap c T pr c7 same ce
    intro q hq
    obtain ⟨qp,q7,res,support⟩ := data q hq
    have simpleQ : n.factorization q=1 := (mem_filter.mp (mem_filter.mp hq).1).2
    have qc : q≠c := by
      rintro rfl
      have many := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
      omega
    refine ⟨qp,q7,res,qc,?_⟩
    rw [eqn] at support
    simpa only [insert_comm] using support
  have diff := card_sdiff_add_card_eq_card core
  have f3 : F.card=3 := by decide
  change E.card+F.card=S.card at diff
  exact ⟨size,by omega⟩

end OMA.H4FifthCore

/- Factorization of a terminal successor with a single extra repeated prime. -/

namespace OMA.H4OneExtraParameters
open Finset

private theorem five_factors {m c : ℕ} (positive : m ≠ 0)
    (apart : c ∉ ({2,5,41,9161} : Finset ℕ))
    (sub : m.primeFactors ⊆ insert c ({2,5,41,9161} : Finset ℕ)) :
    m = 2^m.factorization 2 * 5^m.factorization 5 *
      41^m.factorization 41 * 9161^m.factorization 9161 * c^m.factorization c := by
  have expand : m = ∏ p ∈ insert c ({2,5,41,9161} : Finset ℕ), p^m.factorization p :=
    (Nat.prod_primeFactors_pow_factorization positive).trans
      (prod_subset sub (fun p _ hp => by
        have hzero : m.factorization p = 0 := Finsupp.notMem_support_iff.mp
          (show p ∉ m.factorization.support by simpa only [Nat.support_factorization] using hp)
        rw [hzero,pow_zero]))
  rw [prod_insert apart] at expand
  simpa [mul_assoc, mul_comm, mul_left_comm] using expand

/-- The exponents of two and the extra prime are both positive. -/
theorem dirty (T : Finset ℕ) (c : ℕ) (apart : c ∉ ({2,5,41,9161} : Finset ℕ))
    (cp : c.Prime) (term : ∀ q ∈ T, Odd q ∧ q%3=1 ∧ c∣q+1 ∧
      (q+1).primeFactors ⊆ insert c ({2,5,41,9161} : Finset ℕ)) :
    ∃ f : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ, Set.InjOn f (T : Set ℕ) ∧
      ∀ q ∈ T, let (k,i,j,l,h) := f q
               q+1 = 2^k * 5^i * 41^j * 9161^l * c^h ∧ 1 ≤ k ∧ 1 ≤ h ∧ q%3=1 := by
  let f (q : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
    ((q+1).factorization 2, (q+1).factorization 5, (q+1).factorization 41,
      (q+1).factorization 9161, (q+1).factorization c)
  have shape (q : ℕ) (hq : q∈T) :
      q+1 = 2^(f q).1 * 5^(f q).2.1 * 41^(f q).2.2.1 *
        9161^(f q).2.2.2.1 * c^(f q).2.2.2.2 ∧
      1 ≤ (f q).1 ∧ 1 ≤ (f q).2.2.2.2 ∧ q%3=1 := by
    obtain ⟨qodd, res, div, support⟩ := term q hq
    have q1 := Nat.odd_iff.mp qodd
    exact ⟨five_factors (Nat.succ_ne_zero q) apart support,
      Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) (by omega),
      cp.factorization_pos_of_dvd (Nat.succ_ne_zero q) div, res⟩
  refine ⟨f, ?_, fun q hq => shape q hq⟩
  intro q hq r hr same
  have eqn := (shape q hq).1
  rw [same, ← (shape r hr).1] at eqn
  omega

/-- Apply the parametrization to every terminal outside the four-prime support. -/
theorem actual {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (apart : c ∉ ({2,5,41,9161} : Finset ℕ))
    (repeated : ∀ p, p ∈ insert c ({5,41,9161} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (simple : ∀ p ∈ n.primeFactors, p≠2 → n.factorization p=1 → p%3=1) :
    let P := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
    let T := P.filter (fun q => ∀ r ∈ P, ¬ r ∣ q+1)
    let D := T.filter (fun q => ¬ (q+1).primeFactors ⊆ ({2,5,41,9161} : Finset ℕ))
    ∃ f : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ, Set.InjOn f (D : Set ℕ) ∧
      ∀ q ∈ D, let (k,i,j,l,h) := f q
               q+1 = 2^k * 5^i * 41^j * 9161^l * c^h ∧ 1 ≤ k ∧ 1 ≤ h ∧ q%3=1 := by
  classical
  intro P T D
  have cp := ((repeated c).mp (mem_insert_self _ _)).1
  apply dirty D c apart cp
  intro q hq
  obtain ⟨qt, outside⟩ := mem_filter.mp hq
  obtain ⟨qp, q7, res, all⟩ := H4TerminalParameters.terminal_data hn repeated simple q qt
  have support : (q+1).primeFactors ⊆ insert c ({2,5,41,9161} : Finset ℕ) := by
    simpa only [insert_comm 2 c] using all
  have cm : c ∈ (q+1).primeFactors := by
    by_contra missing
    apply outside
    intro r hr
    rcases mem_insert.mp (support hr) with eq | inside
    · exact (missing (eq ▸ hr)).elim
    · exact inside
  exact ⟨qp.odd_of_ne_two (by omega), res, Nat.dvd_of_mem_primeFactors cm, support⟩

end OMA.H4OneExtraParameters

/- A five-variable geometric bound with a variable fifth base. -/

open Finset

namespace OMA.H4FourthBox

private theorem pair {α β : Type*} (A : Finset α) (B : Finset β)
    (f : α → ℚ) (g : β → ℚ) :
    ∑ t ∈ A ×ˢ B, f t.1 * g t.2 = (∑ x ∈ A, f x) * (∑ y ∈ B, g y) := by
  rw [Finset.sum_product, Finset.sum_mul_sum]

theorem bound (c : ℕ) (hc : 23 ≤ c) (A : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    (∑ t ∈ A, (1/4:ℚ)^t.1*(1/5:ℚ)^t.2.1*(1/41:ℚ)^t.2.2.1*
      (1/9161:ℚ)^t.2.2.2.1*(1/(c:ℚ))^t.2.2.2.2) ≤
      (4/3)*(5/4)*(41/40)*(9161/9160)*((c:ℚ)/(c-1)) := by
  have cgt : 1 < (c:ℚ) := by exact_mod_cast (by omega : 1 < c)
  let level := fun t : ℕ × ℕ × ℕ × ℕ × ℕ => t.1+t.2.1+t.2.2.1+t.2.2.2.1+t.2.2.2.2
  let N := A.sup level + 1
  let X := range N
  let B := X ×ˢ (X ×ˢ (X ×ˢ (X ×ˢ X)))
  have cover : A ⊆ B := by
    intro t ht
    have bound := Finset.le_sup (f := level) ht
    simp only [B,X,Finset.mem_product,Finset.mem_range,N]
    dsimp only [level] at bound ⊢
    omega
  let f := fun (c : ℚ) (k : ℕ) => (1/c)^k
  let g := fun c : ℚ => ∑ k ∈ X, f c k
  have geometr (c : ℚ) (hc : 1 < c) : g c ≤ c/(c-1) := by
    have pos : 0 < c := by linarith
    have h := geom_sum_mul (1/c) N
    have nonneg : 0 ≤ (1/c)^N := by positivity
    change (∑ k ∈ range N,(1/c)^k) ≤ c/(c-1)
    apply (le_div_iff₀ (by linarith : 0 < c-1)).mpr
    field_simp [ne_of_gt pos] at h
    nlinarith
  have nonneg (c : ℚ) (hc : 0 < c) : 0 ≤ g c := by
    apply Finset.sum_nonneg
    intro k hk
    dsimp [f]
    positivity
  let mass := fun t : ℕ × ℕ × ℕ × ℕ × ℕ =>
    f 4 t.1*(f 5 t.2.1*(f 41 t.2.2.1*(f 9161 t.2.2.2.1*f c t.2.2.2.2)))
  have n5 := nonneg 5 (by norm_num)
  have n41 := nonneg 41 (by norm_num)
  have n9161 := nonneg 9161 (by norm_num)
  have nc := nonneg c (by linarith)
  calc
    _ = ∑ t ∈ A, mass t := by simp only [f,mass,mul_assoc]
    _ ≤ ∑ t ∈ B, mass t := sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => by dsimp [mass,f]; positivity)
    _ = g 4*(g 5*(g 41*(g 9161*g c))) := by
      dsimp only [B,mass,g]
      rw [pair X (X ×ˢ (X ×ˢ (X ×ˢ X))) (f 4)
          (fun u => f 5 u.1*(f 41 u.2.1*(f 9161 u.2.2.1*f c u.2.2.2))),
        pair X (X ×ˢ (X ×ˢ X)) (f 5) (fun u => f 41 u.1*(f 9161 u.2.1*f c u.2.2)),
        pair X (X ×ˢ X) (f 41) (fun u => f 9161 u.1*f c u.2), pair X X (f 9161) (f c)]
    _ ≤ 4/(4-1)*(5/(5-1)*(41/(41-1)*(9161/(9161-1)*((c:ℚ)/(c-1))))) := by
      apply mul_le_mul (geometr 4 (by norm_num)) _
        (mul_nonneg n5 (mul_nonneg n41 (mul_nonneg n9161 nc))) (by norm_num)
      apply mul_le_mul (geometr 5 (by norm_num)) _
        (mul_nonneg n41 (mul_nonneg n9161 nc)) (by norm_num)
      apply mul_le_mul (geometr 41 (by norm_num)) _ (mul_nonneg n9161 nc) (by norm_num)
      exact mul_le_mul (geometr 9161 (by norm_num)) (geometr c cgt) nc (by norm_num)
    _ = _ := by ring

end OMA.H4FourthBox

/- Dirty-terminal reciprocal mass with a single additional repeated prime.
At fixed odd part, two adjacent dyadic exponents cannot both give 1 mod 3
for the terminal. We count at most one representative of each adjacent pair. -/
namespace OMA.H4FourthParity
open Finset

theorem dirty {c : ℕ} (hc : 23≤c) (T : Finset ℕ)
    (f : ℕ → ℕ×ℕ×ℕ×ℕ×ℕ)
    (spec : ∀q∈T,1≤(f q).1 ∧ 1≤(f q).2.2.2.2 ∧ q%3=1 ∧
      q+1=2^(f q).1*5^(f q).2.1*41^(f q).2.2.1*9161^(f q).2.2.2.1*c^(f q).2.2.2.2) :
    (∑q∈T,(1:ℚ)/((q:ℚ)-1)) ≤ 41/1000 := by
  classical
  let adjust (t : ℕ×ℕ×ℕ×ℕ×ℕ) : ℕ×ℕ×ℕ×ℕ×ℕ :=
    ((t.1-1)/2,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2-1)
  have inj : Set.InjOn (fun q => adjust (f q)) (T:Set ℕ) := by
    intro p hp q hq eq
    rcases ft : f p with ⟨kp,ip,jp,lp,hp'⟩
    rcases fu : f q with ⟨kq,iq,jq,lq,hq'⟩
    obtain ⟨kpos,hpos,mp,ep⟩ := spec p hp
    obtain ⟨kpos',hpos',mq,eq'⟩ := spec q hq
    simp only [ft,fu,adjust,Prod.mk.injEq] at eq
    simp only [ft] at kpos hpos ep
    simp only [fu] at kpos' hpos' eq'
    obtain ⟨e0,rfl,rfl,rfl,e4⟩ := eq
    have eh : hp'=hq' := by omega
    subst hq'
    have cases : kp=kq ∨ kp=kq+1 ∨ kq=kp+1 := by omega
    rcases cases with same | more | more
    · rw [same] at ep
      omega
    · rw [more,pow_succ] at ep
      have ratio : p+1=2*(q+1) := by rw [ep,eq']; ring
      omega
    · rw [more,pow_succ] at eq'
      have ratio : q+1=2*(p+1) := by rw [ep,eq']; ring
      omega
  let weight (t : ℕ×ℕ×ℕ×ℕ×ℕ) := (1/4:ℚ)^t.1*(1/5:ℚ)^t.2.1*(1/41:ℚ)^t.2.2.1*
    (1/9161:ℚ)^t.2.2.2.1*(1/23:ℚ)^t.2.2.2.2
  let K : ℚ := (23/22)*(1/2)*(1/23)
  have term (q : ℕ) (hq : q∈T) : (1:ℚ)/((q:ℚ)-1) ≤ K * weight (adjust (f q)) := by
    rcases ft : f q with ⟨k,i,j,l,h⟩
    obtain ⟨kpos,hpos,_,val⟩ := spec q hq
    simp only [ft] at kpos hpos val ⊢
    let u := (k-1)/2
    let v := h-1
    have uk : 2*u+1≤k := by dsimp [u]; omega
    have vh : v+1=h := by dsimp [v]; omega
    have dy : 2*4^u ≤ 2^k := by
      calc 2*4^u = 2^(2*u+1) := by rw [pow_succ,pow_mul]; norm_num; ring
           _ ≤ _ := Nat.pow_le_pow_right (by decide) uk
    have pc : 23*23^v≤c^h := by
      calc 23*23^v = 23^(v+1) := by rw [pow_succ,mul_comm]
           _ ≤ c^(v+1) := Nat.pow_le_pow_left hc _
           _ = _ := by rw [vh]
    let m := 4^u*5^i*41^j*9161^l*23^v
    have mp : 0 < m := by dsimp [m]; positivity
    have total : 46*m≤q+1 := by
      rw [val]
      calc 46*m = (2*4^u)*5^i*41^j*9161^l*(23*23^v) := by dsimp [m]; ring
           _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
             (Nat.mul_le_mul_right _ dy))) pc
    have qlarge : 46≤q+1 := by omega
    have tm : 46*(m:ℚ)≤(q:ℚ)+1 := by exact_mod_cast total
    have qm : 46≤(q:ℚ)+1 := by exact_mod_cast qlarge
    have mq : (0:ℚ) < m := by exact_mod_cast mp
    have bound : (1:ℚ)/((q:ℚ)-1)≤K/(m:ℚ) := by
      rw [div_le_div_iff₀ (by linarith) mq]
      dsimp [K]
      linarith
    have ident : K/(m:ℚ) = K*weight (adjust (k,i,j,l,h)) := by
      dsimp [m,weight,adjust,u,v]
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
      norm_num1
      ring
    exact bound.trans_eq ident
  let A := T.image (fun q => adjust (f q))
  have sumid : (∑q∈T,weight (adjust (f q)))=∑t∈A,weight t := by
    exact (sum_image (fun a ha b hb eq => inj ha hb eq)).symm
  have box := OMA.H4FourthBox.bound 23 (by decide) A
  change (∑t∈A,weight t) ≤ (4/3)*(5/4)*(41/40)*(9161/9160)*((23:ℚ)/(23-1)) at box
  calc (∑q∈T,(1:ℚ)/((q:ℚ)-1)) ≤ ∑q∈T,K*weight (adjust (f q)) := sum_le_sum term
       _ = K*(∑t∈A,weight t) := by rw [←mul_sum,sumid]
       _ ≤ _ := (mul_le_mul_of_nonneg_left box (by norm_num [K])).trans (by norm_num [K])

end OMA.H4FourthParity

/- A terminal reciprocal bound when exactly one repeated odd prime is extra. -/

namespace OMA.H4OneExtraCombined
open Finset

theorem large_c (T : Finset ℕ) {c : ℕ} (hc : 23 ≤ c) (cp : c.Prime)
    (apart : c ∉ ({2,5,41,9161} : Finset ℕ))
    (term : ∀ q ∈ T, q.Prime ∧ 7 ≤ q ∧ q%3=1 ∧
      (q+1).primeFactors ⊆ insert c ({2,5,41,9161} : Finset ℕ)) :
    2*(∑ q ∈ T, (1:ℚ)/((q:ℚ)-1)) + 1/(c:ℚ)^2 ≤ 69/100 := by
  classical
  let C := T.filter (fun q => (q+1).primeFactors ⊆ ({2,5,41,9161} : Finset ℕ))
  let D := T.filter (fun q => ¬ (q+1).primeFactors ⊆ ({2,5,41,9161} : Finset ℕ))
  have clean := H4TerminalEstimate.clean_prime_sum C (by
    intro q hq
    obtain ⟨qt, sub⟩ := mem_filter.mp hq
    obtain ⟨pr, lo, res, _⟩ := term q qt
    exact ⟨pr, lo, res, sub⟩)
  obtain ⟨f, _, spec⟩ := H4OneExtraParameters.dirty D c apart cp (by
    intro q hq
    obtain ⟨qt, out⟩ := mem_filter.mp hq
    obtain ⟨pr, lo, res, sub⟩ := term q qt
    have cm : c ∈ (q+1).primeFactors := by
      by_contra miss
      apply out
      intro r hr
      rcases mem_insert.mp (sub hr) with eq | hin
      · exact (miss (eq ▸ hr)).elim
      · exact hin
    exact ⟨pr.odd_of_ne_two (by omega), res, Nat.dvd_of_mem_primeFactors cm, sub⟩)
  have mixed := H4FourthParity.dirty hc D f (by
    intro q hq
    obtain ⟨eqn, k, h, res⟩ := spec q hq
    exact ⟨k, h, res, eqn⟩)
  have split :
      (∑ q ∈ C, (1:ℚ)/((q:ℚ)-1)) +
      (∑ q ∈ D, (1:ℚ)/((q:ℚ)-1)) = (∑ q ∈ T, (1:ℚ)/((q:ℚ)-1)) :=
    sum_filter_add_sum_filter_not T _ _
  have lower : (23:ℚ) ≤ c := by exact_mod_cast hc
  have pos : (0:ℚ) < (c:ℚ)^2 := by positivity
  have reciprocal : (1:ℚ)/(c:ℚ)^2 ≤ 1/500 := by
    apply (div_le_iff₀ pos).mpr
    nlinarith [sq_nonneg ((c:ℚ)-23)]
  linarith

theorem actual {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hc : 23 ≤ c)
    (apart : c ∉ ({2,5,41,9161} : Finset ℕ))
    (repeated : ∀ p, p ∈ insert c ({5,41,9161} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (simple : ∀ p ∈ n.primeFactors, p≠2 → n.factorization p=1 → p%3=1) :
    let P := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
    let T := P.filter (fun q => ∀ r ∈ P, ¬ r ∣ q+1)
    2*(∑ q ∈ T, (1:ℚ)/((q:ℚ)-1)) + 1/(c:ℚ)^2 ≤ 69/100 := by
  classical
  intro P T
  have cp := ((repeated c).mp (mem_insert_self _ _)).1
  apply large_c T hc cp apart
  intro q hq
  obtain ⟨pr, low, res, sub⟩ := H4TerminalParameters.terminal_data hn repeated simple q hq
  exact ⟨pr, low, res, by simpa only [insert_comm 2 c] using sub⟩

end OMA.H4OneExtraCombined

/- Reciprocals of even successors with one specified extra odd prime divisor. -/

namespace OMA.H4EvenDirtyEuler
open Finset

theorem bound {c : ℕ} (F : Finset ℕ) (cp : c.Prime) (c2 : c≠2)
    (outside : c∉({2,5,41,9161}:Finset ℕ)) (odd : ∀q∈F,Odd q)
    (sp : ∀q∈F,(q+1).primeFactors⊆({2,5,41,9161,c}:Finset ℕ))
    (dc : ∀q∈F,c∣q+1) :
    (∑q∈F,(1:ℚ)/((q:ℚ)+1)) ≤
      (((2:ℚ)*(5/4)*(41/40)*(9161/9160))/2)/((c:ℚ)-1) := by
  classical
  let C := ({2,5,41,9161}:Finset ℕ)
  let P := insert c C
  let f (q : ℕ) := (q+1)/(2*c)
  let N := ∏q∈F,f q
  have supportEq : ({2,5,41,9161,c}:Finset ℕ) = P := by
    ext p
    simp only [P,C,mem_insert,mem_singleton]
    tauto
  have ec (q : ℕ) (hq : q∈F) : 2*c∣q+1 := by
    have cop := (Nat.coprime_primes Nat.prime_two cp).mpr c2.symm
    apply cop.mul_dvd_of_dvd_of_dvd _ (dc q hq)
    have parity := Nat.odd_iff.mp (odd q hq)
    omega
  have product (q : ℕ) (hq : q∈F) : (2*c)*f q=q+1 := Nat.mul_div_cancel' (ec q hq)
  have positive (q : ℕ) (hq : q∈F) : 0<f q := by
    by_contra! bad
    have z : f q=0 := by omega
    have h := product q hq
    rw [z,Nat.mul_zero] at h
    omega
  have npos : 0<N := prod_pos positive
  have pr (r : ℕ) (hr : r∈P) : r.Prime := by
    simp only [P,C,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl
    · exact cp
    all_goals norm_num
  have support : N.primeFactors⊆P := by
    intro r hr
    obtain ⟨p,dv,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨q,hq,h⟩ := ((Nat.prime_iff.mp p).dvd_finsetProd_iff f).mp dv
    have div : r∣q+1 := by rw [←product q hq]; exact h.mul_left _
    rw [←supportEq]
    exact sp q hq (Nat.mem_primeFactors.mpr ⟨p,div,Nat.succ_ne_zero q⟩)
  have inj : Set.InjOn f ↑F := by
    intro q hq r hr eq
    have same := congrArg (fun x : ℕ => (2*c)*x) eq
    change (2*c)*f q=(2*c)*f r at same
    rw [product q hq,product r hr] at same
    omega
  have sub : F.image f ⊆ N.divisors := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact Nat.mem_divisors.mpr ⟨dvd_prod_of_mem f hq,npos.ne'⟩
  have sumBound : (∑q∈F,(1:ℚ)/(f q:ℚ)) ≤ ∏p∈P,(1+1/((p:ℚ)-1)) := by
    calc
      _ = ∑r∈F.image f,(1:ℚ)/(r:ℚ) := (sum_image inj).symm
      _ ≤ ∑r∈N.divisors,(1:ℚ)/(r:ℚ) := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ _ := SmoothDivisorEuler.bound npos P pr support
  have weigh : (∑q∈F,(1:ℚ)/((q:ℚ)+1)) =
      (1/(2*(c:ℚ)))*(∑q∈F,(1:ℚ)/(f q:ℚ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q hq
    have eq : (2*(c:ℚ))*(f q:ℚ)=(q:ℚ)+1 := by exact_mod_cast product q hq
    rw [one_div_mul_one_div,eq]
  have clean : (∏p∈C,(1+1/((p:ℚ)-1)))=(2:ℚ)*(5/4)*(41/40)*(9161/9160) := by decide +kernel
  have exactProd : (∏p∈P,(1+1/((p:ℚ)-1))) =
      (1+1/((c:ℚ)-1))*((2:ℚ)*(5/4)*(41/40)*(9161/9160)) := by
    rw [show P=insert c C from rfl,prod_insert (show c∉C from outside),clean]
  have cpos : 0<(c:ℚ) := by exact_mod_cast cp.pos
  have csub : 0<(c:ℚ)-1 := sub_pos.mpr (by exact_mod_cast cp.one_lt)
  calc
    _ = _ := weigh
    _ ≤ (1/(2*(c:ℚ)))*(∏p∈P,(1+1/((p:ℚ)-1))) := mul_le_mul_of_nonneg_left sumBound (by positivity)
    _ = _ := by rw [exactProd]; field_simp; ring

end OMA.H4EvenDirtyEuler

/- Four small candidates for the single extra repeated prime. -/

namespace OMA.H4FourSmall

open Finset

/-- Composite shifts exclude each of 7, 13, 17, 19 as the only additional repeated prime. -/
theorem small_four (c : ℕ) (hc : c=7 ∨ c=13 ∨ c=17 ∨ c=19) (T : Finset ℕ)
    (spec : ∀q∈T, q.Prime ∧ 7≤q ∧ q%3=1 ∧ q≠c ∧
      (q+1).primeFactors⊆({2,5,41,9161,c}:Finset ℕ))
    (clean : ∀ C : Finset ℕ, (∀q∈C, q.Prime ∧ 7≤q ∧ q%3=1 ∧
      (q+1).primeFactors⊆({2,5,41,9161}:Finset ℕ)) →
      (∑q∈C,(1:ℚ)/((q:ℚ)-1)) ≤ 303/1000)
    (even : ∀ F : Finset ℕ, (∀q∈F,Odd q) →
      (∀q∈F,(q+1).primeFactors⊆({2,5,41,9161,c}:Finset ℕ)) →
      (∀q∈F,c∣q+1) → (∑q∈F,(1:ℚ)/((q:ℚ)+1)) ≤
      (((2:ℚ)*(5/4)*(41/40)*(9161/9160))/2)/((c:ℚ)-1)) :
    2*(∑q∈T,(1:ℚ)/((q:ℚ)-1)) + 1/(c:ℚ)^2 ≤ 69/100 := by
  classical
  let K : Finset ℕ := {2,5,41,9161}
  let C := T.filter (fun q => (q+1).primeFactors⊆K)
  let D := T.filter (fun q => ¬(q+1).primeFactors⊆K)
  let R : Finset ℕ := if c=7 ∨ c=19 then {c} else ∅
  let J : Finset ℕ := if c=7 then {27,55} else if c=13 then
    {25,51,129,207,259} else if c=17 then {33,135,169} else ∅
  let w := fun q : ℕ => (1:ℚ)/((q:ℚ)-1)
  let v := fun q : ℕ => (1:ℚ)/((q:ℚ)+1)
  let k : ℚ := (2*(5/4)*(41/40)*(9161/9160))/2
  have cp : c.Prime := by rcases hc with rfl|rfl|rfl|rfl <;> decide
  have clarge : 7≤c := by omega
  have infoR : ∀q∈R,q=c ∧ q.Prime ∧ 7≤q ∧ q%3=1 ∧ (q+1).primeFactors⊆K := by
    rcases hc with rfl|rfl|rfl|rfl <;> decide +kernel
  have infoJ : ∀q∈J,¬q.Prime ∧ Odd q ∧
      (q+1).primeFactors⊆({2,5,41,9161,c}:Finset ℕ) ∧ c∣q+1 := by
    rcases hc with rfl|rfl|rfl|rfl <;> decide +kernel
  have separate : Disjoint C R := by
    apply disjoint_left.mpr
    intro q hC hR
    exact (spec q (mem_filter.mp hC).1).2.2.2.1 (infoR q hR).1
  have cheap := clean (C∪R) (by
    intro q hq
    rcases mem_union.mp hq with hC|hR
    · obtain ⟨ht,hK⟩ := mem_filter.mp hC
      obtain ⟨pr,lo,res,_,_⟩ := spec q ht
      exact ⟨pr,lo,res,hK⟩
    · exact (infoR q hR).2)
  change (∑q∈C∪R,w q) ≤ 303/1000 at cheap
  rw [sum_union separate] at cheap
  have divides {q : ℕ} (hq : q∈D) : c∣q+1 := by
    obtain ⟨ht,notSub⟩ := mem_filter.mp hq
    obtain ⟨r,hr,out⟩ := Finset.not_subset.mp notSub
    have inAll := (spec q ht).2.2.2.2 hr
    have eq : r=c := by
      simp only [K,mem_insert,mem_singleton] at out inAll
      tauto
    exact eq ▸ Nat.dvd_of_mem_primeFactors hr
  have disJ : Disjoint D J := by
    apply disjoint_left.mpr
    intro q hD hJ
    exact (infoJ q hJ).1 (spec q (mem_filter.mp hD).1).1
  have removed := even (D∪J) (by
    intro q hq
    rcases mem_union.mp hq with hD|hJ
    · have s := spec q (mem_filter.mp hD).1
      exact s.1.odd_of_ne_two (by have := s.2.1; omega)
    · exact (infoJ q hJ).2.1) (by
    intro q hq
    rcases mem_union.mp hq with hD|hJ
    · exact (spec q (mem_filter.mp hD).1).2.2.2.2
    · exact (infoJ q hJ).2.2.1) (by
    intro q hq
    rcases mem_union.mp hq with hD|hJ
    · exact divides hD
    · exact (infoJ q hJ).2.2.2)
  change (∑q∈D∪J,v q) ≤ k/((c:ℚ)-1) at removed
  rw [sum_union disJ] at removed
  have cq : (7:ℚ)≤c := by exact_mod_cast clarge
  have comparison : (∑q∈D,w q) ≤ ((c:ℚ)/(c-1))*(∑q∈D,v q) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    obtain ⟨pr,lo,_,_,_⟩ := spec q (mem_filter.mp hq).1
    have cop := (Nat.coprime_primes Nat.prime_two cp).mpr (by omega : 2≠c)
    obtain ⟨j,hj⟩ := pr.odd_of_ne_two (by omega : q≠2)
    have ed : 2∣q+1 := ⟨j+1,by omega⟩
    have le := Nat.le_of_dvd (show 0<q+1 by omega) (cop.mul_dvd_of_dvd_of_dvd ed (divides hq))
    have l : (2:ℚ)*c ≤ q+1 := by exact_mod_cast le
    have lq : (7:ℚ)≤q := by exact_mod_cast lo
    change 1/((q:ℚ)-1) ≤ ((c:ℚ)/(c-1))*(1/((q:ℚ)+1))
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by positivity))).mpr
    nlinarith only [l]
  have ratio0 : 0 ≤ (c:ℚ)/(c-1) := div_nonneg (by positivity) (by linarith)
  have dirty := comparison.trans (mul_le_mul_of_nonneg_left (show
    (∑q∈D,v q) ≤ k/((c:ℚ)-1) - ∑q∈J,v q by linarith only [removed]) ratio0)
  have sums : (∑q∈C,w q) + ∑q∈D,w q = ∑q∈T,w q :=
    sum_filter_add_sum_filter_not T (fun q => (q+1).primeFactors⊆K) w
  have certificate : 2*((303/1000-(∑q∈R,w q))+
      ((c:ℚ)/(c-1))*(k/((c:ℚ)-1)-∑q∈J,v q))+1/(c:ℚ)^2 ≤ 69/100 := by
    rcases hc with rfl|rfl|rfl|rfl <;> decide +kernel
  change 2*(∑q∈T,w q)+1/(c:ℚ)^2 ≤ 69/100
  linarith only [cheap,dirty,sums,certificate]

theorem terminal_bound (c : ℕ) (hc : c=7 ∨ c=13 ∨ c=17 ∨ c=19) (T : Finset ℕ)
    (spec : ∀q∈T, q.Prime ∧ 7≤q ∧ q%3=1 ∧ q≠c ∧
      (q+1).primeFactors⊆({2,5,41,9161,c}:Finset ℕ)) :
    2*(∑q∈T,(1:ℚ)/((q:ℚ)-1)) + 1/(c:ℚ)^2 ≤ 69/100 := by
  have cp : c.Prime := by rcases hc with rfl|rfl|rfl|rfl <;> decide
  have outside : c∉({2,5,41,9161}:Finset ℕ) := by rcases hc with rfl|rfl|rfl|rfl <;> decide
  exact small_four c hc T spec H4TerminalEstimate.clean_prime_sum
    (fun F => H4EvenDirtyEuler.bound F cp (by omega) outside)

end OMA.H4FourSmall

/- Terminal reciprocal mass with a single additional repeated prime other than eleven. -/
namespace OMA.H4Fifth
open Finset

theorem cap (c : ℕ) (T : Finset ℕ) (cp : c.Prime) (lo : 7≤c) (n11 : c≠11)
    (apart : c∉({2,5,41,9161}:Finset ℕ))
    (spec : ∀q∈T,q.Prime ∧ 7≤q ∧ q%3=1 ∧ q≠c ∧
      (q+1).primeFactors⊆insert c ({2,5,41,9161}:Finset ℕ)) :
    2*(∑q∈T,(1:ℚ)/((q:ℚ)-1))+(1:ℚ)/(c:ℚ)^2≤69/100 := by
  by_cases big : 23≤c
  · apply OMA.H4OneExtraCombined.large_c T big cp apart
    intro q hq
    obtain ⟨p,l,r,_,v⟩ := spec q hq
    exact ⟨p,l,r,v⟩
  have small : c=7 ∨ c=13 ∨ c=17 ∨ c=19 := by
    have hi : c≤22 := by omega
    interval_cases c <;> norm_num at *
  apply OMA.H4FourSmall.terminal_bound c small T
  intro q hq
  obtain ⟨p,l,r,ne,v⟩ := spec q hq
  refine ⟨p,l,r,ne,?_⟩
  intro t ht
  have ht' := v ht
  simp only [mem_insert,mem_singleton] at ht' ⊢
  tauto

end OMA.H4Fifth

/- Separating the simple divisors 13 and 7 improves the lower bound for the
sum of reciprocal predecessors when the fourth repeated prime is 11. -/
namespace OMA.H4ElevenPressure
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem lift_pair (P : Finset ℕ) (pr : ∀p∈P,p.Prime) (seven : 7∈P) (thirteen : 13∈P) :
    (∑p∈P,(p:ℚ)⁻¹) + 1/42 + 1/156 ≤ ∑p∈P,(1:ℚ)/((p:ℚ)-1) := by
  let C : Finset ℕ := {7,13}
  have sub : C⊆P := by
    intro p hp
    simp only [C,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> assumption
  let f := fun p : ℕ => (p:ℚ)⁻¹
  let g := fun p : ℕ => (1:ℚ)/((p:ℚ)-1)
  have mono : ∑p∈P\C,f p ≤ ∑p∈P\C,g p := by
    apply sum_le_sum
    intro p hp
    have bigger := (pr p (mem_sdiff.mp hp).1).one_lt
    have gt : (1:ℚ)<p := by exact_mod_cast bigger
    dsimp only [f,g]
    rw [←one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have fixed : (∑p∈C,f p)+1/42+1/156 = ∑p∈C,g p := by norm_num [C,f,g]
  have hp := sum_sdiff (f:=f) sub
  have hg := sum_sdiff (f:=g) sub
  change (∑p∈P,f p)+1/42+1/156 ≤ ∑p∈P,g p
  linarith only [hp,hg,mono,fixed]

theorem improved {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (core : ({5,41,9161}:Finset ℕ)⊆S)
    (ha : 130≤padicValNat 2 n) (h5 : 10≤n.factorization 5) (h13 : 13∣n)
    (out7 : 7∉S) (out13 : 13∉S) :
    let P := (n.primeFactors.erase 2).filter (fun p=>n.factorization p=1)
    (69/100+1/42+1/156:ℚ) < ∑p∈P,(1:ℚ)/((p:ℚ)-1) +
      ∑z∈S\{5,41,9161},(1:ℚ)/(z:ℚ)^n.factorization z := by
  classical
  intro P
  let Q := (n.primeFactors.erase 2).filter (fun p=>¬p^2∣n)
  have eq : Q=P := by
    ext p
    simp only [Q,P,mem_filter]
    constructor
    · rintro ⟨hm,nsq⟩
      obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp (mem_of_mem_erase hm)
      have pos := pp.factorization_pos_of_dvd hn.2.ne' dv
      have hi := mt (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr nsq
      exact ⟨hm,by omega⟩
    · rintro ⟨hm,ex⟩
      have pp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hm)
      exact ⟨hm,fun dv => by have hi := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp dv; omega⟩
  have mem {p : ℕ} (pp : p.Prime) (p2 : p≠2) (dv : p∣n) (out : p∉S) : p∈P := by
    rw [←eq]
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,dv,hn.2.ne'⟩⟩,
      fun d => out ((hs p).mpr ⟨pp,p2,d⟩)⟩
  have m13 := mem (p:=13) (by decide) (by decide) h13 out13
  have e13 : n.factorization 13=1 := (mem_filter.mp m13).2
  have m13n := mem_of_mem_erase (mem_filter.mp m13).1
  have d7 := dvd_of_dvd_two_mul (cop2 (by decide : Nat.Prime 7) (by decide))
    (dvd_two_mul_of_src hn m13n (by rw [e13]; decide : 7∣1+13^n.factorization 13))
  have m7 := mem (p:=7) (by decide) (by decide) d7 out7
  have pressure := OMA.H4ThreeAbundance.pressure_inv hn hs core ha h5
  change (69/100:ℚ)<(∑p∈Q,(p:ℚ)⁻¹)+_ at pressure
  rw [eq] at pressure
  have gain := lift_pair P (fun p h => Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h).1)) m7 m13
  linarith only [pressure,gain]

theorem eleven {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (eqS : S={5,11,41,9161})
    (ha : 130≤padicValNat 2 n) (h5 : 10≤n.factorization 5) (h13 : 13∣n) :
    let P := (n.primeFactors.erase 2).filter (fun p=>n.factorization p=1)
    (69/100+1/42+1/156:ℚ) < ∑p∈P,(1:ℚ)/((p:ℚ)-1) + 1/(11:ℚ)^2 := by
  subst S
  intro P
  have sub : ({5,41,9161}:Finset ℕ) ⊆ {5,11,41,9161} := by decide
  have base := improved hn hs sub ha h5 h13 (by decide) (by decide)
  change (69/100+1/42+1/156:ℚ) < (∑p∈P,(1:ℚ)/((p:ℚ)-1)) + ∑z∈({5,11,41,9161}:Finset ℕ)\{5,41,9161},(1:ℚ)/(z:ℚ)^n.factorization z at base
  have eq : ({5,11,41,9161}:Finset ℕ)\{5,41,9161}={11} := by decide
  rw [eq,sum_singleton] at base
  have hi : 2≤n.factorization 11 := ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 11).mp (by decide)).2.2
  have up : (1:ℚ)/(11:ℚ)^n.factorization 11 ≤ 1/(11:ℚ)^2 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hi)
  exact lt_of_lt_of_le base (add_le_add_right up _)

end OMA.H4ElevenPressure

/- An even multiple of eleven on the five-prime support frequently has a
composite predecessor, or one in the wrong residue class modulo three. -/

namespace OMA.H4TerminalEstimate

open Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem dirty_eleven (T : Finset ℕ)
    (term : ∀q∈T, q.Prime ∧ 7≤q ∧ q%3=1 ∧ 11∣q+1 ∧
      (q+1).primeFactors⊆({2,5,41,9161,11}:Finset ℕ)) :
    (∑q∈T,(1:ℚ)/((q:ℚ)-1)) ≤ 6/125 := by
  classical
  let C : Finset ℕ := {21,87,175,219,351,483,549,703,879,901,1099,1209,1407,1803,1935,
    2199,2419,2661,2815,3519}
  have cert : ∀q∈C, Odd q ∧ 11∣q+1 ∧ (q+1).primeFactors⊆({2,5,41,9161,11}:Finset ℕ) ∧
      (¬q.Prime ∨ q%3≠1) := by decide +kernel
  have weight : (33/400:ℚ) ≤ ∑q∈C,(1:ℚ)/((q:ℚ)+1) := by decide +kernel
  have dis : Disjoint T C := by
    apply disjoint_left.mpr
    intro q hT hC
    rcases (cert q hC).2.2.2 with comp|res
    · exact comp (term q hT).1
    · exact res (term q hT).2.2.1
  have odd (q:ℕ) (hq:q∈T) : Odd q :=
    (term q hq).1.odd_of_ne_two (by have := (term q hq).2.1; omega)
  have upper := H4EvenDirtyEuler.bound (c:=11) (T∪C) (by decide) (by decide) (by decide)
    (fun q hq => (mem_union.mp hq).elim (odd q) (fun h => (cert q h).1))
    (fun q hq => (mem_union.mp hq).elim (fun h => (term q h).2.2.2.2) (fun h => (cert q h).2.2.1))
    (fun q hq => (mem_union.mp hq).elim (fun h => (term q h).2.2.2.1) (fun h => (cert q h).2.1))
  rw [sum_union dis] at upper
  have compare : (∑q∈T,(1:ℚ)/((q:ℚ)-1)) ≤ (22/21)*(∑q∈T,(1:ℚ)/((q:ℚ)+1)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    obtain ⟨_,q7,mod,fac,_⟩ := term q hq
    have parity := Nat.odd_iff.mp (odd q hq)
    have large : (43:ℚ) ≤ q := by exact_mod_cast (show 43≤q by omega)
    field_simp [show 0<(q:ℚ)-1 by linarith,show 0<(q:ℚ)+1 by linarith]
    linarith
  norm_num at upper
  simp only [one_div] at compare weight ⊢
  linarith only [compare,upper,weight]


theorem eleven (T : Finset ℕ)
    (term : ∀q∈T, q.Prime ∧ 7≤q ∧ q%3=1 ∧
      (q+1).primeFactors⊆({2,5,41,9161,11}:Finset ℕ)) :
    (∑q∈T,(1:ℚ)/((q:ℚ)-1)) ≤ 351/1000 := by
  classical
  let D := T.filter (fun q => 11∣q+1)
  let C := T.filter (fun q => ¬11∣q+1)
  have dirty := dirty_eleven D (by
    intro q hq
    obtain ⟨m,dv⟩ := mem_filter.mp hq
    obtain ⟨p,l,r,s⟩ := term q m
    exact ⟨p,l,r,dv,s⟩)
  have clean := clean_prime_sum C (by
    intro q hq
    obtain ⟨m,no⟩ := mem_filter.mp hq
    obtain ⟨p,l,r,s⟩ := term q m
    refine ⟨p,l,r,?_⟩
    intro z hz
    have mem := s hz
    have ne : z≠11 := fun h => no (h ▸ Nat.dvd_of_mem_primeFactors hz)
    simp only [mem_insert,mem_singleton] at mem ⊢
    tauto)
  have add := sum_filter_add_sum_filter_not T (fun q => 11∣q+1) (fun q => (1:ℚ)/((q:ℚ)-1))
  change (∑q∈D,_) + (∑q∈C,_) = _ at add
  linarith only [dirty,clean,add]

end OMA.H4TerminalEstimate

/- The terminal upper bound and the forced 7 and 13 exclude 11 as the only
repeated odd prime outside 5, 41 and 9161. -/
namespace OMA.H4ElevenPressure
open Finset

theorem not_eleven {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ha : 130≤padicValNat 2 n)
    (h5 : 10≤n.factorization 5) (simple : ∀p∈n.primeFactors,p≠2 → n.factorization p=1 → p%3=1)
    (h13 : 13∣n) : S≠{5,11,41,9161} := by
  intro eqS
  let P := (n.primeFactors.erase 2).filter (fun p=>n.factorization p=1)
  let T := P.filter (fun q=>∀r∈P,¬r∣q+1)
  let w := fun p : ℕ => (1:ℚ)/((p:ℚ)-1)
  have lower : (69/100+1/42+1/156:ℚ) < (∑p∈P,w p)+1/(11:ℚ)^2 := eleven hn hs eqS ha h5 h13
  have spec := OMA.H4TerminalParameters.terminal_data hn hs simple
  have eq : insert 2 S = ({2,5,41,9161,11}:Finset ℕ) := by rw [eqS]; decide
  have upper : (∑q∈T,w q) ≤ 351/1000 := by
    apply OMA.H4TerminalEstimate.eleven T
    intro q hq
    obtain ⟨prime,floor,mod3,support⟩ := spec q hq
    exact ⟨prime,floor,mod3,eq ▸ support⟩
  have forest : (∑p∈P,w p) ≤ 2*(∑q∈T,w q) := OMA.H4SimpleForest.bound hn
  linarith only [lower,upper,forest]

end OMA.H4ElevenPressure

/- Five distinct repeated odd prime divisors are compulsory in this family. -/
namespace OMA.H4Fifth
open Finset

theorem actual {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (core : ({5,41,9161}:Finset ℕ)⊆S)
    (ha : 130≤padicValNat 2 n) (h5 : 10≤n.factorization 5)
    (simple : ∀p∈n.primeFactors,p≠2 → n.factorization p=1 → p%3=1)
    (no3 : ¬3∣n) (h13 : 13∣n) : 2≤(S\{5,41,9161}).card ∧ 5≤S.card := by
  apply OMA.H4FifthCore.from_cases hn hs core ha h5 simple no3 _ cap
  intro eqn
  apply OMA.H4ElevenPressure.not_eleven hn hs ha h5 simple h13
  exact eqn.trans (by decide)

end OMA.H4Fifth

/- A Lucas certificate with one modular exponentiation per distinct prime divisor. -/

namespace OMA.ElevenLucasCompact

theorem lucas {n g : ℕ} (factors : List (ℕ × ℕ))
    (factor : n-1 = (factors.map (fun z => z.1^z.2)).prod)
    (primes : ∀z∈factors,z.1.Prime) :
    let step := fun (b : Bool) (_ y : ℕ) => if b then y*y*g%n else y*y%n
    let power := Nat.binaryRec (motive:=fun _ => ℕ) 1 step
    (power (n-1) : ZMod n) = 1 →
      (∀z∈factors,(power ((n-1)/z.1) : ZMod n) ≠ 1) → n.Prime := by
  intro step power full tests
  have spec (k : ℕ) : (power k : ZMod n) = (g:ZMod n)^k := by
    induction k using Nat.binaryRec' with
    | zero => simp only [power,Nat.binaryRec_zero,Nat.cast_one,pow_zero]
    | bit b k nonzero ih =>
      rw [show power (Nat.bit b k) = step b k (power k) from Nat.binaryRec_eq b k (Or.inr nonzero)]
      cases b <;> simp [step,Nat.bit,Nat.two_mul,pow_add,ZMod.natCast_mod,ih,mul_assoc]
  apply lucas_primality n (g:ZMod n) (by rwa [←spec])
  intro q hq dv
  have contains (L : List (ℕ×ℕ)) (hp : ∀z∈L,z.1.Prime)
      (hit : q∣(L.map (fun z => z.1^z.2)).prod) : ∃z∈L,z.1=q := by
    induction L with
    | nil => exact False.elim (hq.not_dvd_one hit)
    | cons z l ih =>
      simp only [List.map_cons,List.prod_cons] at hit
      rcases hq.dvd_mul.mp hit with atHead | tail
      · exact ⟨z,List.mem_cons_self,
          ((Nat.prime_dvd_prime_iff_eq hq (hp z List.mem_cons_self)).mp
            (hq.dvd_of_dvd_pow atHead)).symm⟩
      · obtain ⟨w,hw,eq⟩ := ih (fun w hw => hp w (List.mem_cons_of_mem _ hw)) tail
        exact ⟨w,List.mem_cons_of_mem _ hw,eq⟩
  obtain ⟨z,hz,eq⟩ := contains factors primes (factor ▸ dv)
  simpa only [spec,eq] using tests z hz

end OMA.ElevenLucasCompact

/- The primes in the nine-repeated-component branch. -/

namespace OMA.H4NinePrimes

private theorem prime_2 : Nat.Prime 2 := by
  decide +kernel

private theorem prime_3 : Nat.Prime 3 := by
  decide +kernel

theorem prime_5 : Nat.Prime 5 := by
  decide +kernel

private theorem prime_7 : Nat.Prime 7 := by
  decide +kernel

private theorem prime_11 : Nat.Prime 11 := by
  decide +kernel

private theorem prime_13 : Nat.Prime 13 := by
  decide +kernel

theorem prime_17 : Nat.Prime 17 := by
  decide +kernel

private theorem prime_23 : Nat.Prime 23 := by
  decide +kernel

private theorem prime_37 : Nat.Prime 37 := by
  decide +kernel

theorem prime_41 : Nat.Prime 41 := by
  decide +kernel

private theorem prime_43 : Nat.Prime 43 := by
  decide +kernel

private theorem prime_103 : Nat.Prime 103 := by
  decide +kernel

private theorem prime_109 : Nat.Prime 109 := by
  decide +kernel

private theorem prime_113 : Nat.Prime 113 := by
  decide +kernel

theorem prime_137 : Nat.Prime 137 := by
  decide +kernel

theorem prime_149 : Nat.Prime 149 := by
  decide +kernel

private theorem prime_191 : Nat.Prime 191 := by
  decide +kernel

private theorem prime_229 : Nat.Prime 229 := by
  decide +kernel

theorem prime_577 : Nat.Prime 577 := by
  let f : List (ℕ × ℕ) := [(2,6),(3,2)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_3
  · decide +kernel
  · decide +kernel

theorem prime_1031 : Nat.Prime 1031 := by
  let f : List (ℕ × ℕ) := [(2,1),(5,1),(103,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=14) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_1289 : Nat.Prime 1289 := by
  let f : List (ℕ × ℕ) := [(2,3),(7,1),(23,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_7 | exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_1871 : Nat.Prime 1871 := by
  let f : List (ℕ × ℕ) := [(2,1),(5,1),(11,1),(17,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=14) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_11 | exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_7459 : Nat.Prime 7459 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(11,1),(113,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_11 | exact prime_113
  · decide +kernel
  · decide +kernel

theorem prime_9161 : Nat.Prime 9161 := by
  let f : List (ℕ × ℕ) := [(2,3),(5,1),(229,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_229
  · decide +kernel
  · decide +kernel

theorem prime_10313 : Nat.Prime 10313 := by
  let f : List (ℕ × ℕ) := [(2,3),(1289,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_1289
  · decide +kernel
  · decide +kernel

private theorem prime_29837 : Nat.Prime 29837 := by
  let f : List (ℕ × ℕ) := [(2,2),(7459,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_7459
  · decide +kernel
  · decide +kernel

private theorem prime_403301 : Nat.Prime 403301 := by
  let f : List (ℕ × ℕ) := [(2,2),(5,2),(37,1),(109,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_37 | exact prime_109
  · decide +kernel
  · decide +kernel

theorem prime_5837521 : Nat.Prime 5837521 := by
  let f : List (ℕ × ℕ) := [(2,4),(3,1),(5,1),(13,1),(1871,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=34) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_13 | exact prime_1871
  · decide +kernel
  · decide +kernel

private theorem prime_15522571 : Nat.Prime 15522571 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,3),(5,1),(7,1),(43,1),(191,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_7 | exact prime_43 | exact prime_191
  · decide +kernel
  · decide +kernel

theorem prime_70980977 : Nat.Prime 70980977 := by
  let f : List (ℕ × ℕ) := [(2,4),(11,1),(403301,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_11 | exact prime_403301
  · decide +kernel
  · decide +kernel

theorem prime_103744917007649 : Nat.Prime 103744917007649 := by
  let f : List (ℕ × ℕ) := [(2,5),(7,1),(29837,1),(15522571,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_7 | exact prime_29837 | exact prime_15522571
  · decide +kernel
  · decide +kernel

end OMA.H4NinePrimes

/- The eighth power of 9161 and the fourth power of 41 give disjoint
collections of repeated odd primes in a 3-free unitary perfect number. -/
namespace OMA.H4NineRepeated
open Finset
open OMA.H4NinePrimes
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul one_add_pow_dvd_of_odd_mul)

private theorem next {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈n.primeFactors)
    (pr : q.Prime) (odd : q≠2) (hit : q∣1+p^n.factorization p) : q∈n.primeFactors := by
  have dv := hit.trans (Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) hp)
  rw [prod_eq_two_mul hn] at dv
  rcases pr.dvd_mul.mp dv with h | h
  · exact False.elim (odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
  · exact Nat.mem_primeFactors.mpr ⟨pr,h,hn.2.ne'⟩

private theorem ordinary {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (mp : p∈n.primeFactors)
    (p2 : p≠2) (out : p∉S) : n.factorization p=1 := by
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mp
  have pos := pr.factorization_pos_of_dvd hn.2.ne' dv
  have hi : ¬2≤n.factorization p := fun h => out ((hs p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  omega

private theorem inert {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (no3 : ¬3∣n)
    (mp : p∈n.primeFactors) (p2 : p≠2) (mod3 : p%3=2) : p∈S := by
  by_contra out
  have ex := ordinary hn hs mp p2 out
  have tri : 3∣1+p^n.factorization p := by
    rw [ex,pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega)
  exact no3 (Nat.dvd_of_mem_primeFactors (next hn mp Nat.prime_three (by decide) tri))

private theorem base {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (hm : p∈S) : p∈n.primeFactors := by
  obtain ⟨pp,_,dv⟩ := (hs p).mp hm
  exact Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : 2≠0)).trans dv,hn.2.ne'⟩

theorem forced {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (no3 : ¬3∣n) (h9161 : 9161∈S)
    (act : n.factorization 9161%16=8) :
    70980977∈S ∧ 103744917007649∈S ∧ (577∈S ∨ 17∈S) ∧ (5837521∈S ∨ (149∈S ∧ 1031∈S)) := by
  have seed := one_add_pow_dvd_of_odd_mul (z:=9161) (e0:=8) act
  have put (p : ℕ) (pp : p.Prime) (p2 : p≠2) (hit : p∣1+9161^8) :=
    next hn (base hn hs h9161) pp p2 (hit.trans seed)
  have m1 := put 70980977 prime_70980977 (by decide) (by decide +kernel)
  have m2 := put 103744917007649 prime_103744917007649 (by decide) (by decide +kernel)
  have m3 := put 577 prime_577 (by decide) (by decide +kernel)
  have m4 := put 5837521 prime_5837521 (by decide) (by decide +kernel)
  refine ⟨inert hn hs no3 m1 (by decide) (by decide),inert hn hs no3 m2 (by decide) (by decide),?_,?_⟩
  · by_cases h : 577∈S
    · exact Or.inl h
    · have ex := ordinary hn hs m3 (by decide) h
      have child := next hn m3 prime_17 (by decide) (by rw [ex]; decide)
      exact Or.inr (inert hn hs no3 child (by decide) (by decide))
  · by_cases h : 5837521∈S
    · exact Or.inl h
    · have ex := ordinary hn hs m4 (by decide) h
      have first := next hn m4 prime_149 (by decide) (by rw [ex]; decide)
      have second := next hn m4 prime_1031 (by decide) (by rw [ex]; decide)
      exact Or.inr ⟨inert hn hs no3 first (by decide) (by decide),inert hn hs no3 second (by decide) (by decide)⟩

private theorem two_more {B S U V : Finset ℕ} (sub : B⊆S)
    (xy : Disjoint U V) (bx : Disjoint U B) (byv : Disjoint V B)
    (left : ∃x∈U,x∈S) (right : ∃y∈V,y∈S) : B.card+2≤S.card := by
  obtain ⟨x,hx,hsx⟩ := left
  obtain ⟨y,hy,hsy⟩ := right
  have nx := Finset.disjoint_left.mp bx hx
  have ny := Finset.disjoint_left.mp byv hy
  have ne : x≠y := fun h => Finset.disjoint_left.mp xy hx (h ▸ hy)
  have inc : insert x (insert y B)⊆S := insert_subset_iff.mpr ⟨hsx,insert_subset_iff.mpr ⟨hsy,sub⟩⟩
  have sz := card_le_card inc
  rw [card_insert_of_notMem (by simpa [ne] using nx),card_insert_of_notMem ny] at sz
  omega

private theorem choices {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (no3 : ¬3∣n) (h9161 : 9161∈S)
    (act : n.factorization 9161%16=8) :
    70980977∈S ∧ 103744917007649∈S ∧ (∃x∈({577,17}:Finset ℕ),x∈S) ∧ (∃y∈({5837521,1031}:Finset ℕ),y∈S) := by
  obtain ⟨h1,h2,h3,h4⟩ := forced hn hs no3 h9161 act
  refine ⟨h1,h2,?_,?_⟩
  · rcases h3 with h | h
    · exact ⟨577,by decide,h⟩
    · exact ⟨17,by decide,h⟩
  · rcases h4 with h | h
    · exact ⟨5837521,by decide,h⟩
    · exact ⟨1031,by decide,h.2⟩

theorem seven {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (no3 : ¬3∣n)
    (core : ({5,41,9161}:Finset ℕ)⊆S) (act : n.factorization 9161%16=8) : 7≤S.card := by
  have base5 := core (show 5∈({5,41,9161}:Finset ℕ) by decide)
  have base41 := core (show 41∈({5,41,9161}:Finset ℕ) by decide)
  have base9161 := core (show 9161∈({5,41,9161}:Finset ℕ) by decide)
  obtain ⟨large1,large2,left,right⟩ := choices hn hs no3 base9161 act
  let B : Finset ℕ := {5,41,9161,70980977,103744917007649}
  have inc : B⊆S := by simp [B,insert_subset_iff,base5,base41,base9161,large1,large2]
  have cnt := two_more inc (by decide) (by decide) (by decide) left right
  exact (show B.card+2=7 by decide +kernel) ▸ cnt

theorem nine {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (no3 : ¬3∣n)
    (core : ({5,41,9161}:Finset ℕ)⊆S) (act : n.factorization 9161%16=8)
    (a41 : n.factorization 41%8=4) : 9≤S.card := by
  have base5 := core (show 5∈({5,41,9161}:Finset ℕ) by decide)
  have base41 := core (show 41∈({5,41,9161}:Finset ℕ) by decide)
  have base9161 := core (show 9161∈({5,41,9161}:Finset ℕ) by decide)
  obtain ⟨large1,large2,left,right⟩ := choices hn hs no3 base9161 act
  have seed := one_add_pow_dvd_of_odd_mul (z:=41) (e0:=4) a41
  have put (p : ℕ) (pp : p.Prime) (p2 : p≠2) (hit : p∣1+41^4) :=
    next hn (base hn hs base41) pp p2 (hit.trans seed)
  have p137 := inert hn hs no3 (put 137 prime_137 (by decide) (by decide)) (by decide) (by decide)
  have p10313 := inert hn hs no3 (put 10313 prime_10313 (by decide) (by decide)) (by decide) (by decide)
  let B : Finset ℕ := {5,41,9161,70980977,103744917007649,137,10313}
  have inc : B⊆S := by simp [B,insert_subset_iff,base5,base41,base9161,large1,large2,p137,p10313]
  have cnt := two_more inc (by decide) (by decide) (by decide) left right
  exact (show B.card+2=9 by decide +kernel) ▸ cnt

end OMA.H4NineRepeated

/- Parity of the ordinary minus-one residue classes in a successor with an odd 9161 valuation. -/

namespace OMA.NegativeOddFactors9161
open Finset

theorem total {N : ℕ} (mod3 : N%3=2) :
    Odd (∑z∈N.primeFactors.filter (fun z => z%3=2),N.factorization z) := by
  have hN : N≠0 := by omega
  have n3 : ¬3∣N := by omega
  have lead : (N : ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod N 3,mod3]
    decide
  have term (z : ℕ) (hz : z∈N.primeFactors) :
      (z : ZMod 3)^N.factorization z =
      (-1 : ZMod 3)^(if z%3=2 then N.factorization z else 0) := by
    have nd : ¬3∣z := fun h => n3 (h.trans (Nat.dvd_of_mem_primeFactors hz))
    rcases (show z%3=1 ∨ z%3=2 by omega) with h|h
    · have hz1 : (z : ZMod 3)=1 := by rw [← ZMod.natCast_mod z 3,h]; rfl
      simp [h,hz1]
    · have hz2 : (z : ZMod 3) = -1 := by rw [← ZMod.natCast_mod z 3,h]; decide
      simp [h,hz2]
  have sign : (N : ZMod 3) =
      (-1 : ZMod 3)^(∑z∈N.primeFactors.filter (fun z => z%3=2),N.factorization z) := calc
    _ = ((∏z∈N.primeFactors,z^N.factorization z : ℕ) : ZMod 3) :=
      congrArg (fun k : ℕ => (k : ZMod 3)) (Nat.prod_primeFactors_pow_factorization hN)
    _ = ∏z∈N.primeFactors,(z:ZMod 3)^N.factorization z := by push_cast; rfl
    _ = ∏z∈N.primeFactors,(-1 : ZMod 3)^(if z%3=2 then N.factorization z else 0) :=
      prod_congr rfl term
    _ = _ := by rw [prod_pow_eq_pow_sum, sum_filter]
  by_contra h
  have even := Nat.not_odd_iff_even.mp h
  rw [even.neg_one_pow,lead] at sign
  exact (by decide : (-1 : ZMod 3) ≠ 1) sign

theorem parity {N : ℕ} (mod3 : N%3=2) (evenN : 2∣N) (odd9161 : Odd (N.factorization 9161)) :
    (∑z∈((N.primeFactors.filter (fun z => z%3=2)).erase 2).erase 9161,N.factorization z)%2 =
      N.factorization 2%2 := by
  let F := N.primeFactors.filter (fun z => z%3=2)
  have npos : N≠0 := by omega
  have h2 : 2∈F := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,evenN,npos⟩,by decide⟩
  have h9 : 9161∈F.erase 2 := by
    refine mem_erase.mpr ⟨by decide,mem_filter.mpr ⟨?_,by decide⟩⟩
    have nonzero : N.factorization 9161≠0 := by obtain ⟨k,h⟩ := odd9161; omega
    exact Finsupp.mem_support_iff.mpr nonzero
  have s2 := sum_erase_add F (fun z => N.factorization z) h2
  have s9 := sum_erase_add (F.erase 2) (fun z => N.factorization z) h9
  have allodd : Odd (∑z∈F,N.factorization z) := total mod3
  change (∑z∈(F.erase 2).erase 9161,N.factorization z)%2 = N.factorization 2%2
  rw [Nat.odd_iff] at allodd odd9161
  omega

theorem split {N : ℕ} (mod3 : N%3=2) (evenN : 2∣N) (odd9161 : Odd (N.factorization 9161)) :
    Even (N.factorization 2) ∨ ∃z∈N.primeFactors,z≠2 ∧ z≠9161 ∧ z%3=2 ∧ Odd (N.factorization z) := by
  by_cases he : Even (N.factorization 2)
  · exact Or.inl he
  right
  let T := ((N.primeFactors.filter (fun z => z%3=2)).erase 2).erase 9161
  have pr := parity mod3 evenN odd9161
  have oddT : Odd (∑z∈T,N.factorization z) := Nat.odd_iff.mpr
    (pr.trans (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)))
  have positive : 0 < (T.filter (fun z => Odd (N.factorization z))).card := by
    obtain ⟨k,hk⟩ := (odd_sum_iff_odd_card_odd (fun z => N.factorization z)).mp oddT
    omega
  obtain ⟨z,hz⟩ := card_pos.mp positive
  obtain ⟨inT,oddZ⟩ := mem_filter.mp hz
  obtain ⟨not9,inE⟩ := mem_erase.mp inT
  obtain ⟨not2,inF⟩ := mem_erase.mp inE
  obtain ⟨mem,modZ⟩ := mem_filter.mp inF
  exact ⟨z,mem,not2,not9,modZ,oddZ⟩

end OMA.NegativeOddFactors9161

/- The two possible additional negative primes in the three-prime support
impose an explicit lower bound on an ordinary supplier of 9161. -/

namespace OMA.Donor9161Floor
open Finset

theorem three {S : Finset ℕ} (card : S.card=3) (a : 5∈S) (b : 41∈S)
    (c : 9161∈S) : S=({5,41,9161} : Finset ℕ) := by
  symm
  apply Finset.eq_of_subset_of_card_le ?_ ?_
  ·
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  rw [card]
  decide

theorem residue {q : ℕ} (hq3 : q%3=1) (hq4 : q%4=3) (hd : 9161∣q+1) :
    q%109932=36643 := by
  have j : q ≡ 36643 [MOD 12] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (3:ℕ).Coprime 4)).mp
    exact ⟨hq3,hq4⟩
  have k : q ≡ 36643 [MOD 9161] := by
    change q%9161=9160
    omega
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (12:ℕ).Coprime 9161)).mp ⟨j,k⟩

theorem gap {q : ℕ} (qp : q.Prime) (hq3 : q%3=1) (hq4 : q%4=1)
    (hd : 9161∣q+1) (other : 5∣q+1 ∨ 41∣q+1) :
    1190929≤q ∧ (q≠1190929 → 1740589≤q) := by
  have rem12 : q ≡ 1 [MOD 12] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (3:ℕ).Coprime 4)).mp ⟨hq3,hq4⟩
  change q%12=1 at rem12
  rcases other with five|forty
  · have dv : 45805∣q+1 := (by decide : (9161:ℕ).Coprime 5).mul_dvd_of_dvd_of_dvd hd five
    have rr : q ≡ 91609 [MOD 45805] := (Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr dv).trans (by decide)))
    have cr : q%549660=91609 :=
      (Nat.modEq_and_modEq_iff_modEq_mul (a:=q) (b:=91609) (by decide : (12:ℕ).Coprime 45805)).mp ⟨rem12,rr⟩
    have n1 : q≠91609 := by rintro rfl; exact (Nat.not_prime_of_dvd_of_lt (by decide : 7∣91609) (by decide) (by decide)) qp
    have n2 : q≠641269 := by rintro rfl; exact (Nat.not_prime_of_dvd_of_lt (by decide : 19∣641269) (by decide) (by decide)) qp
    have id := Nat.mod_add_div q 549660
    rw [cr] at id
    clear cr rr dv hd five hq3 hq4 rem12 qp
    omega
  · have dv : 375601∣q+1 := (by decide : (9161:ℕ).Coprime 41).mul_dvd_of_dvd_of_dvd hd forty
    have rr : q ≡ 751201 [MOD 375601] := (Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr dv).trans (by decide)))
    have cr : q%4507212=751201 :=
      (Nat.modEq_and_modEq_iff_modEq_mul (a:=q) (b:=751201) (by decide : (12:ℕ).Coprime 375601)).mp ⟨rem12,rr⟩
    have n1 : q≠751201 := by rintro rfl; exact (Nat.not_prime_of_dvd_of_lt (by decide : 11∣751201) (by decide) (by decide)) qp
    have id := Nat.mod_add_div q 4507212
    rw [cr] at id
    clear cr rr dv hd forty hq3 hq4 rem12 qp
    omega

end OMA.Donor9161Floor

/- An odd contribution at 9161 either charges a second repeated prime
congruent to two modulo three, or the donor has an odd exponent and is
congruent to seven modulo twelve. -/
namespace OMA.Donor9161Fork
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem pow_one_mod_three {q e : ℕ} (no3 : ¬3∣q) (par : q%3=2 → Even e) :
    q^e ≡ 1 [MOD 3] := by
  by_cases pos : q%3=1
  · have h : q ≡ 1 [MOD 3] := pos
    simpa only [one_pow] using h.pow e
  · have neg : q%3=2 := by omega
    obtain ⟨k,hk⟩ := par neg
    have h : q ≡ 2 [MOD 3] := neg
    have sq : q^2 ≡ 1 [MOD 3] := (h.pow 2).trans (by decide)
    rw [show e=2*k by omega,pow_mul]
    simpa only [one_pow] using sq.pow k

theorem fork {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : ¬3∣n)
    (par : ∀z∈n.primeFactors,z%3=2 → n.factorization z%2=0)
    (hq : q∈n.primeFactors) (nq2 : q≠2) (odd9161 : Odd ((1+q^n.factorization q).factorization 9161)) :
    let m := 1+q^n.factorization q
    (∃s∈S, s≠9161 ∧ s%3=2 ∧ Odd (m.factorization s) ∧ s∣m) ∨
    (Even (m.factorization 2) ∧ q%12=7 ∧ Odd (n.factorization q) ∧
      (n.factorization q=1 → q%109932=36643)) := by
  intro m
  change Odd (m.factorization 9161) at odd9161
  let e := n.factorization q
  have p := Nat.prime_of_mem_primeFactors hq
  have no3 : ¬3∣q := fun d => h3 (d.trans (Nat.dvd_of_mem_primeFactors hq))
  have mod3 := pow_one_mod_three (e:=e) no3 (fun h => Nat.even_iff.mpr (par q hq h))
  have m3 : m%3=2 := by change q^e%3=1 at mod3; dsimp only [m]; change (1+q^e)%3=2; omega
  have m2 : 2∣m := by
    obtain ⟨k,hk⟩ := (p.odd_of_ne_two nq2).pow (n:=e)
    change 2∣1+q^e
    omega
  rcases OMA.NegativeOddFactors9161.split m3 m2 odd9161 with even|other
  · right
    have pos := Nat.prime_two.factorization_pos_of_dvd (by dsimp [m]; positivity : m≠0) m2
    have ge : 2 ≤ m.factorization 2 := by obtain ⟨t,ht⟩ := even; omega
    have four : 4∣m := (Nat.prime_two.pow_dvd_iff_le_factorization (by dsimp [m]; positivity : m≠0)).mpr ge
    change 4∣1+q^e at four
    have eodd : Odd e := by
      rcases Nat.even_or_odd e with eqn|h
      · obtain ⟨k,hk⟩ := eqn
        have sq : q^2 ≡ 1 [MOD 4] := by
          have oq := p.odd_of_ne_two nq2
          have r : q%4=1 ∨ q%4=3 := by obtain ⟨t,ht⟩ := oq; omega
          rcases r with r|r
          · exact ((show q ≡ 1 [MOD 4] from r).pow 2).trans (by decide)
          · exact ((show q ≡ 3 [MOD 4] from r).pow 2).trans (by decide)
        have pow : q^e ≡ 1 [MOD 4] := by
          rw [show e=2*k from by omega,pow_mul]
          simpa only [one_pow] using sq.pow k
        change q^e%4=1 at pow
        omega
      · exact h
    have r3 : q%3=1 := by
      have oddmod := Nat.odd_iff.mp eodd
      have parq := par q hq
      change q%3=2 → e%2=0 at parq
      omega
    have r4 : q%4=3 := by
      have oq := p.odd_of_ne_two nq2
      by_contra! not3
      have r1 : q ≡ 1 [MOD 4] := by
        change q%4=1
        obtain ⟨t,ht⟩ := oq
        omega
      have h : q^e ≡ 1 [MOD 4] := by simpa only [one_pow] using r1.pow e
      change q^e%4=1 at h
      omega
    have both : q%12=7 := (Nat.modEq_and_modEq_iff_modEq_mul (a:=q) (b:=7) (by decide : (3:ℕ).Coprime 4)).mp ⟨r3,r4⟩
    refine ⟨even,both,eodd,fun one => OMA.Donor9161Floor.residue r3 r4 ?_⟩
    have vpos : 0 < m.factorization 9161 := by obtain ⟨t,ht⟩ := odd9161; omega
    simpa only [m,one,pow_one,Nat.add_comm 1] using Nat.dvd_of_factorization_pos vpos.ne'
  · left
    obtain ⟨s,spm,s2,s9161,s3,os⟩ := other
    obtain ⟨spr,sd,_⟩ := Nat.mem_primeFactors.mp spm
    have sn : s∣n := dvd_of_dvd_two_mul (cop2 spr s2) (dvd_two_mul_of_src hn hq sd)
    have sm := Nat.mem_primeFactors.mpr ⟨spr,sn,hn.2.ne'⟩
    have spos := fact_pos sm
    have even := par s sm s3
    have ss : s∈S := (hS _).mpr ⟨spr,s2,(spr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    exact ⟨s,ss,s9161,s3,os,sd⟩

end OMA.Donor9161Fork

/- The source of a prime divisor congruent to three modulo four in a three-free unitary perfect number. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul mod_four_of_dvd_one_add_pow_even)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

namespace OMA.Donor9161Predecessor

theorem actual {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : ¬3 ∣ n) (heven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (hq : q ∈ n.primeFactors) (q4 : q % 4 = 3) :
    ∃ r ∈ n.primeFactors, r ≠ q ∧ r ≠ 2 ∧ r % 3 = 1 ∧
      Odd (n.factorization r) ∧ q ∣ 1 + r ^ n.factorization r ∧
      ((r ∈ S ∧ 2 ≤ n.factorization r) ∨ (n.factorization r = 1 ∧ 2*q-1 ≤ r)) ∧
      r ≠ 5 ∧ r ≠ 41 ∧ r ≠ 9161 := by
  have qp := Nat.prime_of_mem_primeFactors hq
  have q2 : q ≠ 2 := by omega
  have div : q ∣ ∏ r ∈ n.primeFactors, (1+r^n.factorization r) := by
    rw [prod_eq_two_mul hn]
    exact (Nat.dvd_of_mem_primeFactors hq).trans (dvd_mul_left _ _)
  obtain ⟨r, hr, hit⟩ := qp.prime.exists_mem_finset_dvd div
  have rp := Nat.prime_of_mem_primeFactors hr
  have nonzero := fact_pos hr
  have exodd : Odd (n.factorization r) := by
    by_contra he
    have ev : Even (n.factorization r) := Nat.not_odd_iff_even.mp he
    have := mod_four_of_dvd_one_add_pow_even qp q2 ev hit
    omega
  have r3 : r % 3 = 1 := by
    have h0 : ¬r % 3 = 0 := fun m => h3 ((Nat.dvd_of_mod_eq_zero m).trans (Nat.dvd_of_mem_primeFactors hr))
    have htwo : r % 3 ≠ 2 := fun m => by
      have odd := Nat.odd_iff.mp exodd
      have even := heven r hr m
      omega
    omega
  have r2 : r ≠ 2 := by omega
  have diff : r ≠ q := by
    rintro rfl
    have self := dvd_pow_self r (by omega : n.factorization r ≠ 0)
    exact qp.not_dvd_one ((Nat.dvd_add_left self).mp hit)
  refine ⟨r,hr,diff,r2,r3,exodd,hit,?_,by omega,by omega,by omega⟩
  by_cases small : n.factorization r = 1
  · right
    have evenr := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
    have two : 2 ∣ 1+r := by omega
    have odddiv : q ∣ 1+r := by simpa only [small,pow_one] using hit
    have bound := Nat.le_of_dvd (by omega : 0 < 1+r)
      (((Nat.coprime_primes Nat.prime_two qp).mpr (Ne.symm q2)).mul_dvd_of_dvd_of_dvd two odddiv)
    exact ⟨small,by omega⟩
  · left
    have two : 2 ≤ n.factorization r := by omega
    exact ⟨(hs r).2 ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr two⟩,two⟩

/-- The least possible simple predecessor of a simple 9161 supplier that is 3 modulo 4. -/
theorem floor {q r : ℕ} (qp : q.Prime) (rp : r.Prime) (qclass : q % 54966 = 36643)
    (q4 : q % 4 = 3) (r3 : r % 3 = 1) (hit : q ∣ 1+r) : 513001 ≤ r := by
  by_contra! small
  have q2 : 2 ≠ q := by rintro rfl; norm_num at q4
  have r2 : r ≠ 2 := by rintro rfl; norm_num at r3
  have oddr := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  have div2 : 2 ∣ 1+r := by clear * - oddr; omega
  have twodiv := ((Nat.coprime_primes Nat.prime_two qp).mpr q2).mul_dvd_of_dvd_of_dvd div2 hit
  have short := Nat.le_of_dvd (Nat.zero_lt_succ r : 0 < r+1) (by simpa [Nat.add_comm] using twodiv)
  have index : q/54966 ≤ 4 := by clear * - short small; omega
  have rem := Nat.mod_add_div q 54966
  rw [qclass] at rem
  have opts : q = 36643 ∨ q = 146575 := by
    clear * - index rem q4 short small
    interval_cases h : q/54966 <;> omega
  rcases opts with rfl | rfl
  · obtain ⟨k,hk⟩ := hit
    have upper : k ≤ 13 := by clear * - hk small; omega
    have cut : r = 73285 ∨ r = 293143 := by
      clear * - upper hk oddr r3
      interval_cases k <;> omega
    rcases cut with rfl | rfl
    · exact (by decide : (5:ℕ) ≠ 73285)
        ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) rp).mp (by decide))
    · exact (by decide : (53:ℕ) ≠ 293143)
        ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 53) rp).mp (by decide))
  · exact (by decide : (5:ℕ) ≠ 146575)
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) qp).mp (by decide))

end OMA.Donor9161Predecessor

namespace OMA.Donor9161BinaryPrime

private theorem binary_power (n g k : ℕ) :
    let step := fun (b : Bool) (_ y : ℕ) => if b then y*y*g%n else y*y%n
    let power := Nat.binaryRec (motive := fun _ => ℕ) 1 step
    (power k : ZMod n) = (g : ZMod n)^k := by
  intro step power
  induction k using Nat.binaryRec' with
  | zero => simp only [power, Nat.binaryRec_zero, Nat.cast_one, pow_zero]
  | bit b k nonzero ih =>
    rw [show power (Nat.bit b k) = step b k (power k) from
      Nat.binaryRec_eq b k (Or.inr nonzero)]
    cases b <;> simp [step, Nat.bit, Nat.two_mul, pow_add, ZMod.natCast_mod, ih, mul_assoc]

theorem excludes {a : ℕ} (ha : a%4=2) : ¬1190929 ∣ 2^a+1 := by
  intro hd
  have seed : (2 : ZMod 1190929)^297732 = -1 := by
    have residue := binary_power 1190929 2 297732
    simp only [Nat.cast_ofNat] at residue
    rw [←residue]
    decide +kernel
  have cast := (ZMod.natCast_eq_zero_iff (2^a+1) 1190929).mpr hd
  push_cast at cast
  have hit : (2 : ZMod 1190929)^a = -1 := add_eq_zero_iff_eq_neg.mp cast
  have half : Odd (a/2) := ⟨a/4, by omega⟩
  have even : Even (148866 : ℕ) := ⟨74433, by decide⟩
  have exponent : 297732*(a/2) = a*148866 := by omega
  have conflict : (-1 : ZMod 1190929) = 1 := calc
    _ = ((2 : ZMod 1190929)^297732)^(a/2) := by rw [seed, half.neg_one_pow]
    _ = ((2 : ZMod 1190929)^a)^148866 := by rw [←pow_mul, ←pow_mul, exponent]
    _ = 1 := by rw [hit, even.neg_one_pow]
  exact (by decide : (-1 : ZMod 1190929) ≠ 1) conflict

end OMA.Donor9161BinaryPrime

/- Arithmetic alternatives for each ordinary supplier of 9161. -/
namespace OMA.Donor9161Location
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mod_four_of_dvd_one_add_pow_even)

private theorem inconsistent {q : ℕ} (left : q%4=1) (right : q%12=7) : False := by omega

private theorem odd_class {q : ℕ} (ho : Odd q) (h : q%4≠1) : q%4=3 := by
  have e := Nat.odd_iff.mp ho
  omega

private theorem three_class {q : ℕ} (nz : ¬3∣q) (ne : q%3≠2) : q%3=1 := by omega

private theorem even_of_mod_four {a : ℕ} (h : a%4=2) : Even a := by
  apply Nat.even_iff.mpr
  omega

private theorem mod_reduce {q : ℕ} (r : q%109932=36643) : q%54966=36643 := by
  have h := Nat.mod_mod_of_dvd q (by decide : 54966∣109932)
  rw [r] at h
  exact h.symm

private theorem refine_joint {q a : ℕ} {S : Finset ℕ} (p : q.Prime)
    (q3 : q%3=1) (q4 : q%4=1) (amodel : a%4=2) (d9161 : 9161∣1+q)
    (joint : ∃s∈S,s≠9161 ∧ s%3=2 ∧ Odd ((1+q).factorization s) ∧ s∣1+q) :
    (∃s∈S,s∉({5,41,9161}:Finset ℕ) ∧ s%3=2 ∧ Odd ((1+q).factorization s) ∧ s∣1+q) ∨
    ((5∣1+q ∨ 41∣1+q) ∧ 1190929≤q ∧ (q∣2^a+1 → 1740589≤q)) := by
  obtain ⟨s,hs,ne,rs,os,ds⟩ := joint
  by_cases hit : s=5 ∨ s=41
  · right
    have d : 5∣1+q ∨ 41∣1+q := by rcases hit with rfl|rfl; exact Or.inl ds; exact Or.inr ds
    obtain ⟨floor,gap⟩ := OMA.Donor9161Floor.gap p q3 q4 (by simpa only [Nat.add_comm 1] using d9161)
      (by simpa only [Nat.add_comm 1] using d)
    exact ⟨d,floor,fun binary => gap (fun eq => OMA.Donor9161BinaryPrime.excludes amodel (eq ▸ binary))⟩
  · left
    refine ⟨s,hs,?_,rs,os,ds⟩
    simp only [mem_insert,mem_singleton]
    tauto

theorem ordinary {n q a : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (threefree : ¬3∣n) (par : ∀z∈n.primeFactors,z%3=2 → n.factorization z%2=0)
    (amodel : a%4=2) (hq : q∈n.primeFactors) (q2 : q≠2) (qe : n.factorization q=1)
    (odd9161 : Odd ((1+q^n.factorization q).factorization 9161)) :
    (q%4=1 ∧ ((∃s∈S,s∉({5,41,9161}:Finset ℕ) ∧ s%3=2 ∧
          Odd ((1+q).factorization s) ∧ s∣1+q) ∨
       ((5∣1+q ∨ 41∣1+q) ∧ 1190929≤q ∧ (q∣2^a+1 → 1740589≤q)))) ∨
    (q%109932=36643 ∧ ¬q∣2^a+1 ∧ ∃r∈n.primeFactors, r≠q ∧ r%3=1 ∧
      Odd (n.factorization r) ∧ q∣1+r^n.factorization r ∧
      ((r∈S ∧ r∉({5,41,9161}:Finset ℕ) ∧ 2≤n.factorization r) ∨
       (n.factorization r=1 ∧ 2*q-1≤r ∧ 513001≤r))) := by
  have prime := Nat.prime_of_mem_primeFactors hq
  have q3 : q%3=1 := by
    have n3 : ¬3∣q := fun dv => threefree (dv.trans (Nat.dvd_of_mem_primeFactors hq))
    have ng := par q hq
    rw [qe] at ng
    exact three_class n3 (fun h => (by decide : (1:ℕ)%2≠0) (ng h))
  have dv : 9161∣1+q := by
    have nonzero : (1+q^n.factorization q).factorization 9161≠0 := by
      exact odd9161.pos.ne'
    simpa only [qe,pow_one] using Nat.dvd_of_factorization_pos nonzero
  by_cases q4 : q%4=1
  · left
    refine ⟨q4,refine_joint prime q3 q4 amodel dv ?_⟩
    rcases OMA.Donor9161Fork.fork hn hS threefree par hq q2 odd9161 with good|bad
    · simpa only [qe,pow_one] using good
    · rcases bad with ⟨_,wrong,_,_⟩
      exact False.elim (inconsistent q4 wrong)
  · right
    have odd := prime.odd_of_ne_two q2
    have r4 : q%4=3 := odd_class odd q4
    have rr := OMA.Donor9161Floor.residue q3 r4 (by simpa only [Nat.add_comm 1] using dv)
    have ea : Even a := even_of_mod_four amodel
    have noSeed : ¬q∣2^a+1 := fun h => by
      have h4 := mod_four_of_dvd_one_add_pow_even prime q2 ea (p:=2)
        (by simpa only [Nat.add_comm 1] using h)
      exact (by decide : (3:ℕ) ≠ 1) (r4.symm.trans h4)
    obtain ⟨r,hm,ne,r2,r3,oe,hit,cases,r5,r41,r9161⟩ :=
      OMA.Donor9161Predecessor.actual hn hS threefree par hq r4
    refine ⟨rr,noSeed,r,hm,ne,r3,oe,hit,?_⟩
    rcases cases with ⟨sm,high⟩|⟨re,siz⟩
    · exact Or.inl ⟨sm,by simp [r5,r41,r9161],high⟩
    · right
      exact ⟨re,siz,OMA.Donor9161Predecessor.floor prime (Nat.prime_of_mem_primeFactors hm)
        (mod_reduce rr) r4 r3 (by simpa only [re,pow_one] using hit)⟩

end OMA.Donor9161Location

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1

open Finset

/-- Bound the number of repeated odd primes outside the three forced components. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → ¬3∣n →
    let a := padicValNat 2 n
    let v := n.factorization
    let E := S \ {5,41,9161}
    130≤a → (∀p∈n.primeFactors,p≠2 → v p=1 → p%3=1) →
    (∀p∈n.primeFactors,p%3=2 → v p%2=0) →
    a%20=10 → a%820≠410 → ({5,41,9161}:Finset ℕ)⊆S →
    41∣1+5^v 5 → v 5%20=10 → 13∣n → ¬9161∣v 5 →
    (∃q∈n.primeFactors,q∉({2,5,13,41,9161}:Finset ℕ) ∧ Odd ((1+q^v q).factorization 9161) ∧
      ((v q=1 ∧ q%54966=36643) ∨ (q∈S ∧ 2≤v q))) →
    (v 9161%16=8 → 7≤S.card) → (v 9161%16=8 → v 41%8=4 → 9≤S.card) →
    2≤E.card → ((1/100:ℚ) < ∑w∈E,(1:ℚ)/((w:ℚ)-1)) → E.card≤K

/-- Fix a small additional repeated prime. Bound the binary exponent uniformly
for the numbers in which that prime witnesses the reciprocal-sum estimate. -/
def H2 : Prop :=
  ∀ z : ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → ¬3∣n →
    let a := padicValNat 2 n
    let v := n.factorization
    let E := S \ {5,41,9161}
    130≤a → (∀p∈n.primeFactors,p≠2 → v p=1 → p%3=1) →
    (∀p∈n.primeFactors,p%3=2 → v p%2=0) →
    a%20=10 → a%820≠410 → ({5,41,9161}:Finset ℕ)⊆S →
    41∣1+5^v 5 → v 5%20=10 → 13∣n → ¬9161∣v 5 →
    (∃q∈n.primeFactors,q∉({2,5,13,41,9161}:Finset ℕ) ∧ Odd ((1+q^v q).factorization 9161) ∧
      ((v q=1 ∧ q%54966=36643) ∨ (q∈S ∧ 2≤v q))) →
    (v 9161%16=8 → 7≤S.card) → (v 9161%16=8 → v 41%8=4 → 9≤S.card) →
    2≤E.card → ((1/100:ℚ) < ∑w∈E,(1:ℚ)/((w:ℚ)-1)) → z∈E → z≤100*E.card+1 → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
  classical
  rintro ⟨K,cap⟩ hz
  choose B limit using hz
  let T := range (100*K+2)
  refine ⟨T.sup B,?_⟩
  intro n
  dsimp only
  intro hn S hs _ _ no3 h130 simple neg _ _ _ da h5 h41 da41 d41 e5 d13 h9161
    miss q hq q2 q5 q13 q41 q9161 odd _ origin
  have core : ({5,41,9161}:Finset ℕ)⊆S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  have donor : ∃q∈n.primeFactors,q∉({2,5,13,41,9161}:Finset ℕ) ∧
      Odd ((1+q^n.factorization q).factorization 9161) ∧
      ((n.factorization q=1 ∧ q%54966=36643) ∨ (q∈S ∧ 2≤n.factorization q)) :=
    ⟨q,hq,by simpa [q2,q5,q13,q41] using q9161,odd,origin⟩
  obtain ⟨mass,z,mem,small⟩ :=
    OMA.H4Fourth.actual hn hs core h130 (by omega : 10≤n.factorization 5) simple no3
  have two := (OMA.H4Fifth.actual hn hs core h130 (by omega : 10≤n.factorization 5) simple no3 d13).1
  have seven := OMA.H4NineRepeated.seven hn hs no3 core
  have nine := OMA.H4NineRepeated.nine hn hs no3 core
  have size := cap n S hn hs no3 h130 simple neg da da41 core d41 e5 d13 miss donor seven nine two mass
  have zT : z∈T := by
    apply mem_range.mpr
    omega
  exact (limit z n S hn hs no3 h130 simple neg da da41 core d41 e5 d13 miss donor seven nine two mass mem small).trans
    (le_sup (f:=B) zT)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
